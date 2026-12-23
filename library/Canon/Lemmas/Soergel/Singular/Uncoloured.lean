import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Soergel.Normalisation
import Canon.Lemmas.Soergel.Singular.Modelled
import Canon.Lemmas.Soergel.Symmetrizer.GrowthRule
import Canon.Soergel.RouquierEK

/-!
# Coloured homology with all colours one

A word with all colours one is its own cable and the bimodule of blocks of one strand is the
polynomial ring, so the coloured homology of the word is the triply graded homology of the
Rouquier complex of the word with its letters inverted in place.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.htpyEquiv_blockBimodule_regular`: blocks of one strand.
* `Soergel.Singular.cableBraid_unit`: the cable with one strand in each slot.
* `Soergel.Singular.nonempty_colouredHomology_unit_equiv`: the comparison.
-/

open scoped TensorProduct

noncomputable section

namespace Soergel

open BimoduleComplex MvPolynomial

variable {k : Type} [CommRing k] {n : ℕ}

/-- **Blocks of one strand give the polynomial ring.** -/
theorem htpyEquiv_blockBimodule_regular {ι : Type*} {c : Fin n → ι} (hc : Function.Injective c) :
    HtpyEquiv (blockBimodule k c) (regular k n) := by
  set S := blockInvariants k c with hS
  have hmem : ∀ f : MvPolynomial (Fin n) k, f ∈ S := fun f i j h => by
    rw [hc h, Equiv.swap_self]
    exact MvPolynomial.rename_id_apply f
  let μ : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k :=
    ((TensorProduct.lift (LinearMap.mul S (MvPolynomial (Fin n) k)))).restrictScalars k
  have hμ : ∀ f g, μ (f ⊗ₜ[S] g) = f * g := fun f g => rfl
  let ν : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k :=
    (((TensorProduct.mk S (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)).flip
      1)).restrictScalars k
  have hν : ∀ f, ν f = f ⊗ₜ[S] 1 := fun f => rfl
  have hνμ : ∀ t, ν (μ t) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [hμ, hν, mul_comm f g]
      change ((⟨g, hmem g⟩ : S) • f) ⊗ₜ[S] 1 = f ⊗ₜ[S] g
      rw [TensorProduct.smul_tmul]
      exact congrArg (f ⊗ₜ[S] ·) (mul_one g)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hμν : ∀ f, μ (ν f) = f := fun f => by rw [hν, hμ, mul_one]
  have hμmul : ∀ (a b : MvPolynomial (Fin n) k)
      (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k),
      μ ((a ⊗ₜ[S] b) * t) = a * b * μ t := fun a b t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hμ, hμ]
      ring
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]
  let e : (blockBimodule k c).carrier ≃ₗ[k] (regular k n).carrier :=
    LinearEquiv.ofLinearMap μ ν (LinearMap.ext hμν) (LinearMap.ext hνμ)
  have hxl : ∀ p t, e ((blockBimodule k c).xl p t) = (regular k n).xl p (e t) := fun p t =>
    (hμmul _ _ t).trans (by rw [mul_one]; rfl)
  have hxr : ∀ p t, e ((blockBimodule k c).xr p t) = (regular k n).xr p (e t) := fun p t =>
    (hμmul _ _ t).trans (by rw [one_mul]; rfl)
  have hμmem : ∀ a b (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k),
      t ∈ (if b = (0 : ℤ) then subalgebraTensorPiece S a else ⊥) →
        μ t ∈ (if b = 0 then polyPiece k n a else ⊥) := fun a b t ht => by
    split_ifs at ht ⊢ with hb
    · refine (Submodule.span_le (p := (polyPiece k n a).comap μ)).2 ?_ ht
      rintro _ ⟨p, f, g, hf, hg, rfl⟩
      simpa [hμ] using mul_mem_polyPiece k n p (a - p) f g hf hg
    · rw [Submodule.mem_bot] at ht ⊢
      rw [ht, map_zero]
  have hνmem : ∀ a b (f : MvPolynomial (Fin n) k),
      f ∈ (if b = (0 : ℤ) then polyPiece k n a else ⊥) →
        ν f ∈ (if b = 0 then subalgebraTensorPiece S a else ⊥) := fun a b f hf => by
    split_ifs at hf ⊢ with hb
    · exact Submodule.subset_span ⟨a, f, 1, hf, by simpa using one_mem_polyPiece k n, rfl⟩
    · rw [Submodule.mem_bot] at hf ⊢
      rw [hf, map_zero]
  exact ⟨HtpyData.ofEquiv e
    ⟨hxl, hxr, fun a b t ht => by rw [add_zero, add_zero]; exact hμmem a b t ht⟩
    ⟨fun p f => e.injective (by simp [hxl]), fun p f => e.injective (by simp [hxr]),
      fun a b f hf => by rw [add_zero, add_zero]; exact hνmem a b f hf⟩ fun _ => map_zero e⟩

namespace Singular

open Braid Braid.BraidGroup QuantumInvariant

/-- **With one strand in every slot a word is its own cable.** -/
theorem cableBraid_unit (hN : ∑ _a : Fin n, 1 = n) (w : List (Fin (n - 1) × Bool)) :
    cableBraid (fun _ : Fin n => 1) hN w (Equiv.refl _) = mk n (FreeGroup.mk w) := by
  have hoff : ∀ j : ℕ, j ≤ n → bundleOffset id (fun _ : Fin n => 1) j = j := fun j hj => by
    induction j with
    | zero => simp [bundleOffset]
    | succ j ih =>
      have := bundleOffset_succ id (fun _ : Fin n => 1) ⟨j, by omega⟩
      rw [ih (by omega)] at this
      exact this
  induction w with
  | nil => exact (map_one _).symm
  | cons l w ih =>
    have h₁ : cableBraid (fun _ : Fin n => 1) hN [l] (Equiv.refl _) = mk n (FreeGroup.mk [l]) := by
      obtain ⟨j, b⟩ := l
      rw [cableBraid_singleton, letterWord_eq (fun _ : Fin n => 1) (j, b) (a := lo n j)
        (b := hi n j) rfl rfl]
      cases b <;>
        simp [Garside.blockCrossingWord, Garside.descWord, Garside.invWord,
          hoff j.val (by omega), σNat_of_lt j.isLt] <;> rfl
    have h₂ : cableBraid (fun _ : Fin n => 1) hN (l :: w) (Equiv.refl _) =
        cableBraid (fun _ : Fin n => 1) hN [l] (Equiv.refl _) *
          cableBraid (fun _ : Fin n => 1) hN w (Equiv.refl _) := by
      rw [cableBraid, cableBraid, cableBraid, mul_one,
        cableBraid_eq_relabel (fun _ : Fin n => 1) hN w ((Equiv.refl _).trans (slotSwap l.1))]
      simp only [Equiv.refl_trans, Equiv.symm_trans_self]
      rfl
    rw [h₂, h₁, ih, ← map_mul, FreeGroup.mul_mk]
    rfl

/-- The end blocks of colours one separate the strands. -/
theorem injective_cableEndBlock_unit (hN : ∑ _a : Fin n, 1 = n)
    (w : List (Fin (n - 1) × Bool)) :
    Function.Injective (cableEndBlock (fun _ : Fin n => 1) hN w) := fun x y hxy => by
  refine ((cableSlot (fun _ : Fin n => 1) hN (Equiv.refl _)).symm).injective ?_
  revert hxy
  unfold cableEndBlock cableBlock
  generalize hp : (cableSlot (fun _ : Fin n => 1) hN (Equiv.refl _)).symm x = p
  generalize hq : (cableSlot (fun _ : Fin n => 1) hN (Equiv.refl _)).symm y = q
  intro hxy
  change ((cableSlot (fun _ : Fin n => 1) hN (Equiv.refl _)).symm x).1 =
    ((cableSlot (fun _ : Fin n => 1) hN (Equiv.refl _)).symm y).1 at hxy
  rw [hp, hq] at hxy
  obtain ⟨a, i⟩ := p
  obtain ⟨b, i'⟩ := q
  obtain rfl : a = b := hxy
  rw [Subsingleton.elim (α := Fin 1) i i']

/-- The coloured complex of a word with colours one is the Rouquier complex of the word. -/
theorem htpyEquiv_colouredComplex_unit (hN : ∑ _a : Fin n, 1 = n)
    (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (colouredComplex k (fun _ : Fin n => 1) hN w) (rouquierEH k n w) := by
  rw [colouredComplex, cableBraid_unit]
  exact ((htpyEquiv_rouquierBraid_mk k n w).tensor
    (htpyEquiv_blockBimodule_regular (injective_cableEndBlock_unit hN w))).trans
      (HtpyEquiv.rightUnit _)

/-- The complex of Elias and Khovanov is that of Elias and Hogancamp of the word with its letters
inverted, lowered by the writhe. -/
theorem htpyEquiv_rouquierEK_shift (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (rouquierEK k n w) ((rouquierEH k n (flipLetters w)).shift
      (-Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk w)))) 0) := by
  induction w with
  | nil =>
    simp only [show mk n (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 from map_one _,
      map_one, toAdd_one, neg_zero]
    exact (HtpyEquiv.shift_zero _).symm
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    refine (HtpyEquiv.tensor (HtpyEquiv.refl _) ih).trans ?_
    have hx : Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk ((i, e) :: w)))) =
        (if e then 1 else -1) + Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk w))) := by
      simp only [toAdd_exponentSum_mk, List.countP_cons]
      cases e <;> simp <;> ring
    rw [hx]
    cases e
    · exact HtpyEquiv.shift_tensor_shift _ _ _ _ _ _ (by simp) (add_zero _)
    · exact HtpyEquiv.shift_tensor_shift _ _ _ _ _ _ (by simp) (add_zero _)

variable (k) [IsDomain k]

/-- **Coloured homology with all colours one is triply graded homology.** -/
theorem nonempty_colouredHomology_unit_equiv (w : List (Fin (n - 1) × Bool))
    (h : endColours w (fun _ : Fin n => 1) = fun _ => 1) (i j l : ℤ) :
    Nonempty (colouredHomology k (fun _ : Fin n => 1) w h i j l ≃ₗ[k]
      tripleHomology (rouquierEK k n w) l
        (j - 2 * l - Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk w)))) i) := by
  classical
  have hN : ∑ _a : Fin n, 1 = n := by simp
  have hmodel : IsCableModel k (fun _ : Fin n => 1) hN w := by
    induction w with
    | nil => exact isCableModel_nil k _ hN
    | cons x w ih =>
      exact isCableModel_cons k _ hN x.1 x.2 w
        (isCableModel_singleton_of_one k _ hN x.1 x.2 rfl rfl) (ih h)
  obtain ⟨e₁⟩ := nonempty_tripleHomology_colouredComplex_equiv hN k h hmodel i j l
  obtain ⟨e₂⟩ := tripleHomology_equiv_of_homotopyEquivalent
    (htpyEquiv_colouredComplex_unit (k := k) hN (flipLetters w)).homotopyEquivalent l (j - 2 * l) i
  let E := blockExponents
    (cableBlock (endColours w fun _ : Fin n => 1) (sum_endColours (fun _ : Fin n => 1) hN w))
  have huniq : ∀ e : E, e.1 = 0 := fun e => funext fun x => by
    refine Nat.le_zero.1 ((mem_blockExponents.1 e.2 x).trans ?_)
    obtain ⟨y, rfl⟩ := (cableSlot (endColours w fun _ : Fin n => 1)
      (sum_endColours (fun _ : Fin n => 1) hN w) (Equiv.refl _)).surjective x
    rw [earlierCount_cableSlot]
    have h₁ := y.2.isLt
    have h₂ : endColours w (fun _ : Fin n => 1) y.1 = 1 := congrFun h y.1
    omega
  have : Unique E :=
    { default := ⟨0, mem_blockExponents.2 fun _ => Nat.zero_le _⟩
      uniq := fun e => Subtype.ext (huniq e) }
  have hj : (j - 2 * ∑ x, (((default : E).1 x : ℕ) : ℤ)) = j := by simp [huniq]
  let e₃ := LinearEquiv.piUnique k fun e : E =>
    colouredHomology k (fun _ : Fin n => 1) w h i (j - 2 * ∑ x, (e.1 x : ℤ)) l
  have e' := (e₃.symm.trans e₁.symm).trans e₂
  rw [hj] at e'
  set s := Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk w)))
  have e₄ := HHH.equivTripleHomology (rouquierEH k n (flipLetters w))
    (j - 2 * l - 2 * ((n : ℤ) - l)) ((n : ℤ) - l) i
  have e₅ := HHH.equivTripleHomology (rouquierEK k n w)
    (j - 2 * l - s - 2 * ((n : ℤ) - l)) ((n : ℤ) - l) i
  rw [show (n : ℤ) - ((n : ℤ) - l) = l by ring,
    show j - 2 * l - 2 * ((n : ℤ) - l) + 2 * ((n : ℤ) - l) = j - 2 * l by ring] at e₄
  rw [show (n : ℤ) - ((n : ℤ) - l) = l by ring,
    show j - 2 * l - s - 2 * ((n : ℤ) - l) + 2 * ((n : ℤ) - l) = j - 2 * l - s by ring] at e₅
  obtain ⟨e₆⟩ := (htpyEquiv_rouquierEK_shift (k := k) w).homotopyEquivalent.nonempty_linearEquiv_HHH
    (j - 2 * l - s - 2 * ((n : ℤ) - l)) ((n : ℤ) - l) i
  obtain ⟨e₇⟩ := HHH.nonempty_linearEquiv_shift (rouquierEH k n (flipLetters w)) (-s) 0
    (j - 2 * l - s - 2 * ((n : ℤ) - l)) ((n : ℤ) - l) i
    (j - 2 * l - 2 * ((n : ℤ) - l)) i (by ring) (by ring)
  exact ⟨e'.trans (((e₄.symm.trans e₇.symm).trans e₆.symm).trans e₅)⟩

end Singular

end Soergel
