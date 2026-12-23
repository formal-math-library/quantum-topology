import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ClassicalPrefix
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ClassicalSector

/-!
# Stabilisers of the classical sector

Tensor products of equivariant operators that are the same at all middle places, sums of such
products over a set of colourings of the middle that the exchanges permute and the projection
words of prefixes inside the first block commute with all that the definition of a stabiliser
asks. So they are stabilisers once they fix the inserted vectors.

## Main results

* `Canon.FiniteType.KZ.map_middleInsert`
* `Canon.FiniteType.KZ.isSectorStabiliser_sum_map`, `Canon.FiniteType.KZ.isSectorStabiliser_map`
* `Canon.FiniteType.KZ.isSectorStabiliser_prefixWord`
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open SerreAlgebra

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {Y V : Type} [AddCommGroup Y]
  [Module ℂ Y] [AddCommGroup V] [Module ℂ V] {p n b : ℕ} {ι : V →ₗ[ℂ] Y}

/-- An inserted pure tensor is a pure tensor. -/
theorem middleInsert_tprod (x : Fin p → Y) (u : Fin n → V) (c : Fin b → Y) :
    middleInsert ι (PiTensorProduct.tprod ℂ c)
        (PiTensorProduct.tprod ℂ x ⊗ₜ PiTensorProduct.tprod ℂ u) =
      PiTensorProduct.tprod ℂ (Fin.append (Fin.append x fun j => ι (u j)) c) := by
  simp only [middleInsert_apply, LinearMap.lTensor_tmul, PiTensorProduct.map_tprod,
    ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]

/-- A family that is trivial outside the middle acts in the middle of an inserted tensor. -/
theorem map_middleInsert {f : Fin (p + n + b) → Module.End ℂ Y} {f' : Fin n → Module.End ℂ V}
    (hl : ∀ a, f (Fin.castAdd b (Fin.castAdd n a)) = 1) (hr : ∀ a, f (Fin.natAdd (p + n) a) = 1)
    (hm : ∀ j, f (midPlace p b j) ∘ₗ ι = ι ∘ₗ f' j) (c : ⨂[ℂ] _ : Fin b, Y)
    (x : ⨂[ℂ] _ : Fin p, Y) (u : ⨂[ℂ] _ : Fin n, V) :
    PiTensorProduct.map f (middleInsert ι c (x ⊗ₜ u)) =
      middleInsert ι c (x ⊗ₜ PiTensorProduct.map f' u) := by
  induction c using PiTensorProduct.induction_on with
  | smul_tprod r cs =>
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r' xs =>
      induction u using PiTensorProduct.induction_on with
      | smul_tprod r'' us =>
        have hc : ∀ z : (⨂[ℂ] _ : Fin p, Y) ⊗[ℂ] (⨂[ℂ] _ : Fin n, V), middleInsert ι
            (r • PiTensorProduct.tprod ℂ cs) z =
            r • middleInsert ι (PiTensorProduct.tprod ℂ cs) z := fun z => by
          simp only [middleInsert_apply, TensorProduct.tmul_smul, map_smul]
        simp only [hc, map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        simp only [middleInsert_tprod, PiTensorProduct.map_tprod]
        congr 4
        funext a
        induction a using Fin.addCases with
        | left a =>
          induction a using Fin.addCases with
          | left a => simp [hl]
          | right j =>
            rw [Fin.append_left, Fin.append_right, Fin.append_left, Fin.append_right]
            exact LinearMap.congr_fun (hm j) (us j)
        | right a => simp [hr]
      | add u u' hu hu' => simp only [TensorProduct.tmul_add, map_add, hu, hu']
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | add c c' hc hc' =>
    simp only [middleInsert_apply, TensorProduct.tmul_add, map_add] at hc hc' ⊢
    rw [hc, hc']

variable [LieRingModule (D.lieAlgebra ℂ) Y] [LieModule ℂ (D.lieAlgebra ℂ) Y]
  {Q : Module.End ℂ (⨂[ℂ] _ : Fin n, V)} {x₀ : ⨂[ℂ] _ : Fin p, Y} {c₀ : ⨂[ℂ] _ : Fin b, Y}

/-- A sum of products of equivariant operators permuted by the middle exchanges is a stabiliser
once it fixes the inserted vectors. -/
theorem isSectorStabiliser_sum_map {J : Type*} (F : Finset J)
    (f : J → Fin (p + n + b) → Module.End ℂ Y)
    (he : ∀ r a (x : D.lieAlgebra ℂ) y, f r a ⁅x, y⁆ = ⁅x, f r a y⁆)
    (hs : ∀ (i : Fin (n - 1)) (i' : Fin (p + n + b - 1)), (i' : ℕ) = p + i →
      ∑ r ∈ F, PiTensorProduct.map (fun a => f r (placeSwap i' a)) =
        ∑ r ∈ F, PiTensorProduct.map (f r))
    (hfix : ∀ u, (∑ r ∈ F, PiTensorProduct.map (f r)) (middleInsert ι c₀ (x₀ ⊗ₜ Q u)) =
      middleInsert ι c₀ (x₀ ⊗ₜ Q u)) :
    IsSectorStabiliser D ι Q x₀ c₀ (∑ r ∈ F, PiTensorProduct.map (f r)) where
  commute_block x := Commute.sum_left _ _ _ fun r _ => Commute.sum_right _ _ _ fun a _ =>
    map_commute_placeLie (he r a) x
  commute_middle j x := Commute.sum_left _ _ _ fun r _ => map_commute_placeLie (he r _) x
  commute_exchange i i' h := by
    refine Commute.symm ?_
    rw [Commute, SemiconjBy, Finset.mul_sum,
      Finset.sum_congr rfl fun r _ => exchange_mul_map i' (f r), ← Finset.sum_mul, hs i i' h]
  fix := hfix

/-- A product of equivariant operators, the same at all middle places, is a stabiliser once it
fixes the inserted vectors. -/
theorem isSectorStabiliser_map (f : Fin (p + n + b) → Module.End ℂ Y)
    (he : ∀ a (x : D.lieAlgebra ℂ) y, f a ⁅x, y⁆ = ⁅x, f a y⁆)
    (hf : ∀ j j' : Fin n, f (midPlace p b j) = f (midPlace p b j'))
    (hfix : ∀ u, PiTensorProduct.map f (middleInsert ι c₀ (x₀ ⊗ₜ Q u)) =
      middleInsert ι c₀ (x₀ ⊗ₜ Q u)) :
    IsSectorStabiliser D ι Q x₀ c₀ (PiTensorProduct.map f) := by
  have h := isSectorStabiliser_sum_map (D := D) (ι := ι) (Q := Q) (x₀ := x₀) (c₀ := c₀)
    {()} (fun _ => f) (fun _ => he) (fun i i' h => ?_) fun u => by simpa using hfix u
  · simpa using h
  · have hi := i.isLt
    have hl : BraidGroup.left i' = midPlace p b (BraidGroup.left i) :=
      Fin.ext (by simp [BraidGroup.left, midPlace, h])
    have hr : BraidGroup.right i' = midPlace p b (BraidGroup.right i) :=
      Fin.ext (by simp [BraidGroup.right, midPlace, h]; omega)
    simp only [Finset.sum_singleton]
    congr 1
    funext a
    simp only [placeSwap, Equiv.swap_apply_def, hl, hr]
    split_ifs with h₁ h₂
    · rw [h₁]; exact hf _ _
    · rw [h₂]; exact hf _ _
    · rfl

/-- An operator at a place outside the middle is a stabiliser once it fixes the inserted
vectors. -/
theorem isSectorStabiliser_colourAt {A : Module.End ℂ Y} {j : ℕ}
    (hA : ∀ (x : D.lieAlgebra ℂ) y, A ⁅x, y⁆ = ⁅x, A y⁆) (hj : j < p ∨ p + n ≤ j)
    (hfix : ∀ u, colourAt (p + n + b) A j (middleInsert ι c₀ (x₀ ⊗ₜ Q u)) =
      middleInsert ι c₀ (x₀ ⊗ₜ Q u)) :
    IsSectorStabiliser D ι Q x₀ c₀ (colourAt (p + n + b) A j) :=
  isSectorStabiliser_map _ (fun a x y => by split_ifs <;> simp [hA])
    (fun i i' => by
      rw [if_neg (by simp [midPlace]; omega), if_neg (by simp [midPlace]; omega)]) hfix

variable [FiniteDimensional ℂ Y] {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {ℏ : ℂ} {R : Type}
  [Fintype R] {π : Option R → Module.End ℂ Y}
  {B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin (p + n + b), Y)} {s : ℕ → Finset (I → ℤ)}
  {θ : ∀ m, (Fin m → R) → (I → ℤ) → ℂ} {m : ℕ} {ν : I → ℤ}

/-- The word of a prefix inside the first block is a stabiliser once it fixes the inserted
vectors. -/
theorem isSectorStabiliser_prefixWord (hq : IsQuasitriangularTensor t)
    (hinv : ∀ z, TensorProduct.map (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) LinearMap.id t +
      TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) t = 0)
    (hℏ : ℏ ∈ braidDomain Y (p + n + b) t)
    (hB : ∀ (i : ℕ) (h : i < p + n + b - 1), B i = assocBraid Y t ⟨i, h⟩ ℏ)
    (hπ : ∀ c (x : D.lieAlgebra ℂ) y, π c ⁅x, y⁆ = ⁅x, π c y⁆) (hm : m + 1 ≤ p)
    (hfix : ∀ u, prefixWord s θ (B 0 * B 0) (fun i => B (i + 1))
        (fun r j => colourAt (p + n + b) (π (some r)) (j + 1)) m ν
        (middleInsert ι c₀ (x₀ ⊗ₜ Q u)) = middleInsert ι c₀ (x₀ ⊗ₜ Q u)) :
    IsSectorStabiliser D ι Q x₀ c₀ (prefixWord s θ (B 0 * B 0) (fun i => B (i + 1))
      (fun r j => colourAt (p + n + b) (π (some r)) (j + 1)) m ν) := by
  have hm' : m + 1 ≤ p + n + b := by omega
  have hmem : ∀ a : Fin (p + n + b), a ∈ ({a | (a : ℕ) < m + 1} : Finset (Fin (p + n + b))) →
      (a : ℕ) < p := fun a ha => by simp at ha; omega
  have hcol : ∀ r j (a : Fin (p + n + b)) x,
      Commute (placeLie (D.lieAlgebra ℂ) Y a x) (colourAt (p + n + b) (π (some r)) j) :=
    fun r j a x => (map_commute_placeLie (fun x y => by split_ifs <;> simp [hπ]) x).symm
  refine ⟨fun x => (commute_prefixWord hq hℏ hB hm' (commute_innerSum_blockLie hinv
    (fun a ha => by simpa [prefixPlaces] using hmem a ha) x).symm fun r j _ =>
      Commute.sum_left _ _ _ fun a _ => hcol r _ a x).symm, fun j x =>
    (commute_prefixWord hq hℏ hB hm' (commute_innerSum_of_forall fun a ha y => ?_)
      fun r k _ => hcol r _ _ x).symm, fun i i' h =>
    (commute_prefixWord hq hℏ hB hm' (commute_innerSum_of_forall fun a ha y => ?_)
      fun r j hj => ?_).symm, hfix⟩
  · exact commute_placeLie _ _ (Fin.ne_of_val_ne (by simp [midPlace]; have := hmem a ha; omega))
      x y
  · rw [Commute, SemiconjBy, placeLie_apply, exchange_mul_placeEnd,
      Equiv.swap_apply_of_ne_of_ne]
    · exact Fin.ne_of_val_ne (by simp [BraidGroup.left, h]; have := hmem a ha; omega)
    · exact Fin.ne_of_val_ne (by simp [BraidGroup.right, h]; have := hmem a ha; omega)
  · rw [Commute, SemiconjBy, colourAt, exchange_mul_map]
    congr 2
    funext a
    simp only [placeSwap, Equiv.swap_apply_def, BraidGroup.left, BraidGroup.right]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

end Canon.FiniteType.KZ

end
