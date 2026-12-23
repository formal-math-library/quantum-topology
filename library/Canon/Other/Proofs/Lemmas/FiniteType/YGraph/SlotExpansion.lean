import Canon.Other.Proofs.Lemmas.Braid.Word.ShiftPerm
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.BlockTrack
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotReduction

/-!
# Brackets of slots as alternating sums over the sets of slots

A bracket of slots is an alternating sum, over the sets of slots, of the classes of a braid
followed by the Borromean braid in the slots of the set. The Borromean braid may be replaced by a
conjugate of itself or of its inverse.

## Main definitions

* `Canon.BraidGroup.blockBraid`: braids of three strands put in the slots.
* `Canon.BraidGroup.slotSum`: the alternating sum.

## Main results

* `Canon.BraidGroup.slotBrackets_subset_of_slotSum_mem`
* `Canon.BraidGroup.blockBraid_mem_commutator`
-/

noncomputable section

open scoped commutatorElement
open MonoidAlgebra (of)

namespace Canon.BraidGroup

variable {N n d : ℕ}

/-- Braids supported in disjoint blocks commute. -/
theorem commute_shift_shift {a b m : ℕ} (ha : a + m ≤ N) (hb : b + m ≤ N) (h : a + m ≤ b)
    (x y : BraidGroup m) : Commute (shift a ha x) (shift b hb y) := by
  have key : ∀ i : Fin (m - 1), Commute (shift a ha (σ i)) (shift b hb y) := fun i => by
    have commute : ∀ j : Fin (m - 1), Commute (shift a ha (σ i)) (shift b hb (σ j)) := fun j => by
      rw [shift_σ, shift_σ]
      exact commute_σ (Or.inl (show a + i + 2 ≤ b + j by omega))
    induction y using induction_on with
    | one => simp
    | σ_mul j β hβ =>
      rw [map_mul]
      exact (commute j).mul_right hβ
    | inv_σ_mul j β hβ =>
      rw [map_mul, map_inv]
      exact (commute j).inv_right.mul_right hβ
  induction x using induction_on with
  | one => simp
  | σ_mul i β hβ =>
    rw [map_mul]
    exact (key i).mul_left hβ
  | inv_σ_mul i β hβ =>
    rw [map_mul, map_inv]
    exact (key i).inv_left.mul_left hβ

/-- Braids of three strands put in the blocks of three positions from `n` on. -/
def blockBraid : ∀ {d : ℕ} (n : ℕ), n + 3 * d ≤ N → (Fin d → BraidGroup 3) → BraidGroup N
  | 0, _, _, _ => 1
  | _ + 1, n, h, f => shift n (by omega) (f 0) * blockBraid (n + 3) (by omega) fun k => f k.succ

theorem commute_shift_blockBraid {a : ℕ} (ha : a + 3 ≤ N) (x : BraidGroup 3) :
    ∀ {d : ℕ} (n : ℕ) (h : n + 3 * d ≤ N) (_ : a + 3 ≤ n) (f : Fin d → BraidGroup 3),
      Commute (shift a ha x) (blockBraid n h f) := by
  intro d
  induction d with
  | zero => intro n h _ f; simp [blockBraid]
  | succ d ih =>
    intro n h hn f
    exact (commute_shift_shift ha _ hn x _).mul_right (ih (n + 3) _ (by omega) _)

theorem blockBraid_mul (h : n + 3 * d ≤ N) (f g : Fin d → BraidGroup 3) :
    blockBraid n h (f * g) = blockBraid n h f * blockBraid n h g := by
  induction d generalizing n with
  | zero => simp [blockBraid]
  | succ d ih =>
    simp only [blockBraid, Pi.mul_apply, map_mul]
    rw [show (fun k : Fin d => f k.succ * g k.succ) =
      (fun k => f k.succ) * fun k => g k.succ from rfl, ih]
    rw [mul_assoc, ← mul_assoc (shift _ _ (g 0)),
      (commute_shift_blockBraid (show n + 3 ≤ N by omega) (g 0) (n + 3) _ le_rfl _).eq]
    simp only [mul_assoc]

@[simp]
theorem blockBraid_one (h : n + 3 * d ≤ N) : blockBraid n h 1 = 1 := by
  induction d generalizing n with
  | zero => simp [blockBraid]
  | succ d ih => simpa [blockBraid, Pi.one_def] using ih (n := n + 3) (by omega)

theorem blockBraid_inv (h : n + 3 * d ≤ N) (f : Fin d → BraidGroup 3) :
    blockBraid n h f⁻¹ = (blockBraid n h f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← blockBraid_mul, inv_mul_cancel, blockBraid_one]

theorem ofWord_blocksWord (h : n + 3 * d ≤ N) (W : Fin d → BraidWord 3) :
    ofWord (BraidWord.blocksWord n h W) = blockBraid n h fun k => ofWord (W k) := by
  induction d generalizing n with
  | zero => simp [BraidWord.blocksWord, blockBraid, ofWord]
  | succ d ih =>
    simp only [BraidWord.blocksWord, blockBraid, ofWord_append,
      SlicedTangle.ofWord_shiftWord]
    rw [ih]

theorem shift_mem_commutator {a : ℕ} (ha : a + 3 ≤ N) {x : BraidGroup 3}
    (hx : x ∈ ⁅pureBraidGroup 3, pureBraidGroup 3⁆) :
    shift a ha x ∈ ⁅pureBraidGroup N, pureBraidGroup N⁆ := by
  have hle : (pureBraidGroup 3).map (shift a ha) ≤ pureBraidGroup N := by
    rintro _ ⟨y, hy, rfl⟩
    exact shift_mem_pureBraidGroup ha hy
  refine Subgroup.commutator_mono hle hle ?_
  rw [← Subgroup.map_commutator]
  exact Subgroup.mem_map_of_mem _ hx

/-- Commutators of pure braids put in blocks give commutators of pure braids. -/
theorem blockBraid_mem_commutator (h : n + 3 * d ≤ N) {f : Fin d → BraidGroup 3}
    (hf : ∀ k, f k ∈ ⁅pureBraidGroup 3, pureBraidGroup 3⁆) :
    blockBraid n h f ∈ ⁅pureBraidGroup N, pureBraidGroup N⁆ := by
  induction d generalizing n with
  | zero => exact one_mem _
  | succ d ih => exact mul_mem (shift_mem_commutator _ (hf 0)) (ih _ fun k => hf _)

theorem boxAt_eq_shift {a : ℕ} (h : a + 3 ≤ N) : boxAt N a = shift a h (borromeanBraid 3) := by
  have hi : ∀ i < 2, shift a h (natGen 3 i) = natGen N (a + i) := fun i hi => by
    rw [natGen_of_lt (show i < 3 - 1 by omega), shift_σ, natGen_of_lt]
  simp [boxAt, borromeanBraid, map_commutatorElement, hi 0, hi 1]

/-- The alternating sum, over the sets `c` of slots, of the classes of `β` followed by `y` in the
slots of `c`. -/
def slotSum (n : ℕ) (h : n + 3 * d ≤ N) (φ : Fin N → ℤ) (β : BraidGroup N) (y : BraidGroup 3) :
    HomologySphereClass →₀ ℚ :=
  ∑ c : Fin d → Bool, (∏ k, if c k then (1 : ℚ) else -1) •
    closureClass (β * blockBraid n h fun k => if c k then y else 1) φ

theorem slotSum_succ (h : n + 3 * (d + 1) ≤ N) (φ : Fin N → ℤ) (β : BraidGroup N)
    (y : BraidGroup 3) :
    slotSum n h φ β y = slotSum (d := d) (n + 3) (by omega) φ (β * shift n (by omega) y) y -
      slotSum (d := d) (n + 3) (by omega) φ β y := by
  unfold slotSum
  rw [← (Fin.consEquiv fun _ : Fin (d + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_ <;>
    simp [Fin.consEquiv, Fin.prod_univ_succ, blockBraid, mul_assoc]

/-- A product of factors "braid in a slot minus one" is such a sum. -/
theorem classMap_prod_shift_sub_one (φ : Fin N → ℤ) (y : BraidGroup 3) :
    ∀ {d : ℕ} (n : ℕ) (h : n + 3 * d ≤ N) (β : BraidGroup N),
      classMap N φ (of ℚ _ β * (List.ofFn fun k : Fin d =>
        of ℚ _ (shift (n + 3 * k) (by omega) y) - 1).prod) = slotSum n h φ β y := by
  intro d
  induction d with
  | zero => intro n h β; simp [slotSum, blockBraid, classMap_single]
  | succ d ih =>
    intro n h β
    have e : (List.ofFn fun k : Fin d =>
        of ℚ (BraidGroup N) (shift (n + 3 * (k.succ : Fin (d + 1))) (by omega) y) - 1) =
        List.ofFn fun k : Fin d => of ℚ _ (shift (n + 3 + 3 * k) (by omega) y) - 1 := by
      refine congrArg List.ofFn (funext fun k => ?_)
      congr 4
      simp only [Fin.val_succ]
      ring
    rw [List.ofFn_succ, List.prod_cons, e, ← mul_assoc, mul_sub, mul_one, sub_mul, ← map_mul,
      map_sub, ih, ih, slotSum_succ]
    rfl

/-- Conjugate braids in the slots give a conjugate sum. -/
theorem slotSum_conj (h : n + 3 * d ≤ N) (φ : Fin N → ℤ) (β : BraidGroup N)
    (g y : BraidGroup 3) :
    ∃ G : BraidGroup N,
      slotSum n h φ β (g * y * g⁻¹) = slotSum n h (φ ∘ toPerm G) (G⁻¹ * β * G) y := by
  set G := blockBraid n h fun _ => g
  refine ⟨G, Finset.sum_congr rfl fun c _ => ?_⟩
  congr 1
  have e : (fun k => if c k then g * y * g⁻¹ else 1) =
      (fun _ => g) * (fun k => if c k then y else 1) * (fun _ => g)⁻¹ := funext fun k => by
    simp only [Pi.mul_apply, Pi.inv_apply]
    split_ifs <;> simp
  rw [e, blockBraid_mul, blockBraid_mul, blockBraid_inv,
    ← closureClass_conj (β * (G * _ * G⁻¹)) G φ]
  congr 1
  simp [mul_assoc, G]

/-- The inverse braid in the slots gives the sum up to sign. -/
theorem slotSum_inv (h : n + 3 * d ≤ N) (φ : Fin N → ℤ) (β : BraidGroup N) (y : BraidGroup 3) :
    slotSum n h φ β y =
      (-1 : ℚ) ^ d • slotSum n h φ (β * blockBraid n h fun _ => y) y⁻¹ := by
  rw [slotSum, slotSum, Finset.smul_sum,
    ← (⟨fun c k => !c k, fun c k => !c k, fun c => funext fun k => Bool.not_not _,
      fun c => funext fun k => Bool.not_not _⟩ : (Fin d → Bool) ≃ (Fin d → Bool)).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul, mul_assoc, ← blockBraid_mul]
  congr 1
  · rw [← Fin.prod_const d (-1 : ℚ), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    cases hc : c k <;> simp [hc]
  · refine congrArg (fun f => closureClass (β * blockBraid n h f) φ) (funext fun k => ?_)
    cases hc : c k <;> simp [hc]

/-- The signs and the sets of slots in the convention of alternating sums of surgeries. -/
theorem slotSum_eq_sum_finset (h : n + 3 * d ≤ N) (φ : Fin N → ℤ) (β : BraidGroup N)
    (y : BraidGroup 3) :
    slotSum n h φ β y = (-1 : ℚ) ^ d • ∑ S : Finset (Fin d), (-1 : ℚ) ^ S.card •
      closureClass (β * blockBraid n h fun k => if k ∈ S then y else 1) φ := by
  rw [slotSum, Finset.smul_sum]
  let e : Finset (Fin d) ≃ (Fin d → Bool) :=
    ⟨fun S k => decide (k ∈ S), fun c => Finset.univ.filter fun k => c k = true,
      fun S => by ext k; simp, fun c => by funext k; simp⟩
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [smul_smul]
  congr 1
  · have hS : (-1 : ℚ) ^ S.card = ∏ k, if k ∈ S then -1 else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [hS, ← Fin.prod_const d (-1 : ℚ), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k ∈ S <;> simp [e, hk]
  · simp [e]

/-- If every sum with a conjugate of the Borromean braid, or of its inverse, in the slots lies in
a submodule then so do the brackets of slots. -/
theorem slotBrackets_subset_of_slotSum_mem {P : Submodule ℚ (HomologySphereClass →₀ ℚ)}
    {y : BraidGroup 3} (hy : ∃ g, y = g * borromeanBraid 3 * g⁻¹ ∨
      y = g * (borromeanBraid 3)⁻¹ * g⁻¹)
    (hP : ∀ (n N : ℕ) (h : n + 3 * d ≤ N) (φ : Fin N → ℤ) (β : BraidGroup N),
      N = n + 3 * d → slotSum n h φ β y ∈ P) :
    slotBrackets d ⊆ P := by
  rintro _ ⟨n, N, φ, β, hN, rfl⟩
  rw [slotProduct, show (List.ofFn fun k : Fin d => of ℚ (BraidGroup N) (boxAt N (n + 3 * k)) - 1) =
      List.ofFn fun k : Fin d => of ℚ _ (shift (n + 3 * k) (by omega) (borromeanBraid 3)) - 1 from
    congrArg List.ofFn (funext fun k => by rw [boxAt_eq_shift (by omega)]),
    classMap_prod_shift_sub_one φ _ n hN.ge β]
  -- the braid in the slots may be conjugated and inverted
  have conj : ∀ (x g : BraidGroup 3), (∀ φ β, slotSum n hN.ge φ β (g * x * g⁻¹) ∈ P) →
      ∀ φ β, slotSum n hN.ge φ β x ∈ P := fun x g hx φ β => by
    obtain ⟨G, e⟩ := slotSum_conj hN.ge φ β g⁻¹ (g * x * g⁻¹)
    rw [show g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x by group] at e
    exact e ▸ hx _ _
  obtain ⟨g, rfl | rfl⟩ := hy
  · exact conj _ g (fun φ β => hP n N _ φ β hN) φ β
  · rw [slotSum_inv]
    exact Submodule.smul_mem _ _ (conj _ g (fun φ β => hP n N _ φ β hN) _ _)

end Canon.BraidGroup

end
