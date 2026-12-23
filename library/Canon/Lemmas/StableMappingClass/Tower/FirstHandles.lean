/-
The free factor on the first handles and the automorphisms that fix the other handles.
-/
import Canon.Lemmas.StableMappingClass.Boundaries.Cut
import Canon.Lemmas.StableMappingClass.Tower.SuffixStabiliser

/-!
# The first handles

An automorphism that fixes the relator and the handles `≥ m` preserves the free factor on the
handles `< m`.  If it also fixes `a j`, with `j = m - 1`, it preserves the part of the factor that
does not cross that loop and moves `a j * b j * (a j)⁻¹` within its coset of it.

## Main definitions

* `StableMappingClass.Tower.firstHandles g m`, `StableMappingClass.Tower.cutFactor j`.

## Main results

* `StableMappingClass.Tower.map_mem_firstHandles`.
* `StableMappingClass.Tower.mem_cutFactor_iff`, `StableMappingClass.Tower.map_mem_cutFactor`.
-/

open Surface Surface.Johnson MonoidAlgebra
open StableMappingClass.FreeModel StableMappingClass.Boundaries

noncomputable section

namespace StableMappingClass.Tower

variable {g m : ℕ}

variable (g m) in
/-- The subgroup on the generators of the handles `< m`. -/
def firstHandles : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
  Subgroup.closure (FreeGroup.of '' {x : Fin g ⊕ Fin g | (Sum.elim id id x).1 < m})

/-- A generator of an early handle is in the factor. -/
theorem of_mem_firstHandles {x : Fin g ⊕ Fin g} (hx : (Sum.elim id id x).1 < m) :
    FreeGroup.of x ∈ firstHandles g m :=
  Subgroup.subset_closure ⟨x, hx, rfl⟩

/-- The factor is the image of the inclusion of the first handles. -/
theorem firstHandles_eq_range (hm : m ≤ g) :
    firstHandles g m = (Handles.incl (Fin.castLEOrderEmb hm)).range := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rcases x with i | i
    exacts [⟨FreeGroup.of (Sum.inl ⟨i, hx⟩), incl_castLE_of hm _⟩,
      ⟨FreeGroup.of (Sum.inr ⟨i, hx⟩), incl_castLE_of hm _⟩]
  · rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [incl_castLE_of]
    refine of_mem_firstHandles ?_
    rcases x with i | i <;> exact i.isLt

/-- An automorphism that fixes the relator and the handles `≥ m` preserves the factor on the
handles before them. -/
theorem map_mem_firstHandles (hm : m ≤ g) {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hθ : θ ∈ wordStabilizer g)
    (hfix : ∀ j : Fin g, m ≤ j.1 → θ (genA j) = genA j ∧ θ (genB j) = genB j)
    {u : FreeGroup (Fin g ⊕ Fin g)} (hu : u ∈ firstHandles g m) : θ u ∈ firstHandles g m := by
  rw [firstHandles_eq_range hm] at hu ⊢
  obtain ⟨w, rfl⟩ := hu
  exact map_incl_mem hm hθ hfix w

/-- The loop `a j b j (a j)⁻¹`. -/
def midLoop (j : Fin g) : FreeGroup (Fin g ⊕ Fin g) := genA j * genB j * (genA j)⁻¹

/-- The part of the handles `≤ j` that does not cross the loop `a j`. -/
def cutFactor (j : Fin g) : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
  firstHandles g j ⊔ Subgroup.zpowers (midLoop j * genA j * (midLoop j)⁻¹)

/-- The crossings of the middle loop. -/
theorem cut_midLoop (j : Fin g) : cut j (midLoop j) = -single (midLoop j) 1 := by
  rw [midLoop, cut_mul, cut_mul, cut_inv, cut_genA_self, cut_genB_self]
  simp only [mul_sub, mul_neg, mul_one, ← mul_assoc, monomial_mul, mul_inv_cancel,
    inv_mul_cancel_right, ← MonoidAlgebra.one_def]
  abel

/-- An element of the cut factor crosses nothing. -/
theorem cut_eq_zero_of_mem_cutFactor {j : Fin g} {u : FreeGroup (Fin g ⊕ Fin g)}
    (hu : u ∈ cutFactor j) : cut j u = 0 := by
  rw [cutFactor, firstHandles, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union] at hu
  induction hu using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨x, hx, rfl⟩ | rfl
    · rcases x with i | i
      · exact (cut_of_lt (i := j) (j := i) hx).1
      · exact (cut_of_lt (i := j) (j := i) hx).2
    · rw [cut_mul, cut_mul, cut_inv, cut_midLoop, cut_genA_self]
      simp only [mul_sub, mul_neg, neg_neg, mul_one, ← mul_assoc, monomial_mul,
        inv_mul_cancel_right]
      abel
  | one => exact cut_one j
  | mul y z _ _ hy hz => rw [cut_mul, hy, hz, mul_zero, add_zero]
  | inv y _ hy => rw [cut_inv, hy, mul_zero, neg_zero]

/-- The cut factor is the part of the handles `≤ j` without crossings. -/
theorem mem_cutFactor_iff {j : Fin g} {u : FreeGroup (Fin g ⊕ Fin g)}
    (hu : u ∈ firstHandles g (j + 1)) : u ∈ cutFactor j ↔ cut j u = 0 := by
  refine ⟨cut_eq_zero_of_mem_cutFactor, fun h0 => ?_⟩
  classical
  set H := cutFactor j
  let ρ := MonoidAlgebra.lift ℤ (Module.End ℤ (FreeGroup (Fin g ⊕ Fin g) ⧸ H →₀ ℤ))
    (FreeGroup (Fin g ⊕ Fin g)) (cosetAction H)
  let q : FreeGroup (Fin g ⊕ Fin g) → FreeGroup (Fin g ⊕ Fin g) ⧸ H := QuotientGroup.mk
  let c : FreeGroup (Fin g ⊕ Fin g) ⧸ H →₀ ℤ :=
    Finsupp.single (q (midLoop j)⁻¹) 1 - Finsupp.single (q 1) 1
  have hρ : ∀ v, ρ (single v 1) = cosetAction H v := fun v => by
    simp [ρ, MonoidAlgebra.lift_single]
  have hact : ∀ v w, cosetAction H v (Finsupp.single (q w) 1) = Finsupp.single (q (v * w)) 1 :=
    fun v w => by simp [cosetAction, q]
  let P : FreeGroup (Fin g ⊕ Fin g) → Prop := fun v =>
    ρ (cut j v) c = Finsupp.single (q v) 1 - Finsupp.single (q 1) 1
  have hmul : ∀ v w, P v → P w → P (v * w) := fun v w hv hw => by
    simp only [P] at hv hw ⊢
    rw [cut_mul, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hv, hw, hρ,
      map_sub, hact, hact, mul_one]
    abel
  have hone : P 1 := by simp [P]
  have hinv : ∀ v, P v → P v⁻¹ := fun v hv => by
    simp only [P] at hv ⊢
    rw [cut_inv, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply, hv, hρ, map_sub,
      hact, hact, mul_one, inv_mul_cancel]
    abel
  have hH : ∀ v ∈ H, P v := fun v hv => by
    simp only [P, cut_eq_zero_of_mem_cutFactor hv, map_zero, LinearMap.zero_apply]
    rw [show q v = q 1 from QuotientGroup.eq.2 (by simpa using hv), sub_self]
  have hloop : P (midLoop j) := by
    simp only [P, c, cut_midLoop, map_neg, LinearMap.neg_apply, hρ, map_sub, hact,
      mul_inv_cancel, mul_one]
    abel
  have hA : P (genA j) := by
    have := hmul _ _ (hmul _ _ (hinv _ hloop)
      (hH _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))) hloop
    simpa [mul_assoc] using this
  have hgen : ∀ v ∈ firstHandles g (j + 1), P v := fun v hv => by
    induction hv using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact hH _ (Subgroup.mem_sup_left (of_mem_firstHandles h))
      · rcases x with i | i
        · obtain rfl : i = j := Fin.ext h
          exact hA
        · obtain rfl : i = j := Fin.ext h
          have := hmul _ _ (hmul _ _ (hinv _ hA) hloop) hA
          simpa [midLoop, mul_assoc] using this
    | one => exact hone
    | mul y z _ _ hy hz => exact hmul y z hy hz
    | inv y _ hy => exact hinv y hy
  have h := hgen u hu
  simp only [P, h0, map_zero, LinearMap.zero_apply] at h
  have h' := Finsupp.single_left_injective one_ne_zero (sub_eq_zero.1 h.symm)
  simpa [q] using QuotientGroup.eq.1 h'

/-- An automorphism that fixes the relator, the handles after `j` and `a j` preserves the cut
factor and moves the middle loop within its coset. -/
theorem map_mem_cutFactor {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hθ : θ ∈ wordStabilizer g)
    {j : Fin g} (ha : θ (genA j) = genA j)
    (hfix : ∀ i : Fin g, (j : ℕ) + 1 ≤ i.1 → θ (genA i) = genA i ∧ θ (genB i) = genB i) :
    (∀ u ∈ cutFactor j, θ u ∈ cutFactor j) ∧ θ (midLoop j) * (midLoop j)⁻¹ ∈ cutFactor j := by
  have hA : genA j ∈ firstHandles g (j + 1) := of_mem_firstHandles (Nat.lt_succ_self _)
  have hB : genB j ∈ firstHandles g (j + 1) := of_mem_firstHandles (Nat.lt_succ_self _)
  have hM : midLoop j ∈ firstHandles g (j + 1) := mul_mem (mul_mem hA hB) (inv_mem hA)
  have hle : cutFactor j ≤ firstHandles g (j + 1) :=
    sup_le (Subgroup.closure_mono (Set.image_mono fun x (hx : _ < (j : ℕ)) => Nat.lt_succ_of_lt hx))
      (Subgroup.zpowers_le.2 (mul_mem (mul_mem hM hA) (inv_mem hM)))
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [mem_cutFactor_iff (map_mem_firstHandles j.isLt hθ hfix (hle hu)), cut_map hθ ha,
      cut_eq_zero_of_mem_cutFactor hu, map_zero]
  · rw [mem_cutFactor_iff (mul_mem (map_mem_firstHandles j.isLt hθ hfix hM) (inv_mem hM)), cut_mul,
      cut_inv, cut_map hθ ha, cut_midLoop, map_neg]
    simp

end StableMappingClass.Tower
