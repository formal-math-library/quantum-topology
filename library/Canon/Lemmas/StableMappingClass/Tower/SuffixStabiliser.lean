/-
Automorphisms fixing the surface word and the last handles come from the first handles.
-/
import Canon.Lemmas.StableMappingClass.Boundaries.Cut
import Canon.Lemmas.StableMappingClass.Closing.Protected.Deriv
import Canon.Lemmas.StableMappingClass.Tower.StandardChain

/-!
# The stabiliser of the last handles

An automorphism that fixes the surface word and the generators of the handles `≥ h` fixes the
word of the first `h` handles and preserves their free factor: the Fox derivatives at the last
handles commute with it, and an element on which they vanish lies in the factor.  So it is the
extension of an automorphism of the first `h` handles fixing their word.

## Main results

* `StableMappingClass.Tower.exists_eq_ext_castLE`.
-/

open scoped commutatorElement
open MonoidAlgebra Surface Surface.Johnson
open StableMappingClass.Handles StableMappingClass.Closing
open StableMappingClass.Boundaries (cosetAction)

noncomputable section

namespace StableMappingClass.Tower

variable {g h : ℕ} (hle : h ≤ g)

/-- The Fox derivative at a generator. -/
def foxAt (x : Fin g ⊕ Fin g) (w : FreeGroup (Fin g ⊕ Fin g)) :
    MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)) :=
  freeDeriv (Pi.single x 1) w

/-- The product rule of the Fox derivative. -/
theorem foxAt_mul (x : Fin g ⊕ Fin g) (u w : FreeGroup (Fin g ⊕ Fin g)) :
    foxAt x (u * w) = foxAt x u + single u 1 * foxAt x w :=
  freeDeriv_mul _ u w

/-- `foxAt x` is the Fox derivative at `x` of the free calculus. -/
theorem foxAt_eq_foxDerivative (x : Fin g ⊕ Fin g) (w : FreeGroup (Fin g ⊕ Fin g)) :
    foxAt x w = FreeGroup.foxDerivativeB x (MonoidAlgebra.of ℤ _ w) := by
  rw [foxAt, freeDeriv_eq_sum_foxDerivative, Finset.sum_eq_single x] <;> simp +contextual

/-- The Fox derivative at a later generator kills the first handles. -/
theorem foxAt_incl {x : Fin g ⊕ Fin g} (hx : h ≤ (Sum.elim id id x : Fin g).1)
    (w : FreeGroup (Fin h ⊕ Fin h)) : foxAt x (Handles.incl (Fin.castLEOrderEmb hle) w) = 0 := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [foxAt]
  | of y =>
    rw [incl_castLE_of, foxAt, freeDeriv_of, Pi.single_eq_of_ne]
    rintro rfl
    rcases y with i | i <;> exact absurd hx (not_le.2 i.isLt)
  | inv_of y hy => rw [foxAt] at hy ⊢; rw [map_inv, freeDeriv_inv, hy, mul_zero, neg_zero]
  | mul u w hu hw => rw [map_mul, foxAt_mul, hu, hw, mul_zero, add_zero]

/-- An element whose derivatives at the later generators vanish lies in the first handles. -/
theorem mem_range_incl_of_foxAt_eq_zero {u : FreeGroup (Fin g ⊕ Fin g)}
    (hu : ∀ x, h ≤ (Sum.elim id id x : Fin g).1 → foxAt x u = 0) :
    u ∈ (Handles.incl (Fin.castLEOrderEmb hle)).range := by
  set L := (Handles.incl (Fin.castLEOrderEmb hle)).range
  let ρ := MonoidAlgebra.lift ℤ (Module.End ℤ (FreeGroup (Fin g ⊕ Fin g) ⧸ L →₀ ℤ))
    (FreeGroup (Fin g ⊕ Fin g)) (cosetAction L)
  let Δ : FreeGroup (Fin g ⊕ Fin g) → (FreeGroup (Fin g ⊕ Fin g) ⧸ L →₀ ℤ) := fun v =>
    Finsupp.single (QuotientGroup.mk v : FreeGroup (Fin g ⊕ Fin g) ⧸ L) 1 -
      Finsupp.single (QuotientGroup.mk 1 : FreeGroup (Fin g ⊕ Fin g) ⧸ L) 1
  have hρ : ∀ v, ρ (single v 1) = cosetAction L v := fun v => by
    simp [ρ, MonoidAlgebra.lift_single]
  have hΔ : ∀ v w, Δ (v * w) = Δ v + cosetAction L v (Δ w) := fun v w => by
    simp only [Δ, map_sub]
    simp [cosetAction]
  let high : Finset (Fin g ⊕ Fin g) :=
    Finset.univ.filter fun x => h ≤ (Sum.elim id id x : Fin g).1
  let Ω : FreeGroup (Fin g ⊕ Fin g) → (FreeGroup (Fin g ⊕ Fin g) ⧸ L →₀ ℤ) := fun v =>
    ∑ x ∈ high, ρ (foxAt x v) (Δ (FreeGroup.of x))
  have hΩ : ∀ v w, Ω (v * w) = Ω v + cosetAction L v (Ω w) := fun v w => by
    simp [Ω, foxAt_mul, map_add, Finset.sum_add_distrib, hρ]
  have hΩ1 : Ω 1 = 0 := by simp [Ω, foxAt]
  have hΔ1 : Δ 1 = 0 := sub_self _
  have hinv : ∀ v, Ω v = Δ v → Ω v⁻¹ = Δ v⁻¹ := fun v hv => by
    have h1 := hΩ v⁻¹ v
    have h2 := hΔ v⁻¹ v
    rw [inv_mul_cancel, hv, hΩ1] at h1
    rw [inv_mul_cancel, hΔ1] at h2
    exact add_right_cancel (h1.symm.trans h2)
  have heq : Ω u = Δ u := by
    suffices ∀ v, Ω v = Δ v from this u
    intro v
    induction v using FreeGroup.induction_on with
    | C1 => exact hΩ1.trans hΔ1.symm
    | of x =>
      by_cases hx : h ≤ (Sum.elim id id x : Fin g).1
      · simp only [Ω, foxAt, freeDeriv_of]
        rw [Finset.sum_eq_single_of_mem x (by simp [high, hx]) fun y _ hy => by
          rw [Pi.single_eq_of_ne (Ne.symm hy)]; simp]
        simp [MonoidAlgebra.one_def, hρ]
      · have hmem : FreeGroup.of x ∈ L := by
          rcases x with j | j
          · exact ⟨FreeGroup.of (Sum.inl ⟨j, not_le.1 hx⟩), incl_castLE_of hle _⟩
          · exact ⟨FreeGroup.of (Sum.inr ⟨j, not_le.1 hx⟩), incl_castLE_of hle _⟩
        have hz : Δ (FreeGroup.of x) = 0 := by
          simp only [Δ]
          rw [show ((FreeGroup.of x : FreeGroup (Fin g ⊕ Fin g)) :
              FreeGroup (Fin g ⊕ Fin g) ⧸ L) = ↑(1 : FreeGroup (Fin g ⊕ Fin g)) from
            QuotientGroup.eq.2 (by simpa using hmem), sub_self]
        rw [hz]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : x ≠ y := fun e => hx (e ▸ (Finset.mem_filter.1 hy).2)
        simp [foxAt, Pi.single_eq_of_ne hne]
    | inv_of x hx => exact hinv _ hx
    | mul v w hv hw => rw [hΩ, hΔ, hv, hw]
  have h0 : Ω u = 0 := Finset.sum_eq_zero fun x hx => by
    rw [hu x (Finset.mem_filter.1 hx).2, map_zero]
    rfl
  have h' : (↑u : FreeGroup (Fin g ⊕ Fin g) ⧸ L) = ↑(1 : FreeGroup (Fin g ⊕ Fin g)) :=
    Finsupp.single_left_injective one_ne_zero (sub_eq_zero.1 (heq.symm.trans h0))
  simpa using QuotientGroup.eq.1 h'

/-- The subgroup generated by the generators of the handles `≥ h`. -/
def laterHandles (g h : ℕ) : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
  Subgroup.closure (FreeGroup.of '' {x | h ≤ (Sum.elim id id x : Fin g).1})

/-- What is passed over by the first handles lies in the later ones. -/
theorem skip_castLE_mem : ∀ m, skip (Fin.castLEOrderEmb hle) m ∈ laterHandles g h := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [skip]
    refine mul_mem ih ?_
    split_ifs with hm hr
    · exact one_mem _
    · have hj : h ≤ m := by
        by_contra hc
        exact hr ⟨⟨m, not_le.1 hc⟩, Fin.ext rfl⟩
      have ha : genA (⟨m, hm⟩ : Fin g) ∈ laterHandles g h :=
        Subgroup.subset_closure ⟨_, hj, rfl⟩
      have hb : genB (⟨m, hm⟩ : Fin g) ∈ laterHandles g h :=
        Subgroup.subset_closure ⟨_, hj, rfl⟩
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
    · exact one_mem _

variable {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hθ : θ ∈ wordStabilizer g)
  (hfix : ∀ j : Fin g, h ≤ j.1 → θ (genA j) = genA j ∧ θ (genB j) = genB j)

include hfix in
/-- The later handles are fixed pointwise. -/
theorem map_eq_self_of_mem_laterHandles {v : FreeGroup (Fin g ⊕ Fin g)}
    (hv : v ∈ laterHandles g h) :
    θ v = v := by
  induction hv using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨y, hy, rfl⟩ := hv
    rcases y with j | j
    exacts [(hfix j hy).1, (hfix j hy).2]
  | one => simp
  | mul u w _ _ hu hw => rw [map_mul, hu, hw]
  | inv u _ hu => rw [map_inv, hu]

include hfix in
/-- The later handles and the derivatives on them are fixed. -/
theorem map_foxAt_of_mem {v : FreeGroup (Fin g ⊕ Fin g)} (hv : v ∈ laterHandles g h)
    (x : Fin g ⊕ Fin g) :
    MonoidAlgebra.mapDomainRingEquiv ℤ θ (foxAt x v) = foxAt x v := by
  induction hv using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨y, hy, rfl⟩ := hv
    simp only [foxAt, freeDeriv_of]
    rcases eq_or_ne y x with rfl | hne
    · rw [Pi.single_eq_same]; exact map_one _
    · rw [Pi.single_eq_of_ne hne]; exact map_zero _
  | one => simp [foxAt]
  | mul u w hu' _ hu hw =>
    rw [foxAt_mul, map_add, map_mul, hu, hw]
    simp [map_eq_self_of_mem_laterHandles hfix hu']
  | inv u hu' hu =>
    rw [foxAt] at hu ⊢
    rw [freeDeriv_inv, map_neg, map_mul, hu]
    simp [map_eq_self_of_mem_laterHandles hfix hu']

include hθ hfix in
/-- The word of the first handles is fixed. -/
theorem map_incl_surfaceRelator :
    θ (Handles.incl (Fin.castLEOrderEmb hle) (surfaceRelator h)) =
      Handles.incl (Fin.castLEOrderEmb hle) (surfaceRelator h) := by
  have hR : surfaceRelator g = Handles.incl (Fin.castLEOrderEmb hle) (surfaceRelator h) *
      skip (Fin.castLEOrderEmb hle) g := by
    rw [← prefixWord_self, prefixWord_eq _ g le_rfl, countBelow_self, prefixWord_self]
  have h1 : θ (surfaceRelator g) = surfaceRelator g := MulAction.mem_stabilizer_iff.1 hθ
  rw [hR, map_mul, map_eq_self_of_mem_laterHandles hfix (skip_castLE_mem hle g)] at h1
  exact mul_right_cancel h1

include hle hθ hfix in
/-- The derivatives at the later generators commute with the automorphism. -/
theorem foxAt_map {x : Fin g ⊕ Fin g} (hx : h ≤ (Sum.elim id id x : Fin g).1)
    (w : FreeGroup (Fin g ⊕ Fin g)) :
    foxAt x (θ w) = MonoidAlgebra.mapDomainRingEquiv ℤ θ (foxAt x w) := by
  let Φ := MonoidAlgebra.mapDomainRingEquiv ℤ θ
  let D : FreeGroup (Fin g ⊕ Fin g) → MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)) :=
    fun v => Φ.symm (foxAt x (θ v)) - foxAt x v
  have hD : ∀ u v, D (u * v) = D u + single u 1 * D v := fun u v => by
    have hs : Φ.symm (single (θ u) 1) = single u 1 := by
      rw [RingEquiv.symm_apply_eq]; simp [Φ]
    simp only [D, map_mul, foxAt_mul, map_add, hs, mul_sub]
    abel
  have hfR : Φ (foxAt x (surfaceRelator g)) = foxAt x (surfaceRelator g) := by
    rw [← prefixWord_self, prefixWord_eq (Fin.castLEOrderEmb hle) g le_rfl, countBelow_self,
      prefixWord_self, foxAt_mul, foxAt_incl hle hx, zero_add, map_mul,
      map_foxAt_of_mem hfix (skip_castLE_mem hle g) x]
    simp [Φ, map_incl_surfaceRelator hle hθ hfix]
  have hz := StableMappingClass.FreeModel.eq_zero_of_map_surfaceRelator D hD (by
    simp only [D]
    rw [show θ (surfaceRelator g) = surfaceRelator g from MulAction.mem_stabilizer_iff.1 hθ,
      sub_eq_zero, RingEquiv.symm_apply_eq]
    exact hfR.symm) w
  exact (RingEquiv.symm_apply_eq Φ).1 (sub_eq_zero.1 hz)

/-- The inclusion of the first handles is injective. -/
theorem incl_castLE_injective :
    Function.Injective (Handles.incl (Fin.castLEOrderEmb hle)) := by
  have e : Handles.incl (Fin.castLEOrderEmb hle) =
      FreeGroup.map (Sum.map (Fin.castLE hle) (Fin.castLE hle)) :=
    FreeGroup.ext_hom _ _ fun x => by rw [incl_castLE_of, FreeGroup.map.of]
  rw [e]
  exact FreeGroup.map_injective (Sum.map_injective.2
    ⟨Fin.castLE_injective hle, Fin.castLE_injective hle⟩)

include hθ hfix in
/-- The factor of the first handles is preserved. -/
theorem map_incl_mem (w : FreeGroup (Fin h ⊕ Fin h)) :
    θ (Handles.incl (Fin.castLEOrderEmb hle) w) ∈
      (Handles.incl (Fin.castLEOrderEmb hle)).range :=
  mem_range_incl_of_foxAt_eq_zero hle fun x hx => by
    rw [foxAt_map hle hθ hfix hx, foxAt_incl hle hx, map_zero]

include hle hθ hfix in
/-- **The stabiliser of the last handles.** -/
theorem exists_eq_ext_castLE :
    ∃ α ∈ wordStabilizer h, ext (Fin.castLEOrderEmb hle) α = θ := by
  have hθ' : θ⁻¹ ∈ wordStabilizer g := inv_mem hθ
  have hfix' : ∀ j : Fin g, h ≤ j.1 → θ⁻¹ (genA j) = genA j ∧ θ⁻¹ (genB j) = genB j := by
    intro j hj
    simp only [MulAut.inv_apply, MulEquiv.symm_apply_eq]
    exact ⟨(hfix j hj).1.symm, (hfix j hj).2.symm⟩
  let ι := Handles.incl (Fin.castLEOrderEmb hle)
  let r := MonoidHom.ofInjective (incl_castLE_injective hle)
  let f : ∀ φ : MulAut (FreeGroup (Fin g ⊕ Fin g)), (∀ w, φ (ι w) ∈ ι.range) →
      FreeGroup (Fin h ⊕ Fin h) →* FreeGroup (Fin h ⊕ Fin h) := fun φ hφ =>
    r.symm.toMonoidHom.comp ((φ.toMonoidHom.comp ι).codRestrict ι.range hφ)
  have hf : ∀ φ hφ w, ι (f φ hφ w) = φ (ι w) := fun φ hφ w =>
    congrArg Subtype.val (r.apply_symm_apply ⟨φ (ι w), hφ w⟩)
  let α : MulAut (FreeGroup (Fin h ⊕ Fin h)) :=
    (f θ (map_incl_mem hle hθ hfix)).toMulEquiv (f θ⁻¹ (map_incl_mem hle hθ' hfix'))
      (MonoidHom.ext fun w => incl_castLE_injective hle (by
        change ι _ = ι _
        rw [MonoidHom.comp_apply, hf, hf, MulAut.inv_apply, MulEquiv.symm_apply_apply]
        rfl))
      (MonoidHom.ext fun w => incl_castLE_injective hle (by
        change ι _ = ι _
        rw [MonoidHom.comp_apply, hf, hf, MulAut.inv_apply, MulEquiv.apply_symm_apply]
        rfl))
  have hα : ∀ w, ι (α w) = θ (ι w) := hf θ (map_incl_mem hle hθ hfix)
  refine ⟨α, MulAction.mem_stabilizer_iff.2 (incl_castLE_injective hle
    ((hα _).trans (map_incl_surfaceRelator hle hθ hfix))), ?_⟩
  refine (eq_ext _ (fun y => ?_) fun x hx => ?_).symm
  · rw [← incl_of, hα]
  · have hj : h ≤ (Sum.elim id id x : Fin g).1 := by
      by_contra hc
      exact hx ⟨⟨_, not_le.1 hc⟩, Fin.ext rfl⟩
    rcases x with j | j
    exacts [(hfix j hj).1, (hfix j hj).2]

end StableMappingClass.Tower
