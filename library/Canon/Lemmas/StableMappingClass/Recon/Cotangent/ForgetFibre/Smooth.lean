/-
The fibre of forgetting a point over a smooth curve is a quotient of the curve.
-/
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ExtraMarkContinuity
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionClass
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Points
import Canon.Lemmas.StableMappingClass.Recon.Framed.AddPoint

/-!
# The fibre over a smooth curve

The classes over a smooth curve are the images of its points, a marked point giving the section
there; two points have one class exactly when an automorphism carries one to the other.

## Main results

* `StableMappingClass.Recon.exists_fibreMap`: the map.
-/

open Set Function StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- Over a curve without nodes and marks every class is that of a further point. -/
theorem mem_range_freeClass_of_smooth (h : 2 < 2 * g + 0) {C : StableNodalCurve g 0}
    (hC : C.nodes = 0) {D : StableNodalCurve g 1} (hD : forgetClass h (.mk D) = .mk C) :
    .mk D ∈ range (freeClass C) := by
  rcases eq_freeClass_or_contracted h hD with hx | ⟨hgen, hcard⟩
  · exact hx
  exfalso
  obtain ⟨a, r, hrS, hrb, har, haP, q, hqr, hS, ⟨j, -⟩ | ⟨-, b, hbq, -, hbP⟩⟩ :=
    exists_pair_data h hgen hcard
  · exact j.elim0
  obtain ⟨A, hA⟩ := exists_isStabilisation h D
  obtain ⟨c, hcn, -⟩ := mk_eq_mk_iff.1 ((forgetClass_eq h hA).symm.trans hD).symm
  rw [nodePairs_eq_empty hC, image_empty] at hcn
  obtain ⟨i, hid, hio, ⟨hs, hn, hm⟩ | ⟨P, rfl, -, -, -, hn, -⟩⟩ := hA
  · refine not_contracted_of_surjective hio hs hn hm hgen ?_
    rw [ncard_special_eq, hcard]
  have hqS : q ∈ otherSpecial D := by simp [hS]
  rw [← hcn, image_empty] at hn
  exact (notMem_empty s(a, b) (hn.ge
    (Or.inr ⟨a, b, r, q, hrS.2, hqS.2, hqr.symm, haP, hbP, har, hbq, rfl⟩))).elim

/-- **The fibre over a smooth curve** is its quotient by the automorphisms. -/
theorem exists_fibreMap (h : 2 < 2 * g + n) (C : StableNodalCurve g n) (hC : C.nodes = 0) :
    ∃ π : C(C.carrier, StableNodalCurve.Moduli g (n + 1)),
      range π = {z | forgetClass h z = .mk C} ∧
        (∀ x y, π x = π y ↔ ∃ σ ∈ automorphisms C, σ x = y) ∧
        ∀ (x : C.carrier) (hx : x ∉ range C.mark), π x = .mk (extraMark C hC x hx) := by
  rcases n with _ | m
  · have hfree : ∀ x : C.carrier, x ∉ range C.mark ∪ C.branchSet := fun x => by
      rintro (⟨i, -⟩ | hx)
      · exact i.elim0
      · rw [branchSet_eq_empty hC] at hx
        exact hx
    refine ⟨⟨fun x => freeClass C ⟨x, hfree x⟩, (continuous_freeClass C).comp
      (continuous_id.subtype_mk hfree)⟩, Subset.antisymm ?_ fun z hz => ?_, fun x y =>
      freeClass_eq_iff, fun x hx => ?_⟩
    rotate_right
    · exact freeClass_eq (x := ⟨x, hfree x⟩) (isPresented_self (extraMark C hC x hx))
    · rintro _ ⟨x, rfl⟩
      exact forgetClass_freeClass h _
    · obtain ⟨D, rfl⟩ := exists_mk_eq z
      obtain ⟨x, hx⟩ := mem_range_freeClass_of_smooth h hC hz
      exact ⟨x.1, hx⟩
  refine ⟨⟨extraMarkClass C, continuous_extraMarkClass hC h⟩, Subset.antisymm ?_ fun z hz =>
    exists_extraMarkClass_eq hC h hz, fun x y => ⟨fun hxy => ?_, ?_⟩, fun x hx => ?_⟩
  rotate_right
  · refine extraMarkClass_eq_mk ?_
    have h' := isPresented_self (extraMark C hC x hx)
    rwa [nodePairs_eq_empty (show (extraMark C hC x hx).nodes = 0 from hC)] at h'
  · rintro _ ⟨x, rfl⟩
    exact forgetClass_extraMarkClass hC h x
  · obtain ⟨q⟩ : Nonempty (StableNodalCurve.Moduli 0 3) :=
      ⟨.mk exists_threePointedSphere.choose⟩
    have hfree : ∀ z : C.carrier, z ∉ range C.mark → ∃ hz : z ∉ range C.mark ∪ C.branchSet,
        extraMarkClass C z = freeClass C ⟨z, hz⟩ := fun z hz => by
      obtain ⟨D, -, hD, hzD⟩ := exists_presented_extraMark hC hz h
      refine ⟨fun hz' => hz'.elim hz fun hb => ?_, hzD.trans (freeClass_eq ?_).symm⟩
      · rw [branchSet_eq_empty hC] at hb
        exact hb
      · rwa [nodePairs_eq_empty hC]
    change extraMarkClass C x = extraMarkClass C y at hxy
    by_cases hx : x ∈ range C.mark <;> by_cases hy : y ∈ range C.mark
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rw [extraMarkClass_mark C i q, extraMarkClass_mark C j q] at hxy
      exact ⟨1, Subgroup.one_mem _, by rw [eq_of_moduliSection_eq h hxy]; rfl⟩
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨D, hD, -, hyD⟩ := exists_presented_extraMark hC hy h
      rw [extraMarkClass_mark C i q, hyD] at hxy
      exact absurd hD (nodes_ne_zero_of_mk_eq_moduliSection hxy.symm)
    · obtain ⟨i, rfl⟩ := hy
      obtain ⟨D, hD, -, hxD⟩ := exists_presented_extraMark hC hx h
      rw [extraMarkClass_mark C i q, hxD] at hxy
      exact absurd hD (nodes_ne_zero_of_mk_eq_moduliSection hxy)
    · obtain ⟨hx', ex⟩ := hfree x hx
      obtain ⟨hy', ey⟩ := hfree y hy
      exact freeClass_eq_iff.1 (ex.symm.trans (hxy.trans ey))
  · rintro ⟨σ, hσ, rfl⟩
    by_cases hx : x ∈ range C.mark
    · obtain ⟨i, rfl⟩ := hx
      rw [apply_mark_of_mem_automorphisms hσ]
    · have hx' : x ∉ range C.mark ∪ C.branchSet := by
        simp [hx, branchSet_eq_empty hC]
      have hy' := fun h' => hx' ((free_of_mem_automorphisms hσ).1 h')
      obtain ⟨D, -, hD, hxD⟩ := exists_presented_extraMark hC hx h
      obtain ⟨E, -, hE, hyE⟩ := exists_presented_extraMark hC
        (show σ x ∉ range C.mark from fun h' => hy' (Or.inl h')) h
      rw [← nodePairs_eq_empty hC] at hD hE
      show extraMarkClass C x = extraMarkClass C (σ x)
      rw [hxD, hyE, ← freeClass_eq (x := ⟨x, hx'⟩) hD, ← freeClass_eq (x := ⟨σ x, hy'⟩) hE]
      exact freeClass_eq_iff.2 ⟨σ, hσ, rfl⟩

end StableMappingClass.Recon
