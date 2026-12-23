/-
Complexes of monopole Floer theory which contain another one in low degrees.
-/
import Canon.Lemmas.MonopoleFloer.Complex.LowMaps
import Canon.Lemmas.MonopoleFloer.Complex.LowPart
import Canon.Lemmas.MonopoleFloer.Levels.ClassValues
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Inverses

/-!
# The critical classes of low degree

The critical classes of a regular datum may be those of low degree of another one.  Then the complex
of the first datum and the action on it are parts of those of the other one.

## Main definition

* `FurtherProofs.MonopoleKnot.CountedDatum.IsLowPart`

## Main results

* `FurtherProofs.MonopoleKnot.CountedDatum.IsLowPart.isLowInclusion`: the complexes.
* `FurtherProofs.MonopoleKnot.CountedDatum.IsLowPart.lmapDomain_action`: the actions.
-/

open MonopoleFloer Set
open FurtherProofs.AdmissibleFloer (mapOfMatrix mapOfMatrix_single_apply)

noncomputable section

namespace FurtherProofs.MonopoleKnot.CountedDatum

/-- The critical classes of `N` are those of `N'` of degree at most `m`, by the map `i`, and their
trajectories have the same numbers.  The values of the functional differ by at most `η`. -/
structure IsLowPart (N N' : CountedDatum) (m : ℤ) (η : ℝ)
    (i : N.CriticalClass → N'.CriticalClass) : Prop where
  injective : Function.Injective i
  mem_range {b : N'.CriticalClass} {y j} : b.IsRepresentedBy y → N'.HasDegree y j → j ≤ m →
    b ∈ range i
  exists_hasDegree_le (a : N.CriticalClass) :
    ∃ y j, (i a).IsRepresentedBy y ∧ N'.HasDegree y j ∧ j ≤ m
  isNext (a : N.CriticalClass) : N.IsNext N'.toSliceDatum 0 η a (i a)
  isNext_symm (a : N.CriticalClass) : N'.IsNext N.toSliceDatum 0 η (i a) a
  integralRigid_eq (a b : N.CriticalClass) :
    integralRigid N'.orientation (i a).1 (i b).1 = integralRigid N.orientation a.1 b.1

private theorem mapOfMatrix_single_eq {α β α' β' : Type*} [Finite β] [Finite β'] {f : α → β → ℤ}
    {g : α' → β' → ℤ} {a : α} {b : β} {a' : α'} {b' : β'} (h : f a b = g a' b') :
    mapOfMatrix f (.single a 1) b = mapOfMatrix g (.single a' 1) b' := by
  rw [mapOfMatrix_single_apply, mapOfMatrix_single_apply, h]

namespace IsLowPart

variable {N N' : CountedDatum} {deg : N.CriticalClass → ℤ} {val : N.CriticalClass → ℝ}
  {deg' : N'.CriticalClass → ℤ} {val' : N'.CriticalClass → ℝ} {m : ℤ} {η : ℝ}
  {i : N.CriticalClass → N'.CriticalClass} (h : N.IsLowPart N' m η i) (hv : N.HasValues deg val)
  (hv' : N'.HasValues deg' val')

include h hv hv'

/-- The degrees and values in terms of functions on the classes. -/
theorem degree_eq_and_value_le (a : N.CriticalClass) :
    deg' (i a) = deg a ∧ val' (i a) ≤ val a + η ∧ val a ≤ val' (i a) + η := by
  have h1 := (hv.isNext_iff hv').1 (h.isNext a)
  exact ⟨by simpa using h1.1, h1.2, ((hv'.isNext_iff hv).1 (h.isNext_symm a)).2⟩

/-- The degrees are at most `m`. -/
theorem degree_le (a : N.CriticalClass) : deg a ≤ m := by
  obtain ⟨y, j, hy, hj, hjm⟩ := h.exists_hasDegree_le a
  exact (h.degree_eq_and_value_le hv hv' a).1 ▸ ((hv'.hasDegree hy).eq hj).trans_le hjm

/-- Endomorphisms with the same entries which do not raise the degree. -/
private theorem lmapDomain_comm {r : ℤ} (hr : r ≤ 0) {δ : Module.End ℤ (N.CriticalClass →₀ ℤ)}
    {δ' : Module.End ℤ (N'.CriticalClass →₀ ℤ)} (hδ : HasDegree deg' deg' r δ')
    (h1 : ∀ x y, δ (.single x 1) y = δ' (.single (i x) 1) (i y)) (x) :
    Finsupp.lmapDomain ℤ ℤ i (δ x) = δ' (Finsupp.lmapDomain ℤ ℤ i x) := by
  refine MonopoleFloer.lmapDomain_comm h.injective h1 (fun x y hy => ?_) x
  by_contra h2
  have h3 : deg' y = deg' (i x) + r := hδ (i x) (Finsupp.mem_support_iff.2 h2)
  obtain ⟨z, hz⟩ := y.exists_isRepresentedBy
  have h4 := h.degree_le hv hv' x
  have h5 := (h.degree_eq_and_value_le hv hv' x).1
  exact hy (h.mem_range hz (hv'.hasDegree hz) (by omega))

variable (hf' : HasFlatConnection N'.isLocalFrameOn N'.field)
  (ha' : IsAdmissiblePerturbation N'.isLocalFrameOn N'.field N'.perturbation)

include hf' ha'

/-- **The complex of `N`** is the part in low degrees of that of `N'`. -/
theorem isLowInclusion : IsLowInclusion m deg N.differential deg' N'.differential i where
  injective := h.injective
  degree_eq a := (h.degree_eq_and_value_le hv hv' a).1
  mem_range y hy := by
    obtain ⟨z, hz⟩ := y.exists_isRepresentedBy
    exact h.mem_range hz (hv'.hasDegree hz) hy
  map_differential := by
    have := N.isRegular.finite_criticalClass
    have := N'.isRegular.finite_criticalClass
    exact h.lmapDomain_comm hv hv' (by norm_num) (hasDegree_differential hv' hf' ha') fun x y =>
      mapOfMatrix_single_eq (h.integralRigid_eq x y).symm

/-- **The action of a section** with the same entries. -/
theorem lmapDomain_action {p : N.Slice}
    {σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}} {p' : N'.Slice}
    {τ : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}}
    (h1 : ∀ a b, integralCut N'.orientation τ (i a).1 (i b).1 = integralCut N.orientation σ a.1 b.1)
    (x) : Finsupp.lmapDomain ℤ ℤ i (N.action σ x) = N'.action τ (Finsupp.lmapDomain ℤ ℤ i x) := by
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  exact h.lmapDomain_comm hv hv' (by norm_num) (hasDegree_action hv' hf' ha' τ)
    (fun a b => mapOfMatrix_single_eq (h1 a b).symm) x

end IsLowPart

end FurtherProofs.MonopoleKnot.CountedDatum
