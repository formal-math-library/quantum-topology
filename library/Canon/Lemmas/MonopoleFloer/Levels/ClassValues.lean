/-
Degrees and values of the critical classes of torsion classes.
-/
import Canon.Lemmas.MonopoleFloer.CheckComplex
import Canon.Lemmas.MonopoleFloer.Complex.Graded
import Canon.Lemmas.MonopoleFloer.Degrees.Irreducible
import Canon.Lemmas.MonopoleFloer.Levels.HighClasses
import Canon.Lemmas.MonopoleFloer.Levels.Nearby

/-!
# Degrees and values of critical classes

If the first Chern class is torsion, then the monopoles in a critical class have the same degree and
the same value of the functional.  So a relation between the degrees and values of two monopoles is
one between the classes.  The differential lowers the degree by one, and the action by two.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.HasValues`: the degrees and values of the classes.
* `FurtherProofs.MonopoleKnot.CountedDatum.action`: the action of a section on the complex.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_hasValues`
* `FurtherProofs.MonopoleKnot.SliceDatum.HasValues.isNext_iff`
* `FurtherProofs.MonopoleKnot.CountedDatum.hasDegree_differential`
* `FurtherProofs.MonopoleKnot.CountedDatum.hasDegree_action`
-/

open MonopoleFloer Finsupp
open FurtherProofs.AdmissibleFloer (mapOfMatrix)
open FarTopology.InstantonClosed (zero_mem_symmOps)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- All monopoles in a critical class `a` have the degree `deg a` and the value `val a`. -/
structure SliceDatum.HasValues (D : SliceDatum) (deg : D.CriticalClass → ℤ)
    (val : D.CriticalClass → ℝ) : Prop where
  hasDegree {a : D.CriticalClass} {x : MonopoleFloer.Field D.Slice} : a.IsRepresentedBy x →
    D.HasDegree x (deg a)
  value_eq {a : D.CriticalClass} {x : MonopoleFloer.Field D.Slice} : a.IsRepresentedBy x →
    D.value x 0 = val a

namespace SliceDatum

variable {D D' : SliceDatum} {deg : D.CriticalClass → ℤ} {val : D.CriticalClass → ℝ}
  {deg' : D'.CriticalClass → ℤ} {val' : D'.CriticalClass → ℝ}

/-- **Degrees and values** of the critical classes of a torsion class. -/
theorem exists_hasValues (hf : HasFlatConnection D.isLocalFrameOn D.field) :
    ∃ deg val, D.HasValues deg val := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, D.HasFlow 0 k₀ := exists_hasFlow zero_mem_symmOps
  choose x hx using fun a : D.CriticalClass => a.exists_isRepresentedBy
  have h1 {a : D.CriticalClass} {x} (hx : a.IsRepresentedBy x) :=
    hasDegree_of_isRepresentedBy hf hk₀ hx
  refine ⟨fun a => D.degree a.1 + k₀, fun a => D.value (x a) 0, h1, fun {a y} hy => ?_⟩
  obtain ⟨g, hg, rfl⟩ := (hx a).iff.1 hy
  obtain ⟨l, h2, h3⟩ := (h1 (hx a)).gaugeField (hx a).isMonopole.smooth hg
  obtain rfl := h2.eq (h1 hy)
  simp only [value] at h3 ⊢
  linarith

/-- The relation between classes in terms of their degrees and values. -/
theorem HasValues.isNext_iff (h : D.HasValues deg val) (h' : D'.HasValues deg' val') {j : ℤ} {η : ℝ}
    {a b} : D.IsNext D' j η a b ↔ deg' b = deg a + j ∧ val' b ≤ val a + η := by
  refine ⟨fun ⟨x, y, k, hx, hy, hxk, hyk, hv⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hx' : a.IsRepresentedBy x.1 := hx ▸ x.isRepresentedBy
    have hy' : b.IsRepresentedBy y.1 := hy ▸ y.isRepresentedBy
    rw [h.value_eq hx', h'.value_eq hy'] at hv
    exact ⟨((h'.hasDegree hy').eq hyk).trans (by rw [(h.hasDegree hx').eq hxk]), hv⟩
  · obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
    obtain ⟨y, hy⟩ := b.exists_isRepresentedBy
    refine ⟨⟨x, hx.isGenerator⟩, ⟨y, hy.isGenerator⟩, deg a, (Monopole.isRepresentedBy _).eq hx,
      (Monopole.isRepresentedBy _).eq hy, h.hasDegree hx, h1 ▸ h'.hasDegree hy, ?_⟩
    rw [← h.value_eq hx, ← h'.value_eq hy] at h2
    exact h2

/-- The chains of low degree are spanned by the classes of low degree. -/
theorem HasValues.chainsUpTo_eq (h : D.HasValues deg val) (k : ℤ) :
    D.chainsUpTo k = supported ℤ ℤ {a | deg a ≤ k} := by
  refine congrArg (supported ℤ ℤ) (Set.ext fun a => ⟨fun ⟨x, j, hx, hj, hk⟩ => ?_, fun hk => ?_⟩)
  · exact ((h.hasDegree hx).eq hj).trans_le hk
  · obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
    exact ⟨x, _, hx, h.hasDegree hx, hk⟩

/-- The degrees are those of the classes of critical points up to a constant. -/
theorem HasValues.exists_eq_degree_add (h : D.HasValues deg val)
    (hf : HasFlatConnection D.isLocalFrameOn D.field) :
    ∃ k₀ : ℤ, ∀ a, deg a = D.degree a.1 + k₀ := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, D.HasFlow 0 k₀ := exists_hasFlow zero_mem_symmOps
  refine ⟨k₀, fun a => ?_⟩
  obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
  exact (h.hasDegree hx).eq (hasDegree_of_isRepresentedBy hf hk₀ hx)

end SliceDatum

namespace CountedDatum

/-- The action of a section on the complex. -/
abbrev action (N : CountedDatum) {p : N.Slice}
    (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}) :
    Module.End ℤ (N.CriticalClass →₀ ℤ) :=
  mapOfMatrix fun a b : N.CriticalClass => integralCut N.orientation σ a b

variable {N : CountedDatum} {deg : N.CriticalClass → ℤ} {val : N.CriticalClass → ℝ}
  (h : N.HasValues deg val) (hf : HasFlatConnection N.isLocalFrameOn N.field)
  (ha : IsAdmissiblePerturbation N.isLocalFrameOn N.field N.perturbation)

include h hf ha

/-- The differential lowers the degree by one. -/
theorem hasDegree_differential : HasDegree deg deg (-1) N.differential := by
  have := N.isRegular.finite_criticalClass
  obtain ⟨k₀, hk₀⟩ := h.exists_eq_degree_add hf
  refine hasDegree_matrixEndomorphism (fun n => Set.toFinite _) fun a b hab => ?_
  have h1 := (SliceDatum.degree_eq_of_ne_zero hf ha N.orientation a.mem_irreducibleClasses
    b.mem_irreducibleClasses).1 hab
  rw [hk₀, hk₀, h1]
  ring

/-- The action lowers the degree by two. -/
theorem hasDegree_action {p : N.Slice}
    (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}) :
    HasDegree deg deg (-2) (N.action σ) := by
  have := N.isRegular.finite_criticalClass
  obtain ⟨k₀, hk₀⟩ := h.exists_eq_degree_add hf
  refine hasDegree_matrixEndomorphism (fun n => Set.toFinite _) fun a b hab => ?_
  have h1 := (SliceDatum.degree_eq_of_ne_zero hf ha N.orientation a.mem_irreducibleClasses
    b.mem_irreducibleClasses).2 σ hab
  rw [hk₀, hk₀, h1]
  ring

end CountedDatum

end FurtherProofs.MonopoleKnot
