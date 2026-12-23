/-
The complex of a datum in low degrees is a part of the “to” complex.
-/
import Canon.Lemmas.MonopoleFloer.CheckComplex
import Canon.Lemmas.MonopoleFloer.Complex.LowPart
import Canon.Lemmas.MonopoleFloer.Complex.Shift
import Canon.Lemmas.MonopoleFloer.Levels.EquivalentComplexes
import Canon.Lemmas.MonopoleFloer.Levels.HighClasses
import Canon.Lemmas.MonopoleFloer.Levels.TorsionPeriod

/-!
# The “to” complex in low degrees

If the reducible classes of a datum have degrees above `m`, then the generators of the “to” complex
of degree at most `m` are the irreducible classes of these degrees.  They span the complex of the
datum where only pairs of degree at most `m` are allowed.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsComplex.exists_isEquivalenceBelow`: the inclusion is an
  equivalence in low degrees.
-/

open Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The entries of the “to” complex at irreducible classes. -/
private theorem check_single_apply {D : SliceDatum} {deg : D.BlownUpClass → ℤ}
    (hdeg : IsDegree D.isLocalFrameOn D.field D.perturbation deg) (d : D.OrientationData)
    {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    {x y : D.CheckClass} (hx : x.1 ∈ irreducibleClasses _ _ _) :
    D.checkDifferential d (single x 1) y = integralRigid d x.1 y.1 ∧
      D.checkAction d σ (single x 1) y = integralCut d σ x.1 y.1 := by
  obtain ⟨hn, hm⟩ := isGradedCount hdeg d σ
  have h1 := finite_checkClass hdeg (deg x)
  exact ⟨(matrixEndomorphism_single_apply (h1.subset fun z hz => show deg z ≤ deg x by
      linarith [hn.degree_of_checkMatrix_ne_zero hz]) y).trans (if_pos hx),
    (matrixEndomorphism_single_apply (h1.subset fun z hz => show deg z ≤ deg x by
      linarith [hn.degree_of_checkMapMatrix_ne_zero hm hz]) y).trans (if_pos hx)⟩

variable {D : SliceDatum} {m k₀ : ℤ} {d : (D.upTo m).OrientationData} {p : D.Slice}
  {σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}} {κ c : ℝ}
  {K : LevelComplex 0 ℤ} {i : K.Generator ≃ (D.upTo m).CriticalClass}

/-- The degrees of the generators. -/
theorem IsComplex.intDegree_eq (hK : (D.upTo m).IsComplex (p := p) d σ κ c K i)
    (hf : HasFlatConnection D.isLocalFrameOn D.field) (hk₀ : D.HasFlow 0 k₀) (x : K.Generator) :
    K.intDegree x = D.degree (i x).1 + k₀ := by
  obtain ⟨y, hy⟩ := (i x).exists_isRepresentedBy
  exact hK.degree_eq hy (hasDegree_of_isRepresentedBy hf hk₀ hy)

/-- The allowed classes for a torsion class. -/
theorem exists_mem_allowed_iff (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hk₀ : D.HasFlow 0 k₀) {a : D.BlownUpClass} (ha : a ∈ irreducibleClasses _ _ _) :
    (∃ x ∈ (D.upTo m).allowed, a.IsRepresentedBy _ _ _ (blowUp D.frame x)) ↔
      D.degree a + k₀ ≤ m := by
  constructor
  · rintro ⟨x, ⟨g, hg, k, hk, hx⟩, ha⟩
    have h1 : IsMonopole D.isLocalFrameOn D.field D.perturbation x :=
      isMonopole_of_isCriticalPoint ha.choose
    have h2 := hasDegreePeriod_zero_iff.2 hf x _ k g h1.smooth hg
      (hasDegree_of_isRepresentedBy hf hk₀ ha) hx
    rw [Nat.cast_zero, zero_dvd_iff] at h2
    omega
  · intro h
    obtain ⟨c, hc, hr⟩ := ha
    refine ⟨c.blowDown, ⟨_, const_mem_gaugeGroup norm_one, _, h, ?_⟩, ?_⟩
    · rw [gaugeField_one]
      exact hasDegree_blowDown hf hk₀ hc
    · rwa [blowUp_blowDown hc.1.1 hr.ne']

/-- **The complex in low degrees** is a part of the “to” complex. -/
theorem IsComplex.exists_isEquivalenceBelow (hK : (D.upTo m).IsComplex (p := p) d σ κ c K i)
    (hf : HasFlatConnection D.isLocalFrameOn D.field) (hk₀ : D.HasFlow 0 k₀)
    (hm : ∀ a : D.BlownUpClass, a ∉ irreducibleClasses _ _ _ → m < D.degree a + k₀)
    {deg : D.BlownUpClass → ℤ} (hdeg : IsDegree D.isLocalFrameOn D.field D.perturbation deg)
    (hdeg' : ∀ a, (a ∈ irreducibleClasses _ _ _ → deg a = D.degree a) ∧
      (a ∈ stableClasses _ _ _ → D.degree a ≤ deg a))
    (h : IsGradedComplex (fun x : D.CheckClass => deg x) (D.checkDifferential d)
      (D.checkAction d σ)) :
    ∃ f, IsEquivalenceBelow m K.intDegree K.differential K.action
      (fun x : D.CheckClass => deg x + k₀) (D.checkDifferential d) (D.checkAction d σ) f := by
  let j (x : K.Generator) : D.CheckClass := ⟨(i x).1, .inl (i x).mem_irreducibleClasses⟩
  have h0 (x y : K.Generator) := check_single_apply hdeg d σ (x := j x) (y := j y)
    (i x).mem_irreducibleClasses
  refine ⟨_, isEquivalenceBelow_lmapDomain (h.add_const k₀) (i := j) (fun x y hxy => ?_)
    (fun x => ?_) (fun x => ?_) ?_ (fun x y => (hK.differential_apply x y).trans (h0 x y).1.symm)
      fun x y => (hK.action_apply x y).trans (h0 x y).2.symm⟩
  · exact i.injective (Subtype.ext (congrArg (fun a : D.CheckClass => a.1) hxy))
  · rw [hK.intDegree_eq hf hk₀]
    exact congrArg (· + k₀) ((hdeg' _).1 (i x).mem_irreducibleClasses)
  · rw [hK.intDegree_eq hf hk₀]
    exact (exists_mem_allowed_iff hf hk₀ (i x).mem_irreducibleClasses).1 (i x).2
  · rintro ⟨a, ha⟩ (hy : deg a + k₀ ≤ m)
    have h1 : a ∈ irreducibleClasses _ _ _ := by
      by_contra h1
      linarith [hm a h1, (hdeg' a).2 (ha.resolve_left h1)]
    rw [(hdeg' a).1 h1] at hy
    exact ⟨i.symm ⟨a, (exists_mem_allowed_iff hf hk₀ h1).2 hy⟩, Subtype.ext
      (congrArg (fun b : (D.upTo m).CriticalClass => b.1) (i.apply_symm_apply _))⟩

end FurtherProofs.MonopoleKnot.SliceDatum
