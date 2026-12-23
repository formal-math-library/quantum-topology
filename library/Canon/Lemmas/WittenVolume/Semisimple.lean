/-
The Lie algebra of a simply connected compact group of matrices is semisimple.
-/
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Lie.ConjTransposeKilling
import Canon.Lemmas.Lie.MatrixGroup.Integration
import Canon.Lemmas.WittenVolume.MatrixAverage
import Canon.RepresentationTheory.Compact.GroupAlgebra
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Semisimple compact groups of matrices

A compact group with a faithful representation has a faithful unitary one.  The complex span of
the Lie algebra of a group of unitary matrices is semisimple as soon as it has trivial centre.  If
the group is simply connected, its Lie algebra is spanned by commutators, as a functional
vanishing on them would integrate to an unbounded homomorphism to the real numbers, and so its
centre is trivial.

## Main results

* `WittenVolume.exists_conj_unitary`: the unitary representation.
* `WittenVolume.exists_isKilling_of_forall_commute`: trivial centre gives semisimplicity.
* `WittenVolume.exists_isKilling_span_lieAlgebra`: semisimplicity.
-/

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : Type*} [Fintype n] [DecidableEq n] {ι : G →* Matrix n n ℂ} (hι : Continuous ι)

/-- A continuous representation of a compact group on `ℂ ^ m` is conjugate to a unitary one. -/
theorem exists_conj_mem_unitaryGroup {m : ℕ} (ρ : G →* Matrix (Fin m) (Fin m) ℂ)
    (hρ : Continuous ρ) : ∃ S T : Matrix (Fin m) (Fin m) ℂ, S * T = 1 ∧ T * S = 1 ∧
      ∀ g, S * ρ g * T ∈ unitaryGroup (Fin m) ℂ := by
  borelize G
  let μ : MeasureTheory.Measure G := MeasureTheory.Measure.haarMeasure ⊤
  have : MeasureTheory.IsProbabilityMeasure μ := ⟨by
    simpa using MeasureTheory.Measure.haarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  obtain ⟨B, hB, hinv⟩ := exists_invariant_form μ hρ
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
  have hdet : IsUnit S.det := by
    have h1 := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
    rw [Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  have hST : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  refine ⟨S, S⁻¹, hST, Matrix.nonsing_inv_mul S hdet, fun g => ?_⟩
  have h := hinv g
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul]
  rw [star_eq_conjTranspose] at h
  calc (S⁻¹)ᴴ * ((ρ g)ᴴ * Sᴴ) * (S * ρ g * S⁻¹)
      = (S⁻¹)ᴴ * ((ρ g)ᴴ * (Sᴴ * S) * ρ g) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (S * S⁻¹)ᴴ * (S * S⁻¹) := by
        rw [h, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hST, conjTranspose_one, Matrix.one_mul]

include hι in
/-- **Unitarisation.** A continuous matrix representation of a compact group is conjugate to a
unitary one. -/
theorem exists_conj_unitary :
    ∃ (P Q : Matrix n n ℂ) (ι' : G →* Matrix n n ℂ), P * Q = 1 ∧ Q * P = 1 ∧ Continuous ι' ∧
      (∀ g, ι' g ∈ unitaryGroup n ℂ) ∧ ∀ g, ι' g = P * ι g * Q := by
  let e := Fintype.equivFin n
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  obtain ⟨S, T, hST, hTS, hu⟩ := exists_conj_mem_unitaryGroup
    (R.toAlgHom.toMonoidHom.comp ι) (hι.matrix_submatrix e.symm e.symm)
  have hP : R.symm S * R.symm T = 1 := by rw [← map_mul, hST, map_one]
  have hQ : R.symm T * R.symm S = 1 := by rw [← map_mul, hTS, map_one]
  refine ⟨R.symm S, R.symm T,
    { toFun := fun g => R.symm S * ι g * R.symm T
      map_one' := by rw [map_one, Matrix.mul_one, hP]
      map_mul' := fun g g' => by
        rw [map_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (R.symm T) (R.symm S), hQ, Matrix.one_mul] },
    hP, hQ, (continuous_const.mul hι).mul continuous_const, fun g => ?_, fun g => rfl⟩
  have h := hu g
  rw [Matrix.mem_unitaryGroup_iff'] at h ⊢
  have hR : ∀ x, R.symm (star x) = star (R.symm x) := fun x =>
    (conjTranspose_submatrix x _ _).symm
  have hg : R.symm (S * R (ι g) * T) = R.symm S * ι g * R.symm T := by
    rw [map_mul, map_mul, AlgEquiv.symm_apply_apply]
  have h' := congrArg R.symm h
  rw [map_mul, map_one, hR] at h'
  show star (R.symm S * ι g * R.symm T) * (R.symm S * ι g * R.symm T) = 1
  rw [← hg]
  exact h'

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- A conjugate of an injective representation is injective. -/
theorem injective_of_conj (hinj : Function.Injective ι) {P Q : Matrix n n ℂ}
    (hQP : Q * P = 1) {ι' : G →* Matrix n n ℂ} (hconj : ∀ g, ι' g = P * ι g * Q) :
    Function.Injective ι' := fun a b hab => hinj <| by
  rw [hconj, hconj] at hab
  simpa [Matrix.mul_assoc, ← Matrix.mul_assoc Q P, hQP] using congrArg (Q * · * P) hab

variable (hinj : Function.Injective ι) (hu : ∀ g, ι g ∈ unitaryGroup n ℂ)

omit [TopologicalSpace G] [CompactSpace G] in
include hu in
/-- The Lie algebra of a group of unitary matrices consists of skew-Hermitian matrices. -/
theorem conjTranspose_eq_neg {X : Matrix n n ℂ}
    (hX : X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) : Xᴴ = -X :=
  Gauge.conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => by
    obtain ⟨g, hg⟩ := hX t
    exact hg ▸ hu g

omit [TopologicalSpace G] [CompactSpace G] in
include hu in
/-- The complex span of the Lie algebra of a group of unitary matrices is closed under conjugate
transposition. -/
theorem conjTranspose_mem_span {x : Matrix n n ℂ}
    (hx : x ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι))) :
    xᴴ ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)) := by
  induction hx using Submodule.span_induction with
  | mem a ha => exact conjTranspose_eq_neg hu ha ▸ neg_mem (Submodule.subset_span ha)
  | zero => simp
  | add a b _ _ ha hb => rw [conjTranspose_add]; exact add_mem ha hb
  | smul r a _ h => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ h

omit [TopologicalSpace G] [CompactSpace G] in
/-- The image of a group has inverses. -/
theorem exists_inv_mrange : ∀ g ∈ MonoidHom.mrange ι, ∃ h ∈ MonoidHom.mrange ι, g * h = 1 := by
  rintro _ ⟨g, rfl⟩
  exact ⟨ι g⁻¹, ⟨g⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩

omit [IsTopologicalGroup G] in
include hι hinj in
/-- The image of a simply connected compact group is simply connected. -/
theorem simplyConnectedSpace_mrange [SimplyConnectedSpace G] :
    SimplyConnectedSpace (MonoidHom.mrange ι) := by
  let f : G → MonoidHom.mrange ι := fun g => ⟨ι g, g, rfl⟩
  have hf : Continuous f := hι.subtype_mk _
  let e : G ≃ MonoidHom.mrange ι :=
    Equiv.ofBijective f ⟨fun a b h => hinj (congrArg Subtype.val h),
      fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
  exact (Continuous.homeoOfEquivCompactToT2 (f := e) hf).symm.toHomotopyEquiv.simplyConnectedSpace

omit [IsTopologicalGroup G] in
include hι hinj in
/-- **The Lie algebra of a simply connected compact group is perfect.** -/
theorem lieAlgebra_subset_span_commutator [SimplyConnectedSpace G] :
    Gauge.lieAlgebra (MonoidHom.mrange ι) ⊆ Submodule.span ℝ {c | ∃ a ∈ Gauge.lieAlgebra
      (MonoidHom.mrange ι), ∃ b ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), a * b - b * a = c} := by
  intro X hX
  by_contra hX'
  obtain ⟨φ, hφX, hφ⟩ := Submodule.exists_le_ker_of_notMem hX'
  have := simplyConnectedSpace_mrange hι hinj
  obtain ⟨π, hπ, hexp⟩ := Gauge.exists_monoidHom_forall_exp (G := MonoidHom.mrange ι)
    (isCompact_range hι).isClosed exists_inv_mrange (LinearMap.toContinuousLinearMap φ)
    fun a ha b hb => by
      rw [LinearMap.coe_toContinuousLinearMap', mul_comm (φ b), sub_self]
      exact hφ (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)
  have : CompactSpace (MonoidHom.mrange ι) := isCompact_iff_compactSpace.mp (isCompact_range hι)
  obtain ⟨C, hC⟩ := (isCompact_range hπ).bddAbove
  obtain ⟨t, ht⟩ : ∃ t : ℝ, C < Real.exp (t * φ X) :=
    ⟨C / φ X, by rw [div_mul_cancel₀ C hφX]; linarith [Real.add_one_le_exp C]⟩
  have h := hC ⟨⟨NormedSpace.exp (t • X), hX t⟩, rfl⟩
  rw [hexp X hX t, ← Real.exp_eq_exp_ℝ] at h
  exact ht.not_ge h

include hι hu in
omit [IsTopologicalGroup G] in
/-- **Trivial centre gives semisimplicity.** If the complex span of the Lie algebra of a compact
group of unitary matrices has no nonzero element commuting with it, then it is a Lie algebra with
nondegenerate Killing form. -/
theorem exists_isKilling_of_forall_commute
    (hc : ∀ z ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)),
      (∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), z * X = X * z) → z = 0) :
    ∃ L : LieSubalgebra ℂ (Matrix n n ℂ),
      L.toSubmodule = Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)) ∧
      LieAlgebra.IsKilling ℂ L := by
  set 𝔤 := Gauge.lieAlgebra (MonoidHom.mrange ι) with h𝔤
  have hbr : ∀ a ∈ 𝔤, ∀ b ∈ 𝔤, a * b - b * a ∈ 𝔤 := fun a ha b hb =>
    JonesRep.lieSet_bracket_mem (isCompact_range hι).isClosed (fun _ h _ h' => mul_mem h h') ha hb
  let L : LieSubalgebra ℂ (Matrix n n ℂ) :=
    { Submodule.span ℂ 𝔤 with
      lie_mem' := fun {x y} hx hy => by
        show x * y - y * x ∈ Submodule.span ℂ 𝔤
        induction hx, hy using Submodule.span_induction₂ with
        | mem_mem a b ha hb => exact Submodule.subset_span (hbr a ha b hb)
        | zero_left b _ => simp
        | zero_right a _ => simp
        | add_left a b c _ _ _ ha hb =>
          rw [show (a + b) * c - c * (a + b) = (a * c - c * a) + (b * c - c * b) by noncomm_ring]
          exact add_mem ha hb
        | add_right a b c _ _ _ hb hc =>
          rw [show a * (b + c) - (b + c) * a = (a * b - b * a) + (a * c - c * a) by noncomm_ring]
          exact add_mem hb hc
        | smul_left r a b _ _ h => simpa [smul_sub] using Submodule.smul_mem _ r h
        | smul_right r a b _ _ h => simpa [smul_sub] using Submodule.smul_mem _ r h }
  exact ⟨L, rfl, L.isKilling_of_conjTranspose_mem
    (fun x hx => conjTranspose_mem_span hu hx) fun z hz hz' =>
    hc z hz fun X hX => sub_eq_zero.1 (hz' X (Submodule.subset_span hX))⟩

omit [IsTopologicalGroup G] in
include hι hinj hu in
omit [IsTopologicalGroup G] in
/-- **Semisimplicity.** The complex span of the Lie algebra of a simply connected compact group
of unitary matrices is a Lie algebra with nondegenerate Killing form. -/
theorem exists_isKilling_span_lieAlgebra [SimplyConnectedSpace G] :
    ∃ L : LieSubalgebra ℂ (Matrix n n ℂ),
      L.toSubmodule = Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)) ∧
      LieAlgebra.IsKilling ℂ L := by
  refine exists_isKilling_of_forall_commute hι hu fun z hz hc => ?_
  refine Matrix.eq_zero_of_forall_commute_of_conjTranspose_mem
    (L := Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)))
    (fun x hx => conjTranspose_mem_span hu hx) ?_ hz fun w hw => ?_
  · refine Submodule.span_le.2 fun X hX => ?_
    refine Submodule.span_le_restrictScalars ℝ ℂ _ (Submodule.span_mono ?_
      (lieAlgebra_subset_span_commutator hι hinj hX))
    rintro c ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, Submodule.subset_span ha, b, Submodule.subset_span hb, rfl⟩
  · induction hw using Submodule.span_induction with
    | mem a ha => exact hc a ha
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]
    | smul r a _ h => rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h]

end WittenVolume

end
