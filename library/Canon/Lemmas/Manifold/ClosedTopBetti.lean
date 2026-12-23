/-
The Betti numbers of a closed manifold in and above its dimension.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.Manifold3.BettiThree
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The top Betti numbers of closed manifolds

The homology of a closed manifold of dimension `n` vanishes above `n`, and when it is connected
and oriented its group of degree `n` has rank one: it is not zero and embeds in the local
homology at a point.

## Main results

* `Manifold.bettiNumber_eq_zero_of_dim_lt`: the vanishing.
* `Manifold.bettiNumber_dim_eq_one`: the rank one.
-/

open Set CategoryTheory AlgebraicTopology Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M]

/-- The map that takes the exponential of the first coordinate is an open embedding of the space
into the half space. -/
theorem exists_isOpenEmbedding_halfSpace (d : ℕ) :
    ∃ j : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanHalfSpace (d + 1), IsOpenEmbedding j := by
  set c : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 2
  set e := OpenPartialHomeomorph.univBall c 1
  have hval : ∀ x, (0 : ℝ) ≤ e x 0 := fun x => by
    have hx : e x ∈ e.target := e.map_source (by simp [e])
    rw [OpenPartialHomeomorph.univBall_target c one_pos, Metric.mem_ball, dist_eq_norm] at hx
    have h := (PiLp.norm_apply_le (e x - c) (0 : Fin (d + 1))).trans_lt hx
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at h
    have h2 : c 0 = 2 := by simp [c]
    linarith [h.1]
  refine ⟨fun x => ⟨e x, hval x⟩, ⟨?_, ?_⟩⟩
  · exact ((e.isOpenEmbedding (by simp [e])).isEmbedding).codRestrict _ hval
  · have hr : range (fun x => (⟨e x, hval x⟩ : EuclideanHalfSpace (d + 1))) =
        Subtype.val ⁻¹' e.target := by
      ext y
      refine ⟨?_, fun hy => ⟨e.symm y.1, Subtype.ext (e.right_inv hy)⟩⟩
      rintro ⟨x, rfl⟩
      exact e.map_source (by simp [e])
    rw [hr]
    exact e.open_target.preimage continuous_subtype_val

omit [T2Space M] [CompactSpace M] in
/-- Every point of a manifold has an open neighbourhood with an open embedding into the half
space. -/
theorem exists_chart_halfSpace (y : M) :
    ∃ (U : Set M) (φ : U → EuclideanHalfSpace (d + 1)),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := by
  obtain ⟨j, hj⟩ := exists_isOpenEmbedding_halfSpace d
  exact ⟨(chartAt (EuclideanSpace ℝ (Fin (d + 1))) y).source, _,
    (chartAt _ y).open_source, mem_chart_source _ y,
    hj.comp (chartAt (EuclideanSpace ℝ (Fin (d + 1))) y).isOpenEmbedding_restrict⟩

variable (d M) in
/-- The homology of a closed manifold vanishes above its dimension. -/
theorem bettiNumber_eq_zero_of_dim_lt {i : ℕ} (hi : d + 1 < i) : bettiNumber i M = 0 := by
  have hv := (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ
    (exists_chart_halfSpace (d := d) (M := M)) isCompact_univ).1 i hi
  have hempty : IsEmpty ↥((univ : Set M)ᶜ) := by rw [compl_univ]; infer_instance
  have hbij := relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
    (subset_univ ((univ : Set M)ᶜ)) i
  have h1 : Subsingleton ((singularChainComplexB ℤ (univ : Set M)).homology i) :=
    ⟨fun a b => hbij.1 ((hv _).trans (hv _).symm)⟩
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :=
    let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ≃ₗ[ℤ]
        (singularChainComplexB ℤ (univ : Set M)).homology i :=
      (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) i
        (Homeomorph.Set.univ M)).symm
    e.toEquiv.subsingleton
  exact bettiNumber_eq_zero_of_subsingleton i M

/-- The top Betti number of a closed connected oriented manifold is one. -/
theorem bettiNumber_dim_eq_one [ConnectedSpace M] [IsManifold (𝓡 (d + 1)) 1 M]
    (o : Orientation (𝓡 (d + 1)) M) : (bettiNumber (d + 1) M).toNat = 1 := by
  have : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :=
    nontrivial_homology_of_isOrientableB (I := 𝓡 (d + 1)) ⟨o⟩ finrank_euclideanSpace_fin
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x) (mem_chart_source _ x) finrank_euclideanSpace_fin
  let e₁ : homologyAlong ℤ ({x} : Set M) (d + 1) ≃ₗ[ℤ] ℤ :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ μ) hμ).symm
  let e₂ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ≃ₗ[ℤ]
      (singularChainComplexB ℤ (univ : Set M)).homology (d + 1) :=
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) (d + 1)
      (Homeomorph.Set.univ M)).symm
  have : Nontrivial ((singularChainComplexB ℤ (univ : Set M)).homology (d + 1)) :=
    e₂.symm.toEquiv.nontrivial
  let f : (singularChainComplexB ℤ (univ : Set M)).homology (d + 1) →ₗ[ℤ]
      homologyAlong ℤ ({x} : Set M) (d + 1) :=
    (relativeHomology.fromAbsolute ℤ (univ : Set M) {x}ᶜ (subset_univ _) (d + 1)).hom
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz =>
    eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ (exists_chart_halfSpace (d := d)) x z hz
  rw [toNat_bettiNumber, e₂.finrank_eq]
  exact Manifold3.finrank_eq_one_of_injective_int (e₁.toLinearMap ∘ₗ f)
    fun _ _ hab => hf (e₁.injective hab)

end Manifold
