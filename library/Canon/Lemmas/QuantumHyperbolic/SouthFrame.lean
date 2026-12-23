/-
Linear tetrahedra around the south pole of the 3-sphere.
-/
import Canon.QuantumHyperbolic.StateSum
import Canon.Lemmas.SpineCalculus.DoubledSphereOrientation
import Canon.Lemmas.SingularHomology.EuclideanDegree
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval

/-!
# Tetrahedra around the south pole

In stereographic coordinates a linear image of the standard tetrahedron around `0` gives, at every
point near the south pole, the orientation that is not outward first exactly when its determinant
is negative.  Simplices that are homotopic off a point on their boundaries have one class there.

## Main results

* `QuantumHyperbolic.ofSimplex_eq_of_homotopy`: homotopies off a point on the boundary.
* `QuantumHyperbolic.exists_ball_ofSimplex_linear`: linear tetrahedra around the south pole.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Set Metric Matrix
open SpineCalculus.DoubledSphere (frame affine_frame not_agrees_iff)

namespace QuantumHyperbolic

/-- The boundary of the standard tetrahedron. -/
def simplexBoundary : Set (stdSimplex ℝ (Fin 4)) := {x | ∃ i, x.1 i = 0}

/-- A homotopy which stays on the boundary in `B` keeps the class relative to `B`. -/
theorem ofSimplex_eq_of_homotopy {W : Type} [TopologicalSpace W] {B : Set W}
    {f g : C(stdSimplex ℝ (Fin 4), W)} (H : C(stdSimplex ℝ (Fin 4) × unitInterval, W))
    (h0 : ∀ x, H (x, 0) = f x) (h1 : ∀ x, H (x, 1) = g x)
    (hH : ∀ x ∈ simplexBoundary, ∀ s, H (x, s) ∈ B) :
    relativeHomology.ofSimplex ℤ univ B (subset_univ _) 3 f =
      relativeHomology.ofSimplex ℤ univ B (subset_univ _) 3 g := by
  have hf : MapsTo f simplexBoundary B := fun x hx => h0 x ▸ hH x hx 0
  have hg : MapsTo g simplexBoundary B := fun x hx => h1 x ▸ hH x hx 1
  have htaut : ∀ (f : C(stdSimplex ℝ (Fin 4), W)) (hf : MapsTo f simplexBoundary B),
      (relativeHomology.map ℤ f (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hf 3).hom
        (relativeHomology.ofSimplex ℤ univ simplexBoundary (subset_univ _) 3
          (ContinuousMap.id _)) =
        relativeHomology.ofSimplex ℤ univ B (subset_univ _) 3 f :=
    fun f hf => relativeHomology.map_ofSimplex ℤ (subset_univ _) 3 f (subset_univ _)
      (mapsTo_univ _ _) hf (ContinuousMap.id _) (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _)
        fun i x => ⟨i, stdFace_apply_self i x⟩)
  rw [← htaut f hf, ← htaut g hg, relativeHomology.map_eq_of_homotopy ℤ hf hg H h0 h1 hH 3]

/-- The inverse stereographic projection from coordinates. -/
def southChart : C(Fin 3 → ℝ, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun v => Knot.stereoInv (WithLp.toLp 2 v),
    Knot.isOpenEmbedding_stereoInv.continuous.comp (PiLp.continuous_toLp 2 _)⟩

/-- It is an open embedding. -/
theorem isOpenEmbedding_southChart : Topology.IsOpenEmbedding southChart :=
  Knot.isOpenEmbedding_stereoInv.comp
    (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).symm.isOpenEmbedding

/-- The image of the standard tetrahedron around `0` by a linear map, by coordinates. -/
def linearSimplex (M : Matrix (Fin 3) (Fin 3) ℝ) : C(stdSimplex ℝ (Fin 4), Fin 3 → ℝ) :=
  ⟨fun x => M *ᵥ ![x.1 1 - x.1 0, x.1 2 - x.1 0, x.1 3 - x.1 0],
    Continuous.matrix_mulVec continuous_const (continuous_pi fun i => by
      have h : ∀ j : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 j := fun j =>
        (continuous_apply j).comp continuous_subtype_val
      fin_cases i <;> simp <;> exact (h _).sub (h _))⟩

/-- Only the barycentre goes to `0`, so the boundary misses a ball. -/
theorem exists_boundary_gap {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0) :
    ∃ δ, 0 < δ ∧ ∀ x ∈ simplexBoundary, δ < ‖linearSimplex M x‖ := by
  have hc : IsCompact simplexBoundary := by
    have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
    refine IsClosed.isCompact ?_
    rw [show simplexBoundary = ⋃ i, {x | x.1 i = 0} by ext; simp [simplexBoundary]]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  obtain ⟨x₀, hx₀, hmin⟩ := hc.exists_isMinOn
    ⟨stdSimplex.vertex 0, 1, by simp⟩
    (linearSimplex M).continuous.norm.continuousOn
  have hpos : 0 < ‖linearSimplex M x₀‖ := norm_pos_iff.2 fun h => by
    have e := eq_zero_of_mulVec_eq_zero hM h
    obtain ⟨i, hi⟩ := hx₀
    have hs := x₀.2.2
    rw [Fin.sum_univ_four] at hs
    have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
    simp at e0 e1 e2
    fin_cases i <;> simp at hi <;> linarith
  exact ⟨‖linearSimplex M x₀‖ / 2, half_pos hpos, fun x hx =>
    (half_lt_self hpos).trans_le (hmin hx)⟩

/-- **Linear tetrahedra around the south pole**: near the pole they give the orientation that is
not outward first for a negative determinant, the other for a positive one. -/
theorem exists_ball_ofSimplex_linear
    (μ : TopManifold.ROrientation ℤ 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hμ : ¬ IsOutwardFirstOrientation μ) (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) :
    ∃ δ, 0 < δ ∧ (∀ x ∈ simplexBoundary, δ < ‖linearSimplex M x‖) ∧
      ∀ q : Fin 3 → ℝ, ‖q‖ ≤ δ →
        relativeHomology.ofSimplex ℤ univ
            ({southChart q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
            (subset_univ _) 3 (southChart.comp (linearSimplex M)) =
          if M.det < 0 then (μ.toFun (southChart q)).val else -(μ.toFun (southChart q)).val := by
  classical
  obtain ⟨δ₀, hδ₀, hgap⟩ := exists_boundary_gap hM
  obtain ⟨U, hU, h0U, z, hz⟩ := μ.isLocallyConsistent (southChart 0)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 (hU.preimage southChart.continuous) 0 h0U
  set δ := min δ₀ (δ₁ / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hδ₁)
  refine ⟨δ, hδ, fun x hx => lt_of_le_of_lt (min_le_left _ _) (hgap x hx), fun q hq => ?_⟩
  set K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := southChart '' closedBall 0 δ with hK
  have hKU : K ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩
    refine hball (mem_ball_zero_iff.2 ?_)
    have := mem_closedBall_zero_iff.1 hv
    linarith [min_le_right δ₀ (δ₁ / 2)]
  have hqK : southChart q ∈ K := mem_image_of_mem _ (mem_closedBall_zero_iff.2 hq)
  have h0K : southChart 0 ∈ K := mem_image_of_mem _ (mem_closedBall_self hδ.le)
  have hoff : ∀ x ∈ simplexBoundary, southChart (linearSimplex M x) ∈ Kᶜ := by
    rintro x hx ⟨v, hv, e⟩
    have := hgap x hx
    rw [← isOpenEmbedding_southChart.injective e] at this
    linarith [mem_closedBall_zero_iff.1 hv, min_le_left δ₀ (δ₁ / 2)]
  set cK := relativeHomology.ofSimplex ℤ univ Kᶜ (subset_univ _) 3
    (southChart.comp (linearSimplex M)) with hcK
  have hres : ∀ {p} (hp : p ∈ K),
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hp) 3).hom cK =
        relativeHomology.ofSimplex ℤ univ ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (subset_univ _) 3 (southChart.comp (linearSimplex M)) := fun {p} hp =>
    relativeHomology.map_ofSimplex ℤ (subset_univ _) 3 (ContinuousMap.id _) (subset_univ _)
      (mapsTo_univ _ _) _ (southChart.comp (linearSimplex M)) (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _)
        fun i x => hoff _ ⟨i, stdFace_apply_self i x⟩)
  set zK := (homologyAlong.restrict ℤ hKU 3).hom z with hzK
  have hzres : ∀ {p} (hp : p ∈ K),
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hp) 3).hom zK = (μ.toFun p).val :=
    fun {p} hp => by rw [hzK, homologyAlong.restrict_restrict]; exact hz p (hKU hp)
  -- the class at the pole
  have h0 : relativeHomology.ofSimplex ℤ univ
      ({southChart 0}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (subset_univ _) 3
      (southChart.comp (linearSimplex M)) =
      if M.det < 0 then (μ.toFun (southChart 0)).val else -(μ.toFun (southChart 0)).val := by
    let g : C(Fin 3 → ℝ, Fin 3 → ℝ) := ⟨fun v => M *ᵥ v, by fun_prop⟩
    have hm : MapsTo g ({0}ᶜ : Set (Fin 3 → ℝ)) ({0}ᶜ : Set (Fin 3 → ℝ)) :=
      fun v hv h => hv (eq_zero_of_mulVec_eq_zero hM h)
    have hbd : ∀ (i : Fin 4) (x : stdSimplex ℝ (Fin 3)),
        linearSimplex 1 (stdFace i x) ∈ ({0}ᶜ : Set (Fin 3 → ℝ)) := fun i x h => by
      obtain ⟨δ, hδ, hg⟩ := exists_boundary_gap (M := (1 : Matrix (Fin 3) (Fin 3) ℝ)) (by simp)
      have := hg _ ⟨i, stdFace_apply_self i x⟩
      rw [show linearSimplex 1 (stdFace i x) = 0 from h, norm_zero] at this
      linarith
    have hlin : linearSimplex M = g.comp (linearSimplex 1) :=
      ContinuousMap.ext fun x => by simp [g, linearSimplex]
    set c₁ := relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set (Fin 3 → ℝ)) (subset_univ _) 3
      (linearSimplex 1)
    have hc : relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set (Fin 3 → ℝ)) (subset_univ _) 3
        (linearSimplex M) = if M.det < 0 then -c₁ else c₁ := by
      have e := relativeHomology.map_ofSimplex ℤ (subset_univ _) 3 g (subset_univ _)
        (mapsTo_univ _ _) hm (linearSimplex 1) (fun _ => mem_univ _)
        (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _) hbd)
      rw [hlin, ← e]
      rcases lt_or_gt_of_ne hM with h | h
      · rw [if_pos h]
        have := relativeHomology.map_mulVec_of_det_neg (R := ℤ) h (g := g) (fun _ => rfl) hm
        rw [Fintype.card_fin] at this
        rw [this]
        rfl
      · rw [if_neg h.not_gt, relativeHomology.map_mulVec_of_det_pos (R := ℤ) h (g := g) (fun _ => rfl) hm 3]
        rfl
    have hmJ : MapsTo southChart ({0}ᶜ : Set (Fin 3 → ℝ))
        ({southChart 0}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      fun v hv h => hv (isOpenEmbedding_southChart.injective h)
    have hJ : ∀ A : C(stdSimplex ℝ (Fin 4), Fin 3 → ℝ),
        (∀ (i : Fin 4) (x : stdSimplex ℝ (Fin 3)), A (stdFace i x) ∈ ({0}ᶜ : Set (Fin 3 → ℝ))) →
        (relativeHomology.map ℤ southChart (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
          hmJ 3).hom (relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set (Fin 3 → ℝ))
            (subset_univ _) 3 A) =
        relativeHomology.ofSimplex ℤ univ
          ({southChart 0}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (subset_univ _) 3
          (southChart.comp A) := fun A hA =>
      relativeHomology.map_ofSimplex ℤ (subset_univ _) 3 southChart (subset_univ _)
        (mapsTo_univ _ _) hmJ A (fun _ => mem_univ _)
        (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _) hA)
    have hframe : southChart.comp (linearSimplex 1) = SpineCalculus.DoubledSphere.frameSimplex :=
      ContinuousMap.ext fun x => by
        simp only [ContinuousMap.comp_apply, SpineCalculus.DoubledSphere.frameSimplex_eq,
          affine_frame]
        simp [southChart, linearSimplex]
    have hout : IsOutwardFirstOrientation μ ↔ SpineCalculus.DoubledSphere.AgreesAtSouth μ := by
      have e : sphereSimplex = SpineCalculus.DoubledSphere.frameSimplex :=
        ContinuousMap.ext fun x => (congrArg Knot.stereoInv (affine_frame x)).symm
      rw [IsOutwardFirstOrientation, SpineCalculus.DoubledSphere.AgreesAtSouth, e]
    have hsouth := (not_agrees_iff μ).1 (mt hout.2 hμ)
    have hval : relativeHomology.ofSimplex ℤ univ
        ({southChart 0}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (subset_univ _) 3
        (southChart.comp (linearSimplex 1)) = -(μ.toFun (southChart 0)).val := by
      rw [hframe]
      exact hsouth
    rw [← hJ _ (fun i x h => (exists_boundary_gap hM).elim fun δ hδ => by
      have := hδ.2 _ ⟨i, stdFace_apply_self i x⟩
      rw [show linearSimplex M (stdFace i x) = 0 from h, norm_zero] at this
      linarith [hδ.1]), hc]
    split_ifs
    · rw [map_neg, hJ _ hbd, hval, neg_neg]
    · rw [hJ _ hbd, hval]
  -- one class along the ball
  have hiso := homologyAlong.isIso_restrict_singleton_of_isOpenEmbedding_of_convex ℤ southChart
    isOpenEmbedding_southChart (ContinuousMap.id (Fin 3 → ℝ)) (Homeomorph.refl _).isOpenEmbedding
    (isCompact_closedBall (0 : Fin 3 → ℝ) δ) (convex_closedBall _ _) (by simp)
    (w := 0) (mem_closedBall_self hδ.le) 3
  have : IsIso (homologyAlong.restrict ℤ (singleton_subset_iff.2 h0K) 3) := hiso
  have hinj := (ConcreteCategory.bijective_of_isIso (C := ModuleCat ℤ)
    (homologyAlong.restrict ℤ (singleton_subset_iff.2 h0K) 3)).1
  have key : cK = if M.det < 0 then zK else -zK := by
    refine hinj ?_
    rw [hres h0K, h0]
    split_ifs
    · exact (hzres h0K).symm
    · rw [map_neg, hzres h0K]
  rw [← hres hqK, key]
  split_ifs
  · exact hzres hqK
  · rw [map_neg, hzres hqK]

end QuantumHyperbolic

end
