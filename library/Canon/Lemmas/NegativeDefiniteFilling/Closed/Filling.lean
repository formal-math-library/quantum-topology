/-
A closed negative definite four-manifold less a ball, as a filling of the three-sphere.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.HeegaardFloer.Reversal.Restriction
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.ChernSquare
import Canon.Lemmas.NegativeDefiniteFilling.Closed.Ball
import Canon.Lemmas.NegativeDefiniteFilling.Closed.BallComplement
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.NegativeDefiniteFilling.Domain.LevelNormal
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Square
import Canon.Lemmas.NegativeDefiniteFilling.SecondBetti
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# A closed manifold less a ball

A connected closed negative definite four-manifold less an open ball is a connected negative
definite filling of the three-sphere with the same second Betti number, and a `Spin^c` structure
of the closed manifold restricts to one with the same square.

## Main results

* `FloerAnalysis.exists_filling_of_closed`: the filling.
-/

open Set Function Metric Topology Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The three-sphere with the reversed orientation is a rational homology sphere. -/
theorem isRationalHomologySphere_sphere_reverse :
    Manifold3.IsRationalHomologySphere (𝓡 3)
      (BordismB.ClosedOrientedManifold.sphere 3).reverse.carrier := by
  show Manifold3.IsRationalHomologySphere (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
      (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv
    Finite.of_subsingleton⟩

/-- Two bases which are positive together are positive together for the reversed orientations. -/
private theorem basis_orientation_eq_neg_iff {m n : ℕ} {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {b : Module.Basis (Fin m) ℝ V} {c : Module.Basis (Fin n) ℝ W}
    {x : _root_.Orientation ℝ V (Fin m)} {y : _root_.Orientation ℝ W (Fin n)}
    (h : b.orientation = x ↔ c.orientation = y) :
    b.orientation = -x ↔ c.orientation = -y := by
  have key : ∀ {k : ℕ} {U : Type} [AddCommGroup U] [Module ℝ U] (a : Module.Basis (Fin k) ℝ U)
      (u : _root_.Orientation ℝ U (Fin k)), a.orientation = -u ↔ ¬ a.orientation = u := by
    intro k U _ _ a u
    constructor
    · intro h₁ h₂
      exact (a.orientation_ne_iff_eq_neg u).2
        ((neg_neg u).symm.trans (congrArg Neg.neg h₁.symm)) h₂.symm
    · intro h₁
      have h₂ := (a.orientation_ne_iff_eq_neg u).1 fun e => h₁ e.symm
      exact (neg_neg a.orientation).symm.trans (congrArg Neg.neg h₂.symm)
  exact (key b x).trans ((not_congr h).trans (key c y).symm)

/-- Rational classes with unique relative lifts are the images of relative classes. -/
theorem bijective_map_id_of_isRelativeRestrictionBijective {X : Type} [TopologicalSpace X]
    {S : Set X} (hS : IsRelativeRestrictionBijective ℚ X ℚ S 2) :
    Bijective (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X)
      (mapsTo_empty (ContinuousMap.id X : X → X) S)) := by
  refine (Bijective.of_comp_iff' (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2) _).1 ?_
  rw [show relativeCohomology.forget ℚ X ℚ (∅ : Set X) 2 ∘ relativeCohomology.map ℚ ℚ 2
      (ContinuousMap.id X) (mapsTo_empty (ContinuousMap.id X : X → X) S) =
        relativeCohomology.forget ℚ X ℚ S 2 from
    funext fun a => relativeCohomology.forget_map_id ℚ ℚ 2 _ a]
  exact hS

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  [ChartedSpace (EuclideanHalfSpace 4) Z] [IsManifold (𝓡∂ 4) ∞ Z]
  [BoundarylessManifold (𝓡∂ 4) Z]

/-- A closed manifold as a bordism between empty manifolds. -/
@[reducible] def closedBordism (oZ : Manifold.Orientation (𝓡∂ 4) Z) :
    BordismB (BordismB.ClosedOrientedManifold.empty 3)
      (BordismB.ClosedOrientedManifold.empty 3) where
  carrier := Z
  orientation := oZ
  inCollar p := isEmptyElim p.2
  outCollar p := isEmptyElim p.2
  isLocalDiffeomorph_inCollar p := isEmptyElim p.2
  injective_inCollar p := isEmptyElim p.2
  preserves_inCollar p := isEmptyElim p.2
  isLocalDiffeomorph_outCollar p := isEmptyElim p.2
  injective_outCollar p := isEmptyElim p.2
  reverses_outCollar p := isEmptyElim p.2
  disjoint_range := Set.disjoint_left.2 fun z ⟨p, _⟩ => isEmptyElim p.2
  boundary_eq := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    simp [Set.eq_empty_of_isEmpty]

/-- **A closed manifold less a ball.** -/
theorem exists_filling_of_closed {oZ : Manifold.Orientation (𝓡∂ 4) Z} (hZ : IsNegativeDefinite oZ)
    {s : SpinCStructure oZ} {q : ℚ} (hq : IsChernSquare oZ s q) :
    ∃ (V : BordismB (BordismB.ClosedOrientedManifold.sphere 3)
        (BordismB.ClosedOrientedManifold.empty 3))
      (s' : SpinCStructure V.orientation)
      (t : Manifold.VectorFieldClass (𝓡 3)
        (BordismB.ClosedOrientedManifold.sphere 3).reverse.carrier),
      ConnectedSpace V.carrier ∧
        (BordismB.ClosedOrientedManifold.sphere 3).reverse.orientation.IsBoundary V.inEnd
          V.orientation ∧
        IsNegativeDefinite V.orientation ∧
        RestrictsTo (BordismB.ClosedOrientedManifold.sphere 3).reverse.orientation V.inEnd s' t ∧
        IsChernSquare V.orientation s' q ∧
        finrank ℤ (singularCohomologyB ℤ V.carrier ℤ 2) =
          finrank ℤ (singularCohomologyB ℤ Z ℤ 2) := by
  classical
  obtain ⟨S, c, c', rfl, hc, hc', hcup⟩ := hq
  let W := closedBordism oZ
  obtain ⟨x⟩ : Nonempty Z := inferInstance
  obtain ⟨i, hi, hiP⟩ := W.exists_isBall_sphere_avoid (x := x) BoundarylessManifold.isInteriorPoint
    S.punctures
  obtain ⟨B, V, j₁, j, hG, hdom, hr₁, hr, hin, hout⟩ :=
    BordismB.exists_isGluing_ball (by norm_num) hi
  have hVc : ConnectedSpace V.carrier := by
    have : ConnectedSpace W.carrier := ‹ConnectedSpace Z›
    exact BordismB.IsPuncture.connectedSpace (i := i) (W := W) (by norm_num)
      ⟨hi, j, hdom, hr, hin, hout⟩
  obtain ⟨hji, hjs, -, hjo⟩ := hdom
  let jC : C(V.carrier, Z) := ⟨j, hjs.continuous⟩
  -- the boundary
  have hbd : (BordismB.ClosedOrientedManifold.sphere 3).reverse.orientation.IsBoundary V.inEnd
      V.orientation := by
    have h : (BordismB.ClosedOrientedManifold.sphere 3).reverse.orientation.IsBoundary V.inEnd
        (- -V.orientation) := by
      obtain ⟨h₁, h₂, h₃, h₄, e, h₅⟩ := BordismB.isBoundary_outEnd V.reverse
      refine ⟨h₁, h₂, h₃, h₄, e, fun x b c hc hb => ?_⟩
      -- the instances on the tangent spaces are read off from `h₅`
      first
        | have h₆ := @basis_orientation_eq_neg_iff _ _ _ _ (_) (_) (_) (_) _ _ _ _
            (h₅ x b c hc hb)
          exact h₆
        | have h₆ := basis_orientation_eq_neg_iff (V := EuclideanSpace ℝ (Fin 3))
            (W := EuclideanSpace ℝ (Fin 4)) (b := b) (c := c) (h₅ x b c hc hb)
          exact h₆
    rwa [Manifold.Orientation.neg_neg] at h
  have hbV := isRelativeRestrictionBijective_boundary isRationalHomologySphere_sphere_reverse hbd
  have hbZ : IsRelativeRestrictionBijective ℚ Z ℚ ((𝓡∂ 4).boundary Z) 2 :=
    relativeCohomology.forget_empty_bijective ℚ ℚ ModelWithCorners.Boundaryless.boundary_eq_empty 2
  -- restriction of classes
  have hres : Bijective (relativeCohomology.map ℚ ℚ 2 jC (mapsTo_empty (jC : V.carrier → Z) ∅)) :=
    bijective_map_ballComplement
      isRationalHomologySphere_sphere_reverse.subsingleton_singularCohomologyB_one
      (isRationalHomologySphere_sphere_reverse.subsingleton_singularCohomologyB_two
        (BordismB.ClosedOrientedManifold.sphere 3).reverse.orientation)
      hi.isOpenEmbedding ((isCompact_closedBall _ _).image hi.1.contMDiff.continuous).isClosed jC
      (hjs.continuous.isClosedEmbedding hji).isEmbedding hr
  obtain ⟨z, hz⟩ := hZ.1
  have hsq : ∀ d q', IsCupSquare oZ d q' →
      IsCupSquare V.orientation (relativeCohomology.map ℚ ℚ 2 jC (mapsTo_empty _ _) d) q' := by
    intro d q' hd
    have hB : relativeCohomology.map ℚ ℚ 2 ⟨j₁, hG.continuous_left⟩ (mapsTo_empty _ _) d =
        (0 : relativeCohomology ℚ B.carrier ℚ ∅ 2) := by
      have hj₁ : IsClosedEmbedding j₁ := hG.continuous_left.isClosedEmbedding hG.injective_left
      have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
      have : ContractibleSpace B.carrier :=
        (hj₁.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr (show range j₁ =
            range (i ∘ (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → _)) by
              rw [hr₁, range_comp, Subtype.range_coe])).trans
          (hi.isOpenEmbedding.isEmbedding.comp
            Topology.IsEmbedding.subtypeVal).toHomeomorph.symm)).contractibleSpace
      have := subsingleton_singularCohomology_of_contractibleSpace ℚ B.carrier ℚ two_ne_zero
      exact (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).1.subsingleton.elim _ _
    obtain ⟨q'', h1, h2⟩ := exists_isCupSquare_right hG
      (Set.disjoint_left.2 fun _ _ ⟨y, _⟩ => isEmptyElim y) d hB (by
        have := subsingleton_singularCohomology_of_isEmpty
          (X := (BordismB.ClosedOrientedManifold.empty 3).carrier) (R := ℚ) (A := ℚ) 2
        exact (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).1.subsingleton.elim _ _)
    obtain ⟨_, -, hu⟩ := existsUnique_isCupSquare hbZ hz d
    rw [hu q' hd, ← hu q'' h1]
    exact h2
  -- the pair
  have hP : ∀ y, j y ∈ S.punctures → (𝓡∂ 4).IsInteriorPoint y := fun y hy => by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint y).2 fun hb => ?_
    obtain ⟨u, hu⟩ : y ∈ range V.inEnd := hbd.2.2.1.ge hb
    rw [← hu] at hy
    exact hiP _ u.2 ((congrArg (· ∈ S.punctures) (hin u)).mp hy)
  let S' := S.pullback hjo hji hjs hP
  -- the normal
  have hrad : ∀ u : (BordismB.ClosedOrientedManifold.sphere 3).carrier,
      Manifold.radial ((0 : ℝ), u) = (u.1 : EuclideanSpace ℝ (Fin 4)) := fun u => by
    simp [Manifold.radial]
  have hlt : ∀ u : (BordismB.ClosedOrientedManifold.sphere 3).carrier, -1 < ((0 : ℝ), u).1 :=
    fun _ => neg_one_lt_zero
  obtain ⟨v, hv, hpos⟩ := exists_isPositiveNormal_of_bicollar
    (oY := (BordismB.ClosedOrientedManifold.sphere 3).orientation) S (β := i ∘ Manifold.radial)
    (fun u => IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_radial (hlt u)) (hi.1 _))
    (fun u => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hi.2.2 _)
      (Manifold.preservesAt_radial (by norm_num) (hlt u))
      ((hi.1 _).contMDiffAt.mdifferentiableAt (by simp))
      (Manifold.contMDiff_radial.mdifferentiableAt (by simp)))
    (fun u h => hiP _ u.2 ((congrArg (fun w => i w ∈ S.punctures) (hrad u)).mp h))
  have hje : (fun u => (i ∘ Manifold.radial) ((0 : ℝ), u)) = j ∘ V.inEnd :=
    funext fun u => (congrArg i (hrad u)).trans (hin u).symm
  replace hpos : IsPositiveNormal (BordismB.ClosedOrientedManifold.sphere 3).orientation
      (j ∘ V.inEnd) S.J v := by
    convert hpos using 1
    exact hje.symm
  have hrestr : RestrictsTo (BordismB.ClosedOrientedManifold.sphere 3).reverse.orientation V.inEnd
      S'.spinC (Manifold.VectorFieldClass.mk _ hv.neg) :=
    ⟨⟨V.contMDiff_inEnd, V.isClosedEmbedding_inCollar_zero, hbd.2.2.2.1,
        fun u => hbd.2.2.1.le ⟨u, rfl⟩⟩, S', rfl, _, hv.neg,
      (IsPositiveNormal.pullback hjo hjs V.contMDiff_inEnd hpos).neg, rfl⟩
  refine ⟨V, S'.spinC, _, hVc, hbd, ⟨Manifold.exists_isFundamentalCycle_halfSpace (m := 3) _,
    fun a ha q'' hq'' => ?_⟩, hrestr, ⟨S', _, _, rfl, hc.pullback hjo, hc'.map jC, hsq _ _ hcup⟩,
    ?_⟩
  · obtain ⟨d, hd⟩ := hres.2 (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _)
      (mapsTo_empty _ _) a)
    obtain ⟨b, rfl⟩ := (bijective_map_id_of_isRelativeRestrictionBijective hbZ).2 d
    obtain ⟨q', hq', -⟩ := existsUnique_isCupSquare hbZ hz
      (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id Z) (mapsTo_empty _ _) b)
    obtain ⟨zV, hzV⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 3) V.orientation
    obtain ⟨_, -, hu⟩ := existsUnique_isCupSquare hbV hzV
      (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _) (mapsTo_empty _ _) a)
    have h1 := hsq _ _ hq'
    rw [hd] at h1
    rw [hu q'' hq'', ← hu q' h1]
    refine hZ.2 b (fun h0 => ha ?_) q' hq'
    refine (bijective_map_id_of_isRelativeRestrictionBijective hbV).1 ?_
    rw [← hd, h0, map_zero, map_zero, map_zero]
  · rw [← finrank_relativeCohomology_boundary hbV, ← finrank_relativeCohomology_boundary hbZ]
    exact ((LinearEquiv.ofBijective _
      (bijective_map_id_of_isRelativeRestrictionBijective hbV)).trans
      ((LinearEquiv.ofBijective _ hres).symm.trans (LinearEquiv.ofBijective _
        (bijective_map_id_of_isRelativeRestrictionBijective hbZ)).symm)).finrank_eq

end FloerAnalysis

end
