/-
Tests for homology cobordism.
-/
import Canon.Manifold.HomologyCobordant
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Bordism.PositivePoint
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Manifold.OneManifold.Boundary
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer
import Canon.Lemmas.SingularHomology.Basic
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Manifold.OrientedCobordism.Sanity
import Canon.Bordism.Monoidal

/-!
# Tests for homology cobordism

* Every closed oriented manifold of positive dimension is homology cobordant to itself, by the
  cylinder: in particular the three-sphere; and so is the positive point, by the segment.
* Homology cobordism is symmetric, is unchanged when both orientations are reversed, and makes
  the homology of the two manifolds isomorphic in every degree; so a manifold homology cobordant
  over `ℤ` to an integral homology sphere of dimension three has trivial first homology.
* The positive point is not homology cobordant to the negative point; the empty manifold is
  homology cobordant to itself and to no manifold with a point, although two points bound a
  segment and the sphere bounds the ball.
* The ring matters: over the zero ring the two points are homology cobordant to the empty
  manifold, by the segment.
* The three-sphere is not homology cobordant over `ℤ` to real projective space.
-/

namespace Manifold.HomologyCobordantSanity

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology Set

noncomputable section

variable {R : Type} [CommRing R] {n : ℕ}
  {Y₀ : Type} [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]
  [IsManifold (𝓡 n) ∞ Y₀]
  {Y₁ : Type} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
  [IsManifold (𝓡 n) ∞ Y₁]
  {o₀ : Orientation (𝓡 n) Y₀} {o₁ : Orientation (𝓡 n) Y₁}

/-- Property. Homology cobordism is symmetric. -/
theorem symm (h : AreHomologyCobordant R o₀ o₁) : AreHomologyCobordant R o₁ o₀ := by
  obtain ⟨W, _, _, _, _, _, oW, j, hj, hk⟩ := h
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, -oW,
    j.comp ⟨Sum.swap, continuous_sum_swap⟩, hj.swap, fun k => ⟨(hk k).2, (hk k).1⟩⟩

/-- Property. Reversing both orientations keeps homology cobordism. -/
theorem neg (h : AreHomologyCobordant R o₀ o₁) : AreHomologyCobordant R (-o₀) (-o₁) := by
  obtain ⟨W, _, _, _, _, _, oW, j, hj, hk⟩ := h
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, -oW, j,
    hj.neg, hk⟩

/-- Property. Homology cobordant manifolds have isomorphic homology in every degree. -/
theorem nonempty_linearEquiv (h : AreHomologyCobordant R o₀ o₁) (k : ℕ) :
    Nonempty
      ((((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).obj (TopCat.of Y₀)) ≃ₗ[R]
        (((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).obj (TopCat.of Y₁))) := by
  obtain ⟨W, _, _, _, _, _, oW, j, hj, hk⟩ := h
  have := (hk k).1
  have := (hk k).2
  exact ⟨(asIso (((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (j.comp ⟨Sum.inl, continuous_inl⟩))) ≪≫
    (asIso (((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (j.comp ⟨Sum.inr, continuous_inr⟩)))).symm).toLinearEquiv⟩

/-- Property. The path components of homology cobordant manifolds correspond. -/
theorem nonempty_zerothHomotopy_equiv [Nontrivial R] (h : AreHomologyCobordant R o₀ o₁) :
    Nonempty (ZerothHomotopy Y₀ ≃ ZerothHomotopy Y₁) :=
  (nonempty_linearEquiv h 0).elim fun e =>
    nonempty_zerothHomotopy_equiv_of_singularHomologyZero (LinearEquiv.refl R R)
      (LinearEquiv.refl R R) e

/-- Non-example. No manifold with a point is homology cobordant to the empty manifold. -/
theorem not_of_isEmpty [Nontrivial R] [IsEmpty Y₀] [Nonempty Y₁] :
    ¬ AreHomologyCobordant R o₀ o₁ := fun h => by
  obtain ⟨e⟩ := nonempty_zerothHomotopy_equiv h
  obtain ⟨y⟩ := ‹Nonempty Y₁›
  obtain ⟨x⟩ := Quotient.exists_rep (e.symm (Quotient.mk _ y))
  exact isEmptyElim x

/-- Link. A manifold homology cobordant over the integers to an integral homology three-sphere
has trivial first homology. -/
theorem subsingleton_homology_one {Y Y' : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Orientation (𝓡 3) Y} {o' : Orientation (𝓡 3) Y'}
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y) (h : AreHomologyCobordant ℤ o o') :
    Subsingleton (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Y')) := by
  have hs := hY.2.2.2.2.2
  have := hs
  have : Subsingleton (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Y)) :=
    (singularHomologyLinearEquivOfCoefficients
      (A := ModuleCat.of ℤ (ULift.{0} ℤ)) (B := ModuleCat.of ℤ ℤ) ULift.moduleEquiv 1 Y).symm
      |>.toEquiv.subsingleton
  exact (nonempty_linearEquiv h 1).elim fun e => e.toEquiv.symm.subsingleton

/-- A section `x ↦ (t, x)` of the projection of a cylinder induces isomorphisms of homology. -/
theorem isIso_map_section {X : Type} [TopologicalSpace X] (t : Icc (0 : ℝ) 1)
    (i : C(X, Icc (0 : ℝ) 1 × X)) (hi : ∀ x, i x = (t, x)) (k : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom i)) := by
  let e : ContinuousMap.HomotopyEquiv X (Icc (0 : ℝ) 1 × X) :=
    { toFun := i
      invFun := ⟨Prod.snd, continuous_snd⟩
      left_inv := by
        have : (⟨Prod.snd, continuous_snd⟩ : C(Icc (0 : ℝ) 1 × X, X)).comp i =
            ContinuousMap.id X := ContinuousMap.ext fun x => by simp [hi]
        rw [this]
      right_inv := ⟨{
        toFun := fun p => (projIcc 0 1 zero_le_one
          ((1 - (p.1 : ℝ)) * (t : ℝ) + (p.1 : ℝ) * (p.2.1 : ℝ)), p.2.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun p => by simp [hi]
        map_one_left := fun p => by simp }⟩ }
  exact (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of R R) k e).isIso_hom

/-- Example. A closed oriented manifold of positive dimension is homology cobordant to itself, by
the cylinder over it. -/
theorem refl [NeZero n] (M : BordismB.ClosedOrientedManifold n) :
    AreHomologyCobordant R M.orientation M.orientation := by
  let W := BordismB.cylinder M
  let j : C(M.carrier ⊕ M.carrier, W.carrier) :=
    ⟨Sum.elim W.inEnd W.outEnd, W.inEnd.continuous.sumElim W.outEnd.continuous⟩
  have he : ⇑W.bendIn.outEnd ∘ Sum.swap = ⇑j := by
    funext p
    rcases p with x | x <;> rfl
  refine ⟨W.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    W.orientation, j, ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · exact ContMDiff.sumElim W.contMDiff_inEnd W.contMDiff_outEnd
  · exact (congrArg (fun f : M.carrier ⊕ M.carrier → W.carrier =>
      ((-M.orientation).sum M.orientation).IsBoundary f W.orientation) he).mp
      (BordismB.isBoundary_outEnd W.bendIn).comp_sumSwap
  · exact isIso_map_section _ _ (fun x => BordismB.inEnd_cylinder_apply M x) k
  · exact isIso_map_section _ _ (fun x => BordismB.outEnd_cylinder_apply M x) k

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Example. The three-sphere is homology cobordant to itself over any ring. -/
theorem refl_sphere_three (o : Orientation (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    AreHomologyCobordant R o o :=
  refl { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o }

/-- Non-example. Over the integers the three-sphere is not homology cobordant to real projective
space, which has first homology of order two. -/
theorem not_sphere_three_projectiveSpace (o : Orientation (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (o' : Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    ¬ AreHomologyCobordant ℤ o o' := fun h => by
  have hs := subsingleton_homology_one Manifold3.isIntegralHomologySphere_sphere h
  have := Manifold3.SphereQuotient.boundarylessManifold Quaternion.signSubgroup
  refine Manifold3.not_isIntegralHomologySphere_projectiveSpace
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact (singularHomologyLinearEquivOfCoefficients
    (A := ModuleCat.of ℤ (ULift.{0} ℤ)) (B := ModuleCat.of ℤ ℤ) ULift.moduleEquiv 1
      (Manifold3.SphereQuotient Quaternion.signSubgroup)).toEquiv.subsingleton

/-- Non-example. The three-sphere bounds the ball, and is not homology cobordant to the empty
manifold. -/
theorem not_empty_sphere_three [Nontrivial R] (o : Orientation (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ AreHomologyCobordant R (BordismB.ClosedOrientedManifold.empty 3).orientation o :=
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  not_of_isEmpty

section Point

/-- The unit interval as a manifold of dimension `0 + 1`. -/
local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

/-- The inclusion of a point in the segment induces isomorphisms of homology. -/
theorem isIso_map_const (t : Icc (0 : ℝ) 1)
    (i : C(EuclideanSpace ℝ (Fin 0), Icc (0 : ℝ) 1)) (hi : ∀ x, i x = t) (k : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom i)) := by
  let e : ContinuousMap.HomotopyEquiv (EuclideanSpace ℝ (Fin 0)) (Icc (0 : ℝ) 1) :=
    { toFun := i
      invFun := ContinuousMap.const _ 0
      left_inv := by
        have : (ContinuousMap.const _ 0).comp i =
            ContinuousMap.id (EuclideanSpace ℝ (Fin 0)) :=
          ContinuousMap.ext fun x => Subsingleton.elim _ _
        rw [this]
      right_inv := ⟨{
        toFun := fun p => projIcc 0 1 zero_le_one
          ((1 - (p.1 : ℝ)) * (t : ℝ) + (p.1 : ℝ) * (p.2 : ℝ))
        continuous_toFun := by fun_prop
        map_zero_left := fun p => by simp [hi]
        map_one_left := fun p => by simp }⟩ }
  exact (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of R R) k e).isIso_hom

/-- Example. The positive point is homology cobordant to itself, by the segment. -/
theorem refl_point :
    AreHomologyCobordant R (Orientation.euclidean 0) (Orientation.euclidean 0) := by
  refine ⟨unitInterval, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Orientation.icc 0 1,
    ⟨Sum.elim (fun _ => (0 : unitInterval)) (fun _ => 1),
      continuous_const.sumElim continuous_const⟩,
    isOrientedCobordism_unitInterval, fun k => ⟨?_, ?_⟩⟩
  · exact isIso_map_const 0 _ (fun _ => rfl) k
  · exact isIso_map_const 1 _ (fun _ => rfl) k

/-- Non-example. The positive point is not homology cobordant to the negative point: a compact
oriented one-manifold joining them would be a segment, whose end points have opposite signs. -/
theorem not_point_negPoint :
    ¬ AreHomologyCobordant ℤ (Orientation.euclidean 0) (-Orientation.euclidean 0) := by
  rintro ⟨W, _, _, _, _, _, oW, j, hj, hk⟩
  have hpc : Subsingleton (ZerothHomotopy W) := by
    have := (hk 0).1
    obtain ⟨e⟩ := nonempty_zerothHomotopy_equiv_of_singularHomologyZero (LinearEquiv.refl ℤ ℤ)
      (LinearEquiv.refl ℤ ℤ)
      (asIso (((singularHomologyFunctor (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (j.comp ⟨Sum.inl, continuous_inl⟩)))).toLinearEquiv
    exact e.symm.subsingleton
  have : PathConnectedSpace W :=
    pathConnectedSpace_iff_zerothHomotopy.2 ⟨⟨Quotient.mk _ (j (Sum.inl 0))⟩, hpc⟩
  have hb : (𝓡∂ 1).IsBoundaryPoint (j (Sum.inl 0)) := by
    show j (Sum.inl 0) ∈ (𝓡∂ 1).boundary W
    exact hj.2.2.2.1 ▸ mem_range_self _
  obtain ⟨e, he⟩ := exists_diffeomorph_icc_preserves oW hb
  have hend : ∀ t : unitInterval, t = 0 ∨ t = 1 → ∃ p, j p = e t := fun t ht => by
    have hbd : e t ∈ (𝓡∂ 1).boundary W := by
      have h0 : t ∈ (𝓡∂ 1).boundary unitInterval := by
        rw [← isOrientedCobordism_unitInterval.range_eq]
        rcases ht with rfl | rfl
        · exact ⟨Sum.inl 0, rfl⟩
        · exact ⟨Sum.inr 0, rfl⟩
      exact ((e.isLocalDiffeomorph t).isBoundaryPoint_iff (by simp)).1 h0
    rwa [← hj.2.2.2.1] at hbd
  obtain ⟨p₀, hp₀⟩ := hend 0 (Or.inl rfl)
  obtain ⟨p₁, hp₁⟩ := hend 1 (Or.inr rfl)
  have hint := (isOrientedCobordism_unitInterval).2
  have key := hint.preservesAt_of_comp_eventuallyEq hj.2 (π := e)
    (φ := Sum.elim (fun _ => p₀) fun _ => p₁) (x := Sum.inr 0)
    ((e.mdifferentiable (by simp)) _) (he _)
    (((ContMDiff.sumElim (I := 𝓡 0) (J := 𝓡 0) (n := 1) contMDiff_const
      contMDiff_const) _).mdifferentiableAt one_ne_zero)
    (Filter.Eventually.of_forall fun p => by
      rcases p with u | u
      · exact hp₀.symm
      · exact hp₁.symm)
  obtain ⟨A, -, hA⟩ := key
  have hA' : A = LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)) :=
    LinearEquiv.ext fun v => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  subst hA'
  replace hA := (Orientation.reindex_finCongr_map_refl (E := EuclideanSpace ℝ (Fin 0)) _ _).symm.trans hA
  have hsign : ∀ p, ((-Orientation.euclidean 0).sum (-Orientation.euclidean 0)).toFun p =
      -(Orientation.euclidean 0).toFun 0 := by
    rintro (u | u) <;> obtain rfl : u = 0 := Subsingleton.elim _ _ <;> rfl
  exact Module.Ray.ne_neg_self _ (hA.trans (hsign _))

/-- Non-example. Two points of opposite signs bound the segment, and are not homology cobordant
to the empty manifold. -/
theorem not_empty_two_points :
    ¬ AreHomologyCobordant ℤ (BordismB.ClosedOrientedManifold.empty 0).orientation
      ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)) :=
  not_of_isEmpty

/-- Example. Over the zero ring, which asks for nothing beyond an oriented cobordism, the two
points of opposite signs are homology cobordant to the empty manifold, so the ring counts. -/
theorem empty_two_points_of_subsingleton [Subsingleton R] :
    AreHomologyCobordant R (BordismB.ClosedOrientedManifold.empty 0).orientation
      ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)) := by
  let e : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0) → unitInterval :=
    Sum.elim (fun _ => 0) fun _ => 1
  have he : Continuous e := continuous_const.sumElim continuous_const
  refine ⟨unitInterval, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Orientation.icc 0 1,
    ⟨Sum.elim (fun x => isEmptyElim x) e, (continuous_of_discreteTopology).sumElim he⟩,
    (isOrientedCobordism_iff_of_isEmpty_left _ e).2 isOrientedCobordism_unitInterval, fun k => ?_⟩
  have hb : ∀ {A B : ModuleCat R} (f : A ⟶ B), IsIso f := fun {A B} f => by
    have := Module.subsingleton R A
    have := Module.subsingleton R B
    exact (ConcreteCategory.isIso_iff_bijective f).2
      ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨hb _, hb _⟩

end Point

end

end Manifold.HomologyCobordantSanity
