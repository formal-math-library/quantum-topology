/-
The ribbon graph that a closed diagram of the cube draws in the 3-sphere, and the class of the
complement of the round annulus with a given value on its meridians.
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.RibbonGraph.RoundSphere
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Ribbon graphs of the 3-sphere drawn in the cube

The inverse stereographic projection identifies space with the complement of a point of the
3-sphere.  A closed ribbon diagram `Λ` of the cube, read through it, is a drawing
`RibbonGraphB.sphereDrawing Λ` in the 3-sphere, and draws the ribbon graph
`RibbonGraphB.sphereGraph Λ` of the 3-sphere.

For the round annulus, the graph so drawn is a round circle of the 3-sphere, which is not the
great circle of `RibbonGraphB.roundGraph`: the two differ by the similarity
`RibbonGraphB.roundScale` of `ℝ³`, which extends to a homeomorphism
`RibbonGraphB.roundHomeomorph` of the 3-sphere fixing the pole, smooth and orientation-preserving
away from the pole.  Pulling back along it the class
`RibbonGraphB.roundClass` of the complement of the great circle gives a class
`RibbonGraphB.sphereRoundClass` of the complement of the drawn circle, which takes the value `a`
on the meridians of the annulus directed as its parametrization and `-a` on those of the annulus
directed against it (`RibbonGraphB.evalLoop_sphereRoundClass_of_isMeridian`).

This file contains lemmas and the auxiliary objects they are about.
-/

open CategoryTheory MonoidalCategory Set Metric AlgebraicTopology
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The inverse stereographic projection on `ℝ × ℝ × ℝ` is the composite of the identification
of space with Euclidean 3-space and of `Knot.stereoInv`. -/
theorem stereoInv_coords_eq :
    (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) =
      fun p : ℝ × ℝ × ℝ => Knot.stereoInv (Skein.ofCoords3 p) := by
  funext p
  rw [Skein.ofCoords3_apply]

/-- The inverse stereographic projection on `ℝ × ℝ × ℝ` is smooth. -/
theorem contMDiff_stereoInv_coords : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
    (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) := by
  rw [stereoInv_coords_eq]
  exact contMDiff_stereoInv_ofCoords3

/-- The inverse stereographic projection on `ℝ × ℝ × ℝ` carries the standard orientation of
space to the standard orientation of the 3-sphere. -/
theorem preserves_stereoInv_coords :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.sphereOrientation 3) (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) := by
  rw [stereoInv_coords_eq]
  exact preserves_stereoInv_ofCoords3

/-- The drawing in the 3-sphere of a closed ribbon diagram `Λ` of the cube by the inverse
stereographic projection, which sends the point `(x, y, t)` of space to the point that
`Knot.stereoInv` attaches to the point of `ℝ³` with these coordinates. -/
def sphereDrawing (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    InManifold.Drawing C (Manifold.sphereOrientation 3) :=
  InManifold.Drawing.mk Λ univ (fun p => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) isOpen_univ
    (subset_univ _) contMDiff_stereoInv_coords.contMDiffOn
    (by
      rw [stereoInv_coords_eq]
      exact injective_stereoInv_ofCoords3.injOn)
    fun p _ => preserves_stereoInv_coords p

/-- The ribbon graph of the 3-sphere drawn by a closed ribbon diagram `Λ` of the cube: the image
of `Λ` under the inverse stereographic projection. -/
def sphereGraph (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    InManifold C (Manifold.sphereOrientation 3) :=
  (sphereDrawing Λ).graph

/-- The points of the graph drawn in the 3-sphere by a diagram are the images of the points of
the diagram under the inverse stereographic projection. -/
theorem sphereGraph_support (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (sphereGraph Λ).support =
      (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) '' Λ.support :=
  (sphereDrawing Λ).support_graph

/-- The similarity `x ↦ 4 (x - (1/2, 1/2, 1/2))` of Euclidean 3-space, as a homeomorphism. -/
def roundScaleHomeomorph : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (Homeomorph.addRight (-(!₂[1 / 2, 1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 3)))).trans
    (Homeomorph.smulOfNeZero (4 : ℝ) (by norm_num))

/-- On the point of Euclidean 3-space with the coordinates of `p`, the similarity is
`RibbonGraphB.roundScale p`. -/
theorem roundScaleHomeomorph_coords (p : ℝ × ℝ × ℝ) :
    roundScaleHomeomorph !₂[p.1, p.2.1, p.2.2] = roundScale p := by
  rw [roundScale, Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> simp [roundScaleHomeomorph] <;> ring

/-- The homeomorphism of the 3-sphere that extends the similarity `RibbonGraphB.roundScale` of
`ℝ³`, read through the inverse stereographic projection, and fixes the pole. -/
def roundHomeomorph : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.onePointHomeomorphSphere.symm.trans
    (roundScaleHomeomorph.onePointCongr.trans Knot.onePointHomeomorphSphere)

/-- The homeomorphism `RibbonGraphB.roundHomeomorph` reads the inverse stereographic projection
as the chart `RibbonGraphB.roundChart`: it takes the round circle of the cube, read in the
3-sphere, to the great circle. -/
theorem roundHomeomorph_stereoInv (p : ℝ × ℝ × ℝ) :
    roundHomeomorph (Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) = roundChart p := by
  have h : Knot.onePointHomeomorphSphere.symm (Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) =
      ((!₂[p.1, p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3)) :
        OnePoint (EuclideanSpace ℝ (Fin 3))) := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  simp only [roundHomeomorph, Homeomorph.trans_apply, h, Homeomorph.onePointCongr_apply,
    OnePoint.map_some]
  rw [roundScaleHomeomorph_coords]
  rfl

/-- The differential of the inverse stereographic projection on `ℝ × ℝ × ℝ` is bijective at
every point. -/
theorem bijective_mfderiv_stereoInv_coords (p : ℝ × ℝ × ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3)
      (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) p) := by
  obtain ⟨A, hA, -⟩ := preserves_stereoInv_coords p
  have h : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3)
      (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) p) = ⇑A :=
    funext fun v => (hA v).symm
  rw [h]
  exact A.bijective

/-- The homeomorphism `RibbonGraphB.roundHomeomorph` is smooth at every point of the 3-sphere
other than the pole: read through the inverse stereographic projection, which is a local
diffeomorphism, it is the smooth chart `RibbonGraphB.roundChart`. -/
theorem contMDiffAt_roundHomeomorph_stereoInv (p : ℝ × ℝ × ℝ) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ roundHomeomorph (Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) :=
  Manifold.contMDiffAt_of_comp_eventuallyEq
    (f := fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) (f' := roundChart)
    (φ := roundHomeomorph) (by simp) (contMDiff_stereoInv_coords p)
    (bijective_mfderiv_stereoInv_coords p) (contMDiff_roundChart p)
    (Filter.Eventually.of_forall roundHomeomorph_stereoInv)

/-- The homeomorphism `RibbonGraphB.roundHomeomorph` preserves the orientation of the 3-sphere at
every point other than the pole. -/
theorem preservesAt_roundHomeomorph_stereoInv (p : ℝ × ℝ × ℝ) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) roundHomeomorph
      (Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) := by
  have hcomp : roundHomeomorph ∘ (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) =
      roundChart := funext roundHomeomorph_stereoInv
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (j := fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) (preserves_stereoInv_coords p)
    ?_ ((contMDiffAt_roundHomeomorph_stereoInv p).mdifferentiableAt (by simp))
    ((contMDiff_stereoInv_coords p).mdifferentiableAt (by simp))
  rw [hcomp]
  exact preserves_roundChart p

/-- The homeomorphism `RibbonGraphB.roundHomeomorph` carries the complement of the round annulus
drawn in the 3-sphere by the inverse stereographic projection into the complement of the great
circle. -/
theorem roundHomeomorph_mem_compl (X : C) (d : Bool)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ ((sphereGraph (Diagram.roundAnnulus X d)).support)ᶜ) :
    roundHomeomorph y ∈ ((roundGraph X d).support)ᶜ := by
  rw [sphereGraph_support] at hy
  rw [roundGraph_support_eq_image]
  rintro ⟨q, hq, hqy⟩
  refine hy ⟨q, hq, roundHomeomorph.injective ?_⟩
  rw [← hqy]
  exact roundHomeomorph_stereoInv q

/-- The homeomorphism `RibbonGraphB.roundHomeomorph`, as a map from the complement of the round
annulus drawn by the inverse stereographic projection to the complement of the great circle. -/
def roundComplMap (X : C) (d : Bool) :
    C(↥((sphereGraph (Diagram.roundAnnulus X d)).support)ᶜ, ↥((roundGraph X d).support)ᶜ) where
  toFun y := ⟨roundHomeomorph y, roundHomeomorph_mem_compl X d y.2⟩
  continuous_toFun := (roundHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _

/-- The class of `H¹(S³ ∖ K; A)`, for the round annulus `K` drawn in the 3-sphere by the inverse
stereographic projection, that takes the value `k • a` on a loop winding `k` times around `K`:
the pull-back of `RibbonGraphB.roundClass` by the homeomorphism that takes `K` to the great
circle. -/
def sphereRoundClass (X : C) (d : Bool) (A : Type*) [AddCommGroup A] (a : A) :
    singularCohomologyB ℤ ↥((sphereGraph (Diagram.roundAnnulus X d)).support)ᶜ A 1 :=
  singularCohomologyB.map ℤ A 1 (roundComplMap X d) (roundClass X d A a)

/-- **The value of the class on the meridians.**  The class `RibbonGraphB.sphereRoundClass X d A a`
takes the value `a` on every meridian of the round annulus directed as its parametrization, and
the value `-a` on every meridian of the round annulus directed against it. -/
theorem evalLoop_sphereRoundClass_of_isMeridian (X : C) (d : Bool) {A : Type*} [AddCommGroup A]
    (a : A) (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (μ : C(Circle, ↥((sphereGraph (Diagram.roundAnnulus X d)).support)ᶜ))
    (hμ : (sphereGraph (Diagram.roundAnnulus X d)).IsMeridian e μ) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) (sphereRoundClass X d A a) =
      roundSign d • a := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨N, β, hN, hdisc, hsm, -, hpres, hmeet, ⟨_, a', ν, -, -, ha, hmem⟩, hμz⟩ := hμ
  obtain ⟨z₀, ⟨r, s, -, k, hk, b, -, c, rfl⟩, hz⟩ := hmem
  have h0 : Knot.stereoInv !₂[(roundStrand s).1, (roundStrand s).2.1, (roundStrand s).2.2] =
      β 0 := congrArg Sigma.fst hz
  have h0N : (0 : ℝ × ℝ × ℝ) ∈ N := hdisc 0 (by simp)
  have hβd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0 :=
    (hsm.contMDiffAt (hN.mem_nhds h0N)).mdifferentiableAt (by simp)
  have hRd : MDifferentiableAt (𝓡 3) (𝓡 3) roundHomeomorph (β 0) := by
    rw [← h0]
    exact (contMDiffAt_roundHomeomorph_stereoInv _).mdifferentiableAt (by simp)
  -- the disc, read through the homeomorphism
  have hc : ContinuousOn (roundHomeomorph ∘ β) {q | q.1 ^ 2 + q.2.1 ^ 2 ≤ 1 ∧ q.2.2 = 0} := by
    refine roundHomeomorph.continuous.comp_continuousOn (hsm.continuousOn.mono ?_)
    rintro ⟨x, y, z⟩ ⟨h1, h2⟩
    obtain rfl : z = 0 := h2
    exact hdisc ⟨x, y⟩ ((mem_closedBall_iff_sq_add_sq_le_one _).2 h1)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (roundHomeomorph ∘ β) 0 := hRd.comp 0 hβd
  have ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) (roundHomeomorph ∘ β) 0 := by
    refine Manifold.Orientation.PreservesAt.comp ?_ (hpres 0 h0N) hRd hβd
    rw [← h0]
    exact preservesAt_roundHomeomorph_stereoInv _
  have hne : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      (roundHomeomorph ∘ β) (x, y, 0) ∈ (roundGraph X d).support → x = 0 ∧ y = 0 := by
    intro x y hxy hmem
    have h1 : (⟨x, y⟩ : ℂ) = 0 := by
      refine hmeet ⟨x, y⟩ ((mem_closedBall_iff_sq_add_sq_le_one _).2 hxy) ?_
      by_contra hnot
      exact roundHomeomorph_mem_compl X d hnot hmem
    exact ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩
  have h0' : (roundHomeomorph ∘ β) 0 = roundChart (roundStrand s) := by
    show roundHomeomorph (β 0) = _
    rw [← h0]
    exact roundHomeomorph_stereoInv _
  -- the direction of the great circle at the centre of the disc
  set G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4) :=
    fun y => (roundHomeomorph y : EuclideanSpace ℝ (Fin 4)) with hG
  have hGd : ∀ p : ℝ × ℝ × ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G
      (Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) := fun p =>
    (((contMDiff_coe_sphere (m := 1)) _).mdifferentiableAt one_ne_zero).comp _
      ((contMDiffAt_roundHomeomorph_stereoInv p).mdifferentiableAt (by simp))
  have hτ : fderiv ℝ (fun q => ((roundHomeomorph ∘ β) q : EuclideanSpace ℝ (Fin 4))) 0 a' =
      fderiv ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4))) (roundStrand s)
        ((k * outward d) • deriv roundStrand s) := by
    have h1 := congrArg (fun z : Σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
        (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G z.1 z.2.1 : EuclideanSpace ℝ (Fin 4))) hz
    have h2 : fderiv ℝ (fun q => ((roundHomeomorph ∘ β) q : EuclideanSpace ℝ (Fin 4))) 0 a' =
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G (β 0)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0 a') := by
      have h3 := mfderiv_comp (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (g := G) 0
        (by rw [← h0]; exact hGd _) hβd
      rw [← mfderiv_eq_fderiv]
      exact DFunLike.congr_fun h3 a'
    have h4 : fderiv ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4))) (roundStrand s)
          ((k * outward d) • deriv roundStrand s) =
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G
          (Knot.stereoInv !₂[(roundStrand s).1, (roundStrand s).2.1, (roundStrand s).2.2])
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3)
            (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) (roundStrand s)
            ((k * outward d) • deriv roundStrand s)) := by
      have hjd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3)
          (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) (roundStrand s) :=
        (contMDiff_stereoInv_coords _).mdifferentiableAt (by simp)
      have h3 := mfderiv_comp (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (g := G) (roundStrand s)
        (hGd _) hjd
      have h5 : G ∘ (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) =
          fun q => (roundChart q : EuclideanSpace ℝ (Fin 4)) :=
        funext fun q => congrArg Subtype.val (roundHomeomorph_stereoInv q)
      rw [h5, mfderiv_eq_fderiv] at h3
      exact DFunLike.congr_fun h3 _
    rw [h2, h4]
    exact h1.symm
  have key := groupEquivOfEq_of_embeddedDisc_roundStrand d (roundGraph_support X d) hc hd ho hne
    ha hk h0' hτ ((roundComplMap X d).comp μ) fun z => congrArg roundHomeomorph (hμz z)
  rw [sphereRoundClass, singularCohomologyB.evalLoop_map, evalLoop_roundClass]
  exact congrArg (fun g => Multiplicative.toAdd g • a) key

end RibbonGraphB
