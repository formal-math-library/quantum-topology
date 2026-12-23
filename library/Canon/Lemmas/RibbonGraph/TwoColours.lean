/-
Two circles of the 3-sphere with two colours, and a class that winds around one of them.
-/
import Canon.Lemmas.RibbonGraph.TwoCircles
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Two edges with two colours

The diagram of the two circles `RibbonGraphB.Diagram.roundPair`, with the first circle coloured by
`X` and the second by `Y`, drawn in the 3-sphere.

* `RibbonGraphB.twoColourDrawing`: the drawing.
* `RibbonGraphB.twoColourClass X Y d A a`: the class of the complement pulled back from the
  complement of the first circle, where it takes the value `a` on a loop winding once around it.
* `RibbonGraphB.evalLoop_twoColourClass_fst`, `RibbonGraphB.evalLoop_twoColourClass_snd`: on the
  meridians of the first edge it takes the value `± a`, on those of the second the value `0`.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB

open AlgebraicTopology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The diagram of two circles, the lower one coloured by `X` and the upper one by `Y`. -/
def Diagram.twoColourPair (X Y : C) (d : Bool) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  { Diagram.roundPair X d with
    colouring := ⟨![X, Y], fun c => c.elim0⟩
    boundary_covered := by
      intro top a ha
      cases top <;> simp [Boundary.empty] at ha
    plaque_upward := fun c => c.elim0
    legs_attached := fun c => c.elim0
    free_end := by
      rintro ⟨r, e⟩ hb
      exact absurd hb.1 (by simp [Diagram.roundPair, twoAnnuliGraph]) }

/-- The two circles of two colours drawn in the 3-sphere by `RibbonGraphB.roundChart`. -/
def twoColourDrawing (X Y : C) (d : Bool) :
    InManifold.Drawing C (Manifold.sphereOrientation 3) :=
  InManifold.Drawing.mk (Diagram.twoColourPair X Y d) univ roundChart isOpen_univ (subset_univ _)
    contMDiff_roundChart.contMDiffOn injective_roundChart.injOn fun p _ => preserves_roundChart p

/-- The first edge is the great circle. -/
theorem twoColourDrawing_edge_zero (X Y : C) (d : Bool) :
    (twoColourDrawing X Y d).edge (0 : Fin 2) = Sphere3.greatCircle :=
  roundPairDrawing_edge_zero X d

/-- The complement of the two circles lies in the complement of the great circle. -/
theorem compl_support_twoColour_subset (X Y : C) (d : Bool) :
    (((twoColourDrawing X Y d).graph).support)ᶜ ⊆ ((roundGraph X d).support)ᶜ := by
  refine compl_subset_compl.2 ?_
  rw [roundGraph_support, ← twoColourDrawing_edge_zero X Y d]
  exact ((twoColourDrawing X Y d).isEdge (0 : Fin 2)).subset_support

/-- The inclusion of the complement of the two circles in the complement of the first. -/
def twoColourIncl (X Y : C) (d : Bool) :
    C(↥(((twoColourDrawing X Y d).graph).support)ᶜ, ↥((roundGraph X d).support)ᶜ) :=
  ⟨Set.inclusion (compl_support_twoColour_subset X Y d),
    continuous_inclusion (compl_support_twoColour_subset X Y d)⟩

/-- A meridian of the first edge is a meridian of the round annulus. -/
theorem isMeridian_roundGraph_of_twoColour (X Y : C) (d : Bool)
    {μ : C(Circle, ↥(((twoColourDrawing X Y d).graph).support)ᶜ)}
    (h : (twoColourDrawing X Y d).graph.IsMeridian ((twoColourDrawing X Y d).edge (0 : Fin 2)) μ) :
    (roundGraph X d).IsMeridian Sphere3.greatCircle ((twoColourIncl X Y d).comp μ) := by
  obtain ⟨N, β, hN, hdisc, hsm, hinj, hpres, hmeet, ⟨Z, a, ν, -, hx, ha, hmem⟩, hμ⟩ := h
  refine ⟨N, β, hN, hdisc, hsm, hinj, hpres,
    fun w hw hm => hmeet w hw (not_not.1 fun hn => compl_support_twoColour_subset X Y d hn hm),
    ⟨X, a, ν, isEdge_roundGraph X d, twoColourDrawing_edge_zero X Y d ▸ hx, ha, ?_⟩, hμ⟩
  obtain ⟨z, ⟨r, s, hs, k, hk, b, hb, c, rfl⟩, hz⟩ := hmem
  have hr : r = (0 : Fin 2) :=
    (twoColourDrawing X Y d).eq_of_mem_edge (ρ := r) ⟨_, ⟨s, hs, rfl⟩, congrArg Sigma.fst hz⟩ hx
  subst hr
  have hZ : X = Z := congrArg (fun z => z.2.2.2) hz
  subst hZ
  refine ⟨_, ⟨(0 : Fin 1), s, hs, k, hk, b, hb, c, rfl⟩, ?_⟩
  have e : (twoColourDrawing X Y d).diagram.strand (0 : Fin 2) = roundStrand := pairStrand_zero
  rw [e] at hz
  exact hz

/-- A meridian of the second edge is homotopic to a constant in the complement of the first. -/
theorem nullhomotopic_of_twoColour_snd (X Y : C) (d : Bool)
    {μ : C(Circle, ↥(((twoColourDrawing X Y d).graph).support)ᶜ)}
    (h : (twoColourDrawing X Y d).graph.IsMeridian ((twoColourDrawing X Y d).edge (1 : Fin 2)) μ) :
    ((twoColourIncl X Y d).comp μ).Nullhomotopic := by
  have hnull := (twoColourDrawing X Y d).nullhomotopic_of_isMeridian
    (ρ := (0 : Fin 2)) (show (0 : Fin 2) ≠ 1 by decide) h
  have hsub : ((twoColourDrawing X Y d).edge (0 : Fin 2))ᶜ ⊆ ((roundGraph X d).support)ᶜ := by
    rw [twoColourDrawing_edge_zero, roundGraph_support]
  exact hnull.comp_right (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
    C(↥((twoColourDrawing X Y d).edge (0 : Fin 2))ᶜ, ↥((roundGraph X d).support)ᶜ))

/-- The class of the complement of the two circles that winds around the first circle only. -/
def twoColourClass (X Y : C) (d : Bool) (A : Type*) [AddCommGroup A] (a : A) :
    singularCohomologyB ℤ ↥(((twoColourDrawing X Y d).graph).support)ᶜ A 1 :=
  singularCohomologyB.map ℤ A 1 (twoColourIncl X Y d) (roundClass X d A a)

/-- The class takes the value `± a` on the meridians of the first edge. -/
theorem evalLoop_twoColourClass_fst (X Y : C) (d : Bool) {A : Type*} [AddCommGroup A] (a : A)
    {μ : C(Circle, ↥(((twoColourDrawing X Y d).graph).support)ᶜ)}
    (h : (twoColourDrawing X Y d).graph.IsMeridian ((twoColourDrawing X Y d).edge (0 : Fin 2)) μ) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) (twoColourClass X Y d A a) =
      roundSign d • a := by
  rw [twoColourClass, singularCohomologyB.evalLoop_map,
    show (FundamentalGroup.circleLoop μ).map (twoColourIncl X Y d).continuous =
      FundamentalGroup.circleLoop ((twoColourIncl X Y d).comp μ) from rfl]
  exact evalLoop_roundClass_of_isMeridian X d a Sphere3.greatCircle
    ((twoColourIncl X Y d).comp μ) (isMeridian_roundGraph_of_twoColour X Y d h)

/-- The class vanishes on the meridians of the second edge. -/
theorem evalLoop_twoColourClass_snd (X Y : C) (d : Bool) {A : Type*} [AddCommGroup A] (a : A)
    {μ : C(Circle, ↥(((twoColourDrawing X Y d).graph).support)ᶜ)}
    (h : (twoColourDrawing X Y d).graph.IsMeridian ((twoColourDrawing X Y d).edge (1 : Fin 2)) μ) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) (twoColourClass X Y d A a) =
      0 := by
  rw [twoColourClass, singularCohomologyB.evalLoop_map,
    show (FundamentalGroup.circleLoop μ).map (twoColourIncl X Y d).continuous =
      FundamentalGroup.circleLoop ((twoColourIncl X Y d).comp μ) from rfl,
    evalLoop_roundClass]
  have h1 := (FundamentalGroup.representsLoop_circleClass
    ((twoColourIncl X Y d).comp μ)).eq_one_iff_nullhomotopic.2
      (nullhomotopic_of_twoColour_snd X Y d h)
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (FundamentalGroup.circleLoop ((twoColourIncl X Y d).comp μ))) = 1 from h1, map_one,
    toAdd_one, zero_smul]

end RibbonGraphB
