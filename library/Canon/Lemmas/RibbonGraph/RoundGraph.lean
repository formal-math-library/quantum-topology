/-
The round annulus as a ribbon graph of the 3-sphere, and the first cohomology of its complement.
-/
import Canon.Lemmas.RibbonGraph.OpenCube
import Canon.Lemmas.RibbonGraph.RoundLinking
import Canon.Lemmas.RibbonGraph.RoundChart
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# The round annulus in the 3-sphere

* `RibbonGraphB.roundDrawing X d`, `RibbonGraphB.roundGraph X d`: the round annulus
  `RibbonGraphB.Diagram.roundAnnulus X d` drawn in the 3-sphere, and the ribbon graph of the
  3-sphere that it draws; its points are those of the great circle
  (`RibbonGraphB.roundGraph_support`).
* `RibbonGraphB.roundDrawingCube X d`: the same drawing, with its embedding restricted to the
  open cube; it draws the same graph (`RibbonGraphB.roundDrawingCube_graph`).
* `RibbonGraphB.groupEquivOfEq_circleLoop_of_disc`: the boundary of a flat disc crossed once by
  the round circle winds once around the great circle, in the sense given by the sign of the
  crossing.
* `RibbonGraphB.roundClass X d A a`: the class of the first cohomology of the complement, with
  coefficients in `A`, that takes the value `k • a` on a loop winding `k` times around the great
  circle (`RibbonGraphB.evalLoop_roundClass`).
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

open Skein (ofCoords3 ofCoords3_apply coords3_ofCoords3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The round annulus drawn in the 3-sphere with its standard orientation: the diagram
`RibbonGraphB.Diagram.roundAnnulus X d`, with the chart `RibbonGraphB.roundChart` defined on all
of space. -/
def roundDrawing (X : C) (d : Bool) : InManifold.Drawing C (Manifold.sphereOrientation 3) :=
  InManifold.Drawing.mk (Diagram.roundAnnulus X d) univ roundChart isOpen_univ (subset_univ _)
    contMDiff_roundChart.contMDiffOn injective_roundChart.injOn fun p _ => preserves_roundChart p

/-- The round annulus as a ribbon graph of the 3-sphere with its standard orientation: the
image of the diagram `RibbonGraphB.Diagram.roundAnnulus X d` under the chart
`RibbonGraphB.roundChart`.  Its core is the great circle on which the last two coordinates
vanish: this is the unknot of the 3-sphere, coloured by `X`, with its framing of linking
number zero. -/
def roundGraph (X : C) (d : Bool) : InManifold C (Manifold.sphereOrientation 3) :=
  (roundDrawing X d).graph

/-- The points of the round annulus in the 3-sphere are the images of the points of the round
annulus of the cube under the chart `RibbonGraphB.roundChart`. -/
theorem roundGraph_support_eq_image (X : C) (d : Bool) :
    (roundGraph X d).support = roundChart '' (Diagram.roundAnnulus X d).support :=
  (roundDrawing X d).support_graph

/-- The points of the round annulus in the 3-sphere are the points of the great circle. -/
theorem roundGraph_support (X : C) (d : Bool) :
    (roundGraph X d).support = Sphere3.greatCircle := by
  rw [roundGraph_support_eq_image, Diagram.roundAnnulus_support,
    roundChart_image_range_roundStrand]

/-- The round annulus drawn in the 3-sphere with the chart restricted to the open cube: another
drawing of the graph `RibbonGraphB.roundGraph X d`, by a chart with a bounded domain. -/
def roundDrawingCube (X : C) (d : Bool) : InManifold.Drawing C (Manifold.sphereOrientation 3) :=
  (roundDrawing X d).restrict openCube isOpen_openCube
    (by
      show (Diagram.roundAnnulus X d).support ⊆ openCube
      rw [Diagram.roundAnnulus_support]
      rintro _ ⟨s, rfl⟩
      exact roundStrand_mem_openCube s)
    (subset_univ _)

/-- **Two drawings, one graph.**  The round annulus drawn with the chart restricted to the open
cube is the same ribbon graph of the 3-sphere as the one drawn with the chart on all of space. -/
theorem roundDrawingCube_graph (X : C) (d : Bool) :
    (roundDrawingCube X d).graph = roundGraph X d :=
  rfl

/-- The integer of the round annulus: `1` when it is directed as its parametrization and `-1`
when it is directed against it. -/
def roundSign (d : Bool) : ℤ := if d then 1 else -1

theorem coe_roundSign (d : Bool) : ((roundSign d : ℤ) : ℝ) = outward d := by
  cases d <;> simp [roundSign, outward]

open Knot Knot.SphereTube in
/-- **Boundaries of discs crossed once by the round circle.**  Let the flat disc
`{p + x a + y b : x² + y² ≤ 1}` of space meet the round circle in its centre only, and let
`e = ± 1` be the sign of the determinant of `a`, `b` and the velocity of the circle there.  Then
the image of the boundary of the disc in the 3-sphere winds `e` times around the great circle: in
the fundamental group of the complement of the great circle, identified with the integers, its
class is `e`.

The winding around the great circle is the linking number with the unknot after stereographic
projection (`Knot.SphereTube.linkingHom_eq_stereoWindingHom`), and the boundary of a flat disc
that a curve crosses once links the curve once
(`RibbonGraphB.gaussLinking_roundStrand_of_disc`). -/
theorem groupEquivOfEq_circleLoop_of_disc (X : C) (d : Bool)
    (μ : C(Circle, ↥((roundGraph X d).support)ᶜ)) {p a b : ℝ × ℝ × ℝ} {s : ℝ}
    (hp : p = roundStrand s)
    (hdisc : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • a + y • b ∈ range roundStrand →
      x = 0 ∧ y = 0)
    {e : ℤ} (he : e = 1 ∨ e = -1) (hdet : 0 < (e : ℝ) * det3 a b (deriv roundStrand s))
    (hμz : ∀ z : Circle, ((μ z : ↥((roundGraph X d).support)ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        roundChart (p + (z : ℂ).re • a + (z : ℂ).im • b)) :
    Sphere3.groupEquivOfEq (roundGraph_support X d) (μ 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) =
      Multiplicative.ofAdd e := by
  have hpi := Real.pi_pos
  -- the meridian, read in Euclidean 3-space
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun θ => roundScale (p + Real.cos θ • a + Real.sin θ • b) with hγ
  have hγc : ContDiff ℝ 1 γ := by
    refine (contDiff_roundScale.comp ?_).of_le (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))
    fun_prop
  have hμγ : ∀ θ : ℝ, ((μ (Circle.exp θ) : ↥((roundGraph X d).support)ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = stereoInv (γ θ) := by
    intro θ
    rw [hμz]
    show roundChart _ = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl
  have hne : ∀ u t, unknot 0 u ≠ γ t := by
    intro u t h
    refine (μ (Circle.exp t)).2 ?_
    have h1 : stereoInv (γ t) ∈ (roundGraph X d).support := by
      rw [roundGraph_support, ← stereoInv_image_range_unknotCurve, ← h]
      exact ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [← hμγ] at h1
    exact h1
  have hmem : ∀ t, γ t ∈ (range (unknot 0))ᶜ := fun t ⟨u, hu⟩ => hne u t hu
  let b₀ : ↥(range (unknot 0))ᶜ := ⟨γ 0, hmem 0⟩
  let q : Path b₀ b₀ :=
    { toFun := fun s => ⟨γ (2 * Real.pi * s), hmem _⟩
      continuous_toFun := Continuous.subtype_mk (hγc.continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        show γ (2 * Real.pi * ((0 : unitInterval) : ℝ)) = γ 0
        simp
      target' := by
        apply Subtype.ext
        show γ (2 * Real.pi * ((1 : unitInterval) : ℝ)) = γ 0
        simp [hγ] }
  have hk : unknot.toSphere = greatCircle := greatCircle_eq_unknot_toSphere.symm
  have hK : ContDiff ℝ 1 (unknot 0) := (unknot.contDiff 0).of_le (by simp)
  -- the class of the meridian is the winding of the loop `q` around the great circle
  have h1 : Sphere3.groupEquivOfEq (roundGraph_support X d) (μ 1)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) =
      stereoWindingHom hk b₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := by
    refine Sphere3.groupEquivOfEq_congr _ (range_greatCircle 0) (FundamentalGroup.circleLoop μ)
      (q.map (stereoComplMap hk).continuous) fun s => ?_
    exact hμγ _
  rw [h1, ← linkingHom_eq_stereoWindingHom hk b₀]
  -- which is the linking number with the unknot
  have h3 := toAdd_linkingHom_mul hK (unknot.periodic 0) hγc hne q (fun s => rfl)
  have h4 : linkingIntegral (unknot 0) γ = 4 * Real.pi * (e : ℝ) := by
    unfold linkingIntegral
    have e1 : (fun s => coords3 (unknot 0 s)) =
        fun θ => (4 : ℝ) • (roundStrand (θ / (2 * Real.pi)) - (1 / 2, 1 / 2, 1 / 2)) := by
      funext θ
      rw [← coords3_ofCoords3 ((4 : ℝ) • (roundStrand (θ / (2 * Real.pi)) - (1 / 2, 1 / 2, 1 / 2)))]
      congr 1
      have h := roundScale_roundStrand (θ / (2 * Real.pi))
      have h' : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
      rw [h'] at h
      exact h.symm
    have e2 : (fun t => coords3 (γ t)) =
        fun θ => (4 : ℝ) • (p + Real.cos θ • a + Real.sin θ • b - (1 / 2, 1 / 2, 1 / 2)) := by
      funext θ
      exact coords3_ofCoords3 _
    rw [e1, e2]
    refine gaussLinking_roundStrand_of_disc hp hdisc ?_ hdet (by norm_num) _
    rcases he with rfl | rfl
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  rw [h4] at h3
  have h5 : ((Multiplicative.toAdd (linkingHom hK (unknot.periodic 0) b₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) : ℤ) : ℝ) = (e : ℝ) := by
    have h4pi : (4 * Real.pi) ≠ 0 := by positivity
    apply mul_right_cancel₀ h4pi
    rw [h3]
    ring
  exact Multiplicative.toAdd.injective (by exact_mod_cast h5)

/-! ### The first cohomology of the complement -/

open AlgebraicTopology

/-- The complement of the round annulus in the 3-sphere is path connected. -/
instance pathConnectedSpace_compl_roundGraph (X : C) (d : Bool) :
    PathConnectedSpace ↥((roundGraph X d).support)ᶜ :=
  Sphere3.pathConnectedSpace_compl (roundGraph_support X d)

/-- The homomorphism from the fundamental group of the complement of the round annulus to `A`
that sends a loop winding `k` times around the great circle to `k • a`. -/
def roundHom (X : C) (d : Bool) {A : Type*} [AddCommGroup A] (a : A)
    (x : ↥((roundGraph X d).support)ᶜ) :
    Additive (FundamentalGroup ↥((roundGraph X d).support)ᶜ x) →+ A where
  toFun g := Multiplicative.toAdd
    (Sphere3.groupEquivOfEq (roundGraph_support X d) x (Additive.toMul g)) • a
  map_zero' := by
    rw [toMul_zero, map_one, toAdd_one, zero_smul]
  map_add' g h := by
    rw [toMul_add, map_mul, toAdd_mul, add_smul]

theorem roundHom_ofMul (X : C) (d : Bool) {A : Type*} [AddCommGroup A] (a : A)
    (x : ↥((roundGraph X d).support)ᶜ) (g : FundamentalGroup ↥((roundGraph X d).support)ᶜ x) :
    roundHom X d a x (Additive.ofMul g) =
      Multiplicative.toAdd (Sphere3.groupEquivOfEq (roundGraph_support X d) x g) • a :=
  rfl

/-- The class of `H¹(S³ ∖ K; A)`, for the round annulus `K` in the 3-sphere, that takes the value
`k • a` on a loop winding `k` times around the great circle. -/
def roundClass (X : C) (d : Bool) (A : Type*) [AddCommGroup A] (a : A) :
    singularCohomologyB ℤ ↥((roundGraph X d).support)ᶜ A 1 :=
  (singularCohomologyOneEquivHom ℤ ↥((roundGraph X d).support)ᶜ A
    (Classical.choice (pathConnectedSpace_compl_roundGraph X d).nonempty)).symm
      (roundHom X d a _)

/-- The value of the class `RibbonGraphB.roundClass` on a loop is its winding number around the
great circle times `a`. -/
theorem evalLoop_roundClass (X : C) (d : Bool) {A : Type*} [AddCommGroup A] (a : A)
    {x : ↥((roundGraph X d).support)ᶜ} (δ : Path x x) :
    singularCohomologyB.evalLoop ℤ A δ (roundClass X d A a) =
      Multiplicative.toAdd (Sphere3.groupEquivOfEq (roundGraph_support X d) x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))) • a := by
  unfold roundClass
  rw [singularCohomologyB.evalLoop_equivHom_symm _ _ δ (PathConnectedSpace.somePath x _),
    roundHom_ofMul, Sphere3.groupEquivOfEq_transport]

/-- The class `RibbonGraphB.roundClass` vanishes on constant loops. -/
theorem evalLoop_roundClass_const (X : C) (d : Bool) {A : Type*} [AddCommGroup A] (a : A)
    (c : ↥((roundGraph X d).support)ᶜ) :
    singularCohomologyB.evalLoop ℤ A
        (FundamentalGroup.circleLoop (ContinuousMap.const Circle c)) (roundClass X d A a) = 0 := by
  have h2 : FundamentalGroup.circleClass (ContinuousMap.const Circle c) = 1 :=
    ((FundamentalGroup.representsLoop_const_iff c).1
      (FundamentalGroup.representsLoop_circleClass (ContinuousMap.const Circle c))).2
  rw [evalLoop_roundClass,
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (FundamentalGroup.circleLoop (ContinuousMap.const Circle c))) = 1 from h2, map_one,
    toAdd_one, zero_smul]

end RibbonGraphB
