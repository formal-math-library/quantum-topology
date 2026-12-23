/-
The meridians of the round annulus in the 3-sphere.
-/
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.RibbonGraph.RoundMeridian
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Lemmas.RibbonGraph.EmbeddedDisc
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.StandardCurves

/-!
# Meridians of the round annulus in the 3-sphere

For the round annulus `RibbonGraphB.roundGraph X d` of the 3-sphere, the unknot with its framing
of linking number zero:

* `RibbonGraphB.isEdge_roundGraph`, `RibbonGraphB.isEdge_roundGraph_iff`: its only edge is the
  great circle, of colour `X`.
* `RibbonGraphB.exists_isMeridian_roundGraph`: this edge has a meridian.
* `RibbonGraphB.not_isMeridian_const`, `RibbonGraphB.not_isMeridian_of_inv`: a constant curve is
  not a meridian, nor is a meridian run backwards.
* `RibbonGraphB.groupEquivOfEq_of_embeddedDisc_roundStrand`: the boundary of an embedded disc
  of the 3-sphere that the great circle crosses once, in the direction of the round circle of
  the cube or against it, winds once around the great circle, in the positive or in the negative
  sense.
* `RibbonGraphB.groupEquivOfEq_circleLoop_of_isMeridian`: every meridian winds once around the
  great circle, in the positive sense when the annulus is directed as its parametrization and in
  the negative sense otherwise.
* `RibbonGraphB.evalLoop_roundClass_of_isMeridian`: the value of the class
  `RibbonGraphB.roundClass X d A a` on every meridian.
* `RibbonGraphB.evalLoop_circleLoop_eq_of_isMeridian`: every class of the first cohomology of the
  complement takes the same value on all meridians.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

open AlgebraicTopology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The derivative in the ambient space of a map of space into the 3-sphere is the differential
of the map followed by the differential of the inclusion of the sphere. -/
theorem fderiv_coe_sphere_comp_apply {f : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {x : ℝ × ℝ × ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f x) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q => (f q : EuclideanSpace ℝ (Fin 4))) x v =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (f x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f x v) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hval : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (f x) :=
    ((contMDiff_coe_sphere (m := 1)) (f x)).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp x hval hf
  have h2 : (fun q => (f q : EuclideanSpace ℝ (Fin 4))) =
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ f :=
    rfl
  rw [h2, ← mfderiv_eq_fderiv, h1]
  rfl

/-- The round circle of the cube goes to the great circle `s ↦ (cos 2πs, sin 2πs, 0, 0)`, in
coordinates. -/
theorem coe_roundChart_roundStrand (s : ℝ) :
    (roundChart (roundStrand s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] := by
  rw [roundChart_roundStrand]
  exact Knot.Link.coe_unknot_toSphere_apply 0 _

/-- The velocity of the great circle as the image of the round circle of the cube. -/
theorem hasDerivAt_coe_roundChart_roundStrand (s : ℝ) :
    HasDerivAt (fun s => (roundChart (roundStrand s) : EuclideanSpace ℝ (Fin 4)))
      ((2 * Real.pi) • (!₂[-Real.sin (2 * Real.pi * s), Real.cos (2 * Real.pi * s), 0, 0] :
        EuclideanSpace ℝ (Fin 4))) s := by
  rw [funext coe_roundChart_roundStrand, Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · show HasDerivAt _ ((2 * Real.pi) * -Real.sin (2 * Real.pi * s)) s
    rw [mul_neg]
    exact Knot.hasDerivAt_cos_mul (2 * Real.pi) s
  · show HasDerivAt _ ((2 * Real.pi) * Real.cos (2 * Real.pi * s)) s
    exact Knot.hasDerivAt_sin_mul (2 * Real.pi) s
  · show HasDerivAt _ ((2 * Real.pi) * 0) s
    simpa using hasDerivAt_const s (0 : ℝ)
  · show HasDerivAt _ ((2 * Real.pi) * 0) s
    simpa using hasDerivAt_const s (0 : ℝ)

/-- The image under the chart `RibbonGraphB.roundChart` of the velocity of the round circle of
the cube is `2π` times the velocity `(-x 1, x 0, 0, 0)` of the great circle. -/
theorem fderiv_coe_roundChart_deriv_roundStrand (s : ℝ) :
    fderiv ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4))) (roundStrand s)
        (deriv roundStrand s) =
      (2 * Real.pi) • (!₂[-Real.sin (2 * Real.pi * s), Real.cos (2 * Real.pi * s), 0, 0] :
        EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hG : DifferentiableAt ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4)))
      (roundStrand s) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
          roundChart) (roundStrand s) :=
      (((contMDiff_coe_sphere (m := 1)) (roundChart (roundStrand s))).mdifferentiableAt
        one_ne_zero).comp _ (contMDiff_roundChart.mdifferentiableAt (by simp))
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  have hs : HasDerivAt roundStrand (deriv roundStrand s) s :=
    (contDiff_roundStrand.differentiable (by simp) s).hasDerivAt
  have h := (hG.hasFDerivAt.comp_hasDerivAt s hs).unique (hasDerivAt_coe_roundChart_roundStrand s)
  exact h

/-- **The boundary of an embedded disc crossed once by the great circle.**  Let `β` be a map of
space into the 3-sphere, continuous on the flat disc `{(x, y, 0) : x² + y² ≤ 1}`, differentiable
and orientation-preserving at the origin, whose image of the disc meets the great circle only at
`β 0`, the image of the point `roundStrand s` of the round circle of the cube.  Let the image
under the differential of `β` of a vector `a` with a positive third coordinate be the image
under the chart `RibbonGraphB.roundChart` of `k` times the velocity of the round circle in the
direction `d`, with `k > 0`.  Then the image of the boundary of the disc winds once around the
great circle, in the positive sense when `d` is the direction of the parametrization and in the
negative sense otherwise. -/
theorem groupEquivOfEq_of_embeddedDisc_roundStrand (d : Bool)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : A = Sphere3.greatCircle)
    {β : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : ContinuousOn β {q | q.1 ^ 2 + q.2.1 ^ 2 ≤ 1 ∧ q.2.2 = 0})
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) β 0)
    (hne : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → β (x, y, 0) ∈ A → x = 0 ∧ y = 0)
    {a : ℝ × ℝ × ℝ} (ha : 0 < a.2.2) {s k : ℝ} (hk : 0 < k) (h0 : β 0 = roundChart (roundStrand s))
    (hτ : fderiv ℝ (fun q => (β q : EuclideanSpace ℝ (Fin 4))) 0 a =
      fderiv ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4))) (roundStrand s)
        ((k * outward d) • deriv roundStrand s))
    (μ : C(Circle, ↥Aᶜ))
    (hμ : ∀ z : Circle, ((μ z : ↥Aᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      β ((z : ℂ).re, (z : ℂ).im, 0)) :
    Sphere3.groupEquivOfEq hA (μ 1) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) =
        Multiplicative.ofAdd (roundSign d) := by
  have hpi := Real.pi_pos
  have h0A : β 0 ∈ A := by
    rw [hA, h0, ← roundChart_image_range_roundStrand]
    exact mem_image_of_mem _ (mem_range_self s)
  have he : roundSign d = 1 ∨ roundSign d = -1 := by
    cases d
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hκ : 0 < ((roundSign d : ℤ) : ℝ) * (k * outward d * (2 * Real.pi)) := by
    rw [coe_roundSign]
    have h1 : outward d * outward d = 1 := by cases d <;> simp [outward]
    have h2 : outward d * (k * outward d * (2 * Real.pi)) =
        (outward d * outward d) * (k * (2 * Real.pi)) := by ring
    rw [h2, h1]
    positivity
  refine groupEquivOfEq_of_embeddedDisc hA hc hd ho h0A hne ha he hκ ?_ μ hμ
  rw [hτ, map_smul, fderiv_coe_roundChart_deriv_roundStrand, smul_smul, h0,
    coe_roundChart_roundStrand]
  rfl

/-- A coloured point of the round annulus in the 3-sphere: it is the image of a point
`roundStrand s` of the round circle of the cube, its tangent vector is the image of a positive
multiple of the velocity of the round circle in the direction `d`, and its colour is `X`. -/
theorem exists_of_mem_strands_roundGraph (X : C) (d : Bool)
    {z : Σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}
    (hz : z ∈ (roundGraph X d).strands) :
    ∃ s k : ℝ, 0 < k ∧ z.1 = roundChart (roundStrand s) ∧
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          z.1 z.2.1 =
        fderiv ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4))) (roundStrand s)
          ((k * outward d) • deriv roundStrand s) ∧
      z.2.2.2 = X := by
  obtain ⟨z₀, ⟨r, s, -, k, hk, b, -, c, rfl⟩, rfl⟩ := hz
  refine ⟨s, k, hk, rfl, ?_, rfl⟩
  exact (fderiv_coe_sphere_comp_apply (contMDiff_roundChart.mdifferentiableAt (by simp)) _).symm

/-- The coloured points of the round annulus in the 3-sphere, in coordinates: such a point is a
point `(cos 2πs, sin 2πs, 0, 0)` of the great circle, its tangent vector, read in `ℝ⁴`, is a
positive multiple of the velocity `(-sin 2πs, cos 2πs, 0, 0)` when the annulus is directed as
its parametrization and a negative multiple otherwise, and its colour is `X`. -/
theorem exists_coords_of_mem_strands_roundGraph (X : C) (d : Bool)
    {z : Σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}
    (hz : z ∈ (roundGraph X d).strands) :
    ∃ s κ : ℝ, 0 < κ ∧
      (z.1 : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] ∧
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          z.1 z.2.1 =
        (κ * outward d) • (!₂[-Real.sin (2 * Real.pi * s), Real.cos (2 * Real.pi * s), 0, 0] :
          EuclideanSpace ℝ (Fin 4)) ∧
      z.2.2.2 = X := by
  obtain ⟨s, k, hk, h0, hτ, hX⟩ := exists_of_mem_strands_roundGraph X d hz
  refine ⟨s, k * (2 * Real.pi), by positivity, ?_, ?_, hX⟩
  · rw [h0, coe_roundChart_roundStrand]
  · rw [hτ, map_smul, fderiv_coe_roundChart_deriv_roundStrand, smul_smul]
    congr 1
    ring

/-- **The meridians of the round annulus in the 3-sphere.**  Every meridian of the round annulus
winds once around the great circle, in the positive sense when the annulus is directed as its
parametrization and in the negative sense otherwise: in the fundamental group of the complement
of the great circle, identified with the integers, its class is `1` or `-1`. -/
theorem groupEquivOfEq_circleLoop_of_isMeridian (X : C) (d : Bool) (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (μ : C(Circle, ↥((roundGraph X d).support)ᶜ)) (hμ : (roundGraph X d).IsMeridian e μ) :
    Sphere3.groupEquivOfEq (roundGraph_support X d) (μ 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) =
      Multiplicative.ofAdd (roundSign d) := by
  obtain ⟨N, β, hN, hdisc, hsm, -, hpres, hmeet, ⟨_, a, ν, -, -, ha, hmem⟩, hμz⟩ := hμ
  obtain ⟨s, k, hk, h0, hτ, -⟩ := exists_of_mem_strands_roundGraph X d hmem
  have h0N : (0 : ℝ × ℝ × ℝ) ∈ N := hdisc 0 (by simp)
  have hc : ContinuousOn β {q | q.1 ^ 2 + q.2.1 ^ 2 ≤ 1 ∧ q.2.2 = 0} := by
    refine hsm.continuousOn.mono ?_
    rintro ⟨x, y, z⟩ ⟨h1, h2⟩
    obtain rfl : z = 0 := h2
    exact hdisc ⟨x, y⟩ ((mem_closedBall_iff_sq_add_sq_le_one _).2 h1)
  have hmeet' : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → β (x, y, 0) ∈ (roundGraph X d).support →
      x = 0 ∧ y = 0 := by
    intro x y hxy hm
    have h1 := hmeet ⟨x, y⟩ ((mem_closedBall_iff_sq_add_sq_le_one _).2 hxy) hm
    exact ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0 :=
    (hsm.contMDiffAt (hN.mem_nhds h0N)).mdifferentiableAt (by simp)
  exact groupEquivOfEq_of_embeddedDisc_roundStrand d (roundGraph_support X d) hc hd
    (hpres 0 h0N) hmeet' ha hk h0 ((fderiv_coe_sphere_comp_apply hd a).trans hτ) μ hμz

/-- The great circle is an edge of the round annulus in the 3-sphere, of the colour of the
annulus. -/
theorem isEdge_roundGraph (X : C) (d : Bool) :
    (roundGraph X d).IsEdge Sphere3.greatCircle X := by
  refine ⟨roundDrawing X d, (0 : Fin 1), rfl, ?_, rfl⟩
  rw [← roundGraph_support X d, show (roundGraph X d).support = _ from
    (roundDrawing X d).support_graph]
  refine congrArg (roundChart '' ·) ?_
  ext q
  simp only [Diagram.support, Set.mem_union, Set.mem_iUnion]
  refine ⟨fun h => Or.inl ⟨(0 : Fin 1), h⟩, ?_⟩
  rintro (⟨r, h⟩ | ⟨c, -⟩)
  · obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h
  · exact c.elim0

/-- The only edge of the round annulus in the 3-sphere is the great circle, and its only colour
is the colour of the annulus. -/
theorem isEdge_roundGraph_iff (X : C) (d : Bool)
    {e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : C} :
    (roundGraph X d).IsEdge e Y ↔ e = Sphere3.greatCircle ∧ Y = X := by
  refine ⟨fun h => ?_, fun ⟨he, hY⟩ => he ▸ hY ▸ isEdge_roundGraph X d⟩
  obtain ⟨ρ, rfl, rfl⟩ := (roundDrawing X d).isEdge_iff.1 h
  obtain ⟨σ, hσ, -⟩ := (roundDrawing X d).isEdge_iff.1 (isEdge_roundGraph X d)
  obtain rfl : ρ = σ := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨hσ, rfl⟩

/-- **The value of a class on the meridians.**  The class `RibbonGraphB.roundClass X d A a`
takes the value `a` on every meridian of the round annulus directed as its parametrization, and
the value `-a` on every meridian of the round annulus directed against it. -/
theorem evalLoop_roundClass_of_isMeridian (X : C) (d : Bool) {A : Type*} [AddCommGroup A] (a : A)
    (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (μ : C(Circle, ↥((roundGraph X d).support)ᶜ))
    (hμ : (roundGraph X d).IsMeridian e μ) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) (roundClass X d A a) =
      roundSign d • a := by
  rw [evalLoop_roundClass, groupEquivOfEq_circleLoop_of_isMeridian X d e μ hμ]
  rfl

/-- **The meridians of the round annulus are homologous.**  Every class of the first cohomology
of the complement of the round annulus takes the same value on any two meridians. -/
theorem evalLoop_circleLoop_eq_of_isMeridian (X : C) (d : Bool) {A : Type*} [AddCommGroup A]
    (w : singularCohomologyB ℤ ↥((roundGraph X d).support)ᶜ A 1)
    (e e' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (μ μ' : C(Circle, ↥((roundGraph X d).support)ᶜ)) (hμ : (roundGraph X d).IsMeridian e μ)
    (hμ' : (roundGraph X d).IsMeridian e' μ') :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) w =
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ') w := by
  rw [singularCohomologyB.evalLoop_eq_equivHom (μ' 1) w (FundamentalGroup.circleLoop μ)
      (PathConnectedSpace.somePath (μ 1) (μ' 1)),
    singularCohomologyB.evalLoop_eq_equivHom (μ' 1) w (FundamentalGroup.circleLoop μ')
      (Path.refl (μ' 1))]
  congr 2
  apply (Sphere3.groupEquivOfEq (roundGraph_support X d) (μ' 1)).injective
  rw [Sphere3.groupEquivOfEq_transport, Sphere3.groupEquivOfEq_transport,
    groupEquivOfEq_circleLoop_of_isMeridian X d e μ hμ,
    groupEquivOfEq_circleLoop_of_isMeridian X d e' μ' hμ']

/-- The edge of the round annulus in the 3-sphere has a meridian: the image of the boundary of
the disc of `RibbonGraphB.Diagram.isMeridianDisc_roundAnnulus`. -/
theorem exists_isMeridian_roundGraph (X : C) (d : Bool) :
    ∃ μ : C(Circle, ↥((roundGraph X d).support)ᶜ),
      (roundGraph X d).IsMeridian Sphere3.greatCircle μ :=
  (isEdge_roundGraph X d).exists_isMeridian

/-- A constant closed curve is not a meridian of the round annulus: it does not wind around the
great circle. -/
theorem not_isMeridian_const (X : C) (d : Bool)
    (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (c : ↥((roundGraph X d).support)ᶜ) :
    ¬ (roundGraph X d).IsMeridian e (ContinuousMap.const Circle c) := by
  intro h
  have h1 := groupEquivOfEq_circleLoop_of_isMeridian X d e _ h
  have h2 : FundamentalGroup.circleClass (ContinuousMap.const Circle c) = 1 :=
    ((FundamentalGroup.representsLoop_const_iff c).1
      (FundamentalGroup.representsLoop_circleClass (ContinuousMap.const Circle c))).2
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (FundamentalGroup.circleLoop (ContinuousMap.const Circle c))) = 1 from h2, map_one] at h1
  have h3 : (0 : ℤ) = roundSign d := congrArg Multiplicative.toAdd h1
  cases d <;> simp [roundSign] at h3

/-- A meridian of the round annulus run backwards is not a meridian: it winds around the great
circle in the opposite sense. -/
theorem not_isMeridian_of_inv (X : C) (d : Bool)
    (e e' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (μ μ' : C(Circle, ↥((roundGraph X d).support)ᶜ)) (hμ : (roundGraph X d).IsMeridian e μ)
    (hμ' : ∀ z, μ' z = μ z⁻¹) : ¬ (roundGraph X d).IsMeridian e' μ' := by
  intro h'
  have h1 := groupEquivOfEq_circleLoop_of_isMeridian X d e μ hμ
  have h2 := groupEquivOfEq_circleLoop_of_isMeridian X d e' μ' h'
  obtain ⟨q, hq⟩ := (FundamentalGroup.representsLoop_circleClass μ).inv hμ'
  rw [← hq, Sphere3.groupEquivOfEq_transport, map_inv,
    show FundamentalGroup.circleClass μ = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ)) from rfl, h1] at h2
  have h3 : -roundSign d = roundSign d := congrArg Multiplicative.toAdd h2
  cases d <;> simp [roundSign] at h3

end RibbonGraphB
