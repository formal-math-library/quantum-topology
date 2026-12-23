/-
Systems of orientations with the absolute signs under two-handles turned around.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.Proofs.CrossedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.AbsoluteSteps
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ModelTriples
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedPaths

/-!
# Absolute signs under two-handles turned around

The map of a two-handle turned around counts the triangles of a triple with signs, for which the
systems of orientations of both diagrams are coherent.  If a triangle leads from a generator of the
structure `k` to one of `t`, and the system of the first diagram has the absolute signs for `k`,
then that of the second one has them for `t`.

## Main results

* `RefinedNotions.SignedNaturality.exists_hasAbsoluteSigns_iff_turned`: images of systems.
* `RefinedNotions.SignedNaturality.isAbsoluteFor_turned`: the statement.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence StatementNotions FurtherProofs.FloerNaturality
open FurtherProofs.ContactClass
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Polynomial ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The nearly symmetric paths of one choice of data are joined. -/
theorem areJoinedPaths_isPath {D : PointedDiagram} (A : AnalyticData D) :
    AreJoinedPaths {J | A.IsPath J} := by
  intro J₀ h₀ J₁ h₁
  obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
  exact ⟨fun τ => K (2 * τ - 1), fun τ _ => hK _, (continuousOn_smoothFamily isOpen_univ hKs).comp
    (by fun_prop) (mapsTo_univ _ _), hK0 _ (by norm_num), hK1 _ (by norm_num)⟩

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}

section Images

variable {D₀ : AnalyticDiagram (reversed X₀).orientation} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (hd : 0 < D₀.genus + 1 - 1)

/-- The absolute signs of the last corner are carried to those of the second diagram. -/
theorem exists_hasCarriedSigns_turned : ∃ η, HasCarriedSigns σ.surfaceEquiv.1
    ((triple σ.toTripleData hd).curve 0) ((triple σ.toTripleData hd).curve 2) 1 η D.lower D.upper
      1 := by
  obtain ⟨hl, hu, -, -, -, hol⟩ := σ.surfaceEquiv.2.1
  have : NeZero (D₀.genus + 1 - 1) := ⟨hd.ne'⟩
  exact exists_hasCarriedSigns_one (d_eq_of_range_eq
    (P := AnalyticBridge.pointed D (pos_of_turnedTwoHandle' σ))
      (Q := (triple σ.toTripleData hd).pair 0 2 (by decide)) (backwards σ)
        (range_backwards_lower σ hd _)).symm hol
    ⟨isSmoothFamily_curve (triple σ.toTripleData hd) 0,
      isSmoothFamily_curve (triple σ.toTripleData hd) 2,
      (triple σ.toTripleData hd).transverse 0 2 (by decide)⟩ (isSmoothFamily_diagram D) hl hu

variable {σ hd}

/-- **The image of a system of the last corner** has the absolute signs for a structure exactly when
the system has them between the generators that are carried into the structure. -/
theorem exists_hasAbsoluteSigns_iff_turned {o' : CoherentOrientation
      (nearlySymmetricFor (tripleData σ.toTripleData hd).nearDiagonal
        (tripleData σ.toTripleData hd).metric)
      (torus (range ∘ (triple σ.toTripleData hd).curve 0))
      (torus (range ∘ (triple σ.toTripleData hd).curve 2))} {o : D.Orientations}
    {Φ : D₀.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯ D.SymProduct}
    (hΦ : ∀ x, Carries σ.surfaceEquiv.1 x (Φ x)) (hi : IsImageOrientation Φ σ.output J o' o)
    (t : (reversed X).SpinClass) :
    (∃ r, HasAbsoluteSigns (isSmoothFamily_curve (triple σ.toTripleData hd) 0)
      (isSmoothFamily_curve (triple σ.toTripleData hd) 2)
      ((triple σ.toTripleData hd).transverse 0 2 (by decide)) o' 1
      {v | ∃ y ∈ D.spinGenerators t, Carries σ.surfaceEquiv.1 v.1 y.1} r) ↔ IsAbsoluteFor t o := by
  obtain ⟨η, H⟩ := exists_hasCarriedSigns_turned σ hd
  exact H.exists_hasAbsoluteSigns_iff hΦ hi
    (fun J hJ => isTamedPath_of_mem (tripleData σ.toTripleData hd) (i := 0) (j := 2) (by decide) hJ)
    (areJoinedPaths_isPath ((tripleData σ.toTripleData hd).pairData 0 2 (by decide)))
    (fun _ hJ => D.isTamedPath hJ)
    (areJoinedPaths_isPath (AnalyticBridge.data D (pos_of_turnedTwoHandle' σ)))
    fun v y hv => ⟨fun ⟨y', hy', hv'⟩ => Subtype.ext (Carries.unique hv hv') ▸ hy',
      fun hy => ⟨y, hy, hv⟩⟩

end Images

variable {k : (reversed X₀).SpinClass} {s t : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
  [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The absolute signs of the second diagram** of a two-handle turned around. -/
theorem isAbsoluteFor_turned {σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path}
    (hs : windingSpan (range (range ∘ σ.third)) ⊓ (windingSpan (range (range ∘ n₀.diagram.lower)) ⊔
      windingSpan (range (range ∘ n₀.diagram.upper))) ≤
        windingSpan (range (range ∘ n₀.diagram.upper)))
    {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations} {f : Flavour}
    {G₀ : Set n₀.diagram.Generator} {G : Set n.diagram.Generator}
    {e : n₀.diagram.integralHomology o₀ n₀.path f G₀ →ₗ[ℤ[X]]
      n.diagram.integralHomology o n.path f G}
    (he : IsSignedUpperMap.ofTriple (X := reversed X₀) (X' := reversed X) σ.toTripleData σ.output
      σ.surfaceEquiv.1 o₀ o e) {hd : 0 < n₀.diagram.genus + 1 - 1}
    {x : (triple σ.toTripleData hd).Generator 0 1} (hx : x ∈ n₀.diagram.spinGenerators k)
    {q : (triple σ.toTripleData hd).Generator 1 2}
    (hq : q ∈ torsionGenerators (triple σ.toTripleData hd) (0 : Fin 1) 1 2)
    {v : (triple σ.toTripleData hd).Generator 0 2} (ψ : (triple σ.toTripleData hd).TriClass x q v)
    {y : n.diagram.Generator} (hy : y ∈ n.diagram.spinGenerators t)
    (hvy : Carries σ.surfaceEquiv.1 v.1 y.1) (ho₀ : IsAbsoluteFor k o₀) : IsAbsoluteFor t o := by
  obtain ⟨J₂, oβ, oγ, θ, τ, L, Φ, hθ, hL, -, hΦ, hi, -⟩ := he
  obtain ⟨p, hp⟩ := ho₀
  -- the middle pair
  obtain ⟨ε, hε, -⟩ := exists_isHatTop_of_hasSubordinatePosition (D := triple σ.toTripleData hd)
    (Δ := tripleData σ.toTripleData hd) (m := (0 : Fin 1)) (i := 1) (j := 2) (hij := by decide) rfl
    ((isAdmissible_triple σ hd).pair _) (hasSubordinatePosition_symm
      (((triple σ.toTripleData hd).isCurveFamily_curve 2).injective)
      (fun i => ⟨((triple σ.toTripleData hd).isCurveFamily_curve 1).continuous i,
        ((triple σ.toTripleData hd).isCurveFamily_curve 1).injective i⟩)
          σ.surfaceEquiv.2.2.2.2.1.2) hθ
  obtain ⟨hJ, hone, -⟩ := hθ
  have hx₀ : ∀ x ∈ n₀.diagram.spinGenerators k, ∀ x' ∈ n₀.diagram.spinGenerators k, _ :=
    fun x hx x' hx' => SpinClass.joined_of_mem_spinGenerators n₀.diagram hx hx'
  -- the last corner
  obtain ⟨η, H⟩ := exists_hasCarriedSigns_turned σ hd
  let C : Set ((triple σ.toTripleData hd).Generator 0 2) :=
    {v | ∃ y ∈ n.diagram.spinGenerators t, Carries σ.surfaceEquiv.1 v.1 y.1}
  have hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty ((triple σ.toTripleData hd).DiscClass v v') :=
    fun v ⟨y, hy, hv⟩ v' ⟨y', hy', hv'⟩ => (H.joinedPoints_iff hv hv').1
      (SpinClass.joined_of_mem_spinGenerators n.diagram hy hy')
  obtain ⟨a, ha⟩ := exists_hasCornerLaw (D := triple σ.toTripleData hd)
    (Δ := tripleData σ.toTripleData hd) (i := 0) (j := 1) (l := 2) (by decide) (by decide)
    (by decide) σ.isNearlySymmetric.1 hx₀ τ
  obtain ⟨r, hr⟩ := exists_hasAbsoluteSigns_of_sided (D := triple σ.toTripleData hd)
    (Δ := tripleData σ.toTripleData hd) (i := 0) (j := 1) (l := 2) (by decide) (by decide)
    (by decide) σ.isNearlySymmetric.1 hJ.1.1 σ.isNearlySymmetric.2 n₀.mem_generic.1 hJ.1.1 rfl hx₀
    (fun y hy y' hy' => ⟨(hone y y' hy hy').choose⟩) hC hs τ hp hε ha hx hq ⟨y, hy, hvy⟩ ψ ⟨L, hL⟩
  exact (exists_hasAbsoluteSigns_iff_turned hΦ hi t).1 ⟨r, hr⟩

end RefinedNotions.SignedNaturality
