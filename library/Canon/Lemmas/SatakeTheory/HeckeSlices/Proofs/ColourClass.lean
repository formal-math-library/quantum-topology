import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ChainClass
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceValue
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourDetection

/-!
# Chains under framed bundles as points of the Grassmannian

Let a Hecke colour with one label act by a chain whose last bundle has a frame on the disc at the
point of the colour, so that the first bundle is the modification of the last one by a loop.  Then
the chain of the colour is a point of the Grassmannian, with the class of the inverse loop.

## Main results

* `SatakeTheory.HeckeSlices.points_colourDisc`: the point of the curve.
* `SatakeTheory.HeckeSlices.exists_openClass_colourDisc`: the point of the Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet ClassicalLanglands LanglandsStatement LanglandsTheory.Hecke
  SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.Tori SatakeTheory.ModuleFibre

namespace SatakeTheory.HeckeSlices

/-- A node of the curve under an action of one label restricts to those off the point of the disc
of its colour. -/
theorem le_lift_offPoints {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (a : (curveFibre X G (mapOperation (colourAction.{u + 1} 0 (id : Fin 1 → Fin 1)))).obj)
    {B : ColourChain.{u, u + 1} X G} (x : CrossChain a.1 B)
    (hB : B.operation = actingColour.{u} 1)
    (hx : HEq x.operation (toActing.{u} (id : Fin 1 → Fin 1)))
    (h : (FactorisationOperation.colour B.chain.operation).isHecke = true)
    (N : GlobalNode (mapOperation (colourAction.{u + 1} 0 (id : Fin 1 → Fin 1)))) :
    nodeAt a N ≤ x.operation.lift (B.node ((ChainPoint.endNode h).offPoints Set.univ)) := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e' hB
  subst e' hB
  obtain ⟨⟨ρ, R', p', tor', r', r₁', r₂'⟩, hA⟩ := a
  obtain ⟨o, φ, hpts, res, hnat⟩ := x
  dsimp only at hx ⊢
  revert o
  change ρ = _ at hA
  subst hA
  intro o hpts res hnat hx
  obtain rfl := eq_of_heq hx
  have key (i : Fin 1) : i ∈ (CrossMap.lift (toActing.{u} (id : Fin 1 → Fin 1))
      ((ChainPoint.endNode h).offPoints Set.univ)).punctured :=
    ⟨i, trivial, Subsingleton.elim (α := Fin 1) _ _⟩
  exact ⟨fun i _ => key i, fun _ _ i _ => key i⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {e : (squareRootGerbe L).obj}
  {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X}

omit [Algebra.FinitePresentation k H] in
/-- The point of the disc of a colour on the curve. -/
theorem points_colourDisc (z : (chainsTo e x).obj) (i) :
    (colourDisc hG z.1).point.chain.points i = testHom (crossDisc hG z.1).chain.map ≫
      testHom (Hecke.paramHom ((chainsToSlice e x).obj z)) ≫ x := by
  obtain ⟨hB, hx⟩ := operation_crossDisc hG z.1
  obtain ⟨j, rfl⟩ := Tori.exists_label_eq (colourDisc hG z.1).colourChain i
  refine ((crossDisc hG z.1).chain.points_eq j).trans (congrArg (testHom _ ≫ ·) ?_)
  exact (congrArg z.1.1.chain.points (labelMap_of_heq ((forgetCurveRoots L _).obj z.1) _ hB hx
    j)).trans (congrFun ((chainsToSlice e x).obj z).2.2 ⟨⟩)

variable {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx (bundleAt e).torsor)

/-- **The point of the Grassmannian of a chain** under a framed bundle, whose last bundle has a
section. -/
theorem exists_openClass_colourDisc (z : (chainsTo e x).obj)
    {g : LoopGroup k H ((chainsTo e x).p.obj z)}
    (hg : loopTorsorClass k H _ g = (sliceClass σ).cls ((chainsToSlice e x).obj z)) :
    ∃ s₀ hs₀, ∃ hA : IsLabelIn V (⟨(colourDisc hG z.1).point, colourDisc_operation hG z.1, s₀,
        hs₀⟩ : RootedGrassmannianPoint k H X 0),
      openClass hV hs hA = (torsorGrassmannian (hopfGroup k H)).map (crossDisc hG z.1).chain.map
        (loopTorsorClass k H _ g⁻¹) ∧
      ∃ t, t ≫ ((colourDisc hG z.1).point.chain.torsor
        ((ChainPoint.endNode (colourDisc_isHecke hG z.1)).around Set.univ)).proj = 𝟙 _ := by
  let c := (forgetCurveRoots L _).obj z.1
  let y := (crossDisc hG z.1).chain
  obtain ⟨hB, hx'⟩ := operation_crossDisc hG z.1
  have hh := colourDisc_isHecke hG z.1
  obtain ⟨h₀, h₁⟩ := lift_colourNodes c y hB hx' hh
  have hN := le_lift_offPoints c y hB hx' hh
    (HeckeKernel.offNode fun _ : PUnit.{u + 1} => (0 : Fin (0 + 1)))
  exact exists_openClass_chainPoint σ (Hecke.bundleHom ((chainsToSlice e x).obj z)).torsor
    (colourDisc_operation hG z.1) y h₀.ge h₁.ge hN (points_colourDisc hG z) hg

end SatakeTheory.HeckeSlices

end
