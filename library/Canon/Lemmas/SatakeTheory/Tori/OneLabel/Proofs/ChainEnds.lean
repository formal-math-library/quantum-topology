import Canon.Lemmas.LanglandsSpectral.HK.HeckeModification
import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Trivial
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ChainRoots
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.Exists
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Degrees

/-!
# Chains with a given end

Let one Hecke colour act on bundles of a torus with a trivialised line.  Every bundle with a root of
the line and a tuple of points is the first bundle of a chain with roots, and the last one of
another, whose other bundle has any degrees.

## Main results

* `SatakeTheory.Tori.exists_chain_ends`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.Tori

/-- A map of roots to that of a chain at a cut that keeps the points gives an isomorphism of the
bundles with roots and tuples of points, over an isomorphism of algebras. -/
theorem nonempty_iso_cutTuple {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {L : StackLine (bunStack X G)} {ρ : ModuleOperation.{u + 1}} {b : (rootedCurveFibre L ρ).obj}
    {D : GlobalCut ρ} {P : SquareRootPoint L}
    {x : ULift.{u} (Fin ρ.tgt.size) → (testScheme P.point.algebra ⟶ X)} {i hi}
    (n : P ⟶ b.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj b) D)) (hn : IsIso n.point.map)
    (hb : ∀ j, b.1.chain.points (labelAt ((forgetCurveRoots L ρ).obj b) j) =
      testHom n.point.map ≫ x ⟨j⟩) :
    Nonempty ((⟨P, ⟨P.point.algebra, x⟩, i, hi⟩ :
      ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).obj) ≅
        (cutTuple L D).obj b) := by
  let y : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).obj :=
    ⟨P, ⟨P.point.algebra, x⟩, i, hi⟩
  let τ : y.snd ⟶ ((cutTuple L D).obj b).snd := ⟨n.point.map, funext fun j => (hb j.down).symm⟩
  have h : i.hom = 𝟙 _ := LanglandsTheory.BunPicard.prod_iso_hom_eq y
  let φ : y ⟶ (cutTuple L D).obj b := ⟨n, τ,
    (Category.comp_id n.point.map).trans (congrArg (· ≫ n.point.map) h ▸ (Category.id_comp _).symm)⟩
  exact ⟨@asIso _ _ _ _ φ (isIso_of_isIso_map (Z := ((squareRootGerbe L).prod _)) φ hn)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] {r : ℕ}
  (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L) {ι : Type u} [Fintype ι]
  (i₀ : ι) {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size} (h : IsStep l)
  {y : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).obj}
  {d : Fin r → ℤ} (hy : HasDegrees (coordinate f) d y.fst.point) (d' : Fin r → ℤ)

include t i₀ h hy

/-- **Every bundle with a root and a tuple of points is the first one of a chain, and the last one of
another**, whose other bundles have any degrees. -/
theorem exists_chain_ends :
    (∃ b : (rootedCurveFibre L ρ).obj, Nonempty (y ≅ (cutTuple L (GlobalCut.start ρ)).obj b) ∧
      HasDegrees (coordinate f) d' ((cutFunctor (finish ρ)).obj ((forgetCurveRoots L ρ).obj b))) ∧
    ∃ b : (rootedCurveFibre L ρ).obj, Nonempty (y ≅ (cutTuple L (finish ρ)).obj b) ∧ HasDegrees
      (coordinate f) d' ((cutFunctor (GlobalCut.start ρ)).obj ((forgetCurveRoots L ρ).obj b)) := by
  obtain ⟨P, ⟨R, x⟩, i, hi⟩ := y
  obtain rfl : R = P.point.algebra := ClassicalPrestack.FiberProductPoint.base_eq
    (⟨P, ⟨R, x⟩, i, hi⟩ :
      ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).obj)
  obtain ⟨M, hM, hd⟩ := exists_modification_of_hasDegrees f (fun i => x ⟨l i⟩) i₀ P.point.torsor hy
    d'
  have hM' : IsIso (CommAlgCat.ofHom M.map) := by
    rw [hM]
    exact inferInstanceAs (IsIso (𝟙 P.point.algebra))
  have key : ∀ {b : (rootedCurveFibre L ρ).obj} {D : GlobalCut ρ} (e : P.point.algebra = _)
      (n : P ⟶ b.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj b) D))
      (_ : n.point.map = CommAlgCat.ofHom M.map ≫ eqToHom e)
      (_ : ∀ j, b.1.chain.points (labelAt ((forgetCurveRoots L ρ).obj b) j) =
        testHom (eqToHom e) ≫ algHomEquivSpec M.map ≫ x ⟨j⟩),
      Nonempty ((⟨P, ⟨P.point.algebra, x⟩, i, hi⟩ : ((squareRootGerbe L).prod
        (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).obj) ≅ (cutTuple L D).obj b) :=
    fun e n hn hb => nonempty_iso_cutTuple n (hn ▸ inferInstance) fun j => by
      rw [hn, PuncturedDiscData.testHom_comp, Category.assoc]
      exact hb j
  let B := heckePointOf M
  let γ := sqrtSectionPoint t ⟨P.point.algebra, M.source⟩
  let m : P.point ⟶ ⟨P.point.algebra, B.target⟩ := ⟨CommAlgCat.ofHom M.map, .ofPullback _ _⟩
  constructor
  · obtain ⟨b, e, g, n₀, n₁, hg, hb, h₀, -⟩ := exists_rootedChain L h
      (fun j => algHomEquivSpec M.map ≫ x ⟨j⟩) B.modification.symm P γ m (𝟙 _)
    exact ⟨b, key e n₀ ((congrArg BunPoint.Hom.map h₀).trans (congrArg (m.map ≫ ·) hg)) hb,
      hd.of_hom n₁.point⟩
  · obtain ⟨b, e, g, n₀, n₁, hg, hb, -, h₁⟩ := exists_rootedChain L h
      (fun j => algHomEquivSpec M.map ≫ x ⟨j⟩) B.modification γ P (𝟙 _) m
    exact ⟨b, key e n₁ ((congrArg BunPoint.Hom.map h₁).trans (congrArg (m.map ≫ ·) hg)) hb,
      hd.of_hom n₀.point⟩

end SatakeTheory.Tori

end
