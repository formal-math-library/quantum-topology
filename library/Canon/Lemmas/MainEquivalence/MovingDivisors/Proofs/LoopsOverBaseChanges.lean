import Canon.Lemmas.MainEquivalence.MovingDivisors.FramedArrows
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.MapsOfPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ProductValues
import Canon.Lemmas.MainEquivalence.Push.PartArrows

/-!
# The loops of a family of modifications over a base change

Let a family of bundles agree with a given bundle where a section of a line has no zeros. Over an
extension of the base, the family is a modification of a base change of the bundle, with loops at
framed points that lie over the zeros.

## Main results

* `MainEquivalence.PartialBundle.exists_restriction_hom`: arrows factor through base changes.
* `SatakeTheory.MainEquivalence.exists_pair_hasLoops`: the loops.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace MainEquivalence.PartialBundle

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} {P₀ P : BunPoint X G} {g : P₀.algebra ⟶ S}

/-- An arrow from the restriction of a bundle factors through those of its base changes. -/
theorem exists_restriction_hom (m : P₀ ⟶ P) {f : S ⟶ P.algebra} (hf : g ≫ f = m.map)
    {R : PartialBundle s.partToBase G} (α : s.partBundle P₀ g ⟶ R) {θ : P.algebra ⟶ R.algebra}
    (hθ : f ≫ θ = R.base) :
    ∃ β : restriction (p := s.partToBase) s.partToCurve P f ⟶ R, β.map = θ ∧
      β.torsor.hom ≫ P.torsor.pullbackFst _ ≫ m.torsor.hom =
        α.torsor.hom ≫ (s.partBundleFst P₀ g).hom := by
  let γ : s.partBundle P₀ g ⟶ restriction (p := s.partToBase) s.partToCurve P f :=
    s.partBundleHom hf ((MapOver.ofPullback P.torsor _).comp m.torsor)
  have hα : α.map = γ.map ≫ θ :=
    ((Category.id_comp _).symm.trans α.base_map).trans hθ.symm
  obtain ⟨β, ⟨hβ, hc⟩, -⟩ := (partialBundles s.partToBase G).existsUnique_factor γ α θ hα.symm
  refine ⟨β, hβ, ?_⟩
  have h₁ : γ.torsor.hom ≫ (s.partBundleFst P₀ g).hom = P.torsor.pullbackFst _ ≫ m.torsor.hom :=
    s.partBundleHom_fst hf _
  have h₂ : β.torsor.hom ≫ γ.torsor.hom = α.torsor.hom := congrArg (fun z ↦ z.torsor.hom) hc
  rw [← h₂, Category.assoc, h₁]
  rfl

end MainEquivalence.PartialBundle

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence PartialBundle

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {S : CommAlgCat.{u} k}
  {L : StackLine (bunStack X (hopfGroup k H))} {T B : ClassicalPrestack k}
  {τ : (squareRootGerbe (lineOver L S)).toBasedCategory ⥤ᵇ B.toBasedCategory}
  {τ' : T.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- Pairs over a base lift along maps of algebras. -/
theorem exists_pair_lift (q₀ : (fiberProduct τ τ').obj) {A : CommAlgCat.{u} k}
    (φ : q₀.fst.point.fst.algebra ⟶ A) :
    ∃ (q : (fiberProduct τ τ').obj) (l : q₀ ⟶ q) (ε : A ≅ q.fst.point.fst.algebra),
      l.fst.point.fst.map = φ ≫ ε.hom := by
  obtain ⟨q, l, hl⟩ := (fiberProduct τ τ').exists_lift q₀ φ
  have e := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ l hl
  exact ⟨q, l, eqToIso e.symm, (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ l hl).trans
    (Category.id_comp _)⟩

/-- The loops of the arrow from a base change of a bundle to a family of modifications. -/
theorem exists_hasLoops_of_pair [IsAlgClosed k] [Algebra.FinitePresentation k H]
    [IsSmoothProjectiveCurve X.hom]
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {P₀ P : BunPoint X (hopfGroup k H)} (m : P₀ ⟶ P) {g : P₀.algebra ⟶ S}
    {f : S ⟶ P.algebra} (hf : g ≫ f = m.map)
    (q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle P₀ g))).obj)
    {θ : P.algebra ⟶ q.fst.point.fst.algebra} (hθ : f ≫ θ = rootStructure q.fst) {J : Type u}
    [Fintype J] (G : J → FramedPoint P) (hG : AreApart fun j => (G j).point) {n : J → ℕ}
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros
      fun i : Σ j, Fin (n j) => (G i.1).point)
    (τ : ∀ j, Nonempty (PointSection q.fst.point.fst (testHom θ ≫ (G j).point))) :
    ∃ (β : restriction (p := s.partToBase) s.partToCurve P f ⟶
        restriction s.partToCurve q.fst.point.fst (rootStructure q.fst))
      (l : J → LoopGroup k H q.fst.point.fst.algebra), β.map = θ ∧
        β.torsor.hom ≫ P.torsor.pullbackFst _ ≫ m.torsor.hom =
          (PartialBundle.Hom.torsor (pairArrow q)).hom ≫ (s.partBundleFst P₀ g).hom ∧
        HasLoops β G l := by
  obtain ⟨β, hβ, h⟩ := exists_restriction_hom m hf (pairArrow q) (θ := θ) hθ
  obtain ⟨l, hl⟩ := exists_hasLoops (s := s) β G hG hz fun j => (hβ ▸ (τ j).some)
  exact ⟨β, l, hβ, h, hl⟩

/-- **The loops of a family of modifications** of a bundle, over a base change of the bundle. -/
theorem exists_pair_hasLoops [IsAlgClosed k] [Algebra.FinitePresentation k H]
    [IsSmoothProjectiveCurve X.hom]
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {P₀ P : BunPoint X (hopfGroup k H)} (m : P₀ ⟶ P) {g : P₀.algebra ⟶ S}
    (q₀ : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle P₀ g))).obj)
    {ψ : q₀.fst.point.fst.algebra ⟶ P.algebra} (hψ : g ≫ rootStructure q₀.fst ≫ ψ = m.map)
    {J : Type u} [Fintype J] {y : J → (testScheme q₀.fst.point.fst.algebra ⟶ X)}
    (hτ : ∀ {q'} (l : q₀ ⟶ q') (j : J),
      Nonempty (PointSection q'.fst.point.fst (testHom l.fst.point.fst.map ≫ y j)))
    {G : J → FramedPoint P} (hy : ∀ j, (G j).point = testHom ψ ≫ y j)
    (hG : AreApart fun j => (G j).point) {n : J → ℕ}
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure q₀.fst ≫ ψ).op)).HasZeros
      fun i : Σ j, Fin (n j) => (G i.1).point) :
    ∃ (q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
        (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle P₀ g))).obj)
      (l : q₀ ⟶ q) (β : restriction (p := s.partToBase) s.partToCurve P (rootStructure q₀.fst ≫ ψ) ⟶
        restriction s.partToCurve q.fst.point.fst (rootStructure q.fst))
      (w : J → LoopGroup k H q.fst.point.fst.algebra), IsIso β.map ∧
        l.fst.point.fst.map = ψ ≫ β.map ∧ β.torsor.hom ≫ P.torsor.pullbackFst _ ≫ m.torsor.hom =
          (PartialBundle.Hom.torsor (pairArrow q)).hom ≫ (s.partBundleFst P₀ g).hom ∧
        HasLoops β G w := by
  obtain ⟨q, l, ε, hl⟩ := exists_pair_lift q₀ ψ
  have hr : rootStructure q₀.fst ≫ l.fst.point.fst.map = rootStructure q.fst :=
    PartialBundle.Hom.base_map ((restrictRoots L s.partToBase s.partToCurve).map l.fst)
  have τ (j) : Nonempty (PointSection q.fst.point.fst (testHom ε.hom ≫ (G j).point)) := by
    have h₁ := hτ l j
    rwa [hl, PuncturedDiscData.testHom_comp, Category.assoc, ← hy] at h₁
  obtain ⟨β, w, hβ, h, hw⟩ := exists_hasLoops_of_pair m hψ q
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl.symm).trans hr)) G hG hz τ
  have : IsIso ε.hom := Iso.isIso_hom ε
  exact ⟨q, l, β, w, hβ ▸ this, hβ ▸ hl, h, hw⟩

end SatakeTheory.MainEquivalence
