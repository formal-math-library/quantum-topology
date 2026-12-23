import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.CoefficientOver

/-!
# Maps of bundles with a push and a square root

The pair of a bundle with a push, with the canonical root at the first bundle, is functorial in this
bundle.

## Main definition

* `MainEquivalence.TypePush.SectionMap.rootedPairMap`: the map of pairs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral LanglandsStatement DerivedGeometry
open LanglandsTheory.BunPicard (inducedFunctor)
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- Restriction of commuting squares. -/
theorem PartialBundle.restrictionMap_commSq {k : CommRingCat.{u}} {X G U : Over (Spec k)}
    [GrpObj G] {S : CommAlgCat.{u} k} {p : U ⟶ (algSpec k).obj (op S)} (v : U ⟶ X)
    {a b c d : BunPoint X G} {m : a ⟶ b} {m' : b ⟶ d} {n : a ⟶ c} {n' : c ⟶ d}
    (e : m ≫ m' = n ≫ n') {f : S ⟶ a.algebra} {fb : S ⟶ b.algebra} {fc : S ⟶ c.algebra}
    {fd : S ⟶ d.algebra} (hn : f ≫ n.map = fc) (hn' : fc ≫ n'.map = fd) {hm : f ≫ m.map = fb}
    {hm' : fb ≫ m'.map = fd} :
    restrictionMap (p := p) v m hm ≫ restrictionMap v m' hm' =
      restrictionMap v n hn ≫ restrictionMap v n' hn' := by
  have key {x y : a ⟶ d} (h : x = y) (hx : f ≫ x.map = fd) (hy : f ≫ y.map = fd) :
      restrictionMap (p := p) v x hx = restrictionMap v y hy := by
    subst h
    rfl
  have h (hx : f ≫ (m ≫ m').map = fd) (hy : f ≫ (n ≫ n').map = fd) :=
    (restrictionMap_comp (p := p) v m m' hm hm' hx).symm.trans
      ((key e hx hy).trans (restrictionMap_comp v n n' hn hn' hy))
  refine h ?_ ?_
  · rw [← hm', ← hm]
    exact (Category.assoc _ _ _).symm
  · rw [← hn', ← hn]
    exact (Category.assoc _ _ _).symm

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) {E₀ : BundlesOfType X π V₀} {j : P ⟶ hopfGroup k H} [IsMonHom j]
  {g : E₀.right.algebra ⟶ S}
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

/-- The roots of bundles of a type are functorial over `S`. -/
theorem rootMapOfType_comp (f : S ⟶ V.algebra) {E E' : BundlesOfType X π V} (m : E ⟶ E') :
    rootMapOfType i f E ≫ (squareRootGerbe L).p.map (R.map m.right) = rootMapOfType i f E' := by
  have hm : (i.inv.app E.right).map ≫ (squareRootGerbe L).p.map (R.map m.right) =
      m.right.map ≫ (i.inv.app E'.right).map :=
    congrArg BunPoint.Hom.map (i.inv.naturality m.right).symm
  refine (Category.assoc _ _ _).trans (congrArg (f ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (E.hom.map ≫ ·) hm).trans ((Category.assoc _ _ _).symm.trans ?_))))
  exact congrArg (· ≫ (i.inv.app E'.right).map) (congrArg BunPoint.Hom.map (StructuredArrow.w m))

/-- The pair of a bundle with a push is functorial in the bundle. -/
def TypePush.SectionMap.rootedPairMap {z z' : (t.pushPrestack c E₀).obj} (m : z ⟶ z') :
    r.rootedPair hg i z ⟶ r.rootedPair hg i z' :=
  pairOfArrowMap (rootPointMap (R.map m.1.right) (rootMapOfType_comp i r.base m.1)) (by
    have h := z.2.inducedArrow_comp r j m.1 (hg z.2) (hg _) (r.base_comp m.1)
    have e : z.2.baseChange m.1 = z'.2 := m.2
    rw [e] at h
    refine (Category.assoc _ _ _).trans ((congrArg (z.2.inducedArrow r j (hg z.2) ≫ ·)
      (PartialBundle.restrictionMap_commSq s.partToCurve (i.inv.naturality m.1.right).symm
        (r.base_comp m.1) ((Category.assoc _ _ _).trans (Category.comp_id _).symm))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h))

end MainEquivalence

end
