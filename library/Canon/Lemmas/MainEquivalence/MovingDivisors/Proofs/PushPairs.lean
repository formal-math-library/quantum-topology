import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedPushes
import Canon.Lemmas.MainEquivalence.Push.Composites

/-!
# Pairs of a bundle and its push

Let the bundles for `P` have canonical square roots of a line at the bundles for `G` that they
induce. A bundle of a type over `S` and its push along a section agree where the section has no
zeros. So with their roots they are a pair of bundles.

## Main definitions

* `MainEquivalence.TypePush.SectionMap.trans`: the section of a composite of pushes.
* `MainEquivalence.TypePush.Push.partArrow`: the isomorphism where the section has no zeros.
* `MainEquivalence.TypePush.SectionMap.IsPushPair`: the pairs of a bundle and its push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard (inducedFunctor)
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence

namespace MainEquivalence.TypePush

section Composite

variable {k : Type u} [CommRing k] {X M : Over (Spec (CommRingCat.of k))} [GrpObj M]
  {c' c₀' c₁' : Contraction M} {V V₀ V₁ : BunPoint X M} {t : TypePush c' V V₀}
  {t₀ : TypePush c₀' V₀ V₁} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}

/-- The section of a composite of pushes is that of the first one. -/
def SectionMap.trans (r : t.SectionMap s) {h : c₁'.IsComposite c' c₀'}
    {l : SchemeTorsor.MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
    {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun} : (t.trans h t₀ l hl).SectionMap s :=
  ⟨r.base, r.line, r.comp_toFun⟩

end Composite

section Arrow

variable {k : Type u} [CommRing k] {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P]
  [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {c : Contraction P} {c' : Contraction M}
  {V V₀ : BunPoint X M} {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}

/-- The map of functions of a push respects those on the family. -/
theorem Push.comp_base (p : t.Push c E E₀) (r : t.SectionMap s) {f : S ⟶ V₀.algebra}
    (hf : f ≫ t.base = r.base) : (f ≫ E₀.hom.map) ≫ p.base = r.base ≫ E.hom.map :=
  (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) p.map_comp_base).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ E.hom.map) hf)))

/-- The isomorphism of the induced bundles of a bundle and its push, where the section has no
zeros, if both types lie over the family. -/
def Push.partArrow (p : t.Push c E E₀) (r : t.SectionMap s) (j : P ⟶ G) [IsMonHom j]
    {f : S ⟶ V₀.algebra} (hf : f ≫ t.base = r.base) :
    PartialBundle.restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E₀.right)
        (f ≫ E₀.hom.map) ⟶
      .restriction s.partToCurve ((inducedFunctor X j).obj E.right) (r.base ≫ E.hom.map) :=
  ⟨p.base, p.comp_base r hf, (SchemeTorsor.MapOver.ofPullback _ _).lift
    (inducedRestriction j (p.toPushed r)) _ (familyPullbackMap_toCurve _ _ _)⟩

end Arrow

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {j : P ⟶ hopfGroup k H} [IsMonHom j]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable (π) in
/-- **The pairs of a bundle and its push** over a family, with the canonical roots at both. -/
def SectionMap.IsPushPair (r : t.SectionMap s) {L : StackLine (bunStack X (hopfGroup k H))}
    {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
    (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j) (c : Contraction P)
    {f : S ⟶ V₀.algebra} (hf : f ≫ t.base = r.base)
    (a : (rootedPairsOff L s.partToBase s.partToCurve).obj) : Prop :=
  ∃ (E : BundlesOfType X π V) (E₀ : BundlesOfType X π V₀) (p : t.Push c E E₀)
    (u : r.root i E ≅ a.fst) (v : rootOfType i f E₀ ⟶ a.snd),
    PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve (i.inv.app E₀.right)
        ((Category.assoc _ _ _).trans (Category.comp_id _).symm) ≫
          (restrictRoots L s.partToBase s.partToCurve).map v =
      p.partArrow r j hf ≫ PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve
        (i.inv.app E.right) ((Category.assoc _ _ _).trans (Category.comp_id _).symm) ≫
          (restrictRoots L s.partToBase s.partToCurve).map u.hom ≫ a.iso.hom

end MainEquivalence.TypePush

end
