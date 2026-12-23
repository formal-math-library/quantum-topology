import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsOfPushes

/-!
# Pairs of bundles over two bundles with a push

Let two bundles of given types have pushes to one bundle. They give a family of pairs of bundles
with square roots that agree off the zeros of a section. The members of each pair with a map from
this family are induced from base changes of the two bundles, and the isomorphism of the pair is
given by the pushes.

## Main results

* `SatakeTheory.MainEquivalence.exists_push_of_root`: one bundle.
* `SatakeTheory.MainEquivalence.exists_pushes_of_hom`: the pairs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
open LanglandsSpectral LanglandsStatement MainEquivalence MainEquivalence.PartialBundle
open DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory.BunPicard (inducedFunctor)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- The arrows to the members of pairs over a product of families agree. -/
theorem pairArrow_comp_hom {k : Type u} [CommRing k] {T₁ T₂ B : ClassicalPrestack k}
    {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {b₀ : B.obj} {q : FiberProductPoint τ₁ (pointsTo b₀)} {z : FiberProductPoint τ₂ (pointsTo b₀)}
    (a : FamilyProduct q z) {b : (fiberProduct τ₁ τ₂).obj} (v : a.pair ⟶ b) :
    (pairArrow q ≫ τ₁.map (a.left.fst ≫ v.fst)) ≫ b.iso.hom =
      pairArrow z ≫ τ₂.map (a.right.fst ≫ v.snd) := by
  refine (Category.assoc _ _ _).trans ((congrArg (pairArrow q ≫ ·) ((congrArg (· ≫ b.iso.hom)
    (τ₁.map_comp _ _)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) v.w)))).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ τ₂.map v.snd) (pairArrow_comp_familyProduct a)).trans
    ((Category.assoc _ _ _).trans (congrArg (pairArrow z ≫ ·) (τ₂.map_comp _ _).symm)))
  exact ((Category.assoc _ _ _).trans (congrArg (pairArrow q ≫ ·) (Category.assoc _ _ _))).symm

section Families

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X B M : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj M]
  {π : B ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction B} {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀}
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} (r : t.SectionMap s) {E₀ : BundlesOfType X π V₀} {j : B ⟶ hopfGroup k H}
  [IsMonHom j] {g : E₀.right.algebra ⟶ S}
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)
  {L : StackLine (bunStack X (hopfGroup k H))} {R : BunPoint X B ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

/-- **Bundles with a square root over the bundle of a push** are induced from base changes of it. -/
theorem exists_push_of_root {z : (t.pushPrestack c E₀).obj}
    {d : (squareRootGerbe (lineOver L S)).obj} (w : r.root i z.1 ⟶ d) :
    ∃ (Z : (t.pushPrestack c E₀).obj) (m : z ⟶ Z)
      (n : (inducedFunctor X j).obj Z.1.right ⟶ d.point.fst)
      (hn : (r.base ≫ Z.1.hom.map) ≫ n.map = rootStructure d), IsIso n.map ∧
        m.1.right.map ≫ n.map = (i.inv.app z.1.right).map ≫ w.point.fst.map ∧
        pairArrow (r.rootedPair hg i z) ≫ (restrictRoots L s.partToBase s.partToCurve).map w =
          Z.2.inducedArrow r j (hg Z.2) ≫ restrictionMap s.partToCurve n hn := by
  let F : (t.pushPrestack c E₀).toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory :=
    { toFunctor := CategoryOfElements.π _ ⋙ StructuredArrow.proj _ _ ⋙ inducedFunctor X j
      w := rfl }
  obtain ⟨Z, m, n, -, hn, h⟩ : ∃ (Z : (t.pushPrestack c E₀).obj) (m : z ⟶ Z)
      (n : (inducedFunctor X j).obj Z.1.right ⟶ d.point.fst), IsIso n ∧ IsIso n.map ∧
        (inducedFunctor X j).map m.1.right ≫ n = i.inv.app z.1.right ≫ w.point.fst :=
    exists_map_comp_iso_eq F _
  have h' : m.1.right.map ≫ n.map = (i.inv.app z.1.right).map ≫ w.point.fst.map :=
    congrArg BunPoint.Hom.map h
  have hd : (r.base ≫ Z.1.hom.map) ≫ n.map = rootStructure d := by
    have e₁ := (congrArg (· ≫ n.map) (r.base_comp m.1)).symm.trans ((Category.assoc _ _ _).trans
      (congrArg ((r.base ≫ z.1.hom.map) ≫ ·) h'))
    refine e₁.trans ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (PartialBundle.Hom.base_map
      ((restrictRoots L s.partToBase s.partToCurve).map w))))
    exact congrArg (· ≫ w.point.fst.map) ((Category.assoc _ _ _).trans (Category.comp_id _).symm)
  refine ⟨Z, m, n, hd, hn, h', ?_⟩
  have h₁ := z.2.inducedArrow_comp r j m.1 (hg z.2) (hg _) (r.base_comp m.1)
  rw [show z.2.baseChange m.1 = Z.2 from m.2] at h₁
  refine (congrArg (· ≫ _) (pairArrow_pairOfArrow
    (τ := restrictRoots L s.partToBase s.partToCurve) (r.root i z.1) _)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ restrictionMap (p := s.partToBase) s.partToCurve n _) h₁)))
  exact congrArg (z.2.inducedArrow r j (hg z.2) ≫ ·)
    (PartialBundle.restrictionMap_commSq _ h.symm _ _)

/-- **Pairs over a product of two families of bundles with a push** are induced from base changes of
these bundles. -/
theorem exists_pushes_of_hom {c₁ : Contraction B} {c₁' : Contraction M} {V₁ : BunPoint X M}
    {t₁ : TypePush c₁' V₁ V₀} (r₁ : t₁.SectionMap s)
    (hg₁ : ∀ {E : BundlesOfType X π V₁} (p : t₁.Push c₁ E E₀), g ≫ r₁.base ≫ E.hom.map = p.base)
    {z : (t₁.pushPrestack c₁ E₀).obj} {z₀ : (t.pushPrestack c E₀).obj}
    (a : FamilyProduct (r₁.rootedPair hg₁ i z) (r.rootedPair hg i z₀))
    {b : (rootedPairsOff L s.partToBase s.partToCurve).obj} (v : a.pair ⟶ b) :
    ∃ (Z : (t₁.pushPrestack c₁ E₀).obj) (m : z ⟶ Z)
      (w : (inducedFunctor X j).obj Z.1.right ⟶ b.fst.point.fst)
      (hw : (r₁.base ≫ Z.1.hom.map) ≫ w.map = rootStructure b.fst)
      (Z₀ : (t.pushPrestack c E₀).obj) (m₀ : z₀ ⟶ Z₀)
      (w₀ : (inducedFunctor X j).obj Z₀.1.right ⟶ b.snd.point.fst)
      (hw₀ : (r.base ≫ Z₀.1.hom.map) ≫ w₀.map = rootStructure b.snd), IsIso w.map ∧ IsIso w₀.map ∧
        m.1.right.map ≫ w.map =
          (i.inv.app z.1.right).map ≫ a.fromLeft ≫ v.fst.point.fst.map ∧
        m₀.1.right.map ≫ w₀.map =
          (i.inv.app z₀.1.right).map ≫ a.fromRight ≫ v.fst.point.fst.map ≫ b.iso.hom.map ∧
        (Z.2.inducedArrow r₁ j (hg₁ Z.2) ≫ restrictionMap s.partToCurve w hw) ≫ b.iso.hom =
          Z₀.2.inducedArrow r j (hg Z₀.2) ≫ restrictionMap s.partToCurve w₀ hw₀ := by
  obtain ⟨Z, m, w, hw, hw', h, h'⟩ := exists_push_of_root r₁ hg₁ i (z := z) (a.left.fst ≫ v.fst)
  obtain ⟨Z₀, m₀, w₀, hw₀, hw₀', h₀, h₀'⟩ :=
    exists_push_of_root r hg i (z := z₀) (a.right.fst ≫ v.snd)
  refine ⟨Z, m, w, hw, Z₀, m₀, w₀, hw₀, hw', hw₀', h, h₀.trans ?_, ?_⟩
  · let ρ : (r.root i z₀.1).point.fst.algebra ⟶ a.pair.snd.point.fst.algebra :=
      a.right.fst.point.fst.map
    let ε : a.pair.fst.point.fst.algebra ⟶ a.pair.snd.point.fst.algebra := a.pair.iso.hom.map
    have hε : ε = eqToHom a.point.base_eq.symm :=
      (@IsHomLift.fac' _ _ _ _ (partialBundles s.partToBase (hopfGroup k H)).p _ _ _ _ _
        a.pair.iso.hom a.pair.isHomLift).trans
          ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
    have hω : a.fromRight ≫ ε = ρ := by
      rw [hε]
      exact (Category.assoc _ _ _).trans ((congrArg (ρ ≫ ·) (eqToHom_trans _ _)).trans
        (Category.comp_id _))
    have hv : v.fst.point.fst.map ≫ b.iso.hom.map = ε ≫ v.snd.point.fst.map :=
      congrArg PartialBundle.Hom.map v.w
    refine congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg (a.fromRight ≫ ·) hv).symm)
    exact (congrArg (· ≫ v.snd.point.fst.map) hω).symm.trans (Category.assoc _ _ _)
  · rw [← h', ← h₀']
    exact pairArrow_comp_hom a v

end Families

end SatakeTheory.MainEquivalence

end
