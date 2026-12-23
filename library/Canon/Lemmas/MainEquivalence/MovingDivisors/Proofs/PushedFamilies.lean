import Canon.Lemmas.MainEquivalence.CasselmanShalika.UniversalPushes
import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProducts.OverBase
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsOfPushes
import Canon.Lemmas.MainEquivalence.Punctured.FreePushouts
import Canon.Lemmas.MainEquivalence.Push.AtlasesOverAlgebras
import Canon.Lemmas.MainEquivalence.Push.PrecomposedPushes

/-!
# Families of pairs as bundles with a push

Let `q` be a family of bundles for a group `G` over `S`, with a root of a line and an isomorphism
with a bundle induced from `E₀` off the zeros of a section, and let `E` be the base change of `E₀`
to the algebra of `q`.  The product of `q` with the family of a free atlas of the bundles with a
push to `E₀` is an affine space over the universal bundle with a push to `E`.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_of_universalPush`: maps from a universal push to the
  bundles with a push to `E₀`.
* `SatakeTheory.MainEquivalence.exists_push_of_universalPush`: the product with a free atlas is an
  affine space over the universal push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra
open SatakeTheory.OneLabel
open LanglandsTheory.BunPicard (inducedFunctor)
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence PartialBundle DerivedGeometry DerivedGeometry.ClassicalPrestack

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

section Isomorphisms

variable {C : Type*} [Category* C] {A B : C}

/-- Two composites that agree after an isomorphism. -/
theorem comp_eq_of_isIso {S V R Z : C} {a : A ⟶ B} {g : B ⟶ S} {b : S ⟶ V} {t : A ⟶ V} [IsIso t]
    [IsIso b] (h : a ≫ g ≫ b = t) {f : S ⟶ R} {m : B ⟶ R} (hf : g ≫ f = m) {e : A ⟶ R}
    (he : a ≫ m = e) {p : R ⟶ Z} {v : V ⟶ Z} (hp : e ≫ p = t ≫ v) : f ≫ p = b ≫ v := by
  have h₁ : a ≫ g = t ≫ inv b := by rw [IsIso.eq_comp_inv, Category.assoc, h]
  have : IsIso (a ≫ g) := h₁ ▸ inferInstance
  rw [← cancel_epi (a ≫ g), Category.assoc, reassoc_of% hf, reassoc_of% he, hp, ← h]
  simp only [Category.assoc]

/-- Pushouts along maps that differ by an isomorphism. -/
theorem isPushout_of_iso {B' D P : C} {f : A ⟶ B} {g : A ⟶ D} {i : B ⟶ P} {j : D ⟶ P}
    (h : IsPushout f g i j) {f' : A ⟶ B'} {b : B' ⟶ B} (_ : IsIso b) (hb : f' ≫ b = f) :
    IsPushout f' g (b ≫ i) j :=
  h.of_iso (.refl _) (asIso b).symm (.refl _) (.refl _) (by simp [← hb]) (by simp) (by simp)
    (by simp)

end Isomorphisms

section Pushes

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c₁ : Contraction P} {c₁' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c₁' V V₀}
  {E₀ E : BundlesOfType X π V₀} {m : E₀ ⟶ E}

/-- The functions on `S` act through the type of a bundle with a push. -/
theorem comp_base_of_push [IsIso t.base] {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    (r : t.SectionMap s) [IsIso r.base] {g : E₀.right.algebra ⟶ S}
    (hg' : E₀.hom.map ≫ g ≫ r.base = t.base) {f : S ⟶ E.right.algebra} (hf : g ≫ f = m.right.map)
    {Z : BundlesOfType X π V} (p : t.Push c₁ Z E) : f ≫ p.base = r.base ≫ Z.hom.map :=
  comp_eq_of_isIso hg' hf (congrArg (fun n => n.map) (StructuredArrow.w m)) p.map_comp_base

/-- **Maps out of a universal push** to a base change of a bundle `E₀`: they are the maps to the
bundles with a push to `E₀` over the algebra of the base change. -/
theorem existsUnique_of_universalPush {y : (t.pushes c₁ E).Elements}
    (hy : ∀ y' : (t.pushes c₁ E).Elements, Algebra.FiniteType k y'.1.right.algebra →
      _root_.IsReduced y'.1.right.algebra → Nonempty (Unique (y ⟶ y')))
    (e : (t.pushes c₁ E₀).Elements) {τ : E.right.algebra ⟶ e.1.right.algebra}
    (hτ : m.right.map ≫ τ = e.2.base) (h₁ : Algebra.FiniteType k e.1.right.algebra)
    (h₂ : _root_.IsReduced e.1.right.algebra) :
    ∃! l : (t.pushes c₁ E₀).elementsMk y.1 (y.2.precomp m) ⟶ e, y.2.base ≫ l.1.right.map = τ := by
  obtain ⟨p, ⟨hp, hp'⟩, hu⟩ := e.2.existsUnique_precomp m hτ
  obtain ⟨⟨⟨l⟩, hl⟩⟩ := hy ⟨e.1, p⟩ h₁ h₂
  have key (l : y.1 ⟶ e.1) : (y.2.precomp m).baseChange l = (y.2.baseChange l).precomp m :=
    y.2.baseChange_precomp m l
  refine ⟨⟨l.1, (key _).trans ((congrArg (fun p => p.precomp m) l.2).trans hp')⟩,
    (congrArg (fun p => p.base) l.2).trans hp, fun l' hl' => ?_⟩
  have h' : y.2.baseChange l'.1 = p := hu _ ⟨hl', (key l'.1).symm.trans l'.2⟩
  have h'' := congrArg Subtype.val (hl ⟨l'.1, h'⟩)
  exact Subtype.ext h''

end Pushes

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [CommRing H'] [HopfAlgebra k H'] {X M : Over (Spec (CommRingCat.of k))} [GrpObj M]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {π : hopfGroup k H' ⟶ M} [IsMonHom π]
  {c₁ : Contraction (hopfGroup k H')} {c₁' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c₁' V V₀} [IsIso t.base] {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) [IsIso r.base] {E₀ : BundlesOfType X π V₀}
  {j : hopfGroup k H' ⟶ hopfGroup k H} [IsMonHom j] {g : E₀.right.algebra ⟶ S}
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c₁ E E₀), g ≫ r.base ≫ E.hom.map = p.base)
  (hg' : E₀.hom.map ≫ g ≫ r.base = t.base)
  {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X (hopfGroup k H') ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {z₀ : (t.pushPrestack c₁ E₀).obj} (hz₀ : IsFreeAtlas (t.pushPrestack c₁ E₀).p z₀)
  {q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H))
        (s.partBundle ((inducedFunctor X j).obj E₀.right) g))).obj}
  {E : BundlesOfType X π V₀} {m : E₀ ⟶ E} {f : S ⟶ E.right.algebra} (hf : g ≫ f = m.right.map)
  {β : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
    restriction s.partToCurve q.fst.point.fst (rootStructure q.fst)} [IsIso β.map]

include hg' hz₀ hf in
/-- **The product of a family of pairs with a free atlas** is an affine space over the universal
bundle with a push to the base change of `E₀` to the algebra of the family. -/
theorem exists_push_of_universalPush [Algebra.Smooth k q.fst.point.fst.algebra]
    [IsDomain q.fst.point.fst.algebra] {n₀ : ℕ} {x₀ : Fin n₀ → z₀.1.right.algebra}
    (hx₀ : IsFreeExtension (r.base ≫ z₀.1.hom.map) x₀) {y : (t.pushes c₁ E).Elements}
    [Algebra.FiniteType k y.1.right.algebra] [_root_.IsReduced y.1.right.algebra]
    (hy : ∀ y' : (t.pushes c₁ E).Elements, Algebra.FiniteType k y'.1.right.algebra →
      _root_.IsReduced y'.1.right.algebra → Nonempty (Unique (y ⟶ y'))) :
    ∃ (c : FamilyProduct q (r.rootedPair hg i z₀)) (z : (t.pushes c₁ E).Elements) (l : y ⟶ z)
      (d : ℕ) (x : Fin d → z.1.right.algebra)
      (w : (inducedFunctor X j).obj z.1.right ⟶ c.pair.snd.point.fst)
      (hw : (r.base ≫ z.1.hom.map) ≫ w.map = rootStructure c.pair.snd) (u : z₀.1 ⟶ z.1),
      IsFreeExtension l.1.right.map x ∧ IsIso w ∧
      z.2.base ≫ w.map = β.map ≫ c.left.fst.point.fst.map ≫ c.pair.iso.hom.map ∧
      (i.inv.app z₀.1.right).map ≫ c.fromRight ≫ c.pair.iso.hom.map = u.right.map ≫ w.map ∧
      pairArrow q ≫ secondArrow s (w := c.pair) c.left.fst =
        (z.2.precomp m).inducedArrow r j (hg _) ≫
          restrictionMap s.partToCurve w hw := by
  obtain ⟨a⟩ := FamilyProduct.nonempty q (r.rootedPair hg i z₀)
  obtain ⟨z, u, w, hw, φ, hwi, hφ, hφw, huw, hpw⟩ := exists_push_of_familyProduct r hg i a
  have hw' {Z Z' : BundlesOfType X π V} (n : Z ⟶ Z') : Z.hom.map ≫ n.right.map = Z'.hom.map :=
    congrArg (fun n => n.map) (StructuredArrow.w n)
  have hφ' : IsPushout f (r.base ≫ z₀.1.hom.map) (β.map ≫ φ) u.1.right.map :=
    isPushout_of_iso hφ ‹IsIso β.map› β.base_map
  have hfφ : f ≫ β.map ≫ φ = r.base ≫ z.1.hom.map :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) β.base_map).trans (hφ.w.trans
      ((Category.assoc _ _ _).trans (congrArg (r.base ≫ ·) (hw' u.1)))))
  have hmτ {e : (t.pushPrestack c₁ E₀).obj} {τ : E.right.algebra ⟶ e.1.right.algebra}
      (h : f ≫ τ = r.base ≫ e.1.hom.map) : m.right.map ≫ τ = e.2.base :=
    (congrArg (· ≫ τ) hf.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) h).trans (hg e.2)))
  obtain ⟨p, ⟨hp, hp'⟩, hpu⟩ := z.2.existsUnique_precomp m (hmτ hfφ)
  let y' : (t.pushes c₁ E₀).Elements := (t.pushes c₁ E₀).elementsMk y.1 (y.2.precomp m)
  have : Algebra.FiniteType k ((t.pushPrestack c₁ E₀).p.obj y') :=
    ‹Algebra.FiniteType k y.1.right.algebra›
  have : _root_.IsReduced ((t.pushPrestack c₁ E₀).p.obj y') :=
    ‹_root_.IsReduced y.1.right.algebra›
  obtain ⟨o, -⟩ := (hx₀.of_isPushout hφ).exists_iso_mvPolynomial
  let o' := CommAlgCat.algEquivOfIso o
  have : Algebra.FiniteType k (MvPolynomial (Fin n₀) q.fst.point.fst.algebra) :=
    .trans (S := q.fst.point.fst.algebra) inferInstance inferInstance
  have : Algebra.FiniteType k ((t.pushPrestack c₁ E₀).p.obj z) := this.equiv o'
  have : _root_.IsReduced ((t.pushPrestack c₁ E₀).p.obj z) :=
    isReduced_of_injective o'.symm o'.symm.injective
  have h₁ {e e' : (t.pushPrestack c₁ E₀).obj} (n : e ⟶ e')
      {τ : E.right.algebra ⟶ (t.pushPrestack c₁ E₀).p.obj e} (h : f ≫ τ = r.base ≫ e.1.hom.map) :
      f ≫ τ ≫ (t.pushPrestack c₁ E₀).p.map n = r.base ≫ e'.1.hom.map :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ n.1.right.map) h).trans
      ((Category.assoc _ _ _).trans (congrArg (r.base ≫ ·) (hw' n.1))))
  have h₂ (e : (t.pushPrestack c₁ E₀).obj)
      (τ : E.right.algebra ⟶ (t.pushPrestack c₁ E₀).p.obj e) (h : f ≫ τ = r.base ≫ e.1.hom.map)
      (h₁ : Algebra.FiniteType k ((t.pushPrestack c₁ E₀).p.obj e))
      (h₂ : _root_.IsReduced ((t.pushPrestack c₁ E₀).p.obj e)) :
      ∃! l : y' ⟶ e, y.2.base ≫ (t.pushPrestack c₁ E₀).p.map l = τ :=
    existsUnique_of_universalPush hy e (hmτ h) h₁ h₂
  have h₃ (e : (t.pushPrestack c₁ E₀).obj)
      (τ : E.right.algebra ⟶ (t.pushPrestack c₁ E₀).p.obj e) (n : z₀ ⟶ e)
      (h : f ≫ τ = r.base ≫ e.1.hom.map) :
      ∃! l : z ⟶ e, (β.map ≫ φ) ≫ (t.pushPrestack c₁ E₀).p.map l = τ ∧ u ≫ l = n := by
    have hw : f ≫ τ = (r.base ≫ z₀.1.hom.map) ≫ (t.pushPrestack c₁ E₀).p.map n :=
      h.trans ((congrArg (r.base ≫ ·) (hw' n.1).symm).trans (Category.assoc _ _ _).symm)
    obtain ⟨l, ⟨hl, hl'⟩, hu⟩ := (t.pushPrestack c₁ E₀).existsUnique_hom_of_fac u
      (hφ'.desc _ _ hw) n (hφ'.inr_desc _ _ hw).symm
    refine ⟨l, ⟨(congrArg (_ ≫ ·) hl).trans (hφ'.inl_desc _ _ hw), hl'⟩, fun l' h => hu l'
      ⟨hφ'.hom_ext (h.1.trans (hφ'.inl_desc _ _ hw).symm) ?_, h.2⟩⟩
    exact ((t.pushPrestack c₁ E₀).p.map_comp u l').symm.trans
      ((congrArg (t.pushPrestack c₁ E₀).p.map h.2).trans (hφ'.inr_desc _ _ hw).symm)
  obtain ⟨l, d, x, hl, hx⟩ := hz₀.exists_isFreeExtension_over
    (C := fun e τ => f ≫ τ = r.base ≫ e.1.hom.map) h₁ (comp_base_of_push r hg' hf y.2) hfφ h₂ h₃
  have hl' : y.2.baseChange l.1 = p := hpu _ ⟨hl, (y.2.baseChange_precomp m l.1).symm.trans l.2⟩
  refine ⟨a, ⟨z.1, p⟩, ⟨l.1, hl'⟩, d, x, w, hw, u.1, hx, hwi, ?_, huw, ?_⟩
  · exact (congrArg (· ≫ w.map) hp).trans ((Category.assoc _ _ _).trans (congrArg (β.map ≫ ·) hφw))
  · rw [hp']
    exact hpw

end SatakeTheory.MainEquivalence
