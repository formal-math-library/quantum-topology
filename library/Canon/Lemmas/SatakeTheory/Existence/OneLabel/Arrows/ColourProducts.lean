import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor

/-!
# Maps from a tensor product as operations

Let an object of a category of operators have universal operations to two colours that select
disjoint points.  Then a map from the tensor product of the colours is an operation from the object
that selects the points of both.

## Main definitions and results

* `SatakeTheory.IsColourPair`: the objects.
* `SatakeTheory.IsColourPair.desc`: the map of an operation, with
  `SatakeTheory.IsColourPair.existsUnique_desc_eq`.
* `SatakeTheory.IsColourPair.desc_naturality`, `SatakeTheory.IsColourPair.μ_map_desc`: maps of colours
  and functors.
* `SatakeTheory.IsColourPair.desc_assoc_iff`: products of three factors.
-/

noncomputable section

universe w u v u' v'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators

namespace SatakeTheory

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} {hP : IsOperatorCategory P}
  {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}} (hP' : IsOperatorCategory P')

/-- Universal operations to two colours that select disjoint points. -/
structure IsColourPair {a : E} {x y : Colours hP} (f : a ⟶ x.1) (g : a ⟶ y.1) : Prop where
  disjoint : Operators.Disjoint (selection (x := x) f) (selection (x := y) g)
  isUniversalArrow_fst : IsUniversalArrow P f
  isUniversalArrow_snd : IsUniversalArrow P g

namespace IsColourPair

variable {a a' b c d : E} {x y z x' y' z' t u v : Colours hP} {f : a ⟶ x.1} {g : a ⟶ y.1}
  {f' : a' ⟶ x'.1} {g' : a' ⟶ y'.1}

/-- An operation selects the points of two others. -/
@[reducible]
def IsUnion (f : a ⟶ x.1) (g : a ⟶ y.1) (m : a ⟶ z.1) : Prop :=
  selection (x := z) m = union (selection (x := x) f) (selection (x := y) g)

/-- **The map from the tensor product** of an operation. -/
def desc (h : IsColourPair f g) (m : a ⟶ z.1) (hm : IsUnion f g m) : x ⊗ y ⟶ z :=
  Operators.desc (isUniversalArrow_combine hP h.disjoint h.isUniversalArrow_fst
    h.isUniversalArrow_snd) m ((selection_combine hP _ _ _).trans hm.symm)

/-- The universal operation to the tensor product. -/
@[reducible]
def join (h : IsColourPair f g) : a ⟶ (x ⊗ y).1 := combine hP f g h.disjoint

/-- It is universal. -/
theorem isUniversalArrow_join (h : IsColourPair f g) : IsUniversalArrow P h.join :=
  isUniversalArrow_combine hP h.disjoint h.isUniversalArrow_fst h.isUniversalArrow_snd

/-- The map from the tensor product takes it to the operation. -/
@[reassoc]
theorem join_desc (h : IsColourPair f g) {m : a ⟶ z.1} (hm : IsUnion f g m) :
    h.join ≫ (h.desc m hm).1 = m :=
  fac_desc

/-- Pulled back operations of a pair select disjoint points. -/
theorem disjoint_comp (h : IsColourPair f g) (p : b ⟶ a) :
    Operators.Disjoint (selection (x := x) (p ≫ f)) (selection (x := y) (p ≫ g)) :=
  (congrArg₂ Operators.Disjoint (selection_comp (x := x) p f) (selection_comp (x := y) p g)).mpr
    (h.disjoint.comp (P.map p))

/-- Pulled back universal operations to the tensor product. -/
theorem comp_join (h : IsColourPair f g) (p : b ⟶ a) :
    p ≫ h.join = combine hP (x := x) (y := y) (p ≫ f) (p ≫ g) (h.disjoint_comp p) :=
  comp_combine hP p f g h.disjoint

/-- **Every map from the tensor product** is that of one operation. -/
theorem existsUnique_desc_eq (h : IsColourPair f g) (r : x ⊗ y ⟶ z) :
    ∃! m : a ⟶ z.1, ∃ hm : IsUnion f g m, h.desc m hm = r := by
  have hm : IsUnion f g (h.join ≫ r.1) :=
    (selection_comp_colourHom _ r).trans (selection_combine hP _ _ _)
  refine ⟨_, ⟨hm, colourHom_ext h.isUniversalArrow_join (h.join_desc hm)⟩, ?_⟩
  rintro m' ⟨hm', rfl⟩
  exact (h.join_desc hm').symm

/-- Maps of colours. -/
theorem desc_naturality (h : IsColourPair f g) (h' : IsColourPair f' g') {m : a ⟶ z.1}
    (hm : IsUnion f g m) {m' : a' ⟶ z'.1} (hm' : IsUnion f' g' m') {e : a ⟶ a'} {r : x ⟶ x'}
    {s : y ⟶ y'} {q : z ⟶ z'} (h₁ : e ≫ f' = f ≫ r.1) (h₂ : e ≫ g' = g ≫ s.1)
    (h₃ : e ≫ m' = m ≫ q.1) : (r ⊗ₘ s) ≫ h'.desc m' hm' = h.desc m hm ≫ q := by
  refine colourHom_ext h.isUniversalArrow_join ?_
  have h₄ : h.join ≫ (r ⊗ₘ s).1 = e ≫ h'.join :=
    (combine_tensorMap hP f g h.disjoint r s).trans
      ((combine_congr hP h₁.symm h₂.symm _).trans (comp_combine hP e f' g' h'.disjoint).symm)
  calc
    h.join ≫ (r ⊗ₘ s).1 ≫ (h'.desc m' hm').1 = e ≫ h'.join ≫ (h'.desc m' hm').1 := by
      rw [reassoc_of% h₄]
    _ = h.join ≫ (h.desc m hm).1 ≫ q.1 := by rw [join_desc, h₃, join_desc_assoc]

variable {hP'} (R : OperatorMap P P')

/-- The image of a pair. -/
theorem map (h : IsColourPair f g) : IsColourPair (hP := hP') (x := R.colour x) (y := R.colour y)
    (R.functor.map f) (R.functor.map g) :=
  ⟨disjoint_op R h.disjoint, R.preservesUniversal _ h.isUniversalArrow_fst,
    R.preservesUniversal _ h.isUniversalArrow_snd⟩

/-- The image of an operation that selects the points of two others. -/
theorem IsUnion.map {m : a ⟶ z.1} (hm : IsUnion f g m) : IsUnion (hP := hP') (x := R.colour x)
    (y := R.colour y) (z := R.colour z) (R.functor.map f) (R.functor.map g) (R.functor.map m) :=
  ((selection_op (x := z) R m).trans ((congrArg (_ ≫ ·) hm).trans (comp_union _ _ _))).trans
    (congrArg₂ union (selection_op (x := x) R f) (selection_op (x := y) R g)).symm

/-- **Functors.** -/
theorem μ_map_desc (h : IsColourPair f g) {m : a ⟶ z.1} (hm : IsUnion f g m) :
    Functor.LaxMonoidal.μ (colourFunctor hP hP' R) x y ≫
        (colourFunctor hP hP' R).map (h.desc m hm) =
      (h.map R).desc (R.functor.map m) (hm.map R) := by
  refine colourHom_ext (h.map R).isUniversalArrow_join ?_
  refine Eq.trans ?_ ((h.map R).join_desc (hm.map R)).symm
  refine (combine_tensorComparison_assoc hP hP' R f g h.disjoint _).trans ?_
  exact (R.functor.map_comp _ _).symm.trans (congrArg R.functor.map (h.join_desc hm))

/-- **Products of three factors.** -/
theorem desc_assoc_iff {f₁ : a ⟶ x.1} {g₁ : a ⟶ y.1} (h₁ : IsColourPair f₁ g₁) {m₁ : a ⟶ u.1}
    (hm₁ : IsUnion f₁ g₁ m₁) {f₂ : b ⟶ y.1} {g₂ : b ⟶ z.1} (h₂ : IsColourPair f₂ g₂) {m₂ : b ⟶ v.1}
    (hm₂ : IsUnion f₂ g₂ m₂) {f₃ : c ⟶ u.1} {g₃ : c ⟶ z.1} (h₃ : IsColourPair f₃ g₃)
    {m₃ : c ⟶ t.1} (hm₃ : IsUnion f₃ g₃ m₃) {f₄ : d ⟶ x.1} {g₄ : d ⟶ v.1} (h₄ : IsColourPair f₄ g₄)
    {m₄ : d ⟶ t.1} (hm₄ : IsUnion f₄ g₄ m₄) {T : E} {p : T ⟶ a} {q : T ⟶ b} {l : T ⟶ c} {r : T ⟶ d}
    (hp : IsUniversalArrow P p) (hq : IsUniversalArrow P q) (hpq : p ≫ g₁ = q ≫ f₂)
    (hT : Operators.Disjoint (selection (x := x) (p ≫ f₁)) (selection (x := z) (q ≫ g₂)))
    (hl : l ≫ f₃ = p ≫ m₁) (hl' : l ≫ g₃ = q ≫ g₂) (hr : r ≫ f₄ = p ≫ f₁) (hr' : r ≫ g₄ = q ≫ m₂) :
    h₁.desc m₁ hm₁ ▷ z ≫ h₃.desc m₃ hm₃ = (α_ x y z).hom ≫ x ◁ h₂.desc m₂ hm₂ ≫ h₄.desc m₄ hm₄ ↔
      l ≫ m₃ = r ≫ m₄ := by
  have d₃ : Operators.Disjoint (selection (combine hP (x := x) (y := y) (p ≫ f₁) (p ≫ g₁)
      (h₁.disjoint_comp p))) (selection (x := z) (q ≫ g₂)) :=
    (congrArg (Operators.Disjoint · _) (selection_combine hP _ _ _)).mpr (disjoint_union_left.2
      ⟨hT, (congrArg (fun i => Operators.Disjoint (selection (x := y) i) _) hpq).mpr
        (h₂.disjoint_comp q)⟩)
  let j := combine hP (combine hP (p ≫ f₁) (p ≫ g₁) (h₁.disjoint_comp p)) (q ≫ g₂) d₃
  have hj : IsUniversalArrow P j := isUniversalArrow_combine hP _ (isUniversalArrow_combine hP _
    (hp.comp h₁.isUniversalArrow_fst) (hp.comp h₁.isUniversalArrow_snd))
      (hq.comp h₂.isUniversalArrow_snd)
  have e₁ : j ≫ (h₁.desc m₁ hm₁ ▷ z ≫ h₃.desc m₃ hm₃).1 = l ≫ m₃ := by
    have e : j ≫ (h₁.desc m₁ hm₁ ▷ z).1 = l ≫ h₃.join := by
      refine (combine_tensorMap hP _ _ d₃ (h₁.desc m₁ hm₁) (𝟙 z)).trans
        ((combine_congr hP ?_ ?_ _).trans (h₃.comp_join l).symm)
      · rw [← h₁.comp_join, Category.assoc, join_desc, hl]
      · exact (Category.comp_id _).trans hl'.symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
    rw [Category.assoc, join_desc]
  have e₂ : j ≫ ((α_ x y z).hom ≫ x ◁ h₂.desc m₂ hm₂ ≫ h₄.desc m₄ hm₄).1 = r ≫ m₄ := by
    have e : (j ≫ (α_ x y z).hom.1) ≫ (x ◁ h₂.desc m₂ hm₂).1 = r ≫ h₄.join := by
      refine (congrArg (· ≫ _) (combine_assocIso hP _ _ _ _ d₃)).trans
        ((combine_tensorMap hP _ _ _ (𝟙 x) (h₂.desc m₂ hm₂)).trans
          ((combine_congr hP ?_ ?_ _).trans (h₄.comp_join r).symm))
      · exact (Category.comp_id _).trans hr.symm
      · refine (congrArg (· ≫ _)
          ((combine_congr hP hpq rfl _).trans (h₂.comp_join q).symm)).trans ?_
        rw [Category.assoc, join_desc, hr']
    have e' : j ≫ ((α_ x y z).hom ≫ x ◁ h₂.desc m₂ hm₂ ≫ h₄.desc m₄ hm₄).1 =
        ((j ≫ (α_ x y z).hom.1) ≫ (x ◁ h₂.desc m₂ hm₂).1) ≫ (h₄.desc m₄ hm₄).1 := by
      rw [Category.assoc, Category.assoc]
      rfl
    rw [e', e, Category.assoc, join_desc]
  rw [← e₁, ← e₂]
  exact ⟨fun h => congrArg (fun t => j ≫ t.1) h, fun h => colourHom_ext hj h⟩

end IsColourPair

end SatakeTheory

end
