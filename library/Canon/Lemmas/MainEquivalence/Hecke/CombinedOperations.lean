import Canon.Lemmas.InfinityCat.Operators.BraidedFunctor
import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp

/-!
# Combinations of operations to the values of a map

A map of categories of operators carries tensor products to tensor products.  So two operations to
values of the map with disjoint selections combine to one to the value at the tensor product.

## Main definitions and results

* `InfinityCat.Operators.IsCombination`: the combinations.
* `InfinityCat.Operators.IsCombination.comp`, `InfinityCat.Operators.IsCombination.map`: they are
  natural.
* `InfinityCat.Operators.IsCombination.op`, `InfinityCat.Operators.IsCombination.of_comp`:
  composites of maps.
* `InfinityCat.Operators.IsCombination.swap`, `InfinityCat.Operators.IsCombination.assoc`: the
  exchange of the factors and other brackets.
-/

universe w

open CategoryTheory MonoidalCategory

noncomputable section

namespace InfinityCat.Operators

variable {E E' E'' : Type*} [Category* E] [Category* E'] [Category* E''] {P : E ⥤ FinPtd.{w}}
  {P' : E' ⥤ FinPtd.{w}} {P'' : E'' ⥤ FinPtd.{w}}

section

variable (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P') (S : OperatorMap P P')
  {a b : E'} {x x' y y' z : Colours hP}

/-- **The operation `r` is the combination** of `p` and `q`. -/
def IsCombination (p : a ⟶ (S.colour x).1) (q : a ⟶ (S.colour y).1)
    (r : a ⟶ (S.colour (tensorColour hP x y)).1) : Prop :=
  ∃ H, r = combine hP' p q H ≫ (tensorComparison hP hP' S x y).hom.1

variable {hP hP' S} {p : a ⟶ (S.colour x).1} {q : a ⟶ (S.colour y).1} {s : a ⟶ (S.colour z).1}
  {r : a ⟶ (S.colour (tensorColour hP x y)).1} {r' : a ⟶ (S.colour (tensorColour hP y z)).1}

/-- The values of three maps after an operation. -/
theorem comp_map_comp {f : x ⟶ x'} {g : x' ⟶ y} {h : y ⟶ y'} (p : a ⟶ S.functor.obj x.1) :
    ((p ≫ S.functor.map f.1) ≫ S.functor.map g.1) ≫ S.functor.map h.1 =
      p ≫ S.functor.map (f ≫ g ≫ h).1 := by
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) ?_))
  exact ((S.functor.map_comp _ _).trans (congrArg (_ ≫ ·) (S.functor.map_comp _ _))).symm

namespace IsCombination

theorem of_eq (h : IsCombination hP hP' S p q r) {p' : a ⟶ (S.colour x).1}
    {q' : a ⟶ (S.colour y).1} {r' : a ⟶ (S.colour (tensorColour hP x y)).1} (hp : p' = p)
    (hq : q' = q) (hr : r' = r) : IsCombination hP hP' S p' q' r' := by
  subst hp hq hr
  exact h

/-- Combinations are natural in the source. -/
theorem comp (h : IsCombination hP hP' S p q r) (k : b ⟶ a) :
    IsCombination hP hP' S (k ≫ p) (k ≫ q) (k ≫ r) := by
  obtain ⟨H, rfl⟩ := h
  exact ⟨(congrArg₂ Operators.Disjoint (selection_comp (x := S.colour x) k p)
    (selection_comp (x := S.colour y) k q)).mpr (H.comp _), (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (comp_combine hP' k p q H))⟩

/-- Combinations are natural in the two objects. -/
theorem map (h : IsCombination hP hP' S p q r) (u : x ⟶ x') (v : y ⟶ y') :
    IsCombination hP hP' S (p ≫ S.functor.map u.1) (q ≫ S.functor.map v.1)
      (r ≫ S.functor.map (u ⊗ₘ v).1) := by
  obtain ⟨H, rfl⟩ := h
  have e := congrArg Subtype.val (tensorComparison_natural hP hP' S u v)
  have H' : Operators.Disjoint (selection (x := S.colour x') (p ≫ S.functor.map u.1))
      (selection (x := S.colour y') (q ≫ S.functor.map v.1)) :=
    (congrArg₂ Operators.Disjoint (selection_comp_colourHom p ((colourFunctor hP hP' S).map u))
      (selection_comp_colourHom q ((colourFunctor hP hP' S).map v))).mpr H
  refine ⟨H', (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.symm).trans ?_)⟩
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (combine_tensorMap hP' p q H _ _))

/-- The factors of a combination are exchanged. -/
theorem swap (h : IsCombination hP hP' S p q r) :
    IsCombination hP hP' S q p (r ≫ S.functor.map (β_ x y).hom.1) := by
  obtain ⟨H, rfl⟩ := h
  have e := congrArg Subtype.val (tensorComparison_swap hP hP' S x y)
  refine ⟨H.symm, (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ?_)⟩
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (combine_swap hP' p q H))

/-- **Combinations are associative.** -/
theorem assoc (h : IsCombination hP hP' S p q r) (h' : IsCombination hP hP' S q s r')
    {t : a ⟶ (S.colour (tensorColour hP (tensorColour hP x y) z)).1}
    {t' : a ⟶ (S.colour (tensorColour hP x (tensorColour hP y z))).1}
    (ht : IsCombination hP hP' S (x := tensorColour hP x y) r s t)
    (ht' : IsCombination hP hP' S (y := tensorColour hP y z) p r' t') :
    t ≫ S.functor.map (α_ x y z).hom.1 = t' := by
  obtain ⟨H, rfl⟩ := h
  obtain ⟨H', rfl⟩ := h'
  obtain ⟨H₁, rfl⟩ := ht
  obtain ⟨H₂, rfl⟩ := ht'
  have e := congrArg Subtype.val
    (Functor.LaxMonoidal.associativity (F := colourFunctor hP hP' S) x y z)
  have H₃ : Operators.Disjoint (selection (x := tensorColour hP' (S.colour x) (S.colour y))
      (combine hP' p q H)) (selection (x := S.colour z) s) := by
    rwa [selection_comp_colourHom] at H₁
  have H₄ : Operators.Disjoint (selection (x := S.colour x) p)
      (selection (x := tensorColour hP' (S.colour y) (S.colour z)) (combine hP' q s H')) := by
    rwa [selection_comp_colourHom] at H₂
  have h₁ := (combine_tensorMap hP' (combine hP' p q H) s H₃ (tensorComparison hP hP' S x y).hom
    (𝟙 (S.colour z))).trans (combine_congr hP' rfl (Category.comp_id s) _)
  have h₂ := (combine_tensorMap hP' p (combine hP' q s H') H₄ (𝟙 (S.colour x))
    (tensorComparison hP hP' S y z).hom).trans (combine_congr hP' (Category.comp_id p) rfl _)
  refine (congrArg (fun f => (f ≫ _) ≫ _) h₁.symm).trans (Eq.trans ?_ (congrArg (· ≫ _) h₂))
  refine Eq.trans ?_ ((congrArg (combine hP' (combine hP' p q H) s H₃ ≫ ·) e).trans ?_)
  · exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (combine_assocIso hP' p q s H H₃)).trans (Category.assoc _ _ _).symm)

end IsCombination

end

variable {hP : IsOperatorCategory P} {hP' : IsOperatorCategory P'} {hP'' : IsOperatorCategory P''}
  {x y : Colours hP}

namespace IsCombination

section

variable {S : OperatorMap P P'} {a : E'} {p : a ⟶ (S.colour x).1} {q : a ⟶ (S.colour y).1}
  {r : a ⟶ (S.colour (tensorColour hP x y)).1}

/-- Images of combinations are combinations. -/
theorem op (h : IsCombination hP hP' S p q r) (Q : OperatorMap P' P'') :
    IsCombination hP hP'' (S.comp Q) (Q.functor.map p) (Q.functor.map q) (Q.functor.map r) := by
  obtain ⟨H, rfl⟩ := h
  have e := congrArg Subtype.val (tensorComparison_comp hP hP' hP'' S Q x y)
  refine ⟨disjoint_op Q H, Eq.trans ?_ (congrArg (_ ≫ ·) e).symm⟩
  refine (Q.functor.map_comp _ _).trans ((congrArg (· ≫ _)
    (combine_tensorComparison hP' hP'' Q p q H)).symm.trans ?_)
  exact Category.assoc _ _ _

/-- Combinations depend on the map alone. -/
theorem congr (h : IsCombination hP hP' S p q r) {S' : OperatorMap P P'} (e : S = S')
    {h₁ : (S.colour x).1 = (S'.colour x).1} {h₂ : (S.colour y).1 = (S'.colour y).1}
    {h₃ : (S.colour (tensorColour hP x y)).1 = (S'.colour (tensorColour hP x y)).1} :
    IsCombination hP hP' S' (p ≫ eqToHom h₁) (q ≫ eqToHom h₂) (r ≫ eqToHom h₃) := by
  subst e
  simpa using h

end

/-- Combinations for a composite are combinations for the last map. -/
theorem of_comp {F : OperatorMap P P'} {Q : OperatorMap P' P''} {a : E''}
    {p : a ⟶ (Q.colour (F.colour x)).1} {q : a ⟶ (Q.colour (F.colour y)).1}
    {r : a ⟶ (Q.colour (F.colour (tensorColour hP x y))).1}
    (h : IsCombination hP hP'' (F.comp Q) p q r) :
    IsCombination hP' hP'' Q (x := F.colour x) (y := F.colour y) p q
      (r ≫ Q.functor.map (tensorComparison hP hP' F x y).inv.1) := by
  obtain ⟨H, rfl⟩ := h
  have e := congrArg Subtype.val (tensorComparison_comp hP hP' hP'' F Q x y)
  have e' := ((colourFunctor hP' hP'' Q).mapIso (tensorComparison hP hP' F x y)).hom_inv_id
  refine ⟨H, (congrArg (fun f => (_ ≫ f) ≫ _) e).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))⟩
  exact (Category.assoc _ _ _).trans ((congrArg Subtype.val (congrArg
    ((tensorComparison hP' hP'' Q (F.colour x) (F.colour y)).hom ≫ ·) e')).trans
      (Category.comp_id _))

end IsCombination

end InfinityCat.Operators

end
