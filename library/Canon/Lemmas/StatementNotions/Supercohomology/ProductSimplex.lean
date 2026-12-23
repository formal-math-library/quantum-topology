import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MoritaSimplex
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Duals
import Canon.Lemmas.StatementNotions.Supercohomology.ArrowDuals

/-!
# Products of simplices of the Morita 4-category

The relative tensor product of two linear Gray categories that are simplices of the 4-groupoid of
objects of the Morita 4-category, completed by summands of 1-morphisms, is another one.

## Main results

* `FurtherNotions.MugerFibre.isMoritaSimplex_of_condenses`: a criterion for simplices.
* `FurtherProofs.RelativeProduct.isMoritaSimplex_arrowFunctor_relativeProduct`: the product is a
  simplex if its categories of 2-morphisms are finite semisimple.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory Limits HigherFusion LinearTwoCat TensorCat
open FurtherProofs.GrayCategories FurtherProofs.MultifusionClassification

namespace FurtherNotions.MugerFibre

section

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k}

/-- An object is a *condensate* of another when its identity is a retract of a composite through the
other. -/
def Condenses (x y : B) : Prop := ∃ (f : y ⟶ x) (g : x ⟶ y), Nonempty (Retract (𝟙 y) (f ≫ g))

theorem condenses_iff {x y : B} : Condenses x y ↔
    ∃ (f : y ⟶ x) (g : x ⟶ y) (s : 𝟙 y ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 y), s ≫ r = 𝟙 (𝟙 y) :=
  ⟨fun ⟨f, g, ⟨t⟩⟩ => ⟨f, g, t.i, t.r, t.retract⟩, fun ⟨f, g, s, r, h⟩ => ⟨f, g, ⟨⟨s, r, h⟩⟩⟩⟩

/-- Strict 2-functors preserve condensates. -/
theorem Condenses.map {F : B → C} (Φ : LinearTwoFun B C F) {x y : B} (h : Condenses x y) :
    Condenses (F x) (F y) := by
  obtain ⟨f, g, ⟨t⟩⟩ := h
  refine ⟨(Φ.map _ _).obj f, (Φ.map _ _).obj g, ⟨?_⟩⟩
  rw [← Φ.map_id, ← Φ.map_comp]
  exact t.map (Φ.map y y)

theorem Condenses.isCondensate {x y : B} (h : Condenses x y) :
    B.IsCondensate (fun _ : PUnit.{1} => x) y := by
  obtain ⟨f, g, ⟨t⟩⟩ := h
  exact ⟨1, fun _ => PUnit.unit, fun _ => f, fun _ => g, fun _ => t.i, fun _ => t.r, by simp⟩

theorem condenses_of_generates {x : B} (h : B.Generates fun _ : PUnit.{1} => x)
    (hB : ∀ y z : B, Linear.IsFiniteSemisimple k (y ⟶ z)) (y : B) : Condenses x y := by
  have := (hB y x).1
  have := (hB x y).1
  exact condenses_iff.2 (ShortProofs.WeakEquivalence.isCondensate_const_iff.1 (h y))

end

section

variable {k : Type w} [Field k] {ι : Type}

/-- Let the objects of a linear Gray category `D` with equal ends be condensates of the units, and
the units condensates of products with any object.  Then a linear Gray category with finite
semisimple categories, adjoints and duals is a simplex if a strict functor from `D` reaches all its
objects. -/
theorem isMoritaSimplex_of_condenses {D C : LinearGrayCat.{w, u} k ι}
    (Φ : LinearGrayCat.Functor D C) (hΦ : ∀ {i j : ι} (P : C.hom i j), ∃ x, Φ.obj i j x = P)
    (hne : ∀ i j, Nonempty (D.hom i j))
    (hu : ∀ {i : ι} (x : D.hom i i), Condenses (D.unit i) x)
    (hr : ∀ {i j : ι} (x : D.hom i j), ∃ y : D.hom j i, Condenses (D.tensor x y) (D.unit i))
    (hl : ∀ {i j : ι} (x : D.hom i j), ∃ y : D.hom j i, Condenses (D.tensor y x) (D.unit j))
    (hss : ∀ {i j : ι} (P Q : C.hom i j), Linear.IsFiniteSemisimple k (P ⟶ Q))
    (hadj : ∀ {i j : ι} {P Q : C.hom i j} (f : P ⟶ Q), HasAdjoints f) (hC : C.HasDuals) :
    IsMoritaSimplex C := by
  have hm (i : ι) : IsMultifusion k (C.EndUnit i) := isMultifusion_end (hss _ _) fun f => hadj f
  have hc {i : ι} (P : C.hom i i) : Condenses (C.unit i) P := by
    obtain ⟨x, rfl⟩ := hΦ P
    rw [← Φ.obj_unit]
    exact (hu x).map (Φ.fn i i)
  refine ⟨fun i P => (hc P).isCondensate, fun i j => ⟨Φ.obj i j (hne i j).some⟩, hss, hadj, hC,
    fun {i j} P => ?_, fun {i j} P => ?_⟩ <;> obtain ⟨x, rfl⟩ := hΦ P
  · obtain ⟨y, hy⟩ := hl x
    refine WittBimodule.centralLeft_of_condensates (y := Φ.obj j i y) (hm j)
      (condenses_iff.1 (hc _)) (condenses_iff.1 ?_)
    rw [← Φ.obj_unit, ← Φ.obj_tensor]
    exact hy.map (Φ.fn j j)
  · obtain ⟨y, hy⟩ := hr x
    refine WittBimodule.centralLeft_of_condensates (D := reverse C) (i := j) (j := i)
      (x := Φ.obj i j x) (y := Φ.obj j i y) (hm i) (condenses_iff.1 (hc _)) (condenses_iff.1 ?_)
    change Condenses (C.tensor (Φ.obj i j x) (Φ.obj j i y)) (C.unit i)
    rw [← Φ.obj_unit, ← Φ.obj_tensor]
    exact hy.map (Φ.fn i i)

end

section

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} (h : IsMoritaSimplex D)
include h

/-- The endomorphisms of the unit of `i` act faithfully on every 1-morphism from `i`. -/
theorem IsMoritaSimplex.eq_zero_of_actRight {i j : ι} (x : D.hom i j)
    (e : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)) (he : (D.actRight x).map e = 0) : e = 0 := by
  obtain ⟨-, _, -⟩ := h.two_dominant x
  obtain ⟨_, _⟩ := (D.right x).linear (D.unit i) (D.unit i)
  have : (D.actRight x).Additive := inferInstanceAs (_ ⋙ castEnd (D.unit_tensor x)).Additive
  exact (D.centralRight x).map_injective
    (DrinfeldCenter.hom_ext (he.trans ((D.actRight x).map_zero _ _).symm))

/-- The unit is a condensate of a product with any 1-morphism. -/
theorem IsMoritaSimplex.exists_condenses_right {i j : ι} (x : D.hom i j) :
    ∃ y : D.hom j i, Condenses (D.tensor x y) (D.unit i) := by
  obtain ⟨⟨y, hy⟩, -⟩ := h.hasDuals x
  exact ⟨y, condenses_iff.2 (exists_condensation_unit (isMultifusion_end (h.isFiniteSemisimple _ _)
    fun f => h.hasAdjoints f) hy h.hasAdjoints (h.eq_zero_of_actRight x))⟩

/-- The unit is a condensate of a product with any 1-morphism. -/
theorem IsMoritaSimplex.exists_condenses_left {i j : ι} (x : D.hom i j) :
    ∃ y : D.hom j i, Condenses (D.tensor y x) (D.unit j) := by
  obtain ⟨-, y, hy⟩ := h.hasDuals x
  exact ⟨y, condenses_iff.2 (exists_condensation_unit (isMultifusion_end (h.isFiniteSemisimple _ _)
    fun f => h.hasAdjoints f) hy h.hasAdjoints (h.eq_zero_of_actRight y))⟩

end

end FurtherNotions.MugerFibre

namespace FurtherProofs

/-- The linear Gray category of summands of 1-morphisms has no new objects. -/
theorem MultifusionClassification.exists_arrowInclusion_eq {k : Type w} [Field k] {ι : Type}
    {D : LinearGrayCat.{w, u} k ι} {i j : ι} (P : (arrowFunctor.obj D).hom i j) :
    ∃ x, (arrowInclusion.app D).obj i j x = P := by
  obtain ⟨x, hx⟩ := P.2.down.down
  exact ⟨x, (Sigma.ext hx (IsWhole.heq hx _ _)).symm⟩

namespace RelativeProduct

open FurtherNotions.MugerFibre

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type u₁} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E}

/-- Pairs of condensates are condensates. -/
theorem condenses_pair {i j : ι} {P Q : (homCore X D i j).toTwoCat}
    (h₁ : Condenses (Pair.fst P) (Pair.fst Q)) (h₂ : Condenses (Pair.snd P) (Pair.snd Q)) :
    Condenses P Q := by
  obtain ⟨f, g, ⟨s⟩⟩ := h₁
  obtain ⟨f', g', ⟨t⟩⟩ := h₂
  exact ⟨PairHom.mk f f', PairHom.mk g g', ⟨pairRetract s t⟩⟩

/-- The relative tensor product of two simplices, completed by summands of 1-morphisms, is a simplex
if its categories of 2-morphisms are finite semisimple. -/
theorem isMoritaSimplex_arrowFunctor_relativeProduct (hX : IsMoritaSimplex X.toGrayCat)
    (hD : IsMoritaSimplex D.toGrayCat)
    (hss : ∀ {i j : ι} (P Q : (arrowFunctor.obj (relativeProduct X D)).hom i j),
      Linear.IsFiniteSemisimple k (P ⟶ Q)) :
    IsMoritaSimplex (arrowFunctor.obj (relativeProduct X D)) := by
  refine isMoritaSimplex_of_condenses (arrowInclusion.app (relativeProduct X D))
    exists_arrowInclusion_eq (fun i j => ⟨⟨(hX.nonempty i j).some, (hD.nonempty i j).some⟩⟩)
    (fun {i} x => ?_) (fun x => ?_) (fun x => ?_) hss
    (hasAdjoints_arrowFunctor fun _ => hasAdjoints_pair (hX.hasAdjoints _) (hD.hasAdjoints _))
    (hasDuals_arrowFunctor (hasDuals_relativeProduct hX.hasDuals hD.hasDuals))
  · exact condenses_pair
      (condenses_of_generates (hX.generates_unit i) hX.isFiniteSemisimple (Pair.fst x))
      (condenses_of_generates (hD.generates_unit i) hD.isFiniteSemisimple (Pair.snd x))
  · obtain ⟨y, hy⟩ := hX.exists_condenses_right (Pair.fst x)
    obtain ⟨y', hy'⟩ := hD.exists_condenses_right (Pair.snd x)
    exact ⟨⟨y, y'⟩, condenses_pair hy hy'⟩
  · obtain ⟨y, hy⟩ := hX.exists_condenses_left (Pair.fst x)
    obtain ⟨y', hy'⟩ := hD.exists_condenses_left (Pair.snd x)
    exact ⟨⟨y, y'⟩, condenses_pair hy hy'⟩

end RelativeProduct

end FurtherProofs
