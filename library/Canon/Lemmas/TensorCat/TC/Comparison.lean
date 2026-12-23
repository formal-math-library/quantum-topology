/-
Presentations of the 3-category of finite tensor categories have the same homotopy categories.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.IsoEquivalent
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.TensorCat.TC.Presentation

/-!
# Comparison of presentations of the 3-category of finite tensor categories

Let `P` and `P'` be presentations of two functors `A` and `A'` as the symmetric monoidal 3-category
of finite tensor categories. In every dimension the homotopy categories of `A` and `A'` are
equivalent, and the equivalences carry the cells with a label in `A` to the cells with the same
label in `A'`.

## Main results

* `TensorCat.LabelComparison.exists_equivalence`: complete fold Segal spaces with the same labels
  for their cells have equivalent homotopy categories.
* `TensorCat.LabelComparison.exists_equivalence_obj`: objects and 1-morphisms, so finite tensor
  categories with the classes of bimodule categories between them.
* `TensorCat.LabelComparison.exists_equivalence_one`: 1-morphisms and 2-morphisms between two
  objects, so bimodule categories with the classes of bimodule functors between them.
* `TensorCat.LabelComparison.exists_equivalence_two`: 2-morphisms and 3-morphisms between two
  1-morphisms, so bimodule functors with the transformations between them.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace TensorCat.LabelComparison

open TCPresentation (IsInvertibleArrow)

section Labels

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{w} (n + 1)}

/-- In the homotopy category the class of a composite arrow is the composite of the classes. -/
theorem homMk_comp_of_isCompositeArrow {x y z : X.Obj} {f : (X.homSpace x y).Obj}
    {g : (X.homSpace y z).Obj} {h : (X.homSpace x z).Obj} (hc : IsCompositeArrow X f g h) :
    hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk h := by
  obtain ⟨t, h₁, h₂, h₃⟩ := hc
  rw [← hoCat.homMk_eq_of_isEquivalentObj h₁, ← hoCat.homMk_eq_of_isEquivalentObj h₂,
    ← hoCat.homMk_eq_of_isEquivalentObj h₃, hoCat.homMk_comp]

/-- Arrows of a complete fold Segal space have one class in the homotopy category exactly when they
are equivalent. -/
theorem homMk_eq_iff_isEquivalentObj (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {f g : (X.homSpace x y).Obj} :
    hoCat.homMk f = hoCat.homMk g ↔ IsEquivalentObj (X.homSpace x y) f g :=
  ⟨fun h => (FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
      (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace hX x y) f g).2
        (FurtherTheory.FusionLoops.HigherCat.π₀_mk_eq_of_homMk_eq hX h),
    hoCat.homMk_eq_of_isEquivalentObj⟩

/-- Let the objects of two complete fold Segal spaces `X` and `Y` have labels in `I`, and the arrows
between labelled objects labels in `H`, every object and every arrow being equivalent to a labelled
one. Suppose that labels give equivalent arrows in `X` exactly when they do so in `Y`, and that the
identities and the composites of labelled arrows have labels which are the same for `X` and `Y`.
Then the homotopy categories are equivalent, by an equivalence that carries the cells with a label
in `X` to those with the same label in `Y`. -/
theorem exists_equivalence (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y)
    {I : Type*} {H : I → I → Type*} (x : I → X.Obj) (y : I → Y.Obj)
    (a : ∀ {i j : I}, H i j → (X.homSpace (x i) (x j)).Obj)
    (b : ∀ {i j : I}, H i j → (Y.homSpace (y i) (y j)).Obj)
    (hx : ∀ p, ∃ i, IsEquivalentObj X (x i) p) (hy : ∀ p, ∃ i, IsEquivalentObj Y (y i) p)
    (ha : ∀ {i j : I} (q : (X.homSpace (x i) (x j)).Obj), ∃ h : H i j, IsEquivalentObj _ (a h) q)
    (hb : ∀ {i j : I} (q : (Y.homSpace (y i) (y j)).Obj), ∃ h : H i j, IsEquivalentObj _ (b h) q)
    (hab : ∀ {i j : I} (h h' : H i j),
      IsEquivalentObj (X.homSpace (x i) (x j)) (a h) (a h') ↔
        IsEquivalentObj (Y.homSpace (y i) (y j)) (b h) (b h'))
    (hid : ∀ i, ∃ e : H i i, IsEquivalentObj (X.homSpace (x i) (x i)) (a e) (X.idHom (x i)) ∧
      IsEquivalentObj (Y.homSpace (y i) (y i)) (b e) (Y.idHom (y i)))
    (hcomp : ∀ {i j l : I} (f : H i j) (g : H j l), ∃ h : H i l,
      IsCompositeArrow X (a f) (a g) (a h) ∧ IsCompositeArrow Y (b f) (b g) (b h)) :
    ∃ (e : hoCat X ≌ hoCat Y) (φ : ∀ i, e.functor.obj (hoCat.mk (x i)) ≅ hoCat.mk (y i)),
      ∀ {i j : I} (h : H i j), e.functor.map (hoCat.homMk (a h)) ≫ (φ j).hom =
        (φ i).hom ≫ hoCat.homMk (b h) := by
  have sX : IsSegalSpace X.zeroSlice :=
    (FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_zeroSlice hX).1
  have sY : IsSegalSpace Y.zeroSlice :=
    (FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_zeroSlice hY).1
  have key {i j : I} {h h' : H i j} (e : hoCat.homMk (a h) = hoCat.homMk (a h')) :
      hoCat.homMk (b h) = hoCat.homMk (b h') :=
    (homMk_eq_iff_isEquivalentObj hY).2 ((hab h h').1 ((homMk_eq_iff_isEquivalentObj hX).1 e))
  have lab {i j : I} (f : hoCat.mk (x i) ⟶ hoCat.mk (x j)) :
      ∃ h : H i j, hoCat.homMk (a h) = f := by
    obtain ⟨q, rfl⟩ := hoCat.exists_homMk_eq sX f
    exact (ha q).imp fun _ => hoCat.homMk_eq_of_isEquivalentObj
  choose s hs using @lab
  let FX := inducedFunctor fun i : I => hoCat.mk (x i)
  have : FX.EssSurj := ⟨fun p => (hx p.as).imp fun _ h => hoCat.nonempty_iso_of_isEquivalentObj h⟩
  have : FX.IsEquivalence := { }
  let T : InducedCategory (hoCat X) (fun i : I => hoCat.mk (x i)) ⥤ hoCat Y :=
    { obj := fun i => hoCat.mk (y i)
      map := fun {i j} f => hoCat.homMk (b (s f.hom))
      map_id := fun i => by
        obtain ⟨e, he, he'⟩ := hid i
        rw [← hoCat.homMk_idHom, ← hoCat.homMk_eq_of_isEquivalentObj he']
        refine key ((hs _).trans ?_)
        rw [hoCat.homMk_eq_of_isEquivalentObj he, hoCat.homMk_idHom]
        rfl
      map_comp := fun {i j l} f g => by
        obtain ⟨h, h₁, h₂⟩ := hcomp (s f.hom) (s g.hom)
        rw [homMk_comp_of_isCompositeArrow h₂]
        refine key ((hs _).trans ?_)
        rw [← homMk_comp_of_isCompositeArrow h₁, hs, hs]
        rfl }
  have hT {i j : I} (h : H i j) :
      T.map (InducedCategory.homMk (hoCat.homMk (a h))) = hoCat.homMk (b h) := key (hs _)
  have : T.Full := ⟨fun {i j} f => by
    obtain ⟨q, rfl⟩ := hoCat.exists_homMk_eq sY f
    obtain ⟨h, hh⟩ := hb q
    exact ⟨InducedCategory.homMk (hoCat.homMk (a h)),
      (hT h).trans (hoCat.homMk_eq_of_isEquivalentObj hh)⟩⟩
  have : T.Faithful := ⟨fun {i j} f g hfg => InducedCategory.hom_ext (by
    rw [← hs f.hom, ← hs g.hom]
    exact (homMk_eq_iff_isEquivalentObj hX).2
      ((hab _ _).2 ((homMk_eq_iff_isEquivalentObj hY).1 hfg)))⟩
  have : T.EssSurj := ⟨fun p => (hy p.as).imp fun _ h => hoCat.nonempty_iso_of_isEquivalentObj h⟩
  have : T.IsEquivalence := { }
  let E := FX.asEquivalence
  refine ⟨E.symm.trans T.asEquivalence, fun i => T.mapIso (E.unitIso.app i).symm,
    fun {i j} h => ?_⟩
  rw [← hT h]
  change T.map (E.inverse.map (E.functor.map (InducedCategory.homMk (hoCat.homMk (a h))))) ≫
    T.map (E.unitInv.app j) = T.map (E.unitInv.app i) ≫ _
  rw [← T.map_comp, ← T.map_comp]
  exact congrArg T.map (E.unitInv.naturality _)

/-- An invertible arrow makes its source and its target equivalent. -/
theorem isEquivalentObj_of_isInvertibleArrow {x y : X.Obj} {f : (X.homSpace x y).Obj}
    (h : IsInvertibleArrow X f) : IsEquivalentObj X x y := by
  obtain ⟨g, ⟨t, h₁, h₂, h₃⟩, t', h₁', h₂', h₃'⟩ := h
  exact ⟨Quot.mk _ f, Quot.mk _ g, ⟨t, Quot.sound h₁, Quot.sound h₂, Quot.sound h₃⟩,
    t', Quot.sound h₁', Quot.sound h₂', Quot.sound h₃'⟩

end Labels

variable {k : Type w} [Field k] [PerfectField k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

section Composites

variable (P : TCPresentation k A)

/-- The 1-morphism of a relative Deligne tensor product of bimodule categories is a composite of
their 1-morphisms. -/
theorem isCompositeArrow_one {B C D : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k B C} {N : FinBimodCat k C D} {Q : FinBimodCat k B D}
    (c : FinBimodCat.Composite M N Q) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one M) (P.one N) (P.one Q) := by
  obtain ⟨t, _, _, _, h, -⟩ := P.composite B C D
  exact ⟨t ⟨M, N, Q, c⟩, isEquivalentObj_of_isInvertibleArrow (h _).1,
    isEquivalentObj_of_isInvertibleArrow (h _).2.1, isEquivalentObj_of_isInvertibleArrow (h _).2.2⟩

/-- The 2-morphism of a composite of bimodule functors is a composite of their 2-morphisms. -/
theorem isCompositeArrow_two {C D : FinTensorCat.{w, w, w + 1} k}
    {M N Q : FinBimodCat k C D} (f : M ⟶ N) (g : N ⟶ Q) :
    IsCompositeArrow (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) (P.two f) (P.two g)
      (P.two (f ≫ g)) := by
  obtain ⟨t, _, _, _, h, -⟩ := P.three_hcomp M N Q
  exact ⟨t (f, g), isEquivalentObj_of_isInvertibleArrow (h _).1,
    isEquivalentObj_of_isInvertibleArrow (h _).2.1, isEquivalentObj_of_isInvertibleArrow (h _).2.2⟩

end Composites

/-- Two presentations of the 3-category of finite tensor categories have equivalent homotopy
categories of objects. The equivalence carries the object of every finite tensor category to the
object of the same category, and the classes of the 1-morphisms of every bimodule category to one
another. -/
theorem exists_equivalence_obj (P : TCPresentation k A) (P' : TCPresentation k A') :
    ∃ (e : hoCat (A.obj (1 : ℕ)) ≌ hoCat (A'.obj (1 : ℕ)))
      (φ : ∀ C, e.functor.obj (hoCat.mk (P.obj C)) ≅ hoCat.mk (P'.obj C)),
      ∀ {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D),
        e.functor.map (hoCat.homMk (P.one M)) ≫ (φ D).hom =
          (φ C).hom ≫ hoCat.homMk (P'.one M) :=
  exists_equivalence P.complete P'.complete P.obj P'.obj P.one P'.one P.obj_essSurj P'.obj_essSurj
    P.one_essSurj P'.one_essSurj (fun _ _ => P.one_equiv_iff.trans P'.one_equiv_iff.symm)
    (fun C => ⟨.regular C, P.one_regular C, P'.one_regular C⟩)
    fun M N => (FinBimodCat.exists_composite M N).imp fun _ ⟨c⟩ =>
      ⟨isCompositeArrow_one P c, isCompositeArrow_one P' c⟩

/-- Two presentations of the 3-category of finite tensor categories have equivalent homotopy
categories of 1-morphisms between the objects of two finite tensor categories. The equivalence
carries the 1-morphism of every bimodule category to the 1-morphism of the same bimodule category,
and the classes of the 2-morphisms of every bimodule functor to one another. -/
theorem exists_equivalence_one (P : TCPresentation k A) (P' : TCPresentation k A')
    (C D : FinTensorCat.{w, w, w + 1} k) :
    ∃ (e : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) ≌
        hoCat (oneHom (A'.obj (1 : ℕ)) (P'.obj C) (P'.obj D)))
      (φ : ∀ M, e.functor.obj (hoCat.mk (P.one M)) ≅ hoCat.mk (P'.one M)),
      ∀ {M N : FinBimodCat k C D} (f : M ⟶ N),
        e.functor.map (hoCat.homMk (P.two f)) ≫ (φ N).hom = (φ M).hom ≫ hoCat.homMk (P'.two f) :=
  exists_equivalence
    (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace P.complete _ _)
    (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace P'.complete _ _)
    P.one P'.one P.two P'.two P.one_essSurj P'.one_essSurj P.two_essSurj P'.two_essSurj
    (fun _ _ => P.two_equiv_iff.trans P'.two_equiv_iff.symm)
    (fun M => ⟨𝟙 M, P.two_id M, P'.two_id M⟩)
    fun f g => ⟨f ≫ g, isCompositeArrow_two P f g, isCompositeArrow_two P' f g⟩

/-- Two presentations of the 3-category of finite tensor categories have equivalent homotopy
categories of 2-morphisms between the 1-morphisms of two bimodule categories. The equivalence
carries the 2-morphism of every bimodule functor to the 2-morphism of the same functor, and the
classes of the 3-morphisms of every bimodule transformation to one another. -/
theorem exists_equivalence_two (P : TCPresentation k A) (P' : TCPresentation k A')
    {C D : FinTensorCat.{w, w, w + 1} k} (M N : FinBimodCat k C D) :
    ∃ (e : hoCat (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) ≌
        hoCat (twoHom (A'.obj (1 : ℕ)) (P'.one M) (P'.one N)))
      (φ : ∀ f, e.functor.obj (hoCat.mk (P.two f)) ≅ hoCat.mk (P'.two f)),
      ∀ {f g : M ⟶ N} (η : f ⟶ g),
        e.functor.map (hoCat.homMk (P.three η)) ≫ (φ g).hom =
          (φ f).hom ≫ hoCat.homMk (P'.three η) :=
  exists_equivalence
    (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace
      (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace P.complete _ _) _ _)
    (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace
      (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace P'.complete _ _) _ _)
    P.two P'.two P.three P'.three P.two_essSurj P'.two_essSurj P.three_surjective
    P'.three_surjective
    (fun η θ => ⟨fun h => congrArg (SSet.π₀.mk <| P'.three ·) (P.three_injective η θ h),
      fun h => congrArg (SSet.π₀.mk <| P.three ·) (P'.three_injective η θ h)⟩)
    (fun f => ⟨𝟙 f, P.three_id f, P'.three_id f⟩)
    fun η θ => ⟨η ≫ θ, P.three_comp η θ, P'.three_comp η θ⟩

end TensorCat.LabelComparison
