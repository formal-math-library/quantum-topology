import Canon.Lemmas.PrTensor.Proofs.StrictModel.DiscreteFibrancy
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringSpace

/-!
# Lifting isomorphisms in simplicial categories

The isomorphisms in the levels of a simplicial category form a simplicial set over that of its
objects. If this map lifts against monomorphisms, the spaces of chains are discretely fibrant.

## Main results

* `BraidedDualizability.BrTensModel.isDiscretelyFibrant_columnSpace`
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Universe

/-- A horn of dimension at least two in the nerve of a groupoid has exactly one filler. -/
theorem existsUnique_nerve_filler (A : Type w) [Groupoid.{w} A] (n : ℕ) (i : Fin (n + 3))
    (f : (Λ[n + 2, i] : SSet.{w}) ⟶ nerve A) :
    ∃! y : Δ[n + 2] ⟶ nerve A, Λ[n + 2, i].ι ≫ y = f := by
  have := HigherCat.kanComplex_nerve_of_groupoid A
  obtain ⟨y, hy⟩ := SSet.KanComplex.hornFilling f
  refine ⟨y, hy.symm, fun y' h ↦ SSet.yonedaEquiv.injective
    (HigherCat.chain_ext_of_faces i fun j hj ↦ ?_)⟩
  have key : SSet.stdSimplex.δ j ≫ y' = SSet.stdSimplex.δ j ≫ y := by
    rw [← SSet.horn.ι_ι i j hj, Category.assoc, Category.assoc, ← hy, h]
  have := congrArg SSet.yonedaEquiv key
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at this
  exact this

/-- The isomorphisms of a category, with their ends. -/
def isoArrows : Cat.{w, w} ⥤ Type w where
  obj A := Σ x y : A, x ≅ y
  map F := ↾fun a ↦ ⟨F.toFunctor.obj a.1, F.toFunctor.obj a.2.1, F.toFunctor.mapIso a.2.2⟩

/-- The source of an isomorphism. -/
def isoSource : isoArrows.{w} ⟶ Cat.objects where
  app _ := ↾fun a ↦ a.1

/-- The nerve of the groupoid of isomorphisms of a category. -/
def coreSpace : Cat.{w, w} ⥤ SSet.{w} where
  obj A := nerve (Core A)
  map F := nerveMap F.toFunctor.core

/-- The categories of chains of a fixed length. -/
def chainCat : Cat.{w, w} × SimplexCategoryᵒᵖ ⥤ Cat.{w, w} where
  obj p := Cat.of (ComposableArrows p.1 p.2.unop.len)
  map f := (chainsFunctor f.1 f.2.unop).toCatHom

/-- The edge of the nerve given by an isomorphism, from its source. -/
def edgeOfIso : isoArrows.{w} ⟶ coreSpace ⋙ (evaluation _ _).obj (op ⦋1⦌) where
  app A := ↾fun a ↦ ComposableArrows.mk₁ (X₀ := (⟨a.1⟩ : Core A)) (X₁ := ⟨a.2.1⟩) ⟨a.2.2⟩
  naturality A B F := by
    ext a
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- The vertex of the nerve given by an object. -/
def vertexOfObject : Cat.objects.{w, w} ⟶ coreSpace ⋙ (evaluation _ _).obj (op ⦋0⦌) where
  app A := ↾fun x ↦ ComposableArrows.mk₀ (⟨x⟩ : Core A)
  naturality A B F := by
    ext x
    exact ComposableArrows.ext₀ rfl

/-- Every edge of the nerve is one of an isomorphism, in one way. -/
theorem bijective_edgeOfIso (A : Cat.{w, w}) : Function.Bijective (edgeOfIso.app A) := by
  refine ⟨fun a b h ↦ ?_, fun (a : ComposableArrows (Core A) 1) ↦
    ⟨⟨(a.obj 0).of, (a.obj 1).of, (a.map' 0 1).iso⟩, ?_⟩⟩
  · exact congrArg (fun a : ComposableArrows (Core A) 1 ↦
      (⟨(a.obj 0).of, (a.obj 1).of, (a.map' 0 1).iso⟩ : isoArrows.obj A)) h
  · exact ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- Every vertex of the nerve is one of an object, in one way. -/
theorem bijective_vertexOfObject (A : Cat.{w, w}) : Function.Bijective (vertexOfObject.app A) :=
  ⟨fun _ _ h ↦ congrArg (fun a : ComposableArrows (Core A) 0 ↦ (a.obj 0).of) h,
    fun (a : ComposableArrows (Core A) 0) ↦ ⟨(a.obj 0).of, ComposableArrows.ext₀ rfl⟩⟩

/-- Both ends of the edges of the nerve are the sources of isomorphisms. -/
theorem exists_edgeOfIso_end (i : Fin 2) :
    ∃ τ : isoArrows.{w} ⟶ coreSpace ⋙ (evaluation _ _).obj (op ⦋1⦌),
      (∀ A, Function.Bijective (τ.app A)) ∧
        τ ≫ Functor.whiskerLeft coreSpace ((evaluation _ _).map (SimplexCategory.δ (n := 0) i).op) =
          isoSource ≫ vertexOfObject := by
  obtain rfl | rfl : i = 1 ∨ i = 0 := by fin_cases i <;> simp
  · refine ⟨edgeOfIso, bijective_edgeOfIso, ?_⟩
    ext A a
    exact ComposableArrows.ext₀ rfl
  · let inverse : isoArrows.{w} ⟶ isoArrows := { app := fun A ↦ ↾fun a ↦ ⟨a.2.1, a.1, a.2.2.symm⟩ }
    refine ⟨inverse ≫ edgeOfIso, fun A ↦ (bijective_edgeOfIso A).comp
      (Function.Involutive.bijective (f := inverse.app A) fun _ ↦ rfl), ?_⟩
    ext A a
    exact ComposableArrows.ext₀ rfl

/-- If isomorphisms lift, so do both ends of the edges of the nerves. -/
theorem rlp_simplicesOfLevelsMap {C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}}
    (hC : (MorphismProperty.monomorphisms SSet.{w}).rlp (Functor.whiskerLeft C isoSource))
    (i : Fin 2) : (MorphismProperty.monomorphisms SSet.{w}).rlp
      (simplicesOfLevelsMap (C ⋙ coreSpace) (SimplexCategory.δ (n := 0) i)) := by
  obtain ⟨τ, hτ, h⟩ := exists_edgeOfIso_end.{w} i
  have hτ' : ∀ b, IsIso ((Functor.whiskerLeft C τ).app b) := fun b ↦
    (isIso_iff_bijective _).2 (hτ _)
  have hv : ∀ b, IsIso ((Functor.whiskerLeft C vertexOfObject.{w}).app b) := fun b ↦
    (isIso_iff_bijective _).2 (bijective_vertexOfObject _)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft C τ)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft C vertexOfObject.{w})
  refine ((MorphismProperty.monomorphisms SSet.{w}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (asIso (Functor.whiskerLeft C τ))
      (asIso (Functor.whiskerLeft C vertexOfObject.{w})) ?_)).1 hC
  exact congrArg (Functor.whiskerLeft C) h

/-- Isomorphisms of functors with equal sources and equal components are equal. -/
theorem sigma_iso_ext {I A : Type*} [Category* I] [Category* A]
    {a b : Σ x y : I ⥤ A, x ≅ y} (h : a.1 = b.1)
    (h' : ∀ i, (⟨a.1.obj i, a.2.1.obj i, a.2.2.app i⟩ : Σ x y : A, x ≅ y) =
      ⟨b.1.obj i, b.2.1.obj i, b.2.2.app i⟩) : a = b := by
  obtain ⟨x, y, e⟩ := a
  obtain ⟨x', y', e'⟩ := b
  obtain rfl : x = x' := h
  have key : ∀ {z p q : A} (u : z ≅ p) (v : z ≅ q) (h : (⟨p, u⟩ : Σ r, z ≅ r) = ⟨q, v⟩),
      v.hom = u.hom ≫ eqToHom (congrArg Sigma.fst h) := by
    intro z p q u v h
    cases h
    simp
  have hy : ∀ i, y.obj i = y'.obj i := fun i ↦
    congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj (h' i)).2)
  have he : ∀ i, e'.hom.app i = e.hom.app i ≫ eqToHom (hy i) := fun i ↦
    key _ _ (eq_of_heq (Sigma.mk.inj (h' i)).2)
  obtain rfl : y = y' := CategoryTheory.Functor.ext hy fun i j f ↦ by
    rw [← cancel_epi (e.hom.app i), ← e.hom.naturality, ← Category.assoc (e.hom.app i), ← he,
      ← e'.hom.naturality_assoc, he]
    simp
  obtain rfl : e = e' := Iso.ext (NatTrans.ext (funext fun i ↦ by simp [he i]))
  rfl

/-- If isomorphisms lift, so do isomorphisms of chains: their components can be chosen freely. -/
theorem rlp_isoSource_chainCat {C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}}
    (hC : (MorphismProperty.monomorphisms SSet.{w}).rlp (Functor.whiskerLeft C isoSource))
    (c : SimplexCategoryᵒᵖ) : (MorphismProperty.monomorphisms SSet.{w}).rlp
      (Functor.whiskerLeft (C.prod' ((Functor.const SimplexCategoryᵒᵖ).obj c) ⋙ chainCat)
        isoSource) := by
  intro K L ι hι
  refine ⟨fun {e x} sq ↦ ?_⟩
  let D : SimplexCategoryᵒᵖ ⥤ Cat.{w, w} :=
    C.prod' ((Functor.const SimplexCategoryᵒᵖ).obj c) ⋙ chainCat
  let component (j : Fin (c.unop.len + 1)) : D ⋙ isoArrows ⟶ C ⋙ isoArrows :=
    { app := fun b ↦ ↾fun a ↦ ⟨a.1.obj j, a.2.1.obj j, a.2.2.app j⟩ }
  let object (j : Fin (c.unop.len + 1)) : D ⋙ Cat.objects ⟶ C ⋙ Cat.objects :=
    { app := fun b ↦ ↾fun x : ComposableArrows (C.obj b) c.unop.len ↦ x.obj j }
  have sq' (j : Fin (c.unop.len + 1)) :
      CommSq (e ≫ component j) ι (Functor.whiskerLeft C isoSource) (x ≫ object j) :=
    ⟨congrArg (· ≫ object j) sq.w⟩
  have := hC ι hι
  let z (j : Fin (c.unop.len + 1)) := (sq' j).lift
  let chain (b) (l : L.obj b) : ComposableArrows (C.obj b) c.unop.len := x.app b l
  have hz : ∀ b (l : L.obj b) j, ∃ (y : C.obj b) (ε : (chain b l).obj j ≅ y),
      (z j).app b l = ⟨_, y, ε⟩ := fun b l j ↦ by
    have key : ∀ (a : Σ p q : C.obj b, p ≅ q) (p : C.obj b), a.1 = p →
        ∃ (y : C.obj b) (ε : p ≅ y), a = ⟨p, y, ε⟩ := by
      rintro ⟨_, y, ε⟩ _ rfl
      exact ⟨y, ε, rfl⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sq' j).fac_right b) l
    exact key _ _ h
  choose y ε hε using hz
  let w (b) (l : L.obj b) : (D ⋙ isoArrows).obj b :=
    ⟨chain b l, Functor.copyObj _ (y b l) (ε b l), Functor.isoCopyObj _ _ _⟩
  have hw : ∀ b l j, (component j).app b (w b l) = (z j).app b l := fun b l j ↦
    Eq.trans (congrArg (fun u ↦ (⟨_, _, u⟩ : isoArrows.obj (C.obj b))) (Iso.ext rfl))
      (hε b l j).symm
  refine CommSq.HasLift.mk' ⟨{ app := fun b ↦ ↾w b, naturality := fun b b' f ↦ ?_ }, ?_, ?_⟩
  · ext l
    have h : chain b' (L.map f l) = (D ⋙ Cat.objects).map f (chain b l) :=
      NatTrans.naturality_apply x f l
    refine sigma_iso_ext h fun j ↦ (hw b' (L.map f l) j).trans
      ((NatTrans.naturality_apply (z j) f l).trans ?_)
    exact congrArg ((C ⋙ isoArrows).map f) (hw b l j).symm
  · ext b k
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w b) k
    exact sigma_iso_ext h.symm fun j ↦ (hw b (ι.app b k) j).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sq' j).fac_left b) k)
  · rfl

/-- A simplicial category in which isomorphisms lift has discretely fibrant spaces of chains. -/
theorem isDiscretelyFibrant_columnSpace {C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}}
    (hC : (MorphismProperty.monomorphisms SSet.{w}).rlp (Functor.whiskerLeft C isoSource))
    (c : SimplexCategoryᵒᵖ) : (columnSpace C c).IsDiscretelyFibrant :=
  isDiscretelyFibrant_of_uniqueFillers (fun _ n i f ↦ existsUnique_nerve_filler _ n i f)
    fun i ↦ rlp_simplicesOfLevelsMap (rlp_isoSource_chainCat hC c) i

end BraidedDualizability.BrTensModel
