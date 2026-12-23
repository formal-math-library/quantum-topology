import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Constant

/-!
# Contexts with invertible morphisms

In a context whose objects are copies of super vector spaces, simple morphisms are invertible.  So
up to weak equivalence there are invertible morphisms between any two objects, and this holds
naturally in the context.

## Main definitions

* `BimoduleContext.isSuper`: the contexts of super vector spaces.
* `BimoduleContext.hasInvertible`: those with an invertible morphism between any two objects.

## Main results

* `BimoduleContext.isWeakEquivalence_hasInvertible`: their classifying spaces are the same.
-/

universe w u

open CategoryTheory Bicategory HigherFusion Limits TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

open ArrowClasses CoherentSections GrayCategories
open LinearGrayCat.Functor (IsWeakEquivalence)

/-- A full subcategory has the classifying space of a smaller one if a functor takes it there and is
joined to the identity by functors that respect both. -/
theorem isWeakEquivalence_nerveMap_ιOfLE {C : Type*} [Category* C] {P Q : ObjectProperty C}
    (h : P ≤ Q) {Z F : C ⥤ C} (p : Z ⟶ 𝟭 C) (q : Z ⟶ F) (hP : ∀ X, P X → P (Z.obj X))
    (hQ : ∀ X, Q X → Q (Z.obj X)) (hF : ∀ X, Q X → P (F.obj X)) :
    HigherCat.IsWeakEquivalence (nerveMap (ObjectProperty.ιOfLE h)) := by
  let F' : Q.FullSubcategory ⥤ P.FullSubcategory := P.lift (Q.ι ⋙ F) fun X => hF _ X.2
  let Z₁ : P.FullSubcategory ⥤ P.FullSubcategory := P.lift (P.ι ⋙ Z) fun X => hP _ X.2
  let Z₂ : Q.FullSubcategory ⥤ Q.FullSubcategory := Q.lift (Q.ι ⋙ Z) fun X => hQ _ X.2
  let p₁ : Z₁ ⟶ 𝟭 _ :=
    { app := fun X => ObjectProperty.homMk (p.app X.1)
      naturality := fun _ _ f => ObjectProperty.hom_ext _ (p.naturality f.1) }
  let q₁ : Z₁ ⟶ ObjectProperty.ιOfLE h ⋙ F' :=
    { app := fun X => ObjectProperty.homMk (q.app X.1)
      naturality := fun _ _ f => ObjectProperty.hom_ext _ (q.naturality f.1) }
  let p₂ : Z₂ ⟶ 𝟭 _ :=
    { app := fun X => ObjectProperty.homMk (p.app X.1)
      naturality := fun _ _ f => ObjectProperty.hom_ext _ (p.naturality f.1) }
  let q₂ : Z₂ ⟶ F' ⋙ ObjectProperty.ιOfLE h :=
    { app := fun X => ObjectProperty.homMk (q.app X.1)
      naturality := fun _ _ f => ObjectProperty.hom_ext _ (q.naturality f.1) }
  exact isWeakEquivalence_nerveMap_of_zigzag _ F' ((Zigzag.of_inv q₁).trans (.of_hom p₁))
    ((Zigzag.of_inv q₂).trans (.of_hom p₂))

section

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {i j : ι}

/-- An object of a linear Gray category is invertible if its products with another one are
equivalent to the units. -/
def IsInvertible (x : D.hom i j) : Prop :=
  ∃ (y : D.hom j i) (ev : D.tensor y x ⟶ D.unit j) (coev : D.unit i ⟶ D.tensor x y),
    Bicategory.IsEquivalence ev ∧ Bicategory.IsEquivalence coev

/-- Strict functors keep invertible objects. -/
theorem IsInvertible.map (Φ : D ⟶ D') {x : D.hom i j} (hx : IsInvertible x) :
    IsInvertible (Φ.obj i j x) := by
  obtain ⟨y, ev, coev, h, h'⟩ := hx
  exact ⟨_, mapEv Φ ev, mapCoev Φ coev,
    (isEquivalence_eqToHom _).comp ((CoherentSections.isEquivalence_map _ h).comp
      (isEquivalence_eqToHom _)),
    (isEquivalence_eqToHom _).comp ((CoherentSections.isEquivalence_map _ h').comp
      (isEquivalence_eqToHom _))⟩

/-- Surjective equivalences reflect invertible objects. -/
theorem exists_isInvertible_of_surjective (Φ : D ⟶ D') (hs : ∀ i j, Function.Surjective (Φ.obj i j))
    (hΦ : ∀ i j x y, ((Φ.fn i j).map x y).IsEquivalence) {x : D'.hom i j} (hx : IsInvertible x) :
    ∃ x : D.hom i j, IsInvertible x := by
  obtain ⟨y, ev, coev, h, h'⟩ := hx
  obtain ⟨x, rfl⟩ := hs _ _ x
  obtain ⟨y, rfl⟩ := hs _ _ y
  obtain ⟨e, he⟩ := exists_isEquivalence_of_map (Φ.fn j j) (hΦ j j) (a := D.tensor y x)
    (b := D.unit j) ((isEquivalence_eqToHom (Φ.obj_tensor y x)).comp
      (h.comp (isEquivalence_eqToHom (Φ.obj_unit j).symm)))
  obtain ⟨c, hc⟩ := exists_isEquivalence_of_map (Φ.fn i i) (hΦ i i) (a := D.unit i)
    (b := D.tensor x y) ((isEquivalence_eqToHom (Φ.obj_unit i)).comp
      (h'.comp (isEquivalence_eqToHom (Φ.obj_tensor x y).symm)))
  exact ⟨x, y, e, c, he, hc⟩

/-- An object is invertible if tensoring with it is an equivalence. -/
theorem isInvertible_of_isEquivalence {x : D.hom i j} (hl : (D.left (l := i) x).IsEquivalence)
    (hr : (D.right (i := j) x).IsEquivalence) : IsInvertible x := by
  obtain ⟨y, e, he⟩ := (isEquivalence_iff.1 hl).2 (D.unit i)
  obtain ⟨y', e', he'⟩ := (isEquivalence_iff.1 hr).2 (D.unit j)
  obtain ⟨c, hc, -⟩ := he.exists_inverse
  obtain ⟨c', hc', -⟩ := he'.exists_inverse
  let f : y ⟶ y' := eqToHom (D.unit_tensor y).symm ≫ ((D.right y).map _ _).obj c' ≫
    eqToHom (D.tensor_assoc y' x y) ≫ ((D.left y').map _ _).obj e ≫ eqToHom (D.tensor_unit y')
  have hf : Bicategory.IsEquivalence f :=
    (isEquivalence_eqToHom _).comp ((CoherentSections.isEquivalence_map _ hc').comp
      ((isEquivalence_eqToHom _).comp ((CoherentSections.isEquivalence_map _ he).comp
        (isEquivalence_eqToHom _))))
  exact ⟨y, ((D.right x).map _ _).obj f ≫ e', c,
    (CoherentSections.isEquivalence_map _ hf).comp he', hc⟩

end

namespace BimoduleContext

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

variable (k n) in
/-- Every context is weakly equivalent to one with simple morphisms between any two objects, by a
natural zigzag of which one part is surjective. -/
theorem exists_simple_functor : ∃ (Z F : BimoduleContext k n ⥤ BimoduleContext k n) (p : Z ⟶ 𝟭 _)
    (_ : Z ⟶ F), (∀ X i j, Function.Surjective ((p.app X).1.functor.obj i j)) ∧
      ∀ X i j, ∃ x : (gray (F.obj X)).hom i j, Simple (𝟙 x) := by
  obtain ⟨S, hS⟩ := exists_isRegular n
  obtain ⟨K, η, -, hη⟩ := exists_multifusion_completion k (SuperVec k).1
  let Z₀ : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1 ⥤ CentralCat k _ _ :=
    entriesFunctor S ⋙ Related.total
  let p₀ : Z₀ ⟶ 𝟭 _ := Functor.whiskerLeft (entriesFunctor S) Related.fst
  let q₀ : Z₀ ⟶ monomial S ⋙ Framed.extend K η ⋙ Framed.corners :=
    Functor.whiskerLeft (entriesFunctor S) Related.snd ≫
      Functor.whiskerRight (Functor.whiskerLeft (monomial S) (Framed.toExtend K η)) Framed.corners
  have hX (X : BimoduleContext k n) := X.isInvertible.isConnectedAt 0
  have hz (X : BimoduleContext k n) i j (x y : (gray X).hom i j) : HasZeroObject (x ⟶ y) := by
    have := (X.isInvertible.isFiniteSemisimple i j x y).1
    exact hasZeroObject_of_hasFiniteBiproducts _
  have hN (X : BimoduleContext k n) i j : Nonempty ((gray X).hom i j) :=
    ⟨(X.isInvertible.exists_not_isZero i j).choose⟩
  have hp (X : BimoduleContext k n) : IsWeakEquivalence (p₀.app X.toCentralCat).functor :=
    isWeakEquivalence_fst_entries hS _ (hz X) (hN X)
  have hq (X : BimoduleContext k n) : IsWeakEquivalence (q₀.app X.toCentralCat).functor := by
    have hd := isDecomposed_extend hS (hX X) hη
    exact (isWeakEquivalence_snd_entries hS _ (hz X)).comp (Framed.isWeakEquivalence_corners_map _
      (hη _ (isPremultifusion_monomial hS (hX X))).1 hd.idempotent (fun _ _ => hd.orthogonal)
        (exists_obj_part_monomial hS))
  have hZ (X : BimoduleContext k n) : (Z₀.obj X.toCentralCat).toGrayCat.HasDuals :=
    hasDuals_entries hS _ (hz X) (hN X) X.isInvertible.hasDuals
  let Z : BimoduleContext k n ⥤ BimoduleContext k n :=
    BimoduleContext.lift (BimoduleContext.forget ⋙ Z₀)
      (fun X => InvertibleContext.of_isWeakEquivalence X.isInvertible (p₀.app _) (hp X) (hZ X))
      fun {X Y} Φ => isWeakEquivalence_of_comp_right (hp Y) (by
        have h : (Z₀.map Φ.1).functor ≫ (p₀.app Y.toCentralCat).functor =
            (p₀.app X.toCentralCat).functor ≫ Φ.1.functor :=
          congrArg (fun Ψ : Z₀.obj X.toCentralCat ⟶ Y.toCentralCat => Ψ.functor)
            (p₀.naturality Φ.1)
        exact h ▸ (hp X).comp Φ.2)
  refine ⟨Z, SplitMultifusion.ofContext hS hη ⋙ SplitMultifusion.context,
    { app := fun X => ⟨p₀.app X.toCentralCat, hp X⟩
      naturality := fun _ _ Φ => Subtype.ext (p₀.naturality Φ.1) },
    { app := fun X => ⟨q₀.app X.toCentralCat, hq X⟩
      naturality := fun _ _ Φ => Subtype.ext (q₀.naturality Φ.1) }, fun X i j x => ?_,
    fun X => ((SplitMultifusion.ofContext hS hη).obj X).isSplit.exists_simple⟩
  obtain ⟨m, hm⟩ := exists_isEntry hS (hN X) x
  exact ⟨⟨x, m, hm⟩, rfl⟩

/-- The contexts all of whose objects are copies of super vector spaces. -/
def isSuper : ObjectProperty (BimoduleContext k n) :=
  fun X => ∀ i, (X.toCentralCat.central.fn i).IsEquivalence

/-- Those with an invertible morphism between any two objects. -/
def hasInvertible : ObjectProperty (BimoduleContext k n) :=
  fun X => isSuper X ∧ ∀ i j, ∃ x : (gray X).hom i j, IsInvertible x

omit [IsAlgClosed k] [CharZero k] in
theorem hasInvertible_le : hasInvertible (k := k) (n := n) ≤ isSuper := fun _ h => h.1

/-- **Up to weak equivalence there are invertible morphisms** between any two objects of a context
of super vector spaces, naturally in the context. -/
theorem isWeakEquivalence_hasInvertible : HigherCat.IsWeakEquivalence
    (nerveMap (ObjectProperty.ιOfLE (hasInvertible_le (k := k) (n := n)))) := by
  obtain ⟨Z, F, p, q, hp, hF⟩ := exists_simple_functor k n
  have hZ (X : BimoduleContext k n) (h : isSuper X) : isSuper (Z.obj X) :=
    fun i => (isEquivalence_central_iff (.of_hom (p.app X)) i).2 (h i)
  refine isWeakEquivalence_nerveMap_ιOfLE _ p q (fun X h => ⟨hZ X h.1, fun i j => ?_⟩) hZ
    fun X h => ?_
  · obtain ⟨x, hx⟩ := h.2 i j
    exact exists_isInvertible_of_surjective _ (hp X) (p.app X).2.isEquivalence hx
  · have h' i := (isEquivalence_central_iff (.of_hom (q.app X)) i).1 (hZ X h i)
    refine ⟨h', fun i j => ?_⟩
    obtain ⟨x, hx⟩ := hF X i j
    exact ⟨x, isInvertible_of_isEquivalence
      ((F.obj X).isEquivalence_left_of_simple x (h' i) (h' j) i).1
      ((F.obj X).isEquivalence_left_of_simple x (h' i) (h' j) j).2⟩

end BimoduleContext

end FurtherProofs.MultifusionClassification
