import Canon.DerivedGeometry.CechPrestack.Strict
import Canon.Lemmas.LanglandsTheory.HalfTwist.ClopenElements

/-!
# The dg points of families of elements

Let `F` be a functor of sets on the points of a prestack in groupoids `P`.  The dg points of the
prestack of families of elements of `F` are the tuples of dg points of the prestack of elements with
one image in `P`.

## Main definitions and results

* `SatakeTheory.families F ι`: families of elements, with their members `SatakeTheory.member`.
* `SatakeTheory.tupleMap`: a tuple of maps to fibre powers.
* `SatakeTheory.isIso_tupleMap_member`: the dg points of families.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory (chainOfElement elements_chain_ext)

noncomputable section

namespace SatakeTheory

section Tuples

variable {C : Type*} [Category* C] (F : C ⥤ Type u)

/-- Families of elements. -/
def families (ι : Type) : C ⥤ Type u where
  obj x := ι → F.obj x
  map f := TypeCat.ofHom fun s i => F.map f (s i)
  map_id x := ConcreteCategory.hom_ext _ _ fun s =>
    show (fun i => F.map (𝟙 x) (s i)) = s from funext fun i => Functor.map_id_apply F x (s i)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s =>
    show (fun i => F.map (f ≫ g) (s i)) = fun i => F.map g (F.map f (s i)) from
      funext fun i => Functor.map_comp_apply F f g (s i)

/-- A member of a family of elements. -/
def families.member {ι : Type} (i : ι) : families F ι ⟶ F where
  app _ := TypeCat.ofHom fun s => s i

end Tuples

section TupleMaps

variable {C U K : SSet.{u}} {f : U ⟶ K} {m : SimplexCategory} (t : Fin (m.len + 1) → (C ⟶ U))
  (r : C ⟶ K) (h : ∀ i, t i ≫ f = r)

/-- A tuple of maps with one image. -/
def tupleMap : C ⟶ fibrePowerObj f m where
  app n := ↾fun z => ⟨(r.app n z, fun i => (t i).app n z), fun i =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (h i) n) z⟩
  naturality n l φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
    · exact NatTrans.naturality_apply r φ z
    · exact NatTrans.naturality_apply (t i) φ z

/-- Tuples are pulled back along maps of the base. -/
theorem isIso_tupleMap_of_isPullback {C' U' K' : SSet.{u}} {f' : U' ⟶ K'}
    {t' : Fin (m.len + 1) → (C' ⟶ U')} {r' : C' ⟶ K'} {h' : ∀ i, t' i ≫ f' = r'} {c : C ⟶ C'}
    {d : U ⟶ U'} {e : K ⟶ K'} (hf : IsPullback d f f' e) (hr : IsPullback c r r' e)
    (ht : ∀ i, t i ≫ d = c ≫ t' i) (hi : IsIso (tupleMap t' r' h')) : IsIso (tupleMap t r h) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  all_goals have hb := (isIso_iff_bijective ((tupleMap t' r' h').app n)).1 inferInstance
  · intro z z' hz
    have h₀ : r.app n z = r.app n z' := congrArg (fun p => p.1.1) hz
    have h₁ : ∀ i, (t i).app n z = (t i).app n z' := fun i => congrArg (fun p => p.1.2 i) hz
    refine Types.ext_of_isPullback (hr.map ((evaluation _ _).obj n)) (hb.1 ?_) h₀
    have hr' := fun x => ConcreteCategory.congr_hom (NatTrans.congr_app hr.w n) x
    have ht' := fun i x => ConcreteCategory.congr_hom (NatTrans.congr_app (ht i) n) x
    exact Subtype.ext (Prod.ext ((hr' z).trans ((congrArg _ h₀).trans (hr' z').symm))
      (funext fun i => (ht' i z).symm.trans ((congrArg _ (h₁ i)).trans (ht' i z'))))
  · rintro ⟨⟨σ, u⟩, hu⟩
    have hf' := fun x => ConcreteCategory.congr_hom (NatTrans.congr_app hf.w n) x
    obtain ⟨z', hz'⟩ := hb.2 ⟨(e.app n σ, fun i => d.app n (u i)), fun i =>
      (hf' (u i)).trans (congrArg _ (hu i))⟩
    obtain ⟨z, hz₁, hz₂⟩ := Types.exists_of_isPullback (hr.map ((evaluation _ _).obj n)) z' σ
      (congrArg (fun p : (fibrePowerObj f' m).obj n => p.1.1) hz')
    refine ⟨z, Subtype.ext (Prod.ext hz₂ (funext fun i => ?_))⟩
    refine Types.ext_of_isPullback (hf.map ((evaluation _ _).obj n)) ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ht i) n) z).trans
        ((congrArg _ hz₁).trans (congrArg (fun p : (fibrePowerObj f' m).obj n => p.1.2 i) hz'))
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (h i) n) z).trans
        (hz₂.trans (hu i).symm)

/-- Tuples do not depend on a larger base. -/
theorem isIso_tupleMap_of_mono {L : SSet.{u}} (j : K ⟶ L) [Mono j] {r' : C ⟶ L}
    (h' : ∀ i, t i ≫ f ≫ j = r') (hi : IsIso (tupleMap t r' h')) (hr : r ≫ j = r') :
    IsIso (tupleMap t r h) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  all_goals have hb := (isIso_iff_bijective ((tupleMap t r' h').app n)).1 inferInstance
  all_goals have hr' := fun x => ConcreteCategory.congr_hom (NatTrans.congr_app hr n) x
  · intro z z' hz
    refine hb.1 (Subtype.ext (Prod.ext ?_ (congrArg (fun p => p.1.2) hz)))
    exact (hr' z).symm.trans ((congrArg (fun p => j.app n p.1.1) hz).trans (hr' z'))
  · rintro ⟨⟨σ, u⟩, hu⟩
    obtain ⟨z, hz⟩ := hb.2 ⟨(j.app n σ, u), fun i => congrArg _ (hu i)⟩
    refine ⟨z, Subtype.ext (Prod.ext ?_ (congrArg (fun p => p.1.2) hz))⟩
    exact (mono_iff_injective (j.app n)).1 inferInstance
      ((hr' z).trans (congrArg (fun p => p.1.1) hz))

end TupleMaps

section Elements

variable {C : Type (u + 1)} [Category.{u} C] (F : C ⥤ Type u)

/-- Chains of families of elements are tuples of chains of elements. -/
theorem isIso_tupleMap_families (m : SimplexCategory) :
    IsIso (tupleMap (m := m) (f := nerveMap (CategoryOfElements.π F))
      (fun i => nerveMap (CategoryOfElements.map (families.member F i)))
      (nerveMap (CategoryOfElements.π (families F (Fin (m.len + 1))))) fun _ => rfl) := by
  have hext : ∀ {a b : (families F (Fin (m.len + 1))).Elements}, a.1 = b.1 →
      (∀ i, (CategoryOfElements.map (families.member F i)).obj a =
        (CategoryOfElements.map (families.member F i)).obj b) → a = b := by
    rintro ⟨x, s⟩ ⟨_, s'⟩ rfl h
    exact congrArg (Sigma.mk x) (funext fun i => eq_of_heq (Sigma.mk.inj (h i)).2)
  have hu : ∀ {n : ℕ} (u : ComposableArrows F.Elements n) (τ : ComposableArrows C n)
      (_ : u ⋙ CategoryOfElements.π F = τ) (s : F.obj (τ.obj 0))
      (_ : (⟨_, s⟩ : F.Elements) = u.obj 0),
      chainOfElement τ s = u := by
    rintro n u _ rfl s hs
    obtain rfl : s = (u.obj 0).2 := eq_of_heq (Sigma.ext_iff.1 hs).2
    exact elements_chain_ext rfl fun l => Sigma.ext rfl
      (heq_of_eq (u.map (homOfLE (Fin.zero_le l))).2)
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro (c : ComposableArrows _ _) (c' : ComposableArrows _ _) h
    have h₀ : c ⋙ CategoryOfElements.π _ = c' ⋙ CategoryOfElements.π _ :=
      congrArg (fun p => p.1.1) h
    have h₁ : ∀ i, c ⋙ CategoryOfElements.map (families.member F i) =
        c' ⋙ CategoryOfElements.map (families.member F i) := fun i => congrArg (fun p => p.1.2 i) h
    exact elements_chain_ext h₀ fun l => hext (Functor.congr_obj h₀ l) fun i =>
      Functor.congr_obj (h₁ i) l
  · rintro ⟨⟨τ, u⟩, hτ⟩
    have hs : ∀ {x : C} (a : F.Elements), a.1 = x → ∃ s : F.obj x, (⟨x, s⟩ : F.Elements) = a := by
      rintro _ a rfl
      exact ⟨a.2, rfl⟩
    choose s hs using fun i => hs ((u i : ComposableArrows F.Elements _).obj 0)
      (Functor.congr_obj (hτ i) 0)
    refine ⟨chainOfElement (F := families F (Fin (m.len + 1))) τ s, Subtype.ext (Prod.ext rfl
      (funext fun i => ?_))⟩
    exact (elements_chain_ext rfl fun l => rfl).trans (hu (u i) τ (hτ i) (s i) (hs i))

end Elements

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k} (F : P.obj ⥤ Type u)

/-- A member of a family, as a map of prestacks. -/
def member {ι : Type} (i : ι) :
    (elementsPrestack P (families F ι)).toBasedCategory ⥤ᵇ
      (elementsPrestack P F).toBasedCategory where
  toFunctor := CategoryOfElements.map (families.member F i)
  w := rfl

/-- **The dg points of families of elements** are the tuples of dg points of elements. -/
theorem isIso_tupleMap_member (m : SimplexCategory) :
    IsIso (tupleMap (m := m) (f := Prestack.dgPointsMap (deRhamMap (elementsProj P F)))
      (fun i => Prestack.dgPointsMap (deRhamMap (member F i)))
      (Prestack.dgPointsMap (deRhamMap (elementsProj P (families F (Fin (m.len + 1)))))) fun _ =>
        (Prestack.dgPointsMap_comp _ _).symm) :=
  isIso_tupleMap_of_isPullback _ _ _ (isPullback_dgPointsMap_classicalPoints (elementsProj P F))
    (isPullback_dgPointsMap_classicalPoints (elementsProj P (families F (Fin (m.len + 1)))))
    (fun i => dgPointsMap_classicalPoints (member F i)) (isIso_tupleMap_families F m)

end SatakeTheory
