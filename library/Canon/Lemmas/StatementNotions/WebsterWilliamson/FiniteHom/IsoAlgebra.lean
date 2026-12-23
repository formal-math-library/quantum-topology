import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeMaps
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

/-!
# Free objects with an isomorphism with their image

Let `P` be an equivalence of a category with itself, for example the inverse image under the
Frobenius automorphism. The objects with an isomorphism with their image under `P` form a category.
The functor that forgets this isomorphism has a left adjoint: it takes an object to the sum of the
images under the powers of `P`. If sums of monomorphisms are monomorphisms, then the left adjoint
preserves monomorphisms.

## Main definitions

* `WebsterWilliamson.IsoAlgebra P`: the objects with an isomorphism with their image under `P`.
* `WebsterWilliamson.IsoAlgebra.sum`: a sum of objects, each of which is the image of the next.
* `WebsterWilliamson.IsoAlgebra.free`: the left adjoint of the functor that forgets the isomorphism.
-/

open CategoryTheory Limits

noncomputable section

universe v u

namespace WebsterWilliamson

variable {A : Type u} [Category.{v} A]

/-- The objects with an isomorphism with their image under an endofunctor. -/
def IsoAlgebra (P : A ⥤ A) : Type (max u v) :=
  ObjectProperty.FullSubcategory fun V : Endofunctor.Algebra P ↦ IsIso V.str
  deriving Category

namespace IsoAlgebra

variable {P : A ⥤ A} [P.IsEquivalence] {X : ℤ → A} [HasCoproduct X]
  (s : ∀ {m n : ℤ}, m + 1 = n → (P.obj (X n) ≅ X m))

/-- The isomorphism of a sum with its image. -/
def sumStr : P.obj (∐ X) ⟶ ∐ X :=
  Cofan.IsColimit.desc (isColimitOfHasCoproductOfPreservesColimit P X) fun n ↦
    (s (sub_add_cancel n 1)).hom ≫ Sigma.ι X (n - 1)

theorem map_ι_comp_sumStr {m n : ℤ} (h : m + 1 = n) :
    P.map (Sigma.ι X n) ≫ sumStr s = (s h).hom ≫ Sigma.ι X m := by
  obtain rfl : m = n - 1 := by lia
  exact Cofan.IsColimit.fac (isColimitOfHasCoproductOfPreservesColimit P X) _ n

theorem map_hom_ext {Y : A} {f g : P.obj (∐ X) ⟶ Y}
    (h : ∀ n, P.map (Sigma.ι X n) ≫ f = P.map (Sigma.ι X n) ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit P X) _ _ h

instance : IsIso (sumStr s) := by
  refine ⟨Sigma.desc fun m ↦ (s rfl).inv ≫ P.map (Sigma.ι X (m + 1)),
    map_hom_ext fun n ↦ ?_, Sigma.hom_ext _ _ fun m ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, m + 1 = n := ⟨n - 1, sub_add_cancel n 1⟩
    rw [← Category.assoc, map_ι_comp_sumStr s rfl]
    simp
  · simp [map_ι_comp_sumStr s rfl]

/-- The sum of objects, each of which is isomorphic to the image of the next. -/
def sum : IsoAlgebra P :=
  ⟨⟨∐ X, sumStr s⟩, inferInstanceAs (IsIso (sumStr s))⟩

/-- A map from one summand to an object with an isomorphism with its image, from a map from the next
summand. -/
def previous {L : IsoAlgebra P} {m n : ℤ} (h : m + 1 = n) (g : X n ⟶ L.obj.a) : X m ⟶ L.obj.a :=
  (s h).inv ≫ P.map g ≫ L.obj.str

omit [HasCoproduct X] in
theorem bijective_previous {L : IsoAlgebra P} {m n : ℤ} (h : m + 1 = n) :
    Function.Bijective (previous s (L := L) h) := by
  have : IsIso L.obj.str := L.property
  refine ⟨fun f g hfg ↦ P.map_injective ?_, fun g ↦ ?_⟩
  · exact (cancel_mono L.obj.str).1 ((cancel_epi (s h).inv).1 hfg)
  · obtain ⟨f, hf⟩ := P.map_surjective ((s h).hom ≫ g ≫ inv L.obj.str)
    exact ⟨f, by simp [previous, hf]⟩

theorem previous_ι_comp {L : IsoAlgebra P} {f : ∐ X ⟶ L.obj.a}
    (hf : P.map f ≫ L.obj.str = sumStr s ≫ f) {m n : ℤ} (h : m + 1 = n) :
    previous s h (Sigma.ι X n ≫ f) = Sigma.ι X m ≫ f := by
  rw [previous, P.map_comp, Category.assoc, hf, ← Category.assoc (P.map _),
    map_ι_comp_sumStr s h, Category.assoc, Iso.inv_hom_id_assoc]

/-- The maps from the sum are the maps from one summand. -/
theorem bijective_ι_comp (L : IsoAlgebra P) :
    Function.Bijective fun f : sum s ⟶ L ↦ Sigma.ι X 0 ≫ f.hom.f := by
  refine (Function.bijective_iff_existsUnique _).2 fun g ↦ ?_
  obtain ⟨t, ⟨h₀, ht⟩, h⟩ := existsUnique_family (M := fun n ↦ X n ⟶ L.obj.a) (previous s)
    (bijective_previous s) g
  let f : sum s ⟶ L := ObjectProperty.homMk ⟨Sigma.desc t, map_hom_ext fun n ↦ by
    obtain ⟨m, hm⟩ : ∃ m, m + 1 = n := ⟨n - 1, sub_add_cancel n 1⟩
    change P.map (Sigma.ι X n) ≫ P.map (Sigma.desc t) ≫ L.obj.str =
      P.map (Sigma.ι X n) ≫ sumStr s ≫ Sigma.desc t
    rw [← Category.assoc, ← P.map_comp, ← Category.assoc, map_ι_comp_sumStr s hm, Category.assoc,
      Sigma.ι_desc, Sigma.ι_desc, ← ht hm, previous, Iso.hom_inv_id_assoc]⟩
  have hf (n : ℤ) : Sigma.ι X n ≫ f.hom.f = t n := Sigma.ι_desc _ _
  refine ⟨f, (hf 0).trans h₀, fun f' hf' ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    (Sigma.hom_ext _ _ fun n ↦ ?_))⟩
  exact congr($(h (fun n ↦ Sigma.ι X n ≫ f'.hom.f) ⟨hf', previous_ι_comp s f'.hom.h⟩) n).trans
    (hf n).symm

variable (P) in
/-- The functor that forgets the isomorphism. -/
def forget : IsoAlgebra P ⥤ A :=
  ObjectProperty.ι _ ⋙ Endofunctor.Algebra.forget P

instance : (forget P).Faithful :=
  inferInstanceAs (ObjectProperty.ι _ ⋙ Endofunctor.Algebra.forget P).Faithful

section Free

variable [HasCoproductsOfShape ℤ A] {T : ℤ → A ⥤ A} (z : T 0 ≅ 𝟭 A)
  (s : ∀ {m n : ℤ}, m + 1 = n → (T n ⋙ P ≅ T m))

/-- The maps from the sum of the images of an object under the powers of `P`. -/
def freeEquiv (M : A) (L : IsoAlgebra P) :
    (sum (fun h ↦ (s h).app M) ⟶ L) ≃ (M ⟶ (forget P).obj L) :=
  (Equiv.ofBijective _ (bijective_ι_comp (fun h ↦ (s h).app M) L)).trans (z.app M).homFromEquiv

theorem freeEquiv_comp (M : A) (L L' : IsoAlgebra P) (g : L ⟶ L')
    (f : sum (fun h ↦ (s h).app M) ⟶ L) :
    freeEquiv z s M L' (f ≫ g) = freeEquiv z s M L f ≫ (forget P).map g :=
  (congrArg (z.inv.app M ≫ ·) (Category.assoc ..).symm).trans (Category.assoc ..).symm

/-- The left adjoint of the functor that forgets the isomorphism. -/
def free : A ⥤ IsoAlgebra P :=
  Adjunction.leftAdjointOfEquiv (freeEquiv z s) (freeEquiv_comp z s)

/-- The adjunction between the free objects and the functor that forgets the isomorphism. -/
def freeAdjunction : free z s ⊣ forget P :=
  Adjunction.adjunctionOfEquivLeft _ _

/-- The left adjoint preserves monomorphisms. -/
theorem mono_free_map [(colim : (Discrete ℤ ⥤ A) ⥤ A).PreservesMonomorphisms]
    [∀ n, (T n).PreservesMonomorphisms] {M N : A} (i : M ⟶ N) [Mono i] :
    Mono ((free z s).map i) := by
  let v := Limits.Sigma.map fun n ↦ (T n).map i
  have hι (n : ℤ) : Sigma.ι (fun n ↦ (T n).obj M) n ≫ v =
      (T n).map i ≫ Sigma.ι (fun n ↦ (T n).obj N) n := Sigma.ι_map _ _
  have hv : P.map v ≫ sumStr (fun h ↦ (s h).app N) = sumStr (fun h ↦ (s h).app M) ≫ v :=
    map_hom_ext fun n ↦ by
      obtain ⟨m, hm⟩ : ∃ m, m + 1 = n := ⟨n - 1, sub_add_cancel n 1⟩
      rw [← Category.assoc, ← P.map_comp, hι, P.map_comp, Category.assoc,
        map_ι_comp_sumStr (fun h ↦ (s h).app N) hm, ← Category.assoc (P.map _) (sumStr _),
        map_ι_comp_sumStr (fun h ↦ (s h).app M) hm, Category.assoc, hι]
      exact (s hm).hom.naturality_assoc i _
  let f : (free z s).obj M ⟶ (free z s).obj N := ObjectProperty.homMk ⟨v, hv⟩
  have hf : f = (free z s).map i := (Equiv.eq_symm_apply _).2 <| by
    change z.inv.app M ≫ Sigma.ι (fun n ↦ (T n).obj M) 0 ≫ v =
      i ≫ z.inv.app N ≫ Sigma.ι (fun n ↦ (T n).obj N) 0 ≫ 𝟙 _
    rw [hι, Category.comp_id]
    exact (z.inv.naturality_assoc i _).symm
  rw [← hf]
  let φ : Discrete.functor (fun n ↦ (T n).obj M) ⟶ Discrete.functor fun n ↦ (T n).obj N :=
    Discrete.natTrans fun n ↦ (T n.as).map i
  have : Mono φ :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun n ↦ inferInstanceAs (Mono ((T n.as).map i))
  have : Mono v := colim.map_mono' φ (coproductIsCoproduct _) (coproductIsCoproduct _) v
    fun n ↦ hι n.as
  exact (forget P).mono_of_mono_map this

end Free

end IsoAlgebra

end WebsterWilliamson
