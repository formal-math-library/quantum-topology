import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Tensor isomorphisms on sums

Let every object of an additive category be a summand of a sum of given ones.  Additive functors on
this category have as many natural maps as their restrictions to the given objects.  So an additive
functor that is compatible with tensor products of the given objects is compatible with all tensor
products.

## Main results

* `CategoryTheory.Functor.exists_iso_of_sums`: isomorphisms of additive functors.
* `MainEquivalence.exists_tensorator_of_sums`: tensor isomorphisms.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ δ_natural associativity)

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {P : Type u₃} {e : P → C}
  (he : ∀ V : C, ∃ (n : ℕ) (p : Fin n → P) (i : ∀ j, e (p j) ⟶ V) (r : ∀ j, V ⟶ e (p j)),
    ∑ j, r j ≫ i j = 𝟙 V)
  {𝒟 : Type u₂} [Category.{v₂} 𝒟] [Preadditive 𝒟] {F G : C ⥤ 𝒟} [F.Additive] [G.Additive]

include he

/-- Maps from the values of an additive functor at sums. -/
theorem hom_ext_of_sums {V : C} {Y : 𝒟} {u v : F.obj V ⟶ Y}
    (h : ∀ p (i : e p ⟶ V), F.map i ≫ u = F.map i ≫ v) : u = v := by
  obtain ⟨n, p, i, r, hV⟩ := he V
  rw [← Category.id_comp u, ← Category.id_comp v, ← F.map_id, ← hV, F.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [F.map_comp, Category.assoc, h]

/-- Natural maps of additive functors at sums. -/
theorem exists_natTrans_of_sums (n : ∀ p, F.obj (e p) ⟶ G.obj (e p))
    (hn : ∀ {p q : P} (f : e p ⟶ e q), F.map f ≫ n q = n p ≫ G.map f) :
    ∃ a : F ⟶ G, ∀ p, a.app (e p) = n p := by
  choose N p i r h using he
  let a (V : C) : F.obj V ⟶ G.obj V := ∑ j, F.map (r V j) ≫ n (p V j) ≫ G.map (i V j)
  have ha {q : P} {V : C} (f : e q ⟶ V) : F.map f ≫ a V = n q ≫ G.map f := by
    rw [← Category.comp_id f, ← h V]
    simp only [a, Preadditive.comp_sum, G.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Category.assoc f, G.map_comp, ← Category.assoc (n q), ← hn]
    simp [← Preadditive.comp_sum, h V]
  refine ⟨⟨a, fun V W f ↦ hom_ext_of_sums (fun V ↦ ⟨N V, p V, i V, r V, h V⟩) fun q x ↦ ?_⟩,
    fun q ↦ by simpa using ha (𝟙 (e q))⟩
  rw [← F.map_comp_assoc, ha, G.map_comp, ← Category.assoc, ← Category.assoc, ha]

/-- **Isomorphisms of additive functors at sums.** -/
theorem exists_iso_of_sums (n : ∀ p, F.obj (e p) ≅ G.obj (e p))
    (hn : ∀ {p q : P} (f : e p ⟶ e q), F.map f ≫ (n q).hom = (n p).hom ≫ G.map f) :
    ∃ a : F ≅ G, ∀ p, a.hom.app (e p) = (n p).hom := by
  obtain ⟨a, ha⟩ := exists_natTrans_of_sums he (fun p ↦ (n p).hom) hn
  obtain ⟨b, hb⟩ := exists_natTrans_of_sums he (fun p ↦ (n p).inv) fun {p q} f ↦ by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  exact ⟨⟨a, b, NatTrans.ext (funext fun V ↦ hom_ext_of_sums he fun p i ↦ by simp [ha, hb]),
    NatTrans.ext (funext fun V ↦ hom_ext_of_sums he fun p i ↦ by simp [ha, hb])⟩, ha⟩

/-- Maps from products of three values of an additive functor at sums. -/
theorem hom_ext_tensor_of_sums [MonoidalCategory 𝒟] [MonoidalPreadditive 𝒟] {V W Z : C} {Y : 𝒟}
    {u v : (F.obj V ⊗ F.obj W) ⊗ F.obj Z ⟶ Y}
    (h : ∀ p q r (x : e p ⟶ V) (y : e q ⟶ W) (z : e r ⟶ Z),
      ((F.map x ⊗ₘ F.map y) ⊗ₘ F.map z) ≫ u = ((F.map x ⊗ₘ F.map y) ⊗ₘ F.map z) ≫ v) : u = v := by
  refine hom_ext_of_sums (F := F ⋙ tensorRight (F.obj W) ⋙ tensorRight (F.obj Z)) he fun p x ↦
    hom_ext_of_sums (F := F ⋙ tensorLeft (F.obj (e p)) ⋙ tensorRight (F.obj Z)) he fun q y ↦
      hom_ext_of_sums (F := F ⋙ tensorLeft (F.obj (e p) ⊗ F.obj (e q))) he fun r z ↦ ?_
  simpa [tensorHom_def'] using h p q r x y z

end CategoryTheory.Functor

namespace MainEquivalence

/-- **Tensor isomorphisms extend** from the objects of a monoidal functor to all objects that are
sums of these. -/
theorem exists_tensorator_of_sums {𝒜 : Type u₁} [Category.{v₁} 𝒜] [MonoidalCategory 𝒜]
    {C : Type u₂} [Category.{v₂} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    {𝒟 : Type u₃} [Category.{v₃} 𝒟] [Preadditive 𝒟] [MonoidalCategory 𝒟] [MonoidalPreadditive 𝒟]
    (E : 𝒜 ⥤ C) [E.Monoidal] (D : C ⥤ 𝒟) [D.Additive]
    (hE : ∀ V : C, ∃ (n : ℕ) (p : Fin n → 𝒜) (i : ∀ j, E.obj (p j) ⟶ V)
      (r : ∀ j, V ⟶ E.obj (p j)), ∑ j, r j ≫ i j = 𝟙 V)
    (hE' : ∀ {p q : 𝒜} (f : E.obj p ⟶ E.obj q), f = 0 ∨ ∃ g, E.map g = f)
    (m : ∀ p q, D.obj (E.obj p) ⊗ D.obj (E.obj q) ≅ D.obj (E.obj (p ⊗ q)))
    (natural : ∀ {p p' q q' : 𝒜} (f : p ⟶ p') (g : q ⟶ q'),
      (D.map (E.map f) ⊗ₘ D.map (E.map g)) ≫ (m p' q').hom =
        (m p q).hom ≫ D.map (E.map (f ⊗ₘ g)))
    (assoc : ∀ p q r, (m p q).hom ▷ D.obj (E.obj r) ≫ (m (p ⊗ q) r).hom ≫
        D.map (E.map (α_ p q r).hom) =
      (α_ _ _ _).hom ≫ D.obj (E.obj p) ◁ (m q r).hom ≫ (m p (q ⊗ r)).hom) :
    ∃ m' : ∀ V W : C, D.obj V ⊗ D.obj W ≅ D.obj (V ⊗ W),
      (∀ {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W'),
        (D.map f ⊗ₘ D.map g) ≫ (m' V' W').hom = (m' V W).hom ≫ D.map (f ⊗ₘ g)) ∧
      (∀ V W Z : C, (m' V W).hom ▷ D.obj Z ≫ (m' (V ⊗ W) Z).hom ≫ D.map (α_ V W Z).hom =
        (α_ _ _ _).hom ≫ D.obj V ◁ (m' W Z).hom ≫ (m' V (W ⊗ Z)).hom) ∧
      ∀ p q, (m' (E.obj p) (E.obj q)).hom ≫ D.map (μ E p q) = (m p q).hom := by
  let F : C ⥤ C ⥤ 𝒟 := D ⋙ curriedTensor 𝒟 ⋙ (Functor.whiskeringLeft C 𝒟 𝒟).obj D
  let G : C ⥤ C ⥤ 𝒟 := curriedTensor C ⋙ (Functor.whiskeringRight C C 𝒟).obj D
  have : F.Additive := ⟨fun {V W f g} ↦ NatTrans.ext (funext fun Z ↦ by simp [F])⟩
  have : G.Additive := ⟨fun {V W f g} ↦ NatTrans.ext (funext fun Z ↦ by simp [G])⟩
  have (V : C) : (F.obj V).Additive := ⟨fun {W Z f g} ↦ by simp [F]⟩
  have (V : C) : (G.obj V).Additive := ⟨fun {W Z f g} ↦ by simp [G]⟩
  let n (p q : 𝒜) : D.obj (E.obj p) ⊗ D.obj (E.obj q) ≅ D.obj (E.obj p ⊗ E.obj q) :=
    m p q ≪≫ D.mapIso (Functor.Monoidal.μIso E p q).symm
  have hn {p p' q q' : 𝒜} (f : E.obj p ⟶ E.obj p') (g : E.obj q ⟶ E.obj q') :
      (D.map f ⊗ₘ D.map g) ≫ (n p' q').hom = (n p q).hom ≫ D.map (f ⊗ₘ g) := by
    obtain rfl | ⟨f, rfl⟩ := hE' f
    · simp
    obtain rfl | ⟨g, rfl⟩ := hE' g
    · simp
    change _ ≫ (m p' q').hom ≫ D.map (δ E p' q') = ((m p q).hom ≫ D.map (δ E p q)) ≫ _
    rw [← Category.assoc, natural, Category.assoc, Category.assoc, ← D.map_comp, ← D.map_comp,
      δ_natural]
  -- extend in the second variable, then in the first
  have (p : 𝒜) : ∃ a : F.obj (E.obj p) ≅ G.obj (E.obj p), ∀ q,
      a.hom.app (E.obj q) = (n p q).hom :=
    Functor.exists_iso_of_sums (F := F.obj (E.obj p)) (G := G.obj (E.obj p)) hE (n p)
      fun {q q'} g ↦ by simpa [F, G] using hn (𝟙 (E.obj p)) g
  choose a ha using this
  obtain ⟨c, hc⟩ := Functor.exists_iso_of_sums (F := F) (G := G) hE a fun {p p'} f ↦
    NatTrans.ext (funext fun W ↦ Functor.hom_ext_of_sums hE fun q g ↦ by
      have h : D.map f ▷ D.obj (E.obj q) ≫ (n p' q).hom = (n p q).hom ≫ D.map (f ▷ E.obj q) := by
        simpa using hn f (𝟙 (E.obj q))
      rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.naturality_assoc, (a p').hom.naturality,
        (a p).hom.naturality_assoc, ha, ha, NatTrans.naturality]
      exact (reassoc_of% h) (D.map (E.obj p' ◁ g)))
  let m' (V W : C) : D.obj V ⊗ D.obj W ≅ D.obj (V ⊗ W) := (c.app V).app W
  have hm {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
      (D.map f ⊗ₘ D.map g) ≫ (m' V' W').hom = (m' V W).hom ≫ D.map (f ⊗ₘ g) := by
    have h1 : D.obj V' ◁ D.map g ≫ (m' V' W').hom = (m' V' W).hom ≫ D.map (V' ◁ g) :=
      (c.hom.app V').naturality g
    have h2 : D.map f ▷ D.obj W ≫ (m' V' W).hom = (m' V W).hom ≫ D.map (f ▷ W) :=
      congrArg (fun x ↦ x.app W) (c.hom.naturality f)
    rw [tensorHom_def, tensorHom_def, Category.assoc, D.map_comp, h1, reassoc_of% h2]
  have hm' (p q : 𝒜) : (m' (E.obj p) (E.obj q)).hom = (m p q).hom ≫ D.map (δ E p q) :=
    (congrArg (fun x ↦ x.app (E.obj q)) (hc p)).trans (ha p q)
  have h (p q r : 𝒜) : (m' (E.obj p) (E.obj q)).hom ▷ D.obj (E.obj r) ≫
      (m' (E.obj p ⊗ E.obj q) (E.obj r)).hom ≫ D.map (α_ _ _ _).hom =
        (α_ _ _ _).hom ≫ D.obj (E.obj p) ◁ (m' (E.obj q) (E.obj r)).hom ≫
          (m' (E.obj p) (E.obj q ⊗ E.obj r)).hom := by
    have h1 := hm (δ E p q) (𝟙 (E.obj r))
    have h2 := hm (𝟙 (E.obj p)) (δ E q r)
    rw [D.map_id, tensorHom_id, tensorHom_id, hm'] at h1
    rw [D.map_id, id_tensorHom, id_tensorHom, hm'] at h2
    rw [hm', comp_whiskerRight, Category.assoc, reassoc_of% h1, hm', whiskerLeft_comp,
      Category.assoc, h2, Category.assoc, ← reassoc_of% assoc]
    simp only [← D.map_comp, associativity]
  refine ⟨m', hm, fun V W Z ↦ Functor.hom_ext_tensor_of_sums hE fun p q r x y z ↦ ?_, fun p q ↦ ?_⟩
  · have h1 : ((D.map x ⊗ₘ D.map y) ⊗ₘ D.map z) ≫ (m' V W).hom ▷ D.obj Z =
        (m' (E.obj p) (E.obj q)).hom ▷ D.obj (E.obj r) ≫ (D.map (x ⊗ₘ y) ⊗ₘ D.map z) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hm,
        Category.comp_id, Category.id_comp]
    have h2 : (D.map x ⊗ₘ D.map y ⊗ₘ D.map z) ≫ D.obj V ◁ (m' W Z).hom =
        D.obj (E.obj p) ◁ (m' (E.obj q) (E.obj r)).hom ≫ (D.map x ⊗ₘ D.map (y ⊗ₘ z)) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hm,
        Category.comp_id, Category.id_comp]
    rw [reassoc_of% h1, reassoc_of% hm, ← D.map_comp, associator_naturality,
      associator_naturality_assoc, reassoc_of% h2, hm, D.map_comp, reassoc_of% h]
  · rw [hm', Category.assoc, ← D.map_comp, Functor.Monoidal.δ_μ, D.map_id, Category.comp_id]

end MainEquivalence
