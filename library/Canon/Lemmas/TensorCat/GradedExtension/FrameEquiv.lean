/-
Extensions with frames of equal associativity isomorphisms are equivalent.
-/
import Canon.Lemmas.CategoryTheory.MonoidalOfTensorator
import Canon.Lemmas.TensorCat.GradedExtension.FrameTensor

/-!
# Equivalence from frames

* `TensorCat.GradedExtension.Frame.UnitComparison`: how a frame sees the identification with `C`.
* `TensorCat.GradedExtension.Frame.isEquivalent`: extensions with frames over the same composites
  that give the same associativity isomorphisms and see `C` alike are equivalent.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

namespace GradedExtension

namespace Frame

variable {M : G → FinBimodCat k C C} {E E' : GradedExtension C G}
  {t : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (M g) (M h) (M m)}

/-- An isomorphism of a functor from `C` into the category of degree one, followed by the frame,
with the identification, carrying given isomorphisms with the composites to the tensorator. -/
structure UnitComparison (K : E.Frame t) (J : C.carrier ⥤ (M 1).carrier)
    (ν : ∀ c d : C.carrier,
      ((t (one_mul 1)).functor.functor.obj (J.obj c)).obj (J.obj d) ≅ J.obj (c ⊗ d)) where
  /-- The isomorphism. -/
  iso : J ⋙ intoTotal (K.map 1) ≅ E.incl
  /-- It carries the composites to the tensor product. -/
  tensor (c d : C.carrier) :
    (intoTotal (K.map 1)).map (ν c d).hom ≫ iso.hom.app (c ⊗ d) =
      ((K.cmp (one_mul 1)).iso (J.obj c) (J.obj d)).hom ≫ (iso.hom.app c ⊗ₘ iso.hom.app d) ≫
        μ E.incl c d

variable [Finite G] {K : E.Frame t} {K' : E'.Frame t} {J : C.carrier ⥤ (M 1).carrier}
  {ν : ∀ c d : C.carrier,
    ((t (one_mul 1)).functor.functor.obj (J.obj c)).obj (J.obj d) ≅ J.obj (c ⊗ d)}

/-- Extensions with frames over the same composites that give the same associativity isomorphisms
and see `C` alike are equivalent. -/
theorem isEquivalent (θ : K.UnitComparison J ν) (θ' : K'.UnitComparison J ν)
    (h : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m) (u : (M g).carrier) (v : (M h).carrier) (r : (M l).carrier),
      (Comparison.assocMap (K'.cmp p) (K'.cmp p') (K'.cmp q) (K'.cmp q') u v r).hom =
        (Comparison.assocMap (K.cmp p) (K.cmp p') (K.cmp q) (K.cmp q') u v r).hom) :
    E.IsEquivalent E' := by
  classical
  have := Fintype.ofFinite G
  have natL : ∀ {x x' : E.total.carrier} (f : x ⟶ x') (y : E.total.carrier),
      (K.functor K').map f ▷ (K.functor K').obj y ≫ K.tensoratorHom K' x' y =
        K.tensoratorHom K' x y ≫ (K.functor K').map (f ▷ y) := fun {x x'} f y => by
    simpa using K.tensoratorHom_naturality K' f (𝟙 y)
  have natR : ∀ (x : E.total.carrier) {y y' : E.total.carrier} (f : y ⟶ y'),
      (K.functor K').obj x ◁ (K.functor K').map f ≫ K.tensoratorHom K' x y' =
        K.tensoratorHom K' x y ≫ (K.functor K').map (x ◁ f) := fun x {y y'} f => by
    simpa using K.tensoratorHom_naturality K' (𝟙 x) f
  let α : E.incl ⋙ K.functor K' ≅ E'.incl :=
    Functor.isoWhiskerRight θ.iso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft J (K.functorIso K' 1) ≪≫ θ'.iso
  have hα : ∀ c d : C.carrier, K.tensoratorHom K' (E.incl.obj c) (E.incl.obj d) ≫
      (K.functor K').map (μ E.incl c d) ≫ α.hom.app (c ⊗ d) =
        (α.hom.app c ⊗ₘ α.hom.app d) ≫ μ E'.incl c d := fun c d => by
    rw [← cancel_epi (((K.functor K').mapIso (θ.iso.app c) ⊗ᵢ
      (K.functor K').mapIso (θ.iso.app d)).hom)]
    simp only [tensorIso_hom, Functor.mapIso_hom, Iso.app_hom]
    erw [reassoc_of% K.tensoratorHom_naturality K' (θ.iso.hom.app c) (θ.iso.hom.app d)]
    erw [K.tensoratorHom_image_assoc K' (one_mul 1) (J.obj c) (J.obj d)]
    have hν : ((K.cmp (one_mul 1)).iso (J.obj c) (J.obj d)).hom ≫
        (θ.iso.hom.app c ⊗ₘ θ.iso.hom.app d) ≫ μ E.incl c d ≫ θ.iso.inv.app (c ⊗ d) =
          (intoTotal (K.map 1)).map (ν c d).hom := by
      rw [← reassoc_of% θ.tensor, Iso.hom_inv_id_app]
      exact Category.comp_id _
    simp only [α, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Iso.symm_hom, Category.id_comp, ← Functor.map_comp_assoc]
    erw [hν, reassoc_of% K.functorIso_naturality K' 1 (ν c d).hom]
    simp only [Iso.inv_hom_id_app_assoc, θ'.tensor, Iso.inv_hom_id_assoc,
      tensorHom_comp_tensorHom_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    simp
  let e : 𝟙_ E'.total.carrier ≅ (K.functor K').obj (𝟙_ E.total.carrier) :=
    Functor.Monoidal.εIso E'.incl ≪≫ (α.app (𝟙_ C.carrier)).symm ≪≫
      (K.functor K').mapIso (Functor.Monoidal.εIso E.incl).symm
  have he : (e.hom ⊗ₘ e.hom) ≫ K.tensoratorHom K' (𝟙_ E.total.carrier) (𝟙_ E.total.carrier) ≫
      (K.functor K').map (λ_ (𝟙_ E.total.carrier)).hom =
        (λ_ (𝟙_ E'.total.carrier)).hom ≫ e.hom := by
    have h₁ : ∀ {A : Type _} [Category.{w} A] [MonoidalCategory A] (I : C.carrier ⥤ A) [I.Monoidal],
        (ε I ⊗ₘ ε I) ≫ μ I (𝟙_ C.carrier) (𝟙_ C.carrier) ≫ I.map (λ_ (𝟙_ C.carrier)).hom =
          (λ_ (𝟙_ A)).hom ≫ ε I := by
      intro A _ _ I _
      rw [MonoidalCategory.tensorHom_def', Category.assoc, ← left_unitality,
        leftUnitor_naturality]
    have h₂ : (Functor.OplaxMonoidal.η E.incl ⊗ₘ Functor.OplaxMonoidal.η E.incl) ≫
        (λ_ (𝟙_ E.total.carrier)).hom = μ E.incl _ _ ≫
          E.incl.map (λ_ (𝟙_ C.carrier)).hom ≫ Functor.OplaxMonoidal.η E.incl := by
      rw [← cancel_epi ((Functor.Monoidal.εIso E.incl ⊗ᵢ Functor.Monoidal.εIso E.incl).hom)]
      simp only [tensorIso_hom, Functor.Monoidal.εIso_hom]
      erw [reassoc_of% h₁ E.incl]
      rw [tensorHom_comp_tensorHom_assoc, Functor.Monoidal.ε_η]
      simp
    simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv,
      Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc]
    rw [reassoc_of% K.tensoratorHom_naturality K' (Functor.OplaxMonoidal.η E.incl)
      (Functor.OplaxMonoidal.η E.incl), ← Functor.map_comp, h₂, Functor.map_comp,
      Functor.map_comp]
    have hX : α.inv.app (𝟙_ C.carrier) ≫ α.hom.app (𝟙_ C.carrier) = 𝟙 _ :=
      Iso.inv_hom_id_app α _
    have n := α.inv.naturality (λ_ (𝟙_ C.carrier)).hom
    have hα' : K.tensoratorHom K' (E.incl.obj (𝟙_ _)) (E.incl.obj (𝟙_ _)) ≫
        (K.functor K').map (μ E.incl (𝟙_ _) (𝟙_ _)) =
          (α.hom.app _ ⊗ₘ α.hom.app _) ≫ μ E'.incl (𝟙_ _) (𝟙_ _) ≫ α.inv.app _ := by
      rw [← cancel_mono (α.hom.app (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)), Category.assoc,
        Category.assoc, Category.assoc, Iso.inv_hom_id_app]
      simpa using hα (𝟙_ _) (𝟙_ _)
    have h₃ : (α.inv.app (𝟙_ C.carrier) ⊗ₘ α.inv.app (𝟙_ C.carrier)) ≫
        (α.hom.app (𝟙_ C.carrier) ⊗ₘ α.hom.app (𝟙_ C.carrier)) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, hX, id_tensorHom_id]
    erw [reassoc_of% hα', reassoc_of% h₃]
    erw [← reassoc_of% n]
    erw [reassoc_of% h₁ E'.incl]
  let iF : (K.functor K').Monoidal :=
    ((K.functor K').coreMonoidalOfTensorator (K.tensorator K') natL natR
      (K.tensorator_associativity K' (ω := fun _ _ _ => 1)
        (fun p q p' q' u v r => by rw [h p q p' q', Units.val_one, one_smul]) fun _ _ _ => rfl)
      e he).toMonoidal
  refine ⟨K.functor K', iF,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    isEquivalence_functor K K', fun g X hX => K.functor_mem K' hX, α, ?_⟩
  constructor
  · change (e.hom ≫ (K.functor K').map (ε E.incl)) ≫ α.hom.app (𝟙_ C.carrier) = ε E'.incl
    simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv,
      Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv, Category.assoc]
    erw [← Functor.map_comp_assoc, Functor.Monoidal.η_ε, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
  · intro c d
    change (K.tensoratorHom K' _ _ ≫ (K.functor K').map (μ E.incl c d)) ≫ α.hom.app (c ⊗ d) = _
    rw [Category.assoc, hα c d]

end Frame

end GradedExtension

end TensorCat

end
