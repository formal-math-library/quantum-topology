import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeSmoothness

/-!
# Points of products of prestacks

A morphism of points of a product is a pair of morphisms.  Points of the factors have a product,
over the tensor product of their algebras.

## Main results

* `SatakeTheory.Transforms.IsProduct.exists_hom`: morphisms of points of products.
* `SatakeTheory.Transforms.IsProduct.exists_tensorPoint`: products of points.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct

namespace SatakeTheory.Transforms.IsProduct

variable {k : Type u} [CommRing k] {E X Y : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (h : IsProduct s t)

include h

/-- A product is isomorphic to the chosen one. -/
theorem exists_inverse : ∃ H : (X.prod Y).toBasedCategory ⥤ᵇ E.toBasedCategory,
    H.comp (prodLift s t) = BasedFunctor.id _ ∧ (prodLift s t).comp H = BasedFunctor.id _ := by
  obtain ⟨H, hs, ht⟩ := h.exists_lift (fiberProductFst X.toFinal Y.toFinal)
    (fiberProductSnd X.toFinal Y.toFinal)
  exact ⟨H, (isProduct_prod X Y).hom_ext hs ht, h.hom_ext (congrArg (BasedFunctor.comp _) hs)
    (congrArg (BasedFunctor.comp _) ht)⟩

theorem isEquivalence_prodLift : (prodLift s t).toFunctor.IsEquivalence := by
  obtain ⟨H, h₁, h₂⟩ := h.exists_inverse
  exact .mk' H.toFunctor (eqToIso (congrArg BasedFunctor.toFunctor h₂).symm)
    (eqToIso (congrArg BasedFunctor.toFunctor h₁))

/-- **Morphisms of points of a product** are pairs of morphisms over the same map of algebras. -/
theorem exists_hom {e e' : E.obj} (f : s.obj e ⟶ s.obj e') (g : t.obj e ⟶ t.obj e')
    (hfg : eqToHom (s.w_obj e).symm ≫ imageMap s f = eqToHom (t.w_obj e).symm ≫ imageMap t g) :
    ∃ φ : e ⟶ e', s.map φ = f ∧ t.map φ = g := by
  have := h.isEquivalence_prodLift
  let ψ : (prodLift s t).obj e ⟶ (prodLift s t).obj e' := ⟨f, g, by
    change X.p.map f ≫ eqToHom ((s.w_obj e').trans (t.w_obj e').symm) =
      eqToHom ((s.w_obj e).trans (t.w_obj e).symm) ≫ Y.p.map g
    have h1 := congrArg (fun φ => eqToHom (s.w_obj e) ≫ φ ≫ eqToHom (t.w_obj e').symm) hfg
    simpa [imageMap] using h1⟩
  obtain ⟨φ, hφ⟩ := (prodLift s t).toFunctor.map_surjective ψ
  exact ⟨φ, congrArg FiberProductPoint.Hom.fst hφ, congrArg FiberProductPoint.Hom.snd hφ⟩

theorem hom_ext_of_map_eq {e e' : E.obj} {φ φ' : e ⟶ e'} (hs : s.map φ = s.map φ')
    (ht : t.map φ = t.map φ') : φ = φ' :=
  have := h.isEquivalence_prodLift
  (prodLift s t).toFunctor.map_injective (FiberProductPoint.Hom.ext hs ht)

/-- **Products of points** lie over the tensor product of their algebras. -/
theorem exists_tensorPoint (x : X.obj) (y : Y.obj) :
    ∃ (e : E.obj) (m : x ⟶ s.obj e) (n : y ⟶ t.obj e), Function.Bijective
      (Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap s m).hom) := by
  obtain ⟨x', m, i, hm⟩ := X.exists_lift_iso x (S := .of k (Y.p.obj y ⊗[k] X.p.obj x))
    (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
  obtain ⟨T, rfl, n, hn⟩ := exists_prod_lift (Y := Y) x' (y := y)
    (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ i.hom)
  obtain ⟨H, h₁, -⟩ := h.exists_inverse
  obtain ⟨e, rfl⟩ : ∃ e, (prodLift s t).obj e = T :=
    ⟨H.obj T, Functor.congr_obj (congrArg BasedFunctor.toFunctor h₁) T⟩
  let j : CommAlgCat.of k (Y.p.obj y ⊗[k] X.p.obj x) ≅ E.p.obj e := i ≪≫ eqToIso (s.w_obj e)
  have key : Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap s m).hom =
      (CommAlgCat.algEquivOfIso j).toAlgHom := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · refine (Algebra.TensorProduct.productMap_left _ _).trans ?_
      have h1 : imageMap t n = CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ j.hom := by
        exact ((Category.assoc _ _ _).trans (congrArg (Y.p.map n ≫ ·)
          (eqToHom_trans _ _))).symm.trans ((congrArg (· ≫ eqToHom (s.w_obj e)) hn).trans
            ((congrArg (· ≫ eqToHom (s.w_obj e)) (Category.comp_id _)).trans
              (Category.assoc _ _ _)))
      exact congrArg CommAlgCat.Hom.hom h1
    · refine (Algebra.TensorProduct.productMap_right _ _).trans ?_
      have h1 : imageMap s m = CommAlgCat.ofHom Algebra.TensorProduct.includeRight ≫ j.hom := by
        exact (congrArg (· ≫ eqToHom (s.w_obj e)) hm).trans (Category.assoc _ _ _)
      exact congrArg CommAlgCat.Hom.hom h1
  refine ⟨e, m, n, ?_⟩
  rw [key]
  exact (CommAlgCat.algEquivOfIso j).bijective

/-- Morphisms out of a product of points are pairs of morphisms. -/
theorem existsUnique_of_tensorPoint {x : X.obj} {y : Y.obj} {e : E.obj} {m : x ⟶ s.obj e}
    {n : y ⟶ t.obj e} (he : Function.Bijective
      (Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap s m).hom)) {e' : E.obj}
    (f : x ⟶ s.obj e') (g : y ⟶ t.obj e') :
    ∃! φ : e ⟶ e', m ≫ s.map φ = f ∧ n ≫ t.map φ = g := by
  let a := AlgEquiv.ofBijective _ he
  let ρ : E.p.obj e ⟶ E.p.obj e' := CommAlgCat.ofHom ((Algebra.TensorProduct.productMap
    (imageMap t g).hom (imageMap s f).hom).comp a.symm.toAlgHom)
  have hs : imageMap s m ≫ ρ = imageMap s f := by
    ext z
    refine (congrArg (fun z => Algebra.TensorProduct.productMap (imageMap t g).hom
      (imageMap s f).hom z) (?_ : a.symm ((imageMap s m).hom z) = 1 ⊗ₜ z)).trans ?_
    · exact a.symm_apply_eq.2 (by simp [a])
    · simp
  have ht : imageMap t n ≫ ρ = imageMap t g := by
    ext z
    refine (congrArg (fun z => Algebra.TensorProduct.productMap (imageMap t g).hom
      (imageMap s f).hom z) (?_ : a.symm ((imageMap t n).hom z) = z ⊗ₜ 1)).trans ?_
    · exact a.symm_apply_eq.2 (by simp [a])
    · simp
  obtain ⟨φ₁, hφ₁, hm₁⟩ := X.exists_factor m f
    (eqToHom (s.w_obj e) ≫ ρ ≫ eqToHom (s.w_obj e').symm) (by
      have h1 := congrArg (· ≫ eqToHom (s.w_obj e').symm) hs
      simpa [imageMap] using h1.symm)
  obtain ⟨φ₂, hφ₂, hn₂⟩ := Y.exists_factor n g
    (eqToHom (t.w_obj e) ≫ ρ ≫ eqToHom (t.w_obj e').symm) (by
      have h1 := congrArg (· ≫ eqToHom (t.w_obj e').symm) ht
      simpa [imageMap] using h1.symm)
  obtain ⟨φ, rfl, rfl⟩ := h.exists_hom φ₁ φ₂ (by simp [imageMap, hφ₁, hφ₂])
  refine ⟨φ, ⟨hm₁, hn₂⟩, fun ψ ⟨h₁, h₂⟩ => ?_⟩
  have hψ : E.p.map ψ = E.p.map φ := by
    have hs' : imageMap s m ≫ E.p.map ψ = imageMap s m ≫ E.p.map φ := by
      rw [← imageMap_map, ← imageMap_map, h₁, hm₁]
    have ht' : imageMap t n ≫ E.p.map ψ = imageMap t n ≫ E.p.map φ := by
      rw [← imageMap_map, ← imageMap_map, h₂, hn₂]
    have key : (E.p.map ψ).hom.comp (Algebra.TensorProduct.productMap (imageMap t n).hom
        (imageMap s m).hom) = (E.p.map φ).hom.comp (Algebra.TensorProduct.productMap
          (imageMap t n).hom (imageMap s m).hom) := by
      refine Algebra.TensorProduct.ext' fun y x => ?_
      have e₁ := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hs') x
      have e₂ := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ht') y
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul, map_mul]
      exact congrArg₂ (· * ·) e₂ e₁
    exact CommAlgCat.hom_ext ((AlgHom.cancel_right he.2).1 key)
  exact h.hom_ext_of_map_eq (X.hom_ext_of_factor m (by rw [map_map_eq, map_map_eq, hψ])
    (h₁.trans hm₁.symm)) (Y.hom_ext_of_factor n (by rw [map_map_eq, map_map_eq, hψ])
    (h₂.trans hn₂.symm))

end SatakeTheory.Transforms.IsProduct

end
