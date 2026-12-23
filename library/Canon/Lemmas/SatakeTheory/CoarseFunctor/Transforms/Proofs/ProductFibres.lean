import Canon.Lemmas.DerivedGeometry.Covectors.Pullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.Covectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductPoints

/-!
# Fibre products of points of a product of prestacks

Two points of a product of prestacks in groupoids have a fibre product if their components do.

## Main results

* `SatakeTheory.Transforms.IsProduct.hasFibreProducts`.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {E X Y : ClassicalPrestack k}
  (s : E.toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- The map of algebras of a morphism of images of points. -/
abbrev sourceMap {e e' : E.obj} (f : s.obj e ⟶ s.obj e') : E.p.obj e ⟶ E.p.obj e' :=
  eqToHom (s.w_obj e).symm ≫ imageMap s f

theorem sourceMap_map {e e' : E.obj} (f : e ⟶ e') : sourceMap s (s.map f) = E.p.map f := by
  simp [sourceMap, imageMap, map_map_eq]

theorem sourceMap_comp_map {e e' e'' : E.obj} (f : s.obj e ⟶ s.obj e') (g : e' ⟶ e'') :
    sourceMap s (f ≫ s.map g) = sourceMap s f ≫ E.p.map g := by
  rw [sourceMap, imageMap_map, ← Category.assoc]

variable {s} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- **Products of prestacks with fibre products of points** have them. -/
theorem IsProduct.hasFibreProducts (h : IsProduct s t) (hX : X.HasFibreProducts)
    (hY : Y.HasFibreProducts) : E.HasFibreProducts := by
  intro a b
  obtain ⟨c, m, n, hc, hc'⟩ := hX (s.obj a) (s.obj b)
  obtain ⟨d, m', n', hd, hd'⟩ := hY (t.obj a) (t.obj b)
  obtain ⟨z, i, j, hz⟩ := h.exists_tensorPoint c d
  let I : Ideal (E.p.obj z) := Ideal.span
    (Set.range (fun r => (sourceMap s (m ≫ i)).hom r - (sourceMap t (m' ≫ j)).hom r) ∪
      Set.range (fun r => (sourceMap s (n ≫ i)).hom r - (sourceMap t (n' ≫ j)).hom r))
  obtain ⟨z₀, p, e, hp⟩ := E.exists_lift_iso z (S := .of k (E.p.obj z ⧸ I))
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))
  have hI (r : E.p.obj z) (hr : r ∈ I) : (E.p.map p).hom r = 0 := by
    rw [hp]
    exact (congrArg e.hom.hom (Ideal.Quotient.eq_zero_iff_mem.2 hr)).trans (map_zero e.hom.hom)
  obtain ⟨f, hf, hf'⟩ := h.exists_hom ((m ≫ i) ≫ s.map p) ((m' ≫ j) ≫ t.map p) (by
    refine (sourceMap_comp_map s (m ≫ i) p).trans (Eq.trans ?_
      (sourceMap_comp_map t (m' ≫ j) p).symm)
    refine CommAlgCat.hom_ext (AlgHom.ext fun r => sub_eq_zero.1 ?_)
    exact (map_sub (E.p.map p).hom _ _).symm.trans
      (hI _ (Ideal.subset_span (Or.inl ⟨r, rfl⟩))))
  obtain ⟨g, hg, hg'⟩ := h.exists_hom ((n ≫ i) ≫ s.map p) ((n' ≫ j) ≫ t.map p) (by
    refine (sourceMap_comp_map s (n ≫ i) p).trans (Eq.trans ?_
      (sourceMap_comp_map t (n' ≫ j) p).symm)
    refine CommAlgCat.hom_ext (AlgHom.ext fun r => sub_eq_zero.1 ?_)
    exact (map_sub (E.p.map p).hom _ _).symm.trans
      (hI _ (Ideal.subset_span (Or.inr ⟨r, rfl⟩))))
  have hps : Function.Surjective (E.p.map p).hom := by
    rw [hp]
    exact (CommAlgCat.algEquivOfIso e).surjective.comp Ideal.Quotient.mk_surjective
  refine ⟨z₀, f, g, fun {y} u v => ?_, fun ha hb => ?_⟩
  · obtain ⟨w₁, ⟨h₁, h₂⟩, hw₁⟩ := hc (s.map u) (s.map v)
    obtain ⟨w₂, ⟨h₃, h₄⟩, hw₂⟩ := hd (t.map u) (t.map v)
    obtain ⟨w, ⟨rfl, rfl⟩, hw⟩ := h.existsUnique_of_tensorPoint hz w₁ w₂
    have hwI : I ≤ RingHom.ker (E.p.map w).hom := by
      refine Ideal.span_le.2 ?_
      have hs {b' : E.obj} {m : s.obj b' ⟶ c} {u : b' ⟶ y} (h₁ : m ≫ i ≫ s.map w = s.map u) :
          sourceMap s (m ≫ i) ≫ E.p.map w = E.p.map u := by
        rw [← sourceMap_comp_map, Category.assoc, h₁, sourceMap_map]
      have ht {b' : E.obj} {m : t.obj b' ⟶ d} {u : b' ⟶ y} (h₁ : m ≫ j ≫ t.map w = t.map u) :
          sourceMap t (m ≫ j) ≫ E.p.map w = E.p.map u := by
        rw [← sourceMap_comp_map, Category.assoc, h₁, sourceMap_map]
      rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · exact (map_sub (E.p.map w).hom _ _).trans (sub_eq_zero.2
          (congrArg (fun f => f.hom r) ((hs h₁).trans (ht h₃).symm)))
      · exact (map_sub (E.p.map w).hom _ _).trans (sub_eq_zero.2
          (congrArg (fun f => f.hom r) ((hs h₂).trans (ht h₄).symm)))
    obtain ⟨w₀, hw₀, hpw⟩ := E.exists_factor p w
      (e.inv ≫ CommAlgCat.ofHom (Ideal.Quotient.liftₐ I (E.p.map w).hom hwI)) (by
        rw [hp, Category.assoc, Iso.hom_inv_id_assoc]
        rfl)
    refine ⟨w₀, ⟨h.hom_ext_of_map_eq ?_ ?_, h.hom_ext_of_map_eq ?_ ?_⟩, fun w' ⟨hu, hv⟩ => ?_⟩
    · rw [s.map_comp, hf, Category.assoc, Category.assoc, ← s.map_comp, hpw, h₁]
    · rw [t.map_comp, hf', Category.assoc, Category.assoc, ← t.map_comp, hpw, h₃]
    · rw [s.map_comp, hg, Category.assoc, Category.assoc, ← s.map_comp, hpw, h₂]
    · rw [t.map_comp, hg', Category.assoc, Category.assoc, ← t.map_comp, hpw, h₄]
    · have hpw' : p ≫ w' = w := hw _
        ⟨hw₁ _ ⟨by rw [s.map_comp, ← Category.assoc, ← Category.assoc, ← hf, ← s.map_comp, hu],
          by rw [s.map_comp, ← Category.assoc, ← Category.assoc, ← hg, ← s.map_comp, hv]⟩,
        hw₂ _ ⟨by rw [t.map_comp, ← Category.assoc, ← Category.assoc, ← hf', ← t.map_comp, hu],
          by rw [t.map_comp, ← Category.assoc, ← Category.assoc, ← hg', ← t.map_comp, hv]⟩⟩
      refine E.hom_ext_of_factor p (CommAlgCat.hom_ext ((AlgHom.cancel_right hps).1 ?_))
        (hpw'.trans hpw.symm)
      rw [← CommAlgCat.hom_comp, ← CommAlgCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp,
        hpw', hpw]
  · have hc'' := hc' (Algebra.FiniteType.equiv ha (algebraIso s a).symm)
      (Algebra.FiniteType.equiv hb (algebraIso s b).symm)
    have hd'' := hd' (Algebra.FiniteType.equiv ha (algebraIso t a).symm)
      (Algebra.FiniteType.equiv hb (algebraIso t b).symm)
    have : Algebra.FiniteType k (Y.p.obj d ⊗[k] X.p.obj c) :=
      hd''.trans (Algebra.FiniteType.baseChange (Y.p.obj d))
    exact (this.of_surjective _ hz.2).of_surjective _ hps

end SatakeTheory.Transforms

end
