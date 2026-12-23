import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses

/-!
# The dimension of products

Let a prestack in groupoids be the product of two others, the first of which is affine of finite
type.  A point of the second one of finite type under the image of a point of the product is under
that of a point of finite type, of bounded dimension over the first, and under the given one.

## Main results

* `SatakeTheory.exists_point_of_product`: products;
* `SatakeTheory.exists_slicePoint_of_product`: slices that are products.
-/

universe u

open CategoryTheory DerivedGeometry TensorProduct Opposite
open DerivedGeometry.ClassicalPrestack (FiberProductPoint prodLift)
open LanglandsTheory.BunPicard (exists_prod_point prod_iso_hom_eq)
open LanglandsSpectral (sliceBase sliceMap sliceTotal)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {P Q Y : ClassicalPrestack k}

/-- **Products with a scheme of finite type have fibres of bounded dimension.** -/
theorem exists_point_of_product {S : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {T : P.toBasedCategory ⥤ᵇ Y.toBasedCategory} (h : IsPointEquivalence (prodLift S T)) {q : Q.obj}
    [Algebra.FiniteType k (Q.p.obj q)] (hq : ∀ y, Nonempty (q ⟶ y)) :
    ∃ r : ℕ, ∀ (b : Y.obj) (w : P.obj), IsDomain (Y.p.obj b) → Algebra.FiniteType k (Y.p.obj b) →
      Nonempty (b ⟶ T.obj w) → ∃ w' : P.obj, Algebra.FiniteType k (P.p.obj w') ∧
        ringKrullDim (P.p.obj w') ≤ ringKrullDim (Y.p.obj b) + r ∧ Nonempty (w' ⟶ w) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ringKrullDim (Q.p.obj q) ≤ r := by
    rcases subsingleton_or_nontrivial (Q.p.obj q) with h | h
    · exact ⟨0, by rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le⟩
    · obtain ⟨d, hd⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := Q.p.obj q)
      exact ⟨d, hd.le⟩
  refine ⟨r, fun b w _ _ ⟨β⟩ => ?_⟩
  obtain ⟨ν⟩ := hq (S.obj w)
  let f : Q.p.obj q ⟶ P.p.obj w := Q.p.map ν ≫ eqToHom (S.w_obj w)
  let g : Y.p.obj b ⟶ P.p.obj w := Y.p.map β ≫ eqToHom (T.w_obj w)
  let R : CommAlgCat.{u} k := CommAlgCat.of k (Q.p.obj q ⊗[k] Y.p.obj b)
  let i : Q.p.obj q ⟶ R := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let j : Y.p.obj b ⟶ R := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  have hc (a : Q.p.obj q) (c : Y.p.obj b) : Commute (f.hom a) (g.hom c) := Commute.all _ _
  let l : R ⟶ P.p.obj w := CommAlgCat.ofHom (Algebra.TensorProduct.lift f.hom g.hom hc)
  have hil : i ≫ l = Q.p.map ν ≫ eqToHom (S.w_obj w) :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeLeft f.hom g.hom hc)
  have hjl : j ≫ l = Y.p.map β ≫ eqToHom (T.w_obj w) :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeRight f.hom g.hom hc)
  obtain ⟨q', m, hm⟩ := Q.exists_lift q i
  obtain ⟨b', n, hn⟩ := Y.exists_lift b j
  have eq := IsHomLift.codomain_eq Q.p i m
  have eb := IsHomLift.codomain_eq Y.p j n
  obtain ⟨x, rfl, rfl⟩ : ∃ x : FiberProductPoint Q.toFinal Y.toFinal, x.fst = q' ∧ x.snd = b' :=
    exists_prod_point q' b' (eb.trans eq.symm)
  obtain ⟨w', φ, hφ⟩ := h.reachesPoints x
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := Q.existsUnique_factor m ν
    (eqToHom eq ≫ l ≫ eqToHom (S.w_obj w).symm) (by
      rw [IsHomLift.fac' Q.p i m]
      simp [reassoc_of% hil])
  obtain ⟨ψ, ⟨hψ, -⟩, -⟩ := Y.existsUnique_factor n β
    (eqToHom eb ≫ l ≫ eqToHom (T.w_obj w).symm) (by
      rw [IsHomLift.fac' Y.p j n]
      simp [reassoc_of% hjl])
  let θ : x ⟶ (prodLift S T).obj w :=
    { fst := χ
      snd := ψ
      w := by
        change Q.p.map χ ≫ _ = _ ≫ Y.p.map ψ
        have hx : x.iso.hom = eqToHom (eq.trans eb.symm) := prod_iso_hom_eq x
        have hw : ((prodLift S T).obj w).iso.hom =
          eqToHom ((S.w_obj w).trans (T.w_obj w).symm) := prod_iso_hom_eq _
        refine (congrArg₂ (· ≫ ·) hχ hw).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) hx hψ).symm)
        change (eqToHom eq ≫ l ≫ eqToHom (S.w_obj w).symm) ≫
          eqToHom ((S.w_obj w).trans (T.w_obj w).symm) =
            eqToHom (eq.trans eb.symm) ≫ eqToHom eb ≫ l ≫ eqToHom (T.w_obj w).symm
        simp }
  obtain ⟨μ, -⟩ := (h.bijective_map w' w).2 (φ ≫ θ)
  have e : P.p.obj w' = R := ((prodLift S T).w_obj w').symm.trans
    ((IsHomLift.domain_eq (Q.prod Y).p (𝟙 ((Q.prod Y).p.obj x)) φ).trans eq)
  have hR : Algebra.FiniteType k R := .trans (S := Q.p.obj q) inferInstance inferInstance
  refine ⟨w', e ▸ hR, ?_, ⟨μ⟩⟩
  rw [e]
  rcases subsingleton_or_nontrivial (Q.p.obj q) with h | h
  · have : Subsingleton R := inferInstance
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · refine (LanglandsSatake.ringKrullDim_tensorProduct (k := k) _ _).le.trans ?_
    rw [add_comm]
    gcongr

/-- **Slices that are products** over a chart have fibres of bounded dimension. -/
theorem exists_slicePoint_of_product {W V : ClassicalPrestack k}
    {F : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {s : V.obj} [Algebra.FiniteType k (V.p.obj s)]
    {T : (sliceTotal F s).toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (h : IsPointEquivalence (prodLift (sliceMap F s) T)) :
    ∃ r : ℕ, ∀ (b : Y.obj) (w : (sliceTotal F s).obj), IsDomain (Y.p.obj b) →
      Algebra.FiniteType k (Y.p.obj b) → Nonempty (b ⟶ T.obj w) → ∃ w' : (sliceTotal F s).obj,
        Algebra.FiniteType k ((sliceTotal F s).p.obj w') ∧
          ringKrullDim ((sliceTotal F s).p.obj w') ≤ ringKrullDim (Y.p.obj b) + r ∧
            Nonempty (w' ⟶ w) :=
  have : Algebra.FiniteType k ((sliceBase s).p.obj ⟨s, 𝟙 s⟩) := ‹Algebra.FiniteType k (V.p.obj s)›
  exists_point_of_product h (q := ⟨s, 𝟙 s⟩)
    fun y => ⟨CategoryOfElements.homMk (⟨s, 𝟙 s⟩ : (sliceBase s).obj) y y.2 (Category.id_comp _)⟩

end SatakeTheory

end
