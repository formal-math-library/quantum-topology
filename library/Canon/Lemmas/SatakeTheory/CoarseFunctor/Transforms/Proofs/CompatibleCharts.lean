import Canon.Lemmas.DerivedGeometry.Covectors.Deformations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductLifting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals

/-!
# Compatible covectors on smooth charts of modifications

Whether two covectors are compatible under modifications can be seen on a chart of the modifications
that is smooth over a product of charts.

## Main results

* `SatakeTheory.Transforms.IsProduct.hasLiftingOver_of_formallySmooth`: such charts lift relative to
  one of the factors.
* `SatakeTheory.Transforms.isCompatible_of_chart`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- The value of the pullback of a covector on tangent vectors that correspond under a map of the
images. -/
theorem Covector.pullback_toFun_eq (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {v v' x : X.obj}
    (ξ : Covector (F.obj x)) {h : v ⟶ x} {h' : v' ⟶ x} (m : F.obj v ⟶ F.obj v')
    (hm : m ≫ F.map h' = F.map h) {D : tangentVectors (X.p.map h).hom}
    {D' : tangentVectors (X.p.map h').hom}
    (hD : ∀ a, D'.1 ((imageMap F m).hom a) = D.1 (algebraIso F v a)) :
    (ξ.pullback F).toFun h D = (ξ.pullback F).toFun h' D' :=
  congrArg (algebraIso F x) (ξ.toFun_eq m hm fun a => congrArg (algebraIso F x).symm (hD a))

end DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

section Lifting

variable {k : Type u} [CommRing k] {W E Z Y : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {r : W.toBasedCategory ⥤ᵇ E.toBasedCategory}

/-- A chart that is smooth over a product of a point that lifts with another one lifts relative to
the latter. -/
theorem IsProduct.hasLiftingOver_of_formallySmooth (hE : IsProduct s t) {z : Z.obj}
    (hz : Z.HasInfinitesimalLifting z) {y : Y.obj} {w : W.obj} {m : z ⟶ s.obj (r.obj w)}
    {n : y ⟶ t.obj (r.obj w)} (hw : (Algebra.TensorProduct.productMap (imageMap (r.comp t) n).hom
      (imageMap (r.comp s) m).hom).toRingHom.FormallySmooth) : HasLiftingOver t n := by
  obtain ⟨a, m₀, n₀, he⟩ := hE.exists_tensorPoint z y
  obtain ⟨φ, ⟨rfl, rfl⟩, -⟩ := hE.existsUnique_of_tensorPoint he m n
  refine (hE.hasLiftingOver he hz).comp ?_
  let e := AlgEquiv.ofBijective _ he
  have ht : imageMap (r.comp t) (n₀ ≫ t.map φ) = imageMap t n₀ ≫ imageMap r φ :=
    imageMap_comp r t n₀ φ
  have hs : imageMap (r.comp s) (m₀ ≫ s.map φ) = imageMap s m₀ ≫ imageMap r φ :=
    imageMap_comp r s m₀ φ
  have h1 : (Algebra.TensorProduct.productMap (imageMap (r.comp t) (n₀ ≫ t.map φ)).hom
      (imageMap (r.comp s) (m₀ ≫ s.map φ)).hom) = (imageMap r φ).hom.comp e.toAlgHom := by
    refine Algebra.TensorProduct.ext' fun b c => ?_
    refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg₂ (· * ·) (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ht) b)
        (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hs) c)).trans ?_)
    simp [e]
  have h2 : (E.p.map φ).hom.toRingHom = ((algebraIso r w).symm.toRingEquiv.toRingHom.comp
      ((imageMap r φ).hom.comp e.toAlgHom).toRingHom).comp e.symm.toRingEquiv.toRingHom := by
    ext a
    have h3 : (algebraIso r w).symm ((imageMap r φ).hom (e (e.symm a))) = (E.p.map φ).hom a := by
      rw [e.apply_symm_apply]
      exact (algebraIso r w).symm_apply_apply _
    exact h3.symm
  rw [h2]
  exact .comp (.of_bijective e.symm.bijective)
    (.comp ((congrArg (fun f => f.toRingHom.FormallySmooth) h1).mp hw)
      (.of_bijective (algebraIso r w).symm.bijective))

end Lifting

variable {k : Type u} [Field k] {W E B Z Y : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {r : W.toBasedCategory ⥤ᵇ E.toBasedCategory} {q : W.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- **Compatible covectors on a chart.** -/
theorem isCompatible_of_chart (hE : IsProduct s t) (hd : IsDetermined q r) {z : Z.obj}
    (hz : Z.HasInfinitesimalLifting z) {y : Y.obj} {w v : W.obj} {m : z ⟶ s.obj (r.obj w)}
    {n : y ⟶ t.obj (r.obj w)} (hw : (Algebra.TensorProduct.productMap (imageMap (r.comp t) n).hom
      (imageMap (r.comp s) m).hom).toRingHom.FormallySmooth) (f : w ⟶ v) {x : Z.obj}
    {ξ : Covector x} {l : x ⟶ s.obj (r.obj v)} {ξ' : Covector (s.obj (r.obj v))}
    (hξ : ξ.IsExtension l ξ') {η : Covector (q.obj v)} (h : ∀ D : tangentVectors (W.p.map f).hom,
      (∀ a, D.1 ((imageMap (r.comp t) n).hom a) = 0) → (η.pullback q).toFun f D =
        (Covector.pullback (x := v) (r.comp s) ξ').toFun f D) :
    IsCompatible (r.comp s) (r.comp t) q ξ l η := by
  refine ⟨ξ', hξ, fun y' g j D hj hD => ?_⟩
  obtain ⟨v', n₀, p, e, hn₀, hen, hep⟩ := exists_deformation g fun _ : PUnit.{u + 1} => D
  obtain ⟨D₀, hD₀⟩ := exists_tangentVector_eq_snd hep PUnit.unit
  have hp : IsThickening (W.p.map p) :=
    ⟨surjective_of_eq_fst hep, fun a b => mul_eq_zero_of_eq_fst hep⟩
  have hD₁ (a) : D₀.1 ((W.p.map n₀).hom a) = D.1 a := by
    rw [hD₀, hen]
    simp
  rw [Covector.toFun_eq _ n₀ hn₀ hD₁, Covector.toFun_eq _ n₀ hn₀ hD₁]
  let j' : t.obj (r.obj v) ⟶ t.obj (r.obj v') := j ≫ (r.comp t).map n₀
  have hj' : j' ≫ t.map (r.map p) = 𝟙 _ := by
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (j ≫ ·) ?_) hj)
    exact ((r.comp t).map_comp n₀ p).symm.trans (congrArg (r.comp t).map hn₀)
  have hDj (a) : D₀.1 ((imageMap (r.comp t) j').hom a) = 0 := by
    have h1 := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom
      (imageMap_map (r.comp t) (w := y') (w' := v') j n₀)) a
    exact (congrArg D₀.1 h1).trans ((hD₁ _).trans (hD a))
  obtain ⟨g₁, hg₁, hg₁'⟩ := hE.hasLiftingOver_of_formallySmooth hz hw (r.map p)
    ((isThickening_map_iff r p).2 hp) (r.map f) (n ≫ t.map (r.map f) ≫ j') (by
      rw [Category.assoc, Category.assoc, hj', Category.comp_id])
  obtain ⟨w₁, φ₁, i, hφ₁⟩ := exists_lift_of_hom r w g₁
  obtain ⟨ψ, hψ, hψ'⟩ := exists_factor_of_map r φ₁ f (i.inv ≫ r.map p) (by
    rw [← hφ₁, Category.assoc, Iso.hom_inv_id_assoc, hg₁])
  obtain ⟨c, hc, hc'⟩ : ∃ c : q.obj w₁ ⟶ q.obj v', c ≫ q.map p = q.map ψ ∧ B.p.map c =
      eqToHom ((q.w_obj w₁).trans (r.w_obj w₁).symm) ≫ E.p.map i.inv ≫
        eqToHom ((r.w_obj v').trans (q.w_obj v').symm) := by
    obtain ⟨J, hJ, hJ'⟩ := hd ψ p i.symm hψ'.symm (by
      rw [← isThickening_map_iff r, hψ', Functor.map_comp]
      exact (isThickening_iso_comp_iff (E.p.mapIso i.symm) _).2 ((isThickening_map_iff r p).2 hp))
    have h1 := J.hom.w
    rw [hJ] at h1
    exact ⟨J.hom.fst, congrArg FiberProductPoint.Hom.fst hJ', ((comp_eqToHom_iff
      ((q.w_obj v').trans (r.w_obj v').symm) _ _).1 h1).trans (Category.assoc _ _ _)⟩
  let θ : W.p.obj w ⟶ W.p.obj v' := eqToHom (r.w_obj w).symm ≫ imageMap r g₁
  have hθ : θ ≫ W.p.map p = W.p.map f := by
    rw [Category.assoc, ← imageMap_map, hg₁, imageMap, map_map_eq]
    simp
  let D' : tangentVectors (W.p.map f).hom := ⟨D₀.1 ∘ₗ θ.hom.toLinearMap,
    DerivedGeometry.comp_mem_tangentVectors _ D₀.2 fun a =>
      AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hθ) a⟩
  have h1 : (η.pullback q).toFun f D' = (η.pullback q).toFun p D₀ := by
    refine Covector.pullback_toFun_eq q η (q.map φ₁ ≫ c) (by
      rw [Category.assoc, hc, ← Functor.map_comp, hψ]) fun a => ?_
    have h3 : imageMap q (q.map φ₁ ≫ c) = eqToHom (q.w_obj w) ≫ θ := by
      have h4 : g₁ = r.map φ₁ ≫ i.inv := (Iso.comp_inv_eq i).2 hφ₁.symm |>.symm
      simp [imageMap, θ, hc', map_map_eq, h4]
    exact congrArg D₀.1 (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h3) a)
  have h2 : (Covector.pullback (x := v) (r.comp s) ξ').toFun f D' =
      (Covector.pullback (x := v) (r.comp s) ξ').toFun p D₀ := by
    refine Covector.pullback_toFun_eq (r.comp s) ξ' (s.map g₁)
      ((s.map_comp g₁ (r.map p)).symm.trans (congrArg s.map hg₁)) fun a => ?_
    have h3 : imageMap (r.comp s) (s.map g₁) = eqToHom ((r.comp s).w_obj w) ≫ θ := by
      have h4 : Z.p.map (s.map g₁) ≫ eqToHom ((s.w_obj _).trans (r.w_obj v')) =
          eqToHom ((s.w_obj _).trans (r.w_obj w)) ≫ θ := by
        simp [map_map_eq, θ, imageMap]
      exact h4
    exact congrArg D₀.1 (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h3) a)
  rw [← h1]
  refine (h D' fun a => ?_).trans h2
  have h3 : imageMap (r.comp t) n ≫ θ =
      Y.p.map (n ≫ t.map (r.map f)) ≫ imageMap (r.comp t) j' := by
    have h4 : (Y.p.map n ≫ eqToHom ((t.w_obj _).trans (r.w_obj w))) ≫ θ =
        Y.p.map (n ≫ t.map g₁) ≫ eqToHom ((t.w_obj _).trans (r.w_obj v')) := by
      simp [map_map_eq, θ, imageMap]
    refine h4.trans ?_
    rw [hg₁', ← Category.assoc, Functor.map_comp, Category.assoc]
    rfl
  exact (congrArg D₀.1 (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h3) a)).trans (hDj _)

end SatakeTheory.Transforms

end
