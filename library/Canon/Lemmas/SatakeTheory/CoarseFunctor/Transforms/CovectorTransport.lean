import Canon.Lemmas.DerivedGeometry.Covectors.Pullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting

/-!
# Values of pullbacks of covectors

The value of the pullback of a covector depends on the tangent vector of the image of the point
alone, also in terms of a chart that maps to this image.

## Main results

* `DerivedGeometry.exists_tangentVector_of_comp`: tangent vectors of quotients.
* `DerivedGeometry.ClassicalPrestack.Covector.toFun_pullback`: the value in terms of a chart.
* `DerivedGeometry.ClassicalPrestack.Covector.IsExtension.toFun_pullback`: pullbacks under different
  maps.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry

/-- Tangent vectors of an algebra with a smooth map to a quotient of another one come from tangent
vectors of this. -/
theorem exists_tangentVector_of_comp {k O C C' K : Type u} [CommRing k] [CommRing O] [Algebra k O]
    [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [CommRing K] [Algebra k K]
    {ω : O →ₐ[k] C'} (hω : ω.toRingHom.FormallySmooth) (p : C →ₐ[k] C') (κ : C' →ₐ[k] K)
    {D : O →ₗ[k] K} (hD : D ∈ tangentVectors (κ.comp ω)) :
    ∃ E ∈ tangentVectors (κ.comp p), ∀ x c, ω x = p c → E c = D x := by
  obtain ⟨E, hE, rfl⟩ := exists_tangentVector_comp_eq hω κ hD
  exact ⟨E ∘ₗ p.toLinearMap, comp_mem_tangentVectors p hE fun _ => rfl,
    fun x c h => (congrArg E h).symm⟩

end DerivedGeometry

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [CommRing k] {X X' Y : ClassicalPrestack k}

/-- The value of the pullback of a covector in terms of a chart. -/
theorem toFun_pullback (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {w x : X.obj} (g : w ⟶ x)
    {b : Y.obj} (m : b ⟶ F.obj w) (η : Covector (F.obj x)) (D : tangentVectors (X.p.map g).hom)
    (E : tangentVectors (Y.p.map (m ≫ F.map g)).hom)
    (h : ∀ a, algebraIso F x (E.1 a) = D.1 ((imageMap F m).hom a)) :
    (η.pullback F).toFun g D = algebraIso F x (η.toFun (m ≫ F.map g) E) := by
  refine congrArg (algebraIso F x) ((η.map_comp m (F.map g) (pushTangent F g D)).symm.trans
    (toFun_congr η rfl (LinearMap.ext fun a => (algebraIso F x).injective ?_)))
  exact ((algebraIso F x).apply_symm_apply _).trans (h a).symm

/-- The pullback of a covector vanishes on tangent vectors that vanish on a chart. -/
theorem toFun_pullback_eq_zero (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {w x : X.obj}
    (g : w ⟶ x) {b : Y.obj} (m : b ⟶ F.obj w) (η : Covector (F.obj x))
    (D : tangentVectors (X.p.map g).hom) (h : ∀ a, D.1 ((imageMap F m).hom a) = 0) :
    (η.pullback F).toFun g D = 0 := by
  rw [toFun_pullback F g m η D 0 fun a => (map_zero _).trans (h a).symm, map_zero, map_zero]

/-- **Values of pullbacks under different maps** agree if the tangent vectors do. -/
theorem IsExtension.toFun_pullback {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {F' : X'.toBasedCategory ⥤ᵇ Y.toBasedCategory} {w x : X.obj} {w' x' : X'.obj} (g : w ⟶ x)
    (g' : w' ⟶ x') {b : Y.obj} (m : b ⟶ F.obj w) (m' : b ⟶ F'.obj w') {θ : F.obj x ⟶ F'.obj x'}
    (hθ : m ≫ F.map g ≫ θ = m' ≫ F'.map g') {ι : X.p.obj x ⟶ X'.p.obj x'}
    (hι : imageMap F' θ = eqToHom (F.w_obj x) ≫ ι) {η : Covector (F.obj x)}
    {η' : Covector (F'.obj x')} (h : η.IsExtension θ η') (D : tangentVectors (X.p.map g).hom)
    (D' : tangentVectors (X'.p.map g').hom)
    (hD : ∀ a, D'.1 ((imageMap F' m').hom a) = ι.hom (D.1 ((imageMap F m).hom a))) :
    (η'.pullback F').toFun g' D' = ι.hom ((η.pullback F).toFun g D) := by
  let E : tangentVectors (Y.p.map (m ≫ F.map g)).hom :=
    ⟨_, comp_mem_tangentVectors m (F.map g) (pushTangent F g D).2⟩
  let E' : tangentVectors (Y.p.map (m' ≫ F'.map g')).hom :=
    ⟨_, comp_mem_tangentVectors m' (F'.map g') (pushTangent F' g' D').2⟩
  have hE (a) : algebraIso F x (E.1 a) = D.1 ((imageMap F m).hom a) :=
    (algebraIso F x).apply_symm_apply _
  have hE' (a) : algebraIso F' x' (E'.1 a) = D'.1 ((imageMap F' m').hom a) :=
    (algebraIso F' x').apply_symm_apply _
  have hι' (a) : algebraIso F' x' ((Y.p.map θ).hom a) = ι.hom (algebraIso F x a) :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hι) a
  have hθ' : (m ≫ F.map g) ≫ θ = m' ≫ F'.map g' := (Category.assoc _ _ _).trans hθ
  have key := h (m ≫ F.map g) E ⟨E'.1, by rw [hθ']; exact E'.2⟩ fun a =>
    (algebraIso F' x').injective ((hE' a).trans ((hD a).trans
      ((congrArg ι.hom (hE a).symm).trans (hι' _).symm)))
  rw [Covector.toFun_pullback F g m η D E hE, Covector.toFun_pullback F' g' m' η' D' E' hE', ← hι',
    ← key]
  exact congrArg _ (toFun_congr η' hθ'.symm rfl)

end DerivedGeometry.ClassicalPrestack.Covector

end
