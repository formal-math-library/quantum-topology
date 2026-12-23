import Canon.Lemmas.AlgebraicGeometry.ConstantPoint
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.StableImage
import Canon.Lemmas.OblomkovRozansky.QuotientTorus

/-!
# The points of the torus on the free flag Hilbert scheme

The elements of `T_sc = ℂˣ × ℂˣ` are points of the torus as a group scheme, and its functions are
the regular functions of these points. The charts of the free flag Hilbert scheme are stable, and a
point acts on their functions by translation.

## Main definitions and results

* `OblomkovRozansky.torusPoint`: the point of the group scheme of an element of `T_sc`.
* `OblomkovRozansky.torusFunctionEquiv`: the functions on the torus.
* `OblomkovRozansky.isStableOpen_chart`, `OblomkovRozansky.chartIso_translation`: the action on the
  charts.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MatrixFactorization

open scoped MonObj TensorProduct

namespace OblomkovRozansky

open FreeTriple GluedSpectra SpecAction ComplementaryLemmas ComplementaryLemmas.CameralPresentation

attribute [local instance] monObjSpecOver

variable {n : ℕ} {T : Over (Spec (.of ℂ))}

variable {A : Type} [CommRing A] [Algebra ℂ A]

variable (T) in
/-- The constant point of the torus with a given value. -/
def torusPoint : EquivGroup Unit n 0 →* (T ⟶ scalingTorus) where
  toFun t := constantPoint T (torusEval t) ≫ torusIso.inv
  map_one' := (congrArg (· ≫ torusIso.inv) ((congrArg (constantPoint T)
    (AlgHom.ext torusEval_one)).trans constantPoint_counit)).trans (MonObj.one_comp torusIso.inv)
  map_mul' s t := (congrArg (· ≫ torusIso.inv) (constantPoint_mul (torusEval_mul s t))).trans
    (MonObj.mul_comp _ _ torusIso.inv)

theorem torusPoint_torusIso (t : EquivGroup Unit n 0) :
    torusPoint T t ≫ torusIso.hom = constantPoint T (torusEval t) :=
  (Category.assoc _ _ _).trans ((congrArg _ torusIso.inv_hom_id).trans (Category.comp_id _))

theorem comp_torusPoint {T' : Over (Spec (.of ℂ))} (f : T' ⟶ T) (t : EquivGroup Unit n 0) :
    f ≫ torusPoint T t = torusPoint T' t :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ torusIso.inv) (comp_constantPoint f _))

instance : IsIso torusIso.hom.left.appTop :=
  have : IsIso torusIso.hom.left := inferInstanceAs (IsIso ((Over.forget _).map torusIso.hom))
  inferInstanceAs (IsIso (torusIso.hom.left.app ⊤))

/-- The functions on the torus. -/
def torusSections : TorusRing ≃+* Γ(scalingTorus.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of TorusRing)).symm ≪≫
    asIso torusIso.hom.left.appTop).commRingCatIsoToRingEquiv

theorem appTop_torusSections (t : EquivGroup Unit n 0) (x : TorusRing) :
    (Scheme.ΓSpecIso (.of ℂ)).hom ((torusPoint (𝟙_ _) t).left.appTop (torusSections x)) =
      torusEval t x := by
  have h : (torusPoint (𝟙_ _) t).left.appTop (torusSections x) =
      scalars (𝟙_ _) (torusEval t x) := by
    rw [← comorphism_constantPoint, ← torusPoint_torusIso, comorphism_comp]
    rfl
  exact (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom h).trans
    (congrArg (fun g => g.hom (torusEval t x)) (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id)

variable (n) in
/-- The functions on the torus are the regular functions on its points. -/
def torusFunctionEquiv : Γ(scalingTorus.left, ⊤) ≃+* equivGroupRing unitFunctions n 0 :=
  torusSections.symm.trans ((torusEquiv (n := n)).trans
    (Subalgebra.equivOfEq _ _ range_torusFunctions)).toRingEquiv

theorem torusFunctionEquiv_apply (h : Γ(scalingTorus.left, ⊤)) (t : EquivGroup Unit n 0) :
    (torusFunctionEquiv n h).1 t =
      (Scheme.ΓSpecIso (.of ℂ)).hom ((torusPoint (𝟙_ _) t).left.appTop h) := by
  obtain ⟨x, rfl⟩ := torusSections.surjective h
  rw [appTop_torusSections]
  show ((torusEquiv (n := n)) (torusSections.symm (torusSections x))).1 t = _
  rw [RingEquiv.symm_apply_apply]
  rfl

/-! ### The action on the charts -/

theorem opensRange_chartIncl (J : ChartSet n) :
    (chartIncl J).left.opensRange = chart (quotientRings n) J :=
  (Scheme.Hom.image_top_eq_opensRange _).symm

attribute [local instance] chartTorusAction in
theorem isStableOpen_chart (J : ChartSet n) :
    IsStableOpen scalingTorus (freeHilbertOver n) (chart (quotientRings n) J) :=
  opensRange_chartIncl J ▸ isStableOpen_opensRange (chartIncl J)

/-- The translation by a point of the torus. -/
def translation (n : ℕ) (t : EquivGroup Unit n 0) : freeHilbertOver n ⟶ freeHilbertOver n :=
  pointSection (freeHilbertOver n) (torusPoint (𝟙_ _) t) ≫ γ[scalingTorus, freeHilbertOver n]

theorem comorphism_lift_constantPoint (t : EquivGroup Unit n 0) (x : T ⟶ specOver ℂ A)
    (y : TorusRing ⊗[ℂ] A) :
    comorphism (lift (constantPoint T (torusEval t)) x ≫ (productIso ℂ TorusRing A).hom) y =
      comorphism x (torusValue t y) := by
  refine TensorProduct.induction_on y ?_ (fun p a => ?_) fun y z hy hz => ?_
  · simp only [map_zero]
  · rw [comorphism_lift, comorphism_constantPoint, torusValue_tmul, Algebra.smul_def, map_mul,
      comorphism_algebraMap]
  · simp only [map_add, hy, hz]

attribute [local instance] chartTorusAction in
theorem smul_torusPoint (t : EquivGroup Unit n 0) {J : ChartSet n}
    (x : T ⟶ specOver ℂ ((quotientRings n).obj J)) :
    torusPoint T t • x = x ≫ specMap (quotientTranslate J.1 t⁻¹) := by
  have h : torusPoint T t • x =
      lift (constantPoint T (torusEval t)) x ≫ coactionHom (quotientCoaction J.1) := by
    show lift (torusPoint T t) x ≫ torusIso.hom ▷ _ ≫ coactionHom (quotientCoaction J.1) = _
    rw [← Category.assoc, lift_whiskerRight, torusPoint_torusIso]
  rw [h]
  refine comorphism_injective (RingHom.ext fun a => ?_)
  refine (comorphism_coactionHom (quotientCoaction J.1) _ x a).trans ?_
  refine (comorphism_lift_constantPoint t x _).trans ?_
  refine (congrArg (comorphism x) (torusValue_quotientCoaction t a)).trans ?_
  exact (comorphism_specMap (quotientTranslate J.1 t⁻¹) x a).symm

attribute [local instance] chartTorusAction in
theorem chartIncl_translation (t : EquivGroup Unit n 0) (J : ChartSet n) :
    chartIncl J ≫ translation n t = specMap (quotientTranslate J.1 t⁻¹) ≫ chartIncl J := by
  have h : chartIncl J ≫ translation n t = torusPoint (specOver ℂ ((quotientRings n).obj J)) t •
      (𝟙 (specOver ℂ ((quotientRings n).obj J)) ≫ chartIncl J) := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc, pointSection_fst, ← Category.assoc, comp_torusPoint]
    · rw [lift_snd, Category.assoc, pointSection_snd, Category.comp_id, Category.id_comp]
  rw [h, ← IsModHom.map_smul, smul_torusPoint, Category.id_comp]
  rfl

/-- **The action on functions**: the translation by `t` takes the function `a` on a chart to
`p ↦ a (t p)`. -/
theorem chartIso_translation (t : EquivGroup Unit n 0) (J : ChartSet n)
    (h : chart (quotientRings n) J ≤ (translation n t).left ⁻¹ᵁ chart (quotientRings n) J)
    (a : quotientFunctions J.1) :
    (translation n t).left.appLE (chart (quotientRings n) J) (chart (quotientRings n) J) h
        ((chartIso (quotientRings n) J).hom a) =
      (chartIso (quotientRings n) J).hom (quotientTranslate J.1 t⁻¹ a) :=
  congrArg (fun g => g.hom a) (chartIso_appLE (quotientRings n)
    (φ := CommRingCat.ofHom (quotientTranslate J.1 t⁻¹).toRingHom)
    (congrArg (fun g => g.left) (chartIncl_translation t J)) h)

end OblomkovRozansky
