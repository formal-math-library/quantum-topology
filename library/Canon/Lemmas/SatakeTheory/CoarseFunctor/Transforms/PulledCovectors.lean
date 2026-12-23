import Canon.Lemmas.DerivedGeometry.Covectors.Pullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductPoints

/-!
# Covectors of products that vanish along a factor

A covector at a point of a product of prestacks in groupoids is the pullback of a covector of one
factor if it vanishes on the tangent vectors that map to zero there.

## Main results

* `SatakeTheory.Transforms.IsProduct.exists_pullback_eq`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct

namespace SatakeTheory.Transforms

/-- Tangent vectors of a factor of a tensor product of algebras extend. -/
theorem exists_tangentVector_of_bijective {k B₁ B₂ A K : Type*} [CommRing k] [CommRing B₁]
    [Algebra k B₁] [CommRing B₂] [Algebra k B₂] [CommRing A] [Algebra k A] [CommRing K]
    [Algebra k K] {φ₁ : B₁ →ₐ[k] A} {φ₂ : B₂ →ₐ[k] A}
    (h : Function.Bijective (Algebra.TensorProduct.productMap φ₁ φ₂)) (f : A →ₐ[k] K)
    {D : B₂ →ₗ[k] K} (hD : D ∈ tangentVectors (f.comp φ₂)) :
    ∃ E ∈ tangentVectors f, ∀ b, E (φ₂ b) = D b := by
  let a := AlgEquiv.ofBijective _ h
  let F : B₁ ⊗[k] B₂ →ₗ[k] K := LinearMap.mul' k K ∘ₗ
    TensorProduct.map (f.comp φ₁).toLinearMap D
  have hF (x y) : F (x * y) = f (a x) * F y + f (a y) * F x := by
    induction x with
    | zero => simp
    | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, map_add, map_add]; ring
    | tmul b c =>
      induction y with
      | zero => simp
      | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, map_add, map_add]; ring
      | tmul b' c' =>
        have := hD c c'
        simp only [AlgHom.comp_apply] at this
        simp only [F, a, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, AlgEquiv.coe_ofBijective,
          Algebra.TensorProduct.productMap_apply_tmul, AlgHom.toLinearMap_apply, map_mul,
          AlgHom.comp_apply, this]
        ring
  refine ⟨F ∘ₗ a.symm.toLinearMap, fun x y => ?_, fun b => ?_⟩
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, hF,
      AlgEquiv.apply_symm_apply]
  · have h₁ : a.symm (φ₂ b) = 1 ⊗ₜ b := a.symm_apply_eq.2 (by simp [a])
    simp [h₁, F]

namespace IsProduct

variable {k : Type u} [CommRing k] {E X Y : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (h : IsProduct s t) {e : E.obj} {ζ : Covector e}
  (hζ : ∀ ⦃x : X.obj⦄ ⦃w : E.obj⦄ (m : x ⟶ s.obj w) (g : w ⟶ e)
    (D : tangentVectors (E.p.map g).hom), (∀ a, D.1 ((imageMap s m).hom a) = 0) → ζ.toFun g D = 0)

include h hζ

/-- Tangent vectors of a factor lift, and all lifts have the same value. -/
theorem exists_lifts {v : X.obj} (g : v ⟶ s.obj e) :
    ∃ (w : E.obj) (m : v ⟶ s.obj w) (φ : w ⟶ e), m ≫ s.map φ = g ∧
      ∀ D : tangentVectors (X.p.map g).hom, ∃ D' : tangentVectors (E.p.map φ).hom,
        (∀ a, D'.1 ((imageMap s m).hom a) = algebraIso s e (D.1 a)) ∧
          ∀ ⦃w' : E.obj⦄ (m' : v ⟶ s.obj w') (φ' : w' ⟶ e) (F : tangentVectors (E.p.map φ').hom),
            m' ≫ s.map φ' = g → (∀ a, F.1 ((imageMap s m').hom a) = algebraIso s e (D.1 a)) →
              ζ.toFun φ' F = ζ.toFun φ D' := by
  have hi {w w' : E.obj} (m : v ⟶ s.obj w) (ψ : w ⟶ w') (a : X.p.obj v) :
      (E.p.map ψ).hom ((imageMap s m).hom a) = (imageMap s (m ≫ s.map ψ)).hom a :=
    (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (imageMap_map s m ψ)) a).symm
  obtain ⟨w, m, n, hw⟩ := h.exists_tensorPoint v (t.obj e)
  obtain ⟨φ, ⟨hs, ht⟩, -⟩ := h.existsUnique_of_tensorPoint hw g (𝟙 (t.obj e))
  have hm (a : X.p.obj v) :
      (E.p.map φ).hom ((imageMap s m).hom a) = algebraIso s e ((X.p.map g).hom a) := by
    rw [hi, hs]
    rfl
  refine ⟨w, m, φ, hs, fun D => ?_⟩
  obtain ⟨D', hD', hD⟩ := exists_tangentVector_of_bijective hw (E.p.map φ).hom
    (D := (algebraIso s e).toLinearMap ∘ₗ D.1) fun a b => by
      simp only [LinearMap.comp_apply, D.2 a b, AlgEquiv.toLinearMap_apply, map_add, map_mul,
        AlgHom.comp_apply, hm]
  refine ⟨⟨D', hD'⟩, hD, fun w₁ m₁ φ₁ D₁ h₁ hD₁ => ?_⟩
  obtain ⟨w₂, m₂, n₂, hw₂⟩ := h.exists_tensorPoint v (t.obj w₁)
  obtain ⟨ψ, ⟨hψ, hψ'⟩, -⟩ := h.existsUnique_of_tensorPoint hw₂ m₁ (𝟙 _)
  obtain ⟨ψ', ⟨hψ₁, hψ₁'⟩, -⟩ := h.existsUnique_of_tensorPoint hw₂ m (t.map φ₁ ≫ n)
  have key : ψ' ≫ φ = ψ ≫ φ₁ := (h.existsUnique_of_tensorPoint hw₂ g (t.map φ₁)).unique
    ⟨by rw [s.map_comp, ← Category.assoc, hψ₁, hs],
      by rw [t.map_comp, ← Category.assoc, hψ₁', Category.assoc, ht, Category.comp_id]⟩
    ⟨by rw [s.map_comp, ← Category.assoc, hψ, h₁],
      by rw [t.map_comp, ← Category.assoc, hψ', Category.id_comp]⟩
  let F₁ : tangentVectors (E.p.map (ψ ≫ φ₁)).hom := ⟨_, comp_mem_tangentVectors ψ φ₁ D₁.2⟩
  let F₂ : tangentVectors (E.p.map (ψ ≫ φ₁)).hom :=
    ⟨_, key ▸ comp_mem_tangentVectors ψ' φ hD'⟩
  have h₂ : ζ.toFun (ψ ≫ φ₁) (F₁ - F₂) = 0 := hζ m₂ _ _ fun a => by
    change D₁.1 ((E.p.map ψ).hom ((imageMap s m₂).hom a)) -
      D' ((E.p.map ψ').hom ((imageMap s m₂).hom a)) = 0
    rw [hi, hi, hψ, hψ₁, hD₁, hD]
    exact sub_self _
  have h₃ := sub_eq_zero.1 (((ζ.toFun (ψ ≫ φ₁)).map_sub F₁ F₂).symm.trans h₂)
  exact (ζ.map_comp ψ φ₁ D₁).symm.trans (h₃.trans ((Covector.toFun_congr ζ key.symm rfl).trans
    (ζ.map_comp ψ' φ ⟨D', hD'⟩)))

/-- **Covectors of a product that vanish along a factor** are pullbacks of covectors of the other
factor. -/
theorem exists_pullback_eq : ∃ η : Covector (s.obj e), η.pullback s = ζ := by
  choose w m φ hφ F hF hζ' using fun (v : X.obj) (g : v ⟶ s.obj e) => h.exists_lifts hζ g
  let τ := algebraIso s e
  refine ⟨⟨fun v g => ⟨⟨fun D => τ.symm (ζ.toFun _ (F v g D)), fun D D' => ?_⟩, fun a D => ?_⟩,
    fun v v' n g D => ?_⟩, ?_⟩
  · refine (congrArg τ.symm ((hζ' v g (D + D') (m v g) _ (F v g D + F v g D') (hφ v g)
      fun a => ?_).symm.trans ((ζ.toFun _).map_add _ _))).trans (map_add τ.symm _ _)
    exact (congrArg₂ (· + ·) (hF v g D a) (hF v g D' a)).trans (map_add τ _ _).symm
  · refine τ.symm_apply_eq.2 ((hζ' v g (a • D) (m v g) _ (τ a • F v g D) (hφ v g)
      fun b => ?_).symm.trans (((ζ.toFun _).map_smul _ _).trans ?_))
    · exact (congrArg (τ a * ·) (hF v g D b)).trans (map_mul τ a (D.1 b)).symm
    · exact (congrArg (τ a * ·) (τ.apply_symm_apply _).symm).trans (map_mul τ a _).symm
  · refine congrArg τ.symm (hζ' v (n ≫ g) _ (n ≫ m v' g) _ (F v' g D) ?_ fun a => ?_).symm
    · rw [Category.assoc, hφ]
    · have h₁ : imageMap s (n ≫ m v' g) = X.p.map n ≫ imageMap s (m v' g) := by
        simp [imageMap]
      rw [h₁]
      exact hF v' g D _
  · refine (Covector.mk.injEq _ _ ζ.toFun ζ.map_comp).mpr
      (funext fun v => funext fun g => LinearMap.ext fun D => ?_)
    refine (τ.apply_symm_apply _).trans (hζ' _ (s.map g) (Covector.pushTangent s g D) (𝟙 _) g D
      (Category.id_comp _) fun a => ?_).symm
    have h₁ : (imageMap s (𝟙 (s.obj v))).hom a = algebraIso s v a := by
      rw [imageMap, X.p.map_id, Category.id_comp]
      rfl
    rw [h₁]
    exact (τ.apply_symm_apply _).symm

end IsProduct

end SatakeTheory.Transforms

end
