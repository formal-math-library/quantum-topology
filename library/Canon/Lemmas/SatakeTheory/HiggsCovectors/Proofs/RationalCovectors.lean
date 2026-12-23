import Canon.Lemmas.DerivedGeometry.Covectors.Extension
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicConstants
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Isotropic
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals

/-!
# Covectors over the constants

Let a noetherian algebra act on a crystal whose covectors vanish on the tangent vectors along their
points, as nilpotent covectors do.  Then its characteristic variety is defined over the constants.

## Main definition

* `SatakeTheory.MainEquivalence.IsConstantCovectorOf`

## Main results

* `SatakeTheory.MainEquivalence.exists_coordinates_eq`: specialisations of covectors are covectors.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Y : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh Y.deRham)}
  {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K] (α : K →ₐ[k] End F)

/-- A covector at a point over the constants belongs to the characteristic variety of a crystal on
which a ring acts if an extension does. -/
def IsConstantCovectorOf {x : Y.obj} (ξ : Covector x) : Prop :=
  Function.Bijective (algebraMap k (Y.p.obj x)) ∧
    ∃ (y : Y.obj) (m : x ⟶ y) (ζ : Covector y), ξ.IsExtension m ζ ∧ IsCovectorOf α ζ

variable {α} (hY : Y.HasFibreProducts)
  (hα : ∀ ⦃x : Y.obj⦄ (ξ : Covector x), IsCovectorOf α ξ → ξ.IsIsotropic) {w : Y.obj}
  [Algebra.Smooth k (Y.p.obj w)] (hw : Y.HasInfinitesimalLifting w) {n : ℕ}
  (c : CoordinateSystem k (Y.p.obj w) (Fin n)) {x : Y.obj} (g : w ⟶ x) {ξ : Covector x}
  (hξ : IsCovectorOf α ξ)

include hY hw in
omit [IsAlgClosed k] in
/-- A covector in coordinates with values in an algebraically closed field comes from a point. -/
theorem exists_isCovectorOf {i : ℤ} {v : Y.obj} (a : w ⟶ v) {L : Type u} [Field L] [IsAlgClosed L]
    [Algebra k L] (τ : Y.p.obj v →ₐ[k] L) (χ : K →ₐ[k] L) {η : Fin n → L}
    (h : c.IsCharacteristic (Joint.chartAction α c i)
      (Algebra.TensorProduct.productMap χ (τ.comp (Y.p.map a).hom)).toRingHom η) :
    ∃ (v' : Y.obj) (m : v ⟶ v') (e : L ≃ₐ[k] Y.p.obj v') (ζ : Covector v'), IsCovectorOf α ζ ∧
      (∀ b, (Y.p.map m).hom b = e (τ b)) ∧ ∀ l, ζ.coordinates c (a ≫ m) l = e (η l) := by
  obtain ⟨v', m, e', hm⟩ := Y.exists_lift_iso v (CommAlgCat.ofHom τ)
  let e : L ≃ₐ[k] Y.p.obj v' := CommAlgCat.algEquivOfIso e'
  have hf : IsField (Y.p.obj v') := e.symm.toMulEquiv.isField (Field.toIsField L)
  let _ := hf.toField
  have hm' (b) : (Y.p.map m).hom b = e (τ b) := by rw [hm]; rfl
  have hq : Algebra.TensorProduct.productMap (e.toAlgHom.comp χ) (Y.p.map (a ≫ m)).hom =
      e.toAlgHom.comp (Algebra.TensorProduct.productMap χ (τ.comp (Y.p.map a).hom)) := by
    refine Algebra.TensorProduct.ext' fun b r => ?_
    simp [hm']
  obtain ⟨ζ, hζ, hη⟩ := Joint.exists_isCharacteristic hY hf hw c (a ≫ m)
    (χ := e.toAlgHom.comp χ) (η := e ∘ η) ⟨inferInstance, i, (congrArg
      (fun f => c.IsCharacteristic (Joint.chartAction α c i) (AlgHom.toRingHom f) (e ∘ η)) hq).mpr
        ((c.isCharacteristic_comp_iff _ (τ := e.toRingEquiv.toRingHom) e.injective _ η).2 h)⟩
  exact ⟨v', m, e, ζ, ⟨hf, IsAlgClosed.of_ringEquiv L _ e.toRingEquiv, _, hζ⟩, hm', congrFun hη⟩

include hY hα hw in
omit [IsAlgClosed k] in
/-- The canonical form vanishes at isotropic covectors in coordinates. -/
theorem sum_mul_derivation_eq_zero {i : ℤ} {L : Type u} [Field L] [IsAlgClosed L] [Algebra k L]
    (q : K ⊗[k] Y.p.obj w →ₐ[k] L) {η : Fin n → L}
    (h : c.IsCharacteristic (Joint.chartAction α c i) q.toRingHom η) (D : Derivation k L L) :
    ∑ l, η l * D (q (1 ⊗ₜ c.coord l)) = 0 := by
  have hq : Algebra.TensorProduct.productMap (q.comp Algebra.TensorProduct.includeLeft)
      ((q.comp Algebra.TensorProduct.includeRight).comp (Y.p.map (𝟙 w)).hom) = q := by
    refine Algebra.TensorProduct.ext' fun a b => ?_
    simp [← map_mul]
  obtain ⟨v, m, e, ζ, hζ, hm, hη⟩ := exists_isCovectorOf hY hw c (𝟙 w) (i := i) _ _
    ((congrArg (fun f => c.IsCharacteristic (Joint.chartAction α c i) (AlgHom.toRingHom f) η)
      hq).mpr h)
  let D' : tangentVectors (Y.p.map (𝟙 v)).hom :=
    ⟨e.toLinearMap ∘ₗ (D : L →ₗ[k] L) ∘ₗ e.symm.toLinearMap, fun a b => by simp⟩
  have h1 := hα ζ hζ D'
  rw [ζ.toFun_eq_sum c m] at h1
  refine e.injective ?_
  rw [map_zero, ← h1, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 : ζ.coordinates c (m ≫ 𝟙 v) l = e (η l) := by
    rw [← hη, Category.comp_id, Category.id_comp]
  rw [h2, hm]
  simp [D', mul_comm]

include hY hα hw hξ

/-- **Isotropic characteristic varieties are defined over the constants.** All specialisations over
the constants of a covector are covectors. -/
theorem exists_coordinates_eq {y : Y.obj} (hy : Function.Bijective (algebraMap k (Y.p.obj y)))
    (h : w ⟶ y) {η : Fin n → Y.p.obj y} (hη : ∀ f : MvPolynomial (Fin n) (Y.p.obj w),
      f.eval₂ (Y.p.map g).hom.toRingHom (ξ.coordinates c g) = 0 →
        f.eval₂ (Y.p.map h).hom.toRingHom η = 0) :
    ∃ ζ : Covector y, IsConstantCovectorOf α ζ ∧ ζ.coordinates c h = η := by
  obtain ⟨hx, _, χ, hχ⟩ := hξ
  let _ := hx.toField
  obtain ⟨_, i, hi⟩ := (Joint.isCharacteristic_iff hY hx hw c g).1 hχ
  let τ : Y.p.obj y →ₐ[k] Y.p.obj x :=
    (Algebra.ofId k _).comp (AlgEquiv.ofBijective (Algebra.ofId k _) hy).symm.toAlgHom
  obtain ⟨v, m, e, ζ, hζ, hm, hζη⟩ := exists_isCovectorOf hY hw c h (i := i) (η := τ ∘ η) τ χ
    (c.isCharacteristic_of_specialization
      (fun L _ _ _ q η' hq D => sum_mul_derivation_eq_zero hY hα hw c q hq D) hi
      (fun a ha => by simpa using ha) fun f hf => by
        have h1 {L : Type u} [CommRing L] [Algebra k L] (χ : K →ₐ[k] L)
            (φ : Y.p.obj w →ₐ[k] L) : (Algebra.TensorProduct.productMap χ φ).toRingHom.comp
              Algebra.TensorProduct.includeRight.toRingHom = φ.toRingHom :=
          congrArg AlgHom.toRingHom (Algebra.TensorProduct.productMap_right χ φ)
        rw [h1] at hf ⊢
        refine (MvPolynomial.eval₂_comp_left τ.toRingHom _ η f).symm.trans ?_
        exact (congrArg τ (hη f hf)).trans (map_zero τ))
  have hinj : Function.Injective (Y.p.map m).hom := fun a b hab => by
    rw [hm, hm] at hab
    exact (AlgEquiv.ofBijective (Algebra.ofId k _) hy).symm.injective
      (FaithfulSMul.algebraMap_injective k (Y.p.obj x) (e.injective hab))
  have hcp (b : Y.obj) : ∃ (v : Y.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : Y.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g := by
    obtain ⟨v, m, n, h, -⟩ := hY w b
    exact ⟨v, m, n, fun _ f g => h f g⟩
  have hl : HasLiftValues c h η := by
    intro t p f f' hf hf' E hE
    let E' : tangentVectors (Y.p.map (p ≫ m)).hom := ⟨(Y.p.map m).hom.toLinearMap ∘ₗ E,
      fun a b => by simp [hE a b]⟩
    have key (f : w ⟶ t) (hf : f ≫ p = h) : (Y.p.map m).hom
        (∑ l, E ((Y.p.map f).hom (c.coord l)) * η l) = ζ.toFun (p ≫ m) E' := by
      rw [ζ.toFun_eq_sum c f, ← Category.assoc, hf]
      simp [E', hζη, hm]
    exact hinj ((key f hf).trans (key f' hf').symm)
  obtain ⟨ξ', hξ'⟩ := hl.exists_covector hw hcp
  exact ⟨ξ', ⟨hy, v, m, ζ, Covector.isExtension_of_coordinates c hw hcp h m fun l => by
    rw [hζη, hξ', hm]
    rfl, hζ⟩, hξ'⟩

end SatakeTheory.MainEquivalence

end
