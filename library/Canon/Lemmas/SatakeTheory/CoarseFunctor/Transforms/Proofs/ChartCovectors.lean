import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CovectorTransport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ChartPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CompatibleCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FramedOnProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ProductFibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothImages

/-!
# Characteristic covectors on affine charts

A characteristic covector of a crystal gives one of its inverse image on a smooth affine chart.  On
a chart of a product with a smooth scheme its values on vector fields along this product are those
of the component at the first factor.

## Main results

* `SatakeTheory.Transforms.Crystals.not_isCharacteristic_of_isZero'`: the crystal zero.
* `SatakeTheory.Transforms.Crystals.IsCharacteristic.pull_affine`: inverse images.
* `SatakeTheory.Transforms.exists_isCharacteristic_chart`: charts of a product.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint Opposite
open AlgebraicGeometry (Spec IsOpenImmersion IsSeparated algSpec)
open CategoryTheory.Limits (IsZero)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

/-- Points that lift relative to a point that lifts along thickenings do so. -/
theorem hasInfinitesimalLifting_of_hasLiftingOver {X Y : ClassicalPrestack k}
    {t : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {x : X.obj} {y : Y.obj} {n : y ⟶ t.obj x}
    (h : HasLiftingOver t n) (hy : Y.HasInfinitesimalLifting y) : X.HasInfinitesimalLifting x :=
  fun t' t₀ p hp hp' f => by
    have hp'' := (isThickening_map_iff t p).2 ⟨hp, hp'⟩
    obtain ⟨b, hb⟩ := hy (t.map p) hp''.1 hp''.2 (n ≫ t.map f)
    exact (h p ⟨hp, hp'⟩ f b hb).imp fun _ h => h.1

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]

/-- The crystal zero has no characteristic covectors. -/
theorem Crystals.not_isCharacteristic_of_isZero' {M : Crystals X} (hM : IsZero M) {x : X.obj}
    [IsDomain (X.p.obj x)] {α : A →ₐ[k] End M} {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x} :
    ¬ Crystals.IsCharacteristic α χ ξ := fun h => by
  refine (h.exists_of_iSup_range_eq_top (J := Empty) (M' := fun j => j.elim)
    (α' := fun j => j.elim) (f := fun j => j.elim) (fun w _ i => ?_) fun j => j.elim).elim
      fun j => j.elim
  have h₁ := (toStable X ⋙ chartCohomology w i).map_isZero hM
  have := ModuleCat.subsingleton_of_isZero h₁
  exact Subsingleton.elim _ _

/-- **Covectors on a smooth chart** given by a map from an affine scheme. -/
theorem Crystals.IsCharacteristic.pull_affine (hX : X.HasFibreProducts) {C : CommAlgCat.{u} k}
    [Algebra.Smooth k C] {m : ℕ} (c : CoordinateSystem k C (Fin m))
    (F : (affinePoints C).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (hF : X.HasInfinitesimalLifting (F.obj (universalPoint C))) {y : (affinePoints C).obj}
    [IsDomain ((affinePoints C).p.obj y)] [IsDomain (X.p.obj (F.obj y))]
    (hy : IsField ((affinePoints C).p.obj y)) {M : Crystals X} {α : A →ₐ[k] End M}
    {χ : A →ₐ[k] X.p.obj (F.obj y)} {ζ : Covector (F.obj y)}
    (h : Crystals.IsCharacteristic α χ ζ) : Crystals.IsCharacteristic
      (mapAction (Crystals.pull F) α) ((algebraIso F y).toAlgHom.comp χ) (ζ.pullback F) := by
  let b := F.obj (universalPoint C)
  let ε : X.p.obj b ≃ₐ[k] C := algebraIso F (universalPoint C)
  have : Algebra.Smooth k (X.p.obj b) := .of_equiv ε.symm
  have : Algebra.Smooth k ((affinePoints C).p.obj (universalPoint C)) := ‹Algebra.Smooth k C›
  obtain ⟨c'⟩ := c.nonempty_of_algEquiv ε.symm
  have hε : imageMap F (𝟙 b) = eqToHom (F.w_obj (universalPoint C)) :=
    (congrArg (· ≫ eqToHom _) (X.p.map_id _)).trans (Category.id_comp _)
  have hε' : (imageMap F (𝟙 b)).hom.toRingHom.Smooth := by
    rw [hε]
    exact .of_bijective ε.bijective
  refine (isCharacteristic_pull_iff F (𝟙 b) hε' c' c (g := universalHom y)
    (hasFibreProducts_schemePoints _) hX hy (hasInfinitesimalLifting_universalPoint C) hF).2
      ⟨ζ, rfl, ?_⟩
  have hχ : (algebraIso F y).symm.toAlgHom.comp ((algebraIso F y).toAlgHom.comp χ) = χ :=
    AlgHom.ext fun a => (algebraIso F y).symm_apply_apply (χ a)
  exact hχ.symm ▸ h

variable {T : Over (Spec (.of k))} [IsSeparated T.hom] {E W Z : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints T).toBasedCategory}

/-- **Covectors on a chart of a product with a smooth scheme.** -/
theorem exists_isCharacteristic_chart (hE : IsProduct s t) (hZ : Z.HasFibreProducts)
    {R C : CommAlgCat.{u} k} [Algebra.Smooth k R] [Algebra.Smooth k C] {d : ℕ}
    (c : CoordinateSystem k C (Fin d)) {r : (algSpec (.of k)).obj (op R) ⟶ T}
    [IsOpenImmersion r.left] {z : Z.obj} (hz : Z.HasInfinitesimalLifting z)
    [Algebra.Smooth k (Z.p.obj z)] {φR : R ⟶ C} {φZ : Z.p.obj z ⟶ C}
    (hφ : (Algebra.TensorProduct.productMap φR.hom φZ.hom).toRingHom.FormallySmooth)
    {F : (affinePoints C).toBasedCategory ⥤ᵇ E.toBasedCategory}
    (hF : F.comp s = (affineMap φZ).comp (pointPrestack z))
    (hF' : F.comp t = schemeMap ((algSpec (.of k)).map φR.op ≫ r))
    {e : E.obj} (he : IsField (E.p.obj e)) [IsDomain (E.p.obj e)] (m : z ⟶ s.obj e)
    (n : schemePoint r ⟶ t.obj e) (p : W.toBasedCategory ⥤ᵇ Z.toBasedCategory) {v : W.obj}
    (hv : IsField (W.p.obj v)) (α : s.obj e ⟶ p.obj v) {κ : C ⟶ W.p.obj v}
    (hκZ : φZ ≫ κ = imageMap p (m ≫ α))
    (hκT : φR ≫ κ = imageMap t n ≫ eqToHom (s.w_obj e).symm ≫ imageMap p α)
    [IsDomain ((affinePoints C).p.obj ((affineMap κ).obj (universalPoint (W.p.obj v))))]
    {G : Crystals E} {γ : A →ₐ[k] End G} {χ : A →ₐ[k] Z.p.obj (s.obj e)} {ξ : Covector (s.obj e)}
    {η : Covector (t.obj e)} (h : Crystals.IsCharacteristic γ ((algebraIso s e).toAlgHom.comp χ)
      (ξ.pullback s + η.pullback t)) :
    ∃ (ξ₁ : Covector (p.obj v))
      (ζ : Covector ((affineMap κ).obj (universalPoint (W.p.obj v)))), ξ.IsExtension α ξ₁ ∧
        Crystals.IsCharacteristic (x := (affineMap κ).obj (universalPoint (W.p.obj v)))
          (mapAction (Crystals.pull F) γ) (pointCharacter p χ α) ζ ∧
          ∀ {w : W.obj} (φ : w ⟶ v) (m' : z ⟶ p.obj w), m' ≫ p.map φ = m ≫ α →
            ∀ (D : tangentVectors (W.p.map φ).hom)
              (D' : tangentVectors ((affinePoints C).p.map (universalHom
                ((affineMap κ).obj (universalPoint (W.p.obj v))))).hom),
              (∀ a, D'.1 (φZ.hom a) = D.1 ((imageMap p m').hom a)) → (∀ a, D'.1 (φR.hom a) = 0) →
                ζ.toFun (universalHom _) D' = (ξ₁.pullback p).toFun φ D := by
  let y := (affineMap κ).obj (universalPoint (W.p.obj v))
  obtain ⟨lZ, lT, θ, h₀, rfl, rfl, hθ, hθ', hs, hι⟩ := exists_chartPoint hE hF hF' m n p α hκZ hκT
  have hx : IsField (Z.p.obj (s.obj e)) := MulEquiv.isField he (algebraIso s e).toMulEquiv
  have hx₁ : IsField (Z.p.obj (p.obj v)) := MulEquiv.isField hv (algebraIso p v).toMulEquiv
  have ht : IsField ((schemePoints T).p.obj (t.obj e)) :=
    MulEquiv.isField he (algebraIso t e).toMulEquiv
  have hr := hasInfinitesimalLifting_of_isOpenImmersion r
  have : Algebra.Smooth k ((schemePoints T).p.obj (schemePoint r)) := ‹Algebra.Smooth k R›
  have hT := hasFibreProducts_schemePoints T
  obtain ⟨ξ₁, hξ₁⟩ := Covector.exists_isExtension hZ hz m hx α ξ
  obtain ⟨ξ₂, hξ₂⟩ := Covector.exists_isExtension hZ hz (m ≫ α) hx₁ θ ξ₁
  obtain ⟨η₂, hη₂⟩ := Covector.exists_isExtension hT hr n ht (t.map h₀) η
  have hξ₃ : ξ.IsExtension (s.map h₀) ξ₂ := hs ▸ hξ₁.comp hξ₂
  have hF₁ : E.HasInfinitesimalLifting (F.obj (universalPoint C)) :=
    hasInfinitesimalLifting_of_hasLiftingOver (hE.hasLiftingOver_of_formallySmooth hz (r := F)
      (w := universalPoint C) (m := lZ) (n := lT) hφ) hr
  have hy : IsField ((affinePoints C).p.obj y) := hv
  have hy' : IsField (E.p.obj (F.obj y)) := MulEquiv.isField hv (algebraIso F y).toMulEquiv
  have : IsDomain (E.p.obj (F.obj y)) := hy'.isDomain
  have h₅ := Crystals.IsCharacteristic.pull_affine (hE.hasFibreProducts hZ hT) c F hF₁ hy
    (h.of_isExtension he ((hξ₃.pullback s).add (hη₂.pullback t)))
  refine ⟨ξ₁, (ξ₂.pullback s + η₂.pullback t).pullback F, hξ₁, ?_,
    fun {w} φ m' hm' D D' h₁ h₂ => ?_⟩
  · have hχ : (algebraIso F y).toAlgHom.comp ((E.p.map h₀).hom.comp
        ((algebraIso s e).toAlgHom.comp χ)) = pointCharacter p χ α := AlgHom.ext fun a =>
      (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hι) (algebraIso s e (χ a))).trans
        (congrArg (imageMap p α).hom ((algebraIso s e).symm_apply_apply (χ a)))
    exact hχ ▸ h₅
  · have h₃ := hξ₂.toFun_pullback φ (universalHom y) m' lZ (ι := 𝟙 (W.p.obj v))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ) hm').trans
        ((Category.assoc _ _ _).trans hθ))) (hθ'.trans (Category.comp_id _).symm) D D' h₁
    have h₄ := Covector.toFun_pullback_eq_zero (F.comp t) (universalHom y) lT η₂ D' h₂
    have h₆ := congrArg (fun ζ => ζ.toFun (universalHom y) D') (Covector.pullback_comp F s ξ₂)
    have h₇ := congrArg (fun ζ => ζ.toFun (universalHom y) D') (Covector.pullback_comp F t η₂)
    rw [Covector.pullback_add]
    exact (congrArg₂ (· + ·) (h₆.symm.trans h₃) (h₇.symm.trans h₄)).trans (add_zero _)

end SatakeTheory.Transforms

end
