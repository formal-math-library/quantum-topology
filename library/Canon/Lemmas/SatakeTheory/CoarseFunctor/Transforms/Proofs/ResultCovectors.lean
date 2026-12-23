import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CovectorTransport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ChartCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.TensorCovectors

/-!
# Covectors of a factor of a crystal on an affine chart

Let a crystal on an affine chart be the product of inverse images of a crystal on an affine scheme
and of one on a prestack.  A characteristic covector at a point gives one of the second crystal, at
any point of this prestack over the same field.

## Main results

* `SatakeTheory.Transforms.exists_isCharacteristic_result`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {B W : ClassicalPrestack k}
  {N : Crystals B} {ν : A →ₐ[k] End N}

/-- **Covectors of the second factor.** -/
theorem exists_isCharacteristic_result (hB : B.HasFibreProducts) {R C : CommAlgCat.{u} k}
    [Algebra.Smooth k R] [Algebra.Smooth k C] {d d' : ℕ} (c : CoordinateSystem k C (Fin d))
    {b : B.obj} (hb : B.HasInfinitesimalLifting b) [Algebra.Smooth k (B.p.obj b)]
    (a : CoordinateSystem k (B.p.obj b) (Fin d')) {φ : R ⟶ C} (hφ : φ.hom.toRingHom.Smooth)
    {ψ : B.p.obj b ⟶ C} (hψ : ψ.hom.toRingHom.Smooth) {D : Fin d' → Derivation k C C}
    (hD : ∀ i x, D i (φ.hom x) = 0)
    (hD' : ∀ i j, D i (ψ.hom (a.coord j)) = if i = j then 1 else 0)
    (q : W.toBasedCategory ⥤ᵇ B.toBasedCategory) {w v : W.obj} (hv : IsField (W.p.obj v))
    (f : w ⟶ v) (l : b ⟶ q.obj w) {κ : C ⟶ W.p.obj v} (hκ : ψ ≫ κ = imageMap q l ≫ W.p.map f)
    [IsDomain ((affinePoints C).p.obj ((affineMap κ).obj (universalPoint (W.p.obj v))))]
    [IsDomain (B.p.obj (q.obj v))] {V : Crystals (affinePoints R)} {χ : A →ₐ[k] W.p.obj v}
    {ζ : Covector ((affineMap κ).obj (universalPoint (W.p.obj v)))}
    (h : Crystals.IsCharacteristic (x := (affineMap κ).obj (universalPoint (W.p.obj v)))
      (tensorAction ((Crystals.pull (affineMap φ)).obj V)
        (mapAction (Crystals.pull ((affineMap ψ).comp (pointPrestack b))) ν)) χ ζ) :
    ∃ η : Covector (q.obj v),
      Crystals.IsCharacteristic ν ((algebraIso q v).symm.toAlgHom.comp χ) η ∧
        ∀ (E : tangentVectors (W.p.map f).hom)
          (E' : tangentVectors ((affinePoints C).p.map (universalHom
            ((affineMap κ).obj (universalPoint (W.p.obj v))))).hom),
          (∀ x, E'.1 (ψ.hom x) = E.1 ((imageMap q l).hom x)) → (∀ x, E'.1 (φ.hom x) = 0) →
            (η.pullback q).toFun f E = ζ.toFun (universalHom _) E' := by
  let y := (affineMap κ).obj (universalPoint (W.p.obj v))
  have hy : (affinePoints C).p.map (universalHom y) = κ := universalHom_affineMap κ
  let r := (affineMap ψ).comp (pointPrestack b)
  obtain ⟨m, hm⟩ := exists_hom_affineMap b ψ
  obtain ⟨θ, hθ, hθ'⟩ := exists_hom_of_map_eq r q (universalHom y) f m l (ω := 𝟙 _)
    ((congrArg₂ (· ≫ ·) hm ((congrArg (· ≫ 𝟙 _) hy).trans (Category.comp_id κ))).trans hκ)
  have hy' : IsField ((affinePoints C).p.obj y) := hv
  have hr : IsField (B.p.obj (r.obj y)) := MulEquiv.isField hv (algebraIso r y).toMulEquiv
  have : IsDomain (B.p.obj (r.obj y)) := hr.isDomain
  have hφ' : affineImage (affineMap φ) (universalPoint C) = φ :=
    (congrArg (· ≫ 𝟙 C) (universalHom_affineMap φ)).trans (Category.comp_id φ)
  have hm' (x) : (imageMap r m).hom x = ψ.hom x :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm) x
  have hφ'' (x) : (affineImage (affineMap φ) (universalPoint C)).hom x = φ.hom x :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hφ') x
  obtain ⟨η, hη, hη'⟩ := exists_isCharacteristic_of_tensor (affineMap φ) r
    (w := universalPoint C) (by rw [hφ']; exact hφ) c m (by rw [hm]; exact hψ) a (universalHom y)
      (hasFibreProducts_schemePoints _) hB hy' (hasInfinitesimalLifting_universalPoint _) hb
        (D := D) (fun i x => (congrArg (D i) (hφ'' x)).trans (hD i x))
          (fun i j => (congrArg (D i) (hm' _)).trans (hD' i j)) h
  obtain ⟨η₁, hη₁⟩ := Covector.exists_isExtension hB hb (m ≫ r.map (universalHom y)) hr θ η
  have hχ : (B.p.map θ).hom.comp ((algebraIso r y).symm.toAlgHom.comp χ) =
      (algebraIso q v).symm.toAlgHom.comp χ := AlgHom.ext fun x => (algebraIso q v).injective
    ((AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hθ') ((algebraIso r y).symm (χ x))).trans
      (((algebraIso r y).apply_symm_apply (χ x)).trans ((algebraIso q v).apply_symm_apply _).symm))
  refine ⟨η₁, hχ ▸ hη.of_isExtension hr hη₁, fun E E' h₁ h₂ => ?_⟩
  exact (hη₁.toFun_pullback (universalHom y) f m l hθ hθ' E' E fun x =>
    (h₁ x).symm.trans (congrArg E'.1 (hm' x).symm)).trans
      (hη' E' fun x => (congrArg E'.1 (hφ'' x)).trans (h₂ x)).symm

end SatakeTheory.Transforms

end
