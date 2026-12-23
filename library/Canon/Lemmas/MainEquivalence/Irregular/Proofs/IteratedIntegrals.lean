import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.IsomorphismInverseImage
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedPullback
import Canon.Lemmas.MainEquivalence.Irregular.IwahoriArcs
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.JetIntegral
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegralInvariance
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegralPoints

/-!
# Unipotent integrals of inner integrals

The integral of the inner integrals over the translates of a jet by the unipotent radical is an
integral over the unipotent radical: the translates of the jet of an arc are jets of translates.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_jetIntegral_unipotentIntegral`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor.Joint
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Translates

variable {ι Λ Y : Type u} [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y) (b : D.P.Base)

/-- The universal point of the unipotent radical, with constant coefficients. -/
abbrev unipotentPointOver (S : Type u) [CommRing S] [Algebra k S] :
    Points k H (MvPolynomial {i // b.IsPos i} S) :=
  HopfAlgebra.pointsMap k H (MvPolynomial.mapAlgHom (Algebra.ofId k S)) (unipotentPoint D b)

/-- The universal point of the unipotent radical as a loop. -/
theorem toLoopGroup_unipotentPoint (S : Type u) [CommRing S] [Algebra k S] :
    ArcGroup.toLoopGroup k H (MvPolynomial {i // b.IsPos i} S) (HopfAlgebra.pointsMap k H
      (IsScalarTower.toAlgHom k _ (PowerSeries _)) (unipotentPointOver D b S)) =
    D.rootProduct b fun i ↦ HahnSeries.C (MvPolynomial.X i) := by
  let T := MvPolynomial {i // b.IsPos i} S
  refine (pointsMap_pointsMap _ (LaurentSeries.ofPowerSeriesAlgHom k T) _).trans ?_
  refine (pointsMap_pointsMap _ _ _).trans ?_
  rw [unipotentPoint, CellDatum.rootProduct, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
  by_cases hi : b.IsPos i
  · simp only [hi, Function.comp_apply, ↓reduceDIte, D.map_x]
    refine congrArg (D.x i) ((congrArg (fun a ↦ LaurentSeries.ofPowerSeriesAlgHom k T
      (PowerSeries.C a)) (MvPolynomial.map_X _ _)).trans (HahnSeries.ofPowerSeries_C _))
  · simp [hi]

/-- Translates by the universal point of the unipotent radical. -/
def unipotentTranslate {R : Type u} [CommRing R] [Algebra k R] {A : RightComodule k H R}
    (hA : A.IsAlgebraCoaction) : R →ₐ[k] MvPolynomial {i // b.IsPos i} R :=
  (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k R _)
    (unipotentPointOver D b R).toAlgHom).comp hA.algHom

/-- The integral over the translates by the unipotent radical, over an affine space. -/
theorem nonempty_unipotentIntegral_iso_translate [CharZero k] [Finite ι]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] {A : RightComodule k H R}
    (hA : A.IsAlgebraCoaction) :
    Nonempty (unipotentIntegral D b hA ≅ derivedPullback (unipotentTranslate D b hA) ⋙
      exponentialTwist (∑ i : b.support, MvPolynomial.X ⟨i, b.isPos_of_mem_support i.2⟩) ⋙
        directImage (IsScalarTower.toAlgHom k R _)) := by
  let σ := {i // b.IsPos i}
  let l : R →ₐ[k] R ⊗[k] MvPolynomial σ k := Algebra.TensorProduct.includeLeft
  let u := (Algebra.TensorProduct.map (AlgHom.id k R) (unipotentPoint D b).val.ofConv).comp
    hA.algHom
  let e : R ⊗[k] MvPolynomial σ k ≃ₐ[k] MvPolynomial σ R :=
    (MvPolynomial.algebraTensorAlgEquiv k R).restrictScalars k
  have : Algebra.Smooth k (R ⊗[k] MvPolynomial σ k) := .of_equiv e.symm
  have hl : e.toAlgHom.comp l = IsScalarTower.toAlgHom k R _ :=
    AlgHom.ext fun r ↦ by simp [e, l, MvPolynomial.smul_eq_C_mul]
  have hχ : e (1 ⊗ₜ unipotentCharacter D b) =
      ∑ i : b.support, MvPolynomial.X ⟨i, b.isPos_of_mem_support i.2⟩ := by
    simp [e, unipotentCharacter]
  have hu : e.toAlgHom.comp u = unipotentTranslate D b hA := by
    rw [← AlgHom.comp_assoc, unipotentTranslate]
    congr 1
    refine Algebra.TensorProduct.ext (AlgHom.ext fun r ↦ ?_) (AlgHom.ext fun a ↦ ?_)
    · simp [e, MvPolynomial.smul_eq_C_mul]
    · have h : (MvPolynomial.mapAlgHom (Algebra.ofId k R)) ((unipotentPoint D b).val.ofConv a) =
        (unipotentPointOver D b R).toAlgHom a := rfl
      simpa [e] using h
  obtain ⟨j⟩ := nonempty_exponentialTwist_comp_derivedPullback e.toAlgHom
    (1 ⊗ₜ unipotentCharacter D b)
  have := isEquivalence_derivedPullback e
  let i : 𝟭 _ ≅ derivedPullback e.toAlgHom ⋙ directImage e.toAlgHom :=
    asIso (directImageAdjunction e.toAlgHom).unit
  rw [← hχ, ← hu, ← hl]
  exact ⟨Functor.isoWhiskerLeft (derivedPullback u ⋙ exponentialTwist (1 ⊗ₜ unipotentCharacter D b))
      (Functor.isoWhiskerRight i (directImage l)) ≪≫
    Functor.isoWhiskerLeft (derivedPullback u)
      (Functor.isoWhiskerRight j (directImage e.toAlgHom ⋙ directImage l)) ≪≫
    Functor.isoWhiskerRight (derivedPullbackComp u e.toAlgHom)
      (exponentialTwist _ ⋙ directImage e.toAlgHom ⋙ directImage l) ≪≫
    Functor.isoWhiskerLeft (derivedPullback (e.toAlgHom.comp u) ⋙ exponentialTwist _)
      (directImageComp l e.toAlgHom).symm⟩

end Translates

section Jets

variable {ι Λ Y : Type u} [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y) (b : D.P.Base)
  {R : CommAlgCat.{u} k} {m : ℕ} (hm : 0 < m) {A : RightComodule k H (jetBase H R m)}

include hm in
/-- The translates of a jet have its parameters. -/
theorem IsJetAction.unipotentTranslate_comp_ofBase (hA : IsJetAction A) :
    (unipotentTranslate D b hA.isAlgebraCoaction).comp (ofBase H R m).hom =
      (IsScalarTower.toAlgHom k (jetBase H R m) _).comp (ofBase H R m).hom := by
  let j := IsScalarTower.toAlgHom k (jetBase H R m) (MvPolynomial {i // b.IsPos i} (jetBase H R m))
  let n := unipotentPointOver D b (jetBase H R m)
  refine AlgHom.ext fun r ↦ ?_
  have h : jetCoordinate (m := m) r 0 (1 : H) = (ofBase H R m).hom r := by
    simp [jetCoordinate, JetAlgebra.coordinate_one hm]
  refine (congrArg (unipotentTranslate D b hA.isAlgebraCoaction) h.symm).trans ?_
  refine (congrArg (Algebra.TensorProduct.productMap j n.toAlgHom)
    (hA.coact_jetCoordinate r 1 0)).trans ?_
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, h]
  refine (Algebra.TensorProduct.productMap_apply_tmul j n.toAlgHom _ _).trans ?_
  rw [map_one, mul_one]
  rfl

/-- The values of a product of points. -/
theorem toAlgHom_pointsMap_mul {Z W : Type u} [CommRing Z] [Algebra k Z] [CommRing W] [Algebra k W]
    (j : Z →ₐ[k] W) (x : Points k H Z) (n : Points k H W) {f : H →ₗ[k] Z}
    (hf : ∀ a, f a = x.toAlgHom a) (a : H) :
    (HopfAlgebra.pointsMap k H j x * n).toAlgHom a =
      Algebra.TensorProduct.productMap j n.toAlgHom (f.rTensor H (Coalgebra.comul a)) := by
  refine (AlgHom.convMul_apply (HopfAlgebra.pointsMap k H j x : WithConv (H →ₐ[k] W)) _ a).trans ?_
  induction Coalgebra.comul (R := k) a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul y z =>
    rw [LinearMap.rTensor_tmul, hf]
    exact (Algebra.TensorProduct.lift_tmul _ _ _ y z).trans
      (Algebra.TensorProduct.productMap_apply_tmul j n.toAlgHom _ _).symm

include hm in
/-- The jets of translates of an arc. -/
theorem IsJetAction.pointsMap_centre_jetArc [Algebra.FormallySmooth k H] (hA : IsJetAction A) :
    HopfAlgebra.pointsMap k H (PointFibre.centre (MvPolynomial {i // b.IsPos i} (jetBase H R m)))
        (jetArc ((unipotentTranslate D b hA.isAlgebraCoaction).comp (ofJets H R m))) =
      HopfAlgebra.pointsMap k H (IsScalarTower.toAlgHom k (jetBase H R m) _)
        (HopfAlgebra.pointsMap k H (PointFibre.centre (jetBase H R m)) (jetArc (ofJets H R m))) *
          unipotentPointOver D b (jetBase H R m) := by
  have h {S : Type u} [CommRing S] [Algebra k S] (φ : JetAlgebra k H m →ₐ[k] S) (a : H) :
      (HopfAlgebra.pointsMap k H (PointFibre.centre S) (jetArc φ)).toAlgHom a =
        φ (JetAlgebra.coordinate a 0) :=
    (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans (coeff_jetArc φ a hm)
  have h' (a : H) : jetCoordinate (m := m) (1 : R) 0 a =
      ofJets H R m (JetAlgebra.coordinate a 0) := by simp [jetCoordinate]
  refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ (h _ a).trans ?_)
  refine Eq.trans ?_ (toAlgHom_pointsMap_mul (IsScalarTower.toAlgHom k (jetBase H R m) _) _ _
    (fun a ↦ (h' a).trans (h (ofJets H R m) a).symm) a).symm
  exact (congrArg (unipotentTranslate D b hA.isAlgebraCoaction) (h' a).symm).trans
    (congrArg (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k (jetBase H R m) _)
      (unipotentPointOver D b (jetBase H R m)).toAlgHom) (hA.coact_jetCoordinate 1 a 0))

end Jets

section Integrals

variable [IsAlgClosed k] [CharZero k] [Algebra.Smooth k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {ι Λ : Type u} [Finite ι] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} (D : CellDatum k H ι Λ (Λ →+ ℤ)) [D.P.IsReduced]
  (F : RootDecomposition P.torus D.P) (hroot : D.root = F.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) (b : D.P.Base)
  (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {b' : D.P.Base} (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
  {μ : Λ →+ ℤ} (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ) {R : CommAlgCat.{u} k} {m : ℕ}
  (hm : 0 < m) [Algebra.Smooth k (jetBase H R m)] {C : Type*} [Category* C]
  (M : LoopValues k H R C) {A : RightComodule k H (jetBase H R m)} (hA : IsJetAction A)

include hroot hev htor hpos hb' hμ hm in
/-- **The unipotent integral of the inner integrals** is an integral over the unipotent radical. -/
theorem nonempty_jetIntegral_unipotentIntegral :
    Nonempty (jetIntegral m M D b μ ⋙ unipotentIntegral D b hA.isAlgebraCoaction ≅
      M.orbitIntegral D b (fun _ ↦ -1) μ ((IsScalarTower.toAlgHom k (jetBase H R m)
          (MvPolynomial {i // b.IsPos i} (jetBase H R m))).comp (ofBase H R m).hom)
          (HopfAlgebra.pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (jetBase H R m) _))
            (ArcGroup.toLoopGroup k H _ (jetArc (ofJets H R m))) *
              D.rootProduct b fun i ↦ HahnSeries.C (MvPolynomial.X i)) ⋙
        exponentialTwist (∑ i : b.support, MvPolynomial.X ⟨i, b.isPos_of_mem_support i.2⟩) ⋙
          directImage (IsScalarTower.toAlgHom k (jetBase H R m) _)) := by
  let Z := jetBase H R m
  let W := MvPolynomial {i // b.IsPos i} Z
  let j : Z →ₐ[k] W := IsScalarTower.toAlgHom k Z W
  let q : Z →ₐ[k] W := unipotentTranslate D b hA.isAlgebraCoaction
  let c : ArcGroup k H W := jetArc (q.comp (ofJets H R m))
  let n : ArcGroup k H W := HopfAlgebra.pointsMap k H
    (IsScalarTower.toAlgHom k W (PowerSeries W)) (unipotentPointOver D b Z)
  let u : ArcGroup k H W := HopfAlgebra.pointsMap k H (PowerSeries.mapAlgHom j)
    (jetArc (ofJets H R m))
  have hn : HopfAlgebra.pointsMap k H (PointFibre.centre W) n = unipotentPointOver D b Z := by
    have h : (PointFibre.centre W).comp (IsScalarTower.toAlgHom k W (PowerSeries W)) =
      AlgHom.id k W := AlgHom.ext fun x ↦ PowerSeries.constantCoeff_C x
    refine (pointsMap_pointsMap _ _ _).trans ?_
    rw [h]
    exact Points.toAlgHom_injective (AlgHom.ext fun _ ↦ rfl)
  have hc : D.IsIwahoriArc b' ((u * n)⁻¹ * c) := D.isIwahoriArc_of_centre b' fun ψ ↦ by
    have h : HopfAlgebra.pointsMap k H (PointFibre.centre W) c =
        HopfAlgebra.pointsMap k H (PointFibre.centre W) (u * n) := by
      rw [map_mul, hn, HopfAlgebra.pointsMap_centre]
      exact hA.pointsMap_centre_jetArc D b hm
    rw [map_mul, map_inv, h, inv_mul_cancel, map_one, map_one]
    exact one_mem _
  obtain ⟨i₁⟩ := nonempty_unipotentIntegral_iso_translate D b hA.isAlgebraCoaction
  obtain ⟨i₂⟩ := nonempty_orbitIntegral_pullback M D b (fun _ ↦ -1) μ (ofBase H R m).hom
    (ArcGroup.toLoopGroup k H _ (jetArc (ofJets H R m))) q
  obtain ⟨i₃⟩ := nonempty_orbitIntegral_iso D F hroot hev htor b hpos hb' hμ hc M
    (j.comp (ofBase H R m).hom) (ArcGroup.toLoopGroup k H W (u * n))
  have h₁ : HopfAlgebra.pointsMap k H (mapCoeffAlgHom q) (ArcGroup.toLoopGroup k H Z
      (jetArc (ofJets H R m))) = ArcGroup.toLoopGroup k H W (u * n) *
        ArcGroup.toLoopGroup k H W ((u * n)⁻¹ * c) := by
    rw [← map_mul, mul_inv_cancel_left]
    exact congr($((arcGroupToLoopGroup k H).naturality (CommAlgCat.ofHom q)) _).symm.trans
      (congrArg (ArcGroup.toLoopGroup k H W) (map_jetArc _ q))
  have h₂ : ArcGroup.toLoopGroup k H W (u * n) = HopfAlgebra.pointsMap k H (mapCoeffAlgHom j)
      (ArcGroup.toLoopGroup k H _ (jetArc (ofJets H R m))) *
        D.rootProduct b fun i ↦ HahnSeries.C (MvPolynomial.X i) := by
    rw [map_mul, toLoopGroup_unipotentPoint D b Z]
    exact congrArg (· * _) congr($((arcGroupToLoopGroup k H).naturality (CommAlgCat.ofHom j)) _)
  rw [hA.unipotentTranslate_comp_ofBase D b hm, h₁] at i₂
  rw [h₂] at i₂ i₃
  exact ⟨Functor.isoWhiskerLeft (jetIntegral m M D b μ) i₁ ≪≫
    Functor.isoWhiskerRight (i₂ ≪≫ i₃) (exponentialTwist _ ⋙ directImage j)⟩

end Integrals

end SatakeTheory.MainEquivalence

end
