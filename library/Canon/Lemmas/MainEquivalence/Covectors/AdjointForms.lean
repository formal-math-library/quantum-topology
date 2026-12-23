import Canon.Lemmas.MainEquivalence.Connected.VersalClasses
import Canon.Lemmas.MainEquivalence.Covectors.TangentVectors
import Canon.Lemmas.MainEquivalence.Covectors.TorsorDerivations

/-!
# Linear forms on the classes of first order deformations

A covector of the stack of torsors on a curve is given over two charts: by a linear form on the
vertical derivations over the overlap that kills those which extend to one of the charts. Its value
on a tangent vector of the parameters of a family is the value on the Kodaira–Spencer class.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm`: these linear forms.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.onTangentVectors`: the values on tangent
  vectors.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isLiftDifference`: each tangent vector has a
  Kodaira–Spencer class.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.onTangentVectors_eq`: its value.
-/

noncomputable section

open HopfAlgebra TensorProduct RightComodule
open ClassicalLanglands.Picard (TwoChartCurve)
open DerivedGeometry (tangentVectors)
open SatakeTheory.CoarseFunctor

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P : AffineTorsor k H B}

/-- An equivariant derivation over the zero derivation of the base is vertical. -/
theorem exists_vertical_eq {χ : B →ₐ[k] B} {i : Hom χ P P} (hi : ∀ a, i.toAlgHom a = a)
    {δ : P →ₗ[k] P} (h : IsTorsorDerivation i 0 δ) : ∃ κ : P.vertical, ∀ a, κ.1 a = δ a :=
  ⟨⟨Derivation.mk' { δ with
      map_smul' := fun b a ↦ by
        refine (congrArg δ (Algebra.smul_def b a)).trans ((h.leibniz _ _).trans ?_)
        rw [h.apply_algebraMap, LinearMap.zero_apply, map_zero, mul_zero, add_zero, hi]
        exact (Algebra.smul_def b (δ a)).symm } fun a b ↦ (h.leibniz a b).trans (by
          rw [hi, hi]; rfl), h.isEquivariant⟩, fun _ ↦ rfl⟩

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
  {T₀ : TwoChartTorsor H C R} {T : TwoChartTorsor H C R'} {δ : R →ₗ[k] R'}

/-- The extension of a tangent vector of the parameters to the functions on a chart. -/
theorem rTensor_mul_of_leibniz (hδ : ∀ a b, δ (a * b) = f a * δ b + f b * δ a) (A : Type u)
    [CommRing A] [Algebra k A] (x y : R ⊗[k] A) : δ.rTensor A (x * y) =
      Algebra.TensorProduct.map f (AlgHom.id k A) x * δ.rTensor A y +
        Algebra.TensorProduct.map f (AlgHom.id k A) y * δ.rTensor A x := by
  induction x with
  | zero => simp
  | add x x' hx hx' =>
    simp only [add_mul, map_add, hx, hx', mul_add]
    abel
  | tmul r a =>
    induction y with
    | zero => simp
    | add y y' hy hy' =>
      simp only [mul_add, map_add, hy, hy', add_mul]
      abel
    | tmul s b => simp [hδ, TensorProduct.add_tmul, mul_comm b a]

/-- **Each tangent vector of the parameters has a Kodaira–Spencer class.** -/
theorem exists_isLiftDifference [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (h : Hom f T₀ T)
    (hδ : ∀ a b, δ (a * b) = f a * δ b + f b * δ a) : ∃ κ, IsLiftDifference h δ κ := by
  obtain ⟨d₀, h₀⟩ := IsTorsorDerivation.exists_along hμ h.hom₀ (rTensor_mul_of_leibniz hδ C.A₀)
  obtain ⟨d₁, h₁⟩ := IsTorsorDerivation.exists_along hμ h.hom₁ (rTensor_mul_of_leibniz hδ C.A₁)
  have hres (A : Type u) [CommRing A] [Algebra k A] (i : A →ₐ[k] C.A) (b : R ⊗[k] A) :
      δ.rTensor C.A (Algebra.TensorProduct.map (AlgHom.id k R) i b) =
        Algebra.TensorProduct.map (AlgHom.id k R') i (δ.rTensor A b) := by
    induction b with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp
  obtain ⟨e₀, he₀, hι₀⟩ := (h₀.postcomp (g' := T.ι₀) (e := T.ι₀.comp h.hom₀ fun _ ↦ rfl)
    fun _ ↦ rfl).exists_extend_along T₀.ι₀ (χ' := ((C.res₀ R').restrictScalars k).comp
      (Algebra.TensorProduct.map f (AlgHom.id k C.A₀))) (e := h.homOverlap)
      (fun b ↦ (map_res C.i₀ f b).symm) (fun a ↦ (hom_map_ι₀ h a).symm)
      (rTensor_mul_of_leibniz hδ C.A) (hres C.A₀ C.i₀)
  obtain ⟨e₁, he₁, hι₁⟩ := (h₁.postcomp (g' := T.ι₁) (e := T.ι₁.comp h.hom₁ fun _ ↦ rfl)
    fun _ ↦ rfl).exists_extend_along T₀.ι₁ (χ' := ((C.res₁ R').restrictScalars k).comp
      (Algebra.TensorProduct.map f (AlgHom.id k C.A₁))) (e := h.homOverlap)
      (fun b ↦ (map_res C.i₁ f b).symm) (fun a ↦ (hom_map_ι₁ h a).symm)
      (rTensor_mul_of_leibniz hδ C.A) (hres C.A₁ C.i₁)
  have he := he₁.sub he₀
  rw [sub_self] at he
  obtain ⟨ε, hε, hεh⟩ := he.exists_extend_along h.homOverlap (e := (Hom.id T).homOverlap)
    (fun b ↦ by simp) (fun a ↦ rfl) (d' := 0) (by simp) (by simp)
  obtain ⟨κ, hκ⟩ := AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) hε
  refine ⟨κ, hδ, d₀, d₁, e₀, h₀, h₁, he₀, hι₀, fun a ↦ ?_⟩
  rw [hκ, ← hom_map_ι₁]
  refine (congrArg (e₀ (T₀.ι₁.toAlgHom a) + ·) (hεh (T₀.ι₁.toAlgHom a))).trans ?_
  rw [LinearMap.sub_apply, add_sub_cancel, hι₁]
  rfl

/-- Vertical derivations that extend to the first chart are classes of trivial deformations. -/
theorem isLiftDifference_of_extends₀ (h : Hom f T₀ T) {κ : T.P.vertical} {κ₀ : T.P₀.vertical}
    (hκ : ∀ a, κ.1 (T.ι₀.toAlgHom a) = T.ι₀.toAlgHom (κ₀.1 a)) : IsLiftDifference h 0 κ := by
  have h₀ := isTorsorDerivation_vertical h.hom₀ (-κ₀)
  have h₂ := isTorsorDerivation_vertical h.homOverlap (-κ)
  rw [← LinearMap.rTensor_zero] at h₀ h₂
  refine ⟨by simp, _, 0, _, h₀, by simpa using IsTorsorDerivation.zero h.hom₁, h₂, fun a ↦ ?_,
    fun a ↦ ?_⟩
  · show -κ.1 (h.map (T₀.ι₀.toAlgHom a)) = T.ι₀.toAlgHom (-κ₀.1 (h.map₀ a))
    rw [hom_map_ι₀, hκ, map_neg]
  · show -κ.1 (h.map (T₀.ι₁.toAlgHom a)) + κ.1 (T.ι₁.toAlgHom (h.map₁ a)) = _
    rw [hom_map_ι₁, neg_add_cancel, LinearMap.zero_apply, map_zero]

/-- Vertical derivations that extend to the second chart are classes of trivial deformations. -/
theorem isLiftDifference_of_extends₁ (h : Hom f T₀ T) {κ : T.P.vertical} {κ₁ : T.P₁.vertical}
    (hκ : ∀ a, κ.1 (T.ι₁.toAlgHom a) = T.ι₁.toAlgHom (κ₁.1 a)) : IsLiftDifference h 0 κ := by
  have h₁ := isTorsorDerivation_vertical h.hom₁ κ₁
  rw [← LinearMap.rTensor_zero] at h₁
  exact ⟨by simp, 0, _, 0, by simpa using IsTorsorDerivation.zero h.hom₀, h₁,
    by simpa using IsTorsorDerivation.zero h.homOverlap, by simp, fun a ↦ (zero_add _).trans (hκ _)⟩

/-- A linear form on the vertical derivations over the overlap that kills those which extend to one
of the charts. -/
@[ext]
structure AdjointForm (T : TwoChartTorsor H C R) where
  /-- The linear form. -/
  toFun : T.P.vertical →+ R
  protected map_smul (r : R) (κ : T.P.vertical) : toFun ((r ⊗ₜ[k] (1 : C.A)) • κ) = r * toFun κ
  eq_zero₀ {κ : T.P.vertical} {κ₀ : T.P₀.vertical}
    (h : ∀ a, κ.1 (T.ι₀.toAlgHom a) = T.ι₀.toAlgHom (κ₀.1 a)) : toFun κ = 0
  eq_zero₁ {κ : T.P.vertical} {κ₁ : T.P₁.vertical}
    (h : ∀ a, κ.1 (T.ι₁.toAlgHom a) = T.ι₁.toAlgHom (κ₁.1 a)) : toFun κ = 0

namespace AdjointForm

variable (l : AdjointForm T) {h : Hom f T₀ T} {κ κ' : T.P.vertical}

/-- The form kills the classes of trivial deformations. -/
theorem eq_zero (hκ : IsLiftDifference h 0 κ) : l.toFun κ = 0 := by
  obtain ⟨-, d₀, d₁, d, h₀, h₁, h₂, hι₀, hι₁⟩ := hκ
  rw [LinearMap.rTensor_zero] at h₀ h₁ h₂
  obtain ⟨δ₀, hδ₀, hh₀⟩ := h₀.exists_extend_along h.hom₀ (e := (Hom.id T).hom₀)
    (fun b ↦ by simp) (fun a ↦ rfl) (d' := 0) (by simp) (by simp)
  obtain ⟨δ₁, hδ₁, hh₁⟩ := h₁.exists_extend_along h.hom₁ (e := (Hom.id T).hom₁)
    (fun b ↦ by simp) (fun a ↦ rfl) (d' := 0) (by simp) (by simp)
  obtain ⟨ε, hε, hh⟩ := h₂.exists_extend_along h.homOverlap (e := (Hom.id T).homOverlap)
    (fun b ↦ by simp) (fun a ↦ rfl) (d' := 0) (by simp) (by simp)
  obtain ⟨κ₀, hκ₀⟩ := AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) hδ₀
  obtain ⟨κ₁, hκ₁⟩ := AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) hδ₁
  obtain ⟨κ', hκ'⟩ := AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) hε
  have e₀ := (isTorsorDerivation_vertical T.ι₀ κ').ext_of_apply h.hom₀
    ((isTorsorDerivation_vertical (AffineTorsor.Hom.id T.P₀) κ₀).postcomp (g' := T.ι₀) (e := T.ι₀)
      fun _ ↦ rfl) fun a ↦ ?_
  have e₁ := (isTorsorDerivation_vertical T.ι₁ (κ' + κ)).ext_of_apply h.hom₁
    ((isTorsorDerivation_vertical (AffineTorsor.Hom.id T.P₁) κ₁).postcomp (g' := T.ι₁) (e := T.ι₁)
      fun _ ↦ rfl) fun a ↦ ?_
  · have h' := l.eq_zero₁ (κ := κ' + κ) (κ₁ := κ₁) fun a ↦ DFunLike.congr_fun e₁ a
    have h'' := l.eq_zero₀ (κ := κ') (κ₀ := κ₀) fun a ↦ DFunLike.congr_fun e₀ a
    rwa [map_add, h'', zero_add] at h'
  · show κ'.1 (T.ι₁.toAlgHom (h.map₁ a)) + κ.1 (T.ι₁.toAlgHom (h.map₁ a)) =
      T.ι₁.toAlgHom (κ₁.1 (h.map₁ a))
    rw [hκ₁, ← hom_map_ι₁, hκ']
    exact (congrArg₂ (· + ·) (hh _) (congrArg κ.1 (hom_map_ι₁ h a))).trans
      ((hι₁ a).trans (congrArg T.ι₁.toAlgHom (hh₁ a).symm))
  · show κ'.1 (T.ι₀.toAlgHom (h.map₀ a)) = T.ι₀.toAlgHom (κ₀.1 (h.map₀ a))
    rw [hκ₀, ← hom_map_ι₀, hκ']
    exact (hh _).trans ((hι₀ a).trans (congrArg T.ι₀.toAlgHom (hh₀ a).symm))

/-- The value on a class depends only on the tangent vector. -/
theorem eq_of_isLiftDifference (hκ : IsLiftDifference h δ κ) (hκ' : IsLiftDifference h δ κ') :
    l.toFun κ = l.toFun κ' := by
  have h' := hκ.sub hκ'
  rw [sub_self] at h'
  rw [← sub_eq_zero, ← map_sub, l.eq_zero h']

variable [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (h)

/-- **The value of a form on a tangent vector of the parameters** is the value on its class. -/
def onTangentVectors : tangentVectors f →ₗ[R'] R' where
  toFun D := l.toFun (exists_isLiftDifference hμ h D.2).choose
  map_add' D E := by
    rw [← map_add]
    exact l.eq_of_isLiftDifference (exists_isLiftDifference hμ h (D + E).2).choose_spec
      ((exists_isLiftDifference hμ h D.2).choose_spec.add
        (exists_isLiftDifference hμ h E.2).choose_spec)
  map_smul' c D := by
    rw [RingHom.id_apply, smul_eq_mul, ← l.map_smul]
    exact l.eq_of_isLiftDifference (exists_isLiftDifference hμ h (c • D).2).choose_spec
      ((exists_isLiftDifference hμ h D.2).choose_spec.smul c)

variable {h}

/-- Its value. -/
theorem onTangentVectors_eq {D : tangentVectors f} (hκ : IsLiftDifference h D.1 κ) :
    l.onTangentVectors h hμ D = l.toFun κ :=
  l.eq_of_isLiftDifference (exists_isLiftDifference hμ h D.2).choose_spec hκ

end AdjointForm

end ClassicalLanglands.BunG.TwoChartTorsor
