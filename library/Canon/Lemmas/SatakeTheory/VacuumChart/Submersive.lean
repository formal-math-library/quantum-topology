import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Lifting
import Canon.Lemmas.SatakeTheory.VacuumChart.Rows

/-!
# Submersive families lift along thickenings

A family of torsors on a curve is submersive if every vertical derivation over the overlap is the
difference of extensions of lifts of one derivation of the parameters to the two charts, that is if
the Kodaira–Spencer map is onto. If the parameters are smooth, maps from a submersive family to a
family lift along square-zero thickenings of the latter.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsSubmersive`

## Main results

* `SatakeTheory.CoarseFunctor.IsSubmersive.exists_lift`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A map of torsors moved by an equivariant derivation whose values have products zero. -/
def IsTorsorDerivation.addHom {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {ψ ψ' : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    {g : AffineTorsor.Hom ψ P P'} {d : B →ₗ[k] B'} {δ : P →ₗ[k] P'} (h : IsTorsorDerivation g d δ)
    (hδ : ∀ a b, δ a * δ b = 0) (hψ : ∀ b, ψ' b = ψ b + d b) : AffineTorsor.Hom ψ' P P' where
  toAlgHom := AlgHom.ofLinearMap (g.toAlgHom.toLinearMap + δ)
    (by
      have := h.leibniz 1 1
      simp only [mul_one, map_one, one_mul] at this
      simpa using this)
    fun a b ↦ by
      simp only [LinearMap.add_apply, AlgHom.toLinearMap_apply, map_mul, h.leibniz]
      linear_combination -hδ a b
  isEquivariant := by
    show P.coaction.IsEquivariant P'.coaction (g.toAlgHom.toLinearMap + δ)
    exact LinearMap.ext fun a ↦ by
      simp only [LinearMap.comp_apply, LinearMap.rTensor_add, LinearMap.add_apply, map_add,
        ← g.isEquivariant.apply, ← h.isEquivariant.apply]
  map_algebraMap b := by
    simp [g.map_algebraMap, h.apply_algebraMap, hψ]

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

/-- Derivations `e₀`, `e₁` of a family over the overlap extend lifts of the derivation `D` of the
parameters to the first and to the second chart. -/
structure ExtendChartLifts (T : TwoChartTorsor H C R) (D : Derivation k R R)
    (e₀ e₁ : Module.End k T.P) : Prop where
  isDerivation₀ :
    IsTorsorDerivation (TwoChartTorsor.Hom.id T).homOverlap ((D : R →ₗ[k] R).rTensor C.A) e₀
  isDerivation₁ :
    IsTorsorDerivation (TwoChartTorsor.Hom.id T).homOverlap ((D : R →ₗ[k] R).rTensor C.A) e₁
  exists₀ : ∃ d : Module.End k T.P₀,
    IsTorsorDerivation (TwoChartTorsor.Hom.id T).hom₀ ((D : R →ₗ[k] R).rTensor C.A₀) d ∧
      ∀ a, e₀ (T.ι₀.toAlgHom a) = T.ι₀.toAlgHom (d a)
  exists₁ : ∃ d : Module.End k T.P₁,
    IsTorsorDerivation (TwoChartTorsor.Hom.id T).hom₁ ((D : R →ₗ[k] R).rTensor C.A₁) d ∧
      ∀ a, e₁ (T.ι₁.toAlgHom a) = T.ι₁.toAlgHom (d a)

/-- **A submersive family**: every vertical derivation over the overlap is the difference of
extensions of lifts of one derivation of the parameters to the two charts. -/
def IsSubmersive (T : TwoChartTorsor H C R) : Prop :=
  ∀ η ∈ verticalDerivations T.P, ∃ D e₀ e₁, ExtendChartLifts T D e₀ e₁ ∧ e₀ - e₁ = η

/-- The parameters on the first chart and on the overlap. -/
theorem apply_ι₀_paramHom (T : TwoChartTorsor H C R) (r : R) :
    T.ι₀.toAlgHom (paramHom T.P₀ r) = paramHom T.P r :=
  (T.ι₀.map_algebraMap _).trans (congrArg (algebraMap _ T.P) (by simp))

/-- The parameters on the second chart and on the overlap. -/
theorem apply_ι₁_paramHom (T : TwoChartTorsor H C R) (r : R) :
    T.ι₁.toAlgHom (paramHom T.P₁ r) = paramHom T.P r :=
  (T.ι₁.map_algebraMap _).trans (congrArg (algebraMap _ T.P) (by simp))

section Lift

variable {B B₀ : Type u} [CommRing B] [Algebra k B] [CommRing B₀] [Algebra k B₀] {φ : R →ₐ[k] B}
  {π : B →ₐ[k] B₀} {T : TwoChartTorsor H C R} {E : TwoChartTorsor H C B}
  {E₀ : TwoChartTorsor H C B₀}

/-- Derivations along maps of torsors to a family over a thickening, with values that vanish modulo
the thickening, over one derivation of the parameters. -/
structure IsCorrection (p : TwoChartTorsor.Hom π E E₀)
    (f₀ : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)) T.P₀ E.P₀)
    (f₁ : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁)) T.P₁ E.P₁)
    (g₀ g₁ : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k C.A)) T.P E.P)
    (D : R →ₗ[k] B) (δ₀ : T.P₀ →ₗ[k] E.P₀) (δ₁ : T.P₁ →ₗ[k] E.P₁) (ε₀ ε₁ : T.P →ₗ[k] E.P) :
    Prop where
  leibniz : ∀ a b, D (a * b) = φ a * D b + φ b * D a
  isDerivation₀ : IsTorsorDerivation f₀ (D.rTensor C.A₀) δ₀
  isDerivation₁ : IsTorsorDerivation f₁ (D.rTensor C.A₁) δ₁
  isDerivationOverlap₀ : IsTorsorDerivation g₀ (D.rTensor C.A) ε₀
  isDerivationOverlap₁ : IsTorsorDerivation g₁ (D.rTensor C.A) ε₁
  map_ι₀ : ∀ a, ε₀ (T.ι₀.toAlgHom a) = E.ι₀.toAlgHom (δ₀ a)
  map_ι₁ : ∀ a, ε₁ (T.ι₁.toAlgHom a) = E.ι₁.toAlgHom (δ₁ a)
  apply_eq_zero : ∀ r, π (D r) = 0
  apply_eq_zero₀ : ∀ a, p.map₀ (δ₀ a) = 0
  apply_eq_zero₁ : ∀ a, p.map₁ (δ₁ a) = 0
  apply_eq_zeroOverlap : ∀ a, p.map (ε₀ a) = 0

namespace IsCorrection

variable {p : TwoChartTorsor.Hom π E E₀}
    {f₀ : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)) T.P₀ E.P₀}
    {f₁ : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁)) T.P₁ E.P₁}
    {g₀ g₁ : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k C.A)) T.P E.P}

variable (p f₀ f₁ g₀ g₁) in
theorem zero : IsCorrection p f₀ f₁ g₀ g₁ 0 0 0 0 0 where
  leibniz a b := by simp
  isDerivation₀ := by simpa using IsTorsorDerivation.zero f₀
  isDerivation₁ := by simpa using IsTorsorDerivation.zero f₁
  isDerivationOverlap₀ := by simpa using IsTorsorDerivation.zero g₀
  isDerivationOverlap₁ := by simpa using IsTorsorDerivation.zero g₁
  map_ι₀ a := by simp
  map_ι₁ a := by simp
  apply_eq_zero r := by simp
  apply_eq_zero₀ a := by simp
  apply_eq_zero₁ a := by simp
  apply_eq_zeroOverlap a := by simp

theorem add {D D' : R →ₗ[k] B} {δ₀ δ₀' : T.P₀ →ₗ[k] E.P₀} {δ₁ δ₁' : T.P₁ →ₗ[k] E.P₁}
    {ε₀ ε₁ ε₀' ε₁' : T.P →ₗ[k] E.P} (h : IsCorrection p f₀ f₁ g₀ g₁ D δ₀ δ₁ ε₀ ε₁)
    (h' : IsCorrection p f₀ f₁ g₀ g₁ D' δ₀' δ₁' ε₀' ε₁') :
    IsCorrection p f₀ f₁ g₀ g₁ (D + D') (δ₀ + δ₀') (δ₁ + δ₁') (ε₀ + ε₀') (ε₁ + ε₁') where
  leibniz a b := by
    simp only [LinearMap.add_apply, h.leibniz, h'.leibniz]
    ring
  isDerivation₀ := by rw [LinearMap.rTensor_add]; exact h.isDerivation₀.add h'.isDerivation₀
  isDerivation₁ := by rw [LinearMap.rTensor_add]; exact h.isDerivation₁.add h'.isDerivation₁
  isDerivationOverlap₀ := by
    rw [LinearMap.rTensor_add]
    exact h.isDerivationOverlap₀.add h'.isDerivationOverlap₀
  isDerivationOverlap₁ := by
    rw [LinearMap.rTensor_add]
    exact h.isDerivationOverlap₁.add h'.isDerivationOverlap₁
  map_ι₀ a := by simp [h.map_ι₀, h'.map_ι₀]
  map_ι₁ a := by simp [h.map_ι₁, h'.map_ι₁]
  apply_eq_zero r := by simp [h.apply_eq_zero, h'.apply_eq_zero]
  apply_eq_zero₀ a := by simp [h.apply_eq_zero₀, h'.apply_eq_zero₀]
  apply_eq_zero₁ a := by simp [h.apply_eq_zero₁, h'.apply_eq_zero₁]
  apply_eq_zeroOverlap a := by simp [h.apply_eq_zeroOverlap, h'.apply_eq_zeroOverlap]

/-- The chart lifts of a derivation of the parameters, followed by the maps and multiplied by an
element of the thickening. -/
theorem of_extendChartLifts {i : B} (hi : π i = 0) {D : Derivation k R R} {e₀ e₁ : Module.End k T.P}
    (h : ExtendChartLifts T D e₀ e₁)
    (hf₀ : ∀ a, g₀.toAlgHom (T.ι₀.toAlgHom a) = E.ι₀.toAlgHom (f₀.toAlgHom a))
    (hf₁ : ∀ a, g₁.toAlgHom (T.ι₁.toAlgHom a) = E.ι₁.toAlgHom (f₁.toAlgHom a)) :
    ∃ D' δ₀ δ₁, IsCorrection p f₀ f₁ g₀ g₁ D' δ₀ δ₁
      (paramHom E.P i • g₀.toAlgHom.toLinearMap ∘ₗ e₀)
      (paramHom E.P i • g₁.toAlgHom.toLinearMap ∘ₗ e₁) := by
  obtain ⟨d₀, hd₀, hr₀⟩ := h.exists₀
  obtain ⟨d₁, hd₁, hr₁⟩ := h.exists₁
  have key (A : Type u) [CommRing A] [Algebra k A] :
      (i ⊗ₜ[k] (1 : A)) • (Algebra.TensorProduct.map φ (AlgHom.id k A)).toLinearMap ∘ₗ
        (D : R →ₗ[k] R).rTensor A = (i • φ.toLinearMap ∘ₗ (D : R →ₗ[k] R)).rTensor A := by
    ext a b
    simp
  refine ⟨i • φ.toLinearMap ∘ₗ (D : R →ₗ[k] R), paramHom E.P₀ i • f₀.toAlgHom.toLinearMap ∘ₗ d₀,
    paramHom E.P₁ i • f₁.toAlgHom.toLinearMap ∘ₗ d₁, ?_, ?_, ?_, ?_, ?_, fun a ↦ ?_, fun a ↦ ?_,
    fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · intro a b
    simp
    ring
  · rw [← key]
    exact (hd₀.postcomp (g' := f₀) fun _ ↦ rfl).smul _
  · rw [← key]
    exact (hd₁.postcomp (g' := f₁) fun _ ↦ rfl).smul _
  · rw [← key]
    exact (h.isDerivation₀.postcomp (g' := g₀) fun _ ↦ rfl).smul _
  · rw [← key]
    exact (h.isDerivation₁.postcomp (g' := g₁) fun _ ↦ rfl).smul _
  · show paramHom E.P i * g₀.toAlgHom (e₀ (T.ι₀.toAlgHom a)) =
      E.ι₀.toAlgHom (paramHom E.P₀ i * f₀.toAlgHom (d₀ a))
    rw [hr₀, hf₀, map_mul, apply_ι₀_paramHom]
  · show paramHom E.P i * g₁.toAlgHom (e₁ (T.ι₁.toAlgHom a)) =
      E.ι₁.toAlgHom (paramHom E.P₁ i * f₁.toAlgHom (d₁ a))
    rw [hr₁, hf₁, map_mul, apply_ι₁_paramHom]
  · show π (i * φ (D a)) = 0
    rw [map_mul, hi, zero_mul]
  · show p.map₀ (paramHom E.P₀ i * f₀.toAlgHom (d₀ a)) = 0
    rw [map_mul, show p.map₀ (paramHom E.P₀ i) = _ from p.hom₀.apply_paramHom i, hi, map_zero,
      zero_mul]
  · show p.map₁ (paramHom E.P₁ i * f₁.toAlgHom (d₁ a)) = 0
    rw [map_mul, show p.map₁ (paramHom E.P₁ i) = _ from p.hom₁.apply_paramHom i, hi, map_zero,
      zero_mul]
  · show p.map (paramHom E.P i * g₀.toAlgHom (e₀ a)) = 0
    rw [map_mul, show p.map (paramHom E.P i) = _ from p.homOverlap.apply_paramHom i, hi, map_zero,
      zero_mul]

end IsCorrection

/-- **Maps from a submersive family lift along square-zero thickenings.** -/
theorem IsSubmersive.exists_lift [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    [Algebra.FormallySmooth k R] (hT : IsSubmersive T) (p : TwoChartTorsor.Hom π E E₀)
    (hπ : Function.Surjective π) (hsq : RingHom.ker π.toRingHom ^ 2 = ⊥) {φ₀ : R →ₐ[k] B₀}
    (f : TwoChartTorsor.Hom φ₀ T E₀) :
    ∃ (φ : R →ₐ[k] B) (F : TwoChartTorsor.Hom φ T E), π.comp φ = φ₀ ∧ (p.comp F).maps = f.maps := by
  obtain ⟨φ, hφ⟩ : ∃ φ : R →ₐ[k] B, π.comp φ = φ₀ :=
    ⟨_, Algebra.FormallySmooth.comp_liftOfSurjective φ₀ π hπ ⟨2, hsq⟩⟩
  have hχ (A : Type u) [CommRing A] [Algebra k A] (x : R ⊗[k] A) :
      Algebra.TensorProduct.map φ₀ (AlgHom.id k A) x = Algebra.TensorProduct.map π (AlgHom.id k A)
        (Algebra.TensorProduct.map φ (AlgHom.id k A) x) := by
    rw [← hφ, ← AlgHom.comp_apply (Algebra.TensorProduct.map π _), ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id]
  obtain ⟨f₀, hf₀⟩ := p.hom₀.exists_lift hμ (TwoChartTorsor.surjective_map_id hπ _)
    (TwoChartTorsor.ker_map_id_sq hπ hsq _) (hχ C.A₀) f.hom₀
  obtain ⟨f₁, hf₁⟩ := p.hom₁.exists_lift hμ (TwoChartTorsor.surjective_map_id hπ _)
    (TwoChartTorsor.ker_map_id_sq hπ hsq _) (hχ C.A₁) f.hom₁
  -- the two extensions to the overlap
  let res (A : Type u) [CommRing A] [Algebra k A] (i : A →ₐ[k] C.A) (x : R ⊗[k] A) :
      Algebra.TensorProduct.map φ (AlgHom.id k C.A)
          (Algebra.TensorProduct.map (AlgHom.id k R) i x) =
        Algebra.TensorProduct.map (AlgHom.id k B) i
          (Algebra.TensorProduct.map φ (AlgHom.id k A) x) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp
  let g₀ := T.ι₀.extend (χ := Algebra.TensorProduct.map φ (AlgHom.id k C.A))
    (χ' := ((C.res₀ B).restrictScalars k).comp (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀)))
    (fun b ↦ (res C.A₀ C.i₀ b).symm) (E.ι₀.comp f₀ fun _ ↦ rfl)
  let g₁ := T.ι₁.extend (χ := Algebra.TensorProduct.map φ (AlgHom.id k C.A))
    (χ' := ((C.res₁ B).restrictScalars k).comp (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁)))
    (fun b ↦ (res C.A₁ C.i₁ b).symm) (E.ι₁.comp f₁ fun _ ↦ rfl)
  have hg₀ (a : T.P₀) : g₀.toAlgHom (T.ι₀.toAlgHom a) = E.ι₀.toAlgHom (f₀.toAlgHom a) :=
    AffineTorsor.Hom.extend_apply _ _ _ _
  have hg₁ (a : T.P₁) : g₁.toAlgHom (T.ι₁.toAlgHom a) = E.ι₁.toAlgHom (f₁.toAlgHom a) :=
    AffineTorsor.Hom.extend_apply _ _ _ _
  have hp₀ (a : T.P) : p.homOverlap.toAlgHom (g₀.toAlgHom a) = f.homOverlap.toAlgHom a := by
    refine DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom (T.ι₀.ext_of_apply
      (e := p.homOverlap.comp g₀ (hχ C.A)) (e' := f.homOverlap) fun a ↦ ?_)) a
    show p.map (g₀.toAlgHom (T.ι₀.toAlgHom a)) = f.map (T.ι₀.toAlgHom a)
    rw [hg₀, p.map_ι₀, f.map_ι₀]
    exact congrArg E₀.ι₀.toAlgHom (hf₀ a)
  have hp₁ (a : T.P) : p.homOverlap.toAlgHom (g₁.toAlgHom a) = f.homOverlap.toAlgHom a := by
    refine DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom (T.ι₁.ext_of_apply
      (e := p.homOverlap.comp g₁ (hχ C.A)) (e' := f.homOverlap) fun a ↦ ?_)) a
    show p.map (g₁.toAlgHom (T.ι₁.toAlgHom a)) = f.map (T.ι₁.toAlgHom a)
    rw [hg₁, p.map_ι₁, f.map_ι₁]
    exact congrArg E₀.ι₁.toAlgHom (hf₁ a)
  -- their difference is an adjoint row
  obtain ⟨r, b, d, hd, hc⟩ := exists_adjointMatrix k H
  obtain ⟨w, hw, hgw⟩ := exists_adjointDerivation_eq_sub hd p.homOverlap
    (TwoChartTorsor.surjective_map_id hπ _) (TwoChartTorsor.ker_map_id_sq hπ hsq _)
    fun a ↦ (hp₀ a).trans (hp₁ a).symm
  have key : ∃ D δ₀ δ₁ ε₀ ε₁, IsCorrection p f₀ f₁ g₀ g₁ D δ₀ δ₁ ε₀ ε₁ ∧
      ∀ a, ε₀ a - ε₁ a = (adjointDerivation E.P hd w).1 (g₀.toAlgHom a) := by
    refine AddSubmonoid.closure_induction (fun x hx ↦ ?_) ?_ (fun x y _ _ hx hy ↦ ?_)
      (mem_closure_of_mapRows_eq_zero hc p.homOverlap hπ g₀ hw)
    · obtain ⟨i, v, hi, rfl⟩ := hx
      obtain ⟨D, e₀, e₁, h, he⟩ := hT _ (adjointDerivation T.P hd v).2
      obtain ⟨D', δ₀, δ₁, h'⟩ := IsCorrection.of_extendChartLifts (p := p) hi h hg₀ hg₁
      refine ⟨D', δ₀, δ₁, _, _, h', fun a ↦ ?_⟩
      have h₁ : paramHom E.P i * (g₁.toAlgHom (e₁ a) - g₀.toAlgHom (e₁ a)) = 0 := by
        refine mul_eq_zero_of_sq_eq_bot (p.homOverlap.ker_sq_eq_bot
          (TwoChartTorsor.surjective_map_id hπ _) (TwoChartTorsor.ker_map_id_sq hπ hsq _)) ?_ ?_
        · exact (p.homOverlap.apply_paramHom i).trans (by rw [hi, map_zero])
        · exact (RingHom.sub_mem_ker_iff _).2 ((hp₁ _).trans (hp₀ _).symm)
      rw [adjointDerivation_smul_apply, ← apply_adjointDerivation, ← he]
      show paramHom E.P i * g₀.toAlgHom (e₀ a) - paramHom E.P i * g₁.toAlgHom (e₁ a) =
        paramHom E.P i * g₀.toAlgHom (e₀ a - e₁ a)
      rw [map_sub]
      linear_combination -h₁
    · exact ⟨0, 0, 0, 0, 0, .zero p f₀ f₁ g₀ g₁, fun a ↦ by simp⟩
    · obtain ⟨D, δ₀, δ₁, ε₀, ε₁, h, he⟩ := hx
      obtain ⟨D', δ₀', δ₁', ε₀', ε₁', h', he'⟩ := hy
      refine ⟨_, _, _, _, _, h.add h', fun a ↦ ?_⟩
      rw [LinearMap.add_apply, LinearMap.add_apply, add_sub_add_comm, he, he', map_add]
      rfl
  obtain ⟨D, δ₀, δ₁, ε₀, ε₁, h, he⟩ := key
  let φ' : R →ₐ[k] B := AlgHom.ofLinearMap (φ.toLinearMap + D)
    (by
      have h₁ := h.leibniz 1 1
      simp only [mul_one, map_one, one_mul] at h₁
      simpa using h₁)
    fun a b ↦ by
      simp only [LinearMap.add_apply, AlgHom.toLinearMap_apply, map_mul, h.leibniz]
      linear_combination -mul_eq_zero_of_sq_eq_bot hsq (h.apply_eq_zero a) (h.apply_eq_zero b)
  have hφ' (A : Type u) [CommRing A] [Algebra k A] (x : R ⊗[k] A) :
      Algebra.TensorProduct.map φ' (AlgHom.id k A) x =
        Algebra.TensorProduct.map φ (AlgHom.id k A) x + D.rTensor A x := by
    induction x with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
    | tmul r a => exact TensorProduct.add_tmul _ _ _
  let F₀ := h.isDerivation₀.addHom (fun a b ↦ mul_eq_zero_of_sq_eq_bot (p.hom₀.ker_sq_eq_bot
    (TwoChartTorsor.surjective_map_id hπ _) (TwoChartTorsor.ker_map_id_sq hπ hsq _))
      (h.apply_eq_zero₀ a) (h.apply_eq_zero₀ b)) (hφ' C.A₀)
  let F₁ := h.isDerivation₁.addHom (fun a b ↦ mul_eq_zero_of_sq_eq_bot (p.hom₁.ker_sq_eq_bot
    (TwoChartTorsor.surjective_map_id hπ _) (TwoChartTorsor.ker_map_id_sq hπ hsq _))
      (h.apply_eq_zero₁ a) (h.apply_eq_zero₁ b)) (hφ' C.A₁)
  let G := h.isDerivationOverlap₀.addHom (fun a b ↦ mul_eq_zero_of_sq_eq_bot
    (p.homOverlap.ker_sq_eq_bot (TwoChartTorsor.surjective_map_id hπ _)
      (TwoChartTorsor.ker_map_id_sq hπ hsq _))
      (h.apply_eq_zeroOverlap a) (h.apply_eq_zeroOverlap b)) (hφ' C.A)
  have hG₀ (a : T.P₀) : G.toAlgHom (T.ι₀.toAlgHom a) = E.ι₀.toAlgHom (F₀.toAlgHom a) := by
    show g₀.toAlgHom (T.ι₀.toAlgHom a) + ε₀ (T.ι₀.toAlgHom a) =
      E.ι₀.toAlgHom (f₀.toAlgHom a + δ₀ a)
    rw [hg₀, h.map_ι₀, map_add]
  have hG₁ (a : T.P₁) : G.toAlgHom (T.ι₁.toAlgHom a) = E.ι₁.toAlgHom (F₁.toAlgHom a) := by
    show g₀.toAlgHom (T.ι₁.toAlgHom a) + ε₀ (T.ι₁.toAlgHom a) =
      E.ι₁.toAlgHom (f₁.toAlgHom a + δ₁ a)
    rw [map_add, ← hg₁, ← h.map_ι₁]
    linear_combination (he (T.ι₁.toAlgHom a)).trans (hgw _).symm
  refine ⟨φ', ⟨F₀.toAlgHom, F₁.toAlgHom, G.toAlgHom, F₀.map_algebraMap, F₁.map_algebraMap,
    G.map_algebraMap, F₀.isEquivariant, F₁.isEquivariant, G.isEquivariant, AlgHom.ext hG₀,
    AlgHom.ext hG₁⟩, AlgHom.ext fun r ↦ ?_, ?_⟩
  · show π (φ r + D r) = φ₀ r
    rw [map_add, h.apply_eq_zero, add_zero, ← hφ]
    rfl
  · refine Prod.ext (AlgHom.ext fun a ↦ ?_) (Prod.ext (AlgHom.ext fun a ↦ ?_)
      (AlgHom.ext fun a ↦ ?_))
    · show p.map₀ (f₀.toAlgHom a + δ₀ a) = f.map₀ a
      rw [map_add, h.apply_eq_zero₀, add_zero]
      exact hf₀ a
    · show p.map₁ (f₁.toAlgHom a + δ₁ a) = f.map₁ a
      rw [map_add, h.apply_eq_zero₁, add_zero]
      exact hf₁ a
    · show p.map (g₀.toAlgHom a + ε₀ a) = f.map a
      rw [map_add, h.apply_eq_zeroOverlap, add_zero]
      exact hp₀ a

end Lift

end SatakeTheory.CoarseFunctor
