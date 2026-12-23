import Canon.Lemmas.MainEquivalence.Chart.Isotropy
import Canon.Lemmas.MainEquivalence.Chart.TwistedFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualFamily

/-!
# Families that lift along deformations are submersive

Let a family of torsors over a smooth algebra lift, from a restriction `T'` of the parameters, along
every deformation of `T'` over the dual numbers. A vertical derivation `η` of `T'` over the overlap
glues the trivial deformation anew, by `1 + ε η`. The infinitesimal part of a lift to this
deformation is a derivation of the parameters with lifts to the two charts that differ by `η` over
the overlap. So the Kodaira–Spencer map of the family is onto at `T'`.

## Main results

* `SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_lift_comp`: derivations along the restriction
  to `T'` come from derivations of the family.
* `SatakeTheory.CoarseFunctor.isSubmersiveAt_of_exists_lift`
-/

noncomputable section

open TensorProduct RightComodule TrivSqZeroExt
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Vertical derivations along a surjective map of torsors are those of the target. -/
theorem IsTorsorDerivation.exists_verticalDerivation {B B' : Type u} [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B}
    {P' : AffineTorsor k H B'} {f : AffineTorsor.Hom ψ P P'} (hψ : Function.Surjective ψ)
    {v : P →ₗ[k] P'} (hv : IsTorsorDerivation f 0 v) :
    ∃ η ∈ verticalDerivations P', ∀ a, η (f.toAlgHom a) = v a := by
  have hf := f.surjective hψ
  let J : Ideal P :=
    { carrier := {a | f.toAlgHom a = 0 ∧ v a = 0}
      zero_mem' := ⟨map_zero _, map_zero _⟩
      add_mem' := fun ha hb ↦ ⟨by rw [map_add, ha.1, hb.1, add_zero],
        by rw [map_add, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun p a ha ↦ ⟨by rw [smul_eq_mul, map_mul, ha.1, mul_zero],
        by rw [smul_eq_mul, hv.leibniz, ha.1, ha.2, mul_zero, zero_mul, add_zero]⟩ }
  have hJ : f.ker ≤ J := (f.ker_eq_map hψ).le.trans <| Ideal.map_le_iff_le_comap.2 fun b hb ↦
    ⟨by rw [f.map_algebraMap, show ψ b = 0 from hb, map_zero],
      (hv.apply_algebraMap b).trans (map_zero _)⟩
  obtain ⟨η, hη⟩ : ∃ η : P' →ₗ[k] P', η ∘ₗ f.toAlgHom.toLinearMap = v :=
    let g := f.toAlgHom.toLinearMap
    ⟨(LinearMap.ker g).liftQ v (fun a ha ↦ (hJ ha).2) ∘ₗ
      (g.quotKerEquivOfSurjective hf).symm.toLinearMap, LinearMap.ext fun a ↦
        congrArg ((LinearMap.ker g).liftQ v fun a ha ↦ (hJ ha).2) <|
          (LinearEquiv.symm_apply_eq (g.quotKerEquivOfSurjective hf)
            (y := Submodule.Quotient.mk a)).2 rfl⟩
  have hη' (a : P) : η (f.toAlgHom a) = v a := LinearMap.congr_fun hη a
  refine ⟨η, ⟨fun a b ↦ ?_, LinearMap.ext fun a ↦ ?_, fun b ↦ ?_⟩, hη'⟩
  · obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    rw [← map_mul, hη', hη', hη', hv.leibniz]
    rfl
  · obtain ⟨a, rfl⟩ := hf a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hη', ← hv.isEquivariant.apply, ← hη,
      LinearMap.rTensor_comp_apply, f.isEquivariant.apply]
    rfl
  · obtain ⟨b, rfl⟩ := hψ b
    rw [← f.map_algebraMap, hη', hv.apply_algebraMap]
    rfl

/-- Derivations along a surjection from a smooth algebra lift to the algebra. -/
theorem exists_derivation_comp {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] [Algebra.FormallySmooth k R] {φ : R →ₐ[k] R'} (hφ : Function.Surjective φ)
    {d : R →ₗ[k] R'} (hd : ∀ a b, d (a * b) = φ a * d b + φ b * d a) :
    ∃ D : Derivation k R R, φ.toLinearMap ∘ₗ (D : R →ₗ[k] R) = d := by
  let : Algebra R R' := φ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (Algebra.linearMap R R')
    (Derivation.mk' d fun a b ↦ (hd a b).trans (by simp [Algebra.smul_def]; rfl) :
      Derivation k R R').liftKaehlerDifferential hφ
  refine ⟨l.compDer (KaehlerDifferential.D k R), LinearMap.ext fun a ↦ ?_⟩
  exact (LinearMap.congr_fun hl (KaehlerDifferential.D k R a)).trans
    (Derivation.liftKaehlerDifferential_comp_D _ a)

section Chart

variable {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing A]
  [Algebra k A] {φ : R →ₐ[k] R'} {P : AffineTorsor k H (R ⊗[k] A)}
  {P' : AffineTorsor k H (R' ⊗[k] A)}

/-- **Lifts of derivations along a restriction of the parameters.** -/
theorem IsTorsorDerivation.exists_lift_comp [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ)
    {f : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k A)) P P'}
    (hφ : Function.Surjective φ) {χ : R ⊗[k] A →ₐ[k] R ⊗[k] A} {i : AffineTorsor.Hom χ P P}
    (hi : ∀ a, i.toAlgHom a = a) {D : Derivation k R R} {δ : P →ₗ[k] P'}
    (hδ : IsTorsorDerivation f ((φ.toLinearMap ∘ₗ (D : R →ₗ[k] R)).rTensor A) δ) :
    ∃ e : Module.End k P, IsTorsorDerivation i ((D : R →ₗ[k] R).rTensor A) e ∧
      ∀ a, f.toAlgHom (e a) = δ a := by
  obtain ⟨e, he⟩ := IsTorsorDerivation.exists_lift hμ hi (paramDerivation D A)
  replace he : IsTorsorDerivation i ((D : R →ₗ[k] R).rTensor A) e := he
  have h := (he.postcomp (g' := f) (e := f) fun a ↦ congrArg f.toAlgHom (hi a).symm).sub hδ
  have hv : (Algebra.TensorProduct.map φ (AlgHom.id k A)).toLinearMap ∘ₗ
      (D : R →ₗ[k] R).rTensor A - (φ.toLinearMap ∘ₗ (D : R →ₗ[k] R)).rTensor A = 0 :=
    TensorProduct.ext' fun r a ↦ by simp
  rw [hv] at h
  obtain ⟨η, hη, hηe⟩ := h.exists_verticalDerivation (TwoChartTorsor.surjective_map_id hφ _)
  obtain ⟨η', hη', hηη⟩ := exists_verticalDerivation_lift hφ f hη
  have h' : IsTorsorDerivation i 0 η' := ⟨fun a b ↦ by rw [hi, hi]; exact hη'.leibniz a b,
    hη'.isEquivariant, hη'.apply_algebraMap⟩
  refine ⟨e - η', by simpa using he.sub h', fun a ↦ ?_⟩
  rw [LinearMap.sub_apply, map_sub, hηη, hηe]
  simp

end Chart

variable {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {φ : R →ₐ[k] R'} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- **Families that lift along deformations over the dual numbers are submersive.** -/
theorem isSubmersiveAt_of_exists_lift [Algebra.Smooth k H] [Algebra.FormallySmooth k R]
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (hφ : Function.Surjective φ)
    {h : TwoChartTorsor.Hom φ T T'}
    (hl : ∀ (E : TwoChartTorsor H C (TrivSqZeroExt R' R'))
      (q : TwoChartTorsor.Hom (fstHom k R' R') E T'), ∃ (g : R →ₐ[k] TrivSqZeroExt R' R')
      (F : TwoChartTorsor.Hom g T E), (fstHom k R' R').comp g = φ ∧ (q.comp F).maps = h.maps) :
    IsSubmersiveAt h := by
  intro η hη
  obtain ⟨E, s, r, hrs⟩ := exists_dualFamily T'
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hrs
  obtain ⟨η', hη', hηs⟩ := IsTorsorDerivation.exists_extend (d := 0) (d' := 0)
    (i' := AffineTorsor.Hom.id E.P) (fun _ ↦ rfl) (fun _ ↦ rfl) s.homOverlap (by simp) hη
  have hε := hη'.smul (algebraMap (TrivSqZeroExt R' R') _ (inr 1))
  have hsq : paramHom E.P (inr 1) * paramHom E.P (inr 1) = 0 := by
    rw [← map_mul, inr_mul_inr, map_zero]
  let θ : AffineTorsor.Hom (AlgHom.id k _) E.P E.P := hε.addHom (fun a b ↦ by
    change paramHom E.P (inr 1) * η' a * (paramHom E.P (inr 1) * η' b) = 0
    rw [mul_mul_mul_comm, hsq, zero_mul]) (fun b ↦ by simp)
  have hθ (a : E.P) : θ.toAlgHom a = a + paramHom E.P (inr 1) * η' a := rfl
  have hr : r.map (paramHom E.P (inr 1)) = 0 :=
    (r.homOverlap.apply_paramHom _).trans (by simp)
  obtain ⟨g, F, hg, hF⟩ := hl (E.twist θ) (r.ofTwist fun a ↦ by
    rw [hθ, map_add, map_mul, hr, zero_mul, add_zero])
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hF
  obtain ⟨π₀, hπ₀, hπ₀', hdec₀⟩ := (isDualBase_tensorProduct k R' C.A₀).exists_part s.hom₀ r.hom₀
    fun a ↦ DFunLike.congr_fun hrs.1 a
  obtain ⟨π₁, hπ₁, hπ₁', hdec₁⟩ := (isDualBase_tensorProduct k R' C.A₁).exists_part s.hom₁ r.hom₁
    fun a ↦ DFunLike.congr_fun hrs.2.1 a
  obtain ⟨π, hπ, hπ', hdec⟩ := (isDualBase_tensorProduct k R' C.A).exists_part s.homOverlap
    r.homOverlap fun a ↦ DFunLike.congr_fun hrs.2.2 a
  have h₀ := (isDualBase_tensorProduct k R' C.A₀).isTorsorDerivation (g := h.hom₀) s.hom₀ hπ₀ hπ₀'
    hdec₀ F.hom₀ fun a ↦ DFunLike.congr_fun hF.1 a
  have h₁ := (isDualBase_tensorProduct k R' C.A₁).isTorsorDerivation (g := h.hom₁) s.hom₁ hπ₁ hπ₁'
    hdec₁ F.hom₁ fun a ↦ DFunLike.congr_fun hF.2.1 a
  have h₂ := (isDualBase_tensorProduct k R' C.A).isTorsorDerivation (g := h.homOverlap)
    s.homOverlap hπ hπ' hdec F.homOverlap fun a ↦ DFunLike.congr_fun hF.2.2 a
  -- the derivation of the parameters
  let d : R →ₗ[k] R' := (sndHom R' R').restrictScalars k ∘ₗ g.toLinearMap
  obtain ⟨D, hD⟩ := exists_derivation_comp hφ (d := d) fun a b ↦ by
    change (g (a * b)).snd = φ a * (g b).snd + φ b * (g a).snd
    rw [map_mul, snd_mul, ← hg]
    simp [mul_comm]
  have hbase (A : Type u) [CommRing A] [Algebra k A] :
      ((sndHom R' R').restrictScalars k).rTensor A ∘ₗ
        (Algebra.TensorProduct.map g (AlgHom.id k A)).toLinearMap =
          (φ.toLinearMap ∘ₗ (D : R →ₗ[k] R)).rTensor A :=
    hD ▸ TensorProduct.ext' fun r a ↦ rfl
  rw [hbase] at h₀ h₁ h₂
  -- its lifts to the charts
  obtain ⟨d₀, hd₀, hr₀⟩ := h₀.exists_lift_comp hμ hφ (i := (TwoChartTorsor.Hom.id T).hom₀)
    fun _ ↦ rfl
  obtain ⟨d₁, hd₁, hr₁⟩ := h₁.exists_lift_comp hμ hφ (i := (TwoChartTorsor.Hom.id T).hom₁)
    fun _ ↦ rfl
  obtain ⟨e₀, he₀, ht₀⟩ := IsTorsorDerivation.exists_extend
    (i' := (TwoChartTorsor.Hom.id T).homOverlap) (fun _ ↦ rfl) (fun _ ↦ rfl) T.ι₀
    (d := paramDerivation D C.A₀) (d' := paramDerivation D C.A) (paramDerivation_map D C.i₀) hd₀
  obtain ⟨e₁, he₁, ht₁⟩ := IsTorsorDerivation.exists_extend
    (i' := (TwoChartTorsor.Hom.id T).homOverlap) (fun _ ↦ rfl) (fun _ ↦ rfl) T.ι₁
    (d := paramDerivation D C.A₁) (d' := paramDerivation D C.A) (paramDerivation_map D C.i₁) hd₁
  have hF₂ (a : T.P) : F.map a = s.map (h.map a) + paramHom E.P (inr 1) * s.map (π (F.map a)) :=
    (hdec (F.map a)).trans (congrArg (s.map · + _) (DFunLike.congr_fun hF.2.2 a))
  have hF₀ (a : T.P₀) : F.map₀ a = s.map₀ (h.map₀ a) +
      paramHom E.P₀ (inr 1) * s.map₀ (π₀ (F.map₀ a)) :=
    (hdec₀ (F.map₀ a)).trans (congrArg (s.map₀ · + _) (DFunLike.congr_fun hF.1 a))
  have hF₁ (a : T.P₁) : F.map₁ a = s.map₁ (h.map₁ a) +
      paramHom E.P₁ (inr 1) * s.map₁ (π₁ (F.map₁ a)) :=
    (hdec₁ (F.map₁ a)).trans (congrArg (s.map₁ · + _) (DFunLike.congr_fun hF.2.1 a))
  have hc : (Algebra.TensorProduct.map φ (AlgHom.id k C.A)).toLinearMap ∘ₗ
      (D : R →ₗ[k] R).rTensor C.A = (φ.toLinearMap ∘ₗ (D : R →ₗ[k] R)).rTensor C.A :=
    TensorProduct.ext' fun r a ↦ rfl
  refine ⟨D, e₀, e₁, ⟨he₀, he₁, ⟨d₀, hd₀, ht₀⟩, ⟨d₁, hd₁, ht₁⟩⟩, fun a ↦ ?_⟩
  have k₀ : h.map (e₀ a) = π (F.map a) := by
    have := he₀.postcomp (g' := h.homOverlap) (e := h.homOverlap) fun _ ↦ rfl
    refine LinearMap.congr_fun (IsTorsorDerivation.ext_of_apply T.ι₀ (hc ▸ this) h₂ fun a ↦ ?_) a
    refine (isDualBase_tensorProduct k R' C.A).eq_of_epsilon_mul_eq s.homOverlap
      (add_left_cancel (a := s.map (h.map (T.ι₀.toAlgHom a))) (.trans ?_ (hF₂ _)))
    refine .trans ?_ (hom_map_ι₀ F a).symm
    refine .trans ?_ (congrArg E.ι₀.toAlgHom (hF₀ a)).symm
    rw [map_add, map_mul]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) (ι₀_paramHom E _).symm ?_)
    · exact (congrArg s.map (hom_map_ι₀ h a)).trans (hom_map_ι₀ s _)
    · refine (congrArg s.map ?_).trans (hom_map_ι₀ s _)
      exact (congrArg h.map (ht₀ a)).trans
        ((hom_map_ι₀ h _).trans (congrArg T'.ι₀.toAlgHom (hr₀ a)))
  have k₁ : h.map (e₁ a) + η (h.map a) = π (F.map a) := by
    have h₃ := he₁.postcomp (g' := h.homOverlap) (e := h.homOverlap) fun _ ↦ rfl
    have h₄ : IsTorsorDerivation (AffineTorsor.Hom.id T'.P) 0 η :=
      ⟨hη.leibniz, hη.isEquivariant, hη.apply_algebraMap⟩
    have h₅ := h₃.add (h₄.precomp (g := h.homOverlap) (e := h.homOverlap) fun _ ↦ rfl)
    rw [LinearMap.zero_comp, add_zero] at h₅
    refine LinearMap.congr_fun (IsTorsorDerivation.ext_of_apply T.ι₁ (hc ▸ h₅) h₂ fun a ↦ ?_) a
    refine (isDualBase_tensorProduct k R' C.A).eq_of_epsilon_mul_eq s.homOverlap
      (add_left_cancel (a := s.map (h.map (T.ι₁.toAlgHom a))) (.trans ?_ (hF₂ _)))
    refine .trans ?_ (hom_map_ι₁ F a).symm
    refine .trans ?_ (congrArg (E.twist θ).ι₁.toAlgHom (hF₁ a)).symm
    have hu : E.ι₁.toAlgHom (s.map₁ (h.map₁ a)) = s.map (h.map (T.ι₁.toAlgHom a)) :=
      (hom_map_ι₁ s _).symm.trans (congrArg s.map (hom_map_ι₁ h a).symm)
    have hv : E.ι₁.toAlgHom (s.map₁ (π₁ (F.map₁ a))) = s.map (h.map (e₁ (T.ι₁.toAlgHom a))) :=
      ((congrArg s.map ((congrArg h.map (ht₁ a)).trans ((hom_map_ι₁ h _).trans
        (congrArg T'.ι₁.toAlgHom (hr₁ a))))).trans (hom_map_ι₁ s _)).symm
    have hηs' : η' (s.map (h.map (T.ι₁.toAlgHom a))) = s.map (η (h.map (T.ι₁.toAlgHom a))) := hηs _
    have hε' : θ.toAlgHom (paramHom E.P (inr 1)) = paramHom E.P (inr 1) := θ.map_algebraMap _
    change _ = θ.toAlgHom (E.ι₁.toAlgHom _)
    rw [map_add, map_mul, hu, hv, ι₁_paramHom, map_add, map_mul, hε', hθ, hθ, hηs', mul_add,
      ← mul_assoc, hsq, zero_mul, add_zero]
    change _ + paramHom E.P (inr 1) *
      s.map (h.map (e₁ (T.ι₁.toAlgHom a)) + η (h.map (T.ι₁.toAlgHom a))) = _
    rw [map_add]
    ring
  rw [map_sub, k₀, ← k₁, add_sub_cancel_left]

end SatakeTheory.CoarseFunctor
