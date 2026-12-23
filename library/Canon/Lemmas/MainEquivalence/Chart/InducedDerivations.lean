import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedTorsors
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.MainEquivalence.Chart.SmoothLocus

/-!
# Derivations of induced torsors

Equivariant derivations of a torsor of a subgroup extend in exactly one way to the induced torsor of
the group.

## Main results

* `LanglandsSpectral.HomAlong.eq_of_apply_eq`: equivariant maps are determined on a reduction.
* `SatakeTheory.CoarseFunctor.existsUnique_derivation_along`: derivations extend.
* `SatakeTheory.CoarseFunctor.ExtendChartLifts.exists_along`: the same for lifts of a derivation of
  the parameters to the charts of a curve.
-/

noncomputable section

open TensorProduct RightComodule TrivSqZeroExt
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (HomAlong FamilyAlong)

universe u

variable {k H H' B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} [CommRing B] [Algebra k B] {μ : H →ₗ[k] k}
  {P : AffineTorsor k H B} {F : AffineTorsor k H' B}

/-- **Equivariant maps into the functions on a torsor** are determined on a reduction. -/
theorem LanglandsSpectral.HomAlong.eq_of_apply_eq (r : HomAlong π (AlgHom.id k B) P F) {M : Type*}
    [AddCommGroup M] [Module k M] {ρ : RightComodule k H M} {f f' : M →ₗ[k] P}
    (hf : ρ.IsEquivariant P.coaction f) (hf' : ρ.IsEquivariant P.coaction f')
    (h : ∀ m, r.toAlgHom (f m) = r.toAlgHom (f' m)) : f = f' := by
  have h : r.toAlgHom.toLinearMap ∘ₗ f = r.toAlgHom.toLinearMap ∘ₗ f' := LinearMap.ext h
  exact LinearMap.ext fun m ↦ r.injective_shearHom <| by
    rw [r.shearHom_apply, r.shearHom_apply, ← hf.apply, ← hf'.apply, ← LinearMap.rTensor_comp_apply,
      ← LinearMap.rTensor_comp_apply, h]

namespace SatakeTheory.CoarseFunctor

/-- Derivations along a map of torsors depend only on the map of functions. -/
theorem IsTorsorDerivation.of_apply_eq {B' : Type u} [CommRing B'] [Algebra k B']
    {P' : AffineTorsor k H B'} {ψ ψ' : B →ₐ[k] B'} {g : AffineTorsor.Hom ψ P P'}
    {g' : AffineTorsor.Hom ψ' P P'} {d : B →ₗ[k] B'} {δ : P →ₗ[k] P'} (h : IsTorsorDerivation g d δ)
    (hg : ∀ a, g.toAlgHom a = g'.toAlgHom a) : IsTorsorDerivation g' d δ :=
  ⟨fun a b ↦ by rw [← hg, ← hg, h.leibniz], h.isEquivariant, h.apply_algebraMap⟩

variable [Algebra.FiniteType k H]

/-- **Derivations of a reduction extend to the torsor.** -/
theorem existsUnique_derivation_along (hμ : IsNormalizedIntegral μ)
    (r : HomAlong π (AlgHom.id k B) P F) {D : B →ₗ[k] B} {δ : Module.End k F}
    (h : IsTorsorDerivation (AffineTorsor.Hom.id F) D δ) :
    ∃! ε : Module.End k P, IsTorsorDerivation (AffineTorsor.Hom.id P) D ε ∧
      ∀ a, r.toAlgHom (ε a) = δ (r.toAlgHom a) := by
  have hF : Function.Injective (algebraMap B F) :=
    have := F.isTorsor.faithfullyFlat
    FaithfulSMul.algebraMap_injective B F
  have hleib (a b : B) : D (a * b) = AlgHom.id k B a * D b + AlgHom.id k B b * D a := hF <| by
    rw [← h.apply_algebraMap, map_mul, h.leibniz, h.apply_algebraMap, h.apply_algebraMap]
    simp
  have hD := isDualBase_dualNumber k B
  let v := dualHomOfDerivation (AlgHom.id k B) D hleib
  obtain ⟨g, hg⟩ := hD.exists_hom (E := F.dualTarget) F.dualHom h (v := v) fun b ↦ by
    ext <;> simp [v, dualHomOfDerivation, TrivSqZeroExt.snd_mul]
  obtain ⟨r', hr', -⟩ := HomAlong.existsUnique_extend P.dualHom
    (χ := AlgHom.id k (DualNumber B)) (fun _ ↦ rfl) (HomAlong.homComp F.dualHom r fun _ ↦ rfl)
  replace hr' (a : P) : r'.toAlgHom (P.dualHom.toAlgHom a) = F.dualHom.toAlgHom (r.toAlgHom a) :=
    DFunLike.congr_fun hr' a
  obtain ⟨l, hl, -⟩ := HomAlong.existsUnique_lift hμ r' (HomAlong.homComp g r (χ := v) fun _ ↦ rfl)
  replace hl (a : P) : r'.toAlgHom (l.toAlgHom a) = g.toAlgHom (r.toAlgHom a) :=
    DFunLike.congr_fun hl a
  have hred (z : P.dualTarget) : F.dualRetract.toAlgHom (r'.toAlgHom z) =
      r.toAlgHom (P.dualRetract.toAlgHom z) := by
    induction z using P.dualHom.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x a =>
      rw [map_mul, map_mul, hr', F.dualRetract_dualHom, map_mul, map_mul, P.dualRetract_dualHom,
        r'.map_algebraMap, F.dualRetract.map_algebraMap, P.dualRetract.map_algebraMap,
        r.map_algebraMap]
      rfl
  have hid (a : P) : P.dualRetract.toAlgHom (l.toAlgHom a) = a := by
    refine DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom
      ((HomAlong.existsUnique_lift hμ r r).unique
      (y₁ := P.dualRetract.comp l (χ := AlgHom.id k B) fun b ↦ by simp [v, dualHomOfDerivation])
      (y₂ := AffineTorsor.Hom.id P) (AlgHom.ext fun a ↦ ?_) (AlgHom.ext fun a ↦ rfl))) a
    show r.toAlgHom (P.dualRetract.toAlgHom (l.toAlgHom a)) = _
    rw [← hred, hl, hg, map_add, map_mul, F.dualRetract_dualHom, F.dualRetract.map_algebraMap]
    simp
  obtain ⟨p, hp, hp', hdec⟩ := hD.exists_part P.dualHom P.dualRetract P.dualRetract_dualHom
  have hε := hD.isTorsorDerivation (g := AffineTorsor.Hom.id P) P.dualHom hp hp' hdec l hid
  rw [snd_comp_dualHomOfDerivation] at hε
  have hδ (a : P) : r.toAlgHom (p (l.toAlgHom a)) = δ (r.toAlgHom a) := by
    refine hD.eq_of_epsilon_mul_eq F.dualHom ?_
    have h₁ := congrArg r'.toAlgHom (hdec (l.toAlgHom a))
    rw [hl, hid, map_add, map_mul, hr', hr', r'.map_algebraMap, hg] at h₁
    exact (add_left_cancel h₁).symm
  exact ⟨_, ⟨hε, hδ⟩, fun ε' hε' ↦ r.eq_of_apply_eq hε'.1.isEquivariant hε.isEquivariant fun a ↦
    (hε'.2 a).trans (hδ a).symm⟩

/-- **Lifts of a derivation of the parameters** to the charts extend to the induced family. -/
theorem ExtendChartLifts.exists_along (hμ : IsNormalizedIntegral μ) {C : TwoChartCurve k}
    {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R} {F : TwoChartTorsor H' C R}
    (r : FamilyAlong π T F) {D : Derivation k R R} {ε₀ ε₁ : Module.End k F.P}
    (h : ExtendChartLifts F D ε₀ ε₁) : ∃ e₀ e₁, ExtendChartLifts T D e₀ e₁ ∧
      (∀ a, r.hom.toAlgHom (e₀ a) = ε₀ (r.hom.toAlgHom a)) ∧
        ∀ a, r.hom.toAlgHom (e₁ a) = ε₁ (r.hom.toAlgHom a) := by
  obtain ⟨d₀, hd₀, hr₀⟩ := h.exists₀
  obtain ⟨d₁, hd₁, hr₁⟩ := h.exists₁
  obtain ⟨e₀, ⟨he₀, h₀⟩, -⟩ := existsUnique_derivation_along hμ r.hom
    (h.isDerivation₀.of_apply_eq fun _ ↦ rfl)
  obtain ⟨e₁, ⟨he₁, h₁⟩, -⟩ := existsUnique_derivation_along hμ r.hom
    (h.isDerivation₁.of_apply_eq fun _ ↦ rfl)
  obtain ⟨c₀, ⟨hc₀, h₀'⟩, -⟩ := existsUnique_derivation_along hμ r.hom₀ (hd₀.of_apply_eq fun _ ↦ rfl)
  obtain ⟨c₁, ⟨hc₁, h₁'⟩, -⟩ := existsUnique_derivation_along hμ r.hom₁ (hd₁.of_apply_eq fun _ ↦ rfl)
  have hr (a) : r.hom.toAlgHom (T.ι₀.toAlgHom a) = F.ι₀.toAlgHom (r.hom₀.toAlgHom a) :=
    DFunLike.congr_fun r.comm₀ a
  have hr' (a) : r.hom.toAlgHom (T.ι₁.toAlgHom a) = F.ι₁.toAlgHom (r.hom₁.toAlgHom a) :=
    DFunLike.congr_fun r.comm₁ a
  refine ⟨e₀, e₁, ⟨he₀.of_apply_eq fun _ ↦ rfl, he₁.of_apply_eq fun _ ↦ rfl,
    ⟨c₀, hc₀.of_apply_eq fun _ ↦ rfl, LinearMap.congr_fun (r.hom.eq_of_apply_eq
    (he₀.isEquivariant.comp T.ι₀.isEquivariant) (T.ι₀.isEquivariant.comp hc₀.isEquivariant)
    fun a ↦ ?_)⟩, ⟨c₁, hc₁.of_apply_eq fun _ ↦ rfl, LinearMap.congr_fun (r.hom.eq_of_apply_eq
    (he₁.isEquivariant.comp T.ι₁.isEquivariant) (T.ι₁.isEquivariant.comp hc₁.isEquivariant)
    fun a ↦ ?_)⟩⟩, h₀, h₁⟩
  · exact (h₀ _).trans ((congrArg ε₀ (hr a)).trans ((hr₀ _).trans ((congrArg F.ι₀.toAlgHom
      (h₀' a)).symm.trans (hr _).symm)))
  · exact (h₁ _).trans ((congrArg ε₁ (hr' a)).trans ((hr₁ _).trans ((congrArg F.ι₁.toAlgHom
      (h₁' a)).symm.trans (hr' _).symm)))

end SatakeTheory.CoarseFunctor
