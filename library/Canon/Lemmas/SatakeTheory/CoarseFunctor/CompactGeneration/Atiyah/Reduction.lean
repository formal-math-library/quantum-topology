/-
Derivations of a reduction of a torsor extend to the torsor.
-/
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Induced
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualFamily

/-!
# Derivations of reductions

Let a torsor of a group have a reduction to a subgroup. An equivariant derivation of the reduction
is a map to its trivial deformation over the dual numbers. Such maps extend to the torsor, and so
do derivations.

## Main results

* `SatakeTheory.CoarseFunctor.IsDualBase.exists_along`: over any base.
* `SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_along`: over a derivation of the parameters of
  a chart.
-/

noncomputable section

open TensorProduct RightComodule HopfAlgebra TrivSqZeroExt
open LanglandsSpectral (HomAlong algHom_ext_of_hom)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H H' B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing B] [Algebra k B] {π : H →ₐc[k] H'} {n : ℕ} {c : Fin n → Fin n → H}
  {τ : Equiv.Perm (Fin n)} {μ : H →ₗ[k] k} {P : AffineTorsor k H B} {Q : AffineTorsor k H' B}

/-- Derivations of a reduction extend, over any base with dual numbers. -/
theorem IsDualBase.exists_along {D : Type u} [CommRing D] [Algebra k D] {σ : B →ₐ[k] D}
    {ρ : D →ₐ[k] B} {p : D →ₗ[k] B} {ε : D} (h : IsDualBase σ ρ p ε) (hτ : IsSelfPairing c τ)
    (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (r : HomAlong π (AlgHom.id k B) P Q) {χ : B →ₐ[k] B} {i : AffineTorsor.Hom χ P P}
    {i' : AffineTorsor.Hom χ Q Q} (hi : ∀ a, i.toAlgHom a = a) (hi' : ∀ a, i'.toAlgHom a = a)
    {d : B →ₗ[k] B} {v : B →ₐ[k] D} (hv : ∀ b, v b = σ (χ b) + ε * σ (d b)) {δ : Q →ₗ[k] Q}
    (hδ : IsTorsorDerivation i' d δ) :
    ∃ δ' : P →ₗ[k] P, IsTorsorDerivation i d δ' ∧ ∀ a, r.toAlgHom (δ' a) = δ (r.toAlgHom a) := by
  have hρε : ρ ε = 0 := by
    have h1 := h.decomp ε
    rw [h.part_epsilon, map_one, mul_one, right_eq_add] at h1
    rw [← h.retract (ρ ε), h1, map_zero]
  let s := P.baseChangeHom σ
  let s' := Q.baseChangeHom σ
  obtain ⟨t, ht, -⟩ := s.existsUnique_extend (χ := ρ) (fun b ↦ (h.retract b).symm)
    (AffineTorsor.Hom.id P)
  obtain ⟨t', ht', -⟩ := s'.existsUnique_extend (χ := ρ) (fun b ↦ (h.retract b).symm)
    (AffineTorsor.Hom.id Q)
  obtain ⟨q, hq, hq', hq2⟩ := h.exists_part s t (DFunLike.congr_fun ht)
  obtain ⟨r', hr', -⟩ := HomAlong.existsUnique_extend s (χ := AlgHom.id k D) (χ' := σ) (fun _ ↦ rfl)
    (r.homComp s' fun _ ↦ rfl)
  obtain ⟨F', hF'⟩ := h.exists_hom s' hδ hv
  obtain ⟨F, hF, -⟩ := r.existsUnique_map hτ hc hμ htop r' F'
  replace ht a : t.toAlgHom (s.toAlgHom a) = a := DFunLike.congr_fun ht a
  replace ht' a : t'.toAlgHom (s'.toAlgHom a) = a := DFunLike.congr_fun ht' a
  replace hr' a : r'.toAlgHom (s.toAlgHom a) = s'.toAlgHom (r.toAlgHom a) :=
    DFunLike.congr_fun hr' a
  replace hF a : r'.toAlgHom (F.toAlgHom a) = F'.toAlgHom (r.toAlgHom a) := DFunLike.congr_fun hF a
  have hrt : r.toAlgHom.comp t.toAlgHom = t'.toAlgHom.comp r'.toAlgHom :=
    algHom_ext_of_hom s (fun b ↦ by
      simp only [AlgHom.comp_apply, t.map_algebraMap, r.map_algebraMap, r'.map_algebraMap,
        t'.map_algebraMap, AlgHom.id_apply]) (AlgHom.ext fun a ↦ by
      simp only [AlgHom.comp_apply, ht, hr', ht'])
  have hρv b : ρ (v b) = χ b := by
    rw [hv, map_add, map_mul, hρε, zero_mul, add_zero, h.retract]
  have hF1 a : t.toAlgHom (F.toAlgHom a) = i.toAlgHom a := by
    refine DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom ((r.existsUnique_map hτ hc hμ htop
      r i').unique (y₁ := t.comp F fun b ↦ (hρv b).symm) (y₂ := i) (AlgHom.ext fun a ↦ ?_)
        (AlgHom.ext fun a ↦ ?_))) a
    · refine (DFunLike.congr_fun hrt _).trans
        ((congrArg t'.toAlgHom ((hF a).trans (hF' _))).trans ?_)
      simp only [AlgHom.comp_apply, map_add, map_mul, ht', t'.map_algebraMap, hρε, map_zero,
        zero_mul, add_zero]
    · simp only [AlgHom.comp_apply, hi, hi']
  have hd : p ∘ₗ v.toLinearMap = d := LinearMap.ext fun b ↦ by
    have h1 x : p (σ x) = 0 := by simpa [h.part_one] using h.part_mul x 1
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hv, map_add, h1, zero_add]
    rw [mul_comm, h.part_mul, h.part_epsilon, mul_one]
  refine ⟨q ∘ₗ F.toAlgHom.toLinearMap, hd ▸ h.isTorsorDerivation (g := i) s hq hq' hq2 F hF1,
    fun a ↦ ?_⟩
  have h1 := (congrArg r'.toAlgHom (hq2 (F.toAlgHom a))).symm
  rw [hF, hF', map_add, map_mul, hr', hr', r'.map_algebraMap, hF1, hi, hi'] at h1
  exact h.eq_of_epsilon_mul_eq s' (add_left_cancel h1)

/-- **Derivations of a reduction extend**, over a derivation of the parameters of a chart. -/
theorem IsTorsorDerivation.exists_along {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] {P : AffineTorsor k H (R ⊗[k] A)} {Q : AffineTorsor k H' (R ⊗[k] A)}
    (hτ : IsSelfPairing c τ) (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (r : HomAlong π (AlgHom.id k _) P Q)
    {i : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) (AlgHom.id k A)) P P}
    {i' : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) (AlgHom.id k A)) Q Q}
    (hi : ∀ a, i.toAlgHom a = a) (hi' : ∀ a, i'.toAlgHom a = a) {D : Derivation k R R}
    {δ : Q →ₗ[k] Q} (hδ : IsTorsorDerivation i' ((D : R →ₗ[k] R).rTensor A) δ) :
    ∃ δ' : P →ₗ[k] P, IsTorsorDerivation i ((D : R →ₗ[k] R).rTensor A) δ' ∧
      ∀ a, r.toAlgHom (δ' a) = δ (r.toAlgHom a) := by
  let g : R →ₐ[k] TrivSqZeroExt R R := AlgHom.ofLinearMap
    ((inlAlgHom k R R).toLinearMap + (inrHom R R).restrictScalars k ∘ₗ (D : R →ₗ[k] R))
    (by ext <;> simp) fun a b ↦ by ext <;> simp [TrivSqZeroExt.snd_mul, mul_comm]
  exact (isDualBase_tensorProduct k R A).exists_along hτ hc hμ htop r hi hi'
    (tensorProduct_map_expansion (f := AlgHom.id k R) (g := g) (fun _ ↦ rfl) A) hδ

end SatakeTheory.CoarseFunctor
