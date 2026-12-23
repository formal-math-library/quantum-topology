import Canon.Lemmas.AffineGroup.Torsor.EquivariantDerivation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Lifting
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Equivariant derivations along maps of torsors

Derivations of the base of a torsor with values in an algebra over it lift to equivariant
derivations along maps of torsors, and these extend along base change.

## Main results

* `SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_along`: lifts.
* `SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_extend_along`: extensions.
-/

noncomputable section

open TensorProduct TrivSqZeroExt RightComodule
open HopfAlgebra (AffineTorsor)

universe u

namespace SatakeTheory.CoarseFunctor

/-- The dual numbers over an algebra. -/
theorem isDualBase_dualNumber (k B : Type u) [Field k] [CommRing B] [Algebra k B] :
    IsDualBase (inlAlgHom k B B) (fstHom k B B) ((sndHom B B).restrictScalars k)
      (inr 1 : DualNumber B) where
  retract x := fst_inl B x
  part_mul x y := by simp [TrivSqZeroExt.snd_mul]
  part_one := by simp
  part_epsilon := by simp
  mul_self := inr_mul_inr B 1 1
  decomp x := by ext <;> simp [TrivSqZeroExt.snd_mul]

variable {k H B B' B'' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B'']

/-- The homomorphism to the dual numbers given by a derivation along a homomorphism. -/
def dualHomOfDerivation (ψ : B →ₐ[k] B') (d : B →ₗ[k] B')
    (hd : ∀ a b, d (a * b) = ψ a * d b + ψ b * d a) : B →ₐ[k] DualNumber B' :=
  AlgHom.ofLinearMap ((inlAlgHom k B' B').toLinearMap ∘ₗ ψ.toLinearMap +
      (inrHom B' B').restrictScalars k ∘ₗ d)
    (by
      have h : d 1 = 0 := by simpa using hd 1 1
      ext <;> simp [h])
    fun a b ↦ by ext <;> simp [TrivSqZeroExt.snd_mul, hd, mul_comm]

/-- Its coefficient of `ε`. -/
theorem snd_comp_dualHomOfDerivation (ψ : B →ₐ[k] B') (d : B →ₗ[k] B')
    (hd : ∀ a b, d (a * b) = ψ a * d b + ψ b * d a) :
    (sndHom B' B').restrictScalars k ∘ₗ (dualHomOfDerivation ψ d hd).toLinearMap = d :=
  LinearMap.ext fun b ↦ by simp [dualHomOfDerivation]

namespace IsTorsorDerivation

variable {ψ : B →ₐ[k] B'} {χ : B' →ₐ[k] B''} {χ' : B →ₐ[k] B''} {P : AffineTorsor k H B}
  {P' : AffineTorsor k H B'} {P'' : AffineTorsor k H B''}

/-- Equivariant derivations over one derivation of the base are determined on a base change. -/
theorem ext_of_apply (g : AffineTorsor.Hom ψ P P') {e : AffineTorsor.Hom χ P' P''}
    {d : B' →ₗ[k] B''} {δ δ' : P' →ₗ[k] P''} (h : IsTorsorDerivation e d δ)
    (h' : IsTorsorDerivation e d δ') (hg : ∀ a, δ (g.toAlgHom a) = δ' (g.toAlgHom a)) : δ = δ' := by
  refine LinearMap.ext fun a ↦ ?_
  induction a using g.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x a => rw [h.leibniz, h'.leibniz, hg, h.apply_algebraMap, h'.apply_algebraMap]

/-- **Derivations of the base lift** to equivariant derivations along a map of torsors. -/
theorem exists_along [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (g : AffineTorsor.Hom ψ P P') {d : B →ₗ[k] B'}
    (hd : ∀ a b, d (a * b) = ψ a * d b + ψ b * d a) : ∃ δ, IsTorsorDerivation g d δ := by
  have hD := isDualBase_dualNumber k B'
  have hsq : RingHom.ker (fstHom k B' B').toRingHom ^ 2 = ⊥ := kerIdeal_sq B' B'
  obtain ⟨F, hF⟩ := P'.dualRetract.exists_lift hμ (fun b ↦ ⟨inl b, by simp⟩) hsq
    (χ := dualHomOfDerivation ψ d hd) (χ₀ := ψ) (fun b ↦ by simp [dualHomOfDerivation]) g
  obtain ⟨π, hπ, hπ', hdec⟩ := hD.exists_part P'.dualHom P'.dualRetract P'.dualRetract_dualHom
  have h := hD.isTorsorDerivation P'.dualHom hπ hπ' hdec F hF
  rw [snd_comp_dualHomOfDerivation] at h
  exact ⟨_, h⟩

/-- **Equivariant derivations extend along base change.** -/
theorem exists_extend_along (g : AffineTorsor.Hom ψ P P') {e : AffineTorsor.Hom χ P' P''}
    {e' : AffineTorsor.Hom χ' P P''} (hχ : ∀ b, χ' b = χ (ψ b))
    (he : ∀ a, e'.toAlgHom a = e.toAlgHom (g.toAlgHom a)) {d : B →ₗ[k] B''} {δ : P →ₗ[k] P''}
    (h : IsTorsorDerivation e' d δ) {d' : B' →ₗ[k] B''}
    (hd' : ∀ a b, d' (a * b) = χ a * d' b + χ b * d' a) (hd : ∀ b, d' (ψ b) = d b) :
    ∃ δ', IsTorsorDerivation e d' δ' ∧ ∀ a, δ' (g.toAlgHom a) = δ a := by
  have hD := isDualBase_dualNumber k B''
  have hleib (a b : B) : d (a * b) = χ' a * d b + χ' b * d a := by
    rw [← hd, ← hd, ← hd, map_mul, hd', hχ, hχ]
  obtain ⟨F, hF⟩ := hD.exists_hom (E := P''.dualTarget) P''.dualHom h
    (v := dualHomOfDerivation χ' d hleib) fun b ↦ by
      ext <;> simp [dualHomOfDerivation, TrivSqZeroExt.snd_mul]
  let F' := g.extend (χ := dualHomOfDerivation χ d' hd') (χ' := dualHomOfDerivation χ' d hleib)
    (fun b ↦ by simp [dualHomOfDerivation, hχ, hd]) F
  have hF' (a) : F'.toAlgHom (g.toAlgHom a) = F.toAlgHom a := g.extend_apply _ _ _
  obtain ⟨π, hπ, hπ', hdec⟩ := hD.exists_part P''.dualHom P''.dualRetract P''.dualRetract_dualHom
  have hred (a) : P''.dualRetract.toAlgHom (F'.toAlgHom a) = e.toAlgHom a := by
    refine DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom (g.ext_of_apply
      (e := P''.dualRetract.comp F' (χ := χ) fun b ↦ by simp [dualHomOfDerivation]) (e' := e)
      fun a ↦ ?_)) a
    show P''.dualRetract.toAlgHom (F'.toAlgHom (g.toAlgHom a)) = _
    rw [hF', hF, map_add, map_mul, P''.dualRetract_dualHom, P''.dualRetract.map_algebraMap,
      fstHom_apply, fst_inr, map_zero, zero_mul, add_zero, he]
  have h' := hD.isTorsorDerivation P''.dualHom hπ hπ' hdec F' hred
  rw [snd_comp_dualHomOfDerivation] at h'
  refine ⟨_, h', fun a ↦ ?_⟩
  show π (F'.toAlgHom (g.toAlgHom a)) = δ a
  have h₀ : π (P''.dualHom.toAlgHom (e'.toAlgHom a)) = 0 := by
    simpa using hπ 1 (e'.toAlgHom a)
  rw [hF', hF, map_add, h₀, hπ, zero_add]
  simp

end IsTorsorDerivation

end SatakeTheory.CoarseFunctor
