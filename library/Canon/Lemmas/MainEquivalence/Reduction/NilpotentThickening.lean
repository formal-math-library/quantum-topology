import Canon.Lemmas.MainEquivalence.Reduction.ThickeningLifts

/-!
# Reductions along nilpotent thickenings

A reduction of a family of torsors on a curve to a subgroup lifts along every nilpotent thickening
of the parameters if the normal bundle has no first cohomology.

## Main results

* `LanglandsSpectral.FamilyAlong.exists_thickening`: square-zero thickenings.
* `LanglandsSpectral.FamilyAlong.exists_nilpotent_thickening`: nilpotent thickenings.
-/

noncomputable section

universe u

open RightComodule HopfAlgebra TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k : Type u} [Field k]

/-- An algebra modulo a power of the kernel of a map is a nilpotent thickening of the image. -/
theorem ker_pow_eq_bot_of_quotient {B B₀ : Type u} [CommRing B] [Algebra k B] [CommRing B₀]
    [Algebra k B₀] {p : B →ₐ[k] B₀} {N : ℕ} {p' : B ⧸ RingHom.ker p.toRingHom ^ N →ₐ[k] B₀}
    (hp : p = p'.comp (Ideal.Quotient.mkₐ k _)) : RingHom.ker p'.toRingHom ^ N = ⊥ := by
  have hker : RingHom.ker p'.toRingHom ≤
      (RingHom.ker p.toRingHom).map (Ideal.Quotient.mk (RingHom.ker p.toRingHom ^ N)) := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_map_of_mem _ ((DFunLike.congr_fun hp y).trans hx)
  rw [← le_bot_iff, ← Ideal.map_quotient_self (RingHom.ker p.toRingHom ^ N), Ideal.map_pow]
  exact Ideal.pow_right_mono hker _

variable {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  {C : TwoChartCurve k} {π : H →ₐc[k] H'} [IsAlgClosed k] [CharZero k] [Algebra.Smooth k H]
  [Algebra.Smooth k H'] {μ : H →ₗ[k] k} {n m : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {c : Fin n → Fin n → H}
  {d : Fin m → Fin m → H'} {M : Matrix (Fin n) (Fin m) k}

/-- **Reductions lift along thickenings** if the normal bundle has no first cohomology. -/
theorem FamilyAlong.exists_thickening (hμ : IsNormalizedIntegral μ) (hπ : Function.Surjective π)
    (hM : IsNormalMatrix π b c d M) {B B₀ : Type u} [CommRing B] [Algebra k B] [CommRing B₀]
    [Algebra k B₀] {p : B →ₐ[k] B₀} (hp : Function.Surjective p)
    (sq : RingHom.ker p.toRingHom ^ 2 = ⊥) {E : TwoChartTorsor H C B} {E₀ : TwoChartTorsor H C B₀}
    (q : TwoChartTorsor.Hom p E E₀) {U₀ : TwoChartTorsor H' C B₀} (r₀ : FamilyAlong π E₀ U₀)
    (hs : Function.Surjective (U₀.cech d 0)) :
    ∃ (V : TwoChartTorsor H' C B) (v : TwoChartTorsor.Hom p V U₀) (s : FamilyAlong π E V),
      s.Commutes r₀ q v := by
  obtain ⟨U₁, ⟨u⟩⟩ : ∃ U₁ : TwoChartTorsor H' C B, Nonempty (TwoChartTorsor.Hom p U₁ U₀) := by
    obtain ⟨G, _, _, _, π', μ', hπ', hμ', ⟨O⟩⟩ := exists_ambient_orbitChart π hπ hμ
    have : Algebra.Smooth k G := smooth_of_charZero
    obtain ⟨N, e, σ, he, hσ, -, htop⟩ := exists_isSelfPairing_det_eq_one k G
    exact O.exists_thickening_family hπ' hσ he hμ' htop U₀ hp sq
  obtain ⟨N, e, σ, he, hσ, -, htop⟩ := exists_isSelfPairing_det_eq_one k H
  obtain ⟨T₁, ⟨r₁⟩⟩ := exists_familyAlong π hσ he hμ htop U₁
  obtain ⟨t, ht⟩ := r₁.exists_hom r₀ hσ he hμ htop u
  have hnil : RingHom.ker p ≤ nilradical B := fun x hx ↦
    mem_nilradical.2 ⟨2, Ideal.mem_bot.1 (sq ▸ Ideal.pow_mem_pow hx 2)⟩
  exact exists_familyAlong_lift hμ hp sq q ht (ht.formsReduce hπ hM hp
    (u.surjective_cech_of_ker_le hM.isComatrix_normal hp
      (hnil.trans Ideal.radical_le_jacobson) hs))

/-- **Reductions lift along nilpotent thickenings** if the normal bundle has no first
cohomology. -/
theorem FamilyAlong.exists_nilpotent_thickening (hμ : IsNormalizedIntegral μ)
    (hπ : Function.Surjective π) (hM : IsNormalMatrix π b c d M) {B₀ : Type u} [CommRing B₀]
    [Algebra k B₀] {E₀ : TwoChartTorsor H C B₀} {U₀ : TwoChartTorsor H' C B₀}
    (r₀ : FamilyAlong π E₀ U₀) (hs : Function.Surjective (U₀.cech d 0)) (N : ℕ) :
    ∀ {B : Type u} [CommRing B] [Algebra k B] (p : B →ₐ[k] B₀), Function.Surjective p →
      RingHom.ker p.toRingHom ^ (N + 1) = ⊥ → ∀ E : TwoChartTorsor H C B,
        Nonempty (TwoChartTorsor.Hom p E E₀) → ∃ V : TwoChartTorsor H' C B,
          Nonempty (TwoChartTorsor.Hom p V U₀) ∧ Nonempty (FamilyAlong π E V) := by
  induction N with
  | zero =>
    rintro B _ _ p hp hN E ⟨q⟩
    obtain ⟨V, v, s, -⟩ := r₀.exists_thickening hμ hπ hM hp
      (by rw [← le_bot_iff, ← hN]; exact Ideal.pow_le_pow_right one_le_two) q hs
    exact ⟨V, ⟨v⟩, ⟨s⟩⟩
  | succ N ih =>
    rintro B _ _ p hp hN E ⟨q⟩
    let I := RingHom.ker p.toRingHom
    let g : B →ₐ[k] B ⧸ I ^ (N + 1) := Ideal.Quotient.mkₐ k _
    let p' : B ⧸ I ^ (N + 1) →ₐ[k] B₀ := Ideal.Quotient.liftₐ (I ^ (N + 1)) p fun a ha ↦
      RingHom.mem_ker.1 (Ideal.pow_le_self N.succ_ne_zero ha)
    have hp' : p = p'.comp g := AlgHom.ext fun _ ↦ rfl
    obtain ⟨E', ⟨h⟩⟩ := E.exists_hom g
    obtain ⟨q', -⟩ := h.exists_factor hp' q
    have hsur : Function.Surjective p' := fun x ↦ (hp x).elim fun y hy ↦ ⟨g y, hy⟩
    have hpow := ker_pow_eq_bot_of_quotient hp'
    have hnil : RingHom.ker p' ≤ nilradical _ := fun x hx ↦
      mem_nilradical.2 ⟨N + 1, Ideal.mem_bot.1 (hpow ▸ Ideal.pow_mem_pow hx (N + 1))⟩
    have hsq : RingHom.ker g.toRingHom ^ 2 = ⊥ := by
      rw [show RingHom.ker g.toRingHom = I ^ (N + 1) from Ideal.mk_ker, ← pow_mul, ← le_bot_iff,
        ← hN]
      exact Ideal.pow_le_pow_right (by omega)
    obtain ⟨V', ⟨v'⟩, ⟨s'⟩⟩ := ih p' hsur hpow E' ⟨q'⟩
    obtain ⟨V, v, s, -⟩ := s'.exists_thickening hμ hπ hM (p := g) Ideal.Quotient.mk_surjective
      hsq h (v'.surjective_cech_of_ker_le hM.isComatrix_normal hsur
        (hnil.trans Ideal.radical_le_jacobson) hs)
    exact ⟨V, ⟨(v'.comp v).copy hp'⟩, ⟨s⟩⟩

end LanglandsSpectral

end
