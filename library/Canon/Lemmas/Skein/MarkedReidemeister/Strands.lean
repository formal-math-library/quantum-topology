/-
Curves in a band: the strands parallel to the core.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Framed
import Canon.Lemmas.Skein.SameBands.Components

/-!
# Strands of a band

A curve of the strip `ℝ × [-1, 1]` which closes up in a band of a family of annuli and Möbius
bands gives a closed curve of the manifold.  This file shows that systems of such curves which
are immersed and do not meet are core systems (`Skein.Fibred.IsCoreSystem`), and applies this to
the **level strands** of a band: the curves `s ↦ b i (k s, λ)` at a fixed level `λ ≠ 0`, which
run once around an annulus (`k = 1`) and twice around a Möbius band (`k = 2`).

## Main definitions and results

* `Skein.turns b i`: the number of times a level curve goes around the `i`-th band before it
  closes up.
* `Skein.IsTwistedBandFamily.isCoreSystem_comp`: curves of the strip of a band which are immersed
  and disjoint in the band form a core system.
* `Skein.IsTwistedBandFamily.isCoreSystem_levelStrand`: level strands at levels with different
  absolute values form a core system.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- The number of times a level curve of the `i`-th band of the family `b` goes around the band
before it closes up: once around an annulus, twice around a Möbius band. -/
def turns {M : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) : ℕ :=
  open Classical in
  if ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u) then 1 else 2

omit [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The number `turns b i` is positive. -/
theorem turns_pos (b : Fin n → ℝ × ℝ → M) (i : Fin n) : 0 < turns b i := by
  unfold turns
  split_ifs <;> norm_num

omit [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Going around a band as many times as a level curve does keeps the width coordinate. -/
theorem windSign_turns_mul (b : Fin n → ℝ × ℝ → M) (i : Fin n) (j : ℤ) :
    windSign b i (turns b i * j) = 1 := by
  unfold windSign turns
  split_ifs with h
  · rfl
  · have h2 : Even ((2 : ℕ) * j : ℤ) := ⟨j, by push_cast; ring⟩
    exact h2.neg_one_zpow

omit [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Going around a band a number of times keeps the width coordinate only if the number is a
multiple of the number of turns of the level curves. -/
theorem exists_eq_turns_mul_of_windSign (b : Fin n → ℝ × ℝ → M) (i : Fin n) {k : ℤ}
    (h : windSign b i k = 1) : ∃ j : ℤ, k = turns b i * j := by
  unfold windSign at h
  unfold turns
  split_ifs at h ⊢ with hper
  · exact ⟨k, by push_cast; ring⟩
  · rcases Int.even_or_odd k with he | ho
    · obtain ⟨j, hj⟩ := he
      exact ⟨j, by push_cast; omega⟩
    · rw [ho.neg_one_zpow] at h
      norm_num at h

namespace IsTwistedBandFamily

/-- A level curve closes up after its number of turns. -/
theorem apply_add_turns_mul (hb : IsTwistedBandFamily I b) (i : Fin n) (j : ℤ) (s u : ℝ) :
    b i (s + turns b i * j * (2 * Real.pi), u) = b i (s, u) := by
  have h := hb.apply_add_int_mul i (turns b i * j) s u
  rw [windSign_turns_mul, one_mul] at h
  rw [← h]
  push_cast
  rfl

/-- **Curves of the strip of a band.**  Smooth curves `ζ k` of the strip of the `i`-th band
which close up in the band after the time `1`, have nowhere vanishing velocity, and are embedded
and pairwise disjoint in the band, form a core system of the manifold. -/
theorem isCoreSystem_comp (hb : IsTwistedBandFamily I b) (i : Fin n) {m : ℕ}
    {ζ : Fin m → ℝ → ℝ × ℝ} (hζ : ∀ k, ContDiff ℝ ∞ (ζ k)) (hstrip : ∀ k s, |(ζ k s).2| ≤ 1)
    (hper : ∀ k s, b i (ζ k (s + 1)) = b i (ζ k s)) (hderiv : ∀ k s, deriv (ζ k) s ≠ 0)
    (hinj : ∀ k k' s s', b i (ζ k s) = b i (ζ k' s') → k = k' ∧ ∃ j : ℤ, s' = s + j) :
    Fibred.IsCoreSystem I fun k s => b i (ζ k s) := by
  refine ⟨fun k => (hb.1 i).comp (hζ k).contMDiff, hper, fun k s => ?_, hinj,
    fun k s => hb.2.2.2.2 i _ _ (abs_le.1 (hstrip k s))⟩
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (b i ∘ ζ k) s =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (ζ k s)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (ζ k) s) :=
    mfderiv_comp s ((hb.1 i).mdifferentiable (by simp) _)
      ((hζ k).contMDiff.mdifferentiable (by simp) s)
  intro (x : ℝ) (y : ℝ) hxy
  have hxy' : mfderiv 𝓘(ℝ, ℝ) I (b i ∘ ζ k) s x = mfderiv 𝓘(ℝ, ℝ) I (b i ∘ ζ k) s y := hxy
  rw [hcomp, mfderiv_eq_fderiv] at hxy'
  have h0 : fderiv ℝ (ζ k) s x = fderiv ℝ (ζ k) s y :=
    hb.2.2.1 i (ζ k s).1 (ζ k s).2 (abs_le.1 (hstrip k s)) hxy'
  have hd : HasDerivAt (ζ k) (deriv (ζ k) s) s :=
    ((hζ k).differentiable (by simp) s).hasDerivAt
  have e1 : ∀ z : ℝ, fderiv ℝ (ζ k) s z = z • deriv (ζ k) s := fun z => by
    rw [hd.hasFDerivAt.fderiv]
    simp
  rw [e1, e1] at h0
  have h1 : (x - y) • deriv (ζ k) s = 0 := by rw [sub_smul, h0, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right (hderiv k s))

/-- **Level strands.**  The level curves of the `i`-th band at two levels with different
absolute values, none of them the core, run around the band until they close up, form a core
system. -/
theorem isCoreSystem_levelStrand (hb : IsTwistedBandFamily I b) (i : Fin n) {ℓ : Fin 2 → ℝ}
    (h0 : ∀ k, ℓ k ≠ 0) (h1 : ∀ k, |ℓ k| ≤ 1) (hne : |ℓ 0| ≠ |ℓ 1|) :
    Fibred.IsCoreSystem I fun k s => b i (turns b i * (2 * Real.pi * s), ℓ k) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT : (0 : ℝ) < turns b i := by exact_mod_cast turns_pos b i
  refine hb.isCoreSystem_comp i (ζ := fun k s => (turns b i * (2 * Real.pi * s), ℓ k))
    (fun k => (contDiff_const.mul (contDiff_const.mul contDiff_id)).prodMk contDiff_const)
    (fun k s => h1 k) (fun k s => ?_) (fun k s => ?_) (fun k k' s s' h => ?_)
  · have h := hb.apply_add_turns_mul i 1 (turns b i * (2 * Real.pi * s)) (ℓ k)
    rw [← h]
    congr 2
    push_cast
    ring
  · have hd : HasDerivAt (fun s : ℝ => ((turns b i * (2 * Real.pi * s), ℓ k) : ℝ × ℝ))
        ((turns b i * (2 * Real.pi * 1) : ℝ), (0 : ℝ)) s :=
      (((hasDerivAt_id s).const_mul (2 * Real.pi)).const_mul (turns b i : ℝ)).prodMk
        (hasDerivAt_const s (ℓ k))
    rw [hd.deriv]
    intro h
    have h2 : (turns b i : ℝ) * (2 * Real.pi * 1) = 0 := congrArg Prod.fst h
    nlinarith
  · obtain ⟨-, j, hj, hu⟩ := hb.eq_and_exists_int_of_apply_eq (h1 k) (h1 k') h
    have habs : |ℓ k'| = |ℓ k| := by rw [hu, abs_windSign_mul]
    have hkk : k = k' := by
      by_contra hkk
      have : (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0) := by
        fin_cases k <;> fin_cases k' <;> simp_all
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne habs.symm
      · exact hne habs
    subst hkk
    refine ⟨rfl, ?_⟩
    have hw : windSign b i j = 1 := by
      rcases windSign_eq_one_or b i j with h | h
      · exact h
      · rw [h] at hu
        have : ℓ k = 0 := by linarith
        exact absurd this (h0 k)
    obtain ⟨j', rfl⟩ := exists_eq_turns_mul_of_windSign b i hw
    refine ⟨j', ?_⟩
    push_cast at hj
    have h3 : (turns b i : ℝ) * (2 * Real.pi) * (s' - s - j') = 0 := by linarith
    have h4 : s' - s - j' = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · nlinarith
      · exact h
    linarith

end IsTwistedBandFamily

end Skein
