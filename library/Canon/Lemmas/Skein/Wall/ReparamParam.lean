/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.Moves
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# A tangle param with other parameters

The bands of a boundary tangle are subsets, swept out by many maps.  Here a parametrisation of a
boundary tangle is read with other parameters along its bands: the components are renumbered, a
closed band is run through by a change of parameter of degree `1` or `-1`, and a band with ends
by a change of parameter of `[0, 1]` in either direction.  The result is a parametrisation of
the same boundary tangle with the same ends; a state is carried along, the two labels of a band
with ends being exchanged when its direction is reversed.

A band that crosses the wall over a curve vertically and transversally still does so when it is
run through with another parameter or made thinner, and a tangle param that crosses the wall
vertically and transversally, with distinct heights over each connected component of the wall, is
joined to its thinner bands by a wall isotopy: the width shrinks along a smooth path.

## Main statements

* `Skein.IsTangleParam.reparam`: a tangle param with other parameters is a tangle param of the
  same set with the same ends.
* `Skein.KRel.isVerticalCrossing_comp_fst`, `Skein.KRel.isVerticalCrossing_thinBand`: vertical
  crossings of the wall are kept by a change of the parameter along the band and by thinning.
* `Skein.KRel.isWallIsotopic_thinBand_of_isTangleParam`: the isotopy by the width is a wall
  isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### Changes of parameter of the line -/

/-- A differentiable function of the line whose derivative vanishes nowhere is injective. -/
theorem injective_of_forall_deriv_ne_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : ∀ s, deriv f s ≠ 0) : Injective f := by
  intro x y hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨z, -, hz⟩ := exists_deriv_eq_zero h hf.continuous.continuousOn hxy
    exact hf' z hz
  · obtain ⟨z, -, hz⟩ := exists_deriv_eq_zero h hf.continuous.continuousOn hxy.symm
    exact hf' z hz

/-- A function of the line that moves by the integer `ε` when its variable moves by `1` moves by
`k * ε` when its variable moves by the integer `k`. -/
theorem apply_add_intCast_of_apply_add_one {f : ℝ → ℝ} {ε : ℤ} (h : ∀ s, f (s + 1) = f s + ε)
    (k : ℤ) (s : ℝ) : f (s + k) = f s + (k * ε : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := h (s + (k : ℤ))
    rw [ih] at h1
    have h2 : s + ((k : ℤ) + 1 : ℤ) = s + (k : ℤ) + 1 := by push_cast; ring
    rw [h2, h1]
    push_cast
    ring
  | pred k ih =>
    have h1 := h (s + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    have h2 : s + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [h2, ih] at h1
    have h3 : f (s + ((-(k : ℤ) - 1 : ℤ) : ℝ)) = f s + ((-(k : ℤ) * ε : ℤ) : ℝ) - ε := by
      rw [h1]
      ring
    rw [h3]
    push_cast
    ring

/-- A continuous function of the line that moves by `1` or by `-1` when its variable moves by
`1` is onto. -/
theorem surjective_of_apply_add_one {f : ℝ → ℝ} (hf : Continuous f) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h : ∀ s, f (s + 1) = f s + ε) : Surjective f := by
  intro u
  obtain ⟨N, hN⟩ := exists_nat_ge |u - f 0|
  have h1 := apply_add_intCast_of_apply_add_one h (N : ℤ) 0
  have h2 := apply_add_intCast_of_apply_add_one h (-(N : ℤ)) 0
  have hu := abs_le.1 hN
  have hmem : u ∈ uIcc (f (0 + ((-(N : ℤ) : ℤ) : ℝ))) (f (0 + ((N : ℤ) : ℝ))) := by
    rw [h1, h2, mem_uIcc]
    rcases hε with rfl | rfl
    · left
      push_cast
      constructor <;> linarith [hu.1, hu.2]
    · right
      push_cast
      constructor <;> linarith [hu.1, hu.2]
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hf.continuousOn hmem
  exact ⟨s, hs⟩

/-- A change of parameter of `[0, 1]`, a function of the line with nowhere vanishing derivative
that sends `[0, 1]` onto itself, is injective and sends the two ends of `[0, 1]` to the two
ends, in either order. -/
theorem injective_and_ends_of_image_Icc {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    (hκ' : ∀ t, deriv κ t ≠ 0) (himg : κ '' Icc 0 1 = Icc 0 1) :
    Injective κ ∧ (κ 0 = 0 ∧ κ 1 = 1 ∨ κ 0 = 1 ∧ κ 1 = 0) := by
  have hinj := injective_of_forall_deriv_ne_zero hκ hκ'
  refine ⟨hinj, ?_⟩
  have h0 : κ 0 ∈ Icc (0 : ℝ) 1 := by
    rw [← himg]
    exact mem_image_of_mem κ (left_mem_Icc.2 zero_le_one)
  have h1 : κ 1 ∈ Icc (0 : ℝ) 1 := by
    rw [← himg]
    exact mem_image_of_mem κ (right_mem_Icc.2 zero_le_one)
  obtain ⟨t₀, ht₀, hκ₀⟩ : (0 : ℝ) ∈ κ '' Icc 0 1 := by
    rw [himg]
    exact left_mem_Icc.2 zero_le_one
  obtain ⟨t₁, ht₁, hκ₁⟩ : (1 : ℝ) ∈ κ '' Icc 0 1 := by
    rw [himg]
    exact right_mem_Icc.2 zero_le_one
  rcases hκ.continuous.strictMono_of_inj hinj with hmono | hanti
  · left
    constructor
    · have := hmono.monotone ht₀.1
      rw [hκ₀] at this
      exact le_antisymm this h0.1
    · have := hmono.monotone ht₁.2
      rw [hκ₁] at this
      exact le_antisymm h1.2 this
  · right
    constructor
    · have := hanti.antitone ht₁.1
      rw [hκ₁] at this
      exact le_antisymm h0.2 this
    · have := hanti.antitone ht₀.2
      rw [hκ₀] at this
      exact le_antisymm this h1.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### The sets of a tangle param with other parameters -/

section Sets

variable {M : Type*} {m m' : ℕ}

/-- The change of parameters `(t, s) ↦ (κ t, s)` of a band with ends sends the rectangle into
itself when `κ` sends `[0, 1]` into itself. -/
theorem prodMap_mem_bandRect {κ : ℝ → ℝ} (himg : κ '' Icc 0 1 = Icc 0 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : (κ p.1, p.2) ∈ bandRect := by
  refine ⟨?_, hp.2⟩
  rw [← himg]
  exact mem_image_of_mem κ hp.1

/-- Bands with ends read with other parameters along the bands, renumbered, sweep out the same
set. -/
theorem arcBandSet_reparam (al : Fin m' → ℝ × ℝ → M) (τ : Fin m ≃ Fin m') {κ : Fin m → ℝ → ℝ}
    (himg : ∀ j, κ j '' Icc 0 1 = Icc 0 1) :
    arcBandSet (fun j (p : ℝ × ℝ) => al (τ j) (κ j p.1, p.2)) = arcBandSet al := by
  ext x
  simp only [arcBandSet, mem_iUnion]
  constructor
  · rintro ⟨j, p, hp, rfl⟩
    exact ⟨τ j, (κ j p.1, p.2), prodMap_mem_bandRect (himg j) hp, rfl⟩
  · rintro ⟨j', p, hp, rfl⟩
    obtain ⟨t, ht, hκt⟩ : p.1 ∈ κ (τ.symm j') '' Icc 0 1 := by
      rw [himg]
      exact hp.1
    refine ⟨τ.symm j', (t, p.2), ⟨ht, hp.2⟩, ?_⟩
    change al (τ (τ.symm j')) (κ (τ.symm j') t, p.2) = al j' p
    rw [hκt, τ.apply_symm_apply]

/-- The ends of bands read with other parameters along the bands, renumbered: the two labels of
a band are exchanged when the change of parameter reverses its direction. -/
theorem bandEnds_reparam {L : Type*} (al : Fin m' → ℝ × ℝ → M) (τ : Fin m ≃ Fin m')
    {κ : Fin m → ℝ → ℝ} (hκ : ∀ j, κ j 0 = 0 ∧ κ j 1 = 1 ∨ κ j 0 = 1 ∧ κ j 1 = 0)
    (σ' : Fin m' → Bool → L) :
    bandEnds (fun j (p : ℝ × ℝ) => al (τ j) (κ j p.1, p.2))
        (fun j b => σ' (τ j) (decide (κ j (cond b 1 0) = 1))) = bandEnds al σ' := by
  funext l
  ext x
  simp only [bandEnds, mem_ofPred_eq, cond_false, cond_true]
  constructor
  · rintro ⟨j, s, hs, h⟩
    refine ⟨τ j, s, hs, ?_⟩
    rcases hκ j with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simpa [h0, h1] using h
    · simpa [h0, h1, or_comm] using h
  · rintro ⟨j', s, hs, h⟩
    refine ⟨τ.symm j', s, hs, ?_⟩
    rw [τ.apply_symm_apply]
    rcases hκ (τ.symm j') with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simpa [h0, h1] using h
    · simpa [h0, h1, or_comm] using h

end Sets

/-! ### A tangle param with other parameters -/

/-- **A tangle param with other parameters.**  A parametrisation of a boundary tangle with other
parameters (the components renumbered, the closed bands run through by changes of parameter of
degree `± 1`, the bands with ends by changes of parameter of `[0, 1]` in either direction) is a
parametrisation of the same boundary tangle, with the same ends, the states being carried
along. -/
theorem _root_.Skein.IsTangleParam.reparam {X : Set S} {n m n' m' : ℕ}
    {cl : Fin n' → ℝ × ℝ → S × ℝ} {al : Fin m' → ℝ × ℝ → S × ℝ}
    (hp : IsTangleParam I X cl al) (σ : Fin n ≃ Fin n') (τ : Fin m ≃ Fin m')
    {ρ : Fin n → ℝ → ℝ} {κ : Fin m → ℝ → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i) ∧ (∀ s, deriv (ρ i) s ≠ 0) ∧
      ((∀ s, ρ i (s + 1) = ρ i s + 1) ∨ ∀ s, ρ i (s + 1) = ρ i s - 1))
    (hκ : ∀ j, ContDiff ℝ ∞ (κ j) ∧ (∀ t, deriv (κ j) t ≠ 0) ∧ κ j '' Icc 0 1 = Icc 0 1) :
    IsTangleParam I X (fun i p => cl (σ i) (ρ i p.1, p.2)) (fun j p => al (τ j) (κ j p.1, p.2)) ∧
      bandSystemSet (fun i p => cl (σ i) (ρ i p.1, p.2)) (fun j p => al (τ j) (κ j p.1, p.2)) =
        bandSystemSet cl al ∧
      ∀ {L : Type*} (σ' : Fin m' → Bool → L),
        bandEnds (fun j p => al (τ j) (κ j p.1, p.2))
          (fun j b => σ' (τ j) (decide (κ j (cond b 1 0) = 1))) = bandEnds al σ' := by
  obtain ⟨⟨hc, hsm, hder, hinj, hbd, hdisj⟩, hends, hmono, hheight⟩ := hp
  -- the changes of parameter of the closed bands
  have hdeg : ∀ i, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ s, ρ i (s + 1) = ρ i s + ε := by
    intro i
    rcases (hρ i).2.2 with h | h
    · exact ⟨1, Or.inl rfl, fun s => by rw [h s]; simp⟩
    · exact ⟨-1, Or.inr rfl, fun s => by rw [h s]; push_cast; ring⟩
  have hρinj : ∀ i, Injective (ρ i) := fun i =>
    injective_of_forall_deriv_ne_zero ((hρ i).1.differentiable (by simp)) (hρ i).2.1
  have hcfam : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i (p : ℝ × ℝ) => cl (σ i) (ρ i p.1, p.2) := by
    refine Fibred.isBandFamily_reparam hc σ (fun i => (hρ i).1) (fun i => (hρ i).2.1)
      (fun i s => ?_) fun i s s' => ?_
    · obtain ⟨ε, -, hε⟩ := hdeg i
      exact ⟨ε, hε s⟩
    · rintro ⟨k, hk⟩
      obtain ⟨ε, hε1, hε⟩ := hdeg i
      refine ⟨k * ε, hρinj i ?_⟩
      rw [apply_add_intCast_of_apply_add_one hε, hk]
      rcases hε1 with rfl | rfl <;> push_cast <;> ring
  have hcset : bandSet (fun i (p : ℝ × ℝ) => cl (σ i) (ρ i p.1, p.2)) = bandSet cl := by
    refine Fibred.bandSet_reparam hc.2.1 σ fun i u => ?_
    obtain ⟨ε, hε1, hε⟩ := hdeg i
    obtain ⟨s, hs⟩ := surjective_of_apply_add_one (hρ i).1.continuous hε1 hε u
    exact ⟨s, 0, by rw [hs]; simp⟩
  -- the changes of parameter of the bands with ends
  have hκf : ∀ j, Injective (κ j) ∧ (κ j 0 = 0 ∧ κ j 1 = 1 ∨ κ j 0 = 1 ∧ κ j 1 = 0) := fun j =>
    injective_and_ends_of_image_Icc ((hκ j).1.differentiable (by simp)) (hκ j).2.1 (hκ j).2.2
  have hmem : ∀ j, ∀ p ∈ bandRect, ((κ j p.1, p.2) : ℝ × ℝ) ∈ bandRect := fun j p hp =>
    prodMap_mem_bandRect (hκ j).2.2 hp
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), κ j t ∈ ({0, 1} : Set ℝ) := by
    rintro j t (rfl | rfl)
    · rcases (hκf j).2 with ⟨h0, -⟩ | ⟨h0, -⟩
      · exact Or.inl h0
      · exact Or.inr h0
    · rcases (hκf j).2 with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact Or.inr h1
      · exact Or.inl h1
  have haset : arcBandSet (fun j (p : ℝ × ℝ) => al (τ j) (κ j p.1, p.2)) = arcBandSet al :=
    arcBandSet_reparam al τ fun j => (hκ j).2.2
  have hset : bandSystemSet (fun i (p : ℝ × ℝ) => cl (σ i) (ρ i p.1, p.2))
      (fun j (p : ℝ × ℝ) => al (τ j) (κ j p.1, p.2)) = bandSystemSet cl al := by
    unfold bandSystemSet
    rw [hcset, haset]
  have hΦ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (κ j p.1, p.2) := fun j =>
    ((hκ j).1.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨⟨⟨hcfam, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' e => ?_,
    fun j p hp => ?_, ?_⟩, fun j t ht s hs => hends (τ j) (κ j t) (hend j t ht) s hs,
    fun j t ht => hmono (τ j) (κ j t) (hend j t ht), ?_⟩, hset,
    fun σ' => bandEnds_reparam al τ (fun j => (hκf j).2) σ'⟩
  · exact (hsm (τ j)).comp (hΦ j).contMDiff.contMDiffOn (hmem j)
  · -- the chain rule: the change of parameters has an injective derivative
    set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (κ j q.1, q.2)
    have hκd : HasDerivAt (κ j) (deriv (κ j) p.1) p.1 :=
      ((hκ j).1.differentiable (by simp) p.1).hasDerivAt
    have hΦd : HasFDerivAt Φ ((deriv (κ j) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (hκd.comp_hasFDerivAt p hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ p :=
      hΦd.differentiableAt.mdifferentiableAt
    have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (al (τ j)) bandRect (Φ p) :=
      (hsm (τ j)).mdifferentiableOn (by simp) _ (hmem j p hp)
    have hu := TangleStack.uniqueMDiffOn_bandRect p hp
    have hcomp : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (al (τ j) ∘ Φ) bandRect p =
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (al (τ j)) bandRect (Φ p)).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ bandRect p) :=
      mfderivWithin_comp p hg hA.mdifferentiableWithinAt (hmem j) hu
    have hAd : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ bandRect p =
        (deriv (κ j) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      rw [mfderivWithin_eq_mfderiv hu hA, mfderiv_eq_fderiv]
      exact hΦd.fderiv
    have hinjΦ : Injective ((deriv (κ j) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      intro x y hxy
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hxy
      have e1' : deriv (κ j) p.1 * x.1 = deriv (κ j) p.1 * y.1 := e1
      exact Prod.ext (mul_left_cancel₀ ((hκ j).2.1 p.1) e1') e2
    change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (al (τ j) ∘ Φ) bandRect p)
    rw [hcomp, hAd]
    exact (hder (τ j) _ (hmem j p hp)).comp hinjΦ
  · obtain ⟨hj, hpp⟩ := hinj (τ j) (τ j') _ (hmem j p hp) _ (hmem j' p' hp') e
    have hjj : j = j' := τ.injective hj
    subst hjj
    rw [Prod.mk.injEq] at hpp
    exact ⟨rfl, Prod.ext ((hκf j).1 hpp.1) hpp.2⟩
  · rw [hbd (τ j) _ (hmem j p hp)]
    change κ j p.1 = 0 ∨ κ j p.1 = 1 ↔ p.1 = 0 ∨ p.1 = 1
    rcases (hκf j).2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · constructor
      · rintro (h | h)
        · exact Or.inl ((hκf j).1 (h.trans h0.symm))
        · exact Or.inr ((hκf j).1 (h.trans h1.symm))
      · rintro (h | h)
        · exact Or.inl (h ▸ h0)
        · exact Or.inr (h ▸ h1)
    · constructor
      · rintro (h | h)
        · exact Or.inr ((hκf j).1 (h.trans h1.symm))
        · exact Or.inl ((hκf j).1 (h.trans h0.symm))
      · rintro (h | h)
        · exact Or.inr (h ▸ h0)
        · exact Or.inl (h ▸ h1)
  · rw [hcset, haset]
    exact hdisj
  · rw [hset]
    exact hheight

/-! ### Vertical crossings of the wall -/

/-- A band which crosses the wall vertically and transversally does so when it is run through
with another parameter. -/
theorem isVerticalCrossing_comp_fst {W : Set S} {b : ℝ × ℝ → S × ℝ} {r : ℝ → ℝ} {p : ℝ × ℝ}
    (hr : DifferentiableAt ℝ r p.1) (hr' : deriv r p.1 ≠ 0)
    (h : IsVerticalCrossing I W b (r p.1, p.2)) :
    IsVerticalCrossing I W (fun q => b (r q.1, q.2)) p := by
  obtain ⟨h1, h2, U, hU, φ, hφ, hWU, d, hd, hder⟩ := h
  refine ⟨h1, h2, U, hU, φ, hφ, hWU, d * deriv r p.1, mul_ne_zero hd hr', ?_⟩
  exact hder.comp p.1 hr.hasDerivAt

/-- A band which crosses the wall vertically and transversally does so when it is made
thinner. -/
theorem isVerticalCrossing_thinBand {W : Set S} {k : ℕ} {b : Fin k → ℝ × ℝ → S × ℝ} {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) {i : Fin k} {p : ℝ × ℝ}
    (h : IsVerticalCrossing I W (b i) (p.1, w * p.2)) :
    IsVerticalCrossing I W (thinBand w b i) p := by
  obtain ⟨h1, h2, h3⟩ := h
  have hmaps : MapsTo (fun s : ℝ => w * s) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    intro s hs
    have hs' : |w * s| ≤ 1 := by
      rw [abs_mul, abs_of_pos hw]
      exact (mul_le_of_le_one_right hw.le (abs_le.2 hs)).trans hw1
    exact abs_le.1 hs'
  obtain ⟨t, s⟩ := p
  refine ⟨fun s' hs' => ?_, ?_, ?_⟩
  · rw [thinBand_apply, thinBand_apply]
    exact h1 (w * s') (hmaps hs')
  · have hmul : StrictMonoOn (fun s : ℝ => w * s) (Icc (-1 : ℝ) 1) :=
      (strictMono_mul_left_of_pos hw).strictMonoOn _
    refine (h2.comp hmul hmaps).congr fun s' _ => ?_
    rw [thinBand_apply]
    rfl
  · have hfun : (fun t' => (thinBand w b i (t', s)).1) = fun t' => (b i (t', w * s)).1 := by
      funext t'
      rw [thinBand_apply]
    change IsTransverseAtB I W (fun t' => (thinBand w b i (t', s)).1) t
    rw [hfun]
    exact h3

/-! ### The isotopy by the width is a wall isotopy -/

/-- **The isotopy by the width is a wall isotopy.**  A stated tangle whose parametrisation
crosses the wall vertically and transversally, with distinct heights over each component of the
wall, is joined by a wall isotopy to the stated tangle of its bands made thinner by a factor
`0 < w ≤ 1`. -/
theorem isWallIsotopic_thinBand_of_isTangleParam [IsManifold I ∞ S] {W : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I (I.boundary S) c a)
    (hc : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (c i p).1 ∈ W → IsVerticalCrossing I W (c i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ W → IsVerticalCrossing I W (a j) p)
    (hdist : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    (σ : Fin m → Bool → ℤˣ) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {T T' : StatedSurfaceTangle I S} (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (hT' : T'.1 = (bandSystemSet (thinBand w c) (thinBand w a), bandEnds (thinBand w a) σ)) :
    StatedTangle.IsWallIsotopic W T T' := by
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, widthPath w p.1 * p.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (((contDiff_widthPath w).comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
  have hfun : ∀ {M : Type _} {k : ℕ} (b : Fin k → ℝ × ℝ → M) (i : Fin k),
      (fun p : ℝ × ℝ × ℝ => thinBand (widthPath w p.1) b i p.2) =
        b i ∘ fun p : ℝ × ℝ × ℝ => (p.2.1, widthPath w p.1 * p.2.2) := by
    intro M k b i
    funext p
    simp [thinBand, widthAffine]
  have hpos := widthPath_pos hw hw1
  have hle := widthPath_le_one hw1
  have hrect : ∀ u, ∀ p ∈ bandRect, ((p.1, widthPath w u * p.2) : ℝ × ℝ) ∈ bandRect := by
    intro u p hp
    have := widthAffine_mem_bandRect (hpos u) (hle u) hp
    rwa [← Prod.mk.eta (p := p), widthAffine_apply, zero_add] at this
  have hstrip : ∀ u, ∀ s ∈ Icc (-1 : ℝ) 1, widthPath w u * s ∈ Icc (-1 : ℝ) 1 := by
    intro u s hs
    have hs' : |widthPath w u * s| ≤ 1 := by
      rw [abs_mul, abs_of_pos (hpos u)]
      exact (mul_le_of_le_one_right (hpos u).le (abs_le.2 hs)).trans (hle u)
    exact abs_le.1 hs'
  refine ⟨n, m, fun u => thinBand (widthPath w u) c, fun u => thinBand (widthPath w u) a, σ,
    ⟨fun i => ?_, fun j => ?_⟩, fun u _ => ⟨h.thinBand (hpos u) (hle u), fun i p hp hpW => ?_,
      fun j p hp hpW => ?_, fun p hp q hq => ?_⟩, ?_, ?_⟩
  · rw [hfun c i]
    exact (h.1.1.1 i).comp hφ.contMDiff
  · rw [hfun a j]
    refine (h.1.2.1 j).comp hφ.contMDiff.contMDiffOn ?_
    rintro ⟨u, p⟩ ⟨-, hp⟩
    exact hrect u p hp
  · obtain ⟨t, s⟩ := p
    have hpW' : (c i (t, widthPath w u * s)).1 ∈ W := by
      rw [← thinBand_apply (widthPath w u) c i t s]
      exact hpW
    exact isVerticalCrossing_thinBand (hpos u) (hle u)
      (hc i (t, widthPath w u * s) (hstrip u s hp) hpW')
  · obtain ⟨t, s⟩ := p
    have hpW' : (a j (t, widthPath w u * s)).1 ∈ W := by
      rw [← thinBand_apply (widthPath w u) a j t s]
      exact hpW
    exact isVerticalCrossing_thinBand (hpos u) (hle u)
      (ha j (t, widthPath w u * s) (hrect u (t, s) hp) hpW')
  · have hsub : bandSystemSet (thinBand (widthPath w u) c) (thinBand (widthPath w u) a) ⊆
        bandSystemSet c a := by
      refine union_subset_union ?_ ?_
      · rintro x ⟨i, s, t, ht, rfl⟩
        rw [thinBand_apply]
        exact ⟨i, s, widthPath w u * t, abs_le.2 (hstrip u t (abs_le.1 ht)), rfl⟩
      · intro x hx
        obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
        refine mem_iUnion.2 ⟨j, (p.1, widthPath w u * p.2), hrect u p hp, ?_⟩
        rw [← Prod.mk.eta (p := p), thinBand_apply]
    exact hdist p (hsub hp) q (hsub hq)
  · simp only [hT, widthPath_zero, thinBand_one]
  · simp only [hT', widthPath_one]

end Skein.KRel
