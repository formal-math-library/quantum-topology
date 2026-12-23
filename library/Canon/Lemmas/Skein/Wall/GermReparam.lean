/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.FamilyTrans
import Canon.Lemmas.Skein.Wall.ReparamEquiv

/-!
# Germs of tangles with other parameters

A germ of a tangle read with other parameters along its bands (the components renumbered, the
closed bands run through by changes of parameter of degree `± 1`, the bands with ends by changes
of parameter of `[0, 1]` in either direction) is a germ of a tangle, and a smooth family of such
changes of parameter gives a family of germs.

Two germs of tangles of which one is the other with other parameters, to first order along the
cores (`Skein.KRel.IsReparam`), are joined by a family of germs of tangles, up to the
renumbering of the components and the reversal of some of them: the second germ read with the
parameters of the first has the cores and the tangent planes of the first, so that it is a
framing of these cores in the class of the first, after the closed bands on the other side have
been turned over (`Skein.KRel.framingHomotopic_flip`,
`Skein.KRel.framingHomotopic_of_not_opposite`); and the changes of parameter are joined to the
identity, or to the reversal, by convex combinations.

## Main results

* `Skein.KRel.IsTangleGerm.reparam`: a germ of a tangle with other parameters is a germ.
* `Skein.KRel.IsTangleGerm.isTangleGermFamily_reparam`: a family of changes of parameter gives a
  family of germs.
* `Skein.KRel.IsTangleGerm.exists_isTangleGermFamily_of_isReparam`: germs which differ by the
  parameters are joined by a family of germs, up to renumbering and reversal of components.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### The sign of the derivative of a change of parameter -/

/-- A continuous function of the line which vanishes nowhere is positive everywhere or negative
everywhere. -/
theorem forall_pos_or_forall_neg_of_forall_ne_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ s, f s ≠ 0) : (∀ s, 0 < f s) ∨ ∀ s, f s < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := hcon
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨s, hs⟩ ⟨s', hs'⟩
  exact h x hx

/-- The derivative of a smooth function of the line with nowhere vanishing derivative has, at
all points, the sign of the increment `e = ± 1` of the function from `0` to `1`. -/
theorem mul_deriv_pos_of_sub_eq {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : ∀ s, deriv r s ≠ 0)
    {e : ℝ} (he : e = 1 ∨ e = -1) (h : r 1 - r 0 = e) (s : ℝ) : 0 < e * deriv r s := by
  have hd : Differentiable ℝ r := hr.differentiable (by simp)
  have hc : Continuous (deriv r) := hr.continuous_deriv (by simp)
  obtain ⟨ξ, -, hξ⟩ := exists_deriv_eq_slope r zero_lt_one hd.continuous.continuousOn
    hd.differentiableOn
  rw [h, sub_zero, div_one] at hξ
  rcases forall_pos_or_forall_neg_of_forall_ne_zero hc hr' with hp | hn
  · have h1 := hp ξ
    rw [hξ] at h1
    rcases he with rfl | rfl
    · simpa using hp s
    · norm_num at h1
  · have h1 := hn ξ
    rw [hξ] at h1
    rcases he with rfl | rfl
    · norm_num at h1
    · have := hn s
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### A germ with other parameters -/

/-- **A germ of a tangle with other parameters.**  A germ of a tangle read with other
parameters along its bands (the components renumbered, the closed bands run through by changes
of parameter of degree `± 1`, the bands with ends by changes of parameter of `[0, 1]` in either
direction) is a germ of a tangle. -/
theorem IsTangleGerm.reparam {X : Set S} {n m n' m' : ℕ} {c : Fin n' → ℝ × ℝ → S × ℝ}
    {a : Fin m' → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) (σ : Fin n ≃ Fin n')
    (τ : Fin m ≃ Fin m') {ρ : Fin n → ℝ → ℝ} {κ : Fin m → ℝ → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i) ∧ (∀ s, deriv (ρ i) s ≠ 0) ∧
      ((∀ s, ρ i (s + 1) = ρ i s + 1) ∨ ∀ s, ρ i (s + 1) = ρ i s - 1))
    (hκ : ∀ j, ContDiff ℝ ∞ (κ j) ∧ (∀ t, deriv (κ j) t ≠ 0) ∧ κ j '' Icc 0 1 = Icc 0 1) :
    IsTangleGerm I X (fun i p => c (σ i) (ρ i p.1, p.2)) (fun j p => a (τ j) (κ j p.1, p.2)) := by
  have hdeg : ∀ i, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ s, ρ i (s + 1) = ρ i s + ε := by
    intro i
    rcases (hρ i).2.2 with h | h
    · exact ⟨1, Or.inl rfl, fun s => by rw [h s]; simp⟩
    · exact ⟨-1, Or.inr rfl, fun s => by rw [h s]; push_cast; ring⟩
  have hρd : ∀ i s, DifferentiableAt ℝ (ρ i) s := fun i s =>
    ((hρ i).1.differentiable (by simp)).differentiableAt
  have hκd : ∀ j t, DifferentiableAt ℝ (κ j) t := fun j t =>
    ((hκ j).1.differentiable (by simp)).differentiableAt
  have hρinj : ∀ i, Injective (ρ i) := fun i =>
    injective_of_forall_deriv_ne_zero ((hρ i).1.differentiable (by simp)) (hρ i).2.1
  have hκf : ∀ j, Injective (κ j) ∧ (κ j 0 = 0 ∧ κ j 1 = 1 ∨ κ j 0 = 1 ∧ κ j 1 = 0) := fun j =>
    injective_and_ends_of_image_Icc ((hκ j).1.differentiable (by simp)) (hκ j).2.1 (hκ j).2.2
  have hκmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, κ j t ∈ Icc (0 : ℝ) 1 := fun j t ht =>
    (hκ j).2.2 ▸ mem_image_of_mem _ ht
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), κ j t ∈ ({0, 1} : Set ℝ) := by
    rintro j t (rfl | rfl)
    · rcases (hκf j).2 with ⟨h0, -⟩ | ⟨h0, -⟩
      · exact Or.inl h0
      · exact Or.inr h0
    · rcases (hκf j).2 with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact Or.inr h1
      · exact Or.inl h1
  have hendiff : ∀ j t, (κ j t = 0 ∨ κ j t = 1) ↔ (t = 0 ∨ t = 1) := by
    intro j t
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
  have hΦc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (ρ i p.1, p.2) := fun i =>
    ((hρ i).1.comp contDiff_fst).prodMk contDiff_snd
  have hΦa : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (κ j p.1, p.2) := fun j =>
    ((hκ j).1.comp contDiff_fst).prodMk contDiff_snd
  have hmaps : ∀ j, MapsTo (fun p : ℝ × ℝ => (κ j p.1, p.2)) (Icc (0 : ℝ) 1 ×ˢ univ)
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun j p hp => ⟨hκmem j p.1 hp.1, mem_univ _⟩
  obtain ⟨hsm, hper, hder, hinj, hint⟩ := hg.closed
  refine ⟨⟨fun i => (hsm (σ i)).comp (hΦc i).contMDiff, fun i s t => ?_, fun i s => ?_,
      fun i j s s' e => ?_, fun i s => hint (σ i) (ρ i s)⟩,
    fun j => (hg.contMDiffOn (τ j)).comp (hΦa j).contMDiff.contMDiffOn (hmaps j),
    fun j t ht => ?_, fun j j' t ht t' ht' e => ?_,
    fun i s j t ht => hg.closed_ne_arc (σ i) (ρ i s) (τ j) (κ j t) (hκmem j t ht),
    fun j t ht s => ?_, fun j t ht s => hg.end_vertical (τ j) (κ j t) (hend j t ht) s,
    fun j t ht => hg.end_upward (τ j) (κ j t) (hend j t ht),
    fun j j' t ht t' ht' hcc hh => ?_⟩
  · change c (σ i) (ρ i (s + 1), t) = c (σ i) (ρ i s, t)
    rcases (hρ i).2.2 with h | h
    · rw [h s]
      exact hper (σ i) (ρ i s) t
    · rw [h s]
      have := hper (σ i) (ρ i s - 1) t
      rw [sub_add_cancel] at this
      exact this.symm
  · have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c (σ i)) (ρ i s, 0) :=
      (hsm (σ i)).mdifferentiable (by simp) _
    intro (v : ℝ × ℝ) (w : ℝ × ℝ) hvw
    have hvw' := ((mfderiv_comp_fst_apply hf (hρd i s) v).symm.trans hvw).trans
      (mfderiv_comp_fst_apply hf (hρd i s) w)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hder (σ i) (ρ i s) hvw')
    exact Prod.ext (mul_left_cancel₀ ((hρ i).2.1 s) e1) e2
  · obtain ⟨hij, k, hk⟩ := hinj (σ i) (σ j) (ρ i s) (ρ j s') e
    have hij' : i = j := σ.injective hij
    subst hij'
    obtain ⟨ε, hε1, hε⟩ := hdeg i
    refine ⟨rfl, k * ε, hρinj i ?_⟩
    rw [apply_add_intCast_of_apply_add_one hε, hk]
    rcases hε1 with rfl | rfl <;> push_cast <;> ring
  · -- the chain rule: the change of parameters has an injective derivative
    set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (κ j q.1, q.2)
    have hp : ((t, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
    have hΦd : HasFDerivAt Φ ((deriv (κ j) t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, (0 : ℝ)) :=
      ((hκd j t).hasDerivAt.comp_hasFDerivAt (t, (0 : ℝ)) hasFDerivAt_fst).prodMk
        hasFDerivAt_snd
    have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ (t, (0 : ℝ)) :=
      hΦd.differentiableAt.mdifferentiableAt
    have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a (τ j))
        (Icc (0 : ℝ) 1 ×ˢ univ) (Φ (t, (0 : ℝ))) :=
      (hg.contMDiffOn (τ j)).mdifferentiableOn (by simp) _ (hmaps j hp)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
        ((t, 0) : ℝ × ℝ) :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) _ hp)
    have hcomp : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a (τ j) ∘ Φ)
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, (0 : ℝ)) =
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a (τ j)) (Icc (0 : ℝ) 1 ×ˢ univ)
          (Φ (t, (0 : ℝ)))).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ (Icc (0 : ℝ) 1 ×ˢ univ) (t, (0 : ℝ))) :=
      mfderivWithin_comp (t, (0 : ℝ)) hgd hA.mdifferentiableWithinAt (hmaps j) hu
    have hAd : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ (Icc (0 : ℝ) 1 ×ˢ univ)
        (t, (0 : ℝ)) = (deriv (κ j) t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      rw [mfderivWithin_eq_mfderiv hu hA, mfderiv_eq_fderiv]
      exact hΦd.fderiv
    have hinjΦ : Injective ((deriv (κ j) t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      intro x y hxy
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hxy
      have e1' : deriv (κ j) t * x.1 = deriv (κ j) t * y.1 := e1
      exact Prod.ext (mul_left_cancel₀ ((hκ j).2.1 t) e1') e2
    change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a (τ j) ∘ Φ)
      (Icc (0 : ℝ) 1 ×ˢ univ) (t, (0 : ℝ)))
    rw [hcomp, hAd]
    exact (hg.injective_mfderivWithin (τ j) _ (hκmem j t ht)).comp hinjΦ
  · obtain ⟨hj, htt⟩ := hg.arc_injective (τ j) (τ j') _ (hκmem j t ht) _ (hκmem j' t' ht') e
    have hjj : j = j' := τ.injective hj
    subst hjj
    exact ⟨rfl, (hκf j).1 htt⟩
  · change a (τ j) (κ j t, s) ∈ _ ↔ _
    rw [hg.mem_boundary_iff (τ j) (κ j t) (hκmem j t ht) s]
    exact hendiff j t
  · obtain ⟨hj, htt⟩ := hg.end_height (τ j) (τ j') (κ j t) (hend j t ht) (κ j' t')
      (hend j' t' ht') hcc hh
    have hjj : j = j' := τ.injective hj
    subst hjj
    exact ⟨rfl, (hκf j).1 htt⟩

/-- **A family of changes of parameter.**  A germ of a tangle read with parameters which depend
smoothly on the time, and are changes of parameter at all times, is a family of germs of
tangles. -/
theorem IsTangleGerm.isTangleGermFamily_reparam {X : Set S} {n m n' m' : ℕ}
    {c : Fin n' → ℝ × ℝ → S × ℝ} {a : Fin m' → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (σ : Fin n ≃ Fin n') (τ : Fin m ≃ Fin m') {ρ : ℝ → Fin n → ℝ → ℝ} {κ : ℝ → Fin m → ℝ → ℝ}
    (hρs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 i q.2)
    (hκs : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => κ q.1 j q.2)
    (hρ : ∀ u i, (∀ s, deriv (ρ u i) s ≠ 0) ∧
      ((∀ s, ρ u i (s + 1) = ρ u i s + 1) ∨ ∀ s, ρ u i (s + 1) = ρ u i s - 1))
    (hκ : ∀ u j, (∀ t, deriv (κ u j) t ≠ 0) ∧ κ u j '' Icc 0 1 = Icc 0 1) :
    IsTangleGermFamily I X (fun u i p => c (σ i) (ρ u i p.1, p.2))
      (fun u j p => a (τ j) (κ u j p.1, p.2)) := by
  have hρu : ∀ u i, ContDiff ℝ ∞ (ρ u i) := fun u i =>
    (hρs i).comp (contDiff_const.prodMk contDiff_id)
  have hκu : ∀ u j, ContDiff ℝ ∞ (κ u j) := fun u j =>
    (hκs j).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun i => ?_, fun j => ?_, fun u _ => hg.reparam σ τ (fun i => ⟨hρu u i, hρ u i⟩)
    fun j => ⟨hκu u j, hκ u j⟩⟩
  · have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (ρ q.1 i q.2.1, q.2.2) :=
      ((hρs i).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)
    exact (hg.closed.1 (σ i)).comp hφ.contMDiff
  · have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (κ q.1 j q.2.1, q.2.2) :=
      ((hκs j).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)
    refine (hg.contMDiffOn (τ j)).comp hφ.contMDiff.contMDiffOn fun q hq => ⟨?_, mem_univ _⟩
    rw [← (hκ q.1 j).2]
    exact mem_image_of_mem _ hq.2.1

/-! ### Germs which differ by the parameters -/

/-- **Germs which differ by the parameters are joined by a family of germs.**  In the thickened
oriented surface, let `(c, a)` and `(c', a')` be germs of tangles, the first being the second
with other parameters, to first order along the cores.  Then a family of germs of tangles joins
`(c, a)` to the germ `(c', a')` with its components renumbered and some of them reversed: the
closed bands `i` with `ε i` run backwards, the bands with ends `j` with `η j` run from their
second end to their first. -/
theorem IsTangleGerm.exists_isTangleGermFamily_of_isReparam [T2Space S] [FiniteDimensional ℝ E]
    [IsManifold I ∞ S] (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {X : Set S}
    {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (hg' : IsTangleGerm I X c' a') (hre : IsReparam I c a c' a') :
    ∃ (σ : Fin n ≃ Fin n') (τ : Fin m ≃ Fin m') (ε : Fin n → Bool) (η : Fin m → Bool)
      (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = a ∧
      (C 1 = fun i p => c' (σ i) (if ε i then -p.1 else p.1, p.2)) ∧
      A 1 = fun j p => a' (τ j) (if η j then 1 - p.1 else p.1, p.2) := by
  classical
  obtain ⟨σe, τ, ρ, κ, hρ, hκ⟩ := hre
  have hρd : ∀ i s, DifferentiableAt ℝ (ρ i) s := fun i s =>
    ((hρ i).1.differentiable (by simp)).differentiableAt
  have hκd : ∀ j t, DifferentiableAt ℝ (κ j) t := fun j t =>
    ((hκ j).1.differentiable (by simp)).differentiableAt
  have hκmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, κ j t ∈ Icc (0 : ℝ) 1 := fun j t ht =>
    (hκ j).2.2.1 ▸ mem_image_of_mem _ ht
  -- the second germ with the parameters of the first
  set cr : Fin n → ℝ × ℝ → S × ℝ := fun i p => c' (σe i) (ρ i p.1, p.2) with hcr
  set ar : Fin m → ℝ × ℝ → S × ℝ := fun j p => a' (τ j) (κ j p.1, p.2) with har
  have hgr : IsTangleGerm I X cr ar :=
    hg'.reparam σe τ (fun i => ⟨(hρ i).1, (hρ i).2.1, (hρ i).2.2.1⟩)
      fun j => ⟨(hκ j).1, (hκ j).2.1, (hκ j).2.2.1⟩
  have hcore_c : ∀ i s, cr i (s, 0) = c i (s, 0) := fun i s => ((hρ i).2.2.2 s).1
  have hcore_a : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ar j (t, 0) = a j (t, 0) := fun j t ht =>
    ((hκ j).2.2.2 t ht).1
  have hmd : ∀ i s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) := fun i s =>
    (hg.closed.1 i).mdifferentiable (by simp) (s, 0)
  have hrange_c : ∀ i s,
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (cr i) (s, 0)).toLinearMap =
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0)).toLinearMap :=
    fun i s => (range_mfderiv_comp_fst ((hg'.closed.1 (σe i)).mdifferentiable (by simp) _)
      (hρd i s) ((hρ i).2.1 s)).trans ((hρ i).2.2.2 s).2
  have hrange_a : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (ar j) bandRect
        (t, 0)).toLinearMap =
      LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect
        (t, 0)).toLinearMap := by
    intro j t ht
    have hmem : ((κ j t, id 0) : ℝ × ℝ) ∈ bandRect :=
      ⟨hκmem j t ht, by norm_num, zero_le_one⟩
    have hsub : bandRect ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1, mem_univ _⟩
    have h1 := range_mfderivWithin_comp_prodMap (I := I.prod 𝓘(ℝ, ℝ)) (f := a' (τ j))
      (k := κ j) (χ := id) ht
      ((((hg'.contMDiffOn (τ j)).mono hsub) _ hmem).mdifferentiableWithinAt (by simp))
      (hκd j t) ((hκ j).2.1 t) differentiableAt_id (by simp)
      (fun p hp => ⟨hκmem j p.1 hp.1, hp.2⟩)
    exact h1.trans ((hκ j).2.2.2 t ht).2
  -- the closed bands of the first germ which are to be turned over
  have hside := fun i => forall_pos_or_forall_neg_of_range_eq (hg.closed.1 i) (hgr.closed.1 i)
    (hcore_c i) (hg.closed.2.2.1 i) (hrange_c i)
  let δ : Fin n → Bool := fun i => !decide (∀ s, ∀ α β : ℝ,
    mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (cr i) (s, 0) (0, 1) =
      α • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (1, 0) +
        β • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (0, 1) → 0 < β)
  set cδ : Fin n → ℝ × ℝ → S × ℝ := fun i p => c i (p.1, if δ i then -p.2 else p.2) with hcδ
  have hF1 : FramingHomotopic I X c cδ a a := framingHomotopic_flip hE o hg δ
  have hF2 : FramingHomotopic I X cδ cr a ar := by
    refine framingHomotopic_of_not_opposite hF1.isTangleGerm_right hgr ?_ ?_
      fun j => pos_of_range_eq_of_isTangleGerm hg hgr j (hcore_a j) (hrange_a j)
    · rintro (i | j) s hs
      · change c i (s, if δ i then -0 else 0) = cr i (s, 0)
        rw [hcore_c, neg_zero, ite_self]
      · exact (hcore_a j s hs).symm
    · intro i s α β hab
      cases hi : δ i
      · have hP : ∀ s, ∀ α β : ℝ,
            mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (cr i) (s, 0) (0, 1) =
              α • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (1, 0) +
                β • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (0, 1) → 0 < β := by
          simpa [δ] using hi
        have e : cδ i = c i := by
          funext p
          simp [hcδ, hi]
        rw [e] at hab
        exact hP s α β hab
      · have hQ := (hside i).resolve_left (by simpa [δ] using hi)
        have e : cδ i = fun p : ℝ × ℝ => c i (p.1, -p.2) := by
          funext p
          simp [hcδ, hi]
        rw [e, mfderiv_comp_neg_snd (hmd i s), mfderiv_comp_neg_snd (hmd i s)] at hab
        have h2 := eq_smul_add_neg_smul_of_eq (V := E × ℝ)
          (L := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0)) hab
        have h3 := hQ s α (-β) h2
        linarith
  obtain ⟨C₁, A₁, hfam₁, hC0, hA0, hC1, hA1, -⟩ := hF1.trans hF2
  -- the directions of the changes of parameter
  have hdeg : ∀ i, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ s, ρ i (s + 1) = ρ i s + e := by
    intro i
    rcases (hρ i).2.2.1 with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, fun s => by rw [h s]; ring⟩
  choose e he hedeg using hdeg
  have hκf : ∀ j, κ j 0 = 0 ∧ κ j 1 = 1 ∨ κ j 0 = 1 ∧ κ j 1 = 0 := fun j =>
    (injective_and_ends_of_image_Icc ((hκ j).1.differentiable (by simp)) (hκ j).2.1
      (hκ j).2.2.1).2
  let ε : Fin n → Bool := fun i => decide (e i = -1)
  let η : Fin m → Bool := fun j => decide (κ j 0 = 1)
  have hεe : ∀ i s, (if ε i then -s else s) = e i * s := by
    intro i s
    rcases he i with h | h
    · have : ε i = false := by simp [ε, h]; norm_num
      rw [this, h]
      simp
    · have : ε i = true := by simp [ε, h]
      rw [this, h]
      simp
  -- the changes of parameter are joined to the identity or to the reversal
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hst0 : ∀ u, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hst1 : ∀ u, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  set P : ℝ → Fin n → ℝ → ℝ := fun u i s =>
    (1 - Real.smoothTransition u) * ρ i s + Real.smoothTransition u * (if ε i then -s else s)
    with hP
  set K : ℝ → Fin m → ℝ → ℝ := fun u j t =>
    (1 - Real.smoothTransition u) * κ j t + Real.smoothTransition u * (if η j then 1 - t else t)
    with hK
  have hPs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 i q.2 := by
    intro i
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - Real.smoothTransition q.1) * ρ i q.2 :=
      (contDiff_const.sub (hst.comp contDiff_fst)).mul ((hρ i).1.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 * (e i * q.2) :=
      (hst.comp contDiff_fst).mul (contDiff_const.mul contDiff_snd)
    have h3 : (fun q : ℝ × ℝ => P q.1 i q.2) = fun q : ℝ × ℝ =>
        (1 - Real.smoothTransition q.1) * ρ i q.2 + Real.smoothTransition q.1 * (e i * q.2) := by
      funext q
      simp only [hP, hεe]
    rw [h3]
    exact h1.add h2
  have hKs : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 j q.2 := by
    intro j
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - Real.smoothTransition q.1) * κ j q.2 :=
      (contDiff_const.sub (hst.comp contDiff_fst)).mul ((hκ j).1.comp contDiff_snd)
    cases hj : η j
    · have h3 : (fun q : ℝ × ℝ => K q.1 j q.2) = fun q : ℝ × ℝ =>
          (1 - Real.smoothTransition q.1) * κ j q.2 + Real.smoothTransition q.1 * q.2 := by
        funext q
        simp [hK, hj]
      rw [h3]
      exact h1.add ((hst.comp contDiff_fst).mul contDiff_snd)
    · have h3 : (fun q : ℝ × ℝ => K q.1 j q.2) = fun q : ℝ × ℝ =>
          (1 - Real.smoothTransition q.1) * κ j q.2 + Real.smoothTransition q.1 * (1 - q.2) := by
        funext q
        simp [hK, hj]
      rw [h3]
      exact h1.add ((hst.comp contDiff_fst).mul (contDiff_const.sub contDiff_snd))
  have hPc : ∀ u i, (∀ s, deriv (P u i) s ≠ 0) ∧
      ((∀ s, P u i (s + 1) = P u i s + 1) ∨ ∀ s, P u i (s + 1) = P u i s - 1) := by
    intro u i
    have hfun : P u i = fun s =>
        (1 - Real.smoothTransition u) * ρ i s + Real.smoothTransition u * (e i * s) := by
      funext s
      simp only [hP, hεe]
    have hderiv : ∀ s, HasDerivAt (P u i)
        ((1 - Real.smoothTransition u) * deriv (ρ i) s + Real.smoothTransition u * (e i * 1))
        s := fun s => by
      rw [hfun]
      exact ((hρd i s).hasDerivAt.const_mul _).add
        (((hasDerivAt_id s).const_mul (e i)).const_mul _)
    have hpos : ∀ s, 0 < e i * deriv (ρ i) s := fun s =>
      mul_deriv_pos_of_sub_eq (hρ i).1 (hρ i).2.1 (he i)
        (by have := hedeg i 0; rw [zero_add] at this; rw [this]; ring) s
    have hee : e i * e i = 1 := by rcases he i with h | h <;> rw [h] <;> norm_num
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [(hderiv s).deriv] at hs
      have h1 : e i * ((1 - Real.smoothTransition u) * deriv (ρ i) s +
          Real.smoothTransition u * (e i * 1)) = 0 := by rw [hs, mul_zero]
      have h2 : e i * ((1 - Real.smoothTransition u) * deriv (ρ i) s +
          Real.smoothTransition u * (e i * 1)) =
          (1 - Real.smoothTransition u) * (e i * deriv (ρ i) s) +
            Real.smoothTransition u * (e i * e i) := by ring
      rw [h2, hee] at h1
      have h3 := mul_nonneg (sub_nonneg.2 (hst1 u)) (hpos s).le
      rcases (hst0 u).eq_or_lt with h0 | h0
      · rw [← h0] at h1
        have := hpos s
        linarith
      · linarith
    · have hstep : ∀ s, P u i (s + 1) = P u i s + e i := fun s => by
        rw [hfun]
        simp only
        rw [hedeg i s]
        ring
      rcases he i with h | h
      · exact Or.inl fun s => by rw [hstep s, h]
      · exact Or.inr fun s => by rw [hstep s, h]; ring
  have hKc : ∀ u j, (∀ t, deriv (K u j) t ≠ 0) ∧ K u j '' Icc 0 1 = Icc 0 1 := by
    intro u j
    have hκc : Continuous (κ j) := (hκ j).1.continuous
    rcases hκf j with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hj : η j = false := by simp [η, h0]
      have hfun : K u j = fun t =>
          (1 - Real.smoothTransition u) * κ j t + Real.smoothTransition u * t := by
        funext t
        simp [hK, hj]
      have hderiv : ∀ t, HasDerivAt (K u j)
          ((1 - Real.smoothTransition u) * deriv (κ j) t + Real.smoothTransition u * 1) t :=
        fun t => by
          rw [hfun]
          exact ((hκd j t).hasDerivAt.const_mul _).add ((hasDerivAt_id t).const_mul _)
      have hpos : ∀ t, 0 < 1 * deriv (κ j) t := fun t =>
        mul_deriv_pos_of_sub_eq (hκ j).1 (hκ j).2.1 (Or.inl rfl) (by rw [h0, h1, sub_zero]) t
      have hcont : Continuous (K u j) := by
        rw [hfun]
        exact (continuous_const.mul hκc).add (continuous_const.mul continuous_id)
      refine ⟨fun t ht => ?_, Subset.antisymm ?_ ?_⟩
      · rw [(hderiv t).deriv] at ht
        have h3 := mul_nonneg (sub_nonneg.2 (hst1 u)) (hpos t).le
        rcases (hst0 u).eq_or_lt with h00 | h00
        · rw [← h00] at ht
          have := hpos t
          linarith
        · linarith
      · rintro x ⟨t, ht, rfl⟩
        have hk := hκmem j t ht
        rw [hfun]
        simp only
        constructor
        · have := mul_nonneg (sub_nonneg.2 (hst1 u)) hk.1
          have := mul_nonneg (hst0 u) ht.1
          linarith
        · have := mul_le_mul_of_nonneg_left hk.2 (sub_nonneg.2 (hst1 u))
          have := mul_le_mul_of_nonneg_left ht.2 (hst0 u)
          linarith
      · have hi := intermediate_value_Icc zero_le_one hcont.continuousOn
        have e0 : K u j 0 = 0 := by rw [hfun]; simp [h0]
        have e1 : K u j 1 = 1 := by rw [hfun]; simp [h1]
        rwa [e0, e1] at hi
    · have hj : η j = true := by simp [η, h0]
      have hfun : K u j = fun t =>
          (1 - Real.smoothTransition u) * κ j t + Real.smoothTransition u * (1 - t) := by
        funext t
        simp [hK, hj]
      have hderiv : ∀ t, HasDerivAt (K u j)
          ((1 - Real.smoothTransition u) * deriv (κ j) t + Real.smoothTransition u * (0 - 1))
          t := fun t => by
        rw [hfun]
        exact ((hκd j t).hasDerivAt.const_mul _).add
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul _)
      have hpos : ∀ t, 0 < -1 * deriv (κ j) t := fun t =>
        mul_deriv_pos_of_sub_eq (hκ j).1 (hκ j).2.1 (Or.inr rfl) (by rw [h0, h1]; ring) t
      have hcont : Continuous (K u j) := by
        rw [hfun]
        exact (continuous_const.mul hκc).add
          (continuous_const.mul (continuous_const.sub continuous_id))
      refine ⟨fun t ht => ?_, Subset.antisymm ?_ ?_⟩
      · rw [(hderiv t).deriv] at ht
        have h3 := mul_nonneg (sub_nonneg.2 (hst1 u)) (hpos t).le
        rcases (hst0 u).eq_or_lt with h00 | h00
        · rw [← h00] at ht
          have := hpos t
          linarith
        · linarith
      · rintro x ⟨t, ht, rfl⟩
        have hk := hκmem j t ht
        rw [hfun]
        simp only
        constructor
        · have := mul_nonneg (sub_nonneg.2 (hst1 u)) hk.1
          have := mul_nonneg (hst0 u) (sub_nonneg.2 ht.2)
          linarith
        · have := mul_le_mul_of_nonneg_left hk.2 (sub_nonneg.2 (hst1 u))
          have := mul_le_mul_of_nonneg_left (sub_le_self 1 ht.1) (hst0 u)
          linarith
      · have hi := intermediate_value_Icc' zero_le_one hcont.continuousOn
        have e0 : K u j 0 = 1 := by rw [hfun]; simp [h0]
        have e1 : K u j 1 = 0 := by rw [hfun]; simp [h1]
        rwa [e0, e1] at hi
  have hfam₂ : IsTangleGermFamily I X (fun u i p => c' (σe i) (P u i p.1, p.2))
      (fun u j p => a' (τ j) (K u j p.1, p.2)) :=
    hg'.isTangleGermFamily_reparam σe τ hPs hKs hPc hKc
  have hP0 : ∀ i s, P 0 i s = ρ i s := fun i s => by simp [hP]
  have hK0 : ∀ j t, K 0 j t = κ j t := fun j t => by simp [hK]
  have hP1 : ∀ i s, P 1 i s = if ε i then -s else s := fun i s => by simp [hP]
  have hK1 : ∀ j t, K 1 j t = if η j then 1 - t else t := fun j t => by simp [hK]
  obtain ⟨C, A, hfam, h0C, h0A, h1C, h1A, -⟩ := hfam₁.trans hfam₂
    (hC1.trans (by funext i p; simp only [hcr, hP0]))
    (hA1.trans (by funext j p; simp only [har, hK0]))
  exact ⟨σe, τ, ε, η, C, A, hfam, h0C.trans hC0, h0A.trans hA0,
    h1C.trans (by funext i p; simp only [hP1]), h1A.trans (by funext j p; simp only [hK1])⟩

end Skein.KRel
