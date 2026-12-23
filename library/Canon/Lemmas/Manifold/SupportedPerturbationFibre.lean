/-
Small perturbations of the identity of a fibre, with parameters from a base.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Fibrewise small perturbations of the identity

Let `G q` be a smooth family of maps of a finite-dimensional space, with `G 0 = 0`, which vanish
outside one compact subset of an open set `O`.  For parameters `q (t, a)` which are small and
vanish for `a` outside a compact set and at `t = 0`, the maps `(a, x) ↦ (a, x + G (q t a) x)` are
a supported family, however fast `q` varies with `a`: the inverse of `x ↦ x + G q x` is smooth in
`(q, x)`.

## Main results

* `Manifold.exists_forall_isSupportedFamily_add_fibre`.
-/

open Set Function Filter
open scoped ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- A cut-off parameter scaled down, for the perturbations of the product. -/
private theorem contDiff_scaled {G : P → E → E} (hG : ContDiff ℝ ∞ (uncurry G)) {χ : P → ℝ}
    (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (uncurry fun (c : ℝ) (p : P × E) =>
      ((0 : P), G (c • χ p.1 • p.1) p.2)) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × P × E => q.2.1 := contDiff_fst.comp contDiff_snd
  exact contDiff_const.prodMk (hG.comp ((contDiff_fst.smul ((hχ.comp h1).smul h1)).prodMk
    (contDiff_snd.comp contDiff_snd)))

/-- **Fibrewise small perturbations.**  For small parameters which depend on time and on a point
of the base the perturbations of the fibre form a supported family of the product. -/
theorem exists_forall_isSupportedFamily_add_fibre {O : Set E} {G : P → E → E}
    (hG : ContDiff ℝ ∞ (uncurry G)) (h0 : ∀ x, G 0 x = 0) {C : Set E} (hC : IsCompact C)
    (hCO : C ⊆ O) (hG0 : ∀ q, ∀ x ∉ C, G q x = 0) :
    ∃ δ > (0 : ℝ), ∀ {V D : Set A} (q : ℝ → A → P), ContDiff ℝ ∞ (uncurry q) →
      (∀ a, q 0 a = 0) → IsCompact D → D ⊆ V → (∀ t, ∀ a ∉ D, q t a = 0) →
      (∀ t a, ‖q t a‖ < δ) →
      IsSupportedFamily (V ×ˢ O) fun t (p : A × E) => (p.1, p.2 + G (q t p.1) p.2) := by
  obtain ⟨χ, hχ, -, hχ1, K, hK, -, hχ0⟩ := exists_contDiff_eq_one_near
    (isCompact_closedBall (0 : P) 1) isOpen_univ (subset_univ _)
  obtain ⟨e, he, hfam⟩ := exists_forall_isSupportedFamily_add (O := (univ : Set (P × E)))
    (contDiff_scaled hG hχ) (fun p => by simp [h0]) (hK.prod hC) (subset_univ _) fun c p hp => by
      by_cases h : p.1 ∈ K
      · simp [hG0 _ p.2 fun hx => hp ⟨h, hx⟩]
      · simp [hχ0 _ h, h0]
  have hc : 0 < e / 2 := half_pos he
  have hmain := hfam (fun t => e / 2 * Real.smoothTransition t)
    (contDiff_const.mul Real.smoothTransition.contDiff) (by simp) fun t => by
    rw [norm_mul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    nlinarith [Real.smoothTransition.le_one t]
  obtain ⟨-, -, ⟨I, hI, hI'⟩, -⟩ := hmain
  have hI1 := fun p => hI' 1 p
  simp only [Real.smoothTransition.one, mul_one] at hI1
  refine ⟨e / 2, hc, fun {V D} q hq hq0 hD hDV hqD hqs => ?_⟩
  -- over a small parameter the inverse of the product gives the inverse of the fibre
  have hone : ∀ v : P, ‖v‖ < e / 2 → χ ((e / 2)⁻¹ • v) = 1 := fun v hv => by
    refine hχ1.self_of_nhdsSet _ (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, ← div_eq_inv_mul, div_le_one hc]
    exact hv.le
  let J : P → E → E := fun v x => (I 1 ((e / 2)⁻¹ • v, x)).2
  have hJ : ContDiff ℝ ∞ (uncurry J) := (hI.comp (contDiff_const.prodMk
    ((contDiff_fst.const_smul ((e / 2)⁻¹)).prodMk contDiff_snd))).snd
  have hJ' : ∀ v : P, ‖v‖ < e / 2 → ∀ x, J v (x + G v x) = x ∧ J v x + G v (J v x) = x :=
      fun v hv x => by
    have hs : (e / 2) • χ ((e / 2)⁻¹ • v) • (e / 2)⁻¹ • v = v := by
      rw [hone v hv, one_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    refine ⟨?_, ?_⟩
    · have h := (hI1 ((e / 2)⁻¹ • v, x)).1
      simp only [Prod.mk_add_mk, add_zero, hs] at h
      exact congrArg Prod.snd h
    · have h := (hI1 ((e / 2)⁻¹ • v, x)).2
      obtain ⟨u, y, hy⟩ : ∃ u y, I 1 ((e / 2)⁻¹ • v, x) = (u, y) := ⟨_, _, rfl⟩
      rw [hy, Prod.mk_add_mk, add_zero, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [hs] at h
      show (I 1 ((e / 2)⁻¹ • v, x)).2 + G v (I 1 ((e / 2)⁻¹ • v, x)).2 = x
      rw [hy]
      exact h
  have hp : ContDiff ℝ ∞ fun p : ℝ × A × E => q p.1 p.2.1 :=
    hq.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hx : ContDiff ℝ ∞ fun p : ℝ × A × E => p.2.2 := contDiff_snd.comp contDiff_snd
  refine ⟨(contDiff_fst.comp contDiff_snd).prodMk (hx.add (hG.comp (hp.prodMk hx))),
    fun p => by simp [hq0, h0],
    ⟨fun t p => (p.1, J (q t p.1) p.2),
      (contDiff_fst.comp contDiff_snd).prodMk (hJ.comp (hp.prodMk hx)), fun t p => ?_⟩,
    D ×ˢ C, hD.prod hC, prod_mono hDV hCO, fun t p hp => ?_⟩
  · simp only [(hJ' _ (hqs t p.1) p.2).1, (hJ' _ (hqs t p.1) p.2).2, and_self]
  · by_cases h : p.1 ∈ D
    · simp [hG0 _ p.2 fun hx => hp ⟨h, hx⟩]
    · simp [hqD t _ h, h0]

end Manifold
