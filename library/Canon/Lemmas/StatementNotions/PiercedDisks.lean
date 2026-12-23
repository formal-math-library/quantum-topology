/-
The points where a tangle pierces the disks of dotted unknots.
-/
import Canon.Lemmas.StatementNotions.RegularZeros
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.StatementNotions.KirbyTangle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Pierced disks

A tangle pierces its spanning disks in finitely many points, whose number does not change in a
family.

## Main results

* `StatementNotions.AreSpanningDisks.finite_pierced`.
* `StatementNotions.AreSpanningDisks.ncard_pierced_eq`.
-/

open Metric Set TangleB
open scoped ContDiff Topology

namespace StatementNotions

variable {a c m : ℕ}

theorem finrank_real_complex_eq : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
  simp [Complex.finrank_real_complex]

/-- A curve that crosses a disk transversally meets it in a regular zero. -/
theorem injective_fderiv_sub {γ : ℝ → ℝ × ℝ × ℝ} {D : ℂ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (hD : Differentiable ℝ D) {x : ℝ × ℂ} (hi : Function.Injective (fderiv ℝ D x.2))
    (ht : deriv γ x.1 ∉ range (fderiv ℝ D x.2)) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℂ => γ x.1 - D x.2) x) := by
  have h₁ := (hγ x.1).hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have h₂ := (hD x.2).hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  have h : ∀ τ w, fderiv ℝ (fun x : ℝ × ℂ => γ x.1 - D x.2) x (τ, w) =
      τ • deriv γ x.1 - fderiv ℝ D x.2 w := fun τ w =>
    (DFunLike.congr_fun (h₁.sub h₂).fderiv (τ, w)).trans (by simp)
  rw [injective_iff_map_eq_zero]
  rintro ⟨τ, w⟩ e
  rw [h, sub_eq_zero] at e
  have hτ : τ = 0 := by
    by_contra hτ
    exact ht ⟨τ⁻¹ • w, by rw [map_smul, ← e, inv_smul_smul₀ hτ]⟩
  rw [hτ, zero_smul] at e
  rw [hτ, hi (e.symm.trans (map_zero _).symm)]
  rfl

theorem notMem_endLines_of_mem_openBox {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ openBox w h) :
    p ∉ endLines w h := fun e =>
  e.2.2.2.elim (fun e => hp.2.2.2.2.1.ne' e) fun e => hp.2.2.2.2.2.ne e

namespace AreSpanningDisks

variable {T : TangleB a c} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}

/-- An arc crosses a disk in regular zeros, which are interior. -/
theorem regular_of_arc_eq (h : AreSpanningDisks T Δ) (i : Fin m) (j : Fin a) {x : ℝ × ℂ}
    (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) (e : T.arc j x.1 - Δ i x.2 = 0) :
    Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 ∈ 𝓝 x ∧
      Function.Injective (fderiv ℝ (fun x : ℝ × ℂ => T.arc j x.1 - Δ i x.2) x) := by
  rw [sub_eq_zero] at e
  obtain ⟨h1, h2⟩ := h.2.2.2 i x.2 hx.2 (deriv (T.arc j) x.1)
    (Or.inl ⟨j, x.1, hx.1, 1, one_pos, by rw [one_smul, e]⟩)
  obtain ⟨h3, h4⟩ := h.2.2.1 i x.2 hx.2
  rw [← e] at h4
  have h5 := notMem_endLines_of_mem_openBox h4
  refine ⟨prod_mem_nhds (Icc_mem_nhds (hx.1.1.lt_of_ne fun h0 => h5 (h0 ▸ T.arc_zero_mem j))
    (hx.1.2.lt_of_ne fun h0 => h5 (h0 ▸ T.arc_one_mem j)))
    (closedBall_mem_nhds_of_mem (by simpa using h1)),
    injective_fderiv_sub ((T.arc_contDiff j).differentiable (by simp))
      ((h.1 i).differentiable (by simp)) h3 h2⟩

theorem contDiff_sub {T : ℝ → TangleB a c} {Δ : ℝ → Fin m → ℂ → ℝ × ℝ × ℝ} (hT : IsSmoothFamily T)
    (hΔ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => Δ p.1 i p.2) (i : Fin m) (j : Fin a) :
    ContDiff ℝ 1 fun p : ℝ × ℝ × ℂ => (T p.1).arc j p.2.1 - Δ p.1 i p.2.2 := by
  have h₁ := (hT.2.2.1 j).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => (p.1, p.2.1))
  have h₂ := (hΔ i).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => (p.1, p.2.2))
  exact (h₁.sub h₂).of_le (by simp)

/-- A smooth curve that crosses a disk transversally meets it in finitely many points. -/
theorem finite_curve (h : AreSpanningDisks T Δ) (i : Fin m) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) (ht : ∀ t ∈ Icc (0 : ℝ) 1, (γ t, deriv γ t) ∈ T.orientedCarrier) :
    {x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 | γ x.1 - Δ i x.2 = 0}.Finite := by
  have hG : ContDiff ℝ 1 fun p : ℝ × ℝ × ℂ => γ p.2.1 - Δ i p.2.2 :=
    ((hγ.comp (contDiff_fst.comp contDiff_snd)).sub
      ((h.1 i).comp (contDiff_snd.comp contDiff_snd))).of_le (by simp)
  refine finite_zeros hG finrank_real_complex_eq (isCompact_Icc.prod (isCompact_closedBall _ _))
    (s := 0) fun x hx e => ?_
  exact injective_fderiv_sub (hγ.differentiable (by simp)) ((h.1 i).differentiable (by simp))
    (h.2.2.1 i x.2 hx.2).1
      (h.2.2.2 i x.2 hx.2 (deriv γ x.1) (sub_eq_zero.1 e ▸ ht x.1 hx.1)).2

/-- **A tangle pierces each spanning disk in finitely many points.** -/
theorem finite_pierced (h : AreSpanningDisks T Δ) (i : Fin m) :
    (T.carrier ∩ Δ i '' closedBall 0 1).Finite := by
  have ha := fun j => h.finite_curve i (T.arc_contDiff j) fun t ht =>
    Or.inl ⟨j, t, ht, 1, one_pos, by rw [one_smul]⟩
  have hc := fun j => h.finite_curve i (T.circle_contDiff j) fun t _ =>
    Or.inr ⟨j, t, 1, one_pos, by rw [one_smul]⟩
  refine ((finite_iUnion fun j => (ha j).image fun x => T.arc j x.1).union
    (finite_iUnion fun j => (hc j).image fun x => T.circle j x.1)).subset ?_
  rintro p ⟨hp | hp, w, hw, rfl⟩
  · obtain ⟨j, t, ht, e⟩ := mem_iUnion.1 hp
    exact Or.inl (mem_iUnion.2 ⟨j, (t, w), ⟨⟨ht, hw⟩, sub_eq_zero.2 e⟩, e⟩)
  · obtain ⟨j, t, e⟩ := mem_iUnion.1 hp
    have e' : T.circle j (Int.fract t) = Δ i w := by
      rw [← e, ← (T.circle_periodic j).int_mul ⌊t⌋ (Int.fract t)]
      simp
    exact Or.inr (mem_iUnion.2 ⟨j, (Int.fract t, w),
      ⟨⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hw⟩, sub_eq_zero.2 e'⟩, e'⟩)

/-- The points of the arcs on a disk, counted arc by arc. -/
theorem ncard_pierced {T : TangleB a 0} (h : AreSpanningDisks T Δ) (i : Fin m) :
    (T.carrier ∩ Δ i '' closedBall 0 1).ncard =
      ∑ j, {x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 | T.arc j x.1 - Δ i x.2 = 0}.ncard := by
  have hfin : ∀ j, Finite {x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 | T.arc j x.1 - Δ i x.2 = 0} :=
    fun j => (h.finite_curve i (T.arc_contDiff j) fun t ht =>
      Or.inl ⟨j, t, ht, 1, one_pos, by rw [one_smul]⟩).to_subtype
  simp only [← Nat.card_coe_set_eq]
  rw [← Nat.card_sigma]
  refine (Nat.card_congr (Equiv.ofBijective (fun q => ⟨T.arc q.1 q.2.1.1,
    Or.inl (mem_iUnion.2 ⟨q.1, q.2.1.1, q.2.2.1.1, rfl⟩), q.2.1.2, q.2.2.1.2,
      (sub_eq_zero.1 q.2.2.2).symm⟩) ⟨?_, ?_⟩)).symm
  · rintro ⟨j, ⟨t, w⟩, hx, e⟩ ⟨j', ⟨t', w'⟩, hx', e'⟩ he
    replace he : T.arc j t = T.arc j' t' := congrArg Subtype.val he
    obtain ⟨rfl, rfl⟩ := T.arc_injective j j' t hx.1 t' hx'.1 he
    obtain ⟨-, rfl⟩ := h.2.1 i i w hx.2 w' hx'.2 ((sub_eq_zero.1 e).symm.trans (sub_eq_zero.1 e'))
    rfl
  · rintro ⟨p, hp | hp, w, hw, rfl⟩
    · obtain ⟨j, t, ht, e⟩ := mem_iUnion.1 hp
      exact ⟨⟨j, (t, w), ⟨ht, hw⟩, sub_eq_zero.2 e⟩, Subtype.ext e⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0

/-- **The number of points where arcs pierce a disk is constant in a family.** -/
theorem ncard_pierced_eq {T : ℝ → TangleB a 0} {Δ : ℝ → Fin m → ℂ → ℝ × ℝ × ℝ}
    (hT : IsSmoothFamily T) (hΔ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => Δ p.1 i p.2)
    (h : ∀ s, AreSpanningDisks (T s) (Δ s)) (i : Fin m) (s s' : ℝ) :
    ((T s).carrier ∩ Δ s i '' closedBall 0 1).ncard =
      ((T s').carrier ∩ Δ s' i '' closedBall 0 1).ncard := by
  rw [(h s).ncard_pierced i, (h s').ncard_pierced i]
  exact Finset.sum_congr rfl fun j _ => ncard_zeros_eq (contDiff_sub hT hΔ i j)
    finrank_real_complex_eq (isCompact_Icc.prod (isCompact_closedBall _ _))
      (fun s x hx e => (h s).regular_of_arc_eq i j hx e) s s'

end AreSpanningDisks

end StatementNotions
