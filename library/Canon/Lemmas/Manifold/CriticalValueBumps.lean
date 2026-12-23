/-
Separating the critical values of the height of a manifold in `E × ℝ` by vertical bumps.
-/
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Manifold.ShearGeneric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Separating critical values by vertical bumps

Let `f` be a smooth map from a compact manifold `M` to `E × ℝ` whose height `y ↦ (f y).2` has
finitely many critical points, with different images under `f`.  Adding to the height a function
`σ` of `E × ℝ` which is constant near the image of each critical point, a sum of small bumps,
moves the critical values independently and creates no new critical point.

* `Manifold.exists_bump_injOn_criticalPoints`: a small function `σ` on `E × ℝ`, vanishing off a
  given range of heights, such that `y ↦ (f y).2 + σ (f y)` has the same critical points as the
  height, is the height plus a constant near each of them, and takes different values at them.
-/

open Set Filter
open scoped ContDiff Topology Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

/-- **Separating the critical values by vertical bumps.**  Let `f` be a smooth map from a compact
manifold to `E × ℝ` such that the critical points of the height `y ↦ (f y).2` form a finite set
`S` on which `f` is injective, at heights strictly between `a` and `b`.  Then there is a smooth
function `σ` on `E × ℝ`, with derivative of norm at most a given `ε > 0` and vanishing at the
heights up to `a` and from `b` on, such that `y ↦ (f y).2 + σ (f y)` has the same critical points
as the height, differs from the height by a constant near each of them, and takes pairwise
different values at them. -/
theorem exists_bump_injOn_criticalPoints {f : M → E × ℝ} (hf : ContMDiff I 𝓘(ℝ, E × ℝ) ∞ f)
    {S : Finset M} (hS : ∀ x, IsCriticalPoint I (fun y => (f y).2) x ↔ x ∈ S)
    (hinj : InjOn f S) {a b : ℝ} (hab : ∀ x ∈ S, a < (f x).2 ∧ (f x).2 < b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ σ : E × ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ z : E × ℝ, z.2 ≤ a → σ z = 0) ∧
      (∀ z : E × ℝ, b ≤ z.2 → σ z = 0) ∧ (∀ z, ‖fderiv ℝ σ z‖ ≤ ε) ∧
      (∀ x, IsCriticalPoint I (fun y => (f y).2 + σ (f y)) x ↔ x ∈ S) ∧
      (∀ x ∈ S, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, σ (f y) = c) ∧
      InjOn (fun y => (f y).2 + σ (f y)) S := by
  classical
  have hfc : Continuous f := hf.continuous
  -- the radius of the bumps
  obtain ⟨r₁, hr₁, hr₁'⟩ := NormalBand.exists_pos_forall_le
    (fun q : {q : S × S // q.1 ≠ q.2} => dist (f q.1.1) (f q.1.2)) fun q =>
      dist_pos.2 fun h => q.2 (Subtype.ext (hinj q.1.1.2 q.1.2.2 h))
  obtain ⟨r₂, hr₂, hr₂'⟩ := NormalBand.exists_pos_forall_le
    (fun p : S => min ((f p).2 - a) (b - (f p).2)) fun p =>
      lt_min (sub_pos.2 (hab p p.2).1) (sub_pos.2 (hab p p.2).2)
  set r : ℝ := min (r₁ / 4) (r₂ / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hsep : ∀ p q : S, p ≠ q → 4 * r ≤ dist (f p) (f q) := fun p q hpq => by
    have h1 := hr₁' ⟨(p, q), hpq⟩
    have h2 : r ≤ r₁ / 4 := min_le_left _ _
    linarith
  have hht : ∀ p : S, a + 2 * r ≤ (f p).2 ∧ (f p).2 ≤ b - 2 * r := fun p => by
    have h1 := hr₂' p
    have h2 : r ≤ r₂ / 2 := min_le_right _ _
    have h3 := min_le_left ((f p).2 - a) (b - (f p).2)
    have h4 := min_le_right ((f p).2 - a) (b - (f p).2)
    constructor <;> linarith
  -- the bump
  let ρ : ContDiffBump (0 : E × ℝ) := ⟨r, 2 * r, hr0, by linarith⟩
  have hρ : ContDiff ℝ ∞ ρ := ρ.contDiff
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hρ1 : ∀ z : E × ℝ, ‖z‖ ≤ r → ρ z = 1 := fun z hz =>
    ρ.one_of_mem_closedBall (by simpa using hz)
  have hρ0 : ∀ z : E × ℝ, 2 * r ≤ ‖z‖ → ρ z = 0 := fun z hz =>
    ρ.zero_of_le_dist (by simpa using hz)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ z, ‖fderiv ℝ ρ z‖ ≤ L :=
    (hρ.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (ρ.hasCompactSupport.fderiv ℝ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  -- the family of bumped heights
  set ψ : (S → ℝ) → E × ℝ → ℝ := fun c z => z.2 + ∑ p : S, c p * ρ (z - f p) with hψdef
  have hder : ∀ (c : S → ℝ) (z : E × ℝ), HasFDerivAt (ψ c)
      (ContinuousLinearMap.snd ℝ E ℝ + ∑ p : S, c p • fderiv ℝ ρ (z - f p)) z := by
    intro c z
    refine hasFDerivAt_snd.add (HasFDerivAt.fun_sum fun p _ => ?_)
    have h1 : HasFDerivAt (fun z => ρ (z - f p)) (fderiv ℝ ρ (z - f p)) z := by
      rw [← fderiv_comp_sub]
      exact ((hρd _).comp z (differentiableAt_id.sub_const _)).hasFDerivAt
    exact h1.const_mul (c p)
  have hψ : ∀ c z, DifferentiableAt ℝ (ψ c) z := fun c z => (hder c z).differentiableAt
  have hψc : Continuous fun q : (S → ℝ) × (E × ℝ) => fderiv ℝ (ψ q.1) q.2 := by
    have e : (fun q : (S → ℝ) × (E × ℝ) => fderiv ℝ (ψ q.1) q.2) = fun q =>
        ContinuousLinearMap.snd ℝ E ℝ + ∑ p : S, q.1 p • fderiv ℝ ρ (q.2 - f p) :=
      funext fun q => (hder q.1 q.2).fderiv
    rw [e]
    refine continuous_const.add (continuous_finsetSum _ fun p _ => ?_)
    exact ((continuous_apply p).comp continuous_fst).smul
      ((hρ.continuous_fderiv (by simp)).comp (continuous_snd.sub continuous_const))
  have h0 : ψ 0 ∘ f = fun y => (f y).2 := by
    funext y
    simp [hψdef]
  -- off the balls about the critical points nothing happens for small coefficients
  set K : Set M := {x | ∀ p : S, r ≤ ‖f x - f p‖} with hKdef
  have hK : IsCompact K := by
    have hcl : IsClosed K := by
      have : K = ⋂ p : S, {x | r ≤ ‖f x - f p‖} := by
        ext x
        simp [hKdef]
      rw [this]
      exact isClosed_iInter fun p =>
        isClosed_le continuous_const (hfc.sub continuous_const).norm
    exact hcl.isCompact
  have hev : ∀ᶠ c in 𝓝 (0 : S → ℝ), ∀ x ∈ K, ¬ IsCriticalPoint I (ψ c ∘ f) x := by
    refine eventually_forall_not_isCriticalPoint_comp
      (hf.of_le (by exact_mod_cast le_top)) hψ hψc hK fun x hx hc => ?_
    rw [h0] at hc
    have hxS : x ∈ S := (hS x).1 hc
    have := hx ⟨x, hxS⟩
    simp only [sub_self, norm_zero] at this
    linarith
  -- near a critical point the bumped height is the height plus a constant
  have hnear : ∀ (c : S → ℝ) (x : M) (p : S), ‖f x - f p‖ < r →
      ∀ᶠ y in 𝓝 x, ∑ q : S, c q * ρ (f y - f q) = c p := by
    intro c x p hx
    have hopen : IsOpen {y : M | ‖f y - f p‖ < r} :=
      isOpen_lt (hfc.sub continuous_const).norm continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [Finset.sum_eq_single p, hρ1 _ (le_of_lt hy), mul_one]
    · intro q _ hqp
      rw [hρ0, mul_zero]
      have h1 := hsep q p hqp
      have h2 : dist (f q) (f p) ≤ ‖f y - f q‖ + ‖f y - f p‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (f y) (f q)]
        exact dist_triangle _ _ _
      have h3 : ‖f y - f p‖ < r := hy
      linarith
    · intro h
      exact absurd (Finset.mem_univ p) h
  have hcritiff : ∀ c : S → ℝ, (∀ x ∈ K, ¬ IsCriticalPoint I (ψ c ∘ f) x) →
      ∀ x, IsCriticalPoint I (ψ c ∘ f) x ↔ x ∈ S := by
    intro c hc x
    have key : ∀ p : S, ‖f x - f p‖ < r →
        (IsCriticalPoint I (ψ c ∘ f) x ↔ IsCriticalPoint I (fun y => (f y).2) x) := by
      intro p hp
      refine isCriticalPoint_congr_add_const (c := c p) ?_
      filter_upwards [hnear c x p hp] with y hy
      show (f y).2 + ∑ q : S, c q * ρ (f y - f q) = (f y).2 + c p
      rw [hy]
    constructor
    · intro hx
      have hxK : x ∉ K := fun hxK => hc x hxK hx
      obtain ⟨p, hp⟩ : ∃ p : S, ‖f x - f p‖ < r := by
        by_contra hcon
        push Not at hcon
        exact hxK hcon
      exact (hS x).1 ((key p hp).1 hx)
    · intro hxS
      have hp : ‖f x - f (⟨x, hxS⟩ : S)‖ < r := by
        simp only [sub_self, norm_zero]
        exact hr0
      exact (key ⟨x, hxS⟩ hp).2 ((hS x).2 hxS)
  -- the coefficients: small multiples of the ranks of the critical points
  obtain ⟨t, htsub, hto, h0t⟩ := eventually_nhds_iff.1 hev
  let k : S → ℝ := fun p => ((Fintype.equivFin S p : ℕ) : ℝ)
  have hk : Function.Injective k := fun p q hpq =>
    (Fintype.equivFin S).injective (Fin.ext (Nat.cast_injective hpq))
  have hcont : Continuous fun η : ℝ => η • k := continuous_id.smul continuous_const
  have hmem : ∀ᶠ η in 𝓝 (0 : ℝ), η • k ∈ t :=
    hcont.continuousAt.eventually (hto.mem_nhds (by simpa using h0t))
  have hsmall : ∀ᶠ η in 𝓝 (0 : ℝ), |η| * ((∑ p : S, |k p|) * L) < ε / 2 + ε / 2 := by
    have hc2 : Continuous fun η : ℝ => |η| * ((∑ p : S, |k p|) * L) :=
      continuous_abs.mul continuous_const
    exact hc2.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hmem.and hsmall)
  have hbad : ((fun q : S × S => ((f q.2).2 - (f q.1).2) / (k q.1 - k q.2)) ''
      (univ : Set (S × S))).Finite := (finite_univ.image _)
  obtain ⟨η, hηI, hηB⟩ := ((Ioo_infinite hδ).sdiff hbad).nonempty
  have hη := hδ' (show dist η 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hηI.1]
    exact hηI.2)
  set c : S → ℝ := η • k with hcdef
  have hcp : ∀ p : S, c p = η * k p := fun p => rfl
  refine ⟨fun z => ∑ p : S, c p * ρ (z - f p), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun p _ => contDiff_const.mul (hρ.comp (contDiff_id.sub contDiff_const))
  · intro z hz
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hρ0, mul_zero]
    refine le_trans ?_ (norm_snd_le _)
    rw [Prod.snd_sub, Real.norm_eq_abs]
    exact le_trans (by linarith [(hht p).1]) (neg_le_abs _)
  · intro z hz
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hρ0, mul_zero]
    refine le_trans ?_ (norm_snd_le _)
    rw [Prod.snd_sub, Real.norm_eq_abs]
    exact le_trans (by linarith [(hht p).2]) (le_abs_self _)
  · intro z
    have h : HasFDerivAt (fun z => ∑ p : S, c p * ρ (z - f p))
        (∑ p : S, c p • fderiv ℝ ρ (z - f p)) z := by
      refine HasFDerivAt.fun_sum fun p _ => ?_
      have h1 : HasFDerivAt (fun z => ρ (z - f p)) (fderiv ℝ ρ (z - f p)) z := by
        rw [← fderiv_comp_sub]
        exact ((hρd _).comp z (differentiableAt_id.sub_const _)).hasFDerivAt
      exact h1.const_mul (c p)
    rw [h.fderiv]
    have h2 : ‖∑ p : S, c p • fderiv ℝ ρ (z - f p)‖ ≤ |η| * ((∑ p : S, |k p|) * L) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_smul, Real.norm_eq_abs, hcp, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL _) (abs_nonneg _))
        (abs_nonneg _)
    linarith [hη.2]
  · exact hcritiff c (htsub c hη.1)
  · intro x hxS
    refine ⟨c ⟨x, hxS⟩, hnear c x ⟨x, hxS⟩ ?_⟩
    simp only [sub_self, norm_zero]
    exact hr0
  · intro x hx y hy hxy
    have hval : ∀ p : S, (f p).2 + ∑ q : S, c q * ρ (f p - f q) = (f p).2 + η * k p := by
      intro p
      have h1 := (hnear c p p (by simp only [sub_self, norm_zero]; exact hr0)).self_of_nhds
      rw [h1, hcp]
    have hxy' : (f x).2 + η * k ⟨x, hx⟩ = (f y).2 + η * k ⟨y, hy⟩ := by
      rw [← hval ⟨x, hx⟩, ← hval ⟨y, hy⟩]
      exact hxy
    by_contra hne
    have hkne : k ⟨x, hx⟩ - k ⟨y, hy⟩ ≠ 0 :=
      sub_ne_zero.2 fun h => hne (congrArg Subtype.val (hk h))
    refine hηB ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_univ _, ?_⟩
    show ((f y).2 - (f x).2) / (k ⟨x, hx⟩ - k ⟨y, hy⟩) = η
    rw [div_eq_iff hkne]
    linarith

end Manifold
