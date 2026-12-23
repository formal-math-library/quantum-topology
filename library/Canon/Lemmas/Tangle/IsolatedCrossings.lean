/-
The double points of a generic projection of a tangle are isolated.
-/
import Canon.Lemmas.Tangle.Components
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isolated double points of a generic projection

Let `T` be a tangle whose projection to the `(x, z)`-plane is generic. Near an interior parameter
`t₀` of a component, every point of the component at a parameter `t ≠ t₀` is the only point of the
tangle over its projection: the double points of the projection are isolated on every branch.

The proof covers the compact parameter domain of each component by neighbourhoods of three kinds.
Near a parameter whose point does not lie over the point at `t₀` nothing lies over the branch, by
continuity. Near a parameter whose point is another point over the same point of the plane, the
two branches are transverse, so they meet in the plane only at the double point itself. Near `t₀`
on the branch itself the projection is an immersion, hence injective.

## Main results

* `TangleB.eventually_eq_of_hasStrictDerivAt`: a plane curve with non-zero strict derivative is
  locally injective.
* `TangleB.eventually_ne_of_det2_ne_zero`: two plane curves with linearly independent velocities at
  a pair of parameters do not meet at nearby pairs of parameters.
* `TangleB.eventually_no_crossing`: the double points of a generic projection are isolated.
* `TangleB.finite_crossings_of_hasGenericProjection`: a generic projection has finitely many
  double points.
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

variable {a c : ℕ}

/-- The projection of a component of a tangle to the plane is strictly differentiable, with
derivative the projection of the velocity. -/
theorem hasStrictDerivAt_proj_comp (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) :
    HasStrictDerivAt (fun s => proj (T.comp κ s)) (proj (deriv (T.comp κ) t)) t := by
  have h : HasStrictDerivAt (T.comp κ) (deriv (T.comp κ) t) t :=
    (T.comp_contDiff κ).hasStrictDerivAt (by simp)
  exact h.fst.prodMk h.snd.snd

/-- A plane curve with a strict derivative different from zero at a point is injective near that
point: two parameters close to the point with the same image are equal. -/
theorem eventually_eq_of_hasStrictDerivAt {g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t₀ : ℝ}
    (hg : HasStrictDerivAt g v t₀) (hv : v ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀), g p.2 = g p.1 → p.2 = p.1 := by
  obtain ⟨C, hC⟩ := (hg.isTheta_sub hv).2.bound
  filter_upwards [hC] with p hp h
  rw [h, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hp
  exact hp.symm

/-- Two plane curves whose velocities at two parameters are linearly independent do not meet at
pairs of parameters close to, and different from, that pair. -/
theorem eventually_ne_of_det2_ne_zero {g g' : ℝ → ℝ × ℝ} {v v' : ℝ × ℝ} {t₀ s : ℝ}
    (hg : HasDerivAt g v t₀) (hg' : HasDerivAt g' v' s) (hdet : det2 v v' ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, s), p ≠ (t₀, s) → g' p.2 ≠ g p.1 := by
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
      (ContinuousLinearMap.toSpanSingleton ℝ v').comp (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hΦ : HasFDerivAt (fun p : ℝ × ℝ => g p.1 - g' p.2) L (t₀, s) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => g p.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (t₀, s) :=
      HasFDerivAt.comp (t₀, s) hg.hasFDerivAt hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => g' p.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ v').comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (t₀, s) :=
      HasFDerivAt.comp (t₀, s) hg'.hasFDerivAt hasFDerivAt_snd
    exact h1.sub h2
  have hker : LinearMap.ker (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ hxy
    have h1 : x * v.1 - y * v'.1 = 0 := by simpa [hL] using congrArg Prod.fst hxy
    have h2 : x * v.2 - y * v'.2 = 0 := by simpa [hL] using congrArg Prod.snd hxy
    have hx : x * det2 v v' = 0 := by unfold det2; linear_combination v'.2 * h1 - v'.1 * h2
    have hy : y * det2 v v' = 0 := by unfold det2; linear_combination v.2 * h1 - v.1 * h2
    have hx0 : x = 0 := (mul_eq_zero.1 hx).resolve_right hdet
    have hy0 : y = 0 := (mul_eq_zero.1 hy).resolve_right hdet
    rw [hx0, hy0]
    rfl
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hne : ∀ᶠ p in 𝓝[≠] (t₀, s), g p.1 - g' p.2 ≠ 0 := hΦ.eventually_ne ⟨K, hK⟩
  rw [eventually_nhdsWithin_iff] at hne
  filter_upwards [hne] with p hp hp' h
  exact hp hp' (sub_eq_zero.2 h.symm)

/-- **The double points of a generic projection are isolated.**  Near an interior parameter `t₀`
of a component, no point at a parameter `t ≠ t₀` lies over the same point of the plane as another
point of the tangle. -/
theorem eventually_no_crossing (T : TangleB a c) (hT : T.HasGenericProjection)
    (κ : Fin a ⊕ Fin c) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ t in 𝓝[≠] t₀, ∀ κ', ∀ t' ∈ Icc (0 : ℝ) 1,
      proj (T.comp κ' t') = proj (T.comp κ t) → T.comp κ' t' = T.comp κ t := by
  have hjet : ∀ (κ' : Fin a ⊕ Fin c), ∀ s ∈ Icc (0 : ℝ) 1,
      (T.comp κ' s, deriv (T.comp κ') s) ∈ T.jets := fun κ' s hs =>
    T.mem_jets_iff_comp.2 ⟨κ', s, hs, rfl⟩
  have key : ∀ κ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, s), p.1 ≠ t₀ →
      proj (T.comp κ' p.2) = proj (T.comp κ p.1) → T.comp κ' p.2 = T.comp κ p.1 := by
    intro κ' s hs
    by_cases h1 : proj (T.comp κ' s) = proj (T.comp κ t₀)
    · by_cases h2 : T.comp κ' s = T.comp κ t₀
      · obtain ⟨rfl, rfl⟩ := T.comp_injective ht₀ hs h2.symm
        filter_upwards [eventually_eq_of_hasStrictDerivAt (T.hasStrictDerivAt_proj_comp κ t₀)
          (hT.1 _ (hjet κ t₀ hs))] with p hp _ h
        rw [hp h]
      · filter_upwards [eventually_ne_of_det2_ne_zero
          (T.hasStrictDerivAt_proj_comp κ t₀).hasDerivAt
          (T.hasStrictDerivAt_proj_comp κ' s).hasDerivAt
          (hT.2.1 _ (hjet κ t₀ (Ioo_subset_Icc_self ht₀)) _ (hjet κ' s hs) (Ne.symm h2)
            h1.symm)] with p hp hp1 h
        exact absurd h (hp fun hp' => hp1 (congrArg Prod.fst hp'))
    · have hcont : ContinuousAt
          (fun p : ℝ × ℝ => proj (T.comp κ' p.2) - proj (T.comp κ p.1)) (t₀, s) := by
        have hc : ∀ κ'' : Fin a ⊕ Fin c, Continuous fun t => proj (T.comp κ'' t) := fun κ'' =>
          continuous_iff_continuousAt.2 fun t =>
            (T.hasStrictDerivAt_proj_comp κ'' t).hasDerivAt.continuousAt
        exact (((hc κ').comp continuous_snd).sub ((hc κ).comp continuous_fst)).continuousAt
      filter_upwards [hcont.eventually_ne (sub_ne_zero.2 h1)] with p hp _ h
      exact absurd (sub_eq_zero.2 h) hp
  have hall : ∀ᶠ t in 𝓝 t₀, ∀ κ', ∀ t' ∈ Icc (0 : ℝ) 1, t ≠ t₀ →
      proj (T.comp κ' t') = proj (T.comp κ t) → T.comp κ' t' = T.comp κ t :=
    eventually_all.2 fun κ' => isCompact_Icc.eventually_forall_of_forall_eventually (key κ')
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hall] with t ht htne κ' t' ht' h
  exact ht κ' t' ht' htne h

/-- **A generic projection has finitely many double points.**  The pairs of parameters of two
different points of the tangle over one point of the plane are isolated in the compact square of
parameters of any two components, so there are finitely many of them. -/
theorem finite_crossings_of_hasGenericProjection {T : TangleB a c}
    (hT : T.HasGenericProjection) : T.crossings.Finite := by
  have hjet : ∀ (κ : Fin a ⊕ Fin c), ∀ s ∈ Icc (0 : ℝ) 1,
      (T.comp κ s, deriv (T.comp κ) s) ∈ T.jets := fun κ s hs =>
    T.mem_jets_iff_comp.2 ⟨κ, s, hs, rfl⟩
  have hc : ∀ κ : Fin a ⊕ Fin c, Continuous fun t => proj (T.comp κ t) := fun κ =>
    continuous_iff_continuousAt.2 fun t =>
      (T.hasStrictDerivAt_proj_comp κ t).hasDerivAt.continuousAt
  -- two parameters of `[0, 1]` with the same point belong to one component and differ by a period
  have hsame : ∀ {κ κ' : Fin a ⊕ Fin c} {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      T.comp κ t = T.comp κ' t' →
      κ = κ' ∧ ∃ n : ℤ, t - n = t' ∧ ∀ u, T.comp κ (u - n) = T.comp κ u := by
    intro κ κ' t t' ht ht' h
    rcases κ with i | j <;> rcases κ' with i' | j'
    · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' h
      exact ⟨rfl, 0, by simp, fun u => by simp⟩
    · exact absurd h (T.arc_ne_circle i j' t ht t')
    · exact absurd h.symm (T.arc_ne_circle i' j t' ht' t)
    · obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp h
      refine ⟨rfl, n, by linarith, fun u => ?_⟩
      have h1 := (T.circle_periodic j).sub_int_mul_eq (x := u) n
      rw [mul_one] at h1
      exact h1
  -- the pairs of parameters of two different points over one point of the plane are isolated
  have key : ∀ κ κ', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ᶠ p : ℝ × ℝ in 𝓝 z, p ≠ z →
      proj (T.comp κ p.1) = proj (T.comp κ' p.2) → T.comp κ p.1 = T.comp κ' p.2 := by
    rintro κ κ' ⟨t₀, s⟩ ⟨ht₀, hs⟩
    by_cases h1 : proj (T.comp κ t₀) = proj (T.comp κ' s)
    · by_cases h2 : T.comp κ t₀ = T.comp κ' s
      · obtain ⟨rfl, n, hn, hper⟩ := hsame ht₀ hs h2
        have hφ : Tendsto (fun p : ℝ × ℝ => (p.1 - n, p.2)) (𝓝 (t₀, s)) (𝓝 (s, s)) := by
          have : ContinuousAt (fun p : ℝ × ℝ => (p.1 - (n : ℝ), p.2)) (t₀, s) := by fun_prop
          have hn' : t₀ - (n : ℝ) = s := hn
          have e : (fun p : ℝ × ℝ => (p.1 - (n : ℝ), p.2)) (t₀, s) = (s, s) := by
            show (t₀ - (n : ℝ), s) = (s, s)
            rw [hn']
          rw [← e]
          exact this
        filter_upwards [hφ.eventually (eventually_eq_of_hasStrictDerivAt
          (T.hasStrictDerivAt_proj_comp κ s) (hT.1 _ (hjet κ s hs)))] with p hp _ h
        rw [← hper p.1] at h ⊢
        rw [hp h.symm]
      · filter_upwards [eventually_ne_of_det2_ne_zero
          (T.hasStrictDerivAt_proj_comp κ t₀).hasDerivAt
          (T.hasStrictDerivAt_proj_comp κ' s).hasDerivAt
          (hT.2.1 _ (hjet κ t₀ ht₀) _ (hjet κ' s hs) h2 h1)] with p hp hpne h
        exact absurd h.symm (hp hpne)
    · have hcont : ContinuousAt
          (fun p : ℝ × ℝ => proj (T.comp κ p.1) - proj (T.comp κ' p.2)) (t₀, s) :=
        (((hc κ).comp continuous_fst).sub ((hc κ').comp continuous_snd)).continuousAt
      filter_upwards [hcont.eventually_ne (sub_ne_zero.2 h1)] with p hp _ h
      exact absurd (sub_eq_zero.2 h) hp
  -- hence they are finite in number, the square of parameters being compact
  have hfin : ∀ κ κ', {p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      T.comp κ p.1 ≠ T.comp κ' p.2 ∧ proj (T.comp κ p.1) = proj (T.comp κ' p.2)}.Finite := by
    intro κ κ'
    by_contra hinf
    obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_Icc.prod isCompact_Icc) fun p hp => hp.1
    rw [accPt_iff_frequently] at hacc
    exact hacc ((key κ κ' z hz).mono fun p hp hp' => hp'.2.2.1 (hp hp'.1 hp'.2.2.2))
  refine (finite_iUnion fun κ => finite_iUnion fun κ' =>
    (hfin κ κ').image fun p : ℝ × ℝ => proj (T.comp κ p.1)).subset ?_
  rintro x ⟨p, hp, q, hq, hpq, hpx, hqx⟩
  obtain ⟨κ, t, ht, rfl⟩ := T.mem_carrier_iff_comp.1 hp
  obtain ⟨κ', t', ht', rfl⟩ := T.mem_carrier_iff_comp.1 hq
  exact mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨κ', (t, t'), ⟨⟨ht, ht'⟩, hpq, hpx.trans hqx.symm⟩, hpx⟩⟩

end TangleB
