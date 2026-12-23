/-
Regular shadows after replacing an arc of a core system over a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.ReplaceArc
import Canon.Lemmas.Diagram.RegularArc

/-!
# Regular shadows after replacing an arc

Let `c` be a core system of the total space of a fibred map `p : M → F`, and let an arc of its
`i`-th curve be replaced, in a fibre chart, by the arc with a new shadow `w` and the old height
(`Skein.Fibred.replaceArc`).  If the old shadows are regular away from the part of the surface
over a set `B` of the plane of the chart that the cores meet only along the arc, and if the new
plane curve is regular and has its inner part in `B`, then the new shadows are regular.

## Main results

* `Diagram.IsRegularArc.linearIndependent_deriv`, `Diagram.IsRegularArc.eq_or_eq_or_eq`: the
  double points of a regular arc are transversal, and it has no triple point.
* `Skein.Fibred.IsFibreChart.deriv_chart_proj_replaceArc`: the velocity of the shadow of the new
  arc, read in the base chart, is the velocity of the new plane curve.
* `Skein.Fibred.isRegularOver_replaceArc`: the core system with the arc replaced has regular
  shadows.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram

/-- At two different parameters with the same point the velocities of a regular arc are linearly
independent. -/
theorem IsRegularArc.linearIndependent_deriv {w : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (h : IsRegularArc w J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hne : a ≠ b)
    (hab : w a = w b) : LinearIndependent ℝ ![deriv w a, deriv w b] := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact linearIndependent_of_planeDet_ne_zero (h.2.1 a ha b hb hlt hab)
  · refine linearIndependent_of_planeDet_ne_zero ?_
    rw [planeDet_swap]
    exact neg_ne_zero.2 (h.2.1 b hb a ha hgt hab.symm)

/-- Three parameters of a regular arc with the same point are not all different. -/
theorem IsRegularArc.eq_or_eq_or_eq {w : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (h : IsRegularArc w J) {a b c : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J)
    (hab : w a = w b) (hbc : w b = w c) : a = b ∨ b = c ∨ a = c := by
  by_contra hne
  rw [not_or, not_or] at hne
  obtain ⟨h1, h2, h3⟩ := hne
  have hac : w a = w c := hab.trans hbc
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3
  · exact h.2.2 a ha b hb c hc h1 h2 hab hbc
  · exact lt_irrefl a (h1.trans (h2.trans h3))
  · exact h.2.2 a ha c hc b hb h3 h2 hac hbc.symm
  · exact h.2.2 c hc a ha b hb h3 h1 hac.symm hab
  · exact h.2.2 b hb a ha c hc h1 h3 hab.symm hac
  · exact h.2.2 b hb c hc a ha h2 h3 hbc hac.symm
  · exact lt_irrefl a (h3.trans (h2.trans h1))
  · exact h.2.2 c hc b hb a ha h2 h1 hbc.symm hab.symm

end Diagram

namespace Skein.Fibred

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-! ### The shadow of the new arc -/

/-- Near a parameter of a translate of the window the shadow of the new arc, read in the base
chart, is the new plane curve. -/
theorem IsFibreChart.chart_proj_replaceArc_eventuallyEq (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} {k : ℤ} (hk : |s + k - s₀| < ρ) :
    (fun t => e (p (replaceArc ψ c i s₀ ρ w i t))) =ᶠ[𝓝 s] fun t => w (t + k) := by
  have hopen : IsOpen {t : ℝ | |t + k - s₀| < ρ} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds hk] with t ht
  rw [hψ.proj_replaceArc hρ ht, e.right_inv (by rw [hψ.target_eq]; exact mem_univ _)]

/-- At a parameter of a translate of the window the velocity of the shadow of the new arc, read
in the base chart, is the velocity of the new plane curve. -/
theorem IsFibreChart.deriv_chart_proj_replaceArc (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} {k : ℤ} (hk : |s + k - s₀| < ρ) :
    deriv (fun t => e (p (replaceArc ψ c i s₀ ρ w i t))) s = deriv w (s + k) := by
  rw [(hψ.chart_proj_replaceArc_eventuallyEq hρ hk).deriv_eq]
  exact deriv_comp_add_const w k s

/-- The shadow of a point of the new arc lies in the domain of the base chart. -/
theorem IsFibreChart.proj_replaceArc_mem_source (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} {k : ℤ} (hk : |s + k - s₀| < ρ) :
    p (replaceArc ψ c i s₀ ρ w i s) ∈ e.source := by
  rw [hψ.proj_replaceArc hρ hk]
  exact e.map_target (by rw [hψ.target_eq]; exact mem_univ _)

/-- Two points of the new arc with the same shadow are over the same point of the new plane
curve. -/
theorem IsFibreChart.eq_of_proj_replaceArc_eq (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' : ℝ} {k k' : ℤ} (hk : |s + k - s₀| < ρ)
    (hk' : |s' + k' - s₀| < ρ)
    (h : p (replaceArc ψ c i s₀ ρ w i s) = p (replaceArc ψ c i s₀ ρ w i s')) :
    w (s + k) = w (s' + k') := by
  rw [hψ.proj_replaceArc hρ hk, hψ.proj_replaceArc hρ hk'] at h
  have h1 := congrArg e h
  rwa [e.right_inv (by rw [hψ.target_eq]; exact mem_univ _),
    e.right_inv (by rw [hψ.target_eq]; exact mem_univ _)] at h1

/-! ### Regular shadows -/

/-- **Regular shadows after replacing an arc.**  Let the shadows of the core
system `c` be regular over the complement of the part of the surface lying over a set `B` of the
plane of a fibre chart, over which the cores have no other point than those of the window of
radius `ρ` about the parameter `s₀` of the `i`-th core.  Let `w` be a plane curve, smooth on the
window, which near its two ends is the shadow of the arc, whose inner part lies in `B`, and which
is regular on the window.  Then the core system with the arc replaced by `w` has regular
shadows. -/
theorem isRegularOver_replaceArc [T2Space M] {o : Manifold.Orientation I M} {p : M → F}
    (_hp : IsFibred o p) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i : Fin n) {s₀ ρ' ρ : ℝ} (_hρ' : 0 < ρ')
    (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2) (hsrc : ∀ s, |s - s₀| < ρ → p (c i s) ∈ e.source)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw : ContDiffOn ℝ ∞ w (Metric.ball s₀ ρ))
    (hwe : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w s = e (p (c i s)))
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : ∀ j s, p (c j s) ∈ e.symm '' B → j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ)
    (hwB : ∀ s, |s - s₀| ≤ ρ' → w s ∈ B)
    (hreg : IsRegularOver o p c (e.symm '' B)ᶜ) (hwreg : IsRegularArc w (Metric.ball s₀ ρ)) :
    IsRegularOver o p (replaceArc ψ c i s₀ ρ w) Set.univ := by
  -- the new curves are smooth and lie in the interior
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (replaceArc ψ c i s₀ ρ w j) :=
    contMDiff_replaceArc_apply hψ hc i hρ hρ2 hsrc hw hwe
  have hint : ∀ j s, I.IsInteriorPoint (replaceArc ψ c i s₀ ρ w j s) :=
    isInteriorPoint_replaceArc hψ hc hρ2.le
  -- a parameter point of the new system with shadow over `B` is a point of the window
  have hwin : ∀ j s, p (replaceArc ψ c i s₀ ρ w j s) ∈ e.symm '' B →
      j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ := by
    intro j s hs
    by_contra hnot
    rw [replaceArc_of_not hnot] at hs
    exact hnot (hB j s hs)
  -- near a parameter point with shadow not over `B` the new system is the old one
  have hold : ∀ j s, p (replaceArc ψ c i s₀ ρ w j s) ∉ e.symm '' B →
      replaceArc ψ c i s₀ ρ w j =ᶠ[𝓝 s] c j := by
    intro j s hs
    refine eventuallyEq_replaceArc hψ hc hρ hρ2 hsrc hwe j fun hj k => ?_
    subst hj
    by_contra hk
    rw [not_lt] at hk
    apply hs
    rw [hψ.proj_replaceArc hρ2.le (hk.trans_lt hρ)]
    exact ⟨_, hwB _ hk, rfl⟩
  -- there the velocities of the shadows are the old ones, in every chart
  have hder : ∀ (e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (j : Fin n) (s : ℝ),
      replaceArc ψ c i s₀ ρ w j =ᶠ[𝓝 s] c j →
      deriv (fun t => e' (p (replaceArc ψ c i s₀ ρ w j t))) s =
        deriv (fun t => e' (p (c j t))) s :=
    fun e' j s h => (h.fun_comp fun x => e' (p x)).deriv_eq
  have hball : ∀ {s : ℝ} {k : ℤ}, |s + k - s₀| < ρ → s + k ∈ Metric.ball s₀ ρ := fun h => by
    rwa [Metric.mem_ball, Real.dist_eq]
  refine ⟨fun e' ψ' h' j s _ hs' => ?_, fun e' ψ' h' j j' s s' _ hs' hjj hne => ?_,
    fun j j' j'' s s' s'' _ h12 h23 => ?_⟩
  · -- the velocity
    by_cases hBs : p (replaceArc ψ c i s₀ ρ w j s) ∈ e.symm '' B
    · obtain ⟨rfl, k, hk⟩ := hwin j s hBs
      obtain ⟨L, hL⟩ := hψ.exists_linearEquiv_deriv h'
        (hψ.proj_replaceArc_mem_source hρ2.le hk) hs'
      rw [hL _ s (hsm j).contMDiffAt (hint j s) rfl, hψ.deriv_chart_proj_replaceArc hρ2.le hk]
      exact fun h0 => hwreg.1 _ (hball hk) (L.map_eq_zero_iff.1 h0)
    · have hev := hold j s hBs
      rw [hder e' j s hev]
      rw [hev.eq_of_nhds] at hBs hs'
      exact hreg.1 e' ψ' h' j s hBs hs'
  · -- two parameter points with the same shadow
    by_cases hBs : p (replaceArc ψ c i s₀ ρ w j s) ∈ e.symm '' B
    · obtain ⟨rfl, k, hk⟩ := hwin j s hBs
      obtain ⟨rfl, k', hk'⟩ := hwin j' s' (hjj ▸ hBs)
      have hww : w (s + k) = w (s' + k') := hψ.eq_of_proj_replaceArc_eq hρ2.le hk hk' hjj
      have hne' : s + k ≠ s' + k' := fun h => hne ⟨rfl, k - k', by push_cast; linarith⟩
      have hli := hwreg.linearIndependent_deriv (hball hk) (hball hk') hne' hww
      obtain ⟨L, hL⟩ := hψ.exists_linearEquiv_deriv h'
        (hψ.proj_replaceArc_mem_source hρ2.le hk) hs'
      rw [hL _ s (hsm j').contMDiffAt (hint j' s) rfl,
        hL _ s' (hsm j').contMDiffAt (hint j' s') hjj.symm,
        hψ.deriv_chart_proj_replaceArc hρ2.le hk, hψ.deriv_chart_proj_replaceArc hρ2.le hk']
      have hmap := hli.map' (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        (LinearMap.ker_eq_bot.2 L.injective)
      have hfun : ![L (deriv w (s + k)), L (deriv w (s' + k'))] =
          ⇑(L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘
            ![deriv w (s + k), deriv w (s' + k')] := by
        ext m : 1
        fin_cases m <;> rfl
      rw [hfun]
      exact hmap
    · have hBs' : p (replaceArc ψ c i s₀ ρ w j' s') ∉ e.symm '' B := hjj ▸ hBs
      have hev := hold j s hBs
      have hev' := hold j' s' hBs'
      rw [hder e' j s hev, hder e' j' s' hev']
      rw [hev.eq_of_nhds] at hBs hs'
      rw [hev.eq_of_nhds, hev'.eq_of_nhds] at hjj
      exact hreg.2.1 e' ψ' h' j j' s s' hBs hs' hjj hne
  · -- three parameter points with the same shadow
    by_cases hBs : p (replaceArc ψ c i s₀ ρ w j s) ∈ e.symm '' B
    · have hBs' : p (replaceArc ψ c i s₀ ρ w j' s') ∈ e.symm '' B := h12 ▸ hBs
      obtain ⟨rfl, k, hk⟩ := hwin j s hBs
      obtain ⟨rfl, k', hk'⟩ := hwin j' s' hBs'
      obtain ⟨rfl, k'', hk''⟩ := hwin j'' s'' (h23 ▸ hBs')
      have hww : w (s + k) = w (s' + k') := hψ.eq_of_proj_replaceArc_eq hρ2.le hk hk' h12
      have hww' : w (s' + k') = w (s'' + k'') :=
        hψ.eq_of_proj_replaceArc_eq hρ2.le hk' hk'' h23
      rcases hwreg.eq_or_eq_or_eq (hball hk) (hball hk') (hball hk'') hww hww' with h | h | h
      · exact Or.inl ⟨rfl, k - k', by push_cast; linarith⟩
      · exact Or.inr (Or.inl ⟨rfl, k' - k'', by push_cast; linarith⟩)
      · exact Or.inr (Or.inr ⟨rfl, k - k'', by push_cast; linarith⟩)
    · have hBs' : p (replaceArc ψ c i s₀ ρ w j' s') ∉ e.symm '' B := h12 ▸ hBs
      have hBs'' : p (replaceArc ψ c i s₀ ρ w j'' s'') ∉ e.symm '' B := h23 ▸ hBs'
      have hev := hold j s hBs
      have hev' := hold j' s' hBs'
      have hev'' := hold j'' s'' hBs''
      rw [hev.eq_of_nhds] at hBs
      rw [hev.eq_of_nhds, hev'.eq_of_nhds] at h12
      rw [hev'.eq_of_nhds, hev''.eq_of_nhds] at h23
      exact hreg.2.2 j j' j'' s s' s'' hBs h12 h23

end Skein.Fibred
