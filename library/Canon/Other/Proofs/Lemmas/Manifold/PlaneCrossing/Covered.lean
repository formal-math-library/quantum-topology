import Canon.Other.Proofs.Lemmas.Manifold.PlaneCrossing
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Crossings of loops on a surface covered by the plane

Let two loops through one point move by a homotopy, and let two maps to the circle wind once and
not at all along the first, not at all and once along the second. In the covering plane the lifted
lines then meet only in a bounded set of parameters, so the lifts of coordinate systems at
crossings at both ends of the homotopy have the same sense.

## Main results

* `Canon.exists_lifts_isOrientationPreservingAt_iff`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

variable {S : Type*} [TopologicalSpace S] {π : EuclideanPlane → S}

/-- The function `f` turns `n` times along the loop `c` of period one. -/
def TurnsAlong (f : S → Circle) (c : ℝ → S) (n : ℤ) : Prop :=
  ∃ L : ℝ → ℝ, Continuous L ∧ (∀ t, Circle.exp (L t) = f (c t)) ∧ L 1 = L 0 + 2 * Real.pi * n

/-- A family of loops lifts to a family of lines through any point over its first value. -/
theorem exists_lift_family (hπ : IsCoveringMap π) {p : I → ℝ → S}
    (hp : Continuous fun x : I × ℝ => p x.1 x.2) {e : EuclideanPlane} (he : π e = p 0 0) :
    ∃ P : I → ℝ → EuclideanPlane, Continuous (fun x : I × ℝ => P x.1 x.2) ∧ P 0 0 = e ∧
      ∀ u s, π (P u s) = p u s := by
  have hc : Continuous fun x : ℝ × ℝ => p (projIcc (0 : ℝ) 1 zero_le_one x.1) x.2 :=
    hp.comp (((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp continuous_fst).prodMk
      continuous_snd)
  obtain ⟨F, ⟨h0, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts ⟨_, hc⟩ ((0 : ℝ), (0 : ℝ)) e
    (by simp [he])
  refine ⟨fun u s => F ((u : ℝ), s), F.continuous.comp (by fun_prop), by simpa using h0,
    fun u s => ?_⟩
  simpa using congrFun hF ((u : ℝ), s)

omit [TopologicalSpace S] in
/-- A logarithm of a circle map along lifted lines grows by the turns, up to a bounded error. -/
theorem exists_bound_turns {f : S → Circle} {F : EuclideanPlane → ℝ} (hF : Continuous F)
    (hFf : ∀ x, Circle.exp (F x) = f (π x)) {p : I → ℝ → S} (hp1 : ∀ u s, p u (s + 1) = p u s)
    {P : I → ℝ → EuclideanPlane} (hP : Continuous fun x : I × ℝ => P x.1 x.2)
    (hPp : ∀ u s, π (P u s) = p u s) {n : ℤ} (hn : TurnsAlong f (p 0) n) :
    (∀ u s, F (P u (s + 1)) = F (P u s) + 2 * Real.pi * n) ∧
      ∃ C, ∀ u s, |F (P u s) - 2 * Real.pi * n * s| ≤ C := by
  obtain ⟨L, hLc, hL, hL1⟩ := hn
  have hd : ∀ t, F (P 0 t) - L t = F (P 0 0) - L 0 := fun t =>
    Circle.isCoveringMap_exp.const_of_comp (g := fun t => F (P 0 t) - L t)
      ((hF.comp (hP.comp (by fun_prop : Continuous fun t : ℝ => ((0 : I), t)))).sub hLc)
      (fun a b => by simp only [Circle.exp_sub, hFf, hPp, hL, div_self']) t 0
  have key : ∀ u s, F (P u (s + 1)) = F (P u s) + 2 * Real.pi * n := fun u s => by
    have h := Circle.isCoveringMap_exp.const_of_comp
      (g := fun x : I × ℝ => F (P x.1 (x.2 + 1)) - F (P x.1 x.2))
      ((hF.comp (hP.comp (by fun_prop : Continuous fun x : I × ℝ => (x.1, x.2 + 1)))).sub
        (hF.comp hP))
      (fun a b => by simp only [Circle.exp_sub, hFf, hPp, hp1, div_self']) (u, s) (0, 0)
    have := hd 1
    simp only [zero_add] at h
    linarith
  refine ⟨key, ?_⟩
  let δ : I × ℝ → ℝ := fun x => F (P x.1 x.2) - 2 * Real.pi * n * x.2
  have hδ : Continuous δ := (hF.comp hP).sub (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_univ.prod isCompact_Icc :
    IsCompact ((univ : Set I) ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hδ.continuousOn
  refine ⟨C, fun u s => ?_⟩
  have hper : Function.Periodic (fun s => δ (u, s)) 1 := fun s => by
    simp only [δ, key u s]
    ring
  have := hC (u, Int.fract s) ⟨trivial, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rw [Real.norm_eq_abs, Int.fract] at this
  have e := hper.int_mul ⌊s⌋ (s - ⌊s⌋)
  simp only [mul_one, sub_add_cancel] at e
  rwa [← e] at this

/-- What holds along an axis of a coordinate system holds for the lifts. -/
theorem eventually_lift_axis (hπ : IsCoveringMap π) {g : EuclideanPlane → S}
    (hg : IsOpenEmbedding g) {G : EuclideanPlane → EuclideanPlane} (hG : Continuous G)
    (hGg : ∀ v, π (G v) = g v) {p : ℝ → S} (hp : Continuous p) (hp0 : p 0 = g 0)
    {P : ℝ → EuclideanPlane} (hP : Continuous P) (hPp : ∀ s, π (P s) = p s) (hP0 : P 0 = G 0)
    (i : Fin 2) (R : ℝ → Prop) {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (h : ∀ᶠ s in l, ∃ a, R a ∧ p s = g (EuclideanSpace.single i a)) :
    ∀ᶠ s in l, ∃ a, R a ∧ P s = G (EuclideanSpace.single i a) := by
  obtain ⟨φ, h0, hφ⟩ := hπ.isLocalHomeomorph (G 0)
  let e := hg.toOpenPartialHomeomorph
  have he : ∀ v, e.symm (g v) = v := fun v => e.left_inv (by simp [e])
  have hP' : Tendsto P (𝓝 0) (𝓝 (G 0)) := hP.tendsto' 0 _ hP0
  have hw : Tendsto (fun s => G (e.symm (p s))) (𝓝 0) (𝓝 (G 0)) := by
    have he0 : ContinuousAt e.symm (p 0) := e.continuousAt_symm (by simp [e, hp0])
    have := hG.continuousAt.tendsto.comp (he0.tendsto.comp hp.continuousAt.tendsto)
    simpa [Function.comp_def, hp0, he] using this
  have hsrc := φ.open_source.mem_nhds h0
  filter_upwards [h, hl (hP' hsrc), hl (hw hsrc)] with s hs h1 h2
  obtain ⟨a, ha, hs⟩ := hs
  refine ⟨a, ha, φ.injOn h1 ?_ ?_⟩
  · simpa [hs, he] using h2
  · rw [← hφ, hPp, hGg, hs]

/-- Two pairs of loops, joined by a homotopy, which cross once and are told apart by two circle
maps: the lifted coordinate systems at the crossings have the same sense. -/
theorem exists_lifts_isOrientationPreservingAt_iff (hπ : IsCoveringMap π)
    {p q : I → ℝ → S} (hp : Continuous fun x : I × ℝ => p x.1 x.2)
    (hq : Continuous fun x : I × ℝ => q x.1 x.2)
    (hp1 : ∀ u s, p u (s + 1) = p u s) (hq1 : ∀ u s, q u (s + 1) = q u s)
    (hpq : ∀ u, p u 0 = q u 0) {f₁ f₂ : C(S, Circle)}
    (h₁p : TurnsAlong f₁ (p 0) 1) (h₁q : TurnsAlong f₁ (q 0) 0)
    (h₂p : TurnsAlong f₂ (p 0) 0) (h₂q : TurnsAlong f₂ (q 0) 1)
    (hone : ∀ u : I, u = 0 ∨ u = 1 → ∀ s t, p u s = q u t → (∃ n : ℤ, s = n) ∧ ∃ m : ℤ, t = m)
    {e : EuclideanPlane} (he : π e = p 0 0)
    {g g' : EuclideanPlane → S} (hg : IsOpenEmbedding g) (hg' : IsOpenEmbedding g')
    (hg0 : g 0 = p 0 0) (hg0' : g' 0 = p 1 0)
    (hpp : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, p 0 s = g (EuclideanSpace.single 0 a))
    (hpn : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, p 0 s = g (EuclideanSpace.single 0 a))
    (hqp : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, q 0 s = g (EuclideanSpace.single 1 a))
    (hqn : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, q 0 s = g (EuclideanSpace.single 1 a))
    (hpp' : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, p 1 s = g' (EuclideanSpace.single 0 a))
    (hpn' : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, p 1 s = g' (EuclideanSpace.single 0 a))
    (hqp' : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, q 1 s = g' (EuclideanSpace.single 1 a))
    (hqn' : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, q 1 s = g' (EuclideanSpace.single 1 a)) :
    ∃ G G' : EuclideanPlane → EuclideanPlane, IsOpenEmbedding G ∧ IsOpenEmbedding G' ∧ G 0 = e ∧
      (∀ v, π (G v) = g v) ∧ (∀ v, π (G' v) = g' v) ∧
        (IsOrientationPreservingAt G 0 ↔ IsOrientationPreservingAt G' 0) := by
  obtain ⟨P, hP, hP00, hPp⟩ := exists_lift_family hπ hp he
  obtain ⟨Q, hQ, hQ00, hQq⟩ := exists_lift_family hπ hq (e := e) (he.trans (hpq 0))
  have hPQ : ∀ u, P u 0 = Q u 0 := fun u => congrFun (hπ.eq_of_comp_eq
    (g₁ := fun u => P u 0) (g₂ := fun u => Q u 0) (hP.comp (by fun_prop : Continuous fun u : I =>
      (u, (0 : ℝ)))) (hQ.comp (by fun_prop : Continuous fun u : I => (u, (0 : ℝ))))
    (funext fun u => by simp [hPp, hQq, hpq]) 0 (hP00.trans hQ00.symm)) u
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := hπ.existsUnique_continuousMap_lifts ⟨g, hg.continuous⟩
    (0 : EuclideanPlane) (P 0 0) (by simp [hPp, hg0])
  obtain ⟨G', ⟨hG0', hG'⟩, -⟩ := hπ.existsUnique_continuousMap_lifts ⟨g', hg'.continuous⟩
    (0 : EuclideanPlane) (P 1 0) (by simp [hPp, hg0'])
  have hGo : IsOpenEmbedding G :=
    hπ.isLocalHomeomorph.isOpenEmbedding_of_comp (hG ▸ hg) G.continuous
  have hGo' : IsOpenEmbedding G' :=
    hπ.isLocalHomeomorph.isOpenEmbedding_of_comp (hG' ▸ hg') G'.continuous
  refine ⟨G, G', hGo, hGo', hG0.trans hP00, congrFun hG, congrFun hG', ?_⟩
  have hlift : ∀ f : C(S, Circle), ∃ F : EuclideanPlane → ℝ, Continuous F ∧
      ∀ x, Circle.exp (F x) = f (π x) := fun f => by
    obtain ⟨r, hr⟩ := Circle.exp_surjective (f (π 0))
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (f.comp ⟨π, hπ.continuous⟩) (0 : EuclideanPlane) r hr
    exact ⟨F, F.continuous, congrFun hF⟩
  obtain ⟨F₁, hF₁, hF₁f⟩ := hlift f₁
  obtain ⟨F₂, hF₂, hF₂f⟩ := hlift f₂
  obtain ⟨k₁p, A, hA⟩ := exists_bound_turns hF₁ hF₁f hp1 hP hPp h₁p
  obtain ⟨k₁q, B, hB⟩ := exists_bound_turns hF₁ hF₁f hq1 hQ hQq h₁q
  obtain ⟨k₂p, A', hA'⟩ := exists_bound_turns hF₂ hF₂f hp1 hP hPp h₂p
  obtain ⟨k₂q, B', hB'⟩ := exists_bound_turns hF₂ hF₂f hq1 hQ hQq h₂q
  have hper : ∀ {φ : ℝ → ℝ} {c : ℝ}, (∀ s, φ (s + 1) = φ s + c) → ∀ n : ℤ, φ n = φ 0 + c * n :=
    fun {φ c} h n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ k hk =>
        push_cast at hk ⊢
        rw [h, hk]; ring
      | pred k hk =>
        have := h (-(k : ℝ) - 1)
        push_cast at hk ⊢
        simp only [sub_add_cancel] at this
        linarith
  refine isOrientationPreservingAt_iff_of_crossings hGo hGo' hP hQ
    (C := max ((A + B) / (2 * Real.pi)) ((A' + B') / (2 * Real.pi))) (fun u s t h => ?_)
    (fun u hu s t h => ?_) hG0.symm ((hPQ 0).symm.trans hG0.symm) hG0'.symm
    ((hPQ 1).symm.trans hG0'.symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have ha := abs_le.1 (hA u s)
    have hb := abs_le.1 (hB u t)
    have ha' := abs_le.1 (hA' u s)
    have hb' := abs_le.1 (hB' u t)
    simp only [h, Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_mul, sub_zero]
      at ha hb ha' hb'
    refine ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩ <;>
      rw [le_div_iff₀ Real.two_pi_pos, ← abs_of_pos Real.two_pi_pos, ← abs_mul] <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨⟨n, rfl⟩, m, rfl⟩ := hone u hu s t (by rw [← hPp, ← hQq, h])
    have e₁ := hper (φ := fun s => F₁ (P u s)) (k₁p u) n
    have e₂ := hper (φ := fun s => F₁ (Q u s)) (k₁q u) m
    have e₃ := hper (φ := fun s => F₂ (P u s)) (k₂p u) n
    have e₄ := hper (φ := fun s => F₂ (Q u s)) (k₂q u) m
    simp only [h] at e₁ e₂ e₃ e₄
    simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_mul, add_zero, hPQ u]
      at e₁ e₂ e₃ e₄
    constructor
    · exact (mul_eq_zero.1 (by linarith : (2 * Real.pi) * (n : ℝ) = 0)).resolve_left
        Real.two_pi_pos.ne'
    · exact (mul_eq_zero.1 (by linarith : (2 * Real.pi) * (m : ℝ) = 0)).resolve_left
        Real.two_pi_pos.ne'
  all_goals first
    | exact eventually_lift_axis hπ hg G.continuous (congrFun hG)
        (hp.comp (by fun_prop : Continuous fun s : ℝ => ((0 : I), s))) hg0.symm
        (hP.comp (by fun_prop : Continuous fun s : ℝ => ((0 : I), s))) (hPp 0) hG0.symm 0 _
        nhdsWithin_le_nhds ‹_›
    | exact eventually_lift_axis hπ hg G.continuous (congrFun hG)
        (hq.comp (by fun_prop : Continuous fun s : ℝ => ((0 : I), s)))
        ((hpq 0).symm.trans hg0.symm)
        (hQ.comp (by fun_prop : Continuous fun s : ℝ => ((0 : I), s))) (hQq 0)
        ((hPQ 0).symm.trans hG0.symm) 1 _ nhdsWithin_le_nhds ‹_›
    | exact eventually_lift_axis hπ hg' G'.continuous (congrFun hG')
        (hp.comp (by fun_prop : Continuous fun s : ℝ => ((1 : I), s))) hg0'.symm
        (hP.comp (by fun_prop : Continuous fun s : ℝ => ((1 : I), s))) (hPp 1) hG0'.symm 0 _
        nhdsWithin_le_nhds ‹_›
    | exact eventually_lift_axis hπ hg' G'.continuous (congrFun hG')
        (hq.comp (by fun_prop : Continuous fun s : ℝ => ((1 : I), s)))
        ((hpq 1).symm.trans hg0'.symm)
        (hQ.comp (by fun_prop : Continuous fun s : ℝ => ((1 : I), s))) (hQq 1)
        ((hPQ 1).symm.trans hG0'.symm) 1 _ nhdsWithin_le_nhds ‹_›

end Canon

end
