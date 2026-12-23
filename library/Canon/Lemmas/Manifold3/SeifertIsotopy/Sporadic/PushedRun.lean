/-
Runs of pushed arcs as projections of the chain of lifts, and cycles of one face.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FaceLoop
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Runs of a cycle

A run of pushed arcs is the pushed projection of the chain of the lifted arcs. So for two cycles
beside a face of Euler characteristic zero that wind equally often, not zero times, the pushed
projection of a path of the closure of the trace conjugates the run of the one to that of the
other.

## Main results

* `Manifold3.SeifertIsotopy.eventually_mem_pushDomain`
* `Manifold3.SeifertIsotopy.IsPushed.exists_chain`
* `Manifold3.SeifertIsotopy.IsPushed.homotopic_conj_run`
-/

open Set Function Filter Topology Port Surface AlgebraicTopology
open scoped Manifold unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- Arcs whole periods further on are translated by the turns of the periods. -/
theorem IsGraphSide.period_mul {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M]
    {n : ℕ} {j : C(S, M)} {P : Finset S} {cc : ZMod n → C(I, S)} {U : Set M}
    {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t' : ℤ}
    (hs : IsGraphSide j P cc U Φ b sh q t') (l i : ℤ) (s : I) :
    b (l + i * n) s = shift (i * q) (b l s) := by
  induction i using Int.induction_on with
  | zero => simp [shift_zero]
  | succ i ih => rw [add_mul, one_mul, ← add_assoc, hs.period, ih, shift_shift, add_mul, one_mul,
      add_comm q]
  | pred i ih =>
    have e := hs.period (l + (-(i : ℤ) - 1) * n) s
    rw [show l + (-(i : ℤ) - 1) * n + n = l + -(i : ℤ) * n by ring, ih] at e
    apply (shift q).injective
    rw [← e, shift_shift]
    congr 2
    ring

variable {M : Type} [TopologicalSpace M]

/-- **All lifts of middle heights are in the domain** for small pushes. -/
theorem eventually_mem_pushDomain {h : M → ℝ} (hh : Continuous h) (Φ : C(SolidTorus, M))
    {c c' d d' : ℝ} (hc : c < c') (hd : d' < d) :
    ∀ᶠ η in 𝓝 (0 : I), ∀ x, h (Φ (coverMap x)) ∈ Icc c' d' → x ∈ pushDomain h Φ c d η := by
  obtain ⟨κ, hκ, hκc, hκd⟩ : ∃ κ > 0, c + κ ≤ c' ∧ d' ≤ d - κ :=
    ⟨min (c' - c) (d - d'), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (c' - c) (d - d')], by linarith [min_le_right (c' - c) (d - d')]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_height_pushPoint hh Φ hκ)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds _ hε) fun η hη x hx η' hη' => ?_
  have hη'ε : η' ∈ Metric.ball (0 : I) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg η'.2.1]
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg η.2.1] at hη
    exact lt_of_le_of_lt (show (η' : ℝ) ≤ η from hη') hη
  have h1 := abs_lt.1 (hball η' hη'ε x)
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- A domain that holds all lifts of a range of heights is near each lift of an inner height. -/
theorem pushDomain_mem_nhds {h : M → ℝ} (hh : Continuous h) {Φ : C(SolidTorus, M)}
    {c c' d d' t₀ : ℝ} {η : I}
    (hdom : ∀ x, h (Φ (coverMap x)) ∈ Icc c' d' → x ∈ pushDomain h Φ c d η)
    (ht₀ : t₀ ∈ Ioo c' d') {x : Cover} (hx : h (Φ (coverMap x)) = t₀) :
    pushDomain h Φ c d η ∈ 𝓝 x :=
  mem_of_superset ((isOpen_Ioo.preimage (hh.comp (Φ.continuous.comp coverMap.continuous))).mem_nhds
    (show h (Φ (coverMap x)) ∈ Ioo c' d' from hx ▸ ht₀)) fun y hy => hdom y ⟨hy.1.le, hy.2.le⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {c d t : ℝ} {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh t' : ℤ} {η : I}

namespace IsPushed

variable (hp : IsPushed h γ Θ c d t Φ b sh t' η) (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ)
include hp hoff

omit hoff in
theorem chainArc_mem_pushDomain (l : ℤ) (u : ℝ) :
    chainArc b sh t' l u ∈ pushDomain h Φ c d η :=
  hp.mem_pushDomain _ _ _

/-- **A run is the pushed projection of the chain**, along any path of the parameter. -/
theorem exists_chain (l : ℤ) : ∃ F : C(ℝ, LevelOff h γ t),
    (∀ u, ((F u : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (chainArc b sh t' l u)) ∧
    ∀ (k : ℕ) (τ : Path (0 : ℝ) k) (p : Path (hp.base l) (hp.base (l + k * sh))),
      (∀ s, p s = F (τ s)) → p.Homotopic (hp.run l k) := by
  let F : C(ℝ, LevelOff h γ t) := (hp.push hoff).comp
    ⟨fun u => ⟨chainArc b sh t' l u, hp.chainArc_mem_pushDomain l u⟩,
      (continuous_chainArc hp.glue l).subtype_mk _⟩
  have hF : ∀ u, ((F u : {y : M // h y = t}) : M) =
      pushProj h Θ t Φ η (chainArc b sh t' l u) := fun u => rfl
  have hint : ∀ (i : ℤ) (s : I), F ((i : ℝ) + s) = hp.push hoff
      ⟨shift (i * t') (b (l + i * sh) s), hp.mem_pushDomain _ _ _⟩ := fun i s =>
    congrArg (hp.push hoff) (Subtype.ext (chainArc_eq hp.glue l i s))
  have hrun : ∀ k : ℕ, ∃ τ : Path (0 : ℝ) k, ∀ s, hp.run l k s = F (τ s) := by
    intro k
    induction k with
    | zero =>
      refine ⟨(Path.refl 0).cast rfl (by simp), fun s => ?_⟩
      have h0 := hint 0 0
      rw [Int.cast_zero, Icc.coe_zero, add_zero] at h0
      simp only [run, Path.cast_coe, Path.refl_apply, h0, zero_mul, add_zero, hp.push_base hoff]
    | succ k ih =>
      obtain ⟨τ, hτ⟩ := ih
      let σk : Path (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        ⟨⟨fun s => (k : ℝ) + s, by fun_prop⟩, by simp, by simp⟩
      refine ⟨τ.trans σk, fun s => ?_⟩
      simp only [run, Path.cast_coe, Path.trans_apply]
      split_ifs with h1
      · exact hτ _
      · have h2 := hint k ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.2, not_le.1 h1]⟩
        rw [Int.cast_natCast] at h2
        refine Eq.trans (Subtype.ext (Subtype.ext ?_)) h2.symm
        exact (congrArg (levelProj h Θ t) (pushPoint_shift Φ η _ _)).symm
  refine ⟨F, hF, fun k τ p hpτ => ?_⟩
  obtain ⟨τ', hτ'⟩ := hrun k
  have he0 : hp.base l = F 0 := by rw [← p.source, hpτ, τ.source]
  have he1 : hp.base (l + k * sh) = F k := by rw [← p.target, hpτ, τ.target]
  have h := (Path.Homotopic.map (SimplyConnectedSpace.paths_homotopic τ τ') F).pathCast he0 he1
  rwa [show (τ.map F.continuous).cast he0 he1 = p from Path.ext (funext fun s => (hpτ s).symm),
    show (τ'.map F.continuous).cast he0 he1 = hp.run l k from
      Path.ext (funext fun s => (hτ' s).symm)] at h

/-- The beginning of an arc some periods further on. -/
theorem base_eq_of_shift {l l' i : ℤ} (hb : b l' 0 = shift i (b l 0)) : hp.base l = hp.base l' := by
  rw [← hp.push_base hoff i l, ← hp.push_base hoff 0 l']
  exact congrArg (hp.push hoff)
    (Subtype.ext (show shift i (b l 0) = shift 0 (b l' 0) by rw [shift_zero, hb]))

/-- **Cycles beside one face have conjugate runs.** The path `g` is the pushed projection of a
path `C` of the closure of the trace between the beginnings of the arcs `l` and `l'`. -/
theorem homotopic_conj_run [T2Space M] {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {n : ℕ} [NeZero n] {j : C(S, M)} {P : Finset S}
    {cc : ZMod n → C(I, S)} {U : Set M} {q : ℤ} (hs : IsGraphSide j P cc U Φ b sh q t')
    (hP : IsArcGraph P cc) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, cc l 0 = v) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc c d) (hjt : ∀ z, h (j z) = t₀)
    (hdom : ∀ x, h (Φ (coverMap x)) = t₀ → pushDomain h Φ c d η ∈ 𝓝 x)
    (hknot : ∀ z, j z ∈ range γ → z ∈ graph P cc) (hg : HasCircleMap j (graph P cc) Φ)
    (hfree : ∀ w, IsFreeGroup (FundamentalGroup (LevelOff h γ t) w)) {y : S} {f : Set S}
    (hfy : f = connectedComponentIn (graph P cc)ᶜ y) (hfo : IsOpen f) [NoncompactSpace ↥f]
    {N : ℕ} (hN : IsHomologyFinite ↥f N) (hχ : eulerCharacteristic ↥f = 0) {l l' z : ℤ}
    (hfl : IsAdjacentFace j Φ b l f) {k : ℕ} {jc : ℤ} (hk : (k : ℤ) * sh = n * jc)
    (hw : q * jc + t' * k ≠ 0) (C : Path (b l 0) (shift z (b l' 0)))
    (hC : ∀ s, C s ∈ sideTrace j Φ ∨ ∃ i m s', C s = shift i (b m s'))
    (g : Path (hp.base l) (hp.base l'))
    (hgC : ∀ s, ((g s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (C s))
    (e : hp.base l = hp.base (l + k * sh)) (e' : hp.base l' = hp.base (l' + k * sh)) :
    ((g.trans ((hp.run l' k).cast rfl e')).trans g.symm).Homotopic ((hp.run l k).cast rfl e) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  set i := q * jc + t' * k
  have hend : ∀ m : ℤ, chainArc b sh t' m k = shift i (b m 0) := fun m => by
    have h0 := chainArc_eq hp.glue m k 0
    rw [Int.cast_natCast, Icc.coe_zero, add_zero] at h0
    rw [h0, hk, mul_comm (n : ℤ), hs.period_mul, shift_shift]
    congr 2
    simp only [i]
    ring
  have hbeg : ∀ m : ℤ, chainArc b sh t' m 0 = b m 0 := fun m => by
    have h0 := chainArc_eq hp.glue m 0 0
    simpa [shift_zero] using h0
  let τ : Path (0 : ℝ) k := ⟨⟨fun s => (k : ℝ) * s, by fun_prop⟩, by simp, by simp⟩
  let Y : ∀ m : ℤ, Path (b m 0) (shift i (b m 0)) := fun m =>
    ⟨⟨fun s => chainArc b sh t' m (τ s), (continuous_chainArc hp.glue m).comp τ.continuous⟩,
      by simp [hbeg], by simp [hend]⟩
  have hY : ∀ m s, ∃ i' m' s', Y m s = shift i' (b m' s') := fun m s => ⟨_, _, _, rfl⟩
  have hgood : ∀ x ∈ range (Y l) ∪ range (Y l') ∪ range C, pushDomain h Φ c d η ∈ 𝓝 x ∧
      ∀ N ∈ 𝓝 x, ∃ W ⊆ N, W ∈ 𝓝 x ∧ IsPathConnected (W ∩ sideTrace j Φ) := by
    intro x hx
    have hx' : x ∈ sideTrace j Φ ∨ ∃ i m s', x = shift i (b m s') := by
      rcases hx with (⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩
      exacts [Or.inr (hY l s), Or.inr (hY l' s), hC s]
    refine ⟨hdom x ?_, fun N' hN' => hs.exists_isPathConnected_nhds hP hj hends hx' hN'⟩
    rcases hx' with ⟨-, w, hw'⟩ | ⟨i', m, s', rfl⟩
    · rw [← hw', hjt]
    · rw [coverMap_shift, hs.lift, hjt]
  obtain ⟨F, hF, hrun⟩ := hp.exists_chain hoff l
  obtain ⟨F', hF', hrun'⟩ := hp.exists_chain hoff l'
  have hp0 : ∀ (m : ℤ) (G : C(ℝ, LevelOff h γ t)) (_ : ∀ u, ((G u : {y : M // h y = t}) : M) =
      pushProj h Θ t Φ η (chainArc b sh t' m u)),
      G 0 = hp.base m ∧ G k = hp.base (m + k * sh) := fun m G hG => by
    have h0 := chainArc_eq hp.glue m k 0
    rw [Int.cast_natCast, Icc.coe_zero, add_zero] at h0
    constructor <;> refine Subtype.ext (Subtype.ext ?_) <;> rw [hG]
    · rw [hbeg]
      rfl
    · rw [h0]
      exact congrArg (levelProj h Θ t) (pushPoint_shift Φ η _ _)
  obtain ⟨h0, h1⟩ := hp0 l F hF
  obtain ⟨h0', h1'⟩ := hp0 l' F' hF'
  let α := (τ.map F.continuous).cast h0.symm h1.symm
  let β := (τ.map F'.continuous).cast h0'.symm h1'.symm
  have hconj := hp.homotopic_conj hoff hs hj hends (fun z => by rw [hjt]; exact ht₀) hknot hg hfree
    hfy hfo hN hχ hw (Y l) (Y l') C hgood (hfl 0) (α.cast rfl e) (β.cast rfl e') g
    (fun s => hF _) (fun s => hF' _) hgC
  have hα : α.Homotopic (hp.run l k) := hrun k τ α fun s => rfl
  have hβ : β.Homotopic (hp.run l' k) := hrun' k τ β fun s => rfl
  exact (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl g)
    (hβ.symm.pathCast rfl e')) (Path.Homotopic.refl g.symm)).trans
      (hconj.trans (hα.pathCast rfl e))

end IsPushed

end Manifold3.SeifertIsotopy

end
