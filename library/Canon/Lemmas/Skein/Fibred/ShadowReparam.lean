/-
Reparametrisation of a family of core systems which freezes the double points of the shadows.
-/
import Canon.Lemmas.Skein.Fibred.ShadowTrack
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Canon.Lemmas.Skein.Fibred.PeriodicPartition
import Canon.Lemmas.Skein.Fibred.ClosedPictureRegular

/-!
# Freezing the double points of the shadows of a family of core systems

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and `C u` a smooth
family of core systems of `M` whose shadows on `F` are regular at all times.  The double points
of the shadows move with the time (`Skein.Fibred.exists_crossing_continuation`).  This file
constructs, near a given time `u₀`, a smooth family of changes of parameter `ρ u i` of the cores
after which the double points are at the same parameters at all times near `u₀`: the parameter
of each double point of the time `u₀` is moved along the continuation of the double point, by a
bump function around it.

## Main results

* `Skein.Fibred.IsCoreSystem.comp_reparam`, `Skein.Fibred.IsRegularOver.comp_reparam`: core
  systems and regular shadows under changes of parameter.
* `Skein.Fibred.exists_node_bumps`: periodic bump functions around finitely many parameters.
* `Skein.Fibred.exists_reparam_freezing`: the changes of parameter which freeze the double
  points.
* `Skein.Fibred.exists_pos_forall_mem_source`: the reparametrised shadows over a disc of a chart
  stay in the chart for a while.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}

/-! ### Reparametrisation of core systems -/

omit [IsManifold I ∞ M] in
/-- A core system run through by changes of parameter with positive derivative which commute
with the shift by a period is a core system. -/
theorem IsCoreSystem.comp_reparam {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {ρ : Fin n → ℝ → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hper : ∀ i s, ρ i (s + 1) = ρ i s + 1)
    (hd : ∀ i s, 0 < deriv (ρ i) s) : IsCoreSystem I fun i s => c i (ρ i s) := by
  have hk : ∀ i s (k : ℤ), ρ i (s + k) = ρ i s + k := fun i s k => by
    rw [apply_add_intCast_of_apply_add_one (hper i) s k, mul_one]
  have hmono : ∀ i, StrictMono (ρ i) := fun i => strictMono_of_deriv_pos (hd i)
  refine ⟨fun i => (hc.1 i).comp (hρ i).contMDiff, fun i s => ?_, fun i s => ?_,
    fun i j s s' h => ?_, fun i s => hc.2.2.2.2 i _⟩
  · show c i (ρ i (s + 1)) = c i (ρ i s)
    rw [hper, hc.2.1]
  · have hρd : HasFDerivAt (ρ i) (fderiv ℝ (ρ i) s) s :=
      ((hρ i).differentiable (by simp) s).hasFDerivAt
    have hcomp : mfderiv 𝓘(ℝ, ℝ) I (c i ∘ ρ i) s =
        (mfderiv 𝓘(ℝ, ℝ) I (c i) (ρ i s)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ρ i) s) :=
      mfderiv_comp s ((hc.1 i).mdifferentiableAt (by simp))
        hρd.differentiableAt.mdifferentiableAt
    intro (a : ℝ) (b : ℝ) hab
    have hab' : mfderiv 𝓘(ℝ, ℝ) I (c i ∘ ρ i) s a = mfderiv 𝓘(ℝ, ℝ) I (c i ∘ ρ i) s b := hab
    rw [hcomp, mfderiv_eq_fderiv] at hab'
    have h1 : fderiv ℝ (ρ i) s a = fderiv ℝ (ρ i) s b := hc.2.2.1 i (ρ i s) hab'
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at h1
    exact smul_left_injective ℝ (hd i s).ne' h1
  · obtain ⟨rfl, k, hk'⟩ := hc.2.2.2.1 i j (ρ i s) (ρ j s') h
    exact ⟨rfl, k, (hmono i).injective (by rw [hk', hk])⟩

/-- The shadows of a core system stay regular when the cores are run through by changes of
parameter with positive derivative which commute with the shift by a period. -/
theorem IsRegularOver.comp_reparam {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c univ) {ρ : Fin n → ℝ → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hper : ∀ i s, ρ i (s + 1) = ρ i s + 1)
    (hd : ∀ i s, 0 < deriv (ρ i) s) : IsRegularOver o p (fun i s => c i (ρ i s)) univ := by
  have hk : ∀ i s (k : ℤ), ρ i (s + k) = ρ i s + k := fun i s k => by
    rw [apply_add_intCast_of_apply_add_one (hper i) s k, mul_one]
  have hmono : ∀ i, StrictMono (ρ i) := fun i => strictMono_of_deriv_pos (hd i)
  -- the velocity of a reparametrised shadow
  have hvel : ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, p (c i (ρ i s)) ∈ e.source →
      deriv (fun s => e (p (c i (ρ i s)))) s =
        deriv (ρ i) s • deriv (fun s => e (p (c i s))) (ρ i s) := by
    intro e ψ h i s hs
    have h1 : DifferentiableAt ℝ (fun s => e (p (c i s))) (ρ i s) :=
      (h.contDiffAt_comp (hc.1 i) (hc.2.2.2.2 i _) hs).differentiableAt (by simp)
    have h2 : HasDerivAt (ρ i) (deriv (ρ i) s) s :=
      ((hρ i).differentiable (by simp) s).hasDerivAt
    exact (h1.hasDerivAt.scomp s h2).deriv
  have hback : ∀ i j s s', (i = j ∧ ∃ k : ℤ, ρ j s' = ρ i s + k) → i = j ∧ ∃ k : ℤ, s' = s + k := by
    rintro i j s s' ⟨rfl, k, hk'⟩
    exact ⟨rfl, k, (hmono i).injective (by rw [hk', hk])⟩
  refine ⟨fun e ψ h i s _ hs => ?_, fun e ψ h i j s s' _ hs heq hne => ?_,
    fun i j k s s' s'' _ h1 h2 => ?_⟩
  · have hs' : p (c i (ρ i s)) ∈ e.source := hs
    show deriv (fun s => e (p (c i (ρ i s)))) s ≠ 0
    rw [hvel e ψ h i s hs']
    exact smul_ne_zero (hd i s).ne' (hreg.1 e ψ h i (ρ i s) (mem_univ _) hs')
  · have hs₁ : p (c i (ρ i s)) ∈ e.source := hs
    have heq' : p (c i (ρ i s)) = p (c j (ρ j s')) := heq
    have hs₂ : p (c j (ρ j s')) ∈ e.source := heq' ▸ hs₁
    show LinearIndependent ℝ ![deriv (fun s => e (p (c i (ρ i s)))) s,
      deriv (fun s => e (p (c j (ρ j s)))) s']
    rw [hvel e ψ h i s hs₁, hvel e ψ h j s' hs₂]
    have hli := hreg.2.1 e ψ h i j (ρ i s) (ρ j s') (mem_univ _) hs₁ heq'
      fun hsame => hne (hback i j s s' hsame)
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro a b hab
    have h3 := hli (a * deriv (ρ i) s) (b * deriv (ρ j) s') (by
      rw [mul_smul, mul_smul]
      exact hab)
    exact ⟨(mul_eq_zero.1 h3.1).resolve_right (hd i s).ne',
      (mul_eq_zero.1 h3.2).resolve_right (hd j s').ne'⟩
  · have h1' : p (c i (ρ i s)) = p (c j (ρ j s')) := h1
    have h2' : p (c j (ρ j s')) = p (c k (ρ k s'')) := h2
    rcases hreg.2.2 i j k (ρ i s) (ρ j s') (ρ k s'') (mem_univ _) h1' h2' with h | h | h
    · exact Or.inl (hback i j s s' h)
    · exact Or.inr (Or.inl (hback j k s' s'' h))
    · exact Or.inr (Or.inr (hback i k s s'' h))

variable {C : ℝ → Fin n → ℝ → M} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The translates by integers of a real number form a closed set. -/
theorem isClosed_setOf_exists_eq_add_intCast (a : ℝ) : IsClosed {s : ℝ | ∃ k : ℤ, s = a + k} := by
  have h : {s : ℝ | ∃ k : ℤ, s = a + k} = (fun s => s - a) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext s
    simp only [mem_ofPred_eq, mem_preimage, mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by ring⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
  rw [h]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

/-- **Bumps around the nodes of a strand.**  Let `W` be a finite set of parameter points with
parameters in `[0, 1)` of a core system `c`, and `B ⊆ B'` subsets of the base with `B'` open.  There
are smooth functions `μ i ν` of period one such that `μ i ν` is one at `ν`, vanishes at the
translates by integers of the other points of `W` on the curve `i`, and, if the shadow of `(i, ν)`
lies in `B`, vanishes at the parameters of the curve `i` whose shadow is outside `B'`. -/
theorem exists_node_bumps (hp : IsFibred o p) {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (W : Finset (Fin n × ℝ)) {B B' : Set F} (hB' : IsOpen B') (hBB' : B ⊆ B') :
    ∃ μ : Fin n → ℝ → ℝ → ℝ, (∀ i ν, ContDiff ℝ ∞ (μ i ν)) ∧
      (∀ i ν s, μ i ν (s + 1) = μ i ν s) ∧ (∀ i ν, μ i ν ν = 1) ∧
      (∀ i ν, ∀ w ∈ W, w.1 = i → (¬ ∃ k : ℤ, w.2 = ν + k) → ∀ k : ℤ, μ i ν (w.2 + k) = 0) ∧
      ∀ i ν s, μ i ν s ≠ 0 → p (c i ν) ∈ B → p (c i s) ∈ B' := by
  classical
  set Excl : Fin n → ℝ → Set ℝ := fun i ν =>
    ⋃ w ∈ W.filter (fun w => w.1 = i ∧ ¬ ∃ k : ℤ, w.2 = ν + k), {s | ∃ k : ℤ, s = w.2 + k}
    with hExcl
  have hExclClosed : ∀ i ν, IsClosed (Excl i ν) := fun i ν =>
    isClosed_biUnion_finset fun w _ => isClosed_setOf_exists_eq_add_intCast w.2
  have hExclmem : ∀ i ν s, s ∈ Excl i ν ↔ ∃ w ∈ W, (w.1 = i ∧ ¬ ∃ k : ℤ, w.2 = ν + k) ∧
      ∃ k : ℤ, s = w.2 + k := by
    intro i ν s
    simp only [hExcl, mem_iUnion, Finset.mem_filter, mem_ofPred_eq, exists_prop, and_assoc]
  set G : Fin n → ℝ → Set ℝ := fun i ν => (Excl i ν)ᶜ ∩ {s | p (c i ν) ∈ B → p (c i s) ∈ B'}
    with hG
  have hGopen : ∀ i ν, IsOpen (G i ν) := by
    intro i ν
    refine (hExclClosed i ν).isOpen_compl.inter ?_
    by_cases h : p (c i ν) ∈ B
    · have h1 : {s | p (c i ν) ∈ B → p (c i s) ∈ B'} = (fun s => p (c i s)) ⁻¹' B' := by
        ext s
        simp [h]
      rw [h1]
      exact hB'.preimage (hp.continuous_comp_core hc i)
    · have h1 : {s | p (c i ν) ∈ B → p (c i s) ∈ B'} = univ := by
        ext s
        simp [h]
      rw [h1]
      exact isOpen_univ
  have hGmem : ∀ i ν, ν ∈ G i ν := by
    intro i ν
    refine ⟨fun h => ?_, fun h => hBB' h⟩
    obtain ⟨w, -, ⟨-, hne⟩, k, hk⟩ := (hExclmem i ν ν).1 h
    exact hne ⟨-k, by rw [hk]; push_cast; ring⟩
  have hGper : ∀ i ν s, s + 1 ∈ G i ν ↔ s ∈ G i ν := by
    intro i ν s
    have h1 : s + 1 ∈ Excl i ν ↔ s ∈ Excl i ν := by
      rw [hExclmem, hExclmem]
      constructor
      · rintro ⟨w, hw, hw', k, hk⟩
        exact ⟨w, hw, hw', k - 1, by push_cast; linarith⟩
      · rintro ⟨w, hw, hw', k, hk⟩
        exact ⟨w, hw, hw', k + 1, by push_cast; linarith⟩
    simp only [hG, mem_inter_iff, mem_compl_iff, h1, mem_ofPred_eq, hc.2.1 i s]
  choose μ S hμsm hμper _ hμ1 _ _ hSG hμ0 using fun i ν =>
    exists_periodic_bump (hGopen i ν) (hGmem i ν) (hGper i ν)
  have hμG : ∀ i ν s, μ i ν s ≠ 0 → s ∈ G i ν := fun i ν s hs => by
    by_contra hcon
    exact hs (hμ0 i ν s fun h => hcon (hSG i ν h))
  refine ⟨μ, hμsm, hμper, fun i ν => (hμ1 i ν).self_of_nhds, fun i ν w hw hwi hne k => ?_,
    fun i ν s hs hB => (hμG i ν s hs).2 hB⟩
  by_contra hcon
  exact (hμG i ν _ hcon).1 ((hExclmem i ν _).2 ⟨w, hw, ⟨hwi, hne⟩, k, rfl⟩)

/-- **Reparametrisation which freezes the double points.**  Let the shadows of a smooth
family `C u` of core systems be regular at all times, and let the family move only over the
disc of radius `r` of the base chart of a fibre chart.  For every time `u₀` there are `δ > 0`
and a smooth family `ρ u i` of changes of parameter, the identity at the time `u₀`, commuting
with the shift by a period and with positive derivative at the times within `δ` of `u₀`, such
that at these times the curves `s ↦ C u i (ρ u i s)` have their double points at the same
parameters as at the time `u₀`; the parameters are changed only over the disc of radius `r + 1`;
and every double point stays in the domain of one fibre chart. -/
theorem exists_reparam_freezing [T2Space F] (hp : IsFibred o p) (hψ : IsFibreChart o p e ψ)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) (hreg : ∀ u, IsRegularOver o p (C u) univ) {r : ℝ}
    (hloc : ∀ i s, (∀ u, C u i s = C 0 i s) ∨
      ∀ u, p (C u i s) ∈ e.symm '' Metric.closedBall 0 r) (u₀ : ℝ) :
    ∃ δ > 0, ∃ ρ : ℝ → Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 i q.2) ∧
      (∀ i s, ρ u₀ i s = s) ∧
      (∀ u i s, ρ u i (s + 1) = ρ u i s + 1) ∧
      (∀ u, |u - u₀| < δ → ∀ i s, 0 < deriv (ρ u i) s) ∧
      (∀ u, |u - u₀| < δ → ∀ i j s t,
        p (C u i (ρ u i s)) = p (C u j (ρ u j t)) ↔ p (C u₀ i s) = p (C u₀ j t)) ∧
      (∀ u, |u - u₀| < δ → ∀ i s, ρ u i s ≠ s →
        p (C u₀ i s) ∈ e.symm '' Metric.closedBall 0 (r + 1)) ∧
      ∀ i j s t, IsDoublePoint p (C u₀) i j s t → ∃ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ ∧
        ∀ u, |u - u₀| < δ → p (C u i (ρ u i s)) ∈ e₁.source := by
  classical
  -- the continuation of the double points of the time `u₀`
  obtain ⟨δ₀, hδ₀, x, hxk, hx0, hxp, hxc, hxch⟩ :=
    exists_crossing_continuation hp hCsm hcore hreg u₀ one_pos
  -- the nodes: the parameter points of the double points, with parameter in `[0, 1)`
  have hZfin : {z : Fin n × Fin n × ℝ × ℝ | z.2.2.1 ∈ Ico (0 : ℝ) 1 ∧ z.2.2.2 ∈ Ico (0 : ℝ) 1 ∧
      IsDoublePoint p (C u₀) z.1 z.2.1 z.2.2.1 z.2.2.2}.Finite :=
    (finite_setOf_isDoublePoint hp (hcore u₀) (hreg u₀)).subset fun z hz =>
      ⟨Ico_subset_Icc_self hz.1, Ico_subset_Icc_self hz.2.1, hz.2.2⟩
  set W : Finset (Fin n × ℝ) := hZfin.toFinset.image fun z => (z.1, z.2.2.1) with hW
  have hWmem : ∀ w : Fin n × ℝ, w ∈ W ↔ w.2 ∈ Ico (0 : ℝ) 1 ∧
      ∃ j t, IsDoublePoint p (C u₀) w.1 j w.2 t := by
    intro w
    simp only [hW, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.1, z.2.1, z.2.2.2, hz.2.2⟩
    · rintro ⟨h1, j, t, hdp⟩
      have hdp' := hdp.fract (hcore u₀)
      rw [Int.fract_eq_self.2 h1] at hdp'
      exact ⟨(w.1, j, w.2, Int.fract t),
        ⟨h1, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hdp'⟩, rfl⟩
  have hnode : ∀ i j s t, IsDoublePoint p (C u₀) i j s t →
      ((i, Int.fract s) : Fin n × ℝ) ∈ W := fun i j s t hdp =>
    (hWmem _).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, j, Int.fract t,
      hdp.fract (hcore u₀)⟩
  -- bumps around the nodes
  have hBopen : IsOpen (e.symm '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r + 1)) :=
    hψ.isOpen_symm_image Metric.isOpen_ball
  have hBB : e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      e.symm '' Metric.ball 0 (r + 1) :=
    image_mono (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨μ, hμsm, hμper, hμ1, hμW, hμB⟩ := exists_node_bumps hp (hcore u₀) W hBopen hBB
  have hμk : ∀ i ν s (k : ℤ), μ i ν (s + k) = μ i ν s := fun i ν s k => by
    have hP : Function.Periodic (μ i ν) 1 := hμper i ν
    simpa using hP.int_mul k s
  -- a cut-off in the time
  let θ : ContDiffBump u₀ := ⟨δ₀ / 3, δ₀ / 2, by positivity, by linarith⟩
  have hθ1 : ∀ u, |u - u₀| ≤ δ₀ / 3 → θ u = 1 := fun u hu =>
    θ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hu)
  have hθ0 : ∀ u, δ₀ / 2 ≤ |u - u₀| → θ u = 0 := fun u hu =>
    θ.zero_of_le_dist (by rw [Real.dist_eq]; exact hu)
  -- the displacements of the nodes
  set d : Fin n × ℝ → ℝ → ℝ := fun w u => θ u * (x w.1 w.2 u - w.2) with hd
  have hdsm : ∀ w ∈ W, ContDiff ℝ ∞ (d w) := by
    intro w hw
    obtain ⟨-, j, t, hdp⟩ := (hWmem w).1 hw
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : |u - u₀| < δ₀
    · exact θ.contDiff.contDiffAt.mul ((hxp w.1 j w.2 t hdp u hu).2.2.1.sub contDiffAt_const)
    · have hev : d w =ᶠ[𝓝 u] fun _ => 0 := by
        have hopen : IsOpen {u' : ℝ | δ₀ / 2 < |u' - u₀|} :=
          isOpen_lt continuous_const (by fun_prop)
        have hmem : u ∈ {u' : ℝ | δ₀ / 2 < |u' - u₀|} := by
          show δ₀ / 2 < |u - u₀|
          linarith [not_lt.1 hu]
        filter_upwards [hopen.mem_nhds hmem] with u' hu'
        simp only [hd, hθ0 u' (le_of_lt hu'), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hd0 : ∀ w ∈ W, d w u₀ = 0 := by
    intro w hw
    obtain ⟨-, j, t, hdp⟩ := (hWmem w).1 hw
    simp only [hd, hx0 w.1 j w.2 t hdp, sub_self, mul_zero]
  -- the changes of parameter
  set ρ : ℝ → Fin n → ℝ → ℝ := fun u i s =>
    s + ∑ w ∈ W, if w.1 = i then μ w.1 w.2 s * d w u else 0 with hρ
  have hρsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 i q.2 := by
    intro i
    refine contDiff_snd.add (ContDiff.sum fun w hw => ?_)
    by_cases hwi : w.1 = i
    · simp only [if_pos hwi]
      exact ((hμsm _ _).comp contDiff_snd).mul ((hdsm w hw).comp contDiff_fst)
    · simp only [if_neg hwi]
      exact contDiff_const
  have hρ0 : ∀ i s, ρ u₀ i s = s := by
    intro i s
    simp only [hρ]
    rw [Finset.sum_eq_zero, add_zero]
    intro w hw
    split_ifs
    · rw [hd0 w hw, mul_zero]
    · rfl
  have hρper : ∀ u i s, ρ u i (s + 1) = ρ u i s + 1 := by
    intro u i s
    simp only [hρ, hμper]
    ring
  have hρk : ∀ u i s (k : ℤ), ρ u i (s + k) = ρ u i s + k := fun u i s k => by
    rw [apply_add_intCast_of_apply_add_one (hρper u i) s k, mul_one]
  -- the value of the changes of parameter at the nodes
  have hρnode : ∀ i j s t, IsDoublePoint p (C u₀) i j s t → ∀ u,
      ρ u i s = s + θ u * (x i s u - s) := by
    intro i j s t hdp u
    have hw₀ : ((i, Int.fract s) : Fin n × ℝ) ∈ W := hnode i j s t hdp
    have hs : Int.fract s + ⌊s⌋ = s := Int.fract_add_floor s
    simp only [hρ]
    rw [Finset.sum_eq_single_of_mem (i, Int.fract s) hw₀]
    · have h1 : μ i (Int.fract s) s = 1 := by
        have h2 := hμk i (Int.fract s) (Int.fract s) ⌊s⌋
        rw [hs, hμ1] at h2
        exact h2
      have h3 : x i (Int.fract s) u - Int.fract s = x i s u - s := by
        have h4 := hxk i (Int.fract s) u ⌊s⌋
        rw [hs] at h4
        rw [h4]
        linarith
      simp only [hd, if_true, h1, one_mul, h3]
    · intro w hw hne
      split_ifs with hwi
      · have hw2 : w.2 ∈ Ico (0 : ℝ) 1 := ((hWmem w).1 hw).1
        have hne' : ¬ ∃ k : ℤ, Int.fract s = w.2 + k := by
          rintro ⟨k, hk⟩
          have hk0 : (k : ℝ) = 0 := by
            have h5 := Int.fract_nonneg s
            have h6 := Int.fract_lt_one s
            have h7 : (-1 : ℝ) < k := by linarith [hw2.1, hw2.2]
            have h8 : (k : ℝ) < 1 := by linarith [hw2.1, hw2.2]
            have h9 : (-1 : ℤ) < k := by exact_mod_cast h7
            have h10 : k < 1 := by exact_mod_cast h8
            have : k = 0 := by omega
            simp [this]
          refine hne (Prod.ext hwi ?_)
          show w.2 = Int.fract s
          rw [hk, hk0, add_zero]
        have h11 := hμW w.1 w.2 (i, Int.fract s) hw₀ hwi.symm hne' ⌊s⌋
        have h12 : μ w.1 w.2 s = 0 := by
          rw [← hs]
          exact h11
        rw [h12, zero_mul]
      · rfl
  -- the derivative in the parameter is positive at the times near `u₀`
  have hderiv : ∀ u i s, deriv (ρ u i) s =
      fderiv ℝ (fun q : ℝ × ℝ => ρ q.1 i q.2) (u, s) (0, 1) := fun u i s =>
    deriv_eq_fderiv_apply_snd (f := fun q : ℝ × ℝ => ρ q.1 i q.2)
      ((hρsm i).differentiable (by simp) (u, s))
  have hDcont : ∀ i, Continuous fun q : ℝ × ℝ => deriv (ρ q.1 i) q.2 := by
    intro i
    have h1 : Continuous fun q : ℝ × ℝ =>
        fderiv ℝ (fun q : ℝ × ℝ => ρ q.1 i q.2) q ((0 : ℝ), (1 : ℝ)) :=
      ((hρsm i).continuous_fderiv (by simp)).clm_apply continuous_const
    have h2 : (fun q : ℝ × ℝ => deriv (ρ q.1 i) q.2) = fun q : ℝ × ℝ =>
        fderiv ℝ (fun q : ℝ × ℝ => ρ q.1 i q.2) q ((0 : ℝ), (1 : ℝ)) :=
      funext fun q => hderiv q.1 i q.2
    rw [h2]
    exact h1
  have hD0 : ∀ i s, deriv (ρ u₀ i) s = 1 := by
    intro i s
    have h1 : ρ u₀ i = id := funext (hρ0 i)
    rw [h1]
    exact deriv_id s
  have hDper : ∀ u i s, deriv (ρ u i) s = deriv (ρ u i) (Int.fract s) := by
    intro u i s
    have h1 : deriv (ρ u i) (Int.fract s + ⌊s⌋) =
        deriv (fun s' => ρ u i (s' + ⌊s⌋)) (Int.fract s) :=
      (deriv_comp_add_const (ρ u i) (⌊s⌋ : ℝ) (Int.fract s)).symm
    have h2 : (fun s' => ρ u i (s' + ⌊s⌋)) = fun s' => ρ u i s' + ⌊s⌋ :=
      funext fun s' => hρk u i s' ⌊s⌋
    conv_lhs => rw [← Int.fract_add_floor s]
    rw [h1, h2, deriv_add_const]
  have hpos : ∀ᶠ u in 𝓝 u₀, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (ρ u i) s := by
    rw [eventually_all]
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have h1 : ContinuousAt (fun q : ℝ × ℝ => deriv (ρ q.1 i) q.2) (u₀, s) :=
      (hDcont i).continuousAt
    have h2 : (0 : ℝ) < deriv (ρ u₀ i) s := by
      rw [hD0]
      exact one_pos
    exact (continuousAt_const (y := (0 : ℝ))).eventually_lt h1 h2
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  have hposu : ∀ u, |u - u₀| < min δ₁ (δ₀ / 3) → ∀ i s, 0 < deriv (ρ u i) s := by
    intro u hu i s
    rw [hDper]
    exact hball (by rw [Real.dist_eq]; exact hu.trans_le (min_le_left _ _)) i _
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hu0 : ∀ u, |u - u₀| < min δ₁ (δ₀ / 3) → |u - u₀| < δ₀ := fun u hu => by
    have := hu.trans_le (min_le_right _ _)
    linarith
  have hnodeu : ∀ u, |u - u₀| < min δ₁ (δ₀ / 3) → ∀ i j s t, IsDoublePoint p (C u₀) i j s t →
      ρ u i s = x i s u := by
    intro u hu i j s t hdp
    rw [hρnode i j s t hdp u, hθ1 u (hu.trans_le (min_le_right _ _)).le]
    ring
  refine ⟨min δ₁ (δ₀ / 3), lt_min hδ₁ (by positivity), ρ, hρsm, hρ0, hρper, hposu, ?_, ?_, ?_⟩
  · -- the double points are frozen
    intro u hu i j s t
    have hmono : ∀ i, StrictMono (ρ u i) := fun i => strictMono_of_deriv_pos (hposu u hu i)
    constructor
    · intro hst
      by_cases hsame : i = j ∧ ∃ k : ℤ, ρ u j t = ρ u i s + k
      · obtain ⟨rfl, k, hk⟩ := hsame
        have h1 : t = s + k := (hmono i).injective (by rw [hk, hρk])
        rw [h1, (hcore u₀).apply_add_intCast]
      · obtain ⟨s₀, t₀, hdp₀, e1, e2⟩ := hxc u (hu0 u hu) i j _ _ ⟨hst, hsame⟩
        have hs : s = s₀ := (hmono i).injective (by rw [e1, hnodeu u hu i j s₀ t₀ hdp₀])
        have ht : t = t₀ := (hmono j).injective (by rw [e2, hnodeu u hu j i t₀ s₀ hdp₀.symm])
        rw [hs, ht]
        exact hdp₀.1
    · intro hst
      by_cases hsame : i = j ∧ ∃ k : ℤ, t = s + k
      · obtain ⟨rfl, k, rfl⟩ := hsame
        rw [hρk, (hcore u).apply_add_intCast]
      · have hdp : IsDoublePoint p (C u₀) i j s t := ⟨hst, hsame⟩
        rw [hnodeu u hu i j s t hdp, hnodeu u hu j i t s hdp.symm]
        exact (hxp i j s t hdp u (hu0 u hu)).1
  · -- the parameters change only over the disc of radius `r + 1`
    intro u hu i s hne
    have hsum : ∑ w ∈ W, (if w.1 = i then μ w.1 w.2 s * d w u else 0) ≠ 0 := by
      intro h0
      apply hne
      simp only [hρ, h0, add_zero]
    obtain ⟨w, hw, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    by_cases hwi : w.1 = i
    swap
    · rw [if_neg hwi] at hwne
      exact absurd rfl hwne
    rw [if_pos hwi] at hwne
    have hμne : μ w.1 w.2 s ≠ 0 := left_ne_zero_of_mul hwne
    have hdne : d w u ≠ 0 := right_ne_zero_of_mul hwne
    have hxne : x w.1 w.2 u ≠ w.2 := fun h => hdne (by simp only [hd, h, sub_self, mul_zero])
    obtain ⟨-, j, t, hdp⟩ := (hWmem w).1 hw
    have hshne : p (C u w.1 w.2) ≠ p (C u j t) := fun h =>
      hxne ((hxp w.1 j w.2 t hdp u (hu0 u hu)).2.2.2 h)
    have hin : p (C u₀ w.1 w.2) ∈ e.symm '' Metric.closedBall 0 r := by
      rcases hloc w.1 w.2 with h1 | h1
      · rcases hloc j t with h2 | h2
        · refine absurd ?_ hshne
          rw [h1 u, h2 u, ← h1 u₀, ← h2 u₀]
          exact hdp.1
        · rw [hdp.1]
          exact h2 u₀
      · exact h1 u₀
    have h3 := hμB w.1 w.2 s hμne hin
    rw [hwi] at h3
    exact image_mono Metric.ball_subset_closedBall h3
  · -- every double point stays in one fibre chart
    intro i j s t hdp
    obtain ⟨e₁, ψ₁, h₁, hmem⟩ := hxch i j s t hdp
    refine ⟨e₁, ψ₁, h₁, fun u hu => ?_⟩
    rw [hnodeu u hu i j s t hdp]
    exact hmem u (hu0 u hu)

/-- The shadows of the reparametrised cores stay in the domain of the chart: if the changes of
parameter `ρ u i` are the identity at the time `u₀`, then at the times near `u₀` every parameter
whose shadow at the time `u₀` lies over a closed disc of the chart `e` has its reparametrised
shadow in the domain of `e`. -/
theorem exists_pos_forall_mem_source [T2Space F] (hp : IsFibred o p) (hψ : IsFibreChart o p e ψ)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) {ρ : ℝ → Fin n → ℝ → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 i q.2) {u₀ : ℝ} (hρ0 : ∀ i s, ρ u₀ i s = s)
    (hρper : ∀ u i s, ρ u i (s + 1) = ρ u i s + 1) (R : ℝ) :
    ∃ δ > 0, ∀ u, |u - u₀| < δ → ∀ i s, p (C u₀ i s) ∈ e.symm '' Metric.closedBall 0 R →
      p (C u i (ρ u i s)) ∈ e.source := by
  have hKclosed : IsClosed (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    (hψ.isCompact_symm_image (isCompact_closedBall 0 R)).isClosed
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      p (C u₀ i s) ∈ e.symm '' Metric.closedBall 0 R → p (C u i (ρ u i s)) ∈ e.source := by
    rw [eventually_all]
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s₁ _ => ?_
    have hcont : Continuous fun q : ℝ × ℝ => p (C q.1 i (ρ q.1 i q.2)) :=
      (continuous_shadow_family hp (hCsm i) fun u s => (hcore u).2.2.2.2 i s).comp
        (continuous_fst.prodMk (hρ i).continuous)
    by_cases hs : p (C u₀ i s₁) ∈ e.source
    · have h1 : p (C u₀ i (ρ u₀ i s₁)) ∈ e.source := by
        rw [hρ0]
        exact hs
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h1)]
        with q hq _
      exact hq
    · have h1 : p (C u₀ i s₁) ∉ e.symm '' Metric.closedBall 0 R := fun h =>
        hs (hψ.mem_symm_image_iff.1 h).1
      have hc2 : Continuous fun q : ℝ × ℝ => p (C u₀ i q.2) :=
        (hp.continuous_comp_core (hcore u₀) i).comp continuous_snd
      filter_upwards [hc2.continuousAt.preimage_mem_nhds (hKclosed.isOpen_compl.mem_nhds h1)]
        with q hq hq'
      exact absurd hq' hq
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun u hu i s hs => ?_⟩
  have hs' : p (C u₀ i (Int.fract s)) ∈ e.symm '' Metric.closedBall 0 R := by
    have h2 := (hcore u₀).apply_add_intCast i (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at h2
    rw [← h2]
    exact hs
  have h1 := hball (by rw [Real.dist_eq]; exact hu) i (Int.fract s)
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ hs'
  have hρk : ρ u i (Int.fract s + ⌊s⌋) = ρ u i (Int.fract s) + ⌊s⌋ := by
    rw [apply_add_intCast_of_apply_add_one (hρper u i), mul_one]
  rw [Int.fract_add_floor] at hρk
  rw [hρk, (hcore u).apply_add_intCast]
  exact h1

end Skein.Fibred
