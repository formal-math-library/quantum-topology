/-
Turning the bands of a family which moves in one fibre chart about their cores.
-/
import Canon.Lemmas.Skein.Fibred.Shear
import Canon.Lemmas.Skein.Fibred.LocalFamily

/-!
# Turning the bands of a family which moves in one fibre chart

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and `G u`,
`0 ≤ u ≤ 1`, a smooth family of band germs which moves only over a disc of the base chart of a
fibre chart and starts at a regular band germ.  This file turns the bands of the family about
their cores, without moving the cores at any time and keeping the two ends, until the germs at
finitely many given times are regular and the twist function has a simple zero at finitely many
given cusps of the shadows of the cores
(`Skein.Fibred.IsLocalFamily.exists_regular_junctions`).

The family is thickened (`Skein.Fibred.exists_thickening_family`) to a map `Φ (u, s, t, r)`,
and the new band at the time `u` is the slice `(s, t) ↦ Φ (u, s, t, θ₀ χ(u) lam(s) t)`, where
`χ` is a cut-off in time, equal to `1` at the given times and to `0` near the ends, and `lam` is
a function on the cores which is `1` wherever the family moves and `0` outside the disc of
radius `3` (`Skein.Fibred.IsLocalFamily.exists_slope_cutoff`): where `lam` is not `1` the family
is stationary, so that the twist function is the one of the regular germ at time `0`
(`Skein.Fibred.twistDet_eventuallyEq`).  Almost every slope `θ₀` makes the germs at the given
times regular (`Skein.Fibred.exists_null_forall_isRegularGerm`) and the zeros of the twist
function at the given cusps simple
(`Skein.Fibred.IsFibreChart.exists_null_forall_deriv_twistDet_ne_zero`).

## Main results

* `Skein.Fibred.IsLocalFamily.exists_slope_cutoff`: the cut-off of the slope.
* `Skein.Fibred.IsLocalFamily.exists_regular_junctions`: the bands of a family which moves in
  one fibre chart are turned until the germs at finitely many times are regular and the twist
  function has simple zeros at finitely many cusps.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-! ### Stationary germs -/

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Two band germs which agree as germs along the core near a parameter have the same twist
function near this parameter. -/
theorem twistDet_eventuallyEq {n : ℕ} {g g' : Fin n → ℝ × ℝ → M} {i : Fin n} {s : ℝ}
    (h : ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), g i (s', t) = g' i (s', t)) :
    twistDet p e g i =ᶠ[𝓝 s] twistDet p e g' i := by
  filter_upwards [h.eventually_nhds] with s' hs'
  have h1 : (fun s => e (p (g i (s, 0)))) =ᶠ[𝓝 s'] fun s => e (p (g' i (s, 0))) := by
    filter_upwards [hs'] with s'' hs''
    rw [hs''.self_of_nhds]
  have h2 : (fun t => e (p (g i (s', t)))) =ᶠ[𝓝 0] fun t => e (p (g' i (s', t))) := by
    filter_upwards [hs'.self_of_nhds] with t ht
    rw [ht]
  simp only [twistDet]
  rw [h1.deriv_eq, h2.deriv_eq]

/-! ### The cut-off of the slope -/

/-- **The cut-off of the slope of a family which moves in one fibre chart.**  For a smooth
family of band germs which moves only over the disc of radius `r < 3` of the base chart of a
fibre chart there are smooth functions `lam i` of period `1` on the cores with values in
`[0, 1]`, which vanish at the parameters whose core point at time `0` does not lie over the
disc of radius `3`, and which are `1` except at parameters near which the family is
stationary. -/
theorem IsLocalFamily.exists_slope_cutoff [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {r : ℝ} (hr : r < 3) {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G) :
    ∃ lam : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (lam i)) ∧ (∀ i s, lam i (s + 1) = lam i s) ∧
      (∀ i s, 0 ≤ lam i s) ∧ (∀ i s, lam i s ≤ 1) ∧
      (∀ i s, lam i s ≠ 0 → p (G 0 i (s, 0)) ∈ e.symm '' Metric.closedBall 0 3) ∧
      ∀ i s, lam i s ≠ 1 → ∀ᶠ s' in 𝓝 s, ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝 (0 : ℝ),
        G u i (s', t) = G 0 i (s', t) := by
  obtain ⟨hsm, hper, -, -, hint⟩ := hG.2 0 ⟨le_rfl, zero_le_one⟩
  have hι : ContDiff ℝ ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have hcsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => G 0 i (s, 0) := fun i =>
    (hsm i).comp hι.contMDiff
  have hcont : ∀ i, Continuous fun s : ℝ => p (G 0 i (s, 0)) := fun i =>
    hp.continuous_comp (hcsm i).continuous (hint i)
  set ρ : ℝ := max r 1 with hρ
  have hρ3 : ρ < 3 := max_lt hr (by norm_num)
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos (le_max_right r 1)
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨ρ, 3, hρ0, hρ3⟩
  refine ⟨fun i s => cutAlong p e f (fun s => G 0 i (s, 0)) s, fun i => ?_, fun i s => ?_,
    fun i s => ?_, fun i s => ?_, fun i s hs => ?_, fun i s hs => ?_⟩
  · have h1 := hψ.contDiff_cutAlong_smul hp (hcsm i) (hint i) (f := f) f.contDiff
      (x₀ := 0) (r := 3) (fun _ hx => f.zero_of_le_dist hx.le) (B := fun _ => (1 : ℝ))
      (fun _ _ => contDiffAt_const)
    have h2 : (fun s => cutAlong p e f (fun s => G 0 i (s, 0)) s) =
        fun s => cutAlong p e f (fun s => G 0 i (s, 0)) s • (1 : ℝ) := by
      funext s
      simp
    beta_reduce
    rw [h2]
    exact h1
  · exact cutAlong_congr (σ := fun s => G 0 i (s, 0)) (hper i s 0)
  · beta_reduce
    unfold cutAlong
    split_ifs
    · exact f.nonneg
    · exact le_rfl
  · beta_reduce
    unfold cutAlong
    split_ifs
    · exact f.le_one
    · exact zero_le_one
  · beta_reduce at hs
    obtain ⟨h1, h2⟩ := mem_source_of_cutAlong_ne_zero hs
    refine hψ.mem_symm_image_iff.2 ⟨h1, Metric.mem_closedBall.2 ?_⟩
    by_contra hcon
    exact h2 (f.zero_of_le_dist (not_le.1 hcon).le)
  · have hclosed : IsClosed {s' : ℝ | p (G 0 i (s', 0)) ∈ chartDisc e 0 ρ} :=
      (hψ.isClosed_chartDisc 0 ρ).preimage (hcont i)
    have hs' : s ∉ {s' : ℝ | p (G 0 i (s', 0)) ∈ chartDisc e 0 ρ} := by
      intro hmem
      obtain ⟨h1, h2⟩ := hψ.mem_chartDisc_iff.1 hmem
      apply hs
      beta_reduce
      rw [cutAlong_of_mem h1]
      exact f.one_of_mem_closedBall (Metric.mem_closedBall.2 h2)
    filter_upwards [hclosed.isOpen_compl.mem_nhds hs'] with s' hs''
    rcases hloc i s' with h1 | h1
    · exact h1
    · exfalso
      apply hs''
      have h2 := h1 0 ⟨le_rfl, zero_le_one⟩
      obtain ⟨h3, h4⟩ := hψ.mem_symm_image_iff.1 h2
      exact hψ.mem_chartDisc_iff.2 ⟨h3, (Metric.mem_closedBall.1 h4).trans (le_max_left r 1)⟩

/-! ### Turning the bands of a family at finitely many times -/

/-- **The bands of a family which moves in one fibre chart are turned about their cores.**  Let
a smooth family of band germs move only over the disc of radius `r < 3` of the base chart `e`
of a fibre chart and start at a regular band germ.  Given finitely many times in `(0, 1)` at
which the shadows of the cores are regular, and finitely many points of the cores at times in
`(0, 1)` where the shadow, read in `e`, has zero velocity and nonzero acceleration, there is a
smooth family of band germs with the same ends and the same cores at all times, moving only
over the disc of radius `3`, whose germs at the given times are regular and whose twist function
in `e` has a simple zero at the given points. -/
theorem IsLocalFamily.exists_regular_junctions [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {r : ℝ} (hr : r < 3) {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G) (h0 : IsRegularGerm o p (G 0))
    (S : Finset ℝ) (hS : ∀ τ ∈ S, τ ∈ Ioo (0 : ℝ) 1 ∧
      IsRegularOver o p (fun i s => G τ i (s, 0)) univ)
    (Q : Finset (ℝ × Fin n × ℝ)) (hQ : ∀ q ∈ Q, q.1 ∈ Ioo (0 : ℝ) 1 ∧
      p (G q.1 q.2.1 (q.2.2, 0)) ∈ e.source ∧
      deriv (fun s => e (p (G q.1 q.2.1 (s, 0)))) q.2.2 = 0 ∧
      iteratedDeriv 2 (fun s => e (p (G q.1 q.2.1 (s, 0)))) q.2.2 ≠ 0) :
    ∃ G' : ℝ → Fin n → ℝ × ℝ → M, IsGermFamily I G' ∧ IsLocalFamily p e 3 G' ∧
      G' 0 = G 0 ∧ G' 1 = G 1 ∧ (∀ u i s, G' u i (s, 0) = G u i (s, 0)) ∧
      (∀ τ ∈ S, IsRegularGerm o p (G' τ)) ∧
      ∀ q ∈ Q, deriv (twistDet p e (G' q.1) q.2.1) q.2.2 ≠ 0 := by
  classical
  obtain ⟨lam, hlamsm, hlamper, hlam0, hlam1, hlamdisc, hlamstat⟩ :=
    hloc.exists_slope_cutoff hp hψ hr hG
  obtain ⟨hGsm, hGband⟩ := hG
  -- the times
  obtain ⟨a₄, b₄, ha₄, hab₄, hb₄, hST, hQT⟩ : ∃ a₄ b₄ : ℝ, 0 < a₄ ∧ a₄ ≤ b₄ ∧ b₄ < 1 ∧
      (∀ τ ∈ S, τ ∈ Icc a₄ b₄) ∧ ∀ q ∈ Q, q.1 ∈ Icc a₄ b₄ := by
    set T : Finset ℝ := insert (1 / 2 : ℝ) (S ∪ Q.image Prod.fst) with hT
    have hTne : T.Nonempty := Finset.insert_nonempty _ _
    have hTmem : ∀ u ∈ T, u ∈ Ioo (0 : ℝ) 1 := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · constructor <;> norm_num
      · rcases Finset.mem_union.1 hu with hu | hu
        · exact (hS u hu).1
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
          exact (hQ q hq).1
    refine ⟨T.min' hTne, T.max' hTne, (hTmem _ (Finset.min'_mem T hTne)).1,
      Finset.min'_le_max' T hTne, (hTmem _ (Finset.max'_mem T hTne)).2, fun τ hτ => ?_,
      fun q hq => ?_⟩
    · have hmem : τ ∈ T := Finset.mem_insert_of_mem (Finset.mem_union_left _ hτ)
      exact ⟨Finset.min'_le T τ hmem, Finset.le_max' T τ hmem⟩
    · have hmem : q.1 ∈ T :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
      exact ⟨Finset.min'_le T _ hmem, Finset.le_max' T _ hmem⟩
  obtain ⟨a₁, a₂, a₃, ha₁, ha₁₂, ha₂₃, ha₃₄⟩ :
      ∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ :=
    ⟨a₄ / 4, a₄ / 2, 3 * a₄ / 4, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨b₁, b₂, b₃, hb₄₃, hb₃₂, hb₂₁, hb₁⟩ :
      ∃ b₁ b₂ b₃ : ℝ, b₄ < b₃ ∧ b₃ < b₂ ∧ b₂ < b₁ ∧ b₁ < 1 :=
    ⟨(b₄ + 3) / 4, (b₄ + 1) / 2, (3 * b₄ + 1) / 4, by linarith, by linarith, by linarith,
      by linarith⟩
  obtain ⟨μ, hμsm, hμ0, hμ1, hμone, hμl, hμr⟩ := exists_contDiff_cutoff ha₁₂ hb₂₁
  obtain ⟨χ, hχsm, hχ0, hχ1, hχone, hχl, hχr⟩ := exists_contDiff_cutoff ha₃₄ hb₄₃
  -- the family reparametrised so that all its members are band germs
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → ℝ, c = fun u => μ u * u + (1 - μ u) * (1 / 2) := ⟨_, rfl⟩
  have hcsm : ContDiff ℝ ∞ c := by
    rw [hcdef]
    exact (hμsm.mul contDiff_id).add ((contDiff_const.sub hμsm).mul contDiff_const)
  have hc01 : ∀ u, c u ∈ Icc (0 : ℝ) 1 := by
    intro u
    rw [hcdef]
    by_cases hu : 0 ≤ u ∧ u ≤ 1
    · constructor
      · have := mul_nonneg (hμ0 u) hu.1
        nlinarith [hμ0 u, hμ1 u]
      · nlinarith [hμ0 u, hμ1 u, mul_le_mul_of_nonneg_left hu.2 (hμ0 u)]
    · have hμu : μ u = 0 := by
        by_cases h1 : 0 ≤ u
        · exact hμr u (by linarith [not_le.1 (not_and.1 hu h1)])
        · exact hμl u (by linarith [not_le.1 h1])
      simp only [hμu]
      constructor <;> norm_num
  have hcid : ∀ u ∈ Icc a₂ b₂, c u = u := by
    intro u hu
    rw [hcdef]
    simp only [hμone u hu.1 hu.2]
    ring
  have hΓsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun x : ℝ × ℝ × ℝ => G (c x.1) i x.2 :=
    fun i => (hGsm i).comp ((hcsm.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have hΦex : ∀ i, ∃ (Φ : ℝ × ℝ × ℝ × ℝ → M) (δ : ℝ), 0 < δ ∧
      (∀ x : ℝ × ℝ × ℝ × ℝ, x.1 ∈ Icc a₂ b₂ → |x.2.2.1| < δ → |x.2.2.2| < δ →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞ Φ x) ∧
      (∀ u s t r, Φ (u, s + 1, t, r) = Φ (u, s, t, r)) ∧
      (∀ u ∈ Icc a₂ b₂, ∀ s t, |t| < δ → Φ (u, s, t, 0) = G u i (s, t)) ∧
      ∀ u ∈ Icc a₂ b₂, ∀ s e ψ, IsFibreChart o p e ψ → G u i (s, 0) ∈ range ψ →
        0 < tripleDet (fun x => fibreInv ψ (Φ (u, x))) (s, 0, 0) := by
    intro i
    obtain ⟨Φ, δ, hδ, h1, h2, h3, h4⟩ := exists_thickening_family hp (hΓsm i)
      (fun u s t => (hGband (c u) (hc01 u)).2.1 i s t)
      (fun u s => (hGband (c u) (hc01 u)).2.2.1 i s)
      (fun u s => (hGband (c u) (hc01 u)).2.2.2.2 i s) a₂ b₂
    refine ⟨Φ, δ, hδ, h1, h2, fun u hu s t ht => ?_, fun u hu s e' ψ' h' hs => ?_⟩
    · rw [h3 u hu s t ht]
      show G (c u) i (s, t) = G u i (s, t)
      rw [hcid u hu]
    · refine h4 u hu s e' ψ' h' ?_
      show G (c u) i (s, 0) ∈ range ψ'
      rw [hcid u hu]
      exact hs
  choose Φ δ hδ hΦsm hΦper hΦG hΦdet using hΦex
  choose τ hτsm hτlt hτid using fun i => Skein.exists_contDiff_retract_ball (P := ℝ) (hδ i)
  have hτlt' : ∀ i t, |τ i t| < δ i := fun i t => by
    have := hτlt i t
    rwa [Real.norm_eq_abs] at this
  have hτid' : ∀ i t, |t| ≤ δ i / 3 → τ i t = t := fun i t ht =>
    hτid i t (by rwa [Real.norm_eq_abs])
  have hτ0 : ∀ i, τ i 0 = 0 := fun i => hτid' i 0 (by
    rw [abs_zero]
    exact (div_pos (hδ i) (by norm_num)).le)
  have h0δ : ∀ i, |(0 : ℝ)| < δ i := fun i => by simpa using hδ i
  have hnear : ∀ i s, {q : ℝ × ℝ | |q.2| ≤ δ i / 3} ∈ 𝓝 ((s, 0) : ℝ × ℝ) := by
    intro i s
    have h1 : {q : ℝ × ℝ | |q.2| < δ i / 3} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (by simpa using div_pos (hδ i) (by norm_num : (0 : ℝ) < 3))
    exact mem_of_superset h1 fun q (hq : |q.2| < δ i / 3) => (le_of_lt hq : |q.2| ≤ δ i / 3)
  -- the thickenings at a fixed time
  have hΦc : ∀ i, ∀ u ∈ Icc a₂ b₂, ∀ s,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun x => Φ i (u, x)) (s, 0, 0) := fun i u hu s =>
    ContMDiffAt.comp (g := Φ i) (s, 0, 0) (hΦsm i (u, s, 0, 0) hu (h0δ i) (h0δ i))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hΦcore : ∀ i, ∀ u ∈ Icc a₂ b₂, ∀ s, Φ i (u, s, 0, 0) = G u i (s, 0) := fun i u hu s =>
    hΦG i u hu s 0 (h0δ i)
  have hGslice : ∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G u i) := fun u i =>
    (hGsm i).comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hSI : ∀ τ ∈ S, τ ∈ Icc a₂ b₂ := fun τ hτ =>
    ⟨by linarith [(hST τ hτ).1], by linarith [(hST τ hτ).2]⟩
  have hQI : ∀ q ∈ Q, q.1 ∈ Icc a₂ b₂ := fun q hq =>
    ⟨by linarith [(hQT q hq).1], by linarith [(hQT q hq).2]⟩
  have h01 : ∀ u ∈ Icc a₂ b₂, u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  -- the exceptional slopes
  have hJ : ∀ τ ∈ S, ∃ N : Set ℝ, MeasureTheory.volume N = 0 ∧ ∀ θ₀ ∉ N,
      ∀ g : Fin n → ℝ × ℝ → M, IsBandGerm I g →
      (∀ i s, g i =ᶠ[𝓝 (s, 0)] fun q => Φ i (τ, q.1, q.2, θ₀ * lam i q.1 * q.2)) →
      IsRegularGerm o p g := by
    intro τ hτ
    refine exists_null_forall_isRegularGerm hp (hGband τ (h01 τ (hSI τ hτ))) (hS τ hτ).2
      (Φ := fun i x => Φ i (τ, x)) hδ (fun i s => hΦc i τ (hSI τ hτ) s)
      (fun i s t ht => hΦG i τ (hSI τ hτ) s t ht)
      (fun i s e' ψ' h' hs => hΦdet i τ (hSI τ hτ) s e' ψ' h' hs) hlamsm hlam0
      (fun i s hl e' ψ' h' hsrc hz => ?_)
    have hst : ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), G τ i (s', t) = G 0 i (s', t) :=
      (hlamstat i s (by rw [hl]; norm_num)).mono fun s' hs' => hs' τ (h01 τ (hSI τ hτ))
    have hev : twistDet p e' (G τ) i =ᶠ[𝓝 s] twistDet p e' (G 0) i := twistDet_eventuallyEq hst
    have hcore : G τ i (s, 0) = G 0 i (s, 0) := hst.self_of_nhds.self_of_nhds
    rw [hev.deriv_eq]
    refine h0.2.2 e' ψ' h' i s ?_ ?_
    · rw [← hcore]
      exact hsrc
    · rw [← hev.self_of_nhds]
      exact hz
  have hK : ∀ q ∈ Q, ∃ N : Set ℝ, MeasureTheory.volume N = 0 ∧ ∀ θ₀ ∉ N,
      ∀ g : Fin n → ℝ × ℝ → M, (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g j)) →
      (∀ s, g q.2.1 =ᶠ[𝓝 (s, 0)]
        fun x => Φ q.2.1 (q.1, x.1, x.2, θ₀ * lam q.2.1 x.1 * x.2)) →
      deriv (twistDet p e g q.2.1) q.2.2 ≠ 0 := by
    intro q hq
    obtain ⟨hq1, hqsrc, hqvel, hqacc⟩ := hQ q hq
    have hqI := hQI q hq
    have hint : I.IsInteriorPoint (G q.1 q.2.1 (q.2.2, 0)) :=
      (hGband q.1 (h01 q.1 hqI)).2.2.2.2 q.2.1 q.2.2
    have hrange : G q.1 q.2.1 (q.2.2, 0) ∈ range ψ := hψ.mem_range _ hint hqsrc
    have hl1 : lam q.2.1 q.2.2 = 1 := by
      by_contra hne
      have hst := hlamstat q.2.1 q.2.2 hne
      have hev : (fun s => e (p (G q.1 q.2.1 (s, 0)))) =ᶠ[𝓝 q.2.2]
          fun s => e (p (G 0 q.2.1 (s, 0))) := by
        filter_upwards [hst] with s' hs'
        rw [(hs' q.1 (h01 q.1 hqI)).self_of_nhds]
      have hcore : G q.1 q.2.1 (q.2.2, 0) = G 0 q.2.1 (q.2.2, 0) :=
        (hst.self_of_nhds q.1 (h01 q.1 hqI)).self_of_nhds
      rw [hev.deriv_eq] at hqvel
      have hsrc0 : p (G 0 q.2.1 (q.2.2, 0)) ∈ e.source := by
        rw [← hcore]
        exact hqsrc
      exact h0.2.1.1 e ψ hψ q.2.1 q.2.2 (mem_univ _) hsrc0 hqvel
    obtain ⟨N, hN0, hN⟩ := hψ.exists_null_forall_deriv_twistDet_ne_zero (hGslice q.1 q.2.1)
      (Φ := fun x => Φ q.2.1 (q.1, x)) (hδ q.2.1) (fun s => hΦc q.2.1 q.1 hqI s)
      (fun s t ht => hΦG q.2.1 q.1 hqI s t ht) hrange
      (hΦdet q.2.1 q.1 hqI q.2.2 e ψ hψ hrange).ne' hqvel hqacc (hlamsm q.2.1)
      (hlam1 q.2.1) hl1
    exact ⟨N, hN0, fun θ₀ hθ₀ g hg hgs => hN θ₀ hθ₀ g q.2.1 hg hgs⟩
  choose! NS hNS0 hNS using hJ
  choose! NQ hNQ0 hNQ using hK
  have hNtot : MeasureTheory.volume ((⋃ τ ∈ (S : Set ℝ), NS τ) ∪ ⋃ q ∈ (Q : Set (ℝ × Fin n × ℝ)),
      NQ q) = 0 :=
    MeasureTheory.measure_union_null
      ((MeasureTheory.measure_biUnion_null_iff S.countable_toSet).2 fun τ hτ => hNS0 τ hτ)
      ((MeasureTheory.measure_biUnion_null_iff Q.countable_toSet).2 fun q hq => hNQ0 q hq)
  obtain ⟨θ₀, hθ₀, hθ₀N⟩ : ∃ θ₀ ∈ Icc (0 : ℝ) 1, θ₀ ∉ (⋃ τ ∈ (S : Set ℝ), NS τ) ∪
      ⋃ q ∈ (Q : Set (ℝ × Fin n × ℝ)), NQ q := by
    by_contra hcon
    push Not at hcon
    have h1 : MeasureTheory.volume (Icc (0 : ℝ) 1) ≤ 0 := by
      rw [← hNtot]
      exact MeasureTheory.measure_mono fun x hx => hcon x hx
    simp at h1
  have hθS : ∀ τ ∈ S, θ₀ ∉ NS τ := fun τ hτ hmem =>
    hθ₀N (Or.inl (mem_iUnion₂.2 ⟨τ, Finset.mem_coe.2 hτ, hmem⟩))
  have hθQ : ∀ q ∈ Q, θ₀ ∉ NQ q := fun q hq hmem =>
    hθ₀N (Or.inr (mem_iUnion₂.2 ⟨q, Finset.mem_coe.2 hq, hmem⟩))
  have hcoef : ∀ u i s, 0 ≤ θ₀ * χ u * lam i s ∧ θ₀ * χ u * lam i s ≤ 1 := fun u i s =>
    ⟨mul_nonneg (mul_nonneg hθ₀.1 (hχ0 u)) (hlam0 i s),
      mul_le_one₀ (mul_le_one₀ hθ₀.2 (hχ0 u) (hχ1 u)) (hlam0 i s) (hlam1 i s)⟩
  -- the family of band germs
  obtain ⟨G', hG'def⟩ : ∃ G' : ℝ → Fin n → ℝ × ℝ → M, G' = fun u i q =>
      if a₂ < u ∧ u < b₂ then Φ i (u, q.1, τ i q.2, θ₀ * χ u * lam i q.1 * τ i q.2)
      else G u i (q.1, (1 - μ u) * q.2 + μ u * τ i q.2) := ⟨_, rfl⟩
  have hF2 : ∀ u i q, a₂ < u → u < b₂ →
      G' u i q = Φ i (u, q.1, τ i q.2, θ₀ * χ u * lam i q.1 * τ i q.2) := by
    intro u i q h1 h2
    rw [hG'def]
    exact if_pos ⟨h1, h2⟩
  have hF1 : ∀ u i q, u < a₃ ∨ b₃ < u →
      G' u i q = G u i (q.1, (1 - μ u) * q.2 + μ u * τ i q.2) := by
    intro u i q hu
    by_cases h : a₂ < u ∧ u < b₂
    · have hχu : χ u = 0 := by
        rcases hu with hu | hu
        · exact hχl u hu.le
        · exact hχr u hu.le
      rw [hF2 u i q h.1 h.2, hχu, hμone u h.1.le h.2.le, mul_zero, zero_mul, zero_mul,
        hΦG i u ⟨h.1.le, h.2.le⟩ _ _ (hτlt' i _)]
      simp
    · rw [hG'def]
      exact if_neg h
  have hG'core : ∀ u i s, G' u i (s, 0) = G u i (s, 0) := by
    intro u i s
    by_cases h : a₂ < u ∧ u < b₂
    · rw [hF2 u i _ h.1 h.2]
      simp only [hτ0, mul_zero]
      exact hΦcore i u ⟨h.1.le, h.2.le⟩ s
    · rw [hG'def]
      simp only [if_neg h, hτ0, mul_zero, add_zero]
  have hG'sm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun x : ℝ × ℝ × ℝ => G' x.1 i x.2 := by
    intro i x
    by_cases hu : x.1 < a₃ ∨ b₃ < x.1
    · have hev : (fun x : ℝ × ℝ × ℝ => G' x.1 i x.2) =ᶠ[𝓝 x] fun x : ℝ × ℝ × ℝ =>
          G x.1 i (x.2.1, (1 - μ x.1) * x.2.2 + μ x.1 * τ i x.2.2) := by
        have hopen : IsOpen {y : ℝ × ℝ × ℝ | y.1 < a₃ ∨ b₃ < y.1} :=
          (isOpen_lt continuous_fst continuous_const).union
            (isOpen_lt continuous_const continuous_fst)
        filter_upwards [hopen.mem_nhds hu] with y hy
        exact hF1 y.1 i y.2 hy
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
          ((x.1, x.2.1, (1 - μ x.1) * x.2.2 + μ x.1 * τ i x.2.2) : ℝ × ℝ × ℝ) :=
        contDiff_fst.prodMk (contDiff_snd.fst.prodMk
          (((contDiff_const.sub (hμsm.comp contDiff_fst)).mul contDiff_snd.snd).add
            ((hμsm.comp contDiff_fst).mul ((hτsm i).comp contDiff_snd.snd))))
      exact ((hGsm i).comp h1.contMDiff).contMDiffAt
    · push Not at hu
      have hu' : a₂ < x.1 ∧ x.1 < b₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hev : (fun x : ℝ × ℝ × ℝ => G' x.1 i x.2) =ᶠ[𝓝 x] fun x : ℝ × ℝ × ℝ =>
          Φ i (x.1, x.2.1, τ i x.2.2, θ₀ * χ x.1 * lam i x.2.1 * τ i x.2.2) := by
        have hopen : IsOpen {y : ℝ × ℝ × ℝ | a₂ < y.1 ∧ y.1 < b₂} :=
          (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)
        filter_upwards [hopen.mem_nhds hu'] with y hy
        exact hF2 y.1 i y.2 hy.1 hy.2
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
          ((x.1, x.2.1, τ i x.2.2, θ₀ * χ x.1 * lam i x.2.1 * τ i x.2.2) : ℝ × ℝ × ℝ × ℝ) :=
        contDiff_fst.prodMk (contDiff_snd.fst.prodMk (((hτsm i).comp contDiff_snd.snd).prodMk
          (((contDiff_const.mul (hχsm.comp contDiff_fst)).mul
            ((hlamsm i).comp contDiff_snd.fst)).mul ((hτsm i).comp contDiff_snd.snd))))
      have h2 : |θ₀ * χ x.1 * lam i x.2.1 * τ i x.2.2| < δ i := by
        rw [abs_mul, abs_of_nonneg (hcoef x.1 i x.2.1).1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hcoef x.1 i x.2.1).2)
          (hτlt' i _)
      exact ContMDiffAt.comp (g := Φ i) x
        (hΦsm i _ ⟨hu'.1.le, hu'.2.le⟩ (hτlt' i _) h2) h1.contMDiff.contMDiffAt
  have hG'slice : ∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G' u i) := fun u i =>
    (hG'sm i).comp (contDiff_const.prodMk contDiff_id).contMDiff
  -- near the cores
  have hG'A : ∀ u i s, u < a₃ ∨ b₃ < u → G' u i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] G u i := by
    intro u i s hu
    filter_upwards [hnear i s] with q hq
    rw [hF1 u i q hu, hτid' i q.2 hq]
    congr 1
    ext
    · rfl
    · simp
      ring
  have hG'B : ∀ u i s, a₂ < u → u < b₂ → G' u i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)]
      fun q => Φ i (u, q.1, q.2, θ₀ * χ u * lam i q.1 * q.2) := by
    intro u i s h1 h2
    filter_upwards [hnear i s] with q hq
    rw [hF2 u i q h1 h2, hτid' i q.2 hq]
  have hG'band : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (G' u) := by
    intro u hu
    obtain ⟨-, hper, hinj, hsep, hint⟩ := hGband u hu
    refine ⟨hG'slice u, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
    · rw [hG'def]
      simp only
      rw [hper, hΦper, hlamper]
    · by_cases hu' : u < a₃ ∨ b₃ < u
      · rw [(hG'A u i s hu').mfderiv_eq]
        exact hinj i s
      · push Not at hu'
        have h1 : a₂ < u := by linarith [hu'.1]
        have h2 : u < b₂ := by linarith [hu'.2]
        have hI : u ∈ Icc a₂ b₂ := ⟨h1.le, h2.le⟩
        obtain ⟨eK, ψK, hK, hKsrc⟩ := hp (G u i (s, 0)) (hint i s)
        have hKr : G u i (s, 0) ∈ range ψK := hK.mem_range _ (hint i s) hKsrc
        exact hK.injective_mfderiv_of_shear (Φ := fun x => Φ i (u, x)) (hΦc i u hI s)
          (by rw [hΦcore i u hI s]; exact hKr) (hΦdet i u hI s eK ψK hK hKr).ne'
          (ϑ := fun s => θ₀ * χ u * lam i s)
          (((hlamsm i).differentiable (by simp)).differentiableAt.const_mul _)
          (hG'slice u i).contMDiffAt (hG'B u i s h1 h2)
    · rw [hG'core, hG'core] at h
      exact hsep i j s s' h
    · rw [hG'core]
      exact hint i s
  have hμ0' : ∀ u, u ≤ 0 ∨ 1 ≤ u → μ u = 0 := by
    intro u hu
    rcases hu with hu | hu
    · exact hμl u (by linarith)
    · exact hμr u (by linarith)
  have hends : ∀ u, u ≤ 0 ∨ 1 ≤ u → G' u = G u := by
    intro u hu
    funext i q
    have hu' : u < a₃ ∨ b₃ < u := by
      rcases hu with hu | hu
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [hF1 u i q hu', hμ0' u hu]
    simp
  refine ⟨G', ⟨hG'sm, hG'band⟩, ?_, hends 0 (Or.inl le_rfl), hends 1 (Or.inr le_rfl), hG'core,
    fun τ hτ => ?_, fun q hq => ?_⟩
  · -- the family moves only over the disc of radius `3`
    intro i s
    by_cases hl : lam i s = 0
    · left
      have hstat := (hlamstat i s (by rw [hl]; norm_num)).self_of_nhds
      have hnear' : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ δ i / 3 := by
        have h1 : {t : ℝ | |t| < δ i / 3} ∈ 𝓝 (0 : ℝ) :=
          (isOpen_lt continuous_abs continuous_const).mem_nhds
            (by simpa using div_pos (hδ i) (by norm_num : (0 : ℝ) < 3))
        exact mem_of_superset h1 fun t (ht : |t| < δ i / 3) => (le_of_lt ht : |t| ≤ δ i / 3)
      have hGG : ∀ u, ∀ᶠ t in 𝓝 (0 : ℝ), G' u i (s, t) = G u i (s, t) := by
        intro u
        filter_upwards [hnear'] with t ht
        by_cases h : a₂ < u ∧ u < b₂
        · rw [hF2 u i _ h.1 h.2]
          simp only [hl, mul_zero, zero_mul]
          rw [hτid' i t ht]
          exact hΦG i u ⟨h.1.le, h.2.le⟩ s t
            (lt_of_le_of_lt ht (by linarith [hδ i]))
        · rw [hG'def]
          simp only [if_neg h]
          rw [hτid' i t ht]
          congr 2
          ring
      intro u hu
      filter_upwards [hGG u, hGG 0, hstat u hu] with t h1 h2 h3
      rw [h1, h2, h3]
    · right
      intro u hu
      rw [hG'core]
      rcases hloc i s with h1 | h1
      · rw [(h1 u hu).self_of_nhds]
        exact hlamdisc i s hl
      · obtain ⟨h2, h3⟩ := hψ.mem_symm_image_iff.1 (h1 u hu)
        exact hψ.mem_symm_image_iff.2 ⟨h2, Metric.closedBall_subset_closedBall hr.le h3⟩
  · -- the germs at the given times are regular
    have hI := hSI τ hτ
    have hχτ : χ τ = 1 := hχone τ (hST τ hτ).1 (hST τ hτ).2
    refine hNS τ hτ θ₀ (hθS τ hτ) (G' τ) (hG'band τ (h01 τ hI)) fun i s => ?_
    have h1 := hG'B τ i s (by linarith [(hST τ hτ).1]) (by linarith [(hST τ hτ).2])
    rw [hχτ] at h1
    simpa only [mul_one] using h1
  · -- the twist function has a simple zero at the given points
    have hI := hQI q hq
    have hχq : χ q.1 = 1 := hχone q.1 (hQT q hq).1 (hQT q hq).2
    refine hNQ q hq θ₀ (hθQ q hq) (G' q.1) (hG'slice q.1) fun s => ?_
    have h1 := hG'B q.1 q.2.1 s (by linarith [(hQT q hq).1]) (by linarith [(hQT q hq).2])
    rw [hχq] at h1
    simpa only [mul_one] using h1

end Skein.Fibred
