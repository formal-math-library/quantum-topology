/-
Compactness for the members of a space of perturbations that are run through slowly.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCompact
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.RefinedNotions.SignedNaturality.SlowJoinings.SlowStructures

/-!
# Slow members of a space of perturbations

The members of a space of perturbations of a joining family `J` take their values in a compact set.
So one constant tames all of them, and one form tames them all near a generator.  Run through at
speeds that tend to zero, with parameters that tend to zero, they have a subsequence that converges
to one path of the family `J`, also after translations.

## Main definitions

* `RefinedNotions.SignedNaturality.slowMember`: a member that is run through slowly.
* `RefinedNotions.SignedNaturality.IsTamedWith`: structures that are tamed with a constant.

## Main results

* `RefinedNotions.SignedNaturality.isTamedCorner_member`,
  `RefinedNotions.SignedNaturality.exists_isTamedWith_member`: the taming.
* `RefinedNotions.SignedNaturality.exists_subseq_slowMember`: convergent subsequences.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis FloerAnalysis.Continuation HeegaardFloer
open Supplements.StructureJoinings

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {A : NearlySymmetricData D} {m : ℕ}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}

/-- The member of the parameters `q.1` at the speed `q.2.1` from the time `q.2.2`. -/
def slowMember (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (h : ℕ → ℝ × ℝ → ℝ) (q : (ℕ → Fin m → ℝ) × ℝ × ℝ) :
    ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x :=
  fun z => pointFamily (member J Y h q.1) (slowPoint q.2 z)

/-- A translate of a slow member is one. -/
theorem slowMember_translate (q : (ℕ → Fin m → ℝ) × ℝ × ℝ) (τ : ℝ) :
    (fun z : ℝ × ℝ => slowMember J Y h q (z.1, z.2 + τ)) =
      slowMember J Y h (q.1, q.2.1, q.2.1 * τ + q.2.2) := by
  funext z
  have e : slowPoint q.2 (z.1, z.2 + τ) = slowPoint (q.2.1, q.2.1 * τ + q.2.2) z :=
    Prod.ext rfl (by simp only [slowPoint]; ring)
  exact congrArg (pointFamily (member J Y h q.1)) e

/-- At speed zero and for the parameters zero it is a path of the family. -/
theorem slowMember_zero (r : ℝ) : slowMember J Y h (0, 0, r) = fun z => J r z.1 := by
  have hs : ∀ z, series h (0 : ℕ → Fin m → ℝ) z = 0 := fun z => by
    have : ∀ k, squashVec (0 : ℕ → Fin m → ℝ) k = 0 := fun k => funext fun j => by
      simp [squashVec, squash]
    simp [series, this]
  funext z x
  have e : slowPoint ((0 : ℝ), r) z = (z.1, r) := Prod.ext rfl (by simp [slowPoint])
  refine (congrFun (congrArg (pointFamily (member J Y h 0)) e) x).trans ?_
  exact perturbed_eq_self fun i => .inl (congrFun (hs (z.1, r)) i)

/-- The constant `C₁` bounds squares of the vectors at separated points by their area, where the
structures `F` carry the first vector to the second one. -/
def IsTamedWith (A : NearlySymmetricData D) (C₁ : ℝ)
    (F : ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) : Prop :=
  ∀ p : Fin D.d → D.Surface, Function.Injective p → ∀ v w : Fin D.d → ℂ,
    mkDeriv p w = F (SymmetricProductSpace.mk p) (mkDeriv p v) →
      0 ≤ ∑ k, A.metric.inner (p k) (Complex.I * v k) (w k) ∧
      ∑ k, (A.metric.inner (p k) (v k) (v k) + A.metric.inner (p k) (w k) (w k)) ≤
        C₁ * ∑ k, A.metric.inner (p k) (Complex.I * v k) (w k)

/-- The coefficients depend on the structure at the point only. -/
theorem chartCoeff_congr {φ : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d)
      (Fin D.d → ℂ)}
    {F F' : ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x} {z z' : ℝ × ℝ}
    (e : F z = F' z') (y : Fin D.d → ℂ) : chartCoeff φ F (z, y) = chartCoeff φ F' (z', y) := by
  simp only [chartCoeff, e]
  rfl

variable (H : IsPerturbation A J T Y δ h O)
include H

/-- The values of the members are those of a compact set of parameters and points. -/
theorem exists_member_eq (c : ℕ → Fin m → ℝ) {z : ℝ × ℝ} (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    ∃ b ∈ closedBall (0 : Fin m → ℝ) δ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T),
      pointFamily (member J Y h c) z = perturbed Y b.1 (J b.2.2 b.2.1) := by
  have hβ : series h c z ∈ closedBall (0 : Fin m → ℝ) δ :=
    mem_closedBall_zero_iff.2 (H.bumps.norm_series_le c z)
  have hT := H.time_pos
  rcases timeClamp_cases hT.le z.2 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨(series h c z, z), ⟨hβ, hz, h1⟩, rfl⟩
  · exact ⟨(series h c z, (z.1, T)), ⟨hβ, hz, by linarith, le_rfl⟩,
      congrArg (fun K : EndomorphismPath _ _ => perturbed Y (series h c z) (K z.1)) (H.eq_top _ h1)⟩
  · exact ⟨(series h c z, (z.1, -T)), ⟨hβ, hz, le_rfl, by linarith⟩,
      congrArg (fun K : EndomorphismPath _ _ => perturbed Y (series h c z) (K z.1)) (H.eq_bot _ h1)⟩

/-- **One form tames all members** near a generator. -/
theorem isTamedCorner_member {ι : Type*} (c : ι → ℕ → Fin m → ℝ) (x : D.Generator) :
    IsTamedCorner (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun i => pointFamily (member J Y h (c i))) x.1 := by
  set B := closedBall (0 : Fin m → ℝ) δ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T)
  have hB : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  let P : B → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun b _ => perturbed Y b.1.1 (J b.1.2.2 b.1.2.1)
  have hind : Topology.IsInducing
      (X := EndomorphismField 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (Y := EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      fun F _ => F := ⟨rfl⟩
  have hP : Continuous P := hind.continuous.comp (continuousOn_iff_continuous_domRestrict.1
    ((continuousOn_perturbed H).mono fun b hb =>
      ⟨closedBall_subset_ball (by linarith [H.delta_pos]) hb.1, hb.2.1, mem_univ _⟩))
  obtain ⟨φ, L₀, L₁, Ω, c', r, hxs, hx0, h₀, h₁, hΩ, hΩ₀, hΩ₁, hc, hr, hrT, htame⟩ :=
    A.isTamedCorner hP (fun b => H.isPath_perturbed b.2.1 b.2.2) x
  refine ⟨φ, L₀, L₁, Ω, c', r, hxs, hx0, h₀, h₁, hΩ, hΩ₀, hΩ₁, hc, hr, hrT,
    fun i z hz y hy v => ?_⟩
  obtain ⟨b, hb, e⟩ := exists_member_eq H (c i) (Ioo_subset_Icc_self hz.1)
  have := htame ⟨b, hb⟩ z hz y hy v
  simp only [chartCoeff, e] at this ⊢
  exact this

/-- **One constant tames all members.** -/
theorem exists_isTamedWith_member : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (c : ℕ → Fin m → ℝ) (z : ℝ × ℝ),
    z.1 ∈ Icc (0 : ℝ) 1 → IsTamedWith A C₁ (pointFamily (member J Y h c) z) := by
  have hsm := contMDiffOn_of_coefficients (P := (Fin m → ℝ) × (ℝ × ℝ))
    (U := ball 0 (2 * δ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))
    (J := fun b _ => perturbed Y b.1 (J b.2.2 b.2.1)) fun x₀ =>
      (H.contDiffOn_perturbed x₀).comp
        (f := fun a : ((Fin m → ℝ) × (ℝ × ℝ)) × (ℝ × (Fin D.d → ℂ)) => (a.1.1, (a.1.2, a.2.2)))
        (by fun_prop) fun a ha => ⟨ha.1.1, ha.1.2, ha.2.2⟩
  obtain ⟨C₁, hC₁, hC⟩ := exists_forall_sum_sq_le_taming_of_isCompact A.metric A.isOpen_nearDiagonal
    A.diagonal_subset A.metric_mul_I
    (K := closedBall (0 : Fin m → ℝ) δ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T))
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc))
    (J := fun b => perturbed Y b.1 (J b.2.2 b.2.1))
    (hsm.continuousOn.comp (f := fun a : ((Fin m → ℝ) × (ℝ × ℝ)) ×
        TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
          (a.1, ((0 : ℝ), a.2))) (by fun_prop) fun a ha =>
      ⟨⟨closedBall_subset_ball (by linarith [H.delta_pos]) ha.1.1, ha.1.2.1, mem_univ _⟩,
        ⟨le_rfl, zero_le_one⟩, mem_univ _⟩)
    (fun b hb x hx v => (H.isPath_perturbed hb.1 hb.2).2.1 0 ⟨le_rfl, zero_le_one⟩ x hx v)
    fun b hb => (H.isPath_perturbed hb.1 hb.2).2.2 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨C₁, hC₁, fun c z hz p hp v w hvw => ?_⟩
  obtain ⟨b, hb, e⟩ := exists_member_eq H c hz
  rw [e] at hvw
  exact hC b hb p hp v w hvw

/-- The coefficients of members converge with the parameters and the time. -/
theorem tendsto_chartCoeff_member_time {c : ℕ → ℕ → Fin m → ℝ} {c₀ : ℕ → Fin m → ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    (x : SymmetricProductSpace D.Surface D.d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : Fin D.d → ℂ}
    (hy : y ∈ (chartAt (Fin D.d → ℂ) x).target) :
    Tendsto (fun p : ℕ × (Fin D.d → ℂ) => chartCoeff (chartAt (Fin D.d → ℂ) x)
        (pointFamily (member J Y h (c p.1))) ((s, t p.1), p.2)) (atTop ×ˢ 𝓝 y)
      (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (pointFamily (member J Y h c₀)) ((s, t₀), y))) := by
  set φ := chartAt (Fin D.d → ℂ) x
  set G : (Fin m → ℝ) × ((ℝ × ℝ) × (Fin D.d → ℂ)) → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) :=
    fun b => chartCoeff φ (fun _ => perturbed Y b.1 (J b.2.1.2 b.2.1.1)) (0, b.2.2)
  have e : ∀ c t y, chartCoeff φ (pointFamily (member J Y h c)) ((s, t), y) =
      G (series h c (s, t), ((s, t), y)) := fun c t y =>
    chartCoeff_congr (F := pointFamily (member J Y h c)) (z := (s, t)) (z' := 0)
      (F' := fun _ => perturbed Y (series h c (s, t)) (J t s)) rfl y
  simp only [e]
  set B := ball (0 : Fin m → ℝ) (2 * δ) ×ˢ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ φ.target)
  have hG : ContinuousWithinAt G B (series h c₀ (s, t₀), ((s, t₀), y)) :=
    (H.contDiffOn_chartCoeff_perturbed (IsManifold.chart_mem_maximalAtlas x)).continuousOn _
      ⟨mem_ball_zero_iff.2 (H.norm_series_lt _ _), ⟨hs, mem_univ _⟩, hy⟩
  have ht' : Tendsto (fun p : ℕ × (Fin D.d → ℂ) => (s, t p.1)) (atTop ×ˢ 𝓝 y) (𝓝 (s, t₀)) :=
    tendsto_const_nhds.prodMk_nhds (ht.comp tendsto_fst)
  have hser : Tendsto (fun p : ℕ × (Fin D.d → ℂ) => series h (c p.1) (s, t p.1)) (atTop ×ˢ 𝓝 y)
      (𝓝 (series h c₀ (s, t₀))) :=
    (H.bumps.continuous_series.tendsto (c₀, (s, t₀))).comp
      ((hc.comp tendsto_fst).prodMk_nhds ht')
  have hf : Tendsto (fun p : ℕ × (Fin D.d → ℂ) => (series h (c p.1) (s, t p.1), ((s, t p.1), p.2)))
      (atTop ×ˢ 𝓝 y) (𝓝[B] (series h c₀ (s, t₀), ((s, t₀), y))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hser.prodMk_nhds (ht'.prodMk_nhds tendsto_snd), ?_⟩
    filter_upwards [tendsto_snd.eventually (φ.open_target.mem_nhds hy)] with p hp
    exact ⟨mem_ball_zero_iff.2 (H.norm_series_lt _ _), ⟨hs, mem_univ _⟩, hp⟩
  exact hG.tendsto.comp hf

/-- **Slow members with convergent parameters and speeds** have a convergent subsequence. -/
theorem exists_subseq_slowMember {q : ℕ → (ℕ → Fin m → ℝ) × ℝ × ℝ} {c₀ : ℕ → Fin m → ℝ} {ε₀ : ℝ}
    (hc : Tendsto (fun k => (q k).1) atTop (𝓝 c₀))
    (hε : Tendsto (fun k => (q k).2.1) atTop (𝓝 ε₀)) :
    ∃ (ψ : ℕ → ℕ) (ε r : ℝ), StrictMono ψ ∧ (ε = ε₀ ∨ ε = 0) ∧
      ∀ (x : SymmetricProductSpace D.Surface D.d), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ∀ y ∈ (chartAt (Fin D.d → ℂ) x).target,
          Tendsto (fun p : ℕ × (Fin D.d → ℂ) => chartCoeff (chartAt (Fin D.d → ℂ) x)
              (slowMember J Y h (q (ψ p.1))) (z, p.2)) (atTop ×ˢ 𝓝 y)
            (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (slowMember J Y h (c₀, ε, r)) (z, y))) := by
  obtain ⟨ρ, -, ψ, hψ, hρ⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => ((q k).2.2 : EReal)) fun _ => mem_univ _
  have hc' := hc.comp hψ.tendsto_atTop
  have hε' := hε.comp hψ.tendsto_atTop
  -- far times are those of the ends
  have hfar : ∀ τ : ℝ, (∀ z : ℝ × ℝ, ∀ᶠ k in atTop, ∀ c c', member J Y h c
      ((q (ψ k)).2.1 * z.2 + (q (ψ k)).2.2) = member J Y h c' τ) → ∃ (ψ : ℕ → ℕ) (ε r : ℝ),
      StrictMono ψ ∧ (ε = ε₀ ∨ ε = 0) ∧ ∀ (x : SymmetricProductSpace D.Surface D.d),
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt (Fin D.d → ℂ) x).target,
          Tendsto (fun p : ℕ × (Fin D.d → ℂ) => chartCoeff (chartAt (Fin D.d → ℂ) x)
              (slowMember J Y h (q (ψ p.1))) (z, p.2)) (atTop ×ˢ 𝓝 y)
            (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (slowMember J Y h (c₀, ε, r)) (z, y))) :=
    fun τ hτ => by
    refine ⟨ψ, 0, τ, hψ, .inr rfl, fun x z hz y hy => ?_⟩
    have key := tendsto_chartCoeff_member_time H (tendsto_const_nhds (x := c₀))
      (tendsto_const_nhds (x := τ)) x hz.1 hy
    have e : slowMember J Y h (c₀, 0, τ) z = pointFamily (member J Y h c₀) (z.1, τ) :=
      congrArg (pointFamily (member J Y h c₀)) (Prod.ext rfl (by simp [slowPoint]))
    rw [chartCoeff_congr e]
    refine key.congr' ?_
    filter_upwards [tendsto_fst.eventually (hτ z)] with p hp
    exact chartCoeff_congr (congrFun (hp _ c₀).symm z.1) _
  induction ρ using EReal.rec with
  | bot =>
    refine hfar (-T) fun z => ?_
    filter_upwards [EReal.tendsto_nhds_bot_iff_real.1 hρ (-T - (ε₀ * z.2 + 1)),
      (hε'.mul_const z.2).eventually (gt_mem_nhds (lt_add_one _))] with k hk hk' c c'
    have hk := EReal.coe_lt_coe_iff.1 hk
    have ht : (q (ψ k)).2.1 * z.2 + (q (ψ k)).2.2 ≤ -T := by
      simp only [Function.comp_apply] at hk'
      linarith
    rw [H.member_eq_self c fun h => h.1.not_ge ht, H.member_eq_self c' fun h => h.1.ne rfl,
      H.eq_bot _ ht]
  | top =>
    refine hfar T fun z => ?_
    filter_upwards [EReal.tendsto_nhds_top_iff_real.1 hρ (T - (ε₀ * z.2 - 1)),
      (hε'.mul_const z.2).eventually (lt_mem_nhds (sub_one_lt _))] with k hk hk' c c'
    have hk := EReal.coe_lt_coe_iff.1 hk
    have ht : T ≤ (q (ψ k)).2.1 * z.2 + (q (ψ k)).2.2 := by
      simp only [Function.comp_apply] at hk'
      linarith
    rw [H.member_eq_self c fun h => h.2.not_ge ht, H.member_eq_self c' fun h => h.2.ne rfl,
      H.eq_top _ ht]
  | coe r =>
    refine ⟨ψ, ε₀, r, hψ, .inl rfl, fun x z hz y hy => ?_⟩
    exact tendsto_chartCoeff_member_time H hc' (t := fun k => (q (ψ k)).2.1 * z.2 + (q (ψ k)).2.2)
      ((hε'.mul_const z.2).add (EReal.tendsto_coe.1 hρ)) x hz.1 hy

/-- **Translates of slow members** whose parameters lie in a compact set have a convergent
subsequence. -/
theorem exists_subseq_slowMember_translate {C : Set (ℕ → Fin m → ℝ)} (hC : IsCompact C)
    {q : ℕ → (ℕ → Fin m → ℝ) × ℝ × ℝ} (hq : ∀ k, (q k).1 ∈ C ∧ (q k).2.1 ∈ Icc (0 : ℝ) 1)
    (τ : ℕ → ℝ) :
    ∃ (ψ : ℕ → ℕ) (j : (ℕ → Fin m → ℝ) × ℝ × ℝ), StrictMono ψ ∧
      (j.1 ∈ C ∧ j.2.1 ∈ Icc (0 : ℝ) 1) ∧
      ∀ (x : SymmetricProductSpace D.Surface D.d), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ∀ y ∈ (chartAt (Fin D.d → ℂ) x).target,
          Tendsto (fun p : ℕ × (Fin D.d → ℂ) => chartCoeff (chartAt (Fin D.d → ℂ) x)
              (fun z => slowMember J Y h (q (ψ p.1)) (z.1, z.2 + τ (ψ p.1))) (z, p.2))
            (atTop ×ˢ 𝓝 y)
            (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (slowMember J Y h j) (z, y))) := by
  obtain ⟨⟨c₀, ε₀⟩, hmem, χ, hχ, hlim⟩ := (hC.prod isCompact_Icc).tendsto_subseq
    (x := fun k => ((q k).1, (q k).2.1)) hq
  obtain ⟨ψ, ε, r, hψ, hε, hlim'⟩ := exists_subseq_slowMember H
    (q := fun k => ((q (χ k)).1, (q (χ k)).2.1, (q (χ k)).2.1 * τ (χ k) + (q (χ k)).2.2))
    ((continuous_fst.tendsto (c₀, ε₀)).comp hlim) ((continuous_snd.tendsto (c₀, ε₀)).comp hlim)
  refine ⟨χ ∘ ψ, (c₀, ε, r), hχ.comp hψ, ⟨hmem.1, ?_⟩, fun x z hz y hy => ?_⟩
  · rcases hε with rfl | rfl
    exacts [hmem.2, ⟨le_rfl, zero_le_one⟩]
  · simpa only [Function.comp_apply, slowMember_translate] using hlim' x z hz y hy

end RefinedNotions.SignedNaturality
