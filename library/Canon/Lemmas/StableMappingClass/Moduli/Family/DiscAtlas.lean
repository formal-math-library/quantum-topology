/-
Atlases of discs near a fibre of a family of curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibredChart
import Canon.Lemmas.StableMappingClass.Moduli.Family.GlueSystem
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Disc atlases near a fibre

A disc atlas of a family `π` near the fibre over `b₀`, with given sections as possible poles, has
finitely many disc charts whose half discs cover the nearby fibres; each section is the centre of
exactly one disc and misses the others.  Its transition maps form a gluing system: a function with
at most simple poles at the sections is on each disc a holomorphic function divided by the factor
of the disc, which is the coordinate on the disc of a pole and one elsewhere.

## Main definitions

* `StableMappingClass.Moduli.DiscAtlas`, `DiscAtlas.system`

## Main results

* `StableMappingClass.Moduli.exists_discAtlas`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  {E : Type*} [TopologicalSpace E] [ChartedSpace V E]
  {σ : Type*}

/-- Disc charts covering the fibres near `b₀`, adapted to the sections `s`. -/
structure DiscAtlas (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace V E]
    (π : E → P) (s : σ → P → E) (b₀ : P) (ι : Type*) where
  /-- The charts. -/
  chart : ι → OpenPartialHomeomorph E (ℂ × P)
  /-- The section at the centre, if there is one. -/
  pole : ι → Option σ
  /-- How near to `b₀`. -/
  radius : ℝ
  radius_pos : 0 < radius
  snd_eq : ∀ α, ∀ y ∈ (chart α).source, (chart α y).2 = π y - b₀
  mdifferentiableOn : ∀ α, MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) (chart α) (chart α).source
  mdifferentiableOn_symm : ∀ α, MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) (chart α).symm
    (chart α).target
  target_subset : ∀ α, ball (0 : ℂ) 1 ×ˢ ball (0 : P) radius ⊆ (chart α).target
  pole_injective : ∀ α β j, pole α = some j → pole β = some j → α = β
  exists_pole : ∀ j, ∃ α, pole α = some j
  avoid : ∀ α j, pole α ≠ some j → ∀ b ∈ ball b₀ radius, s j b ∉ (chart α).source
  centre_mem : ∀ α j, pole α = some j → ∀ b ∈ ball b₀ radius,
    s j b ∈ (chart α).source ∧ chart α (s j b) = (0, b - b₀)
  cover : ∀ y, π y ∈ ball b₀ radius → ∃ α, y ∈ (chart α).source ∧
    (chart α y).1 ∈ ball (0 : ℂ) (1 / 2)

namespace DiscAtlas

variable {π : E → P} {s : σ → P → E} {b₀ : P} {ι : Type*} (A : DiscAtlas V π s b₀ ι)

/-- The factor of a disc: the coordinate at a pole, one elsewhere. -/
def factor (α : ι) (z : ℂ) : ℂ :=
  if (A.pole α).isSome then z else 1

theorem differentiable_factor (α : ι) : Differentiable ℂ (A.factor α) := by
  unfold factor
  split_ifs
  · exact differentiable_id
  · exact differentiable_const 1

/-- The points of a chart have their base near `b₀` where the chart has coordinates near zero. -/
theorem proj_symm {α : ι} {z : ℂ} {h : P} (hz : z ∈ ball (0 : ℂ) 1)
    (hh : h ∈ ball (0 : P) A.radius) :
    π ((A.chart α).symm (z, h)) = h + b₀ ∧ h + b₀ ∈ ball b₀ A.radius := by
  have ht := A.target_subset α (mk_mem_prod hz hh)
  have h2 := A.snd_eq α _ ((A.chart α).map_target ht)
  rw [(A.chart α).right_inv ht] at h2
  exact ⟨eq_add_of_sub_eq h2.symm, by simpa [dist_eq_norm] using hh⟩

/-- The factor of a disc vanishes only on the section at its centre. -/
theorem eq_section_of_factor_eq_zero {α : ι} {y : E} (hy : y ∈ (A.chart α).source)
    (hb : π y ∈ ball b₀ A.radius) (h : A.factor α (A.chart α y).1 = 0) :
    ∃ j, A.pole α = some j ∧ y = s j (π y) := by
  rcases hp : A.pole α with _ | j
  · simp [factor, hp] at h
  obtain ⟨hs, hc⟩ := A.centre_mem α j hp _ hb
  refine ⟨j, rfl, (A.chart α).injOn hy hs ?_⟩
  rw [hc]
  exact Prod.ext (by simpa [factor, hp] using h) (A.snd_eq α y hy)

/-- Off the sections the factor does not vanish. -/
theorem factor_ne_zero {α : ι} {y : E} (hy : y ∈ (A.chart α).source)
    (hb : π y ∈ ball b₀ A.radius) (hne : ∀ j, y ≠ s j (π y)) :
    A.factor α (A.chart α y).1 ≠ 0 := fun h =>
  let ⟨j, _, hj⟩ := A.eq_section_of_factor_eq_zero hy hb h
  hne j hj

/-- The transition domain of two discs. -/
def transDom (k : ι × ι) : Set (ℂ × P) :=
  (ball (0 : ℂ) 1 ×ˢ ball (0 : P) A.radius) ∩ (A.chart k.1).symm ⁻¹' (A.chart k.2).source

/-- The transition of two discs. -/
def transMap (k : ι × ι) (p : ℂ × P) : ℂ :=
  (A.chart k.2 ((A.chart k.1).symm p)).1

open Classical in
/-- The gluing system of an atlas. -/
def system : GlueSystem ι P where
  rel := ι × ι
  src := Prod.fst
  tgt := Prod.snd
  dom := A.transDom
  isOpen_dom k := (A.chart k.1).symm.continuousOn.mono (A.target_subset k.1)
    |>.isOpen_inter_preimage
    (isOpen_ball.prod isOpen_ball) (A.chart k.2).open_source
  map := A.transMap
  coef k p := if k.1 = k.2 then 1 else A.factor k.1 p.1 / A.factor k.2 (A.transMap k p)
  differentiableOn_map k := fun p hp => by
    have h := ((A.mdifferentiableOn k.2 _ hp.2).mdifferentiableAt
      ((A.chart k.2).open_source.mem_nhds hp.2)).comp p
      ((A.mdifferentiableOn_symm k.1 p (A.target_subset k.1 hp.1)).mdifferentiableAt
        ((A.chart k.1).open_target.mem_nhds (A.target_subset k.1 hp.1)))
    exact (mdifferentiableAt_iff_differentiableAt.1 h).fst.differentiableWithinAt
  differentiableOn_coef k := by
    intro p hp
    by_cases hk : k.1 = k.2
    · simp only [if_pos hk]
      exact differentiableWithinAt_const 1
    simp only [if_neg hk]
    have h1 : DifferentiableAt ℂ (fun q : ℂ × P => A.factor k.1 q.1) p :=
      ((A.differentiable_factor k.1) _).comp p differentiableAt_fst
    have hmap : DifferentiableAt ℂ (A.transMap k) p := by
      have h := ((A.mdifferentiableOn k.2 _ hp.2).mdifferentiableAt
        ((A.chart k.2).open_source.mem_nhds hp.2)).comp p
        ((A.mdifferentiableOn_symm k.1 p (A.target_subset k.1 hp.1)).mdifferentiableAt
          ((A.chart k.1).open_target.mem_nhds (A.target_subset k.1 hp.1)))
      exact (mdifferentiableAt_iff_differentiableAt.1 h).fst
    refine (h1.mul ((((A.differentiable_factor k.2) _).comp p hmap).inv
      ?_)).differentiableWithinAt.congr
      (fun q _ => div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
    intro h0
    obtain ⟨hπ, hb⟩ := A.proj_symm (α := k.1) hp.1.1 hp.1.2
    obtain ⟨j, hj, hy⟩ := A.eq_section_of_factor_eq_zero hp.2 (by rw [hπ]; exact hb) h0
    have hne : A.pole k.1 ≠ some j := fun h => hk (A.pole_injective _ _ _ h hj)
    exact A.avoid k.1 j hne _ (by rw [hπ]; exact hb)
      (hy ▸ (A.chart k.1).map_target (A.target_subset k.1 hp.1))
  cover α z hz := by
    have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz
    have h0 : (0 : P) ∈ ball (0 : P) A.radius := mem_ball_self A.radius_pos
    obtain ⟨hπ, hb⟩ := A.proj_symm (α := α) hz1 h0
    obtain ⟨β, hβ, hβ'⟩ := A.cover ((A.chart α).symm (z, 0)) (by rw [hπ]; exact hb)
    exact ⟨(α, β), rfl, ⟨⟨hz1, h0⟩, hβ⟩, hβ'⟩

end DiscAtlas

variable [IsManifold 𝓘(ℂ, V) ω E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ P] [T2Space E]

/-- **A submersion with compact fibres of dimension one has disc atlases**, with any finitely
many further points of the fibre off the sections as centres. -/
theorem exists_discAtlas [Finite σ] {π : E → P} {s : σ → P → E} {b₀ : P} {R : ℝ} (hR : 0 < R)
    (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hsurj : ∀ x, π x = b₀ → Function.Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π x))
    (hK : IsCompact (π ⁻¹' closedBall b₀ R))
    (hs : ∀ j, MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, V) (s j) (ball b₀ R) ∧
      ∀ b ∈ ball b₀ R, π (s j b) = b)
    (hsi : Function.Injective fun j => s j b₀)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1)
    (Q : Finset E) (hQ : ∀ x ∈ Q, π x = b₀ ∧ ∀ j, x ≠ s j b₀) :
    ∃ (t : Finset E) (A : DiscAtlas V π s b₀ (σ ⊕ ↥t)), (∀ j, A.pole (.inl j) = some j) ∧
      (∀ x, A.pole (.inr x) = none) ∧ A.radius ≤ R ∧ Q ⊆ t ∧
      ∀ x : ↥t, π (x : E) = b₀ ∧ (x : E) ∈ (A.chart (.inr x)).source ∧
        A.chart (.inr x) x = (0, 0) := by
  classical
  have := FiniteDimensional.proper ℂ P
  have hR2 : closedBall b₀ (R / 2) ⊆ ball b₀ R := closedBall_subset_ball (by linarith)
  have hb₀ : b₀ ∈ closedBall b₀ (R / 2) := mem_closedBall_self (by linarith)
  have hSc : ∀ j, IsClosed (s j '' closedBall b₀ (R / 2)) := fun j =>
    ((isCompact_closedBall b₀ (R / 2)).image_of_continuousOn
      ((hs j).1.continuousOn.mono hR2)).isClosed
  -- a point of the fibre on a section is its value at `b₀`
  have hval : ∀ j x, π x = b₀ → x ∈ s j '' closedBall b₀ (R / 2) → x = s j b₀ := by
    rintro j _ hx ⟨b, hb, rfl⟩
    rw [(hs j).2 b (hR2 hb)] at hx
    rw [hx]
  have hpole : ∀ j, ∃ Ψ : OpenPartialHomeomorph E (ℂ × P), s j b₀ ∈ Ψ.source ∧
      (∀ k, k ≠ j → Disjoint Ψ.source (s k '' closedBall b₀ (R / 2))) ∧
      (∀ y ∈ Ψ.source, (Ψ y).2 = π y - b₀ ∧ ((Ψ y).1 = 0 ↔ y = s j (π y))) ∧
      MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Ψ Ψ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Ψ.symm Ψ.target ∧
      ∃ δ > (0 : ℝ), ball (0 : ℂ) 1 ×ˢ ball (0 : P) δ ⊆ Ψ.target := by
    intro j
    set U := ⋂ k : {k // k ≠ j}, (s k.1 '' closedBall b₀ (R / 2))ᶜ
    have hU : IsOpen U := isOpen_iInter_of_finite fun k => (hSc k.1).isOpen_compl
    have hxU : s j b₀ ∈ U := mem_iInter.2 fun k h => k.2
      (hsi (hval k.1 _ ((hs j).2 b₀ (hR2 hb₀)) h).symm)
    obtain ⟨Ψ, h1, h2, h3, -, h5⟩ := exists_sectionDiscChart hU hπ.mdifferentiableOn isOpen_ball
      (hs j).1 (hs j).2 (hR2 hb₀) hxU (hsurj _ ((hs j).2 b₀ (hR2 hb₀))) hdim
    exact ⟨Ψ, h1, fun k hk => disjoint_left.2 fun y hy hyk => mem_iInter.1 (h2 hy) ⟨k, hk⟩ hyk,
      fun y hy => ⟨(h3 y hy).2.1, (h3 y hy).2.2⟩, h5⟩
  choose Ψp hp1 hp2 hp3 hp4 hp5 δp hδp hp6 using hpole
  have hfree : ∀ x : {x // π x = b₀ ∧ ∀ j, x ≠ s j b₀}, ∃ Ψ : OpenPartialHomeomorph E (ℂ × P),
      (x : E) ∈ Ψ.source ∧ (∀ k, Disjoint Ψ.source (s k '' closedBall b₀ (R / 2))) ∧
      Ψ x = (0, 0) ∧ (∀ y ∈ Ψ.source, (Ψ y).2 = π y - b₀) ∧
      MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Ψ Ψ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Ψ.symm Ψ.target ∧
      ∃ δ > (0 : ℝ), ball (0 : ℂ) 1 ×ˢ ball (0 : P) δ ⊆ Ψ.target := by
    rintro ⟨x, hx, hxne⟩
    set U := ⋂ k, (s k '' closedBall b₀ (R / 2))ᶜ
    have hU : IsOpen U := isOpen_iInter_of_finite fun k => (hSc k).isOpen_compl
    obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_discChart hU hπ.mdifferentiableOn
      (mem_iInter.2 fun k h => hxne k (hval k x hx h)) (hsurj x hx) hdim
    exact ⟨Ψ, h1, fun k => disjoint_left.2 fun y hy hyk => mem_iInter.1 (h2 hy) k hyk, h3,
      fun y hy => by rw [h4 y hy, hx], h5⟩
  choose Ψf hf1 hf2 hf3 hf4 hf5 hf6 δf hδf hf7 using hfree
  -- finitely many half discs cover the fibre
  let O : σ ⊕ {x // π x = b₀ ∧ ∀ j, x ≠ s j b₀} → Set E :=
    Sum.elim (fun j => (Ψp j).source ∩ Ψp j ⁻¹' (ball 0 (1 / 2) ×ˢ univ))
      fun x => (Ψf x).source ∩ Ψf x ⁻¹' (ball 0 (1 / 2) ×ˢ univ)
  have hO : ∀ α, IsOpen (O α) := by
    rintro (j | x) <;>
      exact (OpenPartialHomeomorph.continuousOn _).isOpen_inter_preimage
        (OpenPartialHomeomorph.open_source _) (isOpen_ball.prod isOpen_univ)
  have hfib : IsCompact (π ⁻¹' {b₀}) := hK.of_isClosed_subset
    (isClosed_singleton.preimage hπ.continuous)
    (preimage_mono (singleton_subset_iff.2 (mem_closedBall_self hR.le)))
  obtain ⟨u, hu⟩ := hfib.elim_finite_subcover O hO fun x hx => by
    by_cases h : ∃ j, x = s j b₀
    · obtain ⟨j, rfl⟩ := h
      refine mem_iUnion.2 ⟨.inl j, hp1 j, ?_, mem_univ _⟩
      rw [((hp3 j _ (hp1 j)).2).2 (by rw [(hs j).2 b₀ (hR2 hb₀)])]
      exact mem_ball_self (by norm_num)
    · push Not at h
      refine mem_iUnion.2 ⟨.inr ⟨x, hx, h⟩, hf1 _, ?_, mem_univ _⟩
      rw [hf3]
      exact mem_ball_self (by norm_num)
  let t : Finset E := (u.toRight.map (Function.Embedding.subtype _)) ∪ Q
  have ht : ∀ x ∈ t, π x = b₀ ∧ ∀ j, x ≠ s j b₀ := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 h
      exact y.2
    · exact hQ x h
  let chart : σ ⊕ ↥t → OpenPartialHomeomorph E (ℂ × P) :=
    Sum.elim Ψp fun x => Ψf ⟨x, ht x x.2⟩
  let Ot : σ ⊕ ↥t → Set E := fun α =>
    (chart α).source ∩ chart α ⁻¹' (ball 0 (1 / 2) ×ˢ univ)
  have hcov : π ⁻¹' {b₀} ⊆ ⋃ α, Ot α := fun x hx => by
    obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.1 (hu hx)
    rcases α with j | y
    · exact mem_iUnion.2 ⟨.inl j, hxα⟩
    · refine mem_iUnion.2 ⟨.inr ⟨y, Finset.mem_union_left _ (Finset.mem_map.2 ⟨y, ?_, rfl⟩)⟩, hxα⟩
      exact Finset.mem_toRight.2 hα
  -- nearby fibres are covered as well
  have hnear : ∀ᶠ b in 𝓝 b₀, ∀ y, π y = b → y ∈ ⋃ α, Ot α := by
    have hC : IsCompact (π ⁻¹' closedBall b₀ R \ ⋃ α, Ot α) := hK.diff
      (isOpen_iUnion fun α => (OpenPartialHomeomorph.continuousOn _).isOpen_inter_preimage
        (OpenPartialHomeomorph.open_source _) (isOpen_ball.prod isOpen_univ))
    have hb : b₀ ∉ π '' (π ⁻¹' closedBall b₀ R \ ⋃ α, Ot α) := fun ⟨x, hx, hxb⟩ =>
      hx.2 (hcov hxb)
    filter_upwards [(hC.image hπ.continuous).isClosed.isOpen_compl.mem_nhds hb,
      closedBall_mem_nhds b₀ hR] with b hb' hbR y hy
    by_contra hyU
    exact hb' ⟨y, ⟨by rw [mem_preimage, hy]; exact hbR, hyU⟩, hy⟩
  have hsec : ∀ᶠ b in 𝓝 b₀, ∀ j, s j b ∈ (Ψp j).source := eventually_all.2 fun j =>
    ((hs j).1.continuousOn.continuousAt (ball_mem_nhds b₀ hR)).preimage_mem_nhds
      ((Ψp j).open_source.mem_nhds (hp1 j))
  have hsmall : ∀ᶠ b in 𝓝 b₀, ∀ α : σ ⊕ ↥t,
      ‖b - b₀‖ < Sum.elim δp (fun x : ↥t => δf ⟨(x : E), ht x x.2⟩) α :=
        eventually_all.2 fun α => by
    have hc : Tendsto (fun b => ‖b - b₀‖) (𝓝 b₀) (𝓝 0) := by
      simpa using ((continuous_sub_right b₀).norm.tendsto b₀)
    rcases α with j | x
    exacts [hc (gt_mem_nhds (hδp j)), hc (gt_mem_nhds (hδf _))]
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1
    (hnear.and (hsec.and (hsmall.and (ball_mem_nhds b₀ (show (0 : ℝ) < R / 2 by linarith)))))
  have hball : ∀ b ∈ ball b₀ ε, b ∈ ball b₀ (R / 2) := fun b hb => (hεb b hb).2.2.2
  refine ⟨t, ⟨chart, Sum.elim some fun _ => none, min ε R, lt_min hε hR, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, fun j => rfl, fun x => rfl, min_le_right _ _, Finset.subset_union_right,
    fun x => ⟨(ht x x.2).1, hf1 _, hf3 _⟩⟩
  · rintro (j | x) y hy
    exacts [(hp3 j y hy).1, hf4 _ y hy]
  · rintro (j | x)
    exacts [hp4 j, hf5 _]
  · rintro (j | x)
    exacts [hp5 j, hf6 _]
  · rintro α ⟨z, h⟩ ⟨hz, hh⟩
    have hh' : h + b₀ ∈ ball b₀ ε :=
      ball_subset_ball (min_le_left _ _) (by simpa [dist_eq_norm] using hh)
    have hsm := (hεb _ hh').2.2.1 α
    rw [add_sub_cancel_right] at hsm
    rcases α with j | x
    exacts [hp6 j ⟨hz, mem_ball_zero_iff.2 hsm⟩, hf7 _ ⟨hz, mem_ball_zero_iff.2 hsm⟩]
  · rintro (j | x) (j' | x') k h h' <;> simp only [Sum.elim_inl, Sum.elim_inr] at h h'
    · rw [Option.some.inj h, Option.some.inj h']
    all_goals simp at h h'
  · exact fun j => ⟨.inl j, rfl⟩
  · intro α j hne b hb
    have hbR := ball_subset_closedBall (hball b (ball_subset_ball (min_le_left _ _) hb))
    rcases α with j' | x
    · exact disjoint_right.1 (hp2 j' j fun h => hne (by simp [h])) ⟨b, hbR, rfl⟩
    · exact disjoint_right.1 (hf2 _ j) ⟨b, hbR, rfl⟩
  · rintro (j' | x) j hj b hb <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Option.some.injEq, reduceCtorEq] at hj
    subst hj
    have hbε := ball_subset_ball (min_le_left _ _) hb
    have hmem := (hεb b hbε).2.1 j'
    have hπs := (hs j').2 b (hR2 (ball_subset_closedBall (hball b hbε)))
    refine ⟨hmem, Prod.ext (((hp3 j' _ hmem).2).2 (by rw [hπs])) ?_⟩
    exact ((hp3 j' _ hmem).1).trans (by rw [hπs])
  · intro y hy
    obtain ⟨α, hα⟩ := mem_iUnion.1 ((hεb _ (ball_subset_ball (min_le_left _ _) hy)).1 y rfl)
    exact ⟨α, hα.1, hα.2.1⟩

end StableMappingClass.Moduli
