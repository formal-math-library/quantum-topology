/-
The tangle of a ribbon diagram without coupons in which one ribbon dips into the bottom collar
has a dip in its bottom collar.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.LowDip
import Canon.Lemmas.RibbonGraph.TangleBridge.Family
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeColours
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# A dip of a ribbon diagram, read in its tangle

* `RibbonGraphB.Diagram.exists_flat_collar`: a diagram over a centred bottom has a collar in
  which the framing vectors of its ribbons are the first coordinate direction.
* `RibbonGraphB.Diagram.isLowDip_tangleVia`: let `E` be a diagram without coupons with a collar
  of width `c₀` in which its framing is flat, and let `F` be a diagram with the same graph that
  differs from `E` only along a window `[t₁, t₂]` of one ribbon `ρ`, where it runs along the
  rotated dip `FramedTangleB.dipCurve x₀ r ϱ c₀ σ`, parametrised through a function `X` of the
  parameter that is strictly monotone on the window. If neither `E` nor `F` has other points of
  the window below the height `dipHeight c₀ r (15 * r / 32)`, then the tangles of `F` have a dip
  in their bottom collar (`FramedTangleB.IsLowDip`), over the points of the bottom of the
  diagrams.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The points of the ribbons of a diagram in its bottom collar are the points of the vertical
ribbons over its bottom. -/
theorem IsCollar.mem_figure_iff_of_le {X : Diagram A B} {δ : ℝ} (h : X.IsCollar δ)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1.2.2 ≤ δ) :
    z ∈ X.figure.1 ↔ 0 ≤ z.1.2.2 ∧ z ∈ A.column := by
  have h1 := h.bot z hz one_pos
  rwa [relevel_eq_self z rfl rfl] at h1

/-- A diagram over a centred bottom has a collar in which the framing is flat: below the height
`δ` the ribbons are the vertical ribbons over the points of the bottom, and the framing vector
of every point of a ribbon there is the first coordinate direction. -/
theorem exists_flat_collar (E : Diagram A B) (hA : A.IsCentred) :
    ∃ δ, E.IsCollar δ ∧ ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ≤ δ →
      E.framing r t = (1, 0, 0) := by
  obtain ⟨η, hη, -, hzone⟩ := E.exists_vertical_zone
  obtain ⟨δ₁, hδ₁⟩ := E.exists_isCollar
  -- the parameters far from the free bases on the bottom face
  let far : Fin E.graph.ribbons → Set ℝ := fun r =>
    Icc (0 : ℝ) 1 ∩ ⋂ e : Bool, {s | E.graph.IsFree (r, e) →
      (E.strand r (level e)).2.2 = 0 → η ≤ |s - level e|}
  have hfar : ∀ r, IsCompact (far r) := by
    intro r
    refine isCompact_Icc.inter_right (isClosed_iInter fun e => ?_)
    by_cases h : E.graph.IsFree (r, e) ∧ (E.strand r (level e)).2.2 = 0
    · have : {s : ℝ | E.graph.IsFree (r, e) → (E.strand r (level e)).2.2 = 0 →
          η ≤ |s - level e|} = {s : ℝ | η ≤ |s - level e|} := by
        ext s
        exact ⟨fun hs => hs h.1 h.2, fun hs _ _ => hs⟩
      rw [this]
      exact isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    · have : {s : ℝ | E.graph.IsFree (r, e) → (E.strand r (level e)).2.2 = 0 →
          η ≤ |s - level e|} = univ := by
        ext s
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact fun h1 h2 => absurd ⟨h1, h2⟩ h
      rw [this]
      exact isClosed_univ
  have hK : IsCompact (⋃ r, E.strand r '' far r) :=
    isCompact_iUnion fun r => (hfar r).image (E.strand_contDiff r).continuous
  have hKpos : ∀ p ∈ ⋃ r, E.strand r '' far r, 0 < p.2.2 := by
    intro p hp
    obtain ⟨r, hr⟩ := mem_iUnion.1 hp
    obtain ⟨s, hs, rfl⟩ := hr
    by_cases hfree : ∀ e, E.graph.IsFree (r, e) → s ≠ level e
    · exact (E.strand_mem_openCube r s hs.1 hfree).2.1
    · push Not at hfree
      obtain ⟨e, he, rfl⟩ := hfree
      have h0 : 0 ≤ (E.strand r (level e)).2.2 :=
        (E.mem_openSquare_and_mem_Icc_of_mem_support (E.strand_mem_support r hs.1)).2.1
      refine lt_of_le_of_ne h0 fun hh => ?_
      have := mem_iInter.1 hs.2 e he hh.symm
      rw [sub_self, abs_zero] at this
      linarith
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := exists_pos_lt_of_isCompact hK continuous_snd.snd hKpos
  refine ⟨min δ₁ δ₀, hδ₁.mono (lt_min hδ₁.pos hδ₀) (min_le_left _ _), fun r t ht hle => ?_⟩
  have hnotfar : t ∉ far r := fun hf =>
    absurd (hδ₀' _ (mem_iUnion.2 ⟨r, mem_image_of_mem _ hf⟩))
      (not_lt.2 (hle.trans (min_le_right _ _)))
  have hex : ∃ e, E.graph.IsFree (r, e) ∧ (E.strand r (level e)).2.2 = 0 ∧
      |t - level e| < η := by
    by_contra hcon
    push Not at hcon
    exact hnotfar ⟨ht, mem_iInter.2 fun e h1 h2 => hcon e h1 h2⟩
  obtain ⟨e, hfree, hhe, hte⟩ := hex
  obtain ⟨top, a, ha, -, -, hend, hzn⟩ := hzone (r, e) hfree
  have htop : top = false := by
    have h1 : level top = 0 := by
      rw [← hhe]
      exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hend).symm
    cases top
    · rfl
    · simp [level] at h1
  subst htop
  obtain ⟨-, -, h3⟩ := hzn t ht hte
  rw [h3, (hA a ha).2]

open TangleB FramedTangleB in
/-- **A dip of a ribbon diagram is a dip of its tangles.** Let `E` be a diagram with a collar of
width `c₀` in which its framing is flat, over a centred bottom every point of which lies within
`r / 16` of the position `x₀` or farther than `r` from it. Let `F` be a diagram without coupons
with the graph of `E`, the ribbons `γ` and the framings `ν`, which agrees with `E` near every
parameter outside the part `|X t - x₀| ≤ r` of the window `[t₁, t₂]` of the ribbon `ρ`; here `X`
is strictly monotone on the window, in the direction of the sign `e`, and crosses the interval
`[x₀ - r, x₀ + r]` there. Suppose that over `|X t - x₀| ≤ 3 * r / 4` the ribbon `ρ` of `F` is
the rotated dip `dipCurve x₀ r ϱ c₀ σ`, at the position `X t`, with the framing `(1, 0, 0)`,
and that the rest of this part of the window lies above the height `dipHeight c₀ r (15 * r / 32)`
in both diagrams. Then every tangle of `F` has a dip in its bottom collar: below that height it
consists of the vertical strands over the points of the bottom and of the dip, which is run in
the direction of the sign `outward (!E.graph.dir ρ) * e`, since a tangle runs the ribbons
against their directions. -/
theorem isLowDip_tangleVia {E F : Diagram A B} (h0 : F.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) {γ ν : Fin E.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hF : F.HasStrands E.graph γ ν) {c₀ : ℝ} (hcol : E.IsCollar c₀)
    (hflat : ∀ r', ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r' t).2.2 ≤ c₀ → E.framing r' t = (1, 0, 0))
    (ρ : Fin E.graph.ribbons) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1)
    {X : ℝ → ℝ} {x₀ r ϱ e σ : ℝ} (hr : 0 < r) (hϱ : 0 < ϱ) (he : e = 1 ∨ e = -1)
    (hσ : σ = 1 ∨ σ = -1) (hX' : ∀ t ∈ Icc t₁ t₂, 0 < e * deriv X t)
    (hX₁ : r ≤ e * (x₀ - X t₁)) (hX₂ : r ≤ e * (X t₂ - x₀))
    (hdip : ∀ t ∈ Icc t₁ t₂, |X t - x₀| ≤ 3 * r / 4 →
      γ ρ t = ofBox (dipCurve x₀ r ϱ c₀ σ (X t)) ∧ ν ρ t = (1, 0, 0))
    (hhigh : ∀ t ∈ Icc t₁ t₂, 3 * r / 4 ≤ |X t - x₀| → |X t - x₀| ≤ r →
      dipHeight c₀ r (15 * r / 32) < (γ ρ t).2.2)
    (hoff : ∀ r' t', t' ∈ Icc (0 : ℝ) 1 → ¬(r' = ρ ∧ t' ∈ Icc t₁ t₂ ∧ |X t' - x₀| ≤ r) →
      γ r' =ᶠ[𝓝 t'] E.strand r' ∧ ν r' =ᶠ[𝓝 t'] E.framing r')
    (hE : ∀ t ∈ Icc t₁ t₂, |X t - x₀| ≤ r →
      dipHeight c₀ r (15 * r / 32) < (E.strand ρ t).2.2)
    (hpts : ∀ a ∈ A.pts, |a.1.2 - x₀| ≤ r / 16 ∨ r < |a.1.2 - x₀|)
    {n k : ℕ} (ea : Fin n ≃ {r : Fin F.graph.ribbons // F.graph.annular r = false})
    (ec : Fin k ≃ {r : Fin F.graph.ribbons // F.graph.annular r = true}) :
    (F.tangleVia h0 hA hB ea ec).IsLowDip
      ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (q.1 < x₀ - r))
      ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q =>
        decide (|q.1 - x₀| ≤ r / 16))
      ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (x₀ + r < q.1))
      x₀ r ϱ c₀ (outward (!E.graph.dir ρ) * e) σ := by
  have hc₀ := hcol.pos
  have hc₀' := hcol.lt
  have hHc : dipHeight c₀ r (15 * r / 32) < c₀ := by
    have h1 := dipHeight_le hc₀ hr (15 * r / 32)
    rw [abs_of_pos (by positivity)] at h1
    have h2 : c₀ / (2 * r) * (15 * r / 32) = 15 * c₀ / 64 := by
      field_simp
      ring
    linarith
  have hee : e * e = 1 := by
    rcases he with rfl | rfl <;> norm_num
  have hsub : Icc t₁ t₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht₁ ht₂
  -- `X` is differentiable on the window
  have hXd : ∀ t ∈ Icc t₁ t₂, DifferentiableAt ℝ X t := by
    intro t ht
    by_contra h
    have := hX' t ht
    rw [deriv_zero_of_not_differentiableAt h, mul_zero] at this
    exact lt_irrefl _ this
  -- near a parameter of the inner part of the window the ribbon `ρ` of `F` is the dip
  have hev : ∀ t ∈ Icc t₁ t₂, |X t - x₀| < 3 * r / 4 →
      γ ρ =ᶠ[𝓝 t] fun t => ofBox (dipCurve x₀ r ϱ c₀ σ (X t)) := by
    intro t ht hx
    have h1 : t ≠ t₁ := by
      rintro rfl
      rcases he with rfl | rfl <;> rw [abs_lt] at hx <;> linarith [hx.1, hx.2]
    have h2 : t ≠ t₂ := by
      rintro rfl
      rcases he with rfl | rfl <;> rw [abs_lt] at hx <;> linarith [hx.1, hx.2]
    have hc : ContinuousAt (fun t' => |X t' - x₀|) t :=
      ((hXd t ht).continuousAt.sub continuousAt_const).abs
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm h1)) (lt_of_le_of_ne ht.2 h2),
      hc.eventually_lt continuousAt_const hx] with t' h3 h4
    exact (hdip t' (Ioo_subset_Icc_self h3) h4.le).1
  -- the velocity of the ribbon `ρ` of `F` there
  have hderiv : ∀ t ∈ Icc t₁ t₂, |X t - x₀| < 3 * r / 4 →
      deriv (γ ρ) t = deriv X t • ofBoxL (deriv (dipCurve x₀ r ϱ c₀ σ) (X t)) := by
    intro t ht hx
    rw [(hev t ht hx).deriv_eq]
    have hdc : HasDerivAt (dipCurve x₀ r ϱ c₀ σ) (deriv (dipCurve x₀ r ϱ c₀ σ) (X t)) (X t) :=
      ((contDiff_dipCurve hr).differentiable (by simp) _).hasDerivAt
    have h1 := (hasFDerivAt_ofBox _).comp_hasDerivAt t (hdc.scomp t (hXd t ht).hasDerivAt)
    rw [map_smul] at h1
    exact h1.deriv
  -- the low points of the ribbons of `F`
  have hlow : ∀ r' t, t ∈ Icc (0 : ℝ) 1 → (γ r' t).2.2 ≤ dipHeight c₀ r (15 * r / 32) →
      (r' = ρ ∧ t ∈ Icc t₁ t₂ ∧ |X t - (x₀ - r / 4)| ≤ 15 * r / 32 ∧ |X t - x₀| < 3 * r / 4 ∧
        γ ρ t = ofBox (dipCurve x₀ r ϱ c₀ σ (X t)) ∧ ν ρ t = (1, 0, 0)) ∨
      (¬(r' = ρ ∧ t ∈ Icc t₁ t₂ ∧ |X t - x₀| ≤ r) ∧ γ r' =ᶠ[𝓝 t] E.strand r' ∧
        ν r' t = E.framing r' t) := by
    intro r' t ht hle
    by_cases hcore : r' = ρ ∧ t ∈ Icc t₁ t₂ ∧ |X t - x₀| ≤ r
    · obtain ⟨rfl, htw, hx⟩ := hcore
      have h34 : |X t - x₀| < 3 * r / 4 := by
        by_contra hcon
        exact absurd (hhigh t htw (not_lt.1 hcon) hx) (not_lt.2 hle)
      obtain ⟨h1, h2⟩ := hdip t htw h34.le
      have h3 : dipHeight c₀ r (X t - (x₀ - r / 4)) ≤ dipHeight c₀ r (15 * r / 32) := by
        rw [h1] at hle
        exact hle
      rw [dipHeight_le_iff hc₀ hr, abs_of_pos (show (0 : ℝ) < 15 * r / 32 by positivity)] at h3
      exact Or.inl ⟨rfl, htw, h3, h34, h1, h2⟩
    · obtain ⟨h1, h2⟩ := hoff r' t ht hcore
      exact Or.inr ⟨hcore, h1, h2.self_of_nhds⟩
  -- the points of the three lists are the points of the bottom
  have hmemL : ∀ q : ℝ × Bool,
      q ∈ ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (q.1 < x₀ - r)) ++
        ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q =>
          decide (|q.1 - x₀| ≤ r / 16)) ++
        ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (x₀ + r < q.1)) ↔
      ∃ a ∈ A.pts, q = (a.1.2, a.2.2.2) := by
    intro q
    simp only [List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq,
      A.mem_pointList]
    constructor
    · rintro ((⟨⟨a, ha, rfl⟩, -⟩ | ⟨⟨a, ha, rfl⟩, -⟩) | ⟨⟨a, ha, rfl⟩, -⟩) <;>
        exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases hpts a ha with h | h
      · exact Or.inl (Or.inr ⟨⟨a, ha, rfl⟩, h⟩)
      · rcases lt_abs.1 h with h | h
        · exact Or.inr ⟨⟨a, ha, rfl⟩, by linarith⟩
        · exact Or.inl (Or.inl ⟨⟨a, ha, rfl⟩, by linarith⟩)
  have hpw : (A.pointList.map fun a => (a.1.2, a.2.2.2)).Pairwise
      fun q q' : ℝ × Bool => q.1 < q'.1 :=
    hA.pairwise_pointList.map _ fun _ _ h => h
  -- the framing of `F` at its low points
  have hfl : ∀ (r₀ : Fin F.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      (F.strand r₀ s).2.2 ≤ dipHeight c₀ r (15 * r / 32) → F.framing r₀ s = (1, 0, 0) := by
    intro r₀ s hs hle
    obtain ⟨r', rfl⟩ := hF.exists_ribbon_eq r₀
    rw [hF.strand_ribbon] at hle
    rw [hF.framing_ribbon]
    rcases hlow r' s hs hle with ⟨rfl, -, -, -, -, h⟩ | ⟨-, h1, h2⟩
    · exact h
    · rw [h2]
      refine hflat r' s hs ?_
      rw [← h1.self_of_nhds]
      linarith
  refine ⟨hr, hϱ, hc₀, ?_, hσ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show dipHeight c₀ r (15 * r / 32) < 1
    linarith
  · rcases he with rfl | rfl <;> cases E.graph.dir ρ <;> simp [outward]
  · refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hpw.filter _, hpw.filter _, ?_⟩,
      hpw.filter _, ?_⟩
    · intro q hq q' hq'
      simp only [List.mem_filter, decide_eq_true_eq] at hq hq'
      have := (abs_le.1 hq'.2).1
      linarith [hq.2]
    · intro q hq q' hq'
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hq hq'
      rcases hq with hq | hq
      · linarith [hq.2, hq'.2]
      · have := (abs_le.1 hq.2).2
        linarith [hq'.2]
  · intro q hq
    simp only [List.mem_filter, decide_eq_true_eq] at hq
    linarith [hq.2]
  · intro q hq
    simp only [List.mem_filter, decide_eq_true_eq] at hq
    exact hq.2
  · intro q hq
    simp only [List.mem_filter, decide_eq_true_eq] at hq
    linarith [hq.2]
  · -- the oriented image below the height of the dip
    intro p v hp
    rw [F.orientedCarrier_tangleVia h0 hA hB ea ec]
    simp only [hmemL]
    constructor
    · rintro ⟨z, ⟨r₀, s, hs, a, ha, b, hb, c, rfl⟩, hzq⟩
      obtain ⟨r', rfl⟩ := hF.exists_ribbon_eq r₀
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzq
      simp only [hF.strand_ribbon, hF.dir_ribbon] at hp ⊢
      have hp' : (γ r' s).2.2 ≤ dipHeight c₀ r (15 * r / 32) := hp
      rcases hlow r' s hs hp' with ⟨rfl, htw, hx, h34, h1, -⟩ | ⟨hcore, h1, -⟩
      · refine Or.inr ⟨X s, hx, a * (e * deriv X s), mul_pos ha (hX' s htw), ?_, ?_⟩
        · rw [h1, toBox_ofBox]
        · rw [hderiv s htw h34, map_smul, map_smul, toBoxL_ofBoxL, outward_not, smul_smul,
            smul_smul, ← neg_smul]
          congr 1
          linear_combination (a * outward (E.graph.dir r') * deriv X s) * hee
      · have hu : (E.strand r' s).2.2 ≤ c₀ := by
          rw [← h1.self_of_nhds]
          linarith
        obtain ⟨h0u, a₀, ha₀, x, hx, y, hy, e1, e2, e3, e4, e5, -⟩ :=
          (hcol.mem_figure_iff_of_le (z := (E.strand r' s,
            (a * outward (E.graph.dir r')) • deriv (E.strand r') s,
            b • E.framing r' s + c • deriv (E.strand r') s, E.colouring.ribbon r')) hu).1
            ⟨r', s, hs, a, ha, b, hb, c, rfl⟩
        have e1' : (E.strand r' s).1 = a₀.1.1 := e1
        have e2' : (E.strand r' s).2.1 = a₀.1.2 := e2
        have e3' : ((a * outward (E.graph.dir r')) • deriv (E.strand r') s).1 = 0 := e3
        have e4' : ((a * outward (E.graph.dir r')) • deriv (E.strand r') s).2.1 = 0 := e4
        have e5' : ((a * outward (E.graph.dir r')) • deriv (E.strand r') s).2.2 =
            x * outward a₀.2.2.2 := e5
        rw [h1.deriv_eq, h1.self_of_nhds]
        refine Or.inl ⟨(a₀.1.2, a₀.2.2.2), ⟨a₀, ha₀, rfl⟩, e2', ?_, h0u, ?_, ?_, ?_⟩
        · show 1 / 2 - (E.strand r' s).1 = 0
          rw [e1', (hA a₀ ha₀).1, sub_self]
        · show -((a * outward (E.graph.dir r')) • deriv (E.strand r') s).2.1 = 0
          rw [e4', neg_zero]
        · show - -((a * outward (E.graph.dir r')) • deriv (E.strand r') s).1 = 0
          rw [e3', neg_zero, neg_zero]
        · have hv : (-toBoxL ((a * outward (E.graph.dir r')) • deriv (E.strand r') s)).2.2 =
              -(x * outward a₀.2.2.2) := congrArg Neg.neg e5'
          rw [hv]
          by_cases hd : a₀.2.2.2 = true
          · rw [if_pos hd, hd]
            simpa [outward] using hx
          · rw [if_neg hd, Bool.eq_false_iff.2 hd]
            simpa [outward] using hx
    · rintro (⟨q, ⟨a₀, ha₀, rfl⟩, e1, e2, e3, e4, e5, e6⟩ | ⟨s, hs, k, hk, rfl, rfl⟩)
      · -- a point of a vertical strand
        obtain ⟨hA1, hA2⟩ := hA a₀ ha₀
        dsimp only at e1 e6
        have hx : 0 < -v.2.2 * outward a₀.2.2.2 := by
          by_cases hd : a₀.2.2.2 = true
          · rw [if_pos hd] at e6
            rw [hd]
            simpa [outward] using e6
          · rw [if_neg hd] at e6
            rw [Bool.eq_false_iff.2 hd]
            simpa [outward] using e6
        have hcolmem : (((1 / 2, p.1, p.2.2), (0, 0, -v.2.2), (1, 0, 0), a₀.2.2.1) :
            (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ A.column := by
          refine ⟨a₀, ha₀, -v.2.2 * outward a₀.2.2.2, hx, 1, one_pos, hA1.symm, e1, rfl, rfl, ?_,
            ?_, ?_, rfl⟩
          · show -v.2.2 = -v.2.2 * outward a₀.2.2.2 * outward a₀.2.2.2
            rw [mul_assoc, outward_mul_self, mul_one]
          · show (1 : ℝ) = 1 * a₀.2.1.1
            rw [hA2, one_mul]
          · show (0 : ℝ) = 1 * a₀.2.1.2
            rw [hA2, one_mul]
        obtain ⟨r', s, hs, a, ha, b, hb, c, hz⟩ :=
          (hcol.mem_figure_iff_of_le (hp.trans hHc.le)).2 ⟨e3, hcolmem⟩
        have hz1 : ((1 / 2 : ℝ), p.1, p.2.2) = E.strand r' s := congrArg Prod.fst hz
        have hz2 : ((0 : ℝ), (0 : ℝ), -v.2.2) =
            (a * outward (E.graph.dir r')) • deriv (E.strand r') s :=
          congrArg (fun z => z.2.1) hz
        have hcore : ¬(r' = ρ ∧ s ∈ Icc t₁ t₂ ∧ |X s - x₀| ≤ r) := by
          rintro ⟨rfl, htw, hx'⟩
          have h := hE s htw hx'
          rw [← hz1] at h
          exact absurd h (not_lt.2 hp)
        obtain ⟨h1, -⟩ := hoff r' s hs hcore
        refine ⟨_, ⟨hF.ribbon r', s, hs, a, ha, 1, one_pos, 0, rfl⟩, ?_⟩
        simp only [hF.strand_ribbon, hF.dir_ribbon]
        rw [h1.self_of_nhds, h1.deriv_eq, ← hz1, ← hz2]
        refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext ?_ (Prod.ext ?_ ?_))
        · show 1 / 2 - 1 / 2 = p.2.1
          rw [e2, sub_self]
        · show -(0 : ℝ) = v.1
          rw [e4, neg_zero]
        · show - -(0 : ℝ) = v.2.1
          rw [e5, neg_zero, neg_zero]
        · show - -v.2.2 = v.2.2
          rw [neg_neg]
      · -- a point of the dip
        have hs' := abs_le.1 hs
        obtain ⟨t, htw, rfl⟩ : ∃ t ∈ Icc t₁ t₂, X t = s := by
          have hXc : ContinuousOn X (Icc t₁ t₂) := fun t ht =>
            (hXd t ht).continuousAt.continuousWithinAt
          rcases he with rfl | rfl
          · exact intermediate_value_Icc ht₁₂ hXc ⟨by linarith, by linarith⟩
          · exact intermediate_value_Icc' ht₁₂ hXc ⟨by linarith, by linarith⟩
        have h34 : |X t - x₀| < 3 * r / 4 := by
          rw [abs_lt]
          constructor <;> linarith
        have hX0 := hX' t htw
        refine ⟨_, ⟨hF.ribbon ρ, t, hsub htw, k / (e * deriv X t), div_pos hk hX0, 1, one_pos, 0,
          rfl⟩, ?_⟩
        simp only [hF.strand_ribbon, hF.dir_ribbon]
        refine Prod.ext ?_ ?_
        · show toBox (γ ρ t) = _
          rw [(hdip t htw h34.le).1, toBox_ofBox]
        · show -toBoxL ((k / (e * deriv X t) * outward (E.graph.dir ρ)) • deriv (γ ρ) t) = _
          rw [hderiv t htw h34, map_smul, map_smul, toBoxL_ofBoxL, outward_not, smul_smul,
            smul_smul, ← neg_smul]
          congr 1
          have hne : deriv X t ≠ 0 := fun h => by
            rw [h, mul_zero] at hX0
            exact lt_irrefl _ hX0
          rcases he with rfl | rfl <;> field_simp
  · -- the framing below the height of the dip
    rintro q (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩) hq
    · show toBoxL (F.framing (ea i).1 (dirParam (!F.graph.dir (ea i).1) t)) = (0, -1, 0)
      rw [hfl _ _ (dirParam_mem_Icc ht) hq]
      simp
    · obtain ⟨m, hm⟩ := exists_fract_eq t
      show F.courseFrame (ec j).1 t = (0, -1, 0)
      have hq' : (F.course (ec j).1 t).2.2 ≤ dipHeight c₀ r (15 * r / 32) := hq
      rw [← F.course_add_intCast (ec j).2 t m] at hq'
      rw [← F.courseFrame_add_intCast (ec j).2 t m]
      show toBoxL (F.framing (ec j).1 (dirParam (!F.graph.dir (ec j).1) (t + m))) = (0, -1, 0)
      rw [hfl _ _ (dirParam_mem_Icc (Ico_subset_Icc_self hm)) hq']
      simp

end Diagram

end RibbonGraphB
