/-
Across an event of a generic sweep the cuts keep their value.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.StaticCut
import Canon.Lemmas.RibbonGraph.TailIndep.SweepCleanCast
import Canon.Lemmas.RibbonGraph.TailIndep.SweepEventVal
import Canon.Lemmas.RibbonGraph.TailIndep.SweepFine
import Canon.Lemmas.RibbonGraph.TailIndep.SweepSet
import Canon.Lemmas.RibbonGraph.TailIndep.SweepWindow

/-!
# The cuts across an event of a generic sweep

A sweep of the tail of a coupon moves the core of the tail while its rows are shortened by a
squeeze factor `μ₀`, so that the cable of the coupon is thin where the core moves. At an event
of a generic sweep the core passes through a point of a static curve: a ribbon of the diagram
or the continuation of a leg of another coupon. This file proves that the cuts along the
systems of tails shortly before and shortly after an event have the same value with plugs
(`RibbonGraphB.Diagram.TailSystem.Sweep.cutsSameVal_of_isEvent`), for all small squeeze
factors and times at a distance from the event proportional to the squeeze factor.

The proof assembles an event in affine charts (`RibbonGraphB.Diagram.ChartEvent`) on the cut
diagram of the later time. Its charts are the affine charts of the sweep, with the core of the
sweep, the shortened rows and a sheared normal; its family are the cut ribbons of the systems
of the sweep; its window is the window of the cut ribbon that runs along the static curve of
the event (`RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_window`). The tube of the
charts contains no other point of the cut ribbons than the thin cable
(`RibbonGraphB.Diagram.TailSystem.Sweep.cut_clean_cast`,
`RibbonGraphB.Diagram.TailSystem.Sweep.exists_mem_window_of_mem_staticSet`), and the value of
the cut across an event in charts is constant
(`RibbonGraphB.Diagram.TailSystem.Sweep.cutsSameVal_of_forall_exists_chartEvent`).
-/

open CategoryTheory MonoidalCategory Set Autonomous Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)
  {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Across an event of a generic sweep the cuts keep their value.** Let `S` be a sweep of
the tail of the coupon `c` of a clear system of tails `τ` of a diagram without annular ribbons,
generic with respect to the static curves, and let the feet of `τ` lie on the right of the
bottom of the diagram, in the order `σ₁ ++ c :: σ₂` of the coupons. Let `x₀` be the position
of the column of the feet of `c` and let `r` be at least sixteen half-widths of the tail, with
`0 < x₀ - r` and `x₀ + r < 1`, such that the points of the bottom of the diagram and the feet
of the coupons of `σ₁` lie on the left of `x₀ - r` and the feet of the coupons of `σ₂` on the
right of `x₀ + r`. Let the height `b` from which the cores move be at most the margin of the
tail, and let the points of the static set up to the height `b` lie in the plane of the first
coordinate `1 / 2`, farther than `r` from the column `x₀`.

Then for every event of the sweep, at the time `p.1`, and every number `cmin` there are
`κ ≥ cmin` and `ε > 0` such that for all squeeze factors `μ₀ ≤ ε` the systems of the sweep at
the times `p.1 - κ μ₀` and `p.1 + κ μ₀`, if they are separated, have cuts of the same value
with plugs: the cut ribbons of the times between them are an event in the affine charts of the
sweep, in which one ribbon crosses the thin cable of the coupon. -/
theorem cutsSameVal_of_isEvent (hτ : τ.IsClear) (hann : ∀ r, D.graph.annular r = false)
    {σ₁ σ₂ : List (Fin D.graph.coupons)} (hord : τ.IsFootOrder (σ₁ ++ c :: σ₂))
    (hrf : τ.IsRightFooted) {r : ℝ} (hr16 : 16 * (τ c).halfWidth ≤ r)
    (hAl : ∀ a ∈ A.pts, a.1.2 < (τ c).shift + (τ c).column - r)
    (hl : ∀ c' ∈ σ₁, τ.footRight c' ≤ (τ c).shift + (τ c).column - r)
    (hr : ∀ c' ∈ σ₂, (τ c).shift + (τ c).column + r ≤ τ.footLeft c')
    (hr0 : 0 < (τ c).shift + (τ c).column - r) (hr1 : (τ c).shift + (τ c).column + r < 1)
    (hb : S.b ≤ (τ c).margin)
    (hlow : ∀ P ∈ τ.staticSet c S.z₁, P.2.2 ≤ S.b →
      P.1 = 1 / 2 ∧ r < |P.2.1 - ((τ c).shift + (τ c).column)|)
    (hgen : S.IsGeneric τ.staticCurve (τ.staticEnd c S.z₁))
    {i : Fin D.graph.ribbons ⊕ D.graph.Leg} {p : ℝ × ℝ}
    (hev : S.IsEvent τ.staticCurve (τ.staticEnd c S.z₁) i p) (cmin : ℝ)
    (hA : A.IsCentred) :
    ∃ κ ≥ cmin, ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε,
      ∀ (h₁ : (S.system μ₀ (p.1 - κ * μ₀)).IsSeparated)
        (h₂ : (S.system μ₀ (p.1 + κ * μ₀)).IsSeparated)
        (q : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)),
        CutsSameVal hθ q (σ₁ ++ c :: σ₂) (S.system μ₀ (p.1 - κ * μ₀))
          (S.system μ₀ (p.1 + κ * μ₀))
          ((S.system μ₀ (p.1 - κ * μ₀)).bottom h₁) ((S.system μ₀ (p.1 + κ * μ₀)).bottom h₂) := by
  have hrpos : 0 < r := lt_of_lt_of_le (mul_pos (by norm_num) (τ c).halfWidth_pos) hr16
  -- the cut ribbon along the static curve of the event
  obtain ⟨ρ₀, α, β, u₀, η₁, δ₂, ν₀, hα, hu₀, hαu, hη₁, hδ₂, hν₀, hind, hstat⟩ :=
    S.exists_cutStrand_system_eq_staticCurve i (hgen.parameter_mem _ _ hev)
  -- the window of the event
  obtain ⟨lam, hlam, e, σ, v₀, κ, C, L, η, ε₁, he, hσ, hv₀, hκc, hκ, hC, hL, hη, hηη₁, hε₁,
    HW⟩ := IsGeneric.exists_window S hgen hev hα hαu hη₁ hν₀ hind ((τ c).shift + (τ c).column)
      hrpos cmin
  -- the charts, the tube, the junctions and the splicing widths
  obtain ⟨ε₂, hε₂, HC⟩ := S.exists_forall_affineChart_mem_openCube hb hr0 hr1 hlam
  obtain ⟨Λ, hΛ, ε₃, hε₃, HT⟩ := hgen.exists_forall_eq_of_staticCurve_eq hev hb hlow hlam
    (κ := 2 * κ) (L := 2 * L) (by positivity) (by positivity)
  obtain ⟨ε₄, hε₄, HS⟩ := hgen.exists_forall_splice_ne hτ hev hb hlow hlam
    (κ := 2 * κ) (L := 2 * L) (by positivity) (by positivity)
  obtain ⟨ε₅, hε₅, HF⟩ := IsGeneric.exists_forall_isFine S hτ hgen
  -- the squeeze factors
  have key : ∀ a b : ℝ, 0 < b → ∀ᶠ μ₀ in 𝓝[>] (0 : ℝ), a * μ₀ < b := by
    intro a b hb
    have h : Filter.Tendsto (fun μ₀ : ℝ => a * μ₀) (𝓝[>] (0 : ℝ)) (𝓝 (a * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds hb)
  have hsmall : ∀ᶠ μ₀ in 𝓝[>] (0 : ℝ), μ₀ ≤ ε₁ ∧ μ₀ ≤ ε₂ ∧ 2 * L * μ₀ ≤ ε₂ ∧ μ₀ ≤ ε₃ ∧
      μ₀ ≤ ε₄ ∧ μ₀ ≤ ε₅ ∧ μ₀ ≤ S.bound ∧ C * μ₀ < u₀ ∧ u₀ + C * μ₀ < 1 ∧
      Λ * μ₀ ≤ |α| * η := by
    filter_upwards [key 1 ε₁ hε₁, key 1 ε₂ hε₂, key (2 * L) ε₂ hε₂, key 1 ε₃ hε₃, key 1 ε₄ hε₄,
      key 1 ε₅ hε₅, key 1 S.bound S.bound_pos, key C u₀ hu₀.1, key C (1 - u₀) (by linarith [hu₀.2]),
      key Λ (|α| * η) (mul_pos (abs_pos.2 hα) hη)] with μ₀ g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
    exact ⟨by linarith, by linarith, g3.le, by linarith, by linarith, by linarith, by linarith,
      g8, by linarith, g10.le⟩
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hsmall
  refine ⟨κ, hκc, ε, hε, fun μ₀ hμ₀ h₁ h₂ q => ?_⟩
  obtain ⟨hμ1, hμ2, hμ2', hμ3, hμ4, hμ5, hμb, hμt₁, hμt₂, hμΛ⟩ := hsub hμ₀
  have h0 : 0 < μ₀ := hμ₀.1
  have hCμ : 0 < C * μ₀ := mul_pos hC h0
  have hκμ : 0 < κ * μ₀ := mul_pos hκ h0
  obtain ⟨δ₃, hδ₃, HS'⟩ := HS μ₀ ⟨h0, hμ4⟩
  obtain ⟨δ₄, hδ₄, HF'⟩ := HF μ₀ ⟨h0, hμ5⟩ (p.1 - 2 * κ * μ₀) (p.1 + 2 * κ * μ₀)
  refine S.cutsSameVal_of_forall_exists_chartEvent hθ hann hord hrf hr16 hAl hl hr hA h₁ h₂
    ⟨min δ₂ (min δ₃ δ₄), lt_min hδ₂ (lt_min hδ₃ hδ₄), fun δ hδ E hE c₁ hc₁ => ?_⟩ q
  have hδ2 : δ ∈ Ioo 0 δ₂ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hδ3 : δ ∈ Ioo 0 δ₃ :=
    ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hδ4 : δ ∈ Ioo 0 δ₄ :=
    ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨⟨η', hf⟩, hδz, hfine⟩ := HF' δ hδ4
  have hst := hstat δ hδ2
  -- the window of the cut ribbon
  obtain ⟨h2C, Hwin, Hs₁, Hs₂⟩ := HW μ₀ ⟨h0, hμ1⟩
    (fun y => (S.system μ₀ y.1).cutStrand δ ρ₀ y.2)
    (fun y => (S.system μ₀ y.1).cutFraming δ ρ₀ y.2) (fun y hy => (hst μ₀ y.1 y.2 hy).2.2)
  -- the family of the cut ribbons
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := S.cut_family μ₀ hδ.1 (a := p.1 - 2 * κ * μ₀)
    (b := p.1 + 2 * κ * μ₀) (fun s hs => hfine s (Ioo_subset_Icc_self hs)) hE
  have ht₁η : u₀ - C * μ₀ ∈ Icc (u₀ - η) (u₀ + η) := ⟨by linarith, by linarith⟩
  have ht₂η : u₀ + C * μ₀ ∈ Icc (u₀ - η) (u₀ + η) := ⟨by linarith, by linarith⟩
  have hdet : ∀ s : ℝ, ∀ z ∈ Ioc (0 : ℝ) S.z₀,
      det₂ (S.rows μ₀ (s, z)) (S.normal lam (s, z)) ≠ 0 := fun s z hz =>
    S.det₂_rows_normal_ne_zero h0 (hμb.trans S.bound_le) lam ⟨hz.1.le, hz.2.trans S.z₀_lt.le⟩
  have hwin : ∀ t ∈ Icc (u₀ - C * μ₀) (u₀ + C * μ₀), |t - u₀| < η₁ := fun t ht =>
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - u₀| ≤ C * μ₀).trans_lt
      (by linarith)
  -- the clauses `injective` and `clear`
  have hclean := fun (s : ℝ) (hs : s ∈ Ioo (p.1 - 2 * κ * μ₀) (p.1 + 2 * κ * μ₀)) =>
    S.cut_clean_cast hτ hann h0 hμb s hf hδz hr16 (ϱ := 2 * L * μ₀) (by positivity) le_rfl
      (n := S.normal lam) (x₀ := (τ c).shift + (τ c).column) (hdet s) hE
      (ρ := Fin.cast (congrArg RibbonGraphB.ribbons hE.1).symm ρ₀) (t₁ := u₀ - C * μ₀)
      (t₂ := u₀ + C * μ₀) (by linarith) (by linarith)
      (fun t ht => (hst μ₀ s t (hwin t ht)).2.1)
      (S.exists_mem_window_of_mem_staticSet h0 hμb s hδ.1 hα hαu hμΛ
        (fun u hu => ⟨(hst μ₀ s u (hu.trans_lt hηη₁)).2.1, (hst μ₀ s u (hu.trans_lt hηη₁)).2.2.1⟩)
        (fun q hq1 hq2 _ hq4 j t ht heq => HT μ₀ ⟨h0, hμ3⟩ s
          (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) q hq1 hq2 hq4 j t ht heq) he
        (fun t ht => ((Hwin s (Ioo_subset_Icc_self hs)).1 t ht).2.1) ht₁η ht₂η
        (Hwin s (Ioo_subset_Icc_self hs)).2.1 (Hwin s (Ioo_subset_Icc_self hs)).2.2.1)
      (fun ℓ t ht => ⟨(HS' δ hδ3 ℓ t ht).1, fun q hq => (HS' δ hδ3 ℓ t ht).2 s
        (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) q hq.1 hq.2.1 hq.2.2.1.le hq.2.2.2⟩)
  refine ⟨{
    γ := fun r' y => (S.system μ₀ y.1).cutStrand δ
      (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') y.2
    ν := fun r' y => (S.system μ₀ y.1).cutFraming δ
      (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') y.2
    a := p.1 - 2 * κ * μ₀
    b := p.1 + 2 * κ * μ₀
    ρ := Fin.cast (congrArg RibbonGraphB.ribbons hE.1).symm ρ₀
    t₁ := u₀ - C * μ₀
    t₂ := u₀ + C * μ₀
    K := S.A
    w := S.rows μ₀
    n := S.normal lam
    x₀ := (τ c).shift + (τ c).column
    r := r
    ϱ := 2 * L * μ₀
    c₀ := min c₁ (min S.a ((τ c).margin / 2))
    h₁ := S.z₀
    e := e
    v₀ := v₀
    η := η / 2
    r_pos := hrpos
    ϱ_pos := by positivity
    c₀_pos := lt_min hc₁ (lt_min S.a_pos (half_pos (τ c).margin_pos))
    e_eq := he
    v₀_unit := hv₀
    t₁_pos := by linarith
    t₁_le := by linarith
    t₂_lt := hμt₂
    η_pos := half_pos hη
    γ_contDiffOn := F1
    ν_contDiffOn := F2
    periodic := F3
    ends := F4
    independent := F5
    mem_openCube := F6
    K_contDiffOn := S.contDiff.contDiffOn
    w_contDiffOn := (S.contDiff_rows μ₀).contDiffOn
    n_contDiffOn := (S.contDiff_normal lam).contDiffOn
    det_ne_zero := fun s _ => hdet s
    low := fun s _ z hz => S.chart_low μ₀ lam (p := (s, z))
      (hz.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (lt_of_le_of_lt (hz.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (half_lt_self (τ c).margin_pos))
    chart_mem_openCube := fun s _ q hq => HC μ₀ (2 * L * μ₀) h0 hμ2 hμ2' s q hq
    height_mem := fun s hs t ht => by
      have h := ((Hwin s (Ioo_subset_Icc_self hs)).1 t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
      exact ⟨(S.a_pos.trans S.a_lt).trans h.1, h.2.le⟩
    pos_deriv := fun s hs t ht => ((Hwin s (Ioo_subset_Icc_self hs)).1 t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.1
    left := fun s hs => (Hwin s (Ioo_subset_Icc_self hs)).2.1
    right := fun s hs => (Hwin s (Ioo_subset_Icc_self hs)).2.2.1
    mem_tube := fun s hs t ht _ => by
      have h := ((Hwin s (Ioo_subset_Icc_self hs)).1 t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
      refine ⟨?_, ?_, h.2.le⟩
      · have h' := (Hwin s (Ioo_subset_Icc_self hs)).2.2.2 t ht
        have e2 : 2 * L * μ₀ / 2 = L * μ₀ := by ring
        rw [e2]
        exact h'
      · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (S.a_lt.trans h.1)
    half := fun s hs t ht _ => ((Hwin s (Ioo_subset_Icc_self hs)).1 t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2
    injective := fun s hs => (hclean s hs).1
    clear := fun s hs => (hclean s hs).2 }, min_le_left _ _, rfl, rfl,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun r' t => ⟨rfl, rfl⟩,
    fun r' t => ⟨rfl, rfl⟩, σ, hσ, Hs₁, Hs₂⟩

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
