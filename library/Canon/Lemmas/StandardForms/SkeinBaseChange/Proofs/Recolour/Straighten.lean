/-
The ends of the ribbons of loose data made straight in front of their coupons.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.LegCoordinates
import Canon.Lemmas.RibbonGraph.Pushdown.Straighten
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.TubeSystem
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Windows

/-!
# Straight ends in front of the coupons

Coherent loose data are moved in short windows around the ends of their ribbons until every
ribbon leaves its coupon along a straight line of the front chart of the coupon, framed by the
first coordinate direction there.

## Main definitions

* `StandardForms.SkeinBaseChange.IsStraightEnds`: data with straight ends.
* `StandardForms.SkeinBaseChange.middlePoints`: the points of the ribbons away from their ends.

## Main results

* `StandardForms.SkeinBaseChange.exists_legPlaces`: the legs of the ends and their places.
* `StandardForms.SkeinBaseChange.exists_straightened`: the straightening.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein RibbonGraphB.Pushdown
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

/-- A height that changes in the direction `-outward e * outward top` over a window around the
end `e` takes each value once and, inside the unit interval, leaves its value at the end
outwards for the base `top`, the more the farther the parameter is from the end. -/
theorem height_of_window {Z : ℝ → ℝ} {e top : Bool} {ρ : ℝ} (hρ : 0 < ρ)
    (hZ : DifferentiableOn ℝ Z (Metric.ball (level e) ρ))
    (h : ∀ s ∈ Metric.ball (level e) ρ, 0 < -outward e * outward top * deriv Z s) :
    InjOn Z (Metric.ball (level e) ρ) ∧
      (∀ s ∈ Metric.ball (level e) ρ, s ∈ Icc (0 : ℝ) 1 → s ≠ level e →
        0 < outward top * (Z s - Z (level e))) ∧
      ∀ s ∈ Metric.ball (level e) ρ, s ∈ Icc (0 : ℝ) 1 →
      ∀ s' ∈ Metric.ball (level e) ρ, s' ∈ Icc (0 : ℝ) 1 →
        (s ∈ uIcc (level e) s' ↔
          outward top * (Z s - Z (level e)) ≤ outward top * (Z s' - Z (level e))) := by
  set c := -outward e * outward top with hc
  have hmono : StrictMonoOn (fun s => c * Z s) (Metric.ball (level e) ρ) := by
    refine strictMonoOn_of_deriv_pos (convex_ball _ _) (continuousOn_const.mul hZ.continuousOn)
      fun s hs => ?_
    have hs' := interior_subset hs
    rw [deriv_const_mul _ ((hZ s hs').differentiableAt (Metric.isOpen_ball.mem_nhds hs'))]
    exact h s hs'
  have hl : level e ∈ Metric.ball (level e) ρ := Metric.mem_ball_self hρ
  refine ⟨fun s hs s' hs' he => hmono.injOn hs hs' (by simp only [he]), fun s hs hI hne => ?_,
    fun s hs hI s' hs' hI' => ?_⟩
  rotate_left
  · cases e
    · have := hmono.le_iff_le hs hs'
      simp only [hc, outward, Bool.false_eq_true, if_false, neg_neg, one_mul] at this ⊢
      rw [uIcc_of_le (by simpa [level] using hI'.1)]
      exact ⟨fun h => by linarith [this.2 h.2],
        fun h => ⟨by simpa [level] using hI.1, this.1 (by linarith)⟩⟩
    · have := hmono.le_iff_le hs' hs
      simp only [hc, outward, if_true] at this ⊢
      rw [uIcc_of_ge (by simpa [level] using hI'.2)]
      exact ⟨fun h => by linarith [this.2 h.1],
        fun h => ⟨this.1 (by linarith), by simpa [level] using hI.2⟩⟩
  cases e
  · have hlt : level false < s := lt_of_le_of_ne (by simpa [level] using hI.1) (Ne.symm hne)
    have := hmono hl hs hlt
    simp only [hc, outward, Bool.false_eq_true, if_false, neg_neg, one_mul] at this ⊢
    linarith
  · have hlt : s < level true := lt_of_le_of_ne (by simpa [level] using hI.2) hne
    have := hmono hs hl hlt
    simp only [hc, outward, if_true] at this ⊢
    linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The legs of coherent loose data.** Every end of a ribbon is attached at one leg, and the
legs of a base sit at increasing places. -/
theorem exists_legPlaces {S : Shape C} (hS : S.IsLoose) (hc : IsCoherent S) :
    ∃ (leg : Fin S.graph.ribbons × Bool → S.graph.Leg) (x : S.graph.Leg → ℝ),
      (∀ b, S.graph.legEnd (leg b) = b) ∧ (∀ ℓ, x ℓ ∈ Ioo (0 : ℝ) 1) ∧
      (∀ c top, StrictMono fun i => x ⟨c, top, i⟩) ∧
      ∀ ℓ, IsLegAt (S.strand (S.graph.legEnd ℓ).1) (S.framing (S.graph.legEnd ℓ).1)
        (S.plaque ℓ.coupon) (S.graph.legEnd ℓ).2 ℓ.top (x ℓ) := by
  have hex : ∀ b : Fin S.graph.ribbons × Bool, ∃ ℓ, S.graph.legEnd ℓ = b := by
    rintro ⟨r, e⟩
    obtain ⟨e', c, c', h, h'⟩ := hc r
    have key : ∀ top cc, (r, e) ∈ S.graph.legs cc top → ∃ ℓ, S.graph.legEnd ℓ = (r, e) :=
      fun top cc hm => let ⟨i, hi⟩ := S.graph.exists_legEnd_eq hm; ⟨_, hi⟩
    cases e <;> cases e' <;>
      first | exact key true c h | exact key false c' (by simpa using h')
  choose leg hleg using hex
  choose xs hxs hxI hfa using fun p : Fin S.graph.coupons × Bool => hS.legs_attached p.1 p.2
  have hlen : ∀ c top, (S.graph.legs c top).length = (xs (c, top)).length := fun c top =>
    (hfa (c, top)).length_eq
  refine ⟨leg, fun ℓ => (xs (ℓ.coupon, ℓ.top)).get (Fin.cast (hlen ℓ.coupon ℓ.top) ℓ.idx), hleg,
    fun ℓ => hxI _ _ (List.get_mem _ _), fun c top i j hij => ?_, fun ℓ => ?_⟩
  · exact (hxs (c, top)).strictMono_get (show Fin.cast (hlen c top) i < Fin.cast (hlen c top) j
      from hij)
  · exact (List.forall₂_iff_get.1 (hfa (ℓ.coupon, ℓ.top))).2 ℓ.idx ℓ.idx.2 _

/-- The points of the ribbons at parameters at least `ρ` from both ends. -/
def middlePoints (S : Shape C) (ρ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  ⋃ r, S.strand r '' {s ∈ Icc (0 : ℝ) 1 | ρ ≤ |s| ∧ ρ ≤ |s - 1|}

/-- The points away from the ends form a compact set. -/
theorem isCompact_middlePoints {S : Shape C} (hS : S.IsLoose) (ρ : ℝ) :
    IsCompact (middlePoints S ρ) := by
  refine isCompact_iUnion fun r => IsCompact.image ?_ (hS.strand_contDiff r).continuous
  exact isCompact_Icc.inter_right ((isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs))

/-- The squares of the coupons are free of the points away from the ends. -/
theorem plaque_notMem_middlePoints {S : Shape C} (hS : S.IsLoose) {ρ : ℝ} (hρ : 0 < ρ)
    (c : Fin S.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    S.plaque c q ∉ middlePoints S ρ := by
  intro h
  obtain ⟨r, s, ⟨hs, h0, h1⟩, he⟩ := mem_iUnion.1 h
  obtain ⟨e, top, -, rfl, -⟩ := hS.strand_plaque r c s hs q hq he
  cases e <;> simp [level] at h0 h1 <;> linarith

variable {S : Shape C} {Φ : Fin S.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {W N : Set (ℝ × ℝ × ℝ)}

/-- Data with straight ends: in windows of radius `ρ` every ribbon runs along the line over the
place of its leg in the front chart of the coupon, with the height `Z`, framed by the first
coordinate direction. -/
structure IsStraightEnds (S : Shape C) (Φ : Fin S.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (W : Set (ℝ × ℝ × ℝ)) (leg : Fin S.graph.ribbons × Bool → S.graph.Leg) (x : S.graph.Leg → ℝ) (ρ : ℝ)
    (Z : Fin S.graph.ribbons × Bool → ℝ → ℝ) : Prop where
  pos : 0 < ρ
  lt : ρ < 1 / 3
  contDiffOn : ∀ b, ContDiffOn ℝ ∞ (Z b) (Metric.ball (level b.2) ρ)
  deriv_pos : ∀ b, ∀ s ∈ Metric.ball (level b.2) ρ,
    0 < -outward b.2 * outward (leg b).top * deriv (Z b) s
  height_end : ∀ b, Z b (level b.2) = level (leg b).top
  height_near : ∀ b, ∀ s ∈ Metric.ball (level b.2) ρ, |Z b s - level (leg b).top| < 1 / 2
  mem : ∀ b, ∀ s ∈ Metric.ball (level b.2) ρ, ((0 : ℝ), x (leg b), Z b s) ∈ W
  strand_eq : ∀ b, ∀ s ∈ Metric.ball (level b.2) ρ,
    S.strand b.1 s = Φ (leg b).coupon (0, x (leg b), Z b s)
  framing_eq : ∀ b, ∀ s ∈ Metric.ball (level b.2) ρ,
    S.framing b.1 s = fderiv ℝ (Φ (leg b).coupon) (0, x (leg b), Z b s) (1, 0, 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {o : Manifold.Orientation I X} {ψ : ℝ × ℝ × ℝ → X}

/-- **Straightening the ends.** Coherent loose data are isotopic to loose data in the same set,
with the same coupons, whose ends are straight in the front charts. -/
theorem exists_straightened (hS : S.IsLoose) (hψ : IsSpaceChart o ψ N) (hSN : shapePoints S ⊆ N)
    (hΦ : IsFrontCharts S.plaque Φ W N) {leg : Fin S.graph.ribbons × Bool → S.graph.Leg}
    {x : S.graph.Leg → ℝ} (hleg : ∀ b, S.graph.legEnd (leg b) = b)
    (hxI : ∀ ℓ, x ℓ ∈ Ioo (0 : ℝ) 1) (hxm : ∀ c top, StrictMono fun i => x ⟨c, top, i⟩)
    (hat : ∀ ℓ, IsLegAt (S.strand (S.graph.legEnd ℓ).1) (S.framing (S.graph.legEnd ℓ).1)
      (S.plaque ℓ.coupon) (S.graph.legEnd ℓ).2 ℓ.top (x ℓ)) :
    ∃ (g ν : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ) (ρ : ℝ)
      (Z : Fin S.graph.ribbons × Bool → ℝ → ℝ),
      Shape.IsLoose (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C) ∧
      shapePoints (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C) ⊆ N ∧
      IsStraightEnds (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C) Φ W leg x ρ Z ∧
      ∀ T T' : InManifold C o, T.figure = Figure.image I ψ (shapeFigure S) →
        T'.figure = Figure.image I ψ
          (shapeFigure (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C)) →
        IsLooseIsotopic univ T T' := by
  set cen : Fin S.graph.ribbons × Bool → ℝ × ℝ × ℝ := fun b =>
    ((0 : ℝ), x (leg b), level (leg b).top) with hcen
  have hq : ∀ b, (x (leg b), level (leg b).top) ∈ unitSquare := fun b =>
    ⟨Ioo_subset_Icc_self (hxI _), level_mem_Icc _⟩
  -- the coordinates of the ends
  have hco : ∀ b : Fin S.graph.ribbons × Bool, ∃ (g μ : ℝ → ℝ × ℝ × ℝ) (ρ a k : ℝ),
      IsCoordinates (Φ (leg b).coupon) (S.strand b.1) (S.framing b.1) g μ (level b.2) ρ ∧
      0 < k ∧ g (level b.2) = cen b ∧
      deriv g (level b.2) = (0, a, -outward b.2 * (k * outward (leg b).top)) ∧
      0 < (μ (level b.2)).1 := by
    intro b
    have h := hat (leg b)
    rw [hleg] at h
    exact exists_legCoordinates (hΦ.contDiff _) (hΦ.det_pos _ _ (hΦ.mem _ (hq b)))
      (hS.strand_contDiff _) (hS.framing_contDiff _) h (hΦ.eq_plaque _ _)
      fun w => hΦ.fderiv_plane _ _ w
  choose g μ ρ₁ a k hC hk hg0 hg1 hμ0 using hco
  have hc0 : ∀ b, -outward b.2 * (k b * outward (leg b).top) ≠ 0 := fun b => by
    have := (hk b).ne'
    cases b.2 <;> cases (leg b).top <;> simp [outward, this]
  -- the distance that keeps the ends apart
  have hsep : ∀ b b', (leg b).coupon = (leg b').coupon → cen b = cen b' → b = b' := by
    intro b b' hcc he
    simp only [hcen, Prod.mk.injEq, true_and] at he
    obtain ⟨hx, hl⟩ := he
    rw [← hleg b, ← hleg b']
    revert hx hl hcc
    generalize leg b = ℓ, leg b' = ℓ'
    obtain ⟨c, top, i⟩ := ℓ
    obtain ⟨c', top', i'⟩ := ℓ'
    intro hcc hx hl
    change c = c' at hcc
    subst hcc
    obtain rfl : top = top' := level_injective hl
    rw [(hxm c top).injective hx]
  obtain ⟨ε, hεp, hε1, hεs, hεW⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 / 2 ∧
      (∀ b b', (leg b).coupon = (leg b').coupon → dist (cen b) (cen b') < 2 * ε → b = b') ∧
      ∀ b, Metric.ball (cen b) ε ⊆ W := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 / 2 ∧
        (∀ b b', (leg b).coupon = (leg b').coupon → dist (cen b) (cen b') < 2 * ε → b = b') ∧
        ∀ b, Metric.ball (cen b) ε ⊆ W := by
      refine (Eventually.and ?_ (Eventually.and ?_ ?_)).filter_mono nhdsWithin_le_nhds
      · exact eventually_le_nhds (by norm_num)
      · refine eventually_all.2 fun b => eventually_all.2 fun b' => ?_
        by_cases h : (leg b).coupon = (leg b').coupon ∧ b ≠ b'
        · have hd : 0 < dist (cen b) (cen b') / 2 :=
            half_pos (dist_pos.2 fun he => h.2 (hsep b b' h.1 he))
          filter_upwards [eventually_lt_nhds hd] with ε hε _ hlt
          linarith
        · exact Eventually.of_forall fun ε hcc _ => by_contra fun hne => h ⟨hcc, hne⟩
      · refine eventually_all.2 fun b => ?_
        obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hΦ.isOpen (cen b) (hΦ.mem _ (hq b))
        filter_upwards [eventually_lt_nhds hδ] with ε hε
        exact (Metric.ball_subset_ball hε.le).trans hb
    obtain ⟨ε, hpos, hε⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨ε, hpos, hε⟩
  have hwin : ∀ b, ∀ δ > (0 : ℝ), _ := fun b δ hδ => exists_straightWindow (hC b).pos
    (hC b).contDiffOn_point (hC b).contDiffOn_frame (hg0 b) (hg1 b) (hc0 b) (hμ0 b) hδ
  choose ρ₀ hρ₀ hρ₀₁ hρ₀w using hwin
  -- the windows
  obtain ⟨ρa, hρa, hρa3, hρaw⟩ : ∃ ρa, 0 < ρa ∧ ρa < 1 / 3 ∧ ∀ b, ρa ≤ ρ₀ b ε hεp := by
    have h : ∀ᶠ r in 𝓝 (0 : ℝ), r < 1 / 3 ∧ ∀ b, r ≤ ρ₀ b ε hεp :=
      (eventually_lt_nhds (by norm_num)).and
        (eventually_all.2 fun b => eventually_le_nhds (hρ₀ b ε hεp))
    obtain ⟨r, hr, hr'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨r, hr, hr'.1, hr'.2⟩
  have hball : ∀ b, Metric.closedBall (level b.2) ρa ⊆ Metric.ball (level b.2) (ρ₁ b) := fun b =>
    Metric.closedBall_subset_ball ((hρaw b).trans_lt (hρ₀₁ b ε hεp))
  -- the moved part keeps off the middle
  obtain ⟨η, hηp, hηε, hηm⟩ : ∃ η, 0 < η ∧ η ≤ ε ∧ ∀ b, ∀ v ∈ Metric.ball (cen b) η,
      Φ (leg b).coupon v ∉ middlePoints S ρa := by
    have h : ∀ᶠ η in 𝓝 (0 : ℝ), η ≤ ε ∧ ∀ b, ∀ v ∈ Metric.ball (cen b) η,
        Φ (leg b).coupon v ∉ middlePoints S ρa := by
      refine (eventually_le_nhds hεp).and (eventually_all.2 fun b => ?_)
      have hmem : cen b ∈ (Φ (leg b).coupon) ⁻¹' (middlePoints S ρa)ᶜ := by
        show Φ (leg b).coupon ((0 : ℝ), _) ∉ _
        rw [hΦ.eq_plaque]
        exact plaque_notMem_middlePoints hS hρa _ (hq b)
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1
        ((isCompact_middlePoints hS ρa).isClosed.isOpen_compl.preimage
          (hΦ.contDiff (leg b).coupon).continuous) _ hmem
      filter_upwards [eventually_lt_nhds hδ] with η hη
      exact fun v hv => hb (Metric.ball_subset_ball hη.le hv)
    obtain ⟨r, hr, hr'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨r, hr, hr'.1, hr'.2⟩
  obtain ⟨ρ, hρp, hρa', hρw⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ ρa ∧ ∀ b, ρ ≤ ρ₀ b η hηp := by
    have h : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ ρa ∧ ∀ b, r ≤ ρ₀ b η hηp :=
      (eventually_le_nhds hρa).and (eventually_all.2 fun b => eventually_le_nhds (hρ₀ b η hηp))
    obtain ⟨r, hr, hr'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨r, hr, hr'.1, hr'.2⟩
  set P : Fin S.graph.ribbons × Bool → ℝ × ℝ → ℝ × ℝ × ℝ := fun b p =>
    straightPoint (x (leg b)) (p.1 * straightWeight (level b.2) ρ p.2) (g b p.2) with hP
  set F : Fin S.graph.ribbons × Bool → ℝ × ℝ → ℝ × ℝ × ℝ := fun b p =>
    straightFrame (p.1 * straightWeight (level b.2) ρ p.2) (μ b p.2) with hF
  have hzero : ∀ b t s, 3 * ρ / 4 ≤ |s - level b.2| →
      P b (t, s) = g b s ∧ F b (t, s) = μ b s := fun b t s h => by
    simp [hP, hF, straightWeight_eq_zero hρp h, straightPoint, straightFrame]
  have hcb : ∀ {b : Fin S.graph.ribbons × Bool} {s r : ℝ}, |s - level b.2| ≤ r →
      s ∈ Metric.closedBall (level b.2) r := fun {b s r} h => by
    rw [Metric.mem_closedBall, Real.dist_eq]; exact h
  -- the coordinates at the time zero on the whole window
  have hfull : ∀ b, ∀ s ∈ Metric.closedBall (level b.2) ρa,
      dist (g b s) (cen b) < ε ∧
      0 < -outward b.2 * outward (leg b).top * deriv (fun t => (g b t).2.2) s ∧
      LinearIndependent ℝ ![deriv (g b) s, μ b s] := by
    intro b s hs
    obtain ⟨h1, h2, -, h4⟩ := hρ₀w b ε hεp ρa hρa (hρaw b) 0 (left_mem_Icc.2 zero_le_one) s hs
    refine ⟨by simpa [straightPoint] using h1, ?_, by
      simpa [straightPoint, straightFrame] using h4⟩
    refine pos_of_mul_pos_right ?_ (hk b).le
    calc (0 : ℝ) < _ := h2
      _ = _ := by ring
  -- where the moving points are
  have hnear : ∀ b t s, t ∈ Icc (0 : ℝ) 1 → |s - level b.2| ≤ ρa →
      dist (P b (t, s)) (cen b) < ε ∧
        (P b (t, s) = g b s ∨ dist (P b (t, s)) (cen b) < η) := by
    intro b t s ht hs
    rcases le_or_gt |s - level b.2| ρ with h | h
    · have h1 := (hρ₀w b η hηp ρ hρp (hρw b) t ht s (hcb h)).1
      exact ⟨h1.trans_le hηε, .inr h1⟩
    · rw [(hzero b t s (by linarith)).1]
      exact ⟨(hfull b s (hcb hs)).1, .inl rfl⟩
  have hgdiff : ∀ b, DifferentiableOn ℝ (fun t => (g b t).2.2) (Metric.ball (level b.2) ρa) :=
    fun b => ((((hC b).contDiffOn_point.mono
      (Metric.ball_subset_closedBall.trans (hball b))).differentiableOn (by simp)).snd).snd
  have hheight := fun b => height_of_window hρa (hgdiff b) (top := (leg b).top) fun s hs =>
    (hfull b s (Metric.ball_subset_closedBall hs)).2.1
  have hPc : ∀ b, ContDiffOn ℝ ∞ (P b) (univ ×ˢ Metric.ball (level b.2) ρa) := fun b => by
    have hg' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g b p.2) (univ ×ˢ Metric.ball (level b.2) ρa) :=
      (hC b).contDiffOn_point.comp contDiff_snd.contDiffOn fun p hp =>
        hball b (Metric.ball_subset_closedBall hp.2)
    have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * straightWeight (level b.2) ρ p.2 :=
      contDiff_fst.mul ((contDiff_straightWeight _ _).comp contDiff_snd)
    exact ((contDiff_const.sub hw).contDiffOn.mul hg'.fst).prodMk
      ((contDiffOn_const.add ((contDiff_const.sub hw).contDiffOn.mul
        (hg'.snd.fst.sub contDiffOn_const))).prodMk hg'.snd.snd)
  have hFc : ∀ b, ContDiffOn ℝ ∞ (F b) (univ ×ˢ Metric.ball (level b.2) ρa) := fun b => by
    have hm' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => μ b p.2) (univ ×ˢ Metric.ball (level b.2) ρa) :=
      (hC b).contDiffOn_frame.comp contDiff_snd.contDiffOn fun p hp =>
        hball b (Metric.ball_subset_closedBall hp.2)
    have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * straightWeight (level b.2) ρ p.2 :=
      contDiff_fst.mul ((contDiff_straightWeight _ _).comp contDiff_snd)
    exact (((contDiff_const.sub hw).contDiffOn.mul hm'.fst).add hw.contDiffOn).prodMk
      (((contDiff_const.sub hw).contDiffOn.mul hm'.snd.fst).prodMk
        ((contDiff_const.sub hw).contDiffOn.mul hm'.snd.snd))
  have hcentre : ∀ b : Fin S.graph.ribbons × Bool,
      straightWeight (level b.2) ρ (level b.2) = 1 := fun b =>
    straightWeight_eq_one hρp (by rw [sub_self, abs_zero]; positivity)
  let M : WindowMove S Φ W leg :=
    { radius := ρa
      inner := 3 * ρ / 4
      point := P
      frame := F
      pos := fun ℓ _ => x ℓ
      radius_pos := hρa
      radius_lt := hρa3
      inner_lt := by linarith
      legEnd_leg := hleg
      contDiffOn_point := hPc
      contDiffOn_frame := hFc
      still := fun b t s hs h => by
        have hs' := hball b (hcb hs.le)
        obtain ⟨h1, h2⟩ : P b (t, s) = g b s ∧ F b (t, s) = μ b s := by
          rcases h with rfl | h
          · simp [hP, hF, straightPoint, straightFrame]
          · exact hzero b t s h
        rw [h1, h2]
        exact ⟨(hC b).point_eq s hs', (hC b).frame_eq s hs'⟩
      mem := fun b t ht s _ hs => hεW b (hnear b t s ht hs.le).1
      independent := fun b t ht s _ hs => by
        rcases le_or_gt |s - level b.2| ρ with h | h
        · exact (hρ₀w b η hηp ρ hρp (hρw b) t ht s (hcb h)).2.2.2
        · have hev : (fun u => P b (t, u)) =ᶠ[𝓝 s] g b := by
            filter_upwards [((by fun_prop : Continuous fun u : ℝ => |u - level b.2|).tendsto
              s).eventually (eventually_gt_nhds h)] with u hu
            exact (hzero b t u (by linarith)).1
          rw [hev.deriv_eq, (hzero b t s (by linarith)).2]
          exact (hfull b s (hcb hs.le)).2.2
      separate := fun b b' t ht hcc s _ hs s' _ hs' he => by
        have h1 := (hnear b t s ht hs.le).1
        have h2 := (hnear b' t s' ht hs'.le).1
        rw [← he] at h2
        obtain rfl := hεs b b' hcc ((dist_triangle_left _ _ (P b (t, s))).trans_lt (by linarith))
        refine ⟨rfl, (hheight b).1 ?_ ?_ (congrArg (fun v => v.2.2) he)⟩ <;>
          rw [Metric.mem_ball, Real.dist_eq] <;> assumption
      plane := fun b t _ s hsI hs _ hsq => by
        by_contra hne
        have h := (hheight b).2.1 s (by rw [Metric.mem_ball, Real.dist_eq]; exact hs) hsI hne
        have hz : (P b (t, s)).2.2 = (g b s).2.2 := rfl
        simp only [hg0, hcen] at h
        have h3 := hsq.2
        rw [hz] at h3
        cases hb : (leg b).top <;> simp [hb, level, outward] at h <;> linarith [h3.1, h3.2]
      at_end := fun b t _ => by simp [hP, straightPoint, hg0, hcen]
      velocity := fun b t ht => by
        refine ⟨(1 - t) * a b, k b, hk b, ?_⟩
        have hw : HasDerivAt (fun u => t * straightWeight (level b.2) ρ u) 0 (level b.2) := by
          refine (hasDerivAt_const (level b.2) t).congr_of_eventuallyEq ?_
          filter_upwards [Metric.closedBall_mem_nhds (level b.2) (half_pos hρp)] with u hu
          rw [straightWeight_eq_one hρp (by rwa [Metric.mem_closedBall, Real.dist_eq] at hu),
            mul_one]
        have hd : HasDerivAt (g b) (deriv (g b) (level b.2)) (level b.2) :=
          ((((hC b).contDiffOn_point).differentiableOn (by simp)) _
            (Metric.mem_ball_self (hC b).pos) |>.differentiableAt
              (Metric.ball_mem_nhds _ (hC b).pos)).hasDerivAt
        rw [show (fun u => P b (t, u)) = fun u => straightPoint (x (leg b))
            (t * straightWeight (level b.2) ρ u) (g b u) from rfl,
          (hasDerivAt_straightPoint hd hw).deriv]
        simp [hg0, hcen, hg1, hcentre]
      front := fun b t ht => by
        simp only [hF, straightFrame,
          hcentre, mul_one]
        rcases eq_or_lt_of_le ht.1 with rfl | h
        · simpa using hμ0 b
        · nlinarith [hμ0 b, ht.2]
      pos_mem := fun ℓ t _ => hxI ℓ
      pos_strictMono := fun c top t _ => hxm c top
      avoid := fun b t ht s hsI hs r' s' hs' h0 h1 he => by
        rcases (hnear b t s ht hs.le).2 with h | h
        · rw [h, (hC b).point_eq s (hball b (hcb hs.le))] at he
          obtain ⟨rfl, hss⟩ := hS.strand_injective _ _ s hsI s' hs' he
          rcases hss with rfl | ⟨hann, -⟩
          · cases hb : b.2 <;> simp [hb, level] at hs <;> linarith
          · have := S.graph.annular_legEnd (leg b)
            rw [hleg, hann] at this
            exact Bool.noConfusion this
        · exact hηm b _ (Metric.mem_ball.2 h) (mem_iUnion.2 ⟨r', s', ⟨hs', h0, h1⟩, he.symm⟩) }
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨_, _, ρ / 2, fun b s => (g b s).2.2, M.isLoose_shapeAt hS hΦ one,
    M.shapePoints_shapeAt_subset hΦ hSN one, ?_, fun T T' h0 h1 =>
      M.isLooseIsotopic hS hψ hΦ hSN h0 h1⟩
  have hin : ∀ b : Fin S.graph.ribbons × Bool, ∀ s ∈ Metric.ball (level b.2) (ρ / 2),
      s ∈ Metric.ball (level b.2) ρa := fun b =>
    Metric.ball_subset_ball (by linarith)
  have hone : ∀ b : Fin S.graph.ribbons × Bool, ∀ s ∈ Metric.ball (level b.2) (ρ / 2),
      P b (1, s) = (0, x (leg b), (g b s).2.2) ∧ F b (1, s) = (1, 0, 0) := fun b s hs => by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    simp [hP, hF, straightPoint, straightFrame, straightWeight_eq_one hρp hs.le]
  exact
    { pos := half_pos hρp
      lt := by linarith
      contDiffOn := fun b => ((hC b).contDiffOn_point.mono fun s hs =>
        hball b (Metric.ball_subset_closedBall (hin b s hs))).snd.snd
      deriv_pos := fun b s hs => (hfull b s (Metric.ball_subset_closedBall (hin b s hs))).2.1
      height_end := fun b => by simp [hg0, hcen]
      mem := fun b s hs => by
        rw [← (hone b s hs).1]
        exact hεW b (hnear b 1 s one (Metric.mem_closedBall.1
          (Metric.ball_subset_closedBall (hin b s hs)))).1
      height_near := fun b s hs => by
        have h := (hfull b s (Metric.ball_subset_closedBall (hin b s hs))).1
        rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq,
          Real.dist_eq, Real.dist_eq] at h
        exact h.2.2.trans_le hε1
      strand_eq := fun b s hs => by
        show M.strand b.1 (1, s) = _
        rw [M.strand_of_mem (p := (1, s)) (by
          simpa [Metric.mem_ball, Real.dist_eq] using hin b s hs)]
        show Φ _ (P b (1, s)) = _
        rw [(hone b s hs).1]
      framing_eq := fun b s hs => by
        show M.framing b.1 (1, s) = _
        rw [M.framing_of_mem (p := (1, s)) (by
          simpa [Metric.mem_ball, Real.dist_eq] using hin b s hs)]
        show fderiv ℝ (Φ _) (P b (1, s)) (F b (1, s)) = _
        rw [(hone b s hs).1, (hone b s hs).2] }

end StandardForms.SkeinBaseChange

end
