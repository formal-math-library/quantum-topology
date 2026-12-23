/-
The cores of the tails of all coupons of a ribbon diagram, in general position.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Path
import Canon.Lemmas.RibbonGraph.TailExists.Legs

/-!
# The cores of the tails of a ribbon diagram

For a ribbon diagram `D` and an interval `(a, b)` of the centre line of the bottom face that
contains no point of the bottom of `D`, this file takes for every coupon its column on the right
of the legs of its bottom base and a foot in the interval, and produces cores of tails
(`RibbonGraphB.TailExists.core`) that are in general position:
`RibbonGraphB.Diagram.exists_cores`. The cores descend from the bottom bases of the coupons to
the feet, miss the ribbons of the diagram and, below their bases, the squares of all coupons, and
are pairwise disjoint. Their paths of positions step off the squares and descend past them
(`RibbonGraphB.TailExists.IsSquares.exists_corePath`).
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

open TailExists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {A B : Boundary C} (D : Diagram A B)

/-! ### Columns, bases and feet -/

theorem tailColumn_mem (c : Fin D.graph.coupons) : D.tailColumn c ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, -⟩ := D.tailColumn_spec c
  exact ⟨by linarith, by linarith⟩

theorem tailColumn_notMem (c : Fin D.graph.coupons) : D.tailColumn c ∉ D.legPos c false := by
  obtain ⟨h1, -, -, h4⟩ := D.tailColumn_spec c
  intro h
  linarith [h4 _ h]

theorem legX_add_tailGap_le (ℓ : D.graph.Leg) (hℓ : ℓ.top = false) :
    D.legX ℓ + D.tailGap ℓ.coupon ≤ D.tailColumn ℓ.coupon := by
  have h := D.legX_mem_legPos ℓ
  rw [hℓ] at h
  exact ((D.tailColumn_spec ℓ.coupon).2.2.2 _ h).le

/-- The point of the bottom base of the coupon `c` from which its tail hangs. -/
def tailBase (c : Fin D.graph.coupons) : ℝ × ℝ × ℝ :=
  D.plaque c (D.tailColumn c, 0)

theorem base_mem_unitSquare (c : Fin D.graph.coupons) :
    ((D.tailColumn c, 0) : ℝ × ℝ) ∈ unitSquare :=
  ⟨D.tailColumn_mem c, by simp⟩

/-- The foot of the core of the tail of the coupon `c`, in the interval `(a, b)` of the centre
line: the feet divide the interval evenly, in the order of the coupons. -/
def tailFoot (a b : ℝ) (c : Fin D.graph.coupons) : ℝ × ℝ :=
  (1 / 2, a + (b - a) * ((c : ℝ) + 1) / (D.graph.coupons + 1))

/-- The distance between neighbouring feet. -/
def footGap (a b : ℝ) : ℝ :=
  (b - a) / (D.graph.coupons + 1)

variable {D}

theorem footGap_pos {a b : ℝ} (hab : a < b) : 0 < D.footGap a b := by
  unfold footGap
  have : (0 : ℝ) ≤ (D.graph.coupons : ℝ) := Nat.cast_nonneg _
  exact div_pos (by linarith) (by linarith)

theorem tailFoot_snd (a b : ℝ) (c : Fin D.graph.coupons) :
    (D.tailFoot a b c).2 = a + ((c : ℝ) + 1) * D.footGap a b := by
  simp only [tailFoot, footGap]
  ring

/-- The feet keep the distance `footGap` from the ends of the interval. -/
theorem tailFoot_mem {a b : ℝ} (hab : a < b) (c : Fin D.graph.coupons) :
    a + D.footGap a b ≤ (D.tailFoot a b c).2 ∧ (D.tailFoot a b c).2 + D.footGap a b ≤ b := by
  have hg := footGap_pos (D := D) hab
  have hc : ((c : ℕ) : ℝ) + 1 ≤ (D.graph.coupons : ℝ) := by exact_mod_cast c.isLt
  have hc0 : (0 : ℝ) ≤ ((c : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (D.graph.coupons : ℝ) := Nat.cast_nonneg _
  have hb : b = a + ((D.graph.coupons : ℝ) + 1) * D.footGap a b := by
    unfold footGap
    field_simp
    ring
  rw [tailFoot_snd]
  constructor
  · nlinarith
  · nlinarith

/-- Distinct feet are at least `footGap` apart. -/
theorem footGap_le_abs_sub {a b : ℝ} (hab : a < b) {c c' : Fin D.graph.coupons} (h : c ≠ c') :
    D.footGap a b ≤ |(D.tailFoot a b c).2 - (D.tailFoot a b c').2| := by
  have hg := footGap_pos (D := D) hab
  rw [tailFoot_snd, tailFoot_snd]
  have key : ∀ i j : Fin D.graph.coupons, i < j →
      D.footGap a b ≤
        |a + ((i : ℝ) + 1) * D.footGap a b - (a + ((j : ℝ) + 1) * D.footGap a b)| := by
    intro i j hij
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact key c c' h1
  · rw [abs_sub_comm]
    exact key c' c h1

variable (D)

/-! ### The obstacles near the base -/

/-- The obstacles to the tail of the coupon `c` near its base: the ribbons, the squares of the
other coupons and the complement of the open cube. -/
def topObstacle (c : Fin D.graph.coupons) : Set (ℝ × ℝ × ℝ) :=
  (⋃ r, D.strand r '' Icc 0 1) ∪ (⋃ c', ⋃ (_ : c' ≠ c), D.plaque c' '' unitSquare) ∪ openCubeᶜ

theorem isClosed_topObstacle (c : Fin D.graph.coupons) : IsClosed (D.topObstacle c) := by
  refine (IsClosed.union ?_ ?_).union isOpen_openCube'.isClosed_compl
  · exact (isCompact_iUnion fun r =>
      isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed
  · exact isClosed_iUnion_of_finite fun c' => isClosed_iUnion_of_finite fun _ =>
      (isCompact_unitSquare.image (D.plaque_contDiff c').continuous).isClosed

theorem tailBase_notMem_topObstacle (c : Fin D.graph.coupons) :
    D.tailBase c ∉ D.topObstacle c := by
  have hsq := D.base_mem_unitSquare c
  rintro ((h | h) | h)
  · obtain ⟨r, hr⟩ := mem_iUnion.1 h
    obtain ⟨s, hs, hrs⟩ := hr
    exact D.strand_ne_plaque_bottom c (D.tailColumn_mem c) (D.tailColumn_notMem c) r hs hrs
  · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
    obtain ⟨hne, hc''⟩ := mem_iUnion.1 hc'
    obtain ⟨q, hq, hqeq⟩ := hc''
    exact hne (D.plaque_injective c' c q _ hq hsq hqeq).1
  · exact h (D.plaque_mem_openCube c _ hsq)

/-- A ball around the base of the tail of a coupon that misses the obstacles near the base. -/
theorem exists_ball (c : Fin D.graph.coupons) :
    ∃ ρ > 0, ∀ p, dist p (D.tailBase c) < ρ → p ∉ D.topObstacle c := by
  obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 (D.isClosed_topObstacle c).isOpen_compl _
    (D.tailBase_notMem_topObstacle c)
  exact ⟨ρ, hρ, fun p hp => h (Metric.mem_ball.2 hp)⟩

/-- The squares of the coupons of a ribbon diagram are disjoint upward squares in the open cube,
above every positive level under them. -/
theorem isSquares {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hlow : ∀ c, ∀ q ∈ unitSquare, z₀ < (D.plaque c q).2.2) : IsSquares D.plaque z₀ :=
  ⟨D.plaque_contDiff, D.plaque_immersion, D.plaque_upward, D.plaque_injective,
    D.plaque_mem_openCube, hz₀, hlow⟩

/-! ### The cores -/

/-- The depth of the tail of the coupon `c` at the scale `m`. -/
def tailDepth (m : ℝ) (c : Fin D.graph.coupons) : ℝ :=
  coreDepth (D.plaque c) (D.tailColumn c) m

/-- The core of the tail of the coupon `c` at the scale `m`, along the path of positions `Q c`,
pushed by the vector `v c`. -/
def tailCore (m : ℝ) (Q : Fin D.graph.coupons → ℝ → ℝ × ℝ) (v : Fin D.graph.coupons → ℝ × ℝ)
    (c : Fin D.graph.coupons) : ℝ → ℝ × ℝ × ℝ :=
  core (D.plaque c) (D.tailColumn c) m (Q c) (v c)

theorem tailFoot_mem_openSquare {a b : ℝ} (h0 : 0 < a) (hab : a < b) (h1 : b < 1)
    (c : Fin D.graph.coupons) : D.tailFoot a b c ∈ openSquare := by
  have h := tailFoot_mem (D := D) hab c
  have hg := footGap_pos (D := D) hab
  exact ⟨⟨by norm_num [tailFoot], by norm_num [tailFoot]⟩, by linarith, by linarith⟩

/-- **Cores in general position.** Let `(a, b)` be an interval of the centre line of the bottom
face that contains no point of the bottom of the diagram. There are a scale `m`, admissible for
the columns of all coupons, paths of positions `Q`, which follow the columns near the bases and
end at the feet, and pushes `v` such that the cores of the tails

* miss the ribbons of the diagram;
* miss the squares of all coupons below their bases, hence also the continuations of the legs of
  all coupons in their squares, except that the core of a coupon starts on the continuations of
  its own legs;
* are pairwise disjoint;
* lie in the open cube above their feet.

Moreover the prolongation of the square of a coupon below its bottom base, down to `-m`, misses
all squares. -/
theorem exists_cores {a b : ℝ} (h0 : 0 < a) (hab : a < b) (h1 : b < 1)
    (hA : ∀ p ∈ A.pts, ∀ y ∈ Icc a b, p.1 ≠ (1 / 2, y)) :
    ∃ m : ℝ, ∃ Q : Fin D.graph.coupons → ℝ → ℝ × ℝ, ∃ v : Fin D.graph.coupons → ℝ × ℝ,
      (∀ c, IsZone (D.plaque c) (D.tailColumn c) m) ∧
      (∀ c, ContDiff ℝ ∞ (Q c)) ∧
      (∀ c t, -(5 / 2 * m) ≤ t → Q c t = colPos (D.plaque c) (D.tailColumn c) t) ∧
      (∀ c t, t ≤ m - D.tailDepth m c → Q c t = D.tailFoot a b c) ∧
      (∀ c, ∀ t ∈ Icc (-(D.tailDepth m c)) 0, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        D.tailCore m Q v c t ≠ D.strand r s) ∧
      (∀ c c', ∀ t ∈ Ico (-(D.tailDepth m c)) 0,
        D.tailCore m Q v c t ∉ D.plaque c' '' unitSquare) ∧
      (∀ c (ℓ : D.graph.Leg), ∀ t ∈ Icc (-(D.tailDepth m c)) 0, ∀ s ∈ Icc 0 (D.legTimeAt ℓ),
        (ℓ.coupon ≠ c ∨ t < 0) →
          D.tailCore m Q v c t ≠ D.plaque ℓ.coupon (D.legCurveAt ℓ (D.tailColumn ℓ.coupon) s)) ∧
      (∀ c c', c ≠ c' → ∀ t ∈ Icc (-(D.tailDepth m c)) 0, ∀ t' ∈ Icc (-(D.tailDepth m c')) 0,
        D.tailCore m Q v c t ≠ D.tailCore m Q v c' t') ∧
      (∀ c, ∀ t ∈ Ioc (-(D.tailDepth m c)) 0, D.tailCore m Q v c t ∈ openCube) ∧
      ∀ c (q : ℝ × ℝ), q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Ioo (-m) 0 →
        ∀ c', D.plaque c q ∉ D.plaque c' '' unitSquare := by
  obtain ⟨δ, hδ, hδ', hcollar, hplq⟩ := D.exists_bottom_collar
  have hS : IsSquares D.plaque (δ / 2) :=
    D.isSquares (half_pos hδ) fun c q hq => by linarith [hplq c q hq]
  obtain ⟨aT, haT, hbox⟩ := hS.exists_tubeBox
  -- the balls around the bases
  obtain ⟨ρ₀, hρ₀, hball⟩ := exists_pos_forall_finite
    (P := fun (c : Fin D.graph.coupons) ρ =>
      ∀ p, dist p (D.tailBase c) < ρ → p ∉ D.topObstacle c)
    (fun c => by
      obtain ⟨ρ, hρ, h⟩ := D.exists_ball c
      exact ⟨ρ, hρ, fun ρ' _ hle p hp => h p (lt_of_lt_of_le hp hle)⟩)
  have hball' : ∀ c p, dist p (D.tailBase c) < ρ₀ → p ∉ D.topObstacle c :=
    fun c p hp => hball c ρ₀ hρ₀ le_rfl p hp
  -- the zones and the paths of positions
  have hκ : ∀ c, ContDiff ℝ ∞ (D.plaque c) := D.plaque_contDiff
  obtain ⟨m₁, hm₁, hzone⟩ := exists_pos_forall_finite
    (P := fun (c : Fin D.graph.coupons) m =>
      ((∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight (D.plaque c) (D.tailColumn c)) s) ∧
        (∀ s ∈ Icc (-(6 * m)) 0,
          Function.Injective (fderiv ℝ (D.plaque c) (D.tailColumn c, s))) ∧
        (∀ s ∈ Icc (-(6 * m)) 0,
          0 < (horRuling (D.plaque c) (D.tailColumn c) s).1 *
              (horRuling (D.plaque c) (D.tailColumn c) 0).1 +
            (horRuling (D.plaque c) (D.tailColumn c) s).2.1 *
              (horRuling (D.plaque c) (D.tailColumn c) 0).2.1) ∧
        ∀ s ∈ Icc (-(6 * m)) 0,
          dist (D.plaque c (D.tailColumn c, s)) (D.plaque c (D.tailColumn c, 0)) < δ / 8) ∧
      (IsZone (D.plaque c) (D.tailColumn c) m → m ≤ δ / 2 / 2 →
        δ / 2 ≤ coreDepth (D.plaque c) (D.tailColumn c) m - 6 * m →
        ∃ Q : ℝ → ℝ × ℝ, ∃ ε > 0, ContDiff ℝ ∞ Q ∧
          (∀ t, -(5 / 2 * m) ≤ t → Q t = colPos (D.plaque c) (D.tailColumn c) t) ∧
          (∀ t, t ≤ m - coreDepth (D.plaque c) (D.tailColumn c) m → Q t = D.tailFoot a b c) ∧
          (∀ t ∈ Icc (-(4 * m)) 0,
            dist (core (D.plaque c) (D.tailColumn c) m Q 0 t)
              (D.plaque c (D.tailColumn c, 0)) < ρ₀ / 2) ∧
          ∀ v : ℝ × ℝ, ‖v‖ < ε →
            ∀ t ∈ Ioo (-(coreDepth (D.plaque c) (D.tailColumn c) m)) 0,
              core (D.plaque c) (D.tailColumn c) m Q v t ∉ squaresObstacle D.plaque))
    (fun c => by
      obtain ⟨mz, hmz, hz⟩ := exists_zone (hκ c)
        (D.plaque_immersion c _ (D.base_mem_unitSquare c))
        (D.plaque_upward c _ (D.base_mem_unitSquare c)) (show 0 < δ / 8 by positivity)
      obtain ⟨mp, hmp, hp⟩ := hS.exists_corePath c (D.tailColumn_mem c)
        (D.tailFoot_mem_openSquare h0 hab h1 c) (half_pos hρ₀)
      exact ⟨min mz mp, lt_min hmz hmp, fun m hm hle =>
        ⟨hz m hm (hle.trans (min_le_left _ _)), hp m hm (hle.trans (min_le_right _ _))⟩⟩)
  obtain ⟨m, hm, hmm, hmδ, hma⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ m₁ ∧ m ≤ δ / 16 ∧ m ≤ aT :=
    ⟨min m₁ (min (δ / 16) aT), lt_min hm₁ (lt_min (by positivity) haT),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hz := fun c => (hzone c m hm hmm).1
  have hcol4 : ∀ c, 7 * δ / 8 < colHeight (D.plaque c) (D.tailColumn c) (-(4 * m)) := by
    intro c
    have h4 := (hz c).2.2.2 (-(4 * m)) ⟨by linarith, by linarith⟩
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at h4
    have h5 := h4.2.2
    rw [Real.dist_eq, abs_lt] at h5
    have h6 := hplq c _ (D.base_mem_unitSquare c)
    simp only [colHeight]
    linarith [h5.1]
  have hdepth : ∀ c, 7 * m ≤ coreDepth (D.plaque c) (D.tailColumn c) m := by
    intro c
    have := hcol4 c
    simp only [coreDepth]
    linarith
  have hZ : ∀ c, IsZone (D.plaque c) (D.tailColumn c) m :=
    fun c => ⟨hm, (hz c).1, (hz c).2.1, (hz c).2.2.1, hdepth c⟩
  have hpath := fun c => (hzone c m hm hmm).2 (hZ c) (by linarith) (by
    have := hcol4 c
    simp only [coreDepth]
    linarith)
  choose Q ε hε hQc hQtop hQfoot hQnear hQoff using hpath
  obtain ⟨εp, hεp, hεple⟩ := NormalBand.exists_pos_forall_le ε hε
  -- the top of a core lies in the ball around its base
  have htop : ∀ c (v : ℝ × ℝ) t, -(4 * m) ≤ t → t ≤ 0 →
      dist (core (D.plaque c) (D.tailColumn c) m (Q c) v t) (D.tailBase c) < ρ₀ / 2 := by
    intro c v t h1 h2
    rw [core_of_ge hm (Q c) v h1, ← core_of_ge hm (Q c) 0 h1]
    exact hQnear c t ⟨h1, h2⟩
  -- general position
  let γ : Fin D.graph.ribbons ⊕ Fin D.graph.coupons → ℝ → ℝ × ℝ × ℝ :=
    Sum.elim (fun r => D.strand r)
      (fun c => core (D.plaque c) (D.tailColumn c) m (Q c) 0)
  have hγ : ∀ i, Differentiable ℝ (γ i) := by
    rintro (r | c)
    · exact (D.strand_contDiff r).differentiable (by simp)
    · exact (contDiff_core (hκ c) (hQc c) _).differentiable (by simp)
  obtain ⟨v, hv, hv1, hv2⟩ := exists_pushes D.graph.coupons
    (fun c τ => Q c (τ - coreDepth (D.plaque c) (D.tailColumn c) m))
    (fun c τ => pushWeight (D.plaque c) (D.tailColumn c) m
      (τ - coreDepth (D.plaque c) (D.tailColumn c) m))
    (fun c => ((hQc c).differentiable (by simp)).comp (differentiable_id.sub_const _))
    (fun c => (contDiff_pushWeight.differentiable (by simp)).comp
      (differentiable_id.sub_const _)) γ hγ hεp
  have hvε : ∀ c, ‖v c‖ < ε c := fun c => lt_of_lt_of_le (hv c) (hεple c)
  -- a pushed point of a core is on no obstacle
  have hK1 : ∀ c t, m - coreDepth (D.plaque c) (D.tailColumn c) m < t → t < -(4 * m) →
      ∀ i s, core (D.plaque c) (D.tailColumn c) m (Q c) (v c) t ≠ γ i s := by
    intro c t h1 h2 i s heq
    have hheight : (γ i s).2.2 = t + coreDepth (D.plaque c) (D.tailColumn c) m := by
      rw [← heq, core_height, coreHeight_of_le hm h2.le]
    have hne := hv1 c i s
    rw [hheight, add_sub_cancel_right] at hne
    exact hne (pushWeight_pos hm h1 h2).ne' (by rw [← core_of_le hm _ _ h2.le]; exact heq)
  -- a pushed point of a core is not on the lower part of another core
  have hK2 : ∀ c c', c ≠ c' → ∀ t t', t < -(4 * m) → t' ≤ -(4 * m) →
      m - coreDepth (D.plaque c) (D.tailColumn c) m < t →
      core (D.plaque c) (D.tailColumn c) m (Q c) (v c) t ≠
        core (D.plaque c') (D.tailColumn c') m (Q c') (v c') t' := by
    intro c c' hne t t' ht ht' h1 heq
    have hh : t + coreDepth (D.plaque c) (D.tailColumn c) m =
        t' + coreDepth (D.plaque c') (D.tailColumn c') m := by
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
      simpa only [core_height, coreHeight_of_le hm ht.le, coreHeight_of_le hm ht'] using this
    have hne' := hv2 c c' hne (t + coreDepth (D.plaque c) (D.tailColumn c) m)
    rw [add_sub_cancel_right] at hne'
    refine hne' (Or.inl (pushWeight_pos hm h1 ht).ne') ?_
    rw [← core_of_le hm _ _ ht.le, hh, ← core_of_le hm _ _ ht']
    exact heq
  -- the height of the top of a core
  have hhigh : ∀ c t, -(4 * m) ≤ t → t ≤ 0 →
      3 * m ≤ coreHeight (D.plaque c) (D.tailColumn c) m t := by
    intro c t h1 h2
    have hmono := (strictMonoOn_coreHeight hm (hκ c) (hz c).1).monotoneOn
      (show -(4 * m) ∈ Iic (0 : ℝ) from by simp only [mem_Iic]; linarith) (mem_Iic.2 h2) h1
    rw [coreHeight_of_le hm le_rfl] at hmono
    linarith [hdepth c]
  -- the cores miss the squares below their bases
  have hsq : ∀ c c', ∀ t ∈ Ico (-(D.tailDepth m c)) 0,
      D.tailCore m Q v c t ∉ D.plaque c' '' unitSquare := by
    intro c c' t ht hmem
    rcases ht.1.eq_or_lt with he | hlt
    · obtain ⟨q, hq, hqe⟩ := hmem
      have hh : (D.tailCore m Q v c t).2.2 = 0 := by
        rw [tailCore, core_height, coreHeight_of_le hm (by
          rw [← he]
          show -(coreDepth (D.plaque c) (D.tailColumn c) m) ≤ -(4 * m)
          linarith [hdepth c]), ← he]
        exact neg_add_cancel _
      have := hplq c' q hq
      rw [hqe, hh] at this
      linarith
    · exact hQoff c (v c) (hvε c) t ⟨hlt, ht.2⟩ (Or.inl (mem_iUnion.2 ⟨c', hmem⟩))
  refine ⟨m, Q, v, hZ, hQc, hQtop, hQfoot, ?_, hsq, ?_, ?_, ?_, ?_⟩
  · -- the ribbons
    intro c t ht r s hs heq
    rcases le_or_gt (-(4 * m)) t with h4 | h4
    · refine hball' c _ (lt_of_lt_of_le (htop c (v c) t h4 ht.2) (by linarith)) ?_
      exact Or.inl (Or.inl (mem_iUnion.2 ⟨r, s, hs, heq.symm⟩))
    · rcases lt_or_ge (m - coreDepth (D.plaque c) (D.tailColumn c) m) t with h5 | h5
      · exact hK1 c t h5 h4 (Sum.inl r) s heq
      · have hfoot := core_foot hm (hdepth c) (v c) h5 (hQfoot c t h5)
        rw [tailCore, hfoot] at heq
        have hheight : (D.strand r s).2.2 ≤ δ := by
          rw [← heq]
          show t + coreDepth (D.plaque c) (D.tailColumn c) m ≤ δ
          linarith
        obtain ⟨p, hp, hpe⟩ := hcollar r s hs hheight
        have hmem := tailFoot_mem (D := D) hab c
        have hg := footGap_pos (D := D) hab
        refine hA p hp (D.tailFoot a b c).2 ⟨by linarith, by linarith⟩ ?_
        rw [← hpe, ← heq]
        rfl
  · -- the continuations of the legs
    intro c ℓ t ht s hs hor heq
    have hq : D.legCurveAt ℓ (D.tailColumn ℓ.coupon) s ∈ unitSquare :=
      D.legCurveAt_mem_unitSquare ℓ (D.tailColumn_mem ℓ.coupon)
        (fun h => by linarith [D.legX_add_tailGap_le ℓ h, (D.tailColumn_spec ℓ.coupon).1]) hs
    rcases ht.2.eq_or_lt with h0 | hlt
    · have hne : ℓ.coupon ≠ c := hor.resolve_right (by rw [h0]; exact lt_irrefl 0)
      rw [h0, tailCore, core_of_ge' hm (v c) (by linarith) (hQtop c 0 (by linarith))] at heq
      exact hne (D.plaque_injective c ℓ.coupon _ _ (D.base_mem_unitSquare c) hq heq).1.symm
    · exact hsq c ℓ.coupon t ⟨ht.1, hlt⟩ ⟨_, hq, heq.symm⟩
  · -- the cores are disjoint
    intro c c' hne t ht t' ht' heq
    have hheq : coreHeight (D.plaque c) (D.tailColumn c) m t =
        coreHeight (D.plaque c') (D.tailColumn c') m t' :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
    rcases le_or_gt (-(4 * m)) t with h4 | h4
    · rcases le_or_gt (-(4 * m)) t' with h4' | h4'
      · have d1 := htop c (v c) t h4 ht.2
        have d2 := htop c' (v c') t' h4' ht'.2
        have hd : dist (D.tailBase c') (D.tailBase c) < ρ₀ := by
          have htri := dist_triangle (D.tailBase c')
            (core (D.plaque c') (D.tailColumn c') m (Q c') (v c') t') (D.tailBase c)
          rw [dist_comm] at d2
          have d1' : dist (core (D.plaque c') (D.tailColumn c') m (Q c') (v c') t')
              (D.tailBase c) < ρ₀ / 2 := by
            have : core (D.plaque c') (D.tailColumn c') m (Q c') (v c') t' =
                core (D.plaque c) (D.tailColumn c) m (Q c) (v c) t := heq.symm
            rw [this]
            exact d1
          linarith
        exact hball' c _ hd (Or.inl (Or.inr (mem_iUnion.2 ⟨c', mem_iUnion.2
          ⟨hne.symm, _, D.base_mem_unitSquare c', rfl⟩⟩)))
      · rcases lt_or_ge (m - coreDepth (D.plaque c') (D.tailColumn c') m) t' with h5' | h5'
        · refine hK1 c' t' h5' h4' (Sum.inr c) t ?_
          have : core (D.plaque c') (D.tailColumn c') m (Q c') (v c') t' =
              core (D.plaque c) (D.tailColumn c) m (Q c) (v c) t := heq.symm
          rw [this]
          show core (D.plaque c) (D.tailColumn c) m (Q c) (v c) t =
            core (D.plaque c) (D.tailColumn c) m (Q c) 0 t
          rw [core_of_ge hm _ _ h4, core_of_ge hm _ _ h4]
        · have e1 := hhigh c t h4 ht.2
          rw [hheq, coreHeight_of_le hm h4'.le] at e1
          linarith
    · rcases lt_or_ge (m - coreDepth (D.plaque c) (D.tailColumn c) m) t with h5 | h5
      · rcases le_or_gt (-(4 * m)) t' with h4' | h4'
        · refine hK1 c t h5 h4 (Sum.inr c') t' ?_
          have : core (D.plaque c) (D.tailColumn c) m (Q c) (v c) t =
              core (D.plaque c') (D.tailColumn c') m (Q c') (v c') t' := heq
          rw [this]
          show core (D.plaque c') (D.tailColumn c') m (Q c') (v c') t' =
            core (D.plaque c') (D.tailColumn c') m (Q c') 0 t'
          rw [core_of_ge hm _ _ h4', core_of_ge hm _ _ h4']
        · exact hK2 c c' hne t t' h4 h4'.le h5 heq
      · rcases le_or_gt (-(4 * m)) t' with h4' | h4'
        · have e1 := hhigh c' t' h4' ht'.2
          rw [← hheq, coreHeight_of_le hm h4.le] at e1
          linarith
        · rcases lt_or_ge (m - coreDepth (D.plaque c') (D.tailColumn c') m) t' with h5' | h5'
          · exact hK2 c' c hne.symm t' t h4' h4.le h5' heq.symm
          · have f1 := core_foot hm (hdepth c) (v c) h5 (hQfoot c t h5)
            have f2 := core_foot hm (hdepth c') (v c') h5' (hQfoot c' t' h5')
            rw [tailCore, tailCore, f1, f2] at heq
            have hy : (D.tailFoot a b c).2 = (D.tailFoot a b c').2 :=
              congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
            have hgap := footGap_le_abs_sub (D := D) hab hne
            rw [hy, sub_self, abs_zero] at hgap
            linarith [footGap_pos (D := D) hab]
  · -- the cores lie in the open cube
    intro c t ht
    rcases ht.2.eq_or_lt with h0 | hlt
    · rw [h0, tailCore, core_of_ge' hm (v c) (by linarith) (hQtop c 0 (by linarith))]
      exact D.plaque_mem_openCube c _ (D.base_mem_unitSquare c)
    · by_contra hcon
      exact hQoff c (v c) (hvε c) t ⟨ht.1, hlt⟩ (Or.inr hcon)
  · -- the prolongations of the squares
    intro c q hq1 hq2 c' hmem
    have hx : ((q, 0) : (ℝ × ℝ) × ℝ) ∈ tubeBox aT :=
      ⟨⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩, ⟨by linarith [hq2.1], by linarith [hq2.2]⟩⟩,
        ⟨by linarith, haT.le⟩⟩
    have := ((hbox c).1 _ hx (by
      rw [sheetTube_zero]
      exact Or.inl (mem_iUnion.2 ⟨c', hmem⟩))).1
    linarith [this.2.1, hq2.2]

end Diagram

end RibbonGraphB

end
