import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Regions
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The handles as discs times intervals

The handle beyond the band of a ring is the product of the cone over the ring with an interval:
for an edge the interval measures the difference of its two coordinates, for a triangle the
coordinate outside it, on either side.

## Main results

* `Canon.ChainMail.exists_edgeHandleMap`: the handle of an edge as a disc times an interval, the
  band lying over the boundary circle;
* `Canon.ChainMail.exists_triangleHandleMap`: the same for the part beside a triangle below any
  height, the ends lying in the two opposite cells;
* `Canon.ChainMail.disjoint_handle_inl`, `disjoint_triangleSide`: different handles are disjoint.
-/

open Set Metric

noncomputable section

namespace Canon.ChainMail

/-- The cone on a map of the circle, with vertex zero. -/
def coneOn {E : Type*} [SMul ℝ E] (f : Circle → E) (z : ℂ) : E :=
  ‖z‖ • f (Circle.exp z.arg)

theorem continuous_coneOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Circle → E}
    (hf : Continuous f) : Continuous (coneOn f) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
    have h0 : coneOn f 0 = 0 := by simp [coneOn]
    refine continuousAt_of_locally_lipschitz one_pos C fun w _ => ?_
    rw [h0, dist_zero_right, dist_zero_right, coneOn, norm_smul, norm_norm, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _ (mem_range_self _)) (norm_nonneg _)
  · have hd : ContinuousAt (fun w : ℂ => Circle.exp w.arg) z := by
      refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
      refine (ContinuousAt.congr (f := fun w : ℂ => w / (‖w‖ : ℂ))
        (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
          (by simpa using hz)) ?_)
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      show w / (‖w‖ : ℂ) = (Circle.exp w.arg : ℂ)
      rw [Circle.coe_exp, div_eq_iff (by simpa using hw), mul_comm]
      exact (Complex.norm_mul_exp_arg_mul_I w).symm
    exact continuous_norm.continuousAt.smul (hf.continuousAt.comp hd)

/-- The cone on a map at a point of the circle. -/
theorem coneOn_coe {E : Type*} [AddCommGroup E] [Module ℝ E] (f : Circle → E) (z : Circle) :
    coneOn f (z : ℂ) = f z := by
  rw [coneOn, Circle.norm_coe, one_smul, Circle.exp_arg]

theorem eq_of_norm_eq_of_exp_arg_eq {z w : ℂ} (hn : ‖z‖ = ‖w‖)
    (h : ‖z‖ ≠ 0 → Circle.exp z.arg = Circle.exp w.arg) : z = w := by
  rcases eq_or_ne ‖z‖ 0 with h0 | h0
  · rw [norm_eq_zero.1 h0, norm_eq_zero.1 (hn.symm.trans h0)]
  · have h' := congrArg Subtype.val (h h0)
    simp only [Circle.coe_exp] at h'
    rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w, hn, h']

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- A point whose coordinates vanish where those of a point of the complex do lies in the
complex. -/
theorem mem_geometricRealization_of_zero {y : V → ℝ} (x : Space T) (h0 : ∀ u, 0 ≤ y u)
    (h1 : ∑ u, y u = 1) (hz : ∀ u, x.1 u = 0 → y u = 0) :
    y ∈ geometricRealization T.toAbstractSimplicialComplex := by
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
  exact mem_iUnion₂.2 ⟨s, hs, ⟨h0, h1⟩, fun u hu => hz u (hx.2 u hu)⟩

/-- Where two coordinates are the largest, the height is at most `c` when a third one makes up
for them. -/
theorem mem_lowSet_iff_of_pair {x : Space T} {v w : V} (hvw : v ≠ w)
    (hle : ∀ u, u ≠ v → u ≠ w → x.1 u ≤ x.1 v ∧ x.1 u ≤ x.1 w) {c : ℝ} :
    x ∈ lowSet T c ↔ ∃ u, u ≠ v ∧ u ≠ w ∧ x.1 v + x.1 w ≤ c + 2 * x.1 u := by
  refine ⟨fun h => h v w hvw, fun ⟨u, huv, huw, hu⟩ p q hpq => ?_⟩
  have hmax : ∀ y, x.1 y ≤ max (x.1 v) (x.1 w) := fun y => by
    rcases eq_or_ne y v with rfl | h₁
    · exact le_max_left _ _
    rcases eq_or_ne y w with rfl | h₂
    · exact le_max_right _ _
    exact (hle y h₁ h₂).1.trans (le_max_left _ _)
  have hsum : x.1 p + x.1 q ≤ x.1 v + x.1 w := by
    rcases eq_or_ne p v with rfl | hpv
    · rcases eq_or_ne q w with rfl | hqw
      · exact le_rfl
      · linarith [(hle q hpq.symm hqw).2]
    rcases eq_or_ne q v with rfl | hqv
    · rcases eq_or_ne p w with rfl | hpw
      · linarith
      · linarith [(hle p hpv hpw).2]
    rcases eq_or_ne p w with rfl | hpw
    · linarith [(hle q hqv hpq.symm).1]
    rcases eq_or_ne q w with rfl | hqw
    · linarith [(hle p hpv hpw).1]
    linarith [(hle p hpv hpw).1, (hle q hqv hqw).2]
  by_cases hp : u = p
  · subst hp
    rcases eq_or_ne q v with rfl | hqv
    · exact ⟨w, huw.symm, hvw.symm, by linarith [(hle u huv huw).2]⟩
    · exact ⟨v, huv.symm, hqv.symm, by linarith [(hle u huv huw).1]⟩
  by_cases hq : u = q
  · subst hq
    rcases eq_or_ne p v with rfl | hpv
    · exact ⟨w, hvw.symm, huw.symm, by linarith [(hle u huv huw).2]⟩
    · exact ⟨v, hpv.symm, huv.symm, by linarith [(hle u huv huw).1]⟩
  exact ⟨u, hp, hq, by linarith⟩

/-- Where two coordinates are the largest, the height is at least `c` when they outweigh the
others by it. -/
theorem mem_highSet_iff_of_pair {x : Space T} {v w : V} (hvw : v ≠ w)
    (hle : ∀ u, u ≠ v → u ≠ w → x.1 u ≤ x.1 v ∧ x.1 u ≤ x.1 w) {c : ℝ} :
    x ∈ highSet T c ↔ ∀ u, u ≠ v → u ≠ w → c + 2 * x.1 u ≤ x.1 v + x.1 w := by
  refine ⟨fun ⟨a, b, hab, h⟩ u huv huw => ?_, fun h => ⟨v, w, hvw, h⟩⟩
  have hlow : x ∈ lowSet T (x.1 v + x.1 w - 2 * x.1 u) :=
    (mem_lowSet_iff_of_pair hvw hle).2 ⟨u, huv, huw, by linarith⟩
  obtain ⟨y, hy₁, hy₂, hy⟩ := hlow a b hab
  linarith [h y hy₁ hy₂]

/-- The handle of an edge is a disc times an interval, with the ring as the middle circle and
the band over the boundary of the disc. -/
theorem exists_edgeHandleMap (e : T.Simplex 1) {φ : Circle → Space T} (hc : Continuous φ)
    (hi : Function.Injective φ) (hr : range φ = edgeRing T e) :
    ∃ σ : closedBall (0 : ℂ × ℝ) 1 → Space T, Continuous σ ∧ Function.Injective σ ∧
      range σ = handle T (Sum.inl e) ∧
      (∀ p, σ p ∈ lowSet T (1 / 2) ↔ ‖p.1.1‖ = 1) ∧
      (∀ p, (∃ w, σ p ∈ vertexCell T w) ↔ |p.1.2| = 1) ∧
      ∀ (z : Circle) (p : closedBall (0 : ℂ × ℝ) 1), p.1 = ((z : ℂ), 0) → σ p = φ z := by
  have hne : e 0 ≠ e 1 := fun h => zero_ne_one (e.injective h)
  let m : V → ℝ := fun u => if u = e 0 ∨ u = e 1 then 1 / 2 else 0
  let n : V → ℝ := Pi.single (e 0) 1 - Pi.single (e 1) 1
  let g : Circle → V → ℝ := fun θ => (φ θ).1 - m
  let F : ℂ × ℝ → V → ℝ := fun p => m + coneOn g p.1 + (p.2 / 8) • n
  have hm0 : m (e 0) = 1 / 2 := by simp [m]
  have hm1 : m (e 1) = 1 / 2 := by simp [m]
  have hmu : ∀ u, u ≠ e 0 → u ≠ e 1 → m u = 0 := fun u h₀ h₁ => by simp [m, h₀, h₁]
  have hF0 : ∀ p : ℂ × ℝ, F p (e 0) =
      1 / 2 + ‖p.1‖ * ((φ (Circle.exp p.1.arg)).1 (e 0) - 1 / 2) + p.2 / 8 := fun p => by
    simp [F, g, coneOn, n, hm0, hne]
  have hF1 : ∀ p : ℂ × ℝ, F p (e 1) =
      1 / 2 + ‖p.1‖ * ((φ (Circle.exp p.1.arg)).1 (e 0) - 1 / 2) - p.2 / 8 := fun p => by
    have h : φ (Circle.exp p.1.arg) ∈ edgeRing T e := hr ▸ mem_range_self _
    simp [F, g, coneOn, n, hm1, hne.symm, h.1, sub_eq_add_neg]
    ring
  have hFu : ∀ (p : ℂ × ℝ) u, u ≠ e 0 → u ≠ e 1 →
      F p u = ‖p.1‖ * (φ (Circle.exp p.1.arg)).1 u := fun p u h₀ h₁ => by
    simp [F, g, coneOn, n, hmu u h₀ h₁, h₀, h₁]
  have hsum : ∀ p : ℂ × ℝ, ∑ u, F p u = 1 := fun p => by
    have hm : ∑ u, m u = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ {e 0, e 1}) (fun u _ hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        exact hmu u hu.1 hu.2), Finset.sum_pair hne, hm0, hm1]
      norm_num
    have hn : ∑ u, n u = 0 := by simp [n, Finset.sum_sub_distrib]
    simp [F, g, coneOn, Finset.sum_add_distrib, ← Finset.mul_sum, hm, hn,
      Finset.sum_sub_distrib, sum_coord]
  -- the facts about the ring
  have hring : ∀ θ, 1 / 4 ≤ (φ θ).1 (e 0) ∧ (φ θ).1 (e 0) ≤ 1 / 2 ∧
      (∀ u, u ≠ e 0 → u ≠ e 1 → (φ θ).1 u + 1 / 4 ≤ (φ θ).1 (e 0)) ∧
      ∃ u, u ≠ e 0 ∧ u ≠ e 1 ∧ (φ θ).1 u + 1 / 4 = (φ θ).1 (e 0) := fun θ => by
    obtain ⟨h01, hle, u, hu₀, hu₁, hu⟩ := (hr ▸ mem_range_self θ : φ θ ∈ edgeRing T e)
    exact ⟨by linarith [coord_nonneg (φ θ) u], by linarith [coord_add_le hne (φ θ)], hle,
      u, hu₀, hu₁, hu⟩
  have hball : ∀ p : ℂ × ℝ, p ∈ closedBall (0 : ℂ × ℝ) 1 ↔ ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1 := fun p => by
    rw [mem_closedBall_zero_iff, norm_prod_le_iff, Real.norm_eq_abs]
  have hbnd : ∀ p : ℂ × ℝ, p ∈ closedBall (0 : ℂ × ℝ) 1 → 1 / 8 ≤ F p (e 0) ∧ 1 / 8 ≤ F p (e 1) ∧
      ∀ u, u ≠ e 0 → u ≠ e 1 → 0 ≤ F p u ∧ F p u ≤ F p (e 0) ∧ F p u ≤ F p (e 1) := fun p hp => by
    obtain ⟨hp₁, hp₂⟩ := (hball p).1 hp
    obtain ⟨h1, h2, hle, -⟩ := hring (Circle.exp p.1.arg)
    have hr0 := norm_nonneg p.1
    obtain ⟨ht₁, ht₂⟩ := abs_le.1 hp₂
    refine ⟨by rw [hF0]; nlinarith, by rw [hF1]; nlinarith, fun u h₀ h₁ => ?_⟩
    have := hle u h₀ h₁
    have := coord_nonneg (φ (Circle.exp p.1.arg)) u
    rw [hFu p u h₀ h₁, hF0, hF1]
    refine ⟨by positivity, ?_, ?_⟩ <;> nlinarith
  have hmem : ∀ p ∈ closedBall (0 : ℂ × ℝ) 1,
      F p ∈ geometricRealization T.toAbstractSimplicialComplex := fun p hp => by
    obtain ⟨h0, h1, hu⟩ := hbnd p hp
    refine mem_geometricRealization_of_zero (φ (Circle.exp p.1.arg)) (fun u => ?_) (hsum p)
      fun u hz => ?_
    · rcases eq_or_ne u (e 0) with rfl | h₀
      · linarith
      rcases eq_or_ne u (e 1) with rfl | h₁
      · linarith
      exact (hu u h₀ h₁).1
    · have hr' := hring (Circle.exp p.1.arg)
      rcases eq_or_ne u (e 0) with rfl | h₀
      · linarith [hr'.1]
      rcases eq_or_ne u (e 1) with rfl | h₁
      · have h : φ (Circle.exp p.1.arg) ∈ edgeRing T e := hr ▸ mem_range_self _
        linarith [hr'.1, h.1]
      rw [hFu p u h₀ h₁, hz, mul_zero]
  let σ : closedBall (0 : ℂ × ℝ) 1 → Space T := fun p => ⟨F p.1, hmem _ p.2⟩
  have hlow : ∀ p, σ p ∈ lowSet T (1 / 2) ↔ ‖p.1.1‖ = 1 := fun p => by
    obtain ⟨-, -, hu⟩ := hbnd _ p.2
    obtain ⟨hp₁, -⟩ := (hball _).1 p.2
    obtain ⟨h1, h2, hle, u, hu₀, hu₁, hue⟩ := hring (Circle.exp p.1.1.arg)
    rw [mem_lowSet_iff_of_pair hne fun y h₀ h₁ => (hu y h₀ h₁).2]
    show (∃ y, y ≠ e 0 ∧ y ≠ e 1 ∧ F p.1 (e 0) + F p.1 (e 1) ≤ 1 / 2 + 2 * F p.1 y) ↔ _
    constructor
    · rintro ⟨y, hy₀, hy₁, hy⟩
      rw [hF0, hF1, hFu _ y hy₀ hy₁] at hy
      have := hle y hy₀ hy₁
      refine le_antisymm hp₁ ?_
      nlinarith [norm_nonneg p.1.1]
    · intro h
      refine ⟨u, hu₀, hu₁, ?_⟩
      rw [hF0, hF1, hFu _ u hu₀ hu₁, h]
      linarith
  have hends : ∀ p, (∃ w, σ p ∈ vertexCell T w) ↔ |p.1.2| = 1 := fun p => by
    obtain ⟨hp₁, hp₂⟩ := (hball _).1 p.2
    obtain ⟨-, -, hu⟩ := hbnd _ p.2
    obtain ⟨-, -, hle, -⟩ := hring (Circle.exp p.1.1.arg)
    have hle' : ∀ u, u ≠ e 0 → u ≠ e 1 →
        ‖p.1.1‖ * (φ (Circle.exp p.1.1.arg)).1 u + ‖p.1.1‖ / 4 ≤
          ‖p.1.1‖ * (φ (Circle.exp p.1.1.arg)).1 (e 0) := fun u h₀ h₁ => by
      linarith [mul_le_mul_of_nonneg_left (hle u h₀ h₁) (norm_nonneg p.1.1)]
    have hd : F p.1 (e 0) - F p.1 (e 1) = p.1.2 / 4 := by rw [hF0, hF1]; ring
    constructor
    · rintro ⟨w, -, hlead⟩
      have hlead' : ∀ u, u ≠ w → F p.1 u + 1 / 4 ≤ F p.1 w := hlead
      refine le_antisymm hp₂ ?_
      rcases eq_or_ne w (e 0) with rfl | h₀
      · linarith [hlead' _ hne.symm, le_abs_self p.1.2]
      rcases eq_or_ne w (e 1) with rfl | h₁
      · linarith [hlead' _ hne, neg_abs_le p.1.2]
      linarith [hlead' _ h₀.symm, (hu w h₀ h₁).2.1]
    · intro h
      have hhigh : σ p ∈ highSet T (1 / 2) := ⟨e 0, e 1, hne, fun u h₀ h₁ => by
        show 1 / 2 + 2 * F p.1 u ≤ F p.1 (e 0) + F p.1 (e 1)
        rw [hFu _ u h₀ h₁, hF0, hF1]
        linarith [hle' u h₀ h₁]⟩
      rcases (abs_eq zero_le_one).1 h with ht | ht
      · refine ⟨e 0, hhigh, fun u h₀ => ?_⟩
        show F p.1 u + 1 / 4 ≤ F p.1 (e 0)
        rcases eq_or_ne u (e 1) with rfl | h₁
        · linarith
        · rw [hFu _ u h₀ h₁, hF0]; linarith [hle' u h₀ h₁]
      · refine ⟨e 1, hhigh, fun u h₁ => ?_⟩
        show F p.1 u + 1 / 4 ≤ F p.1 (e 1)
        rcases eq_or_ne u (e 0) with rfl | h₀
        · linarith
        · rw [hFu _ u h₀ h₁, hF1]; linarith [hle' u h₀ h₁]
  refine ⟨σ, ?_, ?_, ?_, hlow, hends, fun z p hp => Subtype.ext ?_⟩
  · have hg : Continuous g := (continuous_subtype_val.comp hc).sub continuous_const
    exact (((continuous_const.add ((continuous_coneOn hg).comp continuous_fst)).add
      ((continuous_snd.div_const _).smul continuous_const)).comp
        continuous_subtype_val).subtype_mk _
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have h' : ∀ u, F p u = F q u := fun u => congrFun (congrArg Subtype.val h) u
    have e0 := h' (e 0); have e1 := h' (e 1)
    rw [hF0, hF0] at e0
    rw [hF1, hF1] at e1
    obtain ⟨-, -, hle, u, hu₀, hu₁, hue⟩ := hring (Circle.exp p.1.arg)
    obtain ⟨-, -, hle', u', hu₀', hu₁', hue'⟩ := hring (Circle.exp q.1.arg)
    have eu := h' u; have eu' := h' u'
    rw [hFu p u hu₀ hu₁, hFu q u hu₀ hu₁] at eu
    rw [hFu p u' hu₀' hu₁', hFu q u' hu₀' hu₁'] at eu'
    have hn : ‖p.1‖ = ‖q.1‖ := by
      have hp₁ := congrArg (‖p.1‖ * ·) hue
      have hq₁ := congrArg (‖q.1‖ * ·) hue'
      have hp₂ := mul_le_mul_of_nonneg_left (hle u' hu₀' hu₁') (norm_nonneg p.1)
      have hq₂ := mul_le_mul_of_nonneg_left (hle' u hu₀ hu₁) (norm_nonneg q.1)
      linarith
    refine Subtype.ext (Prod.ext (eq_of_norm_eq_of_exp_arg_eq hn fun h0 => hi (Subtype.ext ?_))
      (by linarith))
    funext y
    refine mul_left_cancel₀ h0 ?_
    have ey := h' y
    rcases eq_or_ne y (e 0) with rfl | h₀
    · rw [← hn] at e0 e1; linarith
    rcases eq_or_ne y (e 1) with rfl | h₁
    · rw [← (hr ▸ mem_range_self _ : φ (Circle.exp p.1.arg) ∈ edgeRing T e).1,
        ← (hr ▸ mem_range_self _ : φ (Circle.exp q.1.arg) ∈ edgeRing T e).1]
      rw [← hn] at e0 e1; linarith
    rw [hFu p y h₀ h₁, hFu q y h₀ h₁, ← hn] at ey
    exact ey
  · ext x
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨hp₁, hp₂⟩ := (hball p).1 hp
      obtain ⟨h1, h2, hle, -⟩ := hring (Circle.exp p.1.arg)
      refine ⟨⟨e 0, e 1, hne, fun u h₀ h₁ => ?_⟩, ?_, fun u h₀ h₁ i => ?_⟩
      · show 1 / 2 + 2 * F p u ≤ F p (e 0) + F p (e 1)
        rw [hFu p u h₀ h₁, hF0, hF1]
        nlinarith [hle u h₀ h₁, norm_nonneg p.1]
      · show |F p (e 0) - F p (e 1)| ≤ 1 / 4
        rw [hF0, hF1, abs_le]
        obtain ⟨ht₁, ht₂⟩ := abs_le.1 hp₂
        constructor <;> linarith
      · obtain ⟨-, -, hu⟩ := hbnd p hp
        match i with
        | 0 => exact (hu u h₀ h₁).2.1
        | 1 => exact (hu u h₀ h₁).2.2
    · rintro ⟨hhigh, hd, hside⟩
      obtain ⟨hd₁, hd₂⟩ := abs_le.1 hd
      have hpair := (mem_highSet_iff_of_pair hne
        fun y h₀ h₁ => ⟨hside y h₀ h₁ 0, hside y h₀ h₁ 1⟩).1 hhigh
      have hn : ∀ p : ℂ × ℝ, ∀ h : p ∈ closedBall (0 : ℂ × ℝ) 1, F p = x.1 → σ ⟨p, h⟩ = x :=
        fun p h hp => Subtype.ext hp
      by_cases hz : ∀ u, u ≠ e 0 → u ≠ e 1 → x.1 u = 0
      · -- the point lies on the edge
        have h2 : x.1 (e 0) + x.1 (e 1) = 1 := by
          rw [← sum_coord x, ← Finset.sum_pair hne]
          exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            exact hz u hu.1 hu.2
        refine ⟨⟨(0, 4 * (x.1 (e 0) - x.1 (e 1))), (hball _).2 ⟨by simp, abs_le.2 ⟨?_, ?_⟩⟩⟩,
          hn _ _ (funext fun u => ?_)⟩
        · linarith
        · linarith
        rcases eq_or_ne u (e 0) with rfl | h₀
        · rw [hF0, norm_zero]; linarith
        rcases eq_or_ne u (e 1) with rfl | h₁
        · rw [hF1, norm_zero]; linarith
        rw [hFu _ u h₀ h₁, norm_zero, zero_mul, hz u h₀ h₁]
      push Not at hz
      obtain ⟨u₀, h₀₀, h₀₁, hu₀⟩ := hz
      obtain ⟨u, hu, humax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun y => y ≠ e 0 ∧ y ≠ e 1) x.1
        ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀₀, h₀₁⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp] at hu humax
      have hm : 0 < x.1 u := ((coord_nonneg x u₀).lt_of_ne' hu₀).trans_le (humax u₀ h₀₀ h₀₁)
      let a := (x.1 (e 0) + x.1 (e 1)) / 2
      let r := 4 * (1 / 2 - a + x.1 u)
      have ha := coord_add_le hne x
      have hr0 : 0 < r := by simp only [r, a]; linarith
      have hr1 : r ≤ 1 := by
        have := hpair u hu.1 hu.2
        simp only [r, a]; linarith
      have hA : 1 / 2 + (a - 1 / 2) / r = x.1 u / r + 1 / 4 := by
        field_simp
        simp only [r]
        ring
      let y : V → ℝ := fun w => if w = e 0 ∨ w = e 1 then 1 / 2 + (a - 1 / 2) / r else x.1 w / r
      have hy0 : y (e 0) = 1 / 2 + (a - 1 / 2) / r := by simp [y]
      have hy1 : y (e 1) = 1 / 2 + (a - 1 / 2) / r := by simp [y]
      have hyu : ∀ w, w ≠ e 0 → w ≠ e 1 → y w = x.1 w / r := fun w h₀ h₁ => by simp [y, h₀, h₁]
      have hycases : ∀ w, w = e 0 ∨ w = e 1 ∨ (w ≠ e 0 ∧ w ≠ e 1) := fun w => by tauto
      have hysum : ∑ w, y w = 1 := by
        have hsplit := fun f : V → ℝ => (Finset.sum_sdiff (f := f)
          (Finset.subset_univ {e 0, e 1})).symm
        have hrest : ∑ w ∈ Finset.univ \ {e 0, e 1}, y w =
            (∑ w ∈ Finset.univ \ {e 0, e 1}, x.1 w) / r := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun w hw => by
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            exact hyu w hw.2.1 hw.2.2
        have hs := hsplit x.1
        rw [sum_coord, Finset.sum_pair hne] at hs
        rw [hsplit, hrest, Finset.sum_pair hne, hy0, hy1]
        field_simp
        simp only [a] at *
        linarith
      have hypos : ∀ w, 0 ≤ y w := fun w => by
        rcases hycases w with rfl | rfl | ⟨h₀, h₁⟩
        · rw [hy0, hA]; positivity
        · rw [hy1, hA]; positivity
        · rw [hyu w h₀ h₁]; exact div_nonneg (coord_nonneg x w) hr0.le
      have hyT : y ∈ geometricRealization T.toAbstractSimplicialComplex := by
        refine mem_geometricRealization_of_zero x hypos hysum fun w hw => ?_
        have := hpair u hu.1 hu.2
        rcases hycases w with rfl | rfl | ⟨h₀, h₁⟩
        · linarith
        · linarith
        · rw [hyu w h₀ h₁, hw, zero_div]
      obtain ⟨θ, hθ⟩ : (⟨y, hyT⟩ : Space T) ∈ range φ := by
        rw [hr]
        refine ⟨hy0.trans hy1.symm, fun w h₀ h₁ => ?_, u, hu.1, hu.2, ?_⟩
        · show y w + 1 / 4 ≤ y (e 0)
          rw [hyu w h₀ h₁, hy0, hA]
          gcongr
          exact humax w h₀ h₁
        · show y u + 1 / 4 = y (e 0)
          rw [hyu u hu.1 hu.2, hy0, hA]
      have hnr : ‖(r : ℂ) * θ‖ = r := by simp [abs_of_pos hr0, Circle.norm_coe]
      have harg : Circle.exp ((r : ℂ) * θ).arg = θ := by
        rw [Complex.arg_real_mul _ hr0, Circle.exp_arg]
      refine ⟨⟨((r : ℂ) * θ, 4 * (x.1 (e 0) - x.1 (e 1))),
        (hball _).2 ⟨hnr.trans_le hr1, abs_le.2 ⟨?_, ?_⟩⟩⟩, hn _ _ (funext fun w => ?_)⟩
      · linarith
      · linarith
      have hyθ : (φ θ).1 = y := congrArg Subtype.val hθ
      rcases hycases w with rfl | rfl | ⟨h₀, h₁⟩
      · rw [hF0, hnr, harg, hyθ, hy0]; field_simp; ring
      · rw [hF1, hnr, harg, hyθ, hy0]; field_simp; ring
      · rw [hFu _ w h₀ h₁, hnr, harg, hyθ, hyu w h₀ h₁, mul_div_cancel₀ _ hr0.ne']
  · show F p.1 = _
    rw [hp]
    simp [F, coneOn_coe, g]

/-- Beside a triangle at most one coordinate outside it is positive. -/
theorem eq_zero_or_eq_zero_of_mem_triangleSide {s : T.Simplex 2} {δ : ℝ} {x : Space T}
    (hx : x ∈ triangleSide T δ s) {u w : V} (hu : u ∉ s.vertices) (hw : w ∉ s.vertices)
    (huw : u ≠ w) : x.1 u = 0 ∨ x.1 w = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨f, hf, hsupp⟩ := exists_support x
  have hu' : 0 < x.1 u := (coord_nonneg x u).lt_of_ne' hc.1
  have hw' : 0 < x.1 w := (coord_nonneg x w).lt_of_ne' hc.2
  have h5 : insert u (insert w s.vertices) ⊆ f := fun y hy => (hsupp y).2 (by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hu'
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hw'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact hu'.trans_le ((hx u hu).2 i))
  have h := Finset.card_le_card h5
  rw [Finset.card_insert_of_notMem (by simp [huw, hu]), Finset.card_insert_of_notMem hw,
    OrderedSimplicialComplex.Simplex.card_vertices] at h
  have := T.isSingularManifold.card_le f hf
  omega

/-- Beside a triangle a positive coordinate outside it is that of an opposite vertex. -/
theorem mem_linkVertices_of_mem_triangleSide {s : T.Simplex 2} {δ : ℝ} {x : Space T}
    (hx : x ∈ triangleSide T δ s) {u : V} (hu : u ∉ s.vertices) (hpos : x.1 u ≠ 0) :
    u ∈ SimplicialComplex.linkVertices T.toAbstractSimplicialComplex s.vertices := by
  obtain ⟨f, hf, hsupp⟩ := exists_support x
  have hu' : 0 < x.1 u := (coord_nonneg x u).lt_of_ne' hpos
  refine ⟨hu, (T.isRelLowerSet_faces hf).2 (fun y hy => (hsupp y).2 ?_)
    (Finset.insert_nonempty _ _)⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hu'
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact hu'.trans_le ((hx u hu).2 i)

/-- The height beside a triangle, in terms of its three coordinates. -/
theorem mem_lowSet_highSet_iff_of_triangle {s : T.Simplex 2} {x : Space T}
    (hle : ∀ u, u ∉ s.vertices → ∀ i, x.1 u ≤ x.1 (s i))
    (hone : ∀ u w, u ∉ s.vertices → w ∉ s.vertices → u ≠ w → x.1 u = 0 ∨ x.1 w = 0) {c : ℝ} :
    (x ∈ lowSet T c ↔ ∀ k, ∑ i, x.1 (s i) - 3 * x.1 (s k) ≤ c) ∧
      (x ∈ highSet T c ↔ ∃ k, c ≤ ∑ i, x.1 (s i) - 3 * x.1 (s k)) := by
  have three : ∀ k m : Fin 3, m = k ∨ m = k + 1 ∨ m = k + 2 := by decide
  have hsum : ∀ k, ∑ i, x.1 (s i) = x.1 (s k) + x.1 (s (k + 1)) + x.1 (s (k + 2)) := fun k => by
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  have hd : ∀ k : Fin 3, s (k + 1) ≠ s (k + 2) := fun k h =>
    (by decide : ∀ l : Fin 3, l + 1 ≠ l + 2) k (s.injective h)
  have hmem : ∀ {u} (k : Fin 3), u ≠ s (k + 1) → u ≠ s (k + 2) → x.1 u ≤ x.1 (s k) := by
    intro u k h₁ h₂
    by_cases hu : u ∈ s.vertices
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
      rcases three k m with rfl | rfl | rfl
      exacts [le_rfl, absurd rfl h₁, absurd rfl h₂]
    · exact hle u hu k
  have hL : ∀ p r, p ≠ r → ∀ k, s k ≠ p → s k ≠ r →
      x.1 p + x.1 r ≤ x.1 (s (k + 1)) + x.1 (s (k + 2)) := by
    intro p r hpr k hp hr
    by_cases hps : p ∈ s.vertices
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hps
      rcases three k m with rfl | rfl | rfl
      · exact absurd rfl hp
      all_goals
        by_cases hrs : r ∈ s.vertices
        · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hrs
          rcases three k l with rfl | rfl | rfl
          all_goals first | exact absurd rfl hr | exact absurd rfl hpr | linarith
        · linarith [hle r hrs (k + 1), hle r hrs (k + 2)]
    · by_cases hrs : r ∈ s.vertices
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hrs
        rcases three k l with rfl | rfl | rfl
        all_goals first | exact absurd rfl hr | linarith [hle p hps (k + 1), hle p hps (k + 2)]
      · rcases hone p r hps hrs hpr with h | h
        · linarith [hle r hrs (k + 1), coord_nonneg x (s (k + 2))]
        · linarith [hle p hps (k + 1), coord_nonneg x (s (k + 2))]
  refine ⟨⟨fun h k => ?_, fun h p r hpr => ?_⟩, ⟨fun ⟨p, r, hpr, h⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · obtain ⟨u, h₁, h₂, hu⟩ := h _ _ (hd k)
    linarith [hmem k h₁ h₂, hsum k]
  · obtain ⟨k, hk⟩ := exists_notMem s (B := {p, r}) Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨s k, hk.1, hk.2, by linarith [hL p r hpr k hk.1 hk.2, hsum k, h k]⟩
  · obtain ⟨k, hk⟩ := exists_notMem s (B := {p, r}) Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, by linarith [hL p r hpr k hk.1 hk.2, hsum k, h _ hk.1 hk.2]⟩
  · exact ⟨_, _, hd k, fun u h₁ h₂ => by linarith [hmem k h₁ h₂, hsum k]⟩

/-- The part beside a triangle below a height is a disc times an interval, a copy of the cone over
the ring, with the band over the boundary of the disc and the interval's ends at the two
opposite cells. -/
theorem exists_triangleHandleMap (s : T.Simplex 2) {φ : Circle → Space T} (hc : Continuous φ)
    (hi : Function.Injective φ) (hr : range φ = triangleRing T s) {c δ : ℝ} (hc0 : 0 < c)
    (hδ : 0 < δ) (hcδ : 4 * δ + c ≤ 1) :
    ∃ σ : closedBall (0 : ℂ × ℝ) 1 → Space T, Continuous σ ∧ Function.Injective σ ∧
      range σ = lowSet T c ∩ triangleSide T δ s ∧
      (∀ p, σ p ∈ highSet T c ↔ ‖p.1.1‖ = 1) ∧
      ∀ p, (∃ t : T.Simplex 3, ∀ i, δ ≤ (σ p).1 (t i)) ↔ |p.1.2| = 1 := by
  obtain ⟨a, b, hab, hlink⟩ :=
    ncard_eq_two.1 (T.isSingularManifold.triangle_link s.vertices s.2.2 s.card_vertices)
  obtain ⟨ha, hfa⟩ : a ∈ SimplicialComplex.linkVertices T.toAbstractSimplicialComplex s.vertices :=
    hlink.symm ▸ mem_insert a _
  obtain ⟨hb, hfb⟩ : b ∈ SimplicialComplex.linkVertices T.toAbstractSimplicialComplex s.vertices :=
    hlink.symm ▸ mem_insert_of_mem a rfl
  have hsne : ∀ i, s i ∈ s.vertices := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let m : V → ℝ := fun u => if u ∈ s.vertices then 1 / 3 else 0
  let g : Circle → V → ℝ := fun θ => (5 * c / 3) • ((φ θ).1 - m)
  let F : ℂ × ℝ → V → ℝ := fun p => m + coneOn g p.1 +
    (max p.2 0 * δ) • (Pi.single a 1 - m) + (max (-p.2) 0 * δ) • (Pi.single b 1 - m)
  have hms : ∀ i, m (s i) = 1 / 3 := fun i => by simp [m, hsne i]
  have hmu : ∀ u, u ∉ s.vertices → m u = 0 := fun u hu => by simp [m, hu]
  have hsne' : ∀ {u}, u ∉ s.vertices → ∀ i, s i ≠ u := fun hu i h => hu (h ▸ hsne i)
  have hring : ∀ θ, (∀ u, u ∉ s.vertices → (φ θ).1 u = 0) ∧ (∀ i, 2 / 15 ≤ (φ θ).1 (s i)) ∧
      ∃ i, (φ θ).1 (s i) = 2 / 15 := fun θ =>
    (hr ▸ mem_range_self θ : φ θ ∈ triangleRing T s)
  have hFs : ∀ (p : ℂ × ℝ) i, F p (s i) = 1 / 3 +
      ‖p.1‖ * (5 * c / 3) * ((φ (Circle.exp p.1.arg)).1 (s i) - 1 / 3) -
        (max p.2 0 + max (-p.2) 0) * δ / 3 := fun p i => by
    simp [F, g, coneOn, hms, hsne' ha i, hsne' hb i, -max_zero_add_max_neg_zero_eq_abs_self]
    ring
  have hFa : ∀ p : ℂ × ℝ, F p a = max p.2 0 * δ := fun p => by
    simp [F, g, coneOn, hmu a ha, (hring _).1 a ha, hab]
  have hFb : ∀ p : ℂ × ℝ, F p b = max (-p.2) 0 * δ := fun p => by
    simp [F, g, coneOn, hmu b hb, (hring _).1 b hb, hab.symm]
  have hFu : ∀ (p : ℂ × ℝ) u, u ∉ s.vertices → u ≠ a → u ≠ b → F p u = 0 := fun p u hu h₁ h₂ => by
    simp [F, g, coneOn, hmu u hu, (hring _).1 u hu, h₁, h₂]
  have hmsum : ∑ u, m u = 1 := by
    simp [m, OrderedSimplicialComplex.Simplex.card_vertices]
  have hsum : ∀ p : ℂ × ℝ, ∑ u, F p u = 1 := fun p => by
    simp [F, g, coneOn, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_coord, hmsum]
  have hball : ∀ p : ℂ × ℝ, p ∈ closedBall (0 : ℂ × ℝ) 1 ↔ ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1 := fun p => by
    rw [mem_closedBall_zero_iff, norm_prod_le_iff, Real.norm_eq_abs]
  have hq : ∀ t : ℝ, max t 0 + max (-t) 0 = |t| ∧ max t 0 - max (-t) 0 = t := fun t => by
    rcases le_total t 0 with h | h
    · simp [h, abs_of_nonpos h]
    · simp [h, abs_of_nonneg h]
  have hpos : ∀ t : ℝ, max t 0 = 0 ∨ max (-t) 0 = 0 := fun t => by
    rcases le_total t 0 with h | h
    · exact Or.inl (max_eq_right h)
    · exact Or.inr (max_eq_right (neg_nonpos.2 h))
  have hbnd : ∀ p : ℂ × ℝ, p ∈ closedBall (0 : ℂ × ℝ) 1 →
      (∀ u, 0 ≤ F p u) ∧ ∀ u, u ∉ s.vertices → F p u ≤ δ ∧ ∀ i, F p u ≤ F p (s i) := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := (hball p).1 hp
    have h16 : ∀ u, u ∉ s.vertices → 0 ≤ F p u ∧ F p u ≤ δ := fun u hu => by
      have := (hq p.2).1
      have := le_max_right p.2 0; have := le_max_right (-p.2) 0
      rcases eq_or_ne u a with rfl | h₁
      · rw [hFa]; constructor <;> nlinarith
      rcases eq_or_ne u b with rfl | h₂
      · rw [hFb]; constructor <;> nlinarith
      rw [hFu p u hu h₁ h₂]; exact ⟨le_rfl, hδ.le⟩
    have hs : ∀ i, δ ≤ F p (s i) := fun i => by
      have h := (hring (Circle.exp p.1.arg)).2.1 i
      have := mul_le_mul_of_nonneg_left (a := ‖p.1‖ * c) (sub_le_sub_right h (1 / 3))
        (mul_nonneg (norm_nonneg _) hc0.le)
      have := mul_le_mul_of_nonneg_right hp₁ hc0.le
      have := mul_le_mul_of_nonneg_right hp₂ hδ.le
      rw [hFs, (hq p.2).1]
      linarith
    refine ⟨fun u => ?_, fun u hu => ⟨(h16 u hu).2, fun i => (h16 u hu).2.trans (hs i)⟩⟩
    by_cases hu : u ∈ s.vertices
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact hδ.le.trans (hs i)
    · exact (h16 u hu).1
  have hmem : ∀ p ∈ closedBall (0 : ℂ × ℝ) 1,
      F p ∈ geometricRealization T.toAbstractSimplicialComplex := fun p hp => by
    rcases hpos p.2 with h | h
    · refine mem_iUnion₂.2 ⟨_, hfb, ⟨(hbnd p hp).1, hsum p⟩, fun u hu => ?_⟩
      simp only [Finset.mem_insert, not_or] at hu
      rcases eq_or_ne u a with rfl | h₁
      · rw [hFa, h, zero_mul]
      · exact hFu p u hu.2 h₁ hu.1
    · refine mem_iUnion₂.2 ⟨_, hfa, ⟨(hbnd p hp).1, hsum p⟩, fun u hu => ?_⟩
      simp only [Finset.mem_insert, not_or] at hu
      rcases eq_or_ne u b with rfl | h₂
      · rw [hFb, h, zero_mul]
      · exact hFu p u hu.2 hu.1 h₂
  let σ : closedBall (0 : ℂ × ℝ) 1 → Space T := fun p => ⟨F p.1, hmem _ p.2⟩
  have hcrit : ∀ (p : closedBall (0 : ℂ × ℝ) 1) {d : ℝ},
      (σ p ∈ lowSet T d ↔
        ∀ k, ‖p.1.1‖ * (5 * c / 3) * (1 - 3 * (φ (Circle.exp p.1.1.arg)).1 (s k)) ≤ d) ∧
      (σ p ∈ highSet T d ↔
        ∃ k, d ≤ ‖p.1.1‖ * (5 * c / 3) * (1 - 3 * (φ (Circle.exp p.1.1.arg)).1 (s k))) := by
    intro p d
    have hside : σ p ∈ triangleSide T δ s := (hbnd _ p.2).2
    have hval : ∀ k, ∑ i, (σ p).1 (s i) - 3 * (σ p).1 (s k) =
        ‖p.1.1‖ * (5 * c / 3) * (1 - 3 * (φ (Circle.exp p.1.1.arg)).1 (s k)) := fun k => by
      have h3 : (φ (Circle.exp p.1.1.arg)).1 (s 0) + (φ (Circle.exp p.1.1.arg)).1 (s 1) +
          (φ (Circle.exp p.1.1.arg)).1 (s 2) = 1 := by
        have h := sum_coord (φ (Circle.exp p.1.1.arg))
        rw [← Finset.sum_subset (Finset.subset_univ s.vertices) fun v _ hv => (hring _).1 v hv,
          OrderedSimplicialComplex.Simplex.vertices,
          Finset.sum_image fun i _ j _ e => s.injective e, Fin.sum_univ_three] at h
        exact h
      have := congrArg (‖p.1.1‖ * (5 * c / 3) * ·) h3
      show ∑ i, F p.1 (s i) - 3 * F p.1 (s k) = _
      rw [Fin.sum_univ_three]
      simp only [hFs] at this ⊢
      linarith
    have := mem_lowSet_highSet_iff_of_triangle (c := d) (fun u hu => (hside u hu).2)
      fun _ _ => eq_zero_or_eq_zero_of_mem_triangleSide hside
    simpa only [hval] using this
  have hhigh : ∀ p, σ p ∈ highSet T c ↔ ‖p.1.1‖ = 1 := fun p => by
    obtain ⟨hp₁, -⟩ := (hball _).1 p.2
    obtain ⟨-, hle, i, hi'⟩ := hring (Circle.exp p.1.1.arg)
    rw [(hcrit p).2]
    constructor
    · rintro ⟨k, hk⟩
      refine le_antisymm hp₁ ?_
      have h := mul_le_mul_of_nonneg_left (hle k) (mul_nonneg (norm_nonneg p.1.1) hc0.le)
      by_contra hlt
      have := mul_lt_mul_of_pos_right (not_le.1 hlt) hc0
      linarith
    · intro h
      exact ⟨i, le_of_eq (by rw [h, hi']; ring)⟩
  refine ⟨σ, ?_, ?_, ?_, hhigh, fun p => ?_⟩
  · have hg : Continuous g :=
      ((continuous_subtype_val.comp hc).sub (continuous_const (y := m))).const_smul (5 * c / 3)
    exact ((((continuous_const.add ((continuous_coneOn hg).comp continuous_fst)).add
      (((continuous_snd.max continuous_const).mul continuous_const).smul continuous_const)).add
      (((continuous_snd.neg.max continuous_const).mul continuous_const).smul continuous_const)).comp
        continuous_subtype_val).subtype_mk _
  · rintro ⟨p, hp⟩ ⟨q, hq'⟩ h
    have h' : ∀ u, F p u = F q u := fun u => congrFun (congrArg Subtype.val h) u
    have eA := h' a; have eB := h' b
    rw [hFa, hFa] at eA
    rw [hFb, hFb] at eB
    have ht : p.2 = q.2 := by
      linarith [(hq p.2).2, (hq q.2).2, mul_right_cancel₀ hδ.ne' eA, mul_right_cancel₀ hδ.ne' eB]
    have hs : ∀ i, ‖p.1‖ * ((φ (Circle.exp p.1.arg)).1 (s i) - 1 / 3) =
        ‖q.1‖ * ((φ (Circle.exp q.1.arg)).1 (s i) - 1 / 3) := fun i => by
      have := h' (s i)
      rw [hFs, hFs, ht] at this
      exact mul_left_cancel₀ (show 5 * c / 3 ≠ 0 by positivity) (by linarith)
    obtain ⟨-, hle, i, hi₁⟩ := hring (Circle.exp p.1.arg)
    obtain ⟨-, hle', j, hj₁⟩ := hring (Circle.exp q.1.arg)
    have hn : ‖p.1‖ = ‖q.1‖ := by
      have ei := hs i; have ej := hs j
      rw [hi₁] at ei
      rw [hj₁] at ej
      have := mul_le_mul_of_nonneg_left (hle j) (norm_nonneg p.1)
      have := mul_le_mul_of_nonneg_left (hle' i) (norm_nonneg q.1)
      linarith
    refine Subtype.ext (Prod.ext (eq_of_norm_eq_of_exp_arg_eq hn fun h0 => hi (Subtype.ext ?_)) ht)
    funext u
    by_cases hu : u ∈ s.vertices
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      have := hs k
      rw [← hn] at this
      have := mul_left_cancel₀ h0 this
      show (φ (Circle.exp p.1.arg)).1 (s k) = (φ (Circle.exp q.1.arg)).1 (s k)
      linarith
    · rw [(hring _).1 u hu, (hring _).1 u hu]
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨(hcrit p).1.2 fun k => ?_, (hbnd _ p.2).2⟩
      obtain ⟨hp₁, -⟩ := (hball _).1 p.2
      have := mul_le_mul_of_nonneg_left ((hring (Circle.exp p.1.1.arg)).2.1 k)
        (mul_nonneg (norm_nonneg p.1.1) hc0.le)
      have := mul_le_mul_of_nonneg_right hp₁ hc0.le
      linarith
    · rintro ⟨hlow, hside⟩
      have hz : ∀ u, u ∉ s.vertices → u ≠ a → u ≠ b → x.1 u = 0 := fun u hu h₁ h₂ => by
        by_contra hne
        exact ((Set.ext_iff.1 hlink u).1 (mem_linkVertices_of_mem_triangleSide hside hu hne)).elim
          h₁ h₂
      have hzab := eq_zero_or_eq_zero_of_mem_triangleSide hside ha hb hab
      have hk := (mem_lowSet_highSet_iff_of_triangle (fun u hu => (hside u hu).2)
        fun _ _ => eq_zero_or_eq_zero_of_mem_triangleSide hside).1.1 hlow
      have hS : ∑ i, x.1 (s i) = 1 - x.1 a - x.1 b := by
        have h := sum_coord x
        have h2 : ∑ u ∈ s.verticesᶜ, x.1 u = x.1 a + x.1 b := by
          rw [← Finset.sum_pair hab]
          refine (Finset.sum_subset (fun u hu => ?_) fun u hu hu' => ?_).symm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> exact Finset.mem_compl.2 (by assumption)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
            exact hz u (Finset.mem_compl.1 hu) hu'.1 hu'.2
        rw [← Finset.sum_add_sum_compl s.vertices, h2, OrderedSimplicialComplex.Simplex.vertices,
          Finset.sum_image fun i _ j _ e => s.injective e] at h
        linarith
      rw [hS] at hk
      let d : Fin 3 → ℝ := fun i => x.1 (s i) - (1 - x.1 a - x.1 b) / 3
      have hd : d 0 + d 1 + d 2 = 0 := by
        rw [Fin.sum_univ_three] at hS
        simp only [d]; linarith
      obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
      have hj' : ∀ i, d j ≤ d i := fun i => hj i (Finset.mem_univ _)
      let r := -3 * d j / c
      have hr0 : 0 ≤ r := div_nonneg (by linarith [hj' 0, hj' 1, hj' 2]) hc0.le
      have hr1 : r ≤ 1 := by
        rw [div_le_one hc0]; simp only [d]; linarith [hk j]
      have h16a := (hside a ha).1; have h16b := (hside b hb).1
      have hta : |(x.1 a - x.1 b) / δ| ≤ 1 := by
        rw [abs_div, abs_of_pos hδ, div_le_one hδ, abs_le]
        constructor <;> linarith [coord_nonneg x a, coord_nonneg x b]
      have hmax : max ((x.1 a - x.1 b) / δ) 0 = x.1 a / δ ∧
          max (-((x.1 a - x.1 b) / δ)) 0 = x.1 b / δ := by
        have := div_nonneg (coord_nonneg x a) hδ.le
        have := div_nonneg (coord_nonneg x b) hδ.le
        rcases hzab with h | h <;> rw [h]
        · exact ⟨by rw [zero_sub, neg_div, zero_div, max_eq_right (by linarith)],
            by rw [zero_sub, neg_div, neg_neg, max_eq_left (by linarith)]⟩
        · exact ⟨by rw [sub_zero, max_eq_left (by linarith)],
            by rw [sub_zero, zero_div, max_eq_right (by linarith)]⟩
      suffices h : ∃ z : ℂ, ‖z‖ ≤ 1 ∧
          ∀ i, ‖z‖ * (5 * c / 3) * ((φ (Circle.exp z.arg)).1 (s i) - 1 / 3) = d i by
        obtain ⟨z, hz₁, hzd⟩ := h
        refine ⟨⟨(z, (x.1 a - x.1 b) / δ), (hball _).2 ⟨hz₁, hta⟩⟩,
          Subtype.ext (funext fun u => ?_)⟩
        show F _ u = x.1 u
        by_cases hu : u ∈ s.vertices
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
          rw [hFs, hzd, hmax.1, hmax.2, add_mul, div_mul_cancel₀ _ hδ.ne',
            div_mul_cancel₀ _ hδ.ne']
          simp only [d]; ring
        rcases eq_or_ne u a with rfl | h₁
        · rw [hFa, hmax.1, div_mul_cancel₀ _ hδ.ne']
        rcases eq_or_ne u b with rfl | h₂
        · rw [hFb, hmax.2, div_mul_cancel₀ _ hδ.ne']
        rw [hFu _ u hu h₁ h₂, hz u hu h₁ h₂]
      rcases hr0.eq_or_lt with h0 | h0
      · refine ⟨0, by simp, fun i => ?_⟩
        have h' : d j = 0 := by simpa [r, hc0.ne'] using h0.symm
        have := hj' 0; have := hj' 1; have := hj' 2
        have : d i = 0 := by fin_cases i <;> simp <;> linarith
        simp [this]
      let y : V → ℝ := fun u => ∑ i, if s i = u then 1 / 3 + 3 * d i / (5 * c * r) else 0
      have hys : ∀ i, y (s i) = 1 / 3 + 3 * d i / (5 * c * r) := fun i => by
        simp [y, s.injective.eq_iff]
      have hyu : ∀ u, u ∉ s.vertices → y u = 0 := fun u hu =>
        Finset.sum_eq_zero fun i _ => if_neg (hsne' hu i)
      have hcr : c * r = -3 * d j := mul_div_cancel₀ _ hc0.ne'
      have hge : ∀ i, 2 / 15 ≤ 1 / 3 + 3 * d i / (5 * c * r) := fun i => by
        have h := hj' i
        have : -(1 / 5) ≤ 3 * d i / (5 * c * r) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have hyT : y ∈ geometricRealization T.toAbstractSimplicialComplex := by
        refine mem_iUnion₂.2 ⟨_, s.2.2, ⟨fun u => ?_, ?_⟩, hyu⟩
        · exact Finset.sum_nonneg fun i _ => by
            split <;> linarith [hge i]
        · simp only [y]
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
          rw [Fin.sum_univ_three]
          field_simp
          linarith
      obtain ⟨θ, hθ⟩ : (⟨y, hyT⟩ : Space T) ∈ range φ := by
        rw [hr]
        refine ⟨hyu, fun i => (hge i).trans (hys i).ge, j, ?_⟩
        show y (s j) = 2 / 15
        rw [hys, show (5 : ℝ) * c * r = -15 * d j by linarith]
        have : d j ≠ 0 := fun h => by simp [r, h] at h0
        field_simp
        ring
      refine ⟨(r : ℂ) * θ, by simp [abs_of_pos h0, Circle.norm_coe, hr1], fun i => ?_⟩
      rw [Complex.arg_real_mul _ h0, Circle.exp_arg, congrArg Subtype.val hθ]
      show _ * (y (s i) - 1 / 3) = _
      rw [hys, show ‖(r : ℂ) * θ‖ = r by simp [abs_of_pos h0, Circle.norm_coe]]
      field_simp
      ring
  · obtain ⟨hp₁, hp₂⟩ := (hball _).1 p.2
    obtain ⟨hq₁, -⟩ := hq p.1.2
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨i, hi⟩ := exists_notMem t (B := s.vertices)
        (le_of_eq (OrderedSimplicialComplex.Simplex.card_vertices s))
      refine le_antisymm hp₂ (not_lt.1 fun hlt => ?_)
      have hlt' : |p.1.2| * δ < δ := mul_lt_of_lt_one_left hδ hlt
      have h : δ ≤ F p.1 (t i) := ht i
      have := mul_nonneg (le_max_right p.1.2 0) hδ.le
      have := mul_nonneg (le_max_right (-p.1.2) 0) hδ.le
      rw [← hq₁, add_mul] at hlt'
      rcases eq_or_ne (t i) a with e | h₁
      · rw [e, hFa] at h; linarith
      rcases eq_or_ne (t i) b with e | h₂
      · rw [e, hFb] at h; linarith
      rw [hFu _ _ hi h₁ h₂] at h; linarith
    · intro h
      have hs := fun i => ((hbnd _ p.2).2 a ha).2 i
      have hs' := fun i => ((hbnd _ p.2).2 b hb).2 i
      have key : ∀ {u} (hu : u ∉ s.vertices), insert u s.vertices ∈ T.faces → F p.1 u = δ →
          (∀ i, F p.1 u ≤ F p.1 (s i)) → ∃ t : T.Simplex 3, ∀ i, δ ≤ (σ p).1 (t i) := by
        intro u hu hf he hle
        obtain ⟨t, ht⟩ := T.toOrderedSimplicialComplex.exists_simplex (n := 3) hf
          (by rw [Finset.card_insert_of_notMem hu,
            OrderedSimplicialComplex.Simplex.card_vertices])
        refine ⟨t, fun i => ?_⟩
        have : t i ∈ insert u s.vertices := ht ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rcases Finset.mem_insert.1 this with e | e
        · exact (congrArg (F p.1) e ▸ he.ge :)
        · obtain ⟨l, -, hl⟩ := Finset.mem_image.1 e
          exact (hl ▸ he ▸ hle l :)
      rw [← hq₁] at h
      rcases hpos p.1.2 with h0 | h0 <;> rw [h0] at h
      · exact key hb hfb (by rw [hFb, show max (-p.1.2) 0 = 1 by linarith, one_mul]) hs'
      · exact key ha hfa (by rw [hFa, show max p.1.2 0 = 1 by linarith, one_mul]) hs

/-- The band of an edge is where its handle meets the lower side. -/
theorem handle_inl_inter_lowSet (e : T.Simplex 1) :
    handle T (Sum.inl e) ∩ lowSet T (1 / 2) = band T (Sum.inl e) := by
  ext x
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₃, h₁⟩, h₂⟩, fun ⟨⟨h₃, h₁⟩, h₂⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩

/-- The handles of two edges are disjoint. -/
theorem disjoint_handle_inl {e e' : T.Simplex 1} (h : e ≠ e') :
    Disjoint (handle T (Sum.inl e)) (handle T (Sum.inl e')) := by
  have hout : ∀ {a b : T.Simplex 1}, a ≠ b → ∃ i, b i ≠ a 0 ∧ b i ≠ a 1 := fun {a b} hab => by
    by_contra hc
    push Not at hc
    refine hab (OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
      (Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by
        simp [OrderedSimplicialComplex.Simplex.card_vertices])).symm)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    by_cases hi : b i = a 0
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, hi.symm⟩
    · exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, (hc i hi).symm⟩
  refine disjoint_left.2 fun x ⟨hhigh, hd, hside⟩ ⟨_, _, hside'⟩ => ?_
  obtain ⟨i, hi₀, hi₁⟩ := hout h
  obtain ⟨j, hj₀, hj₁⟩ := hout h.symm
  have hne : e 0 ≠ e 1 := fun h => zero_ne_one (e.injective h)
  have hhi := (mem_highSet_iff_of_pair hne fun y h₀ h₁ => ⟨hside y h₀ h₁ 0, hside y h₀ h₁ 1⟩).1
    hhigh _ hi₀ hi₁
  have := hside' (e j) hj₀ hj₁ i
  obtain ⟨hd₁, hd₂⟩ := abs_le.1 hd
  match j with
  | 0 => linarith
  | 1 => linarith

/-- Below a height the parts beside two triangles are disjoint. -/
theorem disjoint_triangleSide {s s' : T.Simplex 2} (h : s ≠ s') {c δ : ℝ} (hcδ : 4 * δ + c < 1) :
    Disjoint (lowSet T c ∩ triangleSide T δ s) (lowSet T c ∩ triangleSide T δ s') := by
  refine disjoint_left.2 fun x ⟨hlow, hside⟩ ⟨_, hside'⟩ => ?_
  obtain ⟨i, hi⟩ : ∃ i, s i ∉ s'.vertices := by
    by_contra hc
    push Not at hc
    refine h (OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
      (Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by
        simp [OrderedSimplicialComplex.Simplex.card_vertices])))
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
    exact hc l
  have hk := (mem_lowSet_highSet_iff_of_triangle (fun u hu => (hside u hu).2)
    fun _ _ => eq_zero_or_eq_zero_of_mem_triangleSide hside).1.1 hlow i
  have hsmall := (hside' _ hi).1
  have hsum : 1 - δ ≤ ∑ l, x.1 (s l) := by
    by_cases hq : ∃ u, u ∉ s.vertices ∧ x.1 u ≠ 0
    · obtain ⟨u, hu, hne⟩ := hq
      have hz : ∑ w ∈ Finset.univ \ s.vertices, x.1 w = x.1 u :=
        Finset.sum_eq_single_of_mem u (by simpa using hu) fun w hw hwu =>
          ((eq_zero_or_eq_zero_of_mem_triangleSide hside hu (by simpa using hw)
            hwu.symm).resolve_left hne)
      have h1 := sum_coord x
      rw [← Finset.sum_sdiff (Finset.subset_univ s.vertices), hz,
        OrderedSimplicialComplex.Simplex.vertices,
        Finset.sum_image fun i _ j _ e => s.injective e] at h1
      linarith [(hside u hu).1]
    · push Not at hq
      have h1 := sum_coord x
      rw [← Finset.sum_subset (Finset.subset_univ s.vertices) fun w _ hw => hq w hw,
        OrderedSimplicialComplex.Simplex.vertices,
        Finset.sum_image fun i _ j _ e => s.injective e] at h1
      linarith [coord_nonneg x (s i)]
  linarith

end Canon.ChainMail

end
