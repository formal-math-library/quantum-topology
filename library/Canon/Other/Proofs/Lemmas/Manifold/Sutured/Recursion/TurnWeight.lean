import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.BandComponents
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.RimStrip
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ZeroDiscMoves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.SheetTurn

/-!
# The weight that turns a rim circle into a band

On the edge let the weight step from one inside a coherent strip to zero outside, across the circle
as a function of the imaginary part and across the suture as one of the suture function. The map
turned by the weight times `l` is one, for each point of the strip beyond a narrow level about the
suture, for just one `l` between zero and one: zero on the circle, one on that level; outside the
strip it is one just where the map is.

## Main definitions

* `Canon.Sutured.Piece.IsTurnWeight`

## Main results

* `Canon.Sutured.Piece.IsRimStrip.exists_turnWeight`
-/

noncomputable section

open Set Metric Function Filter Topology Real
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The map `φ` turned by the weight `H` times `l`. -/
def weightTurn (φ : N → ℂ) (H : N → ℝ) (l : ℝ) (x : N) : ℂ :=
  φ x * (Circle.exp (2 * π * (l * H x)) : ℂ)

/-- Turned by `H` times `l`, for `l` between zero and one, the map is one outside the strip only
where it was, and once over each point of the strip of suture function at least `d`, for `l = 1`
just at the level `d`; this level and the rims of the bands of width `w` are as a band rim asks. -/
structure IsTurnWeight (P : Piece N) (φ : N → ℂ) (c : Circle × ℝ → N) (d w : ℝ) (H : N → ℝ) :
    Prop where
  pos : 0 < d
  two_mul_le : 2 * d ≤ w
  le_one : w ≤ 1
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H
  mem_Icc : ∀ x ∈ P.edge, H x ∈ Icc (0 : ℝ) 1
  apply_outside : ∀ x ∈ P.edge, x ∉ c '' (univ ×ˢ Icc 0 1) → ∀ l ∈ Icc (0 : ℝ) 1,
    weightTurn φ H l x = 1 → φ x = 1
  eventually_zero : ∀ x ∈ P.rim φ, x ∉ c '' (univ ×ˢ Icc 0 1) → ∀ᶠ y in 𝓝[P.edge] x, H y = 0
  le_sign : ∀ x ∈ c '' (univ ×ˢ Icc 0 1), ∀ l ∈ Icc (0 : ℝ) 1,
    weightTurn φ H l x = 1 → d ≤ P.sign x ∧ 0 < H x
  exists_turn : ∀ x ∈ c '' (univ ×ˢ Icc 0 1), d ≤ P.sign x →
    ∃ l ∈ Icc (0 : ℝ) 1, weightTurn φ H l x = 1
  turn_inj : ∀ x ∈ c '' (univ ×ˢ Icc 0 1), ∀ l ∈ Icc (0 : ℝ) 1, ∀ l' ∈ Icc (0 : ℝ) 1,
    weightTurn φ H l x = 1 → weightTurn φ H l' x = 1 → l = l'
  top_iff : ∀ x ∈ c '' (univ ×ˢ Icc 0 1), weightTurn φ H 1 x = 1 ↔ P.sign x = d
  level : ∀ x ∈ c '' (univ ×ˢ Icc 0 1), P.sign x = d →
    ∀ᶠ y in 𝓝[P.edge] x, φ y = -1 ∧ H y = smoothTransition (P.sign y / (2 * d))
  band : ∀ x ∈ P.filled,
    (∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ w} x,
      φ y = -1 ∧ H y = smoothTransition (P.sign y / (2 * d))) ∨
    ∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ w} x, φ y = -1 ∧ H y = 0
  level_mem_filledBand : ∀ x ∈ c '' (univ ×ˢ Icc 0 1), P.sign x = d → x ∈ P.filledBand w
  exists_annulus : ∃ g : Circle × ℝ → N, ContinuousOn g (univ ×ˢ Icc 0 1) ∧
    InjOn g (univ ×ˢ Icc 0 1) ∧ MapsTo g (univ ×ˢ Icc 0 1) P.edge ∧
    g '' (univ ×ˢ {0}) = {x ∈ c '' (univ ×ˢ Icc 0 1) | P.sign x = d} ∧
    (∀ z, g (z, 1) ∈ P.filled) ∧ (∀ z, ∀ s ∈ Ico (0 : ℝ) 1, 0 < P.sign (g (z, s))) ∧
    ∀ z, ∀ s ∈ Ioo (0 : ℝ) 1, (weightTurn φ H 1 (g (z, s))).im < 0

/-- A number strictly between minus one and one is no full turn unless it is zero. -/
private theorem exp_two_pi_eq_one_iff {a : ℝ} (h1 : -1 < a) (h2 : a < 1) :
    (Circle.exp (2 * π * a) : ℂ) = 1 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Circle.coe_eq_one.1 h)
  have ha : a = n := mul_left_cancel₀ Real.two_pi_pos.ne' (hn.trans (mul_comm _ _))
  have : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast ha ▸ h1, by exact_mod_cast ha ▸ h2⟩
  rw [ha, show n = 0 by omega, Int.cast_zero]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The turns of a value. -/
private theorem weightTurn_eq_one_iff {φ : N → ℂ} {H : N → ℝ} {x : N} {b l : ℝ}
    (hb : (Circle.exp (2 * π * b) : ℂ) = φ x) (h1 : -1 < b + l * H x) (h2 : b + l * H x < 1) :
    weightTurn φ H l x = 1 ↔ b + l * H x = 0 := by
  rw [← exp_two_pi_eq_one_iff h1 h2, weightTurn, ← hb, ← Circle.coe_mul, ← Circle.exp_add,
    mul_add]

/-- Near one a value is a turn by less than a quarter, to the side of its imaginary part. -/
private theorem exists_turn_near_one {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) :
    ∃ b : ℝ, (Circle.exp (2 * π * b) : ℂ) = z ∧ |b| < 1 / 4 ∧
      (z.im < 0 → b < 0) ∧ (0 < z.im → 0 < b) ∧ (z.im = 0 → b = 0) := by
  have hπ := Real.two_pi_pos
  refine ⟨z.arg / (2 * π), ?_, ?_, fun h => div_neg_of_neg_of_pos (Complex.arg_neg_iff.2 h) hπ,
    fun h => ?_, fun h => ?_⟩
  · rw [mul_div_cancel₀ _ hπ.ne', Circle.coe_exp]
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  · have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    rw [abs_div, abs_of_pos hπ, div_lt_iff₀ hπ]
    linarith
  · exact div_pos ((Complex.arg_nonneg_iff.2 h.le).lt_of_ne fun e =>
      h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2) hπ
  · rw [Complex.arg_eq_zero_iff.2 ⟨hre.le, h⟩, zero_div]

namespace IsRimStrip

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {P : Piece N} {φ : N → ℂ} {c : Circle × ℝ → N}

/-- There is a weight that turns the circle of a strip into a band. -/
theorem exists_turnWeight (hS : P.IsRimStrip φ c) (hφ : P.IsSheet φ)
    (hflat : ∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, φ y = -1) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ w H, P.IsTurnWeight φ c d w H := by
  classical
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set u : N → ℝ := fun y => (φ y).im
  set E := P.edge
  set Str := c '' (univ ×ˢ Icc (0 : ℝ) 1)
  set Inn := c '' (univ ×ˢ Ioo (0 : ℝ) 1)
  set Cir := c '' (univ ×ˢ ({0} : Set ℝ))
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hφ.contMDiff_im
  have hre : Continuous fun y => (φ y).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have hIS : Inn ⊆ Str := image_mono (prod_mono_right Ioo_subset_Icc_self)
  have hSE : Str ⊆ E := hS.mapsTo.image_subset
  -- the window about the circle
  obtain ⟨L, hLc, hCL, hLU⟩ := exists_compact_between
    ((isCompact_univ.prod isCompact_singleton).image_of_continuousOn
      (hS.continuousOn.mono (prod_mono_right (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩))))
    (isOpen_interior (s := {y | 0 < (φ y).re ∧ 0 < P.sign y ∧
      (y ∈ E → (y ∈ Inn ↔ u y < 0) ∧ (φ y = 1 → y ∈ Cir))})) (by
    rintro _ ⟨⟨θ, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(isOpen_lt continuous_const hre).mem_nhds
        (show 0 < (φ (c (θ, 0))).re by simp [hS.apply_zero θ]),
      (isOpen_lt continuous_const P.continuous_sign).mem_nhds
        (hS.sign_pos θ 0 ⟨le_rfl, one_pos⟩),
      eventually_nhdsWithin_iff.1 (hS.eventually_mem_inner_iff_im hφ θ),
      eventually_nhdsWithin_iff.1 (hS.eventually_eq_of_eq_one hφ θ)] with y h1 h2 h3 h4
    refine ⟨h1, h2, fun hy => ⟨h3 hy, fun h => ?_⟩⟩
    obtain ⟨θ', rfl⟩ := h4 hy h
    exact ⟨(θ', 0), ⟨trivial, rfl⟩, rfl⟩)
  have hL : ∀ y ∈ L, 0 < (φ y).re ∧ 0 < P.sign y ∧
      (y ∈ E → (y ∈ Inn ↔ u y < 0) ∧ (φ y = 1 → y ∈ Cir)) := fun y hy =>
    (interior_subset (hLU hy) :)
  have hzero : ∀ y ∈ E, y ∈ L → u y = 0 → y ∈ Cir := fun y hyE hy h0 =>
    ((hL y hy).2.2 hyE).2 (hφ.eq_one_of_im_eq_zero hyE.ge h0 (hL y hy).1.le)
  obtain ⟨ε, hε, hεL⟩ : ∃ ε > 0, ∀ y ∈ (E ∩ L) \ interior L, ε < |u y| := by
    rcases ((E ∩ L) \ interior L).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => absurd hy (he ▸ notMem_empty y)⟩
    obtain ⟨y₀, hy₀, hmin⟩ := ((P.isCompact_edge.inter hLc).diff isOpen_interior).exists_isMinOn
      hne hu.continuous.abs.continuousOn
    have h0 : 0 < |u y₀| := abs_pos.2 fun h => hy₀.2 (hCL (hzero y₀ hy₀.1.1 hy₀.1.2 h))
    exact ⟨|u y₀| / 2, half_pos h0, fun y hy => (half_lt_self h0).trans_le (hmin hy)⟩
  obtain ⟨e₁, he₁, he₁L⟩ : ∃ e > 0, ∀ y ∈ L, e ≤ P.sign y := by
    obtain ⟨y₀, hy₀, hmin⟩ := hLc.exists_isMinOn
      ⟨c (1, 0), interior_subset (hCL ⟨(1, 0), ⟨trivial, rfl⟩, rfl⟩)⟩
      P.continuous_sign.continuousOn
    exact ⟨_, (hL y₀ hy₀).2.1, fun y hy => hmin hy⟩
  -- the bands
  obtain ⟨w, U, hw, hw1, -, hKU, hUb, -⟩ := P.exists_filledBand_off
    (K := L ∪ (interior {y | φ y = -1})ᶜ) (hLc.isClosed.union isOpen_interior.isClosed_compl)
    (disjoint_left.2 fun y hy hyF => hy.elim
      (fun h => (hL y h).2.1.ne' (P.filled_subset hyF).2)
      fun h => h (mem_interior_iff_mem_nhds.2 (hflat y hyF)))
  set T : N → Set N := fun x => connectedComponentIn {z ∈ E | |P.sign z| ≤ w} x
  have hT : ∀ x ∈ P.filled, ∀ y ∈ T x, y ∈ E ∧ y ∉ L ∧ φ y = -1 := fun x hx y hy => by
    have hyK : y ∉ L ∪ (interior {y | φ y = -1})ᶜ := fun h =>
      disjoint_left.1 hUb (hKU h) ⟨x, hx, hy⟩
    exact ⟨(connectedComponentIn_subset _ _ hy).1, fun h => hyK (Or.inl h),
      interior_subset (s := {y | φ y = -1}) (not_not.1 fun h => hyK (Or.inr h))⟩
  have hupper : ∀ x ∈ P.filled, ∀ y ∈ T x, 0 < P.sign y → y ∈ Inn →
      ∀ z ∈ T x, 0 < P.sign z → z ∈ Inn := fun x hx y hy hyp hyI z hz hzp => by
    refine hS.subset_inner (isPreconnected_upper_bandComponent hx hw hw1).1
      (fun v hv => (hT x hx v hv.1).1) (fun θ h => ?_) (fun θ h => h.2.ne' (hS.sign_one θ))
      ⟨y, ⟨hy, hyp⟩, hyI⟩ ⟨hz, hzp⟩
    have := (hT x hx _ h.1).2.2
    rw [hS.apply_zero θ] at this
    norm_num at this
  have hend : ∀ θ, c (θ, 1) ∈ T (c (1, 1)) := fun θ => by
    have : PreconnectedSpace Circle := inferInstance
    refine (isPreconnected_range (f := fun θ : Circle => c (θ, 1)) (hS.continuousOn.comp_continuous
      (Continuous.prodMk_left 1) fun θ => ⟨trivial, zero_le_one, le_rfl⟩)
        ).subset_connectedComponentIn (mem_range_self 1) ?_ (mem_range_self θ)
    rintro _ ⟨θ, rfl⟩
    exact ⟨(P.filled_subset (hS.apply_one θ)).1, by rw [hS.sign_one θ, abs_zero]; exact hw.le⟩
  set T₀ := T (c (1, 1))
  have hT₀ : ∀ θ, T (c (θ, 1)) = T₀ := fun θ => (connectedComponentIn_eq (hend θ)).symm
  have hT₀I : ∀ z ∈ T₀, 0 < P.sign z → z ∈ Inn := by
    obtain ⟨y, ⟨hyT, hyp⟩, hy⟩ : ∃ y, (y ∈ T₀ ∧ 0 < P.sign y) ∧ y ∈ Inn := by
      have hcl := (isPreconnected_upper_bandComponent (hS.apply_one 1) hw hw1).2
      obtain ⟨O, hOi, hO, hxO⟩ := eventually_nhds_iff.1
        (eventually_nhdsWithin_iff.1 (hS.eventually_mem_inner_iff_sign 1))
      obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hcl O hO hxO
      exact ⟨y, hy, (hOi y hyO (hT _ (hS.apply_one 1) y hy.1).1).2 hy.2⟩
    exact hupper _ (hS.apply_one 1) y hyT hyp hy
  -- low points of the strip lie in the band of its end
  obtain ⟨e₂, he₂, he₂T⟩ : ∃ e > 0, ∀ y ∈ Str, P.sign y < e → y ∈ T₀ := by
    obtain ⟨O, hO, hOe, hOT⟩ : ∃ O, IsOpen O ∧ (∀ θ, c (θ, 1) ∈ O) ∧ O ∩ E ⊆ T₀ := by
      refine ⟨interior {y | y ∈ E → y ∈ T₀}, isOpen_interior, fun θ =>
        mem_interior_iff_mem_nhds.2 ?_, fun y hy => (interior_subset hy.1 :) hy.2⟩
      exact hT₀ θ ▸ eventually_nhdsWithin_iff.1
        (eventually_mem_bandComponent (hS.apply_one θ) hw hw1)
    rcases (Str \ O).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy _ => hOT ⟨not_not.1 fun h => he.le ⟨hy, h⟩, hSE hy⟩⟩
    obtain ⟨y₀, hy₀, hmin⟩ := (hS.isCompact.diff hO).exists_isMinOn hne
      P.continuous_sign.continuousOn
    refine ⟨P.sign y₀, ?_, fun y hy hlt =>
      hOT ⟨not_not.1 fun h => hlt.not_ge (hmin ⟨hy, h⟩), hSE hy⟩⟩
    rcases mem_cases hy₀.1 with h | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
    exacts [hS.sign_pos_of_mem h, hS.sign_pos θ 0 ⟨le_rfl, one_pos⟩, absurd (hOe θ) hy₀.2]
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (w / 2) (min (e₁ / 3) (e₂ / 3)) by positivity)]
    with d hd
  obtain ⟨hd0, hd⟩ := hd
  have hdw : 2 * d ≤ w := by linarith [hd.trans_le (min_le_left _ _)]
  have hd₁ : 2 * d < e₁ := by
    linarith [hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have hd₂ : 2 * d < e₂ := by
    linarith [hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  -- the two steps
  set hb : ℝ → ℝ := fun v => smoothTransition (v / (2 * d))
  set st : ℝ → ℝ := fun v => smoothTransition ((ε - v) / (2 * ε))
  have hb0 : ∀ v, v ≤ 0 → hb v = 0 := fun v hv =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hv (by positivity))
  have hb1 : ∀ v, 2 * d ≤ v → hb v = 1 := fun v hv =>
    smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 hv)
  have hbd : hb d = 1 / 2 := by
    simp only [hb, show d / (2 * d) = 1 / 2 by field_simp]
    exact smoothTransition_half
  have hst1 : ∀ v, v ≤ -ε → st v = 1 := fun v hv =>
    smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  have hst0 : ∀ v, ε ≤ v → st v = 0 := fun v hv =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hsthalf : ∀ v, (v ≤ 0 → 1 / 2 ≤ st v) ∧ (0 ≤ v → st v ≤ 1 / 2) := fun v => by
    have h : (ε - 0) / (2 * ε) = 1 / 2 := by field_simp; ring
    constructor <;> intro hv <;> rw [← smoothTransition_half, ← h] <;>
      exact smoothTransition.monotone (by gcongr)
  -- the weight on the edge
  let F : N → ℝ := fun y => if y ∈ L then st (u y) else if y ∈ Inn then hb (P.sign y) else 0
  have hsm : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ a b : ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => smoothTransition ((a - f y) / b) := fun hf a b =>
    ((smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const b)).contMDiff).comp hf
  have hFst := hsm hu ε (2 * ε)
  have hFhb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => hb (P.sign y) :=
    ((smoothTransition.contDiff.comp (contDiff_id.div_const (2 * d))).contMDiff).comp
      P.contMDiff_sign
  obtain ⟨O, hO, hOI⟩ := hS.exists_isOpen_inner
  obtain ⟨H, hH⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3)
    (t := fun y => if y ∈ E then ({F y} : Set ℝ) else univ)
    (fun y => by split_ifs <;> [exact convex_singleton _; exact convex_univ]) fun x => by
    suffices ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ᶠ y in 𝓝[E] x, g y = F y by
      obtain ⟨g, hg, hgF⟩ := this
      refine ⟨{y | y ∈ E → g y = F y}, eventually_nhdsWithin_iff.1 hgF, g, hg.contMDiffOn,
        fun y hy => ?_⟩
      split_ifs with hyE
      exacts [hy hyE, mem_univ _]
    by_cases hxE : x ∈ E
    swap
    · refine ⟨fun _ => 0, contMDiff_const, eventually_nhdsWithin_iff.2 ?_⟩
      filter_upwards [P.isCompact_edge.isClosed.isOpen_compl.mem_nhds hxE] with y hy hyE
      exact absurd hyE hy
    by_cases hxi : x ∈ interior L
    · exact ⟨_, hFst, eventually_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hxi))
        fun y hy => (if_pos (interior_subset hy)).symm⟩
    by_cases hxL : x ∈ L
    · have hux := hεL x ⟨⟨hxE, hxL⟩, hxi⟩
      have hxs := hd₁.trans_le (he₁L x hxL)
      rcases le_or_gt 0 (u x) with h | h
      · refine ⟨fun _ => 0, contMDiff_const, ?_⟩
        rw [abs_of_nonneg h] at hux
        have hxS : x ∉ Str := fun hx => by
          rcases mem_cases hx with h' | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
          · exact absurd (((hL x hxL).2.2 hxE).1.1 h') h.not_gt
          · exact absurd (hCL ⟨(θ, 0), ⟨trivial, rfl⟩, rfl⟩) hxi
          · linarith [hS.sign_one θ]
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((hS.isCompact.isClosed.isOpen_compl).mem_nhds hxS), mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const hu.continuous).mem_nhds hux)] with y hy hyu
        simp only [F]
        split_ifs with h1 h2
        exacts [(hst0 _ (le_of_lt hyu)).symm, absurd (hIS h2) hy, rfl]
      · refine ⟨fun _ => 1, contMDiff_const, ?_⟩
        rw [abs_of_neg h] at hux
        have hxI := ((hL x hxL).2.2 hxE).1.2 h
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hOI.ge hxI).2),
          self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt hu.continuous continuous_const).mem_nhds
              (show u x < -ε by linarith)),
          mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_const P.continuous_sign).mem_nhds hxs)] with y hy hyE hyu hys
        simp only [F, show y ∈ Inn from hOI.le ⟨hyE, hy⟩, if_true]
        split_ifs
        exacts [(hst1 _ (le_of_lt hyu)).symm, (hb1 _ (le_of_lt hys)).symm]
    have hLn : Lᶜ ∈ 𝓝[E] x :=
      mem_nhdsWithin_of_mem_nhds (hLc.isClosed.isOpen_compl.mem_nhds hxL)
    by_cases hxS : x ∈ Str
    swap
    · refine ⟨fun _ => 0, contMDiff_const, ?_⟩
      filter_upwards [hLn,
        mem_nhdsWithin_of_mem_nhds ((hS.isCompact.isClosed.isOpen_compl).mem_nhds hxS)]
        with y hy hy'
      simp only [F, if_neg hy, if_neg fun h => hy' (hIS h)]
    refine ⟨_, hFhb, ?_⟩
    rcases mem_cases hxS with h | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
    · filter_upwards [hLn, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hOI.ge h).2),
        self_mem_nhdsWithin] with y hy hyO hyE
      simp only [F, if_neg hy, if_pos (show y ∈ Inn from hOI.le ⟨hyE, hyO⟩)]
    · exact absurd (interior_subset (hCL ⟨(θ, 0), ⟨trivial, rfl⟩, rfl⟩)) hxL
    · filter_upwards [hLn, hS.eventually_mem_inner_iff_sign θ] with y hy hys
      simp only [F, if_neg hy]
      split_ifs with h
      exacts [rfl, hb0 _ (not_lt.1 fun h' => h (hys.2 h'))]
  have hHF : ∀ y ∈ E, H y = F y := fun y hy => by
    have := hH y
    rwa [if_pos hy] at this
  have hHI : ∀ y ∈ E, H y ∈ Icc (0 : ℝ) 1 := fun y hy => by
    rw [hHF y hy]
    simp only [F]
    split_ifs <;>
      exact ⟨by first | exact smoothTransition.nonneg _ | exact le_rfl,
        by first | exact smoothTransition.le_one _ | exact zero_le_one⟩
  -- the turns over the strip
  have hstr : ∀ x ∈ Str, ∃ b : ℝ, (Circle.exp (2 * π * b) : ℂ) = φ x ∧ -1 < b ∧ b ≤ 0 ∧
      (P.sign x < d → b + H x < 0) ∧ (P.sign x = d → b + H x = 0) ∧
      (d < P.sign x → 0 < b + H x) ∧ (d ≤ P.sign x → 0 < H x) := by
    intro x hx
    have hxE := hSE hx
    by_cases hxL : x ∈ L
    · obtain ⟨b, hb', hb4, hneg, -, hz⟩ :=
        exists_turn_near_one (hφ.norm_eq_one x hxE.ge) (hL x hxL).1
      have hux : u x ≤ 0 := by
        rcases mem_cases hx with h | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
        · exact (((hL x hxL).2.2 hxE).1.1 h).le
        · simp [u, hS.apply_zero θ]
        · exact absurd (hS.sign_one θ) (hL _ hxL).2.1.ne'
      have hb0' : b ≤ 0 := hux.eq_or_lt.elim (fun h => (hz h).le) fun h => (hneg h).le
      have hHx : 1 / 2 ≤ H x := by
        rw [hHF x hxE]
        simp only [F, if_pos hxL]
        exact (hsthalf _).1 hux
      have := he₁L x hxL
      rw [abs_lt] at hb4
      exact ⟨b, hb', by linarith, hb0', fun h => absurd h (by linarith),
        fun h => absurd h (by linarith), fun _ => by linarith, fun _ => by linarith⟩
    have hF : H x = hb (P.sign x) := by
      rw [hHF x hxE]
      simp only [F, if_neg hxL]
      rcases mem_cases hx with h | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
      · exact if_pos h
      · exact absurd (interior_subset (hCL ⟨(θ, 0), ⟨trivial, rfl⟩, rfl⟩)) hxL
      · split_ifs
        exacts [rfl, (hb0 _ (hS.sign_one θ).le).symm]
    rcases lt_or_ge (P.sign x) (2 * d) with hlow | hhigh
    · refine ⟨-(1 / 2), ?_, by norm_num, by norm_num, fun h => ?_, fun h => ?_, fun h => ?_,
        fun h => ?_⟩
      · rw [(hT _ (hS.apply_one 1) x (he₂T x hx (hlow.trans hd₂))).2.2,
          show 2 * π * -(1 / 2) = -π by ring, Circle.coe_exp]
        simp [Complex.exp_neg]
      · rw [hF]
        linarith [smoothTransition_lt_half (x := P.sign x / (2 * d))
          (by rw [div_lt_iff₀ (by positivity)]; linarith)]
      · rw [hF, h, hbd]
        norm_num
      · rw [hF]
        have : 1 / 2 < hb (P.sign x) := by
          rw [← smoothTransition_half]
          refine smoothTransition_strictMonoOn ⟨by norm_num, by norm_num⟩
            ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 hlow.le⟩ ?_
          rw [lt_div_iff₀ (by positivity)]
          linarith
        linarith
      · rw [hF]
        exact smoothTransition.pos_of_pos (div_pos (by linarith) (by positivity))
    · have hx1 : φ x ≠ 1 := fun h1 => by
        rcases mem_cases hx with ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩ | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
        · exact hS.ne_one θ s hs h1
        · exact hxL (interior_subset (hCL ⟨(θ, 0), ⟨trivial, rfl⟩, rfl⟩))
        · linarith [hS.sign_one θ]
      have hn := hφ.norm_eq_one x hxE.ge
      obtain ⟨h0, h1⟩ := sheetTurn_mem_Ioo (φ x)
      refine ⟨sheetTurn (φ x) - 1, ?_, by linarith, by linarith, fun h => absurd h (by linarith),
        fun h => absurd h (by linarith), fun _ => ?_, fun _ => ?_⟩
      · rw [mul_sub, mul_one, Circle.exp_sub_two_pi, exp_sheetTurn hn hx1]
      all_goals rw [hF, hb1 _ hhigh]; linarith
  have hiff : ∀ x ∈ Str, ∀ {b : ℝ}, (Circle.exp (2 * π * b) : ℂ) = φ x → -1 < b → b ≤ 0 →
      ∀ l ∈ Icc (0 : ℝ) 1, (weightTurn φ H l x = 1 ↔ b + l * H x = 0) :=
    fun x hx b hb' h1 h2 l hl => by
      have hH' := hHI x (hSE hx)
      have h3 : 0 ≤ l * H x := mul_nonneg hl.1 hH'.1
      have h4 : l * H x ≤ 1 := mul_le_one₀ hl.2 hH'.1 hH'.2
      rcases h2.eq_or_lt with rfl | h2'
      · rcases h4.eq_or_lt with h4' | h4'
        · have hl1 : l = 1 := hl.2.antisymm (by linarith [mul_le_of_le_one_right hl.1 hH'.2])
          have hx1 : φ x = 1 := by rw [← hb']; simp
          obtain ⟨θ, rfl⟩ : ∃ θ, x = c (θ, 0) := by
            rcases mem_cases hx with ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩ | h | ⟨θ, rfl⟩
            exacts [absurd hx1 (hS.ne_one θ s hs), h,
              absurd hx1 (hφ.ne_one_of_filled _ (hS.apply_one θ))]
          have hmem : c (θ, 0) ∈ L := interior_subset (hCL ⟨(θ, 0), ⟨trivial, rfl⟩, rfl⟩)
          have hH2 : H (c (θ, 0)) = 1 / 2 := by
            rw [hHF _ (hSE hx)]
            simp only [F, if_pos hmem, u, hS.apply_zero θ, Complex.one_im]
            exact le_antisymm ((hsthalf 0).2 le_rfl) ((hsthalf 0).1 le_rfl)
          rw [hl1, hH2] at h4'
          norm_num at h4'
        · exact weightTurn_eq_one_iff hb' (by linarith) (by linarith)
      · exact weightTurn_eq_one_iff hb' (by linarith) (by linarith)
  have hband : ∀ x ∈ P.filled, ∀ y ∈ T x, (0 < P.sign y → y ∈ Inn) → H y = hb (P.sign y) :=
    fun x hx y hy h => by
      obtain ⟨hyE, hyL, -⟩ := hT x hx y hy
      rw [hHF y hyE]
      simp only [F, if_neg hyL]
      split_ifs with h'
      exacts [rfl, (hb0 _ (not_lt.1 fun hp => h' (h hp))).symm]
  have hlevel : ∀ x ∈ Str, P.sign x = d → x ∈ T₀ := fun x hx h => he₂T x hx (by linarith)
  refine ⟨w, H, hd0, hdw, hw1, H.contMDiff, hHI, fun x hxE hxS l hl h1 => ?_,
    fun x hx hxS => ?_, fun x hx l hl h1 => ?_, fun x hx hdx => ?_,
    fun x hx l hl l' hl' h h' => ?_, fun x hx => ?_, fun x hx h => ?_, fun x hx => ?_,
    fun x hx h => ⟨_, hS.apply_one 1, hlevel x hx h⟩, ?_⟩
  · -- outside
    by_cases hxL : x ∈ L
    swap
    · simpa [weightTurn, hHF x hxE, F, hxL, show x ∉ Inn from fun h => hxS (hIS h)] using h1
    exfalso
    have hpos : 0 < u x := by
      rcases lt_trichotomy (u x) 0 with h | h | h
      · exact absurd (hIS (((hL x hxL).2.2 hxE).1.2 h)) hxS
      · obtain ⟨⟨θ, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩ := hzero x hxE hxL h
        exact absurd ⟨(θ, 0), ⟨trivial, le_rfl, zero_le_one⟩, rfl⟩ hxS
      · exact h
    obtain ⟨b, hb', hb4, -, hp, -⟩ := exists_turn_near_one (hφ.norm_eq_one x hxE.ge) (hL x hxL).1
    have hHx : H x ≤ 1 / 2 := by
      rw [hHF x hxE]
      simp only [F, if_pos hxL]
      exact (hsthalf _).2 hpos.le
    have h3 : 0 ≤ l * H x := mul_nonneg hl.1 (hHI x hxE).1
    have h4 : l * H x ≤ 1 / 2 := (mul_le_of_le_one_left (hHI x hxE).1 hl.2).trans hHx
    rw [abs_lt] at hb4
    have := (weightTurn_eq_one_iff hb' (by linarith [hp hpos]) (by linarith)).1 h1
    linarith [hp hpos]
  · -- the rim away from the strip
    have hxL : x ∉ L := fun h => hxS (image_mono (prod_mono_right
      (singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one))) (((hL x h).2.2 hx.1).2 hx.2))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hLc.isClosed.isOpen_compl.mem_nhds hxL),
      mem_nhdsWithin_of_mem_nhds ((hS.isCompact.isClosed.isOpen_compl).mem_nhds hxS),
      self_mem_nhdsWithin] with y hy hy' hyE
    simp only [hHF y hyE, F, if_neg hy, if_neg fun h => hy' (hIS h)]
  · obtain ⟨b, hb', hb1', hb0', hlt, -, -, hpos⟩ := hstr x hx
    have h := (hiff x hx hb' hb1' hb0' l hl).1 h1
    have hdx : d ≤ P.sign x := not_lt.1 fun hc => by
      linarith [hlt hc, mul_le_of_le_one_left (hHI x (hSE hx)).1 hl.2]
    exact ⟨hdx, hpos hdx⟩
  · obtain ⟨b, hb', hb1', hb0', -, heq, hgt, hpos⟩ := hstr x hx
    have hle : 0 ≤ b + H x := hdx.eq_or_lt.elim (fun h => (heq h.symm).ge) fun h => (hgt h).le
    have hl : -b / H x ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (hpos hdx).le, (div_le_one (hpos hdx)).2 (by linarith)⟩
    refine ⟨_, hl, (hiff x hx hb' hb1' hb0' _ hl).2 ?_⟩
    rw [div_mul_cancel₀ _ (hpos hdx).ne']
    ring
  · obtain ⟨b, hb', hb1', hb0', hlt, -, -, hpos⟩ := hstr x hx
    have e := (hiff x hx hb' hb1' hb0' l hl).1 h
    have e' := (hiff x hx hb' hb1' hb0' l' hl').1 h'
    have hdx : d ≤ P.sign x := not_lt.1 fun hc => by
      linarith [hlt hc, mul_le_of_le_one_left (hHI x (hSE hx)).1 hl.2]
    exact mul_right_cancel₀ (hpos hdx).ne' (by linarith)
  · obtain ⟨b, hb', hb1', hb0', hlt, heq, hgt, -⟩ := hstr x hx
    rw [hiff x hx hb' hb1' hb0' 1 ⟨zero_le_one, le_rfl⟩, one_mul]
    refine ⟨fun h => ?_, heq⟩
    rcases lt_trichotomy (P.sign x) d with h' | h' | h'
    exacts [absurd h (hlt h').ne, h', absurd h (hgt h').ne']
  · have hxI : x ∈ Inn := hT₀I x (hlevel x hx h) (h ▸ hd0)
    obtain ⟨-, hxL, -⟩ := hT _ (hS.apply_one 1) x (hlevel x hx h)
    have hint : x ∈ interior {y | φ y = -1} := not_not.1 fun hc =>
      disjoint_left.1 hUb (hKU (Or.inr hc)) ⟨_, hS.apply_one 1, hlevel x hx h⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hLc.isClosed.isOpen_compl.mem_nhds hxL),
      mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hOI.ge hxI).2),
      mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hint), self_mem_nhdsWithin]
      with y hy hyO hyf hyE
    refine ⟨interior_subset (s := {y | φ y = -1}) hyf, ?_⟩
    simp only [hHF y hyE, F, if_neg hy, if_pos (show y ∈ Inn from hOI.le ⟨hyE, hyO⟩), hb]
  · by_cases hex : ∃ y ∈ T x, 0 < P.sign y ∧ y ∈ Inn
    · obtain ⟨y, hy, hyp, hyI⟩ := hex
      exact Or.inl fun z hz => ⟨(hT x hx z hz).2.2,
        hband x hx z hz (hupper x hx y hy hyp hyI z hz)⟩
    · refine Or.inr fun z hz => ⟨(hT x hx z hz).2.2, ?_⟩
      obtain ⟨hzE, hzL, -⟩ := hT x hx z hz
      rw [hHF z hzE]
      simp only [F, if_neg hzL]
      exact if_neg fun h => hex ⟨z, hz, hS.sign_pos_of_mem h, h⟩
  · obtain ⟨g, hg, hgi, hgm, hg0, hg1, hgs⟩ :=
      exists_annulus_bandComponent (hS.apply_one 1) hw1 hd0 (by linarith : d ≤ w)
    refine ⟨g, hg, hgi, fun p hp => (hT _ (hS.apply_one 1) _ (hgm hp)).1, hg0.trans ?_, hg1,
      fun z s hs => ?_, fun z s hs => ?_⟩
    · exact Set.ext fun y => ⟨fun hy => ⟨hIS (hT₀I y hy.1 (hy.2.symm ▸ hd0)), hy.2⟩,
        fun hy => ⟨hlevel y hy.1 hy.2, hy.2⟩⟩
    · rw [hgs z s ⟨hs.1, hs.2.le⟩]
      exact mul_pos hd0 (by linarith [hs.2])
    · have hsI : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
      have hgT : g (z, s) ∈ T₀ := hgm ⟨trivial, hsI⟩
      rw [weightTurn, (hT _ (hS.apply_one 1) _ hgT).2.2,
        hband _ (hS.apply_one 1) _ hgT fun h => hT₀I _ hgT h, hgs z s hsI, one_mul]
      have h0 : 0 < hb (d * (1 - s)) :=
        smoothTransition.pos_of_pos (div_pos (mul_pos hd0 (by linarith [hs.2])) (by positivity))
      have h1 : hb (d * (1 - s)) < 1 / 2 :=
        smoothTransition_lt_half (by rw [div_lt_iff₀ (by positivity)]; nlinarith [hs.1])
      rw [neg_one_mul, Complex.neg_im, neg_neg_iff_pos, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im]
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      nlinarith [Real.pi_pos]

end IsRimStrip

end Canon.Sutured.Piece

end
