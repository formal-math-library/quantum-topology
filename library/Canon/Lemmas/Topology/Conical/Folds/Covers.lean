import Canon.Lemmas.Topology.Conical.Folds.Basic

/-!
# Covers of folds

Let `p` be a proper map that is a fold near a point of the wall of its target.  Then finitely many
charts of the same size contain all points over a neighbourhood of this point.

## Main results

* `Topology.Fold.IsFoldAt.exists_isCover`: finitely many charts over a point of the wall.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology.Fold

section Boxes

variable {E : Type} [NormedAddCommGroup E] {δ δ' l : ℝ} {s : Set ℤˣ}

theorem box_eq_ball : box E δ = Metric.ball 0 δ := by
  ext z
  simp [box, Prod.norm_def]

theorem isOpen_thinBox (a b : ℝ) : IsOpen {z : E × ℝ | ‖z.1‖ < a ∧ |z.2| < b} :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).and
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

theorem zero_mem_sideBox (hδ : 0 < δ) : (0 : E × ℝ) ∈ sideBox E s δ :=
  ⟨box_eq_ball.ge (Metric.mem_ball_self hδ), OpenCone.apex, rfl⟩

/-- A point off the wall lies on one of the sides. -/
theorem exists_pos_of_mem_sideBox {z : E × ℝ} (hz : z ∈ sideBox E s δ) (h : z.2 ≠ 0) :
    ∃ ε ∈ s, 0 < ((ε : ℤ) : ℝ) * z.2 := by
  obtain ⟨h₁, h₂⟩ := OpenCone.mem_range_height_iff.1 hz.2
  rcases h.lt_or_gt with h | h
  · exact ⟨-1, h₂.resolve_right h.not_ge, by simpa using h⟩
  · exact ⟨1, h₁.resolve_right h.not_ge, by simpa using h⟩

/-- Stretching keeps the sides. -/
theorem mul_mem_range_height {t : ℝ} (hl : 0 ≤ l) (ht : t ∈ range (OpenCone.height (s := s))) :
    l * t ∈ range (OpenCone.height (s := s)) := by
  have h := OpenCone.mem_range_height_iff.1 ht
  exact OpenCone.mem_range_height_iff.2
    ⟨h.1.imp_right (mul_nonpos_of_nonneg_of_nonpos hl), h.2.imp_right (mul_nonneg hl)⟩

theorem stretch_mem_box (hl : 0 < l) (h₁ : δ' ≤ δ) (h₂ : l * δ' ≤ δ) {z : E × ℝ}
    (hz : z ∈ box E δ') : (z.1, l * z.2) ∈ box E δ := by
  refine ⟨hz.1.trans_le h₁, ?_⟩
  rw [abs_mul, abs_of_pos hl]
  exact (mul_lt_mul_of_pos_left hz.2 hl).trans_le h₂

theorem stretch_mem_sideBox (hl : 0 < l) (h₁ : δ' ≤ δ) (h₂ : l * δ' ≤ δ) {z : E × ℝ}
    (hz : z ∈ sideBox E s δ') : (z.1, l * z.2) ∈ sideBox E s δ :=
  ⟨stretch_mem_box hl h₁ h₂ hz.1, mul_mem_range_height hl.le hz.2⟩

end Boxes

variable {E V V' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {δ δ' δ₀ l : ℝ} {s s₀ : Set ℤˣ} {S U A : Set V} {p : V → V'} {c₀ : E × ℝ → V'}
  {C : Chart E V}

theorem smul_mem_sideBox {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) {z : E × ℝ}
    (hz : z ∈ sideBox E s δ) : r • z ∈ sideBox E s δ := by
  refine ⟨?_, mul_mem_range_height hr₀.le hz.2⟩
  rw [box_eq_ball, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr₀.le]
  exact (mul_le_of_le_one_left (norm_nonneg z) hr₁).trans_lt
    (mem_ball_zero_iff.1 (box_eq_ball.le hz.1))

/-- The image of an open part of the box is an open part of the set. -/
theorem IsBoxChart.exists_isOpen_image {c : E × ℝ → V} {φ : V → E × ℝ}
    (h : IsBoxChart S A s δ c φ) {O : Set (E × ℝ)} (hO : IsOpen O) :
    ∃ O', IsOpen O' ∧ S ∩ O' = c '' (sideBox E s δ ∩ O) := by
  obtain ⟨W, hW, hS⟩ := h.exists_isOpen
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.1 h.contDiffOn_inv.continuousOn O hO
  refine ⟨W ∩ u, hW.inter hu, ?_⟩
  rw [← inter_assoc, hS, inter_comm, ← hu']
  ext y
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    exact ⟨z, ⟨hz, h.left_inv z hz ▸ hy⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨(congrArg (· ∈ O) (h.left_inv z hz)).mpr hz', z, hz, rfl⟩

/-- The chart with the second coordinate stretched. -/
def Chart.stretch (C : Chart E V) (l : ℝ) : Chart E V where
  sides := C.sides
  param z := C.param (z.1, l * z.2)
  inv y := ((C.inv y).1, l⁻¹ * (C.inv y).2)
  height z := C.height (z.1, l * z.2)

/-- A chart of a fold may be stretched and made smaller. -/
theorem IsFoldChart.stretch (h : IsFoldChart U A p s₀ δ₀ c₀ δ C) (hl : 0 < l) (h₁ : δ' ≤ δ)
    (h₂ : l * δ' ≤ δ) : IsFoldChart U A p s₀ δ₀ c₀ δ' (C.stretch l) := by
  have hm {z : E × ℝ} (hz : z ∈ sideBox E C.sides δ') : (z.1, l * z.2) ∈ sideBox E C.sides δ :=
    stretch_mem_sideBox hl h₁ h₂ hz
  have hb : MapsTo (fun z : E × ℝ => (z.1, l * z.2)) (box E δ') (box E δ) := fun z =>
    stretch_mem_box hl h₁ h₂
  have hs : ContDiff ℝ ∞ fun z : E × ℝ => (z.1, l * z.2) := by fun_prop
  have hi : (C.stretch l).param '' sideBox E C.sides δ' ⊆ C.param '' sideBox E C.sides δ := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hm hz, rfl⟩
  refine ⟨⟨h.isBoxChart.contDiffOn.comp hs.contDiffOn hb, ?_, fun z hz => ?_, ?_, ?_⟩,
    h.contDiffOn.comp hs.contDiffOn hb, fun z hz => h.map_eq _ (hm hz), fun u hu => ?_,
    fun ε hε => ?_⟩
  · have hφ := h.isBoxChart.contDiffOn_inv.mono hi
    exact hφ.fst.prodMk (contDiffOn_const.mul hφ.snd)
  · change ((C.inv (C.param _)).1, l⁻¹ * (C.inv (C.param _)).2) = z
    rw [h.isBoxChart.left_inv _ (hm hz)]
    exact Prod.ext rfl (inv_mul_cancel_left₀ hl.ne' _)
  · obtain ⟨O, hO, h'⟩ := h.isBoxChart.exists_isOpen_image (isOpen_thinBox δ' (l * δ'))
    refine ⟨O, hO, h'.trans (Subset.antisymm ?_ ?_)⟩
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      refine ⟨(z.1, l⁻¹ * z.2), ⟨⟨hz'.1, ?_⟩, mul_mem_range_height (inv_pos.2 hl).le hz.2⟩,
        congrArg C.param (Prod.ext rfl (mul_inv_cancel_left₀ hl.ne' _))⟩
      rw [abs_mul, abs_of_pos (inv_pos.2 hl)]
      exact (inv_mul_lt_iff₀ hl).2 hz'.2
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨_, ⟨hm hz, hz.1.1, ?_⟩, rfl⟩
      rw [abs_mul, abs_of_pos hl]
      exact mul_lt_mul_of_pos_left hz.1.2 hl
  · refine h.isBoxChart.mem_wall.imp (fun h' z hz => (h' _ (hm hz)).trans ?_) fun h' =>
      ⟨h'.1, fun z hz => h'.2 _ (hm hz)⟩
    exact mul_eq_zero.trans (or_iff_right hl.ne')
  · exact (congrArg (fun t => C.height (u, t)) (mul_zero l)).trans
      (h.height_zero u (hu.trans_le h₁))
  · have hp {z : E × ℝ} (hz : 0 < ((ε : ℤ) : ℝ) * z.2) : 0 < ((ε : ℤ) : ℝ) * (l * z.2) := by
      rw [mul_left_comm]
      exact mul_pos hl hz
    refine (h.flat_or ε hε).imp (fun h' z hz hz' => h' _ (hm hz) (hp hz')) fun h' z hz hz' => ?_
    have hd : DifferentiableAt ℝ C.height (z.1, l * z.2) :=
      (h.contDiffOn.contDiffAt ((box_eq_ball (E := E) ▸ Metric.isOpen_ball).mem_nhds
        (hb hz.1))).differentiableAt (by simp)
    have hd' : HasFDerivAt (fun z : E × ℝ => (z.1, l * z.2))
        ((ContinuousLinearMap.fst ℝ E ℝ).prod (l • ContinuousLinearMap.snd ℝ E ℝ)) z :=
      ((ContinuousLinearMap.fst ℝ E ℝ).prod (l • ContinuousLinearMap.snd ℝ E ℝ)).hasFDerivAt
    have he : fderiv ℝ (C.stretch l).height z (0, 1) =
        l * fderiv ℝ C.height (z.1, l * z.2) (0, 1) := by
      rw [show (C.stretch l).height = C.height ∘ fun z => (z.1, l * z.2) from rfl,
        (hd.hasFDerivAt.comp z hd').fderiv]
      change fderiv ℝ C.height _ (0, l * 1) = _
      rw [show ((0, l * 1) : E × ℝ) = l • (0, 1) by simp, map_smul, smul_eq_mul]
    rw [he]
    have := h' _ (hm hz) (hp hz')
    change 0 < z.2 * C.height (z.1, l * z.2) * _
    linarith [this]

/-- Two charts around different points over the same point of the wall: if the first one contains
the centre of the second one, then the second one lies over the wall. -/
theorem IsFoldChart.height_eq_zero {C' : Chart E V} {ρ ρ' : ℝ}
    (h : IsFoldChart U A p s₀ δ₀ c₀ ρ C) (h' : IsFoldChart U A p s₀ δ₀ c₀ ρ' C')
    (hc₀ : InjOn c₀ (sideBox E s₀ δ₀)) (hδ₀ : 0 < δ₀) (hρ' : 0 < ρ') (hp : p (C'.param 0) = c₀ 0)
    (hm : C'.param 0 ∈ C.param '' sideBox E C.sides ρ) (hne : C'.param 0 ≠ C.param 0) {w : E × ℝ}
    (hw : w ∈ sideBox E C'.sides ρ') : C'.height w = 0 := by
  by_contra hw₀
  obtain ⟨⟨u, t⟩, hz, hz'⟩ := hm
  obtain ⟨h₁, h₂⟩ := h.map_eq _ hz
  obtain ⟨rfl, hh⟩ := Prod.mk.inj (hc₀ h₁ (zero_mem_sideBox hδ₀)
    (h₂.symm.trans ((congrArg p hz').trans hp)))
  have ht : t ≠ 0 := fun ht => hne (hz'.symm.trans (congrArg (fun t => C.param (0, t)) ht))
  obtain ⟨ε, hε, hpos⟩ := exists_pos_of_mem_sideBox hz ht
  rcases h.flat_or ε hε with hf | hf
  · -- the points of the second chart near its centre lie on the flat side of the first one
    have hw₂ : w.2 ≠ 0 := fun e => hw₀ ((congrArg (fun t => C'.height (w.1, t)) e).trans
      (h'.height_zero w.1 hw.1.1))
    obtain ⟨ε', hε', hpos'⟩ := exists_pos_of_mem_sideBox hw hw₂
    have hst := (h'.flat_or ε' hε').resolve_left fun hfl => hw₀ (hfl w hw hpos')
    obtain ⟨O, hO, hO'⟩ := h.isBoxChart.exists_isOpen_image
      (O := {z : E × ℝ | 0 < ((ε : ℤ) : ℝ) * z.2})
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
    have hc : Tendsto (fun r : ℝ => C'.param (r • w)) (𝓝[>] 0) (𝓝 (C'.param 0)) := by
      have h₀ : ContinuousAt C'.param 0 := h'.isBoxChart.contDiffOn.continuousOn.continuousAt
        (box_eq_ball (E := E) ▸ Metric.ball_mem_nhds _ hρ')
      refine h₀.tendsto.comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      exact ((continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ w))
    obtain ⟨r, hr, hr₀, hr₁⟩ := ((hc.eventually (hO.mem_nhds
      (hO'.ge ⟨_, ⟨hz, hpos⟩, hz'⟩).2)).and (Ioc_mem_nhdsGT one_pos)).exists
    have hrw := smul_mem_sideBox hr₀ hr₁ hw
    obtain ⟨O₁, -, hO₁⟩ := h'.isBoxChart.exists_isOpen
    have hU : C'.param (r • w) ∈ U ∩ O := ⟨(hO₁.ge ⟨_, hrw, rfl⟩).1, hr⟩
    rw [hO'] at hU
    obtain ⟨v, ⟨hv, hv'⟩, e⟩ := hU
    obtain ⟨h₃, h₄⟩ := h.map_eq v hv
    obtain ⟨h₅, h₆⟩ := h'.map_eq _ hrw
    have h₇ : C.height v = C'.height (r • w) :=
      congrArg Prod.snd (hc₀ h₃ h₅ (h₄.symm.trans ((congrArg p e).trans h₆)))
    have h₈ := hst _ hrw (by
      rw [Prod.smul_snd, smul_eq_mul, mul_left_comm]
      exact mul_pos hr₀ hpos')
    rw [← h₇, hf v hv hv', mul_zero, zero_mul] at h₈
    exact h₈.false
  · have h₃ := hf _ hz hpos
    rw [hh, mul_zero, zero_mul] at h₃
    exact h₃.false

/-- **Covers of folds.**  A proper map that is a fold near a point of the wall has finitely many
charts of the same size over a neighbourhood of this point. -/
theorem IsFoldAt.exists_isCover [FiniteDimensional ℝ E] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {X₀ A₀ : Set V'} {b : V'} (h : IsFoldAt E X₀ A₀ U A p b)
    (hp : ContinuousOn p U) (hproper : ∀ K ⊆ X₀, IsCompact K → IsCompact (U ∩ p ⁻¹' K)) :
    ∃ (s₀ : Set ℤˣ) (δ₀ : ℝ) (c₀ : E × ℝ → V') (φ₀ : V' → E × ℝ) (J : Type) (C : J → Chart E V)
      (δ : ℝ), c₀ 0 = b ∧ IsCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C δ := by
  obtain ⟨s₀, δ₀, c₀, φ₀, C, d, hδ₀, hc₀, hb, hw, hC, hflat⟩ := h
  have hinj : InjOn c₀ (sideBox E s₀ δ₀) := fun z hz z' hz' e =>
    (hc₀.left_inv z hz).symm.trans ((congrArg φ₀ e).trans (hc₀.left_inv z' hz'))
  have hX₀ : c₀ '' sideBox E s₀ δ₀ ⊆ X₀ := by
    obtain ⟨O, -, h⟩ := hc₀.exists_isOpen
    exact h ▸ inter_subset_left
  let K : Set V := {x ∈ U | p x = b}
  have hK : IsCompact K := by
    refine hproper {b} (singleton_subset_iff.2 (hX₀ ⟨0, zero_mem_sideBox hδ₀, hb⟩))
      isCompact_singleton
  have hU (x : K) {z : E × ℝ} (hz : z ∈ sideBox E (C x).sides (d x)) : (C x).param z ∈ U := by
    obtain ⟨O, -, h⟩ := (hC x).2.1.isBoxChart.exists_isOpen
    exact (h.ge ⟨z, hz, rfl⟩).1
  -- only finitely many charts do not lie over the wall
  let F : Set K := {x | ∃ z ∈ sideBox E (C x).sides (d x), (C x).height z ≠ 0}
  have hF : F.Finite := by
    choose O hO hO' using fun x : K => (hC x).2.1.isBoxChart.exists_isOpen
    obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => O ⟨x, hx⟩) fun x hx =>
      (hO _).mem_nhds ((hO' ⟨x, hx⟩).ge ⟨0, zero_mem_sideBox (hC _).1, (hC ⟨x, hx⟩).2.2⟩).2
    refine t.finite_toSet.subset fun y ⟨w, hw, hw₀⟩ => ?_
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht y.2)
    by_contra hyt
    refine hw₀ ((hC x).2.1.height_eq_zero (hC y).2.1 hinj hδ₀ (hC y).1 ?_ ?_ ?_ hw)
    · rw [(hC y).2.2, hb]
      exact y.2.2
    · rw [(hC y).2.2]
      exact (hO' x).le ⟨y.2.1, hy⟩
    · rw [(hC y).2.2, (hC x).2.2]
      exact fun e => hyt (Subtype.ext e ▸ hx)
  obtain ⟨G, hG, hG'⟩ := (hF.image Subtype.val).t2_separation
  -- charts that do not lie over the wall are made disjoint
  have hρ (x : K) : ∃ ρ, 0 < ρ ∧ ρ ≤ d x ∧ MapsTo (C x).param (box E ρ) (G x) := by
    have h₀ : ContinuousAt (C x).param 0 :=
      (hC x).2.1.isBoxChart.contDiffOn.continuousOn.continuousAt
        (box_eq_ball (E := E) ▸ Metric.ball_mem_nhds _ (hC x).1)
    obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 (h₀.preimage_mem_nhds
      ((hG x).2.mem_nhds ((hC x).2.2 ▸ (hG x).1)))
    exact ⟨min ρ (d x), lt_min hρ (hC x).1, min_le_right _ _, fun z hz =>
      h (Metric.ball_subset_ball (min_le_left _ _) (box_eq_ball.le hz))⟩
  choose ρ hρ₀ hρd hρG using hρ
  -- finitely many of them cover the points over `b`
  choose W hW hW' using fun x : K =>
    (hC x).2.1.isBoxChart.exists_isOpen_image (isOpen_thinBox (ρ x / 2) (ρ x / 2))
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => W ⟨x, hx⟩) fun x hx =>
    (hW _).mem_nhds ((hW' ⟨x, hx⟩).ge ⟨0, ⟨zero_mem_sideBox (hC _).1, by
      simpa using (half_pos (hρ₀ ⟨x, hx⟩))⟩, (hC ⟨x, hx⟩).2.2⟩).2
  obtain ⟨δ, ⟨hδ₁, hδ₂⟩, hδ⟩ : ∃ δ, (δ ≤ δ₀ ∧ ∀ x ∈ t, δ ≤ ρ x) ∧ 0 < δ :=
    ((((eventually_le_nhds hδ₀).filter_mono nhdsWithin_le_nhds).and
      ((Finset.eventually_all t).2 fun x _ =>
        (eventually_le_nhds (hρ₀ x)).filter_mono nhdsWithin_le_nhds)).and
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hl (x : K) : 0 < ρ x / δ := div_pos (hρ₀ x) hδ
  have hl' (x : K) : ρ x / δ * δ = ρ x := div_mul_cancel₀ _ hδ.ne'
  have hm (x : t) {z : E × ℝ} (hz : z ∈ sideBox E (C x.1).sides δ) :
      (z.1, ρ x / δ * z.2) ∈ sideBox E (C x.1).sides (ρ x) :=
    stretch_mem_sideBox (hl x) (hδ₂ x x.2) (hl' x).le hz
  have hm' (x : t) {z : E × ℝ} (hz : z ∈ sideBox E (C x.1).sides δ) :
      (z.1, ρ x / δ * z.2) ∈ sideBox E (C x.1).sides (d x) :=
    stretch_mem_sideBox (hl x) ((hδ₂ x x.2).trans (hρd x)) ((hl' x).trans_le (hρd x)) hz
  refine ⟨s₀, δ₀, c₀, φ₀, t, fun x => (C x.1).stretch (ρ x.1 / δ), δ, hb, inferInstance, hδ, hδ₁,
    hc₀, hw, fun x => (hC x.1).2.1.stretch (hl x) ((hδ₂ x x.2).trans (hρd x))
      ((hl' x).trans_le (hρd x)), fun i j hij z hz z' hz' e => ?_,
    fun i j u t t' h₁ h₂ h₃ h₄ v hv => hflat i.1 j.1 u _ _ (hm' i h₁) (hm' j h₂) h₃ h₄ v
      (hv.trans_le ((hδ₂ i i.2).trans (hρd i))) (hv.trans_le ((hδ₂ j j.2).trans (hρd j))), ?_⟩
  · by_contra h₀
    obtain ⟨h₁, h₂⟩ := (hC i).2.1.map_eq _ (hm' i hz)
    obtain ⟨h₃, h₄⟩ := (hC j).2.1.map_eq _ (hm' j hz')
    have h₅ := congrArg Prod.snd (hinj h₁ h₃ (h₂.symm.trans ((congrArg p e).trans h₄)))
    refine (hG' (mem_image_of_mem _ (show i.1 ∈ F from ⟨_, hm' i hz, h₀⟩))
      (mem_image_of_mem _ (show j.1 ∈ F from ⟨_, hm' j hz', fun h => h₀ (h₅.trans h)⟩))
      fun h => hij (Subtype.ext (Subtype.ext h))).le_bot
        ⟨hρG i (hm i hz).1, (congrArg (· ∈ G j) e).mpr (hρG j (hm j hz').1)⟩
  · -- the points over a small closed part of the chart of the target are a compact set
    choose O hO hO' using fun x : K =>
      (hC x).2.1.isBoxChart.exists_isOpen_image (isOpen_thinBox (δ / 2) (ρ x / 2))
    let Q : Set (E × ℝ) :=
      Metric.closedBall 0 (δ₀ / 2) ∩ {z | z.2 ∈ range (OpenCone.height (s := s₀))}
    have hQ : Q ⊆ sideBox E s₀ δ₀ := fun z hz =>
      ⟨box_eq_ball.ge (Metric.closedBall_subset_ball (half_lt_self hδ₀) hz.1), hz.2⟩
    have hQ' : IsCompact (c₀ '' Q) := ((isCompact_closedBall _ _).inter_right
      (OpenCone.isLinear_height.isClosedEmbedding.isClosed_range.preimage
        continuous_snd)).image_of_continuousOn
          (hc₀.contDiffOn.continuousOn.mono fun z hz => (hQ hz).1)
    have hL := (hproper _ ((image_mono hQ).trans hX₀) hQ').diff
      (isOpen_biUnion fun x (_ : x ∈ t) => hO x)
    have hM := (hL.image_of_continuousOn (hp.mono fun y hy => hy.1.1)).isClosed
    have hbM : b ∉ p '' ((U ∩ p ⁻¹' (c₀ '' Q)) \ ⋃ x ∈ t, O x) := by
      rintro ⟨y, ⟨⟨hy, -⟩, hy'⟩, e⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht ⟨hy, e⟩)
      obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := (hW' x).le ⟨hy, hyx⟩
      obtain ⟨h₁, h₂⟩ := (hC x).2.1.map_eq z hz
      have h₃ : z.1 = 0 := congrArg Prod.fst (hinj h₁ (zero_mem_sideBox hδ₀)
        (h₂.symm.trans (e.trans hb.symm)))
      exact hy' (mem_biUnion hx ((hO' x).ge ⟨z, ⟨hz, by simpa [h₃] using half_pos hδ, hz'.2⟩,
        rfl⟩).2)
    have hc : ContinuousAt c₀ 0 := hc₀.contDiffOn.continuousOn.continuousAt
      (box_eq_ball (E := E) ▸ Metric.ball_mem_nhds _ hδ₀)
    obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1
      (hc.preimage_mem_nhds (hM.isOpen_compl.mem_nhds (hb.symm ▸ hbM)))
    refine ⟨min η (δ₀ / 2), lt_min hη (half_pos hδ₀), ?_⟩
    rintro y hy ⟨z, hz, e⟩
    have hz₁ := box_eq_ball.le hz.1
    by_cases hyO : y ∈ ⋃ x ∈ t, O x
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hyO
      obtain ⟨w, ⟨hw, hw'⟩, rfl⟩ := (hO' x).le ⟨hy, hyx⟩
      refine ⟨⟨x, hx⟩, (w.1, (ρ x / δ)⁻¹ * w.2), ⟨⟨hw'.1, ?_⟩,
        mul_mem_range_height (inv_pos.2 (hl x)).le hw.2⟩,
        congrArg (C x).param (Prod.ext rfl (mul_inv_cancel_left₀ (hl x).ne' _))⟩
      rw [abs_mul, abs_of_pos (inv_pos.2 (hl x)), inv_mul_lt_iff₀ (hl x), ← mul_div_assoc, hl']
      exact hw'.2
    · exact absurd ⟨y, ⟨⟨hy, z, ⟨Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (min_le_right _ _) hz₁), hz.2⟩, e⟩, hyO⟩, e.symm⟩
          (h (Metric.ball_subset_ball (min_le_left _ _) hz₁))

end Topology.Fold

end
