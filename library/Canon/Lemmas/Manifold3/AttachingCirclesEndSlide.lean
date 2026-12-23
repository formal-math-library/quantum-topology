/-
An arc across a disc of a Heegaard surface is moved with its ends sliding along a lower circle.
-/
import Canon.Lemmas.Manifold3.AttachingCirclesArcMove

/-!
# An arc of an attaching circle moved with its ends

A lower circle runs along the boundary of a disc of the surface, crosses it in an arc and runs on
along the boundary. In a box around each stretch of the boundary a shear slides the end of the arc
along the boundary, and then the arc is moved inside the disc. So the arc may be replaced by any
other arc between the two stretches, the parts along the boundary lengthened or shortened.

## Main results

* `Manifold3.IsHeegaardDiagram.move_crosscut`.
-/

open Set Metric Topology Function

namespace Manifold3

open Jordan (IsArc)

/-- A motion of the parameters with compact support is carried into a space along an open
embedding. -/
theorem exists_isotopy_of_isOpenEmbedding {X E : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace E] {B : E → X} (hB : IsOpenEmbedding B) {θ : unitInterval × E → E}
    (hθ : Continuous θ) (hbij : ∀ t, Bijective fun z => θ (t, z)) (h1 : ∀ z, θ (1, z) = z)
    {K : Set E} (hK : IsCompact K) (hfix : ∀ t, ∀ z ∉ K, θ (t, z) = z) :
    ∃ Ψ : unitInterval × X → X, Continuous Ψ ∧ (∀ t, Bijective fun y => Ψ (t, y)) ∧
      (∀ y, Ψ (1, y) = y) ∧ (∀ t z, Ψ (t, B z) = B (θ (t, z))) ∧
      ∀ t, ∀ y ∉ range B, Ψ (t, y) = y := by
  let Ψ : unitInterval × X → X := fun p => extend B (fun z => B (θ (p.1, z))) id p.2
  have hin : ∀ t z, Ψ (t, B z) = B (θ (t, z)) := fun t z => hB.injective.extend_apply _ _ z
  have hout : ∀ t, ∀ y ∉ range B, Ψ (t, y) = y := fun t y hy => extend_apply' _ _ _ hy
  refine ⟨Ψ, continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_, fun t => ⟨fun y y' h => ?_, fun y => ?_⟩,
    fun y => ?_, hin, hout⟩
  · by_cases hy : y ∈ range B
    · obtain ⟨z, rfl⟩ := hy
      refine ((IsOpenEmbedding.id.prodMap hB).continuousAt_iff (x := (t, z))).1 ?_
      rw [show Ψ ∘ Prod.map id B = B ∘ θ from funext fun q => hin q.1 q.2]
      exact (hB.continuous.comp hθ).continuousAt
    · refine continuousAt_snd.congr ?_
      filter_upwards [(continuous_snd.tendsto (t, y)).eventually
        ((hK.image hB.continuous).isClosed.isOpen_compl.mem_nhds
          fun h => hy (image_subset_range _ _ h))] with q hq
      by_cases hqr : q.2 ∈ range B
      · obtain ⟨z, hz⟩ := hqr
        rw [show Ψ q = B (θ (q.1, z)) by rw [← hin, hz], hfix _ z fun h => hq ⟨z, h, hz⟩, hz]
      · exact (hout q.1 q.2 hqr).symm
  · by_cases hy : y ∈ range B <;> by_cases hy' : y' ∈ range B
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨z', rfl⟩ := hy'
      simp only [hin] at h
      rw [(hbij t).1 (hB.injective h)]
    · obtain ⟨z, rfl⟩ := hy
      simp only [hin, hout t y' hy'] at h
      exact absurd ⟨_, h⟩ hy'
    · obtain ⟨z', rfl⟩ := hy'
      simp only [hin, hout t y hy] at h
      exact absurd ⟨_, h.symm⟩ hy
    · simpa only [hout t y hy, hout t y' hy'] using h
  · by_cases hy : y ∈ range B
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨w, hw⟩ := (hbij t).2 z
      exact ⟨B w, (hin t w).trans (congrArg B hw)⟩
    · exact ⟨y, hout t y hy⟩
  · by_cases hy : y ∈ range B
    · obtain ⟨z, rfl⟩ := hy
      rw [hin, h1]
    · exact hout 1 y hy

/-- A shear of the plane along the first axis with compact support takes one point of the axis to
another one, keeping the heights and the order along the lines of equal height. -/
theorem exists_shear (p q : ℝ) :
    ∃ (θ : unitInterval × ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ)), Continuous θ ∧
      (∀ t, Bijective fun z => θ (t, z)) ∧ (∀ z, θ (1, z) = z) ∧ IsCompact K ∧
      (∀ t, ∀ z ∉ K, θ (t, z) = z) ∧ θ (0, (p, 0)) = (q, 0) ∧ (∀ t z, (θ (t, z)).2 = z.2) ∧
      ∀ t (w : ℝ), StrictMono fun x => (θ (t, (x, w))).1 := by
  let tent : ℝ → ℝ := fun s => max 0 (1 - |s|)
  have htc : Continuous tent := by fun_prop
  have ht0 : ∀ s, 0 ≤ tent s ∧ tent s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg s])⟩
  have htlip : ∀ a b, |tent a - tent b| ≤ |a - b| := fun a b => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    calc |(1 - |a|) - (1 - |b|)| = |(|b| - |a|)| := by ring_nf
      _ ≤ |b - a| := abs_abs_sub_abs_le_abs_sub b a
      _ = |a - b| := abs_sub_comm b a
  set R : ℝ := 2 * |q - p| + 1 with hR
  have hR0 : 0 < R := by positivity
  let f : unitInterval → ℝ → ℝ → ℝ := fun t w x =>
    x + (1 - (t : ℝ)) * tent w * (q - p) * tent ((x - p) / R)
  have hc : ∀ (t : unitInterval) w, |(1 - (t : ℝ)) * tent w * (q - p)| ≤ |q - p| := fun t w => by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 t.2.2), abs_of_nonneg (ht0 w).1]
    refine mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ ?_ (ht0 w).1 (ht0 w).2)
    linarith [t.2.1]
  have hmono : ∀ t w, StrictMono (f t w) := fun t w x y hxy => by
    have h1 : |tent ((x - p) / R) - tent ((y - p) / R)| ≤ (y - x) / R := by
      refine (htlip _ _).trans_eq ?_
      rw [← sub_div, abs_div, abs_of_pos hR0, show x - p - (y - p) = -(y - x) by ring, abs_neg,
        abs_of_pos (sub_pos.2 hxy)]
    have h2 : |(1 - (t : ℝ)) * tent w * (q - p) * (tent ((x - p) / R) - tent ((y - p) / R))| ≤
        |q - p| * ((y - x) / R) := by
      rw [abs_mul]
      exact mul_le_mul (hc t w) h1 (abs_nonneg _) (abs_nonneg _)
    have h3 : |q - p| * ((y - x) / R) < y - x := by
      rw [← mul_div_assoc, div_lt_iff₀ hR0, mul_comm (y - x)]
      exact mul_lt_mul_of_pos_right (by linarith [abs_nonneg (q - p)]) (sub_pos.2 hxy)
    show x + _ < y + _
    nlinarith [le_abs_self ((1 - (t : ℝ)) * tent w * (q - p) *
      (tent ((x - p) / R) - tent ((y - p) / R))), h2, h3]
  have htent1 : ∀ s, 1 ≤ |s| → tent s = 0 := fun s hs => max_eq_left (by linarith)
  refine ⟨fun z => (f z.1 z.2.2 z.2.1, z.2.2), Icc (p - R) (p + R) ×ˢ Icc (-1) 1, by fun_prop,
    fun t => ⟨fun a b h => ?_, fun z => ?_⟩, fun z => ?_, isCompact_Icc.prod isCompact_Icc,
    fun t z hz => ?_, ?_, fun t z => rfl, fun t w => hmono t w⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    simp only at h₁ h₂
    rw [h₂] at h₁
    exact Prod.ext ((hmono t b.2).injective h₁) h₂
  · have hfc : Continuous (f t z.2) := by fun_prop
    have hle : ∀ x, |f t z.2 x - x| ≤ |q - p| := fun x => by
      rw [show f t z.2 x - x = (1 - (t : ℝ)) * tent z.2 * (q - p) * tent ((x - p) / R) by ring,
        abs_mul, abs_of_nonneg (ht0 _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ht0 _).2).trans (hc t z.2)
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (show z.1 - |q - p| ≤ z.1 + |q - p| by linarith [abs_nonneg (q - p)]) hfc.continuousOn
      (show z.1 ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hle (z.1 - |q - p|))).2],
        by linarith [(abs_le.1 (hle (z.1 + |q - p|))).1]⟩)
    exact ⟨(x, z.2), Prod.ext hx rfl⟩
  · exact Prod.ext (by simp [f]) rfl
  · refine Prod.ext ?_ rfl
    show z.1 + _ = z.1
    by_cases hw : 1 ≤ |z.2|
    · rw [htent1 _ hw]; ring
    · have hx : 1 ≤ |(z.1 - p) / R| := by
        rw [abs_div, abs_of_pos hR0, le_div_iff₀ hR0, one_mul]
        by_contra! hlt
        obtain ⟨l₁, l₂⟩ := abs_lt.1 hlt
        obtain ⟨l₃, l₄⟩ := abs_lt.1 (not_le.1 hw)
        exact hz ⟨⟨by linarith, by linarith⟩, l₃.le, l₄.le⟩
      rw [htent1 _ hx]; ring
  · refine Prod.ext ?_ rfl
    simp [f, tent]

variable {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- An increasing function keeps rays. -/
theorem cond_le_iff {f : ℝ → ℝ} (hf : StrictMono f) (s : Bool) (p x : ℝ) :
    (cond s (f p ≤ f x) (f x ≤ f p)) ↔ cond s (p ≤ x) (x ≤ p) := by
  cases s <;> exact hf.le_iff_le

/-- **An arc across a disc moved with its ends.** The lower circle `c` consists of the arc `v`
across the disc `e`, from the point `p j` of the axis of the box `B j`, `j : Bool`, to the other
one, and of a part `K` off the open disc which meets each box in the ray of the axis from `p j` in
the direction `dir j`; the axis lies on the boundary of the disc, the upper half of the box in the
open disc and the lower one outside, and the other lower circles miss the disc and the boxes.
Then the circle through another arc `v'`, from `q j` to the other one, and the part `K'` which
meets the boxes in the rays from `q j`, completes again a diagram. -/
theorem IsHeegaardDiagram.move_crosscut {a a' b : Fin g → Circle → M}
    (h : IsHeegaardDiagram g H₁ H₂ a b) (ha' : ∀ i, IsEmbedding (a' i))
    {e : closedBall (0 : ℂ) 1 → M} (he : IsEmbedding e) (hesub : range e ⊆ H₁ ∩ H₂)
    {B : Bool → ℝ × ℝ → M} (hB : ∀ j, IsEmbedding (B j)) (hBsub : ∀ j, range (B j) ⊆ H₁ ∩ H₂)
    (hBd : Disjoint (range (B false)) (range (B true)))
    (hhigh : ∀ j x w, 0 < w → B j (x, w) ∈ e '' {z | ‖(z : ℂ)‖ < 1})
    (haxis : ∀ j x, B j (x, 0) ∈ e '' {z | ‖(z : ℂ)‖ = 1})
    (hlow : ∀ j x w, w < 0 → B j (x, w) ∉ range e)
    (c : Fin g) {v v' K K' : Set M} (p q : Bool → ℝ) (dir : Bool → Bool)
    (hv : IsArc v (B false (p false, 0)) (B true (p true, 0)))
    (hv' : IsArc v' (B false (q false, 0)) (B true (q true, 0)))
    (hvin : v \ {B false (p false, 0), B true (p true, 0)} ⊆ e '' {z | ‖(z : ℂ)‖ < 1})
    (hv'in : v' \ {B false (q false, 0), B true (q true, 0)} ⊆ e '' {z | ‖(z : ℂ)‖ < 1})
    (hac : range (a c) = K ∪ v) (hac' : range (a' c) = K' ∪ v')
    (hKe : Disjoint K (e '' {z | ‖(z : ℂ)‖ < 1}))
    (hK'e : Disjoint K' (e '' {z | ‖(z : ℂ)‖ < 1}))
    (hKB : ∀ j x w, B j (x, w) ∈ K ↔ w = 0 ∧ cond (dir j) (p j ≤ x) (x ≤ p j))
    (hK'B : ∀ j x w, B j (x, w) ∈ K' ↔ w = 0 ∧ cond (dir j) (q j ≤ x) (x ≤ q j))
    (hKK' : K' \ (range (B false) ∪ range (B true)) = K \ (range (B false) ∪ range (B true)))
    (hother : ∀ i, i ≠ c → range (a' i) = range (a i) ∧
      Disjoint (range (a i)) (range e ∪ (range (B false) ∪ range (B true)))) :
    IsHeegaardDiagram g H₁ H₂ a' b := by
  classical
  have hs := h.isHeegaardSplitting
  let B' : Bool → ℝ × ℝ → ↥(H₁ ∩ H₂) := fun j z => ⟨B j z, hBsub j (mem_range_self z)⟩
  have hBe : ∀ j, IsEmbedding (B' j) := fun j =>
    (hB j).codRestrict _ fun z => hBsub j (mem_range_self z)
  have hBo : ∀ j, IsOpenEmbedding (B' j) := fun j => by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hBe j).continuous (hBe j).injective
      fun W hW => ?_
    have := hs.isOpen_image_of_injOn
      (hW.preimage Complex.equivRealProdCLM.continuous) (f := B' j ∘ Complex.equivRealProdCLM)
      ((hBe j).continuous.comp Complex.equivRealProdCLM.continuous).continuousOn
      fun z _ z' _ hz => Complex.equivRealProdCLM.injective ((hBe j).injective hz)
    rwa [image_comp, image_preimage_eq _ Complex.equivRealProdCLM.surjective] at this
  choose θ Kθ hθc hθb hθ1 hKθ hθfix hθ0 hθw hθm using fun j => exists_shear (p j) (q j)
  choose Ψ hΨc hΨb hΨ1 hΨin hΨout using fun j =>
    exists_isotopy_of_isOpenEmbedding (hBo j) (hθc j) (hθb j) (hθ1 j) (hKθ j) (hθfix j)
  let Φ : unitInterval × ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂) := fun y => Ψ true (y.1, Ψ false y)
  have hΦc : Continuous Φ := (hΨc true).comp (continuous_fst.prodMk (hΨc false))
  have hΦb : ∀ t, Bijective fun y => Φ (t, y) := fun t => (hΨb true t).comp (hΨb false t)
  have hΦ1 : ∀ y, Φ (1, y) = y := fun y => by simp [Φ, hΨ1]
  set h₀ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂) := fun y => Φ (0, y)
  have hnot : ∀ {j j' : Bool} (z : ℝ × ℝ), j ≠ j' → B' j z ∉ range (B' j') := by
    rintro j j' z hjj ⟨z', hz'⟩
    have e₁ : B j' z' = B j z := congrArg Subtype.val hz'
    cases j <;> cases j' <;>
      first
      | exact hjj rfl
      | exact Set.disjoint_left.1 hBd ⟨_, rfl⟩ ⟨_, e₁⟩
      | exact Set.disjoint_left.1 hBd ⟨_, rfl⟩ ⟨_, e₁.symm⟩
  have hbox : ∀ j z, h₀ (B' j z) = B' j (θ j (0, z)) := fun j z => by
    show Ψ true (0, Ψ false (0, B' j z)) = _
    cases j
    · rw [hΨin, hΨout true 0 _ (hnot _ (by decide))]
    · rw [hΨout false 0 _ (hnot _ (by decide)), hΨin]
  have hoff : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range (B false) ∪ range (B true) → h₀ y = y := by
    intro y hy
    have hy' : ∀ j, y ∉ range (B' j) := fun j ⟨z, hz⟩ => hy (by
      cases j
      · exact Or.inl ⟨z, congrArg Subtype.val hz⟩
      · exact Or.inr ⟨z, congrArg Subtype.val hz⟩)
    show Ψ true (0, Ψ false (0, y)) = y
    rw [hΨout false 0 y (hy' false), hΨout true 0 y (hy' true)]
  -- the shears keep the open disc and the part off it
  have hcases : ∀ y : ↥(H₁ ∩ H₂), (∃ j z, y = B' j z) ∨
      (y : M) ∉ range (B false) ∪ range (B true) := fun y => by
    by_cases hy : (y : M) ∈ range (B false) ∪ range (B true)
    · rcases hy with ⟨z, hz⟩ | ⟨z, hz⟩
      exacts [Or.inl ⟨false, z, Subtype.ext hz.symm⟩, Or.inl ⟨true, z, Subtype.ext hz.symm⟩]
    · exact Or.inr hy
  have hball : ∀ y, (h₀ y : M) ∈ e '' {z | ‖(z : ℂ)‖ < 1} ↔
      (y : M) ∈ e '' {z | ‖(z : ℂ)‖ < 1} := fun y => by
    rcases hcases y with ⟨j, ⟨x, w⟩, rfl⟩ | hy
    · rw [hbox]
      have key : ∀ x w, B j (x, w) ∈ e '' {z | ‖(z : ℂ)‖ < 1} ↔ 0 < w := fun x w => by
        refine ⟨fun hm => ?_, hhigh j x w⟩
        rcases lt_trichotomy w 0 with hw | rfl | hw
        · exact absurd (image_subset_range _ _ hm) (hlow j x w hw)
        · obtain ⟨z, hz, hze⟩ := haxis j x
          obtain ⟨z', hz', hze'⟩ := hm
          rw [he.injective (hze'.trans hze.symm)] at hz'
          exact absurd (hz : ‖(z : ℂ)‖ = 1) (ne_of_lt hz')
        · exact hw
      obtain ⟨x', hx'⟩ : ∃ x', θ j (0, (x, w)) = (x', w) :=
        ⟨(θ j (0, (x, w))).1, Prod.ext rfl (hθw j 0 (x, w))⟩
      rw [hx']
      exact (key x' w).trans (key x w).symm
    · rw [hoff y hy]
  have hKimg : ∀ y : ↥(H₁ ∩ H₂), (h₀ y : M) ∈ K' ↔ (y : M) ∈ K := fun y => by
    rcases hcases y with ⟨j, ⟨x, w⟩, rfl⟩ | hy
    · rw [hbox]
      have e₁ : θ j (0, (x, w)) = ((θ j (0, (x, w))).1, w) := Prod.ext rfl (hθw j 0 (x, w))
      show B j (θ j (0, (x, w))) ∈ K' ↔ B j (x, w) ∈ K
      rw [e₁, hK'B, hKB]
      refine and_congr_right fun hw => ?_
      subst hw
      have hq : (θ j (0, (p j, 0))).1 = q j := by rw [hθ0]
      conv_lhs => rw [← hq]
      exact cond_le_iff (hθm j 0 0) _ _ _
    · rw [hoff y hy]
      exact ⟨fun hm => (hKK'.subset ⟨hm, hy⟩).1, fun hm => (hKK'.superset ⟨hm, hy⟩).1⟩
  -- the circles after the shears
  let a₂ : Fin g → Circle → M := fun i u => h₀ ⟨a i u, h.lower_subset i (mem_range_self u)⟩
  have hinj : Injective h₀ := (hΦb 0).1
  have ha₂ : ∀ i, IsEmbedding (a₂ i) := fun i => by
    have hc : Continuous (a₂ i) := continuous_subtype_val.comp ((hΦc.comp
      (continuous_const.prodMk continuous_id)).comp
        ((h.lower_isEmbedding i).continuous.subtype_mk _))
    refine (hc.isClosedEmbedding fun u u' hu => ?_).isEmbedding
    exact (h.lower_isEmbedding i).injective (congrArg Subtype.val (hinj (Subtype.ext hu)) :)
  have hr₂ : ∀ i, range (a₂ i) =
      (fun y => ((Φ (0, y) : ↥(H₁ ∩ H₂)) : M)) '' (Subtype.val ⁻¹' range (a i)) := fun i => by
    ext x
    exact ⟨fun ⟨u, hu⟩ => ⟨⟨a i u, h.lower_subset i (mem_range_self u)⟩, mem_range_self u, hu⟩,
      fun ⟨y, ⟨u, hu⟩, hy⟩ => ⟨u,
        (congrArg (fun z => (h₀ z : M)) (Subtype.ext hu : (⟨a i u, _⟩ : ↥(H₁ ∩ H₂)) = y)).trans hy⟩⟩
  have hmem₂ : ∀ i (y : ↥(H₁ ∩ H₂)), (h₀ y : M) ∈ range (a₂ i) ↔ (y : M) ∈ range (a i) :=
    fun i y => by
      rw [hr₂]
      exact ⟨fun ⟨z, hz, hzy⟩ => hinj (Subtype.ext hzy) ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  have hd₂ : IsHeegaardDiagram g H₁ H₂ a₂ b := h.map_lower_isotopy hΦc hΦb hΦ1 ha₂ hr₂
  -- in the disc the arc after the shears and the new one
  have hvmem : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∈ e '' {z | ‖(z : ℂ)‖ < 1} →
      ((y : M) ∈ range (a c) ↔ (y : M) ∈ v) := fun y hy => by
    rw [hac]
    exact ⟨fun hm => hm.resolve_left fun hk => Set.disjoint_left.1 hKe hk hy, Or.inr⟩
  have hsurf : ∀ {i x}, x ∈ range (a i) → x ∈ H₁ ∩ H₂ := fun {i x} hx => h.lower_subset i hx
  have hvsub : v ⊆ H₁ ∩ H₂ := fun x hx => hsurf (i := c) (hac.superset (Or.inr hx))
  let F : M → M := fun x => if hx : x ∈ H₁ ∩ H₂ then h₀ ⟨x, hx⟩ else x
  have hF : ∀ y : ↥(H₁ ∩ H₂), F y = h₀ y := fun y => dif_pos y.2
  have hFc : ContinuousOn F (H₁ ∩ H₂) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (hΦc.comp (continuous_const.prodMk continuous_id))).congr
      fun y => (hF y).symm
  have hFend : ∀ j, F (B j (p j, 0)) = B j (q j, 0) := fun j => by
    rw [show F (B j (p j, 0)) = h₀ (B' j (p j, 0)) from hF (B' j (p j, 0)), hbox, hθ0]
  have hFv : IsArc (F '' v) (B false (q false, 0)) (B true (q true, 0)) := by
    rw [← hFend false, ← hFend true]
    refine hv.image (hFc.mono hvsub) fun x hx x' hx' hxx => ?_
    rw [show F x = h₀ ⟨x, hvsub hx⟩ from hF ⟨x, _⟩,
      show F x' = h₀ ⟨x', hvsub hx'⟩ from hF ⟨x', _⟩] at hxx
    exact congrArg Subtype.val (hinj (Subtype.ext hxx))
  have hFvin : F '' v \ {B false (q false, 0), B true (q true, 0)} ⊆
      e '' {z | ‖(z : ℂ)‖ < 1} := by
    rintro - ⟨⟨x, hx, rfl⟩, hne⟩
    rw [show F x = h₀ ⟨x, hvsub hx⟩ from hF ⟨x, _⟩, hball]
    refine hvin ⟨hx, ?_⟩
    rintro (rfl | rfl)
    · exact hne (Or.inl (hFend false))
    · exact hne (Or.inr (hFend true))
  let g' : M → ℂ := extend e Subtype.val 0
  have hg' : ∀ z, g' (e z) = z := fun z => he.injective.extend_apply _ _ z
  have hg'c : ContinuousOn g' (range e) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine he.toHomeomorph.isQuotientMap.continuous_iff.2 ?_
    exact continuous_subtype_val.congr fun z => (hg' z).symm
  obtain ⟨zp, hzp, hep⟩ := haxis false (q false)
  obtain ⟨zq, hzq, heq⟩ := haxis true (q true)
  have harc : ∀ {w : Set M}, IsArc w (B false (q false, 0)) (B true (q true, 0)) →
      w \ {B false (q false, 0), B true (q true, 0)} ⊆ e '' {z | ‖(z : ℂ)‖ < 1} →
      IsArc (g' '' w) (zp : ℂ) (zq : ℂ) ∧ g' '' w ⊆ ball 0 1 ∪ {(zp : ℂ), (zq : ℂ)} ∧
        ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ g' '' w ↔ e z ∈ w := by
    intro w hw hwin
    have hwe : w ⊆ range e := fun x hx => by
      by_cases hx' : x ∈ ({B false (q false, 0), B true (q true, 0)} : Set M)
      · rcases hx' with rfl | rfl
        exacts [⟨zp, hep⟩, ⟨zq, heq⟩]
      · exact image_subset_range _ _ (hwin ⟨hx, hx'⟩)
    refine ⟨?_, ?_, fun z => ⟨?_, fun hz => ⟨e z, hz, hg' z⟩⟩⟩
    · rw [← hg' zp, ← hg' zq, hep, heq]
      refine hw.image (hg'c.mono hwe) fun x hx x' hx' hxx => ?_
      obtain ⟨z, rfl⟩ := hwe hx
      obtain ⟨z', rfl⟩ := hwe hx'
      rw [hg', hg'] at hxx
      rw [Subtype.ext hxx]
    · rintro - ⟨x, hx, rfl⟩
      by_cases hx' : x ∈ ({B false (q false, 0), B true (q true, 0)} : Set M)
      · rcases hx' with rfl | rfl
        · exact Or.inr (Or.inl (by rw [← hep, hg']))
        · exact Or.inr (Or.inr (by rw [← heq, hg']; rfl))
      · obtain ⟨z, hz, rfl⟩ := hwin ⟨hx, hx'⟩
        exact Or.inl (by rw [hg']; exact mem_ball_zero_iff.2 hz)
    · rintro ⟨x, hx, hxz⟩
      obtain ⟨z', rfl⟩ := hwe hx
      rw [hg'] at hxz
      rwa [← Subtype.ext hxz]
  obtain ⟨hL, hLb, hLmem⟩ := harc hFv hFvin
  obtain ⟨hL', hL'b, hL'mem⟩ := harc hv' hv'in
  have hor : ∀ i, i ≠ c → ∀ x, x ∈ range (a₂ i) ↔ x ∈ range (a i) := fun i hi x => by
    have hfree : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∈ range (a i) → h₀ y = y := fun y hy =>
      hoff y fun hb => Set.disjoint_left.1 (hother i hi).2 hy (Or.inr hb)
    rw [hr₂]
    constructor
    · rintro ⟨y, hy, rfl⟩
      show (h₀ y : M) ∈ range (a i)
      rw [hfree y hy]
      exact hy
    · exact fun hx => ⟨⟨x, hsurf hx⟩, hx, congrArg Subtype.val (hfree ⟨x, hsurf hx⟩ hx)⟩
  refine hd₂.replace_arc he hesub c (L := g' '' (F '' v)) (L' := g' '' v') hzp hzq hL hL' hLb hL'b
    (fun z hz => ?_) (fun z hz => ?_) (fun i hi z _ => ⟨fun hm => ?_, fun hm => ?_⟩) ha'
    (fun i => ?_)
  · rw [hLmem]
    have hzb : e z ∈ e '' {z | ‖(z : ℂ)‖ < 1} := ⟨z, hz, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, h₀ y = ⟨e z, hesub (mem_range_self z)⟩ := (hΦb 0).2 _
    have hyb : (y : M) ∈ e '' {z | ‖(z : ℂ)‖ < 1} := by
      rw [← hball, hy]
      exact hzb
    rw [show e z = (h₀ y : M) from (congrArg Subtype.val hy).symm, hmem₂, hvmem y hyb]
    refine ⟨fun hm => ⟨y, hm, hF y⟩, ?_⟩
    rintro ⟨x, hx, hxy⟩
    rw [show F x = h₀ ⟨x, hvsub hx⟩ from hF ⟨x, _⟩] at hxy
    rwa [← hinj (Subtype.ext hxy)]
  · rw [hL'mem, hac']
    exact ⟨fun hm => hm.resolve_left fun hk => Set.disjoint_left.1 hK'e hk ⟨z, hz, rfl⟩, Or.inr⟩
  · exact Set.disjoint_left.1 (hother i hi).2 ((hor i hi _).1 hm) (Or.inl (mem_range_self z))
  · rw [(hother i hi).1] at hm
    exact Set.disjoint_left.1 (hother i hi).2 hm (Or.inl (mem_range_self z))
  by_cases hi : i = c
  swap
  · rw [(hother i hi).1]
    exact congrArg (· \ _) (Set.ext fun x => (hor i hi x).symm)
  subst hi
  -- off the open disc only the parts along the boundary, and the ends
  ext x
  simp only [Set.mem_sdiff, and_congr_left_iff]
  intro hxb
  rw [hac', hr₂, hac]
  constructor
  · rintro (hx | hx)
    · have hxs : x ∈ H₁ ∩ H₂ := by
        by_cases hb : x ∈ range (B false) ∪ range (B true)
        · exact hb.elim (fun hb => hBsub _ hb) fun hb => hBsub _ hb
        · exact hsurf (i := i) (hac.superset (Or.inl (hKK'.subset ⟨hx, hb⟩).1))
      obtain ⟨y, hy⟩ : ∃ y, h₀ y = ⟨x, hxs⟩ := (hΦb 0).2 _
      refine ⟨y, Or.inl ((hKimg y).1 ?_), congrArg Subtype.val hy⟩
      rwa [hy]
    · by_cases hx' : x ∈ ({B false (q false, 0), B true (q true, 0)} : Set M)
      · rcases hx' with rfl | rfl
        · exact ⟨B' false (p false, 0), Or.inr hv.left_mem,
            ((hF (B' false (p false, 0))).symm.trans (hFend false))⟩
        · exact ⟨B' true (p true, 0), Or.inr hv.right_mem,
            ((hF (B' true (p true, 0))).symm.trans (hFend true))⟩
      · exact absurd (hv'in ⟨hx, hx'⟩) hxb
  · rintro ⟨y, hy | hy, rfl⟩
    · exact Or.inl ((hKimg y).2 hy)
    · refine Or.inr ?_
      by_cases hy' : (y : M) ∈ ({B false (p false, 0), B true (p true, 0)} : Set M)
      · show (h₀ y : M) ∈ v'
        rw [← hF]
        rcases hy' with e₁ | e₁ <;> rw [e₁, hFend]
        exacts [hv'.left_mem, hv'.right_mem]
      · exact absurd ((hball y).2 (hvin ⟨hy, hy'⟩)) hxb

end Manifold3
