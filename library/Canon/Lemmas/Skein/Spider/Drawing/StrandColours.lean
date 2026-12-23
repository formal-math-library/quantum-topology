/-
The colours of the strands of a plane graph that is drawn by layers.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Charts
import Canon.Lemmas.Skein.Spider.Drawing.EdgePoints
import Canon.Lemmas.Skein.Spider.Drawing.Edges

/-!
# The colours of the strands of a layered plane graph

Let the edges of a plane graph be coloured, with the dual colour when they are read backwards, and
let the graph be drawn by layers. Then each straight strand has a colour, read upwards. Strands that
go on beside a piece have the same colour, and the two strands of a cup or a cap have dual colours.

## Main definitions

* `Skein.WebDrawing.HasColour`: the colour of an edge near a point, read in a given direction.

## Main results

* `Skein.WebDrawing.IsEdgePoint.exists_hasColour`: edges have colours in a given direction.
* `Skein.WebDrawing.Numbers.eq_of_merge`, `Skein.WebDrawing.Numbers.eq_of_cup`,
  `Skein.WebDrawing.Numbers.eq_of_cap`: the colours of the strands of a layered plane graph.
-/

open Set Topology Filter

namespace Skein.WebDrawing

variable {C X : Type*} {τ : C → C} {G : Set ℂ} {V : ℂ → ℂ → Set (C ⊕ X)} {ρ ρ' : ℂ → ℝ}
  {σ : ℝ → ℂ} {K : Set ℝ} {z₀ z : ℂ} {c c' : C}

/-- From the points of the graph near `z₀` one sees the colour `c` where `ρ` grows, and the dual
colour where it decreases. -/
def HasColour (τ : C → C) (G : Set ℂ) (V : ℂ → ℂ → Set (C ⊕ X)) (ρ : ℂ → ℝ) (z₀ : ℂ) (c : C) :
    Prop :=
  ∀ᶠ z in 𝓝[G] z₀, ∀ᶠ w in 𝓝[G] z,
    V z w = {a | ρ z < ρ w ∧ a = .inl c ∨ ρ w < ρ z ∧ a = .inl (τ c)}

/-- The colour is the same near a point. -/
theorem HasColour.eventually (h : HasColour τ G V ρ z₀ c) :
    ∀ᶠ z in 𝓝[G] z₀, HasColour τ G V ρ z c :=
  eventually_eventually_nhdsWithin.2 h

/-- An arc with a position has points before each of its points. -/
theorem frequently_lt (hσ : Continuous σ) (hρσ : ∀ s, ρ (σ s) = s) (hK : IsLowerSet K)
    (hG : ∀ᶠ z in 𝓝 z₀, z ∈ G ↔ ρ z ∈ K ∧ σ (ρ z) = z) (hz₀ : z₀ ∈ G) :
    ∃ᶠ w in 𝓝[G] z₀, ρ w < ρ z₀ := by
  obtain ⟨h₁, h₂⟩ := hG.self_of_nhds.1 hz₀
  have h₃ : Tendsto σ (𝓝[<] (ρ z₀)) (𝓝 z₀) := by
    conv_rhs => rw [← h₂]
    exact (hσ.tendsto _).mono_left nhdsWithin_le_nhds
  have h₄ : Tendsto σ (𝓝[<] (ρ z₀)) (𝓝[G] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h₃, ?_⟩
    filter_upwards [self_mem_nhdsWithin, h₃.eventually hG] with s hs h
    exact h.2 (by rw [hρσ]; exact ⟨hK (mem_Iio.1 hs).le h₁, rfl⟩)
  refine h₄.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rwa [hρσ]

/-- The colour of an edge near a point, read in a given direction, is unique. -/
theorem HasColour.eq (h : HasColour τ G V ρ z₀ c) (h' : HasColour τ G V ρ z₀ c')
    (hτ : Function.Injective τ) (hz₀ : z₀ ∈ G) (hne : ∃ᶠ w in 𝓝[G] z₀, ρ w ≠ ρ z₀) : c = c' := by
  obtain ⟨w, h₁, h₂, h₃⟩ := (hne.and_eventually
    ((h.self_of_nhdsWithin hz₀).and (h'.self_of_nhdsWithin hz₀))).exists
  rw [h₂, Set.ext_iff] at h₃
  rcases h₁.lt_or_gt with h₁ | h₁
  · exact hτ (by simpa [h₁, h₁.not_gt] using h₃ (.inl (τ c)))
  · simpa [h₁, h₁.not_gt] using h₃ (.inl c)

/-- **Colours in a given direction.** -/
theorem IsEdgePoint.exists_hasColour (hτ : Function.Involutive τ) (h : IsEdgePoint τ G V z₀)
    (hz₀ : z₀ ∈ G) (hρ : Continuous ρ) (hσ : Continuous σ) (hρσ : ∀ s, ρ (σ s) = s)
    (hK : IsLowerSet K) (hG : ∀ᶠ z in 𝓝 z₀, z ∈ G ↔ ρ z ∈ K ∧ σ (ρ z) = z) :
    ∃ c, HasColour τ G V ρ z₀ c := by
  obtain ⟨ρ', σ', K', c', -, -, -, -, hG', hV⟩ := id h
  let M (c : C) : ℂ → ℂ → Set (C ⊕ X) := fun z w =>
    {a | ρ z < ρ w ∧ a = .inl c ∨ ρ w < ρ z ∧ a = .inl (τ c)}
  have key (c : C) (hc : Meets (.refl ℂ) G V (M c) z₀) : HasColour τ G V ρ z₀ c := by
    have hM : IsEdgePoint τ G (M c) z₀ :=
      ⟨ρ, σ, K, c, hρ, hσ, hρσ, hK, hG, .of_forall fun _ => .of_forall fun _ => rfl⟩
    filter_upwards [(h.eventually hτ (ψ := .refl ℂ) (image_id G) hz₀ hM).self_of_nhdsWithin hz₀]
      with z hz
    exact (hz hc).2
  have h₁ : ∃ᶠ w in 𝓝[G] z₀, w ≠ z₀ ∧ V z₀ w = M c' z₀ w ∨ w ≠ z₀ ∧ V z₀ w = M (τ c') z₀ w := by
    have hG'' : ∀ᶠ w in 𝓝[G] z₀, w ∈ G ↔ ρ' w ∈ K' ∧ σ' (ρ' w) = w := nhdsWithin_le_nhds hG'
    refine ((frequently_lt hσ hρσ hK hG hz₀).and_eventually ((hV.self_of_nhdsWithin hz₀).and
      (hG''.and self_mem_nhdsWithin))).mono fun w ⟨h₂, h₃, h₄, h₅⟩ => ?_
    have h₆ : w ≠ z₀ := fun e => h₂.ne (e ▸ rfl)
    have h₇ : ρ' w ≠ ρ' z₀ := fun e => h₆ (by
      rw [← (h₄.1 h₅).2, e, (hG'.self_of_nhds.1 hz₀).2])
    simp only [h₃, M, h₂, h₂.not_gt]
    rcases h₇.lt_or_gt with h₈ | h₈
    · exact .inl ⟨h₆, by simp [h₈, h₈.not_gt]⟩
    · exact .inr ⟨h₆, by simp [h₈, h₈.not_gt, hτ c']⟩
  rcases frequently_or_distrib.1 h₁ with h₁ | h₁
  exacts [⟨c', key c' h₁⟩, ⟨τ c', key _ h₁⟩]

/-- **Where an edge turns upside down** the colours of its two sides, read upwards, are dual. -/
theorem IsEdgePoint.exists_hasColour_of_bend (hτ : Function.Involutive τ) (h : IsEdgePoint τ G V z₀)
    (hz₀ : z₀ ∈ G) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hG : ∀ᶠ z in 𝓝 z₀, z ∈ G ↔ z.im = z₀.im + ε * (2 * |z.re - z₀.re|)) :
    ∃ c, ∀ᶠ z in 𝓝[G] z₀, (z₀.re < z.re → HasColour τ G V Complex.im z c) ∧
      (z.re < z₀.re → HasColour τ G V Complex.im z (τ c)) := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨c, hc⟩ := h.exists_hasColour hτ hz₀ (ρ := fun z => ε * z.re)
    (σ := fun s => ⟨ε * s, z₀.im + ε * (2 * |ε * s - z₀.re|)⟩) (K := univ)
    (by fun_prop) (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun s : ℝ => (ε * s, z₀.im + ε * (2 * |ε * s - z₀.re|))) (by fun_prop))
    (fun s => by rw [← mul_assoc, hεε, one_mul]) isLowerSet_univ (by
      filter_upwards [hG] with z hz
      rw [hz, ← mul_assoc ε ε, hεε, one_mul]
      exact ⟨fun h => ⟨trivial, Complex.ext rfl h.symm⟩, fun h => (congrArg Complex.im h.2).symm⟩)
  have hG' : ∀ᶠ z in 𝓝[G] z₀, z.im = z₀.im + ε * (2 * |z.re - z₀.re|) := by
    filter_upwards [nhdsWithin_le_nhds hG, self_mem_nhdsWithin] with z hz hz' using hz.1 hz'
  refine ⟨c, ?_⟩
  filter_upwards [hc.eventually, eventually_eventually_nhdsWithin.2 hG'] with z hz hzG
  constructor <;> intro hre
  · have hpos : ∀ᶠ w in 𝓝[G] z, z₀.re < w.re :=
      (Complex.continuous_re.continuousAt.eventually_const_lt hre).filter_mono nhdsWithin_le_nhds
    filter_upwards [hz, eventually_eventually_nhdsWithin.2 (hzG.and hpos), hzG.and hpos]
      with y hy hy' ⟨h₁, h₂⟩
    filter_upwards [hy, hy'] with w hw ⟨h₃, h₄⟩
    rw [abs_of_pos (sub_pos.2 h₂)] at h₁
    rw [abs_of_pos (sub_pos.2 h₄)] at h₃
    have e₁ : ε * y.re < ε * w.re ↔ y.im < w.im := by constructor <;> intro h <;> linarith
    have e₂ : ε * w.re < ε * y.re ↔ w.im < y.im := by constructor <;> intro h <;> linarith
    rw [hw, e₁, e₂]
  · have hneg : ∀ᶠ w in 𝓝[G] z, w.re < z₀.re :=
      (Complex.continuous_re.continuousAt.eventually_lt_const hre).filter_mono nhdsWithin_le_nhds
    filter_upwards [hz, eventually_eventually_nhdsWithin.2 (hzG.and hneg), hzG.and hneg]
      with y hy hy' ⟨h₁, h₂⟩
    filter_upwards [hy, hy'] with w hw ⟨h₃, h₄⟩
    rw [abs_of_neg (sub_neg.2 h₂)] at h₁
    rw [abs_of_neg (sub_neg.2 h₄)] at h₃
    have e₁ : ε * y.re < ε * w.re ↔ w.im < y.im := by constructor <;> intro h <;> linarith
    have e₂ : ε * w.re < ε * y.re ↔ y.im < w.im := by constructor <;> intro h <;> linarith
    rw [hw, e₁, e₂, hτ c]
    exact Set.ext fun a => or_comm

namespace Numbers

variable {W : Numbers}

/-- The points of the pieces. -/
def points (W : Numbers) : Set ℂ := {z | ∃ j < W.length, z = W.point j}

/-- Away from the pieces the height is a position along the edges. -/
theorem exists_position (hW : W.drawing ⊆ {z | z.im ≤ 0}) (hz₀ : z₀ ∈ W.drawing \ W.points) :
    ∃ σ : ℝ → ℂ, Continuous σ ∧ (∀ s, (σ s).im = s) ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ W.drawing ↔ z.im ∈ Iic 0 ∧ σ z.im = z := by
  obtain ⟨f, -, hf⟩ := exists_eventually_iff hz₀.1 fun j hj e => hz₀.2 ⟨j, hj, e⟩
  refine ⟨fun y => ⟨f y, y⟩, ?_, fun _ => rfl, ?_⟩
  · have : (fun y : ℝ => (⟨f y, y⟩ : ℂ)) = fun y => (f y : ℂ) + y * Complex.I :=
      funext fun y => Complex.mk_eq_add_mul_I _ _
    rw [this]
    fun_prop
  · filter_upwards [hf] with z hz
    constructor
    · exact fun h => ⟨hW h, Complex.ext ((hz (hW h)).1 h).symm rfl⟩
    · exact fun ⟨h₁, h₂⟩ => (hz h₁).2 (congrArg Complex.re h₂).symm

/-- Away from the pieces the edges have colours, read upwards. -/
theorem exists_hasColour (hτ : Function.Involutive τ) (hW : W.drawing ⊆ {z | z.im ≤ 0})
    (hz₀ : z₀ ∈ W.drawing \ W.points) (h : IsEdgePoint τ W.drawing V z₀) :
    ∃ c, HasColour τ W.drawing V Complex.im z₀ c := by
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_position hW hz₀
  exact h.exists_hasColour hτ hz₀.1 Complex.continuous_im h₁ h₂ (isLowerSet_Iic 0) h₃

/-- Away from the pieces the colour of an edge, read upwards, is unique. -/
theorem eq_of_hasColour (hτ : Function.Involutive τ) (hW : W.drawing ⊆ {z | z.im ≤ 0})
    (hz₀ : z₀ ∈ W.drawing \ W.points) (h : HasColour τ W.drawing V Complex.im z₀ c)
    (h' : HasColour τ W.drawing V Complex.im z₀ c') : c = c' := by
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_position hW hz₀
  exact h.eq h' hτ.injective hz₀.1
    ((frequently_lt h₁ h₂ (isLowerSet_Iic 0) h₃ hz₀.1).mono fun _ h => h.ne)

/-- **The colour of a connected part of an edge.** -/
theorem eq_of_isPreconnected (hτ : Function.Involutive τ) (hW : W.drawing ⊆ {z | z.im ≤ 0})
    {A : Set ℂ} (hA : IsPreconnected A) (hAW : A ⊆ W.drawing \ W.points)
    (hE : ∀ z ∈ A, IsEdgePoint τ W.drawing V z) {z w : ℂ} (hz : z ∈ A) (hw : w ∈ A)
    (hc : HasColour τ W.drawing V Complex.im z c) (hc' : HasColour τ W.drawing V Complex.im w c') :
    c = c' := by
  refine eq_of_hasColour hτ hW (hAW hw) (hA.induction₂' (fun x y => ∀ c,
    HasColour τ W.drawing V Complex.im x c → HasColour τ W.drawing V Complex.im y c)
    (fun x hx => ?_) (fun _ _ _ _ _ _ h₁ h₂ c h₃ => h₂ c (h₁ c h₃)) hz hw c hc) hc'
  obtain ⟨b, hb⟩ := exists_hasColour hτ hW (hAW hx) (hE x hx)
  filter_upwards [nhdsWithin_mono x (hAW.trans sdiff_subset) hb.eventually, self_mem_nhdsWithin]
    with y hy hyA
  exact ⟨fun c hc => eq_of_hasColour hτ hW (hAW hx) hb hc ▸ hy,
    fun c hc => eq_of_hasColour hτ hW (hAW hyA) hy hc ▸ hb⟩

/-- Near a level there is no piece. -/
theorem notMem_points {L : ℕ} {z : ℂ} (h₀ : -1 < z.im - W.height L) (h₁ : z.im - W.height L < 1) :
    z ∉ W.points := by
  rintro ⟨l, -, rfl⟩
  simp only [point] at h₀ h₁
  have h₂ : W.height L < W.height (l + 1) := by rw [height_succ]; linarith
  have h₃ : W.height l < W.height L := by linarith
  rw [height_lt_height] at h₂ h₃
  omega

/-- The upper legs of a piece. -/
theorem mem_strandSet_of_upper {j i : ℕ} (hj : j < W.length) (hi : W.left j ≤ i)
    (hi' : i < W.left j + W.upper j) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    (⟨(W.point j).re + t * (i - (W.point j).re), (W.point j).im + t⟩ : ℂ) ∈
      W.strandSet (j + 1) i := by
  have h := W.width_succ j hj
  have h' : W.height (j + 1) ≤ 0 := by
    rw [← height_length (W := W), height_le_height]
    exact hj
  have hp : (W.point j).im = W.height j + 1 := rfl
  rw [mem_strandSet_iff (by omega), height_succ]
  rw [height_succ] at h'
  have e : W.height j + 1 + t - (W.height j + 2) = t - 1 := by ring
  refine ⟨by simp only [hp]; linarith, by simp only [hp]; linarith, by simp only [hp]; linarith, ?_⟩
  simp only [hp, e]
  rw [strand, strand_of_nonpos (by linarith), Nat.add_sub_cancel, up, merge_of_le hi hi']
  simp only [point]
  ring

/-- The lower legs of a piece. -/
theorem mem_strandSet_of_lower {j i : ℕ} (hj : j < W.length) (hi : W.left j ≤ i)
    (hi' : i < W.left j + W.lower j) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    (⟨(W.point j).re + t * (i - (W.point j).re), (W.point j).im - t⟩ : ℂ) ∈ W.strandSet j i := by
  have h := W.width_eq j hj
  have h' := height_add_one_nonpos hj
  have hp : (W.point j).im = W.height j + 1 := rfl
  rw [mem_strandSet_iff (by omega)]
  have e : W.height j + 1 - t - W.height j = 1 - t := by ring
  refine ⟨by simp only [hp]; linarith, by simp only [hp]; linarith, by simp only [hp]; linarith, ?_⟩
  simp only [hp, e]
  rw [strand, strand_of_nonneg (by linarith), low, merge_of_le hi hi']
  simp only [point]
  ring

/-- A point of a strand is joined to its middle along the strand. -/
theorem exists_isPreconnected {L i : ℕ} (hx : (L, i) ∈ W.strandIndex) (hz : z ∈ W.strandSet L i) :
    ∃ A ⊆ W.drawing, IsPreconnected A ∧ W.mid (L, i) ∈ A ∧ z ∈ A ∧
      ∀ w ∈ A, w = z ∨ w ∉ W.points := by
  let γ (y : ℝ) : ℂ := ⟨W.strand L i y, W.height L + y⟩
  have hγ : Continuous γ := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun y : ℝ => (W.strand L i y, W.height L + y)) (by
      have := continuous_strand (u := W.low L) (v := W.up (L - 1)) (i := i)
      unfold strand
      fun_prop)
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (mem_strandSet_iff hx.2).1 hz
  have hL : W.height L ≤ 0 := height_length (W := W) ▸ height_le_height.2 hx.1
  have hzγ : γ (z.im - W.height L) = z := Complex.ext h₃.symm (by simp [γ])
  have hy {y : ℝ} (hy : y ∈ uIcc 0 (z.im - W.height L)) : -1 ≤ y ∧ y ≤ 1 ∧ W.height L + y ≤ 0 := by
    rcases mem_uIcc.1 hy with ⟨h, h'⟩ | ⟨h, h'⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  refine ⟨γ '' uIcc 0 (z.im - W.height L), ?_, isPreconnected_uIcc.image _ hγ.continuousOn,
    ⟨0, left_mem_uIcc, by simp [γ, mid, strand, strand_of_nonneg]⟩, ⟨_, right_mem_uIcc, hzγ⟩, ?_⟩
  · rintro _ ⟨y, h, rfl⟩
    obtain ⟨h₄, h₅, h₆⟩ := hy h
    refine strandSet_subset_drawing hx ((mem_strandSet_iff hx.2).2 ?_)
    simpa [γ] using ⟨h₆, h₄, h₅⟩
  · rintro _ ⟨y, h, rfl⟩
    rcases eq_or_ne y (z.im - W.height L) with rfl | hne
    · exact .inl hzγ
    refine .inr (notMem_points (L := L) ?_ ?_) <;> simp only [γ, add_sub_cancel_left] <;>
      rcases mem_uIcc.1 h with ⟨h, h'⟩ | ⟨h, h'⟩
    · linarith
    · exact h₁.trans_lt (h.lt_of_ne hne.symm)
    · exact (h'.lt_of_ne hne).trans_le h₂
    · linarith

/-- **The colour of a strand.** -/
theorem hasColour_of_mem_strandSet (hτ : Function.Involutive τ) (hW : W.drawing ⊆ {z | z.im ≤ 0})
    (hE : ∀ z ∈ W.drawing \ W.points, IsEdgePoint τ W.drawing V z) {L i : ℕ}
    (hx : (L, i) ∈ W.strandIndex) (hc : HasColour τ W.drawing V Complex.im (W.mid (L, i)) c)
    (hz : z ∈ W.strandSet L i) (hz' : z ∉ W.points) : HasColour τ W.drawing V Complex.im z c := by
  obtain ⟨A, hAW, hA, h₁, h₂, h₃⟩ := exists_isPreconnected hx hz
  have hA' : A ⊆ W.drawing \ W.points := fun w hw =>
    ⟨hAW hw, (h₃ w hw).elim (fun e => e ▸ hz') id⟩
  obtain ⟨c', hc'⟩ := exists_hasColour hτ hW (hA' h₂) (hE z (hA' h₂))
  exact eq_of_isPreconnected hτ hW hA hA' (fun z hz => hE z (hA' hz)) h₁ h₂ hc hc' ▸ hc'

/-- A strand that goes on beside a piece keeps its colour. -/
theorem eq_of_merge (hτ : Function.Involutive τ) (hW : W.drawing ⊆ {z | z.im ≤ 0})
    (hE : ∀ z ∈ W.drawing \ W.points, IsEdgePoint τ W.drawing V z) {j i i' : ℕ} (hj : j < W.length)
    (hi : i < W.width j) (hi' : i' < W.width (j + 1))
    (h : merge (W.left j) (W.lower j) i = merge (W.left j) (W.upper j) i')
    (hne : merge (W.left j) (W.lower j) i ≠ W.left j)
    (hc : HasColour τ W.drawing V Complex.im (W.mid (j, i)) c)
    (hc' : HasColour τ W.drawing V Complex.im (W.mid (j + 1, i')) c') : c = c' := by
  have h₁ := mem_strandSet_of_low hj hi
  have h₂ := mem_strandSet_of_up hj hi'
  rw [show W.up j i' = W.low j i from congrArg (W.place j) h.symm] at h₂
  have h₃ : (⟨W.low j i, W.height j + 1⟩ : ℂ) ∉ W.points := by
    rintro ⟨l, -, e⟩
    have h₄ : W.height j + 1 = W.height l + 1 := congrArg Complex.im e
    obtain rfl : j = l := le_antisymm (height_le_height.1 (add_right_cancel h₄).le)
      (height_le_height.1 (add_right_cancel h₄).ge)
    exact hne ((place_strictMono j).injective (congrArg Complex.re e))
  exact eq_of_hasColour hτ hW ⟨strandSet_subset_drawing (x := (j, i)) ⟨hj.le, hi⟩ h₁, h₃⟩
    (hasColour_of_mem_strandSet hτ hW hE ⟨hj.le, hi⟩ hc h₁ h₃)
    (hasColour_of_mem_strandSet hτ hW hE ⟨hj, hi'⟩ hc' h₂ h₃)

/-- Two strands that end where an edge turns upside down have dual colours. -/
theorem eq_of_bend (hτ : Function.Involutive τ) (hW : W.drawing ⊆ {z | z.im ≤ 0})
    (hz₀ : z₀ ∈ W.drawing) (h : IsEdgePoint τ W.drawing V z₀) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hG : ∀ᶠ z in 𝓝 z₀, z ∈ W.drawing ↔ z.im = z₀.im + ε * (2 * |z.re - z₀.re|)) {x x' : ℝ}
    (hx : x < z₀.re) (hx' : z₀.re < x')
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, ⟨z₀.re + t * (x - z₀.re), z₀.im + ε * t⟩ ∈ W.drawing \ W.points ∧
      HasColour τ W.drawing V Complex.im ⟨z₀.re + t * (x - z₀.re), z₀.im + ε * t⟩ c)
    (hc' : ∀ t ∈ Ioo (0 : ℝ) 1, ⟨z₀.re + t * (x' - z₀.re), z₀.im + ε * t⟩ ∈ W.drawing \ W.points ∧
      HasColour τ W.drawing V Complex.im ⟨z₀.re + t * (x' - z₀.re), z₀.im + ε * t⟩ c') :
    c' = τ c := by
  obtain ⟨b, hb⟩ := h.exists_hasColour_of_bend hτ hz₀ hε hG
  have ht (x : ℝ) (c : C) (hc : ∀ t ∈ Ioo (0 : ℝ) 1, ⟨z₀.re + t * (x - z₀.re), z₀.im + ε * t⟩ ∈
      W.drawing \ W.points ∧ HasColour τ W.drawing V Complex.im
        ⟨z₀.re + t * (x - z₀.re), z₀.im + ε * t⟩ c) :
      (z₀.re < x → c = b) ∧ (x < z₀.re → c = τ b) := by
    have ht : Tendsto (fun t : ℝ => (⟨z₀.re + t * (x - z₀.re), z₀.im + ε * t⟩ : ℂ)) (𝓝[>] 0)
        (𝓝[W.drawing] z₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.equivRealProdCLM.symm.continuous.comp (f := fun t : ℝ =>
          (z₀.re + t * (x - z₀.re), z₀.im + ε * t)) (by fun_prop)).tendsto 0
        simp only [Function.comp_apply, zero_mul, mul_zero, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using (hc t ht).1.1
    obtain ⟨t, ⟨h₁, h₂⟩, h₃⟩ := ((ht.eventually hb).and (Ioo_mem_nhdsGT one_pos)).exists
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact eq_of_hasColour hτ hW (hc t h₃).1 (hc t h₃).2
        (h₁ (by simpa using mul_pos h₃.1 (sub_pos.2 h)))
    · exact eq_of_hasColour hτ hW (hc t h₃).1 (hc t h₃).2
        (h₂ (by simpa using mul_neg_of_pos_of_neg h₃.1 (sub_neg.2 h)))
  rw [(ht x c hc).2 hx, (ht x' c' hc').1 hx', hτ b]

/-- The two strands of a cup have dual colours. -/
theorem eq_of_cup (hτ : Function.Involutive τ) (hW : W.drawing ⊆ {z | z.im ≤ 0})
    (hE : ∀ z ∈ W.drawing \ W.points, IsEdgePoint τ W.drawing V z) {j : ℕ} (hj : j < W.length)
    (hl : W.lower j = 0) (hu : W.upper j = 2) (hp : IsEdgePoint τ W.drawing V (W.point j))
    (hc : HasColour τ W.drawing V Complex.im (W.mid (j + 1, W.left j)) c)
    (hc' : HasColour τ W.drawing V Complex.im (W.mid (j + 1, W.left j + 1)) c') : c' = τ c := by
  have hre : (W.point j).re = W.left j + 1 / 2 := by
    simp only [point, place_left, hl, hu]
    norm_num
  have hw := W.width_succ j hj
  have key {i : ℕ} (hi : W.left j ≤ i) (hi' : i < W.left j + 2) {c : C}
      (hc : HasColour τ W.drawing V Complex.im (W.mid (j + 1, i)) c) (t : ℝ)
      (ht : t ∈ Ioo (0 : ℝ) 1) :
      ⟨(W.point j).re + t * (i - (W.point j).re), (W.point j).im + 1 * t⟩ ∈ W.drawing \ W.points ∧
      HasColour τ W.drawing V Complex.im
        ⟨(W.point j).re + t * (i - (W.point j).re), (W.point j).im + 1 * t⟩ c := by
    have hx : (j + 1, i) ∈ W.strandIndex := ⟨hj, by simp only [hw]; omega⟩
    have h := mem_strandSet_of_upper hj hi (hu ▸ hi') ht.1.le ht.2.le
    rw [one_mul]
    have h' := notMem_points (W := W) (L := j + 1)
      (z := ⟨(W.point j).re + t * (i - (W.point j).re), (W.point j).im + t⟩)
      (by simp only [point, height_succ]; linarith [ht.1])
      (by simp only [point, height_succ]; linarith [ht.2])
    exact ⟨⟨strandSet_subset_drawing hx h, h'⟩, hasColour_of_mem_strandSet hτ hW hE hx hc h h'⟩
  exact eq_of_bend hτ hW ⟨j, hj, .inl rfl⟩ hp (.inl rfl)
    (by simpa only [one_mul] using eventually_cup hj hl hu) (x := W.left j)
    (x' := (W.left j + 1 : ℕ)) (by linarith) (by push_cast; linarith) (key le_rfl (by omega) hc)
    (key (by omega) (by omega) hc')

/-- The two strands of a cap have dual colours. -/
theorem eq_of_cap (hτ : Function.Involutive τ) (hW : W.drawing ⊆ {z | z.im ≤ 0})
    (hE : ∀ z ∈ W.drawing \ W.points, IsEdgePoint τ W.drawing V z) {j : ℕ} (hj : j < W.length)
    (hl : W.lower j = 2) (hu : W.upper j = 0) (hp : IsEdgePoint τ W.drawing V (W.point j))
    (hc : HasColour τ W.drawing V Complex.im (W.mid (j, W.left j)) c)
    (hc' : HasColour τ W.drawing V Complex.im (W.mid (j, W.left j + 1)) c') : c' = τ c := by
  have hre : (W.point j).re = W.left j + 1 / 2 := by
    simp only [point, place_left, hl, hu]
    norm_num
  have hw := W.width_eq j hj
  have key {i : ℕ} (hi : W.left j ≤ i) (hi' : i < W.left j + 2) {c : C}
      (hc : HasColour τ W.drawing V Complex.im (W.mid (j, i)) c) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ⟨(W.point j).re + t * (i - (W.point j).re), (W.point j).im + -1 * t⟩ ∈ W.drawing \ W.points ∧
      HasColour τ W.drawing V Complex.im
        ⟨(W.point j).re + t * (i - (W.point j).re), (W.point j).im + -1 * t⟩ c := by
    have hx : (j, i) ∈ W.strandIndex := ⟨hj.le, by simp only [hw]; omega⟩
    have h := mem_strandSet_of_lower hj hi (hl ▸ hi') ht.1.le ht.2.le
    rw [neg_one_mul, ← sub_eq_add_neg]
    have h' := notMem_points (W := W) (L := j)
      (z := ⟨(W.point j).re + t * (i - (W.point j).re), (W.point j).im - t⟩)
      (by simp only [point]; linarith [ht.2]) (by simp only [point]; linarith [ht.1])
    exact ⟨⟨strandSet_subset_drawing hx h, h'⟩, hasColour_of_mem_strandSet hτ hW hE hx hc h h'⟩
  exact eq_of_bend hτ hW ⟨j, hj, .inl rfl⟩ hp (.inr rfl)
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using eventually_cap hj hl hu) (x := W.left j)
    (x' := (W.left j + 1 : ℕ)) (by linarith) (by push_cast; linarith) (key le_rfl (by omega) hc)
    (key (by omega) (by omega) hc')

end Numbers

end Skein.WebDrawing
