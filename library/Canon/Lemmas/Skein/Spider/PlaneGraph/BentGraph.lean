/-
The lower ends of a labelled plane graph in a strip are bent up.
-/
import Canon.Lemmas.Skein.Spider.Bend
import Canon.Lemmas.Skein.Spider.PlaneGraph
import Canon.Lemmas.Skein.Spider.PlaneGraph.Levels

/-!
# Labelled plane graphs in a strip, and their lower ends bent up

A labelled plane graph in a strip has upright ends, which go on for ever below and above. A
homeomorphism of the plane bends the lower ends up on the left. What is then in the closed lower
half plane is a labelled plane graph with upper ends only.

## Main definitions

* `Skein.PlanarWebSignature.IsBending`: a homeomorphism that bends the lower ends up on the left.
* `Skein.PlanarWebSignature.HasUprights`: at some heights a labelled plane set consists of uprights.
* `Skein.PlanarWebSignature.IsStripGraph`: labelled plane graphs in a strip.
* `Skein.PlanarWebSignature.bent`, `Skein.PlanarWebSignature.bentView`: the graph with its lower
  ends bent up, and its labels.

## Main results

* `Skein.PlanarWebSignature.IsStripGraph.isPlaneGraph_bent`: this is a labelled plane graph.
-/

open Set Complex Topology Filter PresentedBicategory

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {s t : List S.Colour} {G X : Set ℂ}
  {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)} {z : ℂ}

/-! ### Arcs with uprights on them -/

/-- The arcs form a web. -/
theorem isWeb_arcs (s : List S.Colour) : S.IsWeb [] ((s.map S.dual).reverse ++ s) (arcs s) := by
  obtain ⟨e, he⟩ := exists_equiv_bend_all s (t := s) rfl
  obtain ⟨h, -⟩ := he ⟨[], isDiag_nil _ _⟩
  simpa [whiskLayers] using h

/-- There are as many arcs as strands. -/
@[simp] theorem length_arcs (s : List S.Colour) : (arcs s).length = s.length := by
  induction s with
  | nil => rfl
  | cons c s ih => simp [arcs, ih]

/-- The arcs have no vertices. -/
@[simp] theorem nodes_arcs (s : List S.Colour) : nodes (arcs s) = ∅ := by
  induction s with
  | nil => rfl
  | cons c s ih => simp [arcs, ih]

/-- The arcs with uprights on them, and a cup of the colour `c` beside the uprights. -/
def fence (s : List S.Colour) (c : S.Colour) :
    S.Web [] ((s.map S.dual).reverse ++ s ++ [c, S.dual c]) :=
  ⟨arcs s ++ [((s.map S.dual).reverse ++ s, .cup c, [])], (isWeb_arcs s).append
    (isDiag_cons_iff.2 ⟨rfl, rfl, by simp [Piece.dom], by
      simpa [Piece.cod] using isDiag_nil _ _⟩)⟩

/-- The points of the drawing of a fence that are low or on the left. -/
theorem mem_drawing_fence_iff {c : S.Colour} (hz : z.im < -1 ∨ z.re < s.length) :
    z ∈ drawing (fence s c).1 ↔ z + 2 * I ∈ drawing (arcs s) ∨
      z.im ∈ Icc (-2) 0 ∧ ∃ k < 2 * s.length, z.re = (k : ℕ) := by
  rw [fence, drawing_concat, mem_union, mem_shift_iff, drawLayer_eq]
  refine or_congr_right (and_congr_right fun h => ?_)
  have hlen : ((s.map S.dual).reverse ++ s).length = 2 * s.length := by
    simp [two_mul]
  rw [hlen]
  refine or_iff_left ?_
  simp only [Piece.dom, Piece.cod, List.length_nil, Nat.not_lt_zero, false_and, exists_false,
    false_or, List.length_cons, Nat.cast_zero, zero_add]
  rintro (⟨i, hi, h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · have hi : (i : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hi
    obtain hz | hz := hz
    · linarith
    · push_cast at h₂
      nlinarith [h.2, (i.cast_nonneg : (0 : ℝ) ≤ i), (s.length.cast_nonneg : (0 : ℝ) ≤ s.length)]
  · obtain hz | hz := hz
    · linarith
    · push_cast at h₂
      linarith [(s.length.cast_nonneg : (0 : ℝ) ≤ s.length)]

/-- A fence has no vertices. -/
theorem nodes_fence (s : List S.Colour) (c : S.Colour) : nodes (fence s c).1 = ∅ := by
  simp [fence]

/-- Near a point of an edge a set is a drawn web. If one sees the same labels in some direction, one
sees the same labels nearby. -/
theorem eventually_eq_view_of_meets (e : S.Web [] t)
    (hX : ∀ᶠ w in 𝓝 z, w ∈ X ↔ w ∈ drawing e.1) (hz : z ∈ X) (hn : z ∉ nodes e.1)
    (hE : IsEdgePoint S.dual X ν z) (hM : Meets (.refl ℂ) X ν (view e.1) z) :
    ∀ᶠ w in 𝓝[X] z, ∀ᶠ w' in 𝓝[X] w, ν w w' = view e.1 w w' := by
  have hE' : IsEdgePoint S.dual X (view e.1) z := by
    refine (isEdgePoint e (hX.self_of_nhds.1 hz) hn).comap (ψ := .refl ℂ) ?_
    filter_upwards [hX] with w hw using ⟨hw, fun _ => .of_forall fun _ => rfl⟩
  filter_upwards [(hE.eventually S.dual_dual (ψ := .refl ℂ) (image_id X) hz hE').self_of_nhdsWithin
    hz] with w hw using (hw hM).2

/-- Near an upright there is no other one. -/
theorem eventually_exists_re_eq_iff {n k : ℕ} (hk : k < n) (hz : z.re = k) :
    ∀ᶠ w : ℂ in 𝓝 z, (∃ i < n, w.re = (i : ℕ)) ↔ w.re = k := by
  filter_upwards [continuous_re.continuousAt.eventually
    (Ioo_mem_nhds (a := (k - 1 : ℝ)) (b := k + 1) (by simp [hz]) (by simp [hz]))] with w hw
  refine ⟨?_, fun e => ⟨k, hk, e⟩⟩
  rintro ⟨i, -, e⟩
  rw [e] at hw ⊢
  have h₁ : k < i + 1 := by exact_mod_cast (by linarith [hw.1] : (k : ℝ) < i + 1)
  have h₂ : i < k + 1 := by exact_mod_cast hw.2
  rw [Nat.le_antisymm (Nat.lt_succ_iff.1 h₁) (Nat.lt_succ_iff.1 h₂)]

/-! ### Bending the lower ends -/

/-- The lower ends bent up on the left: arcs below the height `-2` with uprights on them. -/
def bentEnds (s : List S.Colour) : Set ℂ :=
  {z : ℂ | z.im ∈ Icc (-2) 0 ∧ ∃ k < s.length, z.re = (k : ℕ)} ∪ {z | z + 2 * I ∈ drawing (arcs s)}

/-- A homeomorphism of the plane that bends the lower ends of a picture up on the left. -/
structure IsBending (s : List S.Colour) (β : ℂ ≃ₜ ℂ) : Prop where
  /-- What is above the ends moves to the right. -/
  shift : ∀ z : ℂ, -1 / 2 ≤ z.re → -2 ≤ z.im → β z = z + s.length
  /-- The upper half plane stays above the real line, and what is far below is carried there. -/
  nonneg : ∀ z : ℂ, 0 ≤ z.im ∨ z.im ≤ -4 → 0 ≤ (β z).im
  /-- The ends go on above the real line. -/
  pos : ∀ k < s.length, ∀ y < (-4 : ℝ), 0 < (β ⟨(k : ℕ), y⟩).im
  /-- The ends below the real line. -/
  image : β '' {z : ℂ | z.im ∈ Icc (-4) (-2) ∧ ∃ k < s.length, z.re = (k : ℕ)} = bentEnds s

variable {β : ℂ ≃ₜ ℂ}

/-- The uprights above the ends move to the right. -/
theorem IsBending.apply_upright (h : IsBending s β) (k : ℕ) {y : ℝ} (hy : -2 ≤ y) :
    β ⟨k, y⟩ = ⟨(s.length + k : ℕ), y⟩ := by
  rw [h.shift _ (by simp only; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) hy]
  apply Complex.ext <;> simp [add_comm]

/-- The bent ends lie in the closed lower half plane. -/
theorem im_nonpos_of_mem_bentEnds (hz : z ∈ bentEnds s) : z.im ≤ 0 := by
  obtain h | h := hz
  · exact h.1.2
  · have := im_nonpos_of_mem_drawing h
    simp at this
    linarith

/-- A picture with upright lower ends after bending. -/
theorem IsBending.symm_mem_iff (h : IsBending s β) (h₀ : ∀ z ∈ G, -1 / 2 ≤ z.re)
    (hG : ∀ z : ℂ, z.im ≤ -2 → (z ∈ G ↔ ∃ k < s.length, z.re = (k : ℕ))) (hz : z.im ≤ 0) :
    β.symm z ∈ G ↔ -2 ≤ z.im ∧ z - s.length ∈ G ∨ z ∈ bentEnds s := by
  constructor
  · obtain ⟨w, rfl⟩ := β.surjective z
    rw [β.symm_apply_apply]
    intro hw
    rcases le_total (-2) w.im with h₁ | h₁
    · refine .inl ?_
      rw [h.shift w (h₀ w hw) h₁]
      simpa using ⟨h₁, hw⟩
    · obtain ⟨k, hk, e⟩ := (hG w h₁).1 hw
      refine .inr (h.image ▸ ⟨w, ⟨⟨?_, h₁⟩, k, hk, e⟩, rfl⟩)
      by_contra! h₂
      have := h.pos k hk w.im h₂
      rw [← e] at this
      exact this.not_ge hz
  · rintro (⟨h₁, h₂⟩ | h₁)
    · have h₃ := h.shift _ (h₀ _ h₂) (by simpa using h₁)
      rw [sub_add_cancel] at h₃
      rwa [← h₃, β.symm_apply_apply]
    · rw [← h.image] at h₁
      obtain ⟨w, ⟨h₂, h₃⟩, rfl⟩ := h₁
      rw [β.symm_apply_apply]
      exact (hG w h₂.2).2 h₃

/-! ### Labelled plane graphs in a strip -/

/-- At the heights in `A` the labelled set `G` consists of uprights with the colours of the
word `t`. -/
structure HasUprights (t : List S.Colour) (G : Set ℂ) (ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex))
    (A : Set ℝ) : Prop where
  /-- The uprights. -/
  mem_iff : ∀ z : ℂ, z.im ∈ A → (z ∈ G ↔ ∃ k < t.length, z.re = (k : ℕ))
  /-- Their colours, read upwards. -/
  colour : ∀ (k : ℕ) (c : S.Colour), t[k]? = some c → ∀ z : ℂ, z.re = k → z.im ∈ A →
    ∀ᶠ w in 𝓝[G] z, ν z w = {a | z.im < w.im ∧ a = .inl c ∨ w.im < z.im ∧ a = .inl (S.dual c)}

/-- An upright belongs to an edge. -/
theorem HasUprights.isEdgePoint {A : Set ℝ} (hG : HasUprights t G ν A) {k : ℕ} {c : S.Colour}
    (hc : t[k]? = some c) (hz : z.re = k) (hA : A ∈ 𝓝 z.im) : IsEdgePoint S.dual G ν z := by
  have h₁ : ∀ᶠ w : ℂ in 𝓝 z, w.im ∈ A ∧ (w ∈ G ↔ w.re = k) := by
    filter_upwards [continuous_im.continuousAt.eventually hA,
      eventually_exists_re_eq_iff (List.getElem?_eq_some_iff.1 hc).1 hz]
      with w h h' using ⟨h, (hG.mem_iff w h).trans h'⟩
  refine ⟨im, fun r => ⟨k, r⟩, univ, c, continuous_im, equivRealProdCLM.symm.continuous.comp
    (f := fun r : ℝ => ((k : ℝ), r)) (by fun_prop), fun _ => rfl, isLowerSet_univ, ?_, ?_⟩
  · filter_upwards [h₁] with w hw
    simp [hw.2, Complex.ext_iff, eq_comm]
  · filter_upwards [nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with w hw hw'
    exact hG.colour k c hc w (hw.2.1 hw') hw.1

/-- A labelled plane graph in the strip between the heights `-2` and `0` with upright ends that go
on for ever: the lower ends have the colours of `s` and the upper ends those of `t`. -/
structure IsStripGraph (s t : List S.Colour) (G : Set ℂ)
    (ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)) : Prop where
  /-- The graph is bounded between the heights `-2` and `0`. -/
  isCompact : IsCompact (G ∩ {z : ℂ | z.im ∈ Icc (-2) 0})
  /-- It begins at the line `re z = -1 / 2`. -/
  le_re : ∀ z ∈ G, -1 / 2 ≤ z.re
  /-- Near each of its points it is the drawing of a web. -/
  isWebPoint : ∀ z ∈ G, z.im ∈ Ioo (-2) 0 → IsWebPoint G ν z
  /-- The upper ends. -/
  upper : HasUprights t G ν (Ici (-1 / 2))
  /-- The lower ends. -/
  lower : HasUprights s G ν (Iic (-3 / 2))

/-- The graph with its lower ends bent up. -/
def bent (β : ℂ ≃ₜ ℂ) (G : Set ℂ) : Set ℂ := {z | z.im ≤ 0 ∧ β.symm z ∈ G}

/-- The labels that one sees after bending. -/
def bentView (β : ℂ ≃ₜ ℂ) (ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)) (z w : ℂ) :
    Set (S.Colour ⊕ S.Vertex) := ν (β.symm z) (β.symm w)

/-- What is near after bending was near before. -/
theorem tendsto_symm_bent (β : ℂ ≃ₜ ℂ) (G : Set ℂ) (z : ℂ) :
    Tendsto β.symm (𝓝[bent β G] z) (𝓝[G] (β.symm z)) :=
  β.symm.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ h => h.2

/-- The points of the bent graph. -/
theorem IsBending.mem_bent_iff (h : IsBending s β) (hG : HasUprights s G ν (Iic (-3 / 2)))
    (h₀ : ∀ z ∈ G, -1 / 2 ≤ z.re) :
    z ∈ bent β G ↔ z.im ∈ Icc (-2) 0 ∧ z - s.length ∈ G ∨ z ∈ bentEnds s := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h.symm_mem_iff h₀ (fun z hz => hG.mem_iff z (mem_Iic.2 (by linarith))) h₁] at h₂
    exact h₂.imp_left fun h => ⟨⟨h.1, h₁⟩, h.2⟩
  · intro h₁
    have h₂ : z.im ≤ 0 := h₁.elim (fun h => h.1.2) im_nonpos_of_mem_bentEnds
    refine ⟨h₂, (h.symm_mem_iff h₀ (fun z hz => hG.mem_iff z (mem_Iic.2 (by linarith))) h₂).2 ?_⟩
    exact h₁.imp_left fun h => ⟨h.1.1, h.2⟩

/-- Low points, and points on the left, belong to the bent graph when they belong to the fence. -/
theorem IsBending.mem_bent_iff_mem_fence (h : IsBending s β)
    (hG : HasUprights s G ν (Iic (-3 / 2))) (h₀ : ∀ z ∈ G, -1 / 2 ≤ z.re) {c : S.Colour}
    (hz : z.im < -3 / 2 ∨ z.re < s.length - 1 / 2) :
    z ∈ bent β G ↔ z ∈ drawing (fence s c).1 := by
  rw [h.mem_bent_iff hG h₀, mem_drawing_fence_iff
    (hz.imp (fun h => by linarith) fun h => by linarith), bentEnds,
    mem_union, mem_ofPred_eq, mem_ofPred_eq, ← or_assoc, or_comm, ← and_or_left]
  refine or_congr_right (and_congr_right fun h₁ => ?_)
  constructor
  · rintro (h₂ | ⟨k, hk, e⟩)
    · have h₃ := h₀ _ h₂
      simp only [sub_re, natCast_re] at h₃
      rw [hG.mem_iff _ (mem_Iic.2 (by simpa using (hz.resolve_right (by linarith)).le))] at h₂
      obtain ⟨k, hk, e⟩ := h₂
      exact ⟨s.length + k, by omega, by simp at e; push_cast; linarith⟩
    · exact ⟨k, by omega, e⟩
  · rintro ⟨k, hk, e⟩
    rcases lt_or_ge k s.length with h₂ | h₂
    · exact .inr ⟨k, h₂, e⟩
    · have h₃ : (s.length : ℝ) ≤ k := by exact_mod_cast h₂
      refine .inl ((hG.mem_iff _ (mem_Iic.2 ?_)).2 ⟨k - s.length, by omega, ?_⟩)
      · simpa using (hz.resolve_right (by linarith)).le
      · rw [Nat.cast_sub h₂]
        simp [e]

/-- The part of a lower end that is below the real line after bending. -/
theorem IsBending.im_nonpos_iff (h : IsBending s β) {k : ℕ} (hk : k < s.length) {y : ℝ}
    (hy : y ≤ 0) : (β ⟨k, y⟩).im ≤ 0 ↔ -4 ≤ y := by
  refine ⟨fun h₁ => not_lt.1 fun h₂ => (h.pos k hk y h₂).not_ge h₁, fun h₁ => ?_⟩
  rcases le_total (-2) y with h₂ | h₂
  · rwa [h.apply_upright k h₂]
  · refine im_nonpos_of_mem_bentEnds (s := s) ?_
    rw [← h.image]
    exact ⟨_, ⟨⟨h₁, h₂⟩, k, hk, rfl⟩, rfl⟩

/-- The bent ends belong to edges. -/
theorem IsBending.isEdgePoint_bent (h : IsBending s β) (hG : HasUprights s G ν (Iic (-3 / 2)))
    {k : ℕ} {c : S.Colour} (hc : s[k]? = some c) {y : ℝ} (hy : y ≤ -2) :
    IsEdgePoint S.dual (bent β G) (bentView β ν) (β ⟨k, y⟩) := by
  have hk := (List.getElem?_eq_some_iff.1 hc).1
  have hN : ∀ᶠ w in 𝓝 (β ⟨k, y⟩), (β.symm w).im < -3 / 2 ∧
      ((∃ i < s.length, (β.symm w).re = (i : ℕ)) ↔ (β.symm w).re = k) := by
    have ht : Tendsto β.symm (𝓝 (β ⟨k, y⟩)) (𝓝 ⟨k, y⟩) := by
      simpa using β.symm.continuous.tendsto (β ⟨k, y⟩)
    have h₁ : (⟨k, y⟩ : ℂ).im < -3 / 2 := by
      simp only
      linarith
    exact ht.eventually ((continuous_im.continuousAt.eventually_lt_const h₁).and
      (eventually_exists_re_eq_iff hk rfl))
  have hmem {w : ℂ} (hw : (β.symm w).im < -3 / 2 ∧
      ((∃ i < s.length, (β.symm w).re = (i : ℕ)) ↔ (β.symm w).re = k)) :
      w ∈ bent β G ↔ (β.symm w).re = k ∧ -4 ≤ (β.symm w).im := by
    rw [bent, mem_ofPred_eq, and_comm, hG.mem_iff _ (mem_Iic.2 hw.1.le), hw.2]
    refine and_congr_right fun e => ?_
    rw [← h.im_nonpos_iff hk (by linarith [hw.1]), ← e, Complex.eta, β.apply_symm_apply]
  have hN' : ∀ᶠ w in 𝓝[bent β G] (β ⟨k, y⟩), (β.symm w).im < -3 / 2 ∧ (β.symm w).re = k := by
    filter_upwards [nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with w hw hw'
    exact ⟨hw.1, ((hmem hw).1 hw').1⟩
  refine ⟨fun w => -(β.symm w).im, fun r => β ⟨k, -r⟩, Iic 4, S.dual c,
    (continuous_im.comp β.symm.continuous).neg, β.continuous.comp
      (equivRealProdCLM.symm.continuous.comp (f := fun r : ℝ => ((k : ℝ), -r)) (by fun_prop)),
    fun r => by simp, isLowerSet_Iic _, ?_, ?_⟩
  · filter_upwards [hN] with w hw
    rw [hmem hw, mem_Iic, neg_neg, ← β.eq_symm_apply, and_comm, neg_le]
    exact and_congr_right fun _ => ⟨fun e => Complex.ext e.symm rfl, fun e => by rw [← e]⟩
  · filter_upwards [hN'] with w hw
    filter_upwards [(tendsto_symm_bent β G w).eventually
      (hG.colour k c hc _ hw.2 (mem_Iic.2 hw.1.le))] with w' hw'
    rw [bentView, hw']
    simp only [neg_lt_neg_iff, S.dual_dual]
    exact Set.ext fun a => or_comm

/-- Near the bent ends the graph is a fence. -/
theorem IsBending.eventually_mem_iff (h : IsBending s β) (hG : HasUprights s G ν (Iic (-3 / 2)))
    (h₀ : ∀ z ∈ G, -1 / 2 ≤ z.re) (hz : z ∈ bentEnds s) (c : S.Colour) :
    ∀ᶠ w in 𝓝 z, w ∈ bent β G ↔ w ∈ drawing (fence s c).1 := by
  have h₁ : z.im < -3 / 2 ∨ z.re < s.length - 1 / 2 := by
    obtain ⟨-, k, hk, e⟩ | h := hz
    · have : (k + 1 : ℝ) ≤ s.length := by exact_mod_cast hk
      exact .inr (by linarith)
    · have := im_nonpos_of_mem_drawing h
      simp at this
      exact .inl (by linarith)
  have h₂ : ∀ᶠ w : ℂ in 𝓝 z, w.im < -3 / 2 ∨ w.re < s.length - 1 / 2 := h₁.elim
    (fun h => (continuous_im.continuousAt.eventually_lt_const h).mono fun _ => .inl)
    (fun h => (continuous_re.continuousAt.eventually_lt_const h).mono fun _ => .inr)
  filter_upwards [h₂] with w hw using h.mem_bent_iff_mem_fence hG h₀ hw

/-- On the bent ends one sees the labels of a fence. -/
theorem IsBending.eventually_eq_view (h : IsBending s β) (hG : HasUprights s G ν (Iic (-3 / 2)))
    (h₀ : ∀ z ∈ G, -1 / 2 ≤ z.re) (hz : z ∈ bentEnds s) (c : S.Colour) :
    ∀ᶠ w in 𝓝[bent β G] z, ∀ᶠ w' in 𝓝[bent β G] w,
      bentView β ν w w' = view (fence s c).1 w w' := by
  obtain ⟨w, ⟨h₁, k, hk, e⟩, rfl⟩ : z ∈ β '' _ := h.image.symm ▸ hz
  obtain ⟨c', hc⟩ : ∃ c', s[k]? = some c' := ⟨_, List.getElem?_eq_getElem hk⟩
  let A : Set ℂ := (fun y : ℝ => β ⟨k, y⟩) '' Icc (-4) (-2)
  have hw : β w ∈ A := ⟨w.im, h₁, by simp only [← e, Complex.eta]⟩
  have hβ : Continuous fun y : ℝ => β ⟨k, y⟩ := β.continuous.comp
    (equivRealProdCLM.symm.continuous.comp (f := fun y : ℝ => ((k : ℝ), y)) (by fun_prop))
  have hA : IsPreconnected A := isPreconnected_Icc.image _ hβ.continuousOn
  have hAb : A ⊆ bentEnds s := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← h.image]
    exact ⟨_, ⟨hy, k, hk, rfl⟩, rfl⟩
  have hAG : A ⊆ bent β G := fun w hw => (h.mem_bent_iff hG h₀).2 (.inr (hAb hw))
  have hn (w : ℂ) : w ∉ nodes (fence s c).1 := by simp [nodes_fence]
  have hE : ∀ w ∈ A, IsEdgePoint S.dual (bent β G) (bentView β ν) w ∧
      IsEdgePoint S.dual (bent β G) (view (fence s c).1) w := by
    rintro w hw
    have h₂ := h.eventually_mem_iff hG h₀ (hAb hw) c
    refine ⟨?_, (isEdgePoint _ (h₂.self_of_nhds.1 (hAG hw)) (hn w)).comap (ψ := .refl ℂ) ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hw
      exact h.isEdgePoint_bent hG hc hy.2
    · filter_upwards [h₂] with w hw using ⟨hw, fun _ => .of_forall fun _ => rfl⟩
  refine eventually_eq_view_of_meets _ (h.eventually_mem_iff hG h₀ hz c) (hAG hw) (hn _)
    (hE _ hw).1 ?_
  have ha : β ⟨k, -2⟩ ∈ A := ⟨-2, by norm_num, rfl⟩
  refine (Meets.eventually_eq S.dual_dual (ψ := .refl ℂ) (image_id _) hA hAG hE ha hw ?_).1
  -- the labels above the place where the uprights begin to turn
  let W := numbers (fence s c)
  have hW : W.length = s.length + 1 := by simp [W, numbers, fence]
  have hL : W.height s.length = -2 := by
    rw [Numbers.height, hW]
    push_cast
    ring
  have hc' : (levelWord [] (fence s c).1 s.length)[s.length + k]? = some c' := by
    rw [levelWord_eq (fence s c).2 (x := ((s.map S.dual).reverse ++ s, .cup c, []))
      (by simp [fence])]
    simp only [Piece.dom, List.append_nil]
    rw [List.getElem?_append_right (by simp)]
    simpa using hc
  have hm : β ⟨k, -2⟩ = W.mid (s.length, s.length + k) := by
    rw [h.apply_upright k le_rfl, Numbers.mid, hL]
  have hV := eventually_view_eq (fence s c) (z := β ⟨k, -2⟩) (fun j hj e =>
    Numbers.notMem_points (W := W) (L := s.length) (z := β ⟨k, -2⟩) (by simp [hm, Numbers.mid])
      (by simp [hm, Numbers.mid]) ⟨j, hj, e⟩) (by simp [fence]) hc' (hm ▸
      Numbers.mid_mem_strandSet (x := (s.length, s.length + k))
        ⟨by simp [numbers, fence], (List.getElem?_eq_some_iff.1 hc').1⟩)
  have hu : ∀ᶠ y : ℝ in 𝓝[>] (-2), y ∈ Ioo (-2 : ℝ) (-7 / 4) := Ioo_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun y : ℝ => β ⟨k, y⟩) (𝓝[>] (-2)) (𝓝[bent β G] (β ⟨k, -2⟩)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hβ.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hu] with y hy
    have h₂ := (h.im_nonpos_iff hk (y := y) (by linarith [hy.2])).2 (by linarith [hy.1])
    exact ⟨h₂, by
      rw [β.symm_apply_apply]
      exact (hG.mem_iff _ (mem_Iic.2 (by simp only; linarith [hy.2]))).2 ⟨k, hk, rfl⟩⟩
  rw [← nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2
    (h.eventually_mem_iff hG h₀ (hAb ha) c))] at hV
  refine ht.frequently (Eventually.frequently ?_)
  have hν := ((tendsto_symm_bent β G _).comp ht).eventually
    (hG.colour k c' hc _ (by simp) (mem_Iic.2 (by norm_num)))
  filter_upwards [hu, ht.eventually hV, hν] with y hy h₂ h₃
  refine ⟨fun e => ?_, ?_⟩
  · have := congrArg im (β.injective e)
    simp only at this
    linarith [hy.1]
  · refine Eq.trans h₃ (Eq.trans ?_ h₂.symm)
    simp only [Function.comp_apply, β.symm_apply_apply]
    rw [h.apply_upright k le_rfl, h.apply_upright k hy.1.le]

/-- The end of an upright on the real line. -/
theorem isEdgePoint_of_upright {m : ℕ} {c : S.Colour}
    (hX : ∀ᶠ w : ℂ in 𝓝 m, w ∈ X ↔ w.im ≤ 0 ∧ w.re = m)
    (hν : ∀ᶠ w : ℂ in 𝓝[X] m, ∀ᶠ w' in 𝓝[X] w,
      ν w w' = {a | w.im < w'.im ∧ a = .inl c ∨ w'.im < w.im ∧ a = .inl (S.dual c)}) :
    IsEdgePoint S.dual X ν m :=
  ⟨im, fun r => ⟨m, r⟩, Iic 0, c, continuous_im, equivRealProdCLM.symm.continuous.comp
    (f := fun r : ℝ => ((m : ℝ), r)) (by fun_prop), fun _ => rfl, isLowerSet_Iic _, by
      filter_upwards [hX] with w hw
      rw [hw]
      exact and_congr_right fun _ => ⟨fun e => Complex.ext e.symm rfl, fun e => by rw [← e]⟩, hν⟩

/-- The end of an upright on the real line is the end of a web. -/
theorem isWebPoint_of_upright {m : ℕ} {c : S.Colour}
    (hX : ∀ᶠ w : ℂ in 𝓝 m, w ∈ X ↔ w.im ≤ 0 ∧ w.re = m)
    (hν : ∀ᶠ w : ℂ in 𝓝[X] m, ∀ᶠ w' in 𝓝[X] w,
      ν w w' = {a | w.im < w'.im ∧ a = .inl c ∨ w'.im < w.im ∧ a = .inl (S.dual c)}) :
    IsWebPoint X ν m := by
  let u : List S.Colour := List.replicate (m + 1) (S.dual c)
  have hmX : (m : ℂ) ∈ X := hX.self_of_nhds.2 (by simp)
  have hc : ((u.map S.dual).reverse ++ u ++ [c, S.dual c])[m]? = some c := by
    simp only [u, List.map_replicate, List.reverse_replicate, S.dual_dual, List.append_assoc]
    rw [List.getElem?_append_left (by simp)]
    simp
  obtain ⟨-, he⟩ := eventually_view_end (fence u c) hc
  have hX' : ∀ᶠ w : ℂ in 𝓝 m, w ∈ X ↔ w ∈ drawing (fence u c).1 := by
    have hm : m < 2 * u.length := by
      simp only [u, List.length_replicate]
      omega
    filter_upwards [hX, eventually_exists_re_eq_iff hm (z := m) rfl,
      continuous_re.continuousAt.eventually_lt_const (by simp : (m : ℂ).re < m + 1),
      continuous_im.continuousAt.eventually_const_lt (by simp : -2 < (m : ℂ).im)]
      with w hw h₁ h₂ h₃
    rw [hw, mem_drawing_fence_iff (.inr (by simpa [u] using h₂)), h₁, or_iff_right fun h => ?_,
      mem_Icc, and_iff_right h₃.le]
    have := im_nonpos_of_mem_drawing h
    simp at this
    linarith
  have hE := isEdgePoint_of_upright hX hν
  have h := eventually_eq_view_of_meets _ hX' hmX (by simp [nodes_fence]) hE ?_
  · refine ⟨_, fence u c, .refl ℂ, fun _ _ => rfl, ?_⟩
    filter_upwards [hX', eventually_nhdsWithin_iff.1 h] with w h₁ h₂ using ⟨h₁, h₂⟩
  · rw [← nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 hX')] at he
    have h₀ : ∀ᶠ w : ℂ in 𝓝[X] (m : ℂ), w.im ≤ 0 ∧ w.re = m := by
      filter_upwards [nhdsWithin_le_nhds hX, self_mem_nhdsWithin] with w h h' using h.1 h'
    refine ((hE.frequently_ne hmX).and_eventually
      (he.and ((hν.self_of_nhdsWithin hmX).and h₀))).mono fun w ⟨h₁, h₂, h₃, h₄, h₅⟩ =>
        ⟨h₁, h₃.trans ?_⟩
    have h₆ : w.im < 0 := h₄.lt_of_ne fun e => h₁ (Complex.ext h₅ (by simp [e]))
    refine Eq.trans ?_ (h₂ h₁).symm
    simp [h₆, h₆.not_gt]

/-- Above the lower ends bending moves the graph to the right. -/
theorem IsBending.symm_apply (h : IsBending s β) (hz : -2 ≤ z.im) (hz₀ : -1 / 2 ≤ z.re - s.length) :
    β.symm z = z - s.length := by
  rw [β.symm_apply_eq, h.shift _ (by simpa using hz₀) (by simpa using hz), sub_add_cancel]

/-- The upper ends after bending. -/
theorem IsStripGraph.eventually_upper (h : IsStripGraph s t G ν) (hβ : IsBending s β) {k : ℕ}
    {c : S.Colour} (hc : t[k]? = some c) :
    (∀ᶠ w : ℂ in 𝓝 ((s.length + k : ℕ) : ℂ), w ∈ bent β G ↔
      w.im ≤ 0 ∧ w.re = (s.length + k : ℕ)) ∧
    ∀ᶠ w : ℂ in 𝓝[bent β G] ((s.length + k : ℕ) : ℂ), ∀ᶠ w' in 𝓝[bent β G] w,
      bentView β ν w w' =
        {a | w.im < w'.im ∧ a = .inl c ∨ w'.im < w.im ∧ a = .inl (S.dual c)} := by
  have hk := (List.getElem?_eq_some_iff.1 hc).1
  have h₁ : ∀ᶠ w : ℂ in 𝓝 ((s.length + k : ℕ) : ℂ), -1 / 2 < w.im :=
    continuous_im.continuousAt.eventually_const_lt (by norm_num)
  have h₂ : ∀ᶠ w : ℂ in 𝓝 ((s.length + k : ℕ) : ℂ), w ∈ bent β G ↔
      w.im ≤ 0 ∧ w.re = (s.length + k : ℕ) := by
    filter_upwards [h₁, eventually_exists_re_eq_iff (n := s.length + t.length)
      (Nat.add_lt_add_left hk _) (z := (s.length + k : ℕ)) rfl] with w hw hw'
    rw [hβ.mem_bent_iff h.lower h.le_re, h.upper.mem_iff _ (mem_Ici.2 (by simpa using hw.le))]
    constructor
    · rintro (⟨h₂, i, hi, e⟩ | ⟨h₂, i, hi, e⟩ | h₂)
      · refine ⟨h₂.2, hw'.1 ⟨s.length + i, by omega, ?_⟩⟩
        simp at e
        push_cast
        linarith
      · exact ⟨h₂.2, hw'.1 ⟨i, by omega, e⟩⟩
      · have := im_nonpos_of_mem_drawing h₂
        simp at this
        linarith
    · rintro ⟨h₂, e⟩
      exact .inl ⟨⟨by linarith, h₂⟩, k, hk, by simp [e]⟩
  refine ⟨h₂, ?_⟩
  have h₃ : ∀ᶠ w : ℂ in 𝓝[bent β G] ((s.length + k : ℕ) : ℂ), -1 / 2 < w.im ∧
      w.re = (s.length + k : ℕ) := by
    filter_upwards [nhdsWithin_le_nhds h₁, nhdsWithin_le_nhds h₂, self_mem_nhdsWithin]
      with w h₃ h₄ h₅ using ⟨h₃, (h₄.1 h₅).2⟩
  filter_upwards [h₃, eventually_eventually_nhdsWithin.2 h₃] with w hw hw'
  have hs {w : ℂ} (hw : -1 / 2 < w.im ∧ w.re = (s.length + k : ℕ)) : β.symm w = w - s.length :=
    hβ.symm_apply (by linarith [hw.1]) (by
      rw [hw.2]
      push_cast
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  filter_upwards [hw', (tendsto_symm_bent β G w).eventually (h.upper.colour k c hc _
    (by simp [hs hw, hw.2]) (mem_Ici.2 (by simpa [hs hw] using hw.1.le)))] with w' hw' h₄
  rw [bentView, h₄, hs hw, hs hw']
  simp

/-- Inner points of the graph after bending. -/
theorem IsStripGraph.isWebPoint_shift (h : IsStripGraph s t G ν) (hβ : IsBending s β) (hz : z ∈ G)
    (hz' : z.im ∈ Ioo (-2) 0) : IsWebPoint (bent β G) (bentView β ν) (z + s.length) := by
  have h₁ := (h.isWebPoint z hz hz').image_of_im_eq hz'.2 (Λ := .addRight (s.length : ℂ))
    (by simp) (by simp)
  have h₂ : ∀ᶠ w : ℂ in 𝓝 (z + s.length), w.im ∈ Ioo (-2 : ℝ) 0 ∧ (s.length - 1 : ℝ) < w.re := by
    have h₂ : (s.length - 1 : ℝ) < (z + s.length).re := by
      have := h.le_re z hz
      simp
      linarith
    exact (continuous_im.continuousAt.eventually (Ioo_mem_nhds (by simpa using hz'.1)
      (by simpa using hz'.2))).and (continuous_re.continuousAt.eventually_const_lt h₂)
  have h₃ : ∀ᶠ w : ℂ in 𝓝 (z + s.length), w ∈ bent β G ↔ w - s.length ∈ G := by
    filter_upwards [h₂] with w hw
    rw [hβ.mem_bent_iff h.lower h.le_re, and_iff_right ⟨hw.1.1.le, hw.1.2.le⟩]
    refine or_iff_left ?_
    rintro (⟨-, k, hk, e⟩ | h₃)
    · have := hw.2
      rw [e] at this
      have : s.length < k + 1 := by exact_mod_cast (by linarith : (s.length : ℝ) < k + 1)
      omega
    · have := im_nonpos_of_mem_drawing h₃
      simp at this
      linarith [hw.1.1]
  refine h₁.congr ?_ ?_
  · filter_upwards [h₃] with w hw
    rw [hw]
    exact ⟨fun h => ⟨_, h, sub_add_cancel _ _⟩, by rintro ⟨w, h, rfl⟩; simpa using h⟩
  · have h₄ : ∀ᶠ w : ℂ in 𝓝[bent β G] (z + s.length), β.symm w = w - s.length := by
      filter_upwards [nhdsWithin_le_nhds h₂, nhdsWithin_le_nhds h₃, self_mem_nhdsWithin]
        with w h₄ h₅ h₆
      have := h.le_re _ (h₅.1 h₆)
      exact hβ.symm_apply h₄.1.1.le (by simpa using this)
    filter_upwards [h₄, eventually_eventually_nhdsWithin.2 h₄] with w hw hw'
    filter_upwards [hw'] with w' hw'
    rw [bentView, hw, hw', sub_eq_add_neg, sub_eq_add_neg]
    rfl

/-- The ends of the graph after bending. -/
theorem IsStripGraph.bent_end (h : IsStripGraph s t G ν) (hβ : IsBending s β) {m : ℕ}
    {c : S.Colour} (hc : ((s.map S.dual).reverse ++ t)[m]? = some c) :
    (m : ℂ) ∈ bent β G ∧ bentView β ν m m = ∅ ∧ IsEdgePoint S.dual (bent β G) (bentView β ν) m ∧
      ∀ᶠ w : ℂ in 𝓝[bent β G] (m : ℂ), w ≠ m → bentView β ν m w = {.inl (S.dual c)} := by
  rcases lt_or_ge m s.length with hm | hm
  · have h₁ : (m : ℂ) ∈ bentEnds s := .inl ⟨by simp, m, hm, by simp⟩
    have h₂ : (m : ℂ) ∈ bent β G := (hβ.mem_bent_iff h.lower h.le_re).2 (.inr h₁)
    have h₃ := (hβ.eventually_eq_view h.lower h.le_re h₁ c).self_of_nhdsWithin h₂
    have h₄ : ((s.map S.dual).reverse ++ s ++ [c, S.dual c])[m]? = some c := by
      rw [List.getElem?_append_left (by simpa using hm)] at hc
      rw [List.append_assoc, List.getElem?_append_left (by simpa using hm), hc]
    refine ⟨h₂, ?_, ?_, ?_⟩
    · rw [h₃.self_of_nhdsWithin h₂, view_self _ (by simp [nodes_fence])]
    · obtain ⟨w, ⟨h₅, k, hk, e⟩, e'⟩ : (m : ℂ) ∈ β '' _ := hβ.image.symm ▸ h₁
      have := hβ.isEdgePoint_bent h.lower (List.getElem?_eq_getElem hk) h₅.2
      rwa [← e, Complex.eta, e'] at this
    · have h₅ := (eventually_view_end (fence s c) h₄).2
      rw [← nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2
        (hβ.eventually_mem_iff h.lower h.le_re h₁ c))] at h₅
      filter_upwards [h₃, h₅] with w h₃ h₅ using h₃ ▸ h₅
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [List.getElem?_append_right (by simp)] at hc
    have hc : t[k]? = some c := by simpa using hc
    obtain ⟨h₁, h₂⟩ := h.eventually_upper hβ hc
    have h₃ : ((s.length + k : ℕ) : ℂ) ∈ bent β G := h₁.self_of_nhds.2 (by simp)
    have h₄ := h₂.self_of_nhdsWithin h₃
    refine ⟨h₃, ?_, isEdgePoint_of_upright h₁ h₂, ?_⟩
    · rw [h₄.self_of_nhdsWithin h₃]
      simp
    · filter_upwards [h₄, nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with w h₅ h₆ h₇ h₈
      have h₉ : w.im < 0 := (h₆.1 h₇).1.lt_of_ne fun e =>
        h₈ (Complex.ext ((h₆.1 h₇).2.trans (by simp)) (e.trans (by simp)))
      rw [h₅]
      simp [h₉, h₉.not_gt]

/-- The graph is compact after bending. -/
theorem IsStripGraph.isCompact_bent (h : IsStripGraph s t G ν) (hβ : IsBending s β) :
    IsCompact (bent β G) := by
  have h₁ : IsCompact (bentEnds s) := by
    rw [← hβ.image]
    refine IsCompact.image ?_ β.continuous
    have : {z : ℂ | z.im ∈ Icc (-4 : ℝ) (-2) ∧ ∃ k < s.length, z.re = (k : ℕ)} =
        ⋃ k ∈ {k | k < s.length}, {(k : ℝ)} ×ℂ Icc (-4) (-2) := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, mem_reProdIm, mem_singleton_iff, exists_prop]
      exact ⟨fun ⟨h, k, hk, e⟩ => ⟨k, hk, e, h⟩, fun ⟨k, hk, e, h⟩ => ⟨h, k, hk, e⟩⟩
    rw [this]
    exact (finite_lt_nat _).isCompact_biUnion fun k _ => isCompact_singleton.reProdIm isCompact_Icc
  have h₂ : bent β G = (fun z : ℂ => z + s.length) '' (G ∩ {z : ℂ | z.im ∈ Icc (-2) 0}) ∪
      bentEnds s := by
    ext z
    rw [hβ.mem_bent_iff h.lower h.le_re, mem_union, and_comm]
    refine or_congr_left ⟨fun h => ⟨_, ⟨h.1, by simpa using h.2⟩, sub_add_cancel _ _⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    simpa using hw
  rw [h₂]
  exact (h.isCompact.image (by fun_prop)).union h₁

/-- **The lower ends of a labelled plane graph are bent up.** -/
theorem IsStripGraph.isPlaneGraph_bent (h : IsStripGraph s t G ν) (hβ : IsBending s β) :
    IsPlaneGraph ((s.map S.dual).reverse ++ t) (bent β G) (bentView β ν) where
  isCompact := h.isCompact_bent hβ
  isWebPoint z hz := by
    have h₁ (hz : z ∈ bentEnds s) : IsWebPoint (bent β G) (bentView β ν) z := by
      obtain ⟨w, ⟨-, k, hk, -⟩, -⟩ : z ∈ β '' _ := hβ.image.symm ▸ hz
      refine ⟨_, fence s s[k], .refl ℂ, fun _ _ => rfl, ?_⟩
      filter_upwards [hβ.eventually_mem_iff h.lower h.le_re hz s[k],
        eventually_nhdsWithin_iff.1 (hβ.eventually_eq_view h.lower h.le_re hz s[k])]
        with w h₁ h₂ using ⟨h₁, h₂⟩
    obtain ⟨h₂, h₃⟩ | h₂ := (hβ.mem_bent_iff h.lower h.le_re).1 hz
    · rcases h₂.2.eq_or_lt with h₄ | h₄
      · obtain ⟨k, hk, e⟩ := (h.upper.mem_iff _ (mem_Ici.2 (by norm_num [h₄]))).1 h₃
        obtain ⟨h₅, h₆⟩ := h.eventually_upper hβ (List.getElem?_eq_getElem hk)
        have e : z = (s.length + k : ℕ) := Complex.ext (by simp at e ⊢; linarith) (by simp [h₄])
        exact e ▸ isWebPoint_of_upright h₅ h₆
      · rcases h₂.1.eq_or_lt with h₅ | h₅
        · obtain ⟨k, hk, e⟩ := (h.lower.mem_iff _ (mem_Iic.2 (by norm_num [← h₅]))).1 h₃
          refine h₁ (hβ.image ▸ ⟨⟨k, -2⟩, ⟨by norm_num, k, hk, rfl⟩, ?_⟩)
          rw [hβ.apply_upright k le_rfl]
          exact Complex.ext (by simp at e ⊢; linarith) (by simp [← h₅])
        · have := h.isWebPoint_shift hβ h₃ (by simpa using ⟨h₅, h₄⟩)
          rwa [sub_add_cancel] at this
    · exact h₁ h₂
  ends m c := by
    constructor
    · intro hc
      obtain ⟨h₁, -, h₂, h₃⟩ := h.bent_end hβ hc
      exact ((h₂.frequently_ne h₁).and_eventually h₃).mono fun w h => h.2 h.1 ▸ rfl
    · intro h₁
      have h₂ : (m : ℂ) ∈ bent β G := by
        rw [← (h.isCompact_bent hβ).isClosed.closure_eq, mem_closure_iff_nhdsWithin_neBot]
        exact neBot_iff.2 fun e => by simp [e] at h₁
      obtain ⟨c', hc⟩ : ∃ c', ((s.map S.dual).reverse ++ t)[m]? = some c' := by
        refine ⟨_, List.getElem?_eq_getElem ?_⟩
        rw [List.length_append, List.length_reverse, List.length_map]
        obtain ⟨-, h₂⟩ | ⟨-, k, hk, e⟩ | h₂ := (hβ.mem_bent_iff h.lower h.le_re).1 h₂
        · obtain ⟨k, hk, e⟩ := (h.upper.mem_iff _ (mem_Ici.2 (by norm_num))).1 h₂
          simp at e
          have : m = k + s.length := by exact_mod_cast (by linarith : (m : ℝ) = k + s.length)
          omega
        · have : m = k := by exact_mod_cast e
          omega
        · have := im_nonpos_of_mem_drawing h₂
          norm_num at this
      obtain ⟨-, h₃, -, h₄⟩ := h.bent_end hβ hc
      obtain ⟨w, h₁, h₂⟩ := (h₁.and_eventually h₄).exists
      by_cases hw : w = m
      · rw [hw, h₃] at h₁
        exact absurd h₁ (notMem_empty _)
      · rw [h₂ hw] at h₁
        have h₃ : S.dual c = S.dual c' := Sum.inl_injective h₁
        rw [hc, ← S.dual_dual c, h₃, S.dual_dual]

end Skein.PlanarWebSignature
