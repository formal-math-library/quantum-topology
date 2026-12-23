/-
Strands, arcs and tripods in a strip.
-/
import Canon.Lemmas.Jordan.Tripods
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.ArcChain

/-!
# Pictures in a strip

A picture in a strip consists of strands that go up and of finitely many arcs and tripods between
them.  Two pictures with the same ends are carried onto each other by a homeomorphism of the plane
that moves only points of the strip.

## Main definitions

* `Skein.WebDrawing.IsPicture`: strands, arcs and tripods in a strip.
* `Skein.WebDrawing.picture`: the points of a picture.

## Main results

* `Skein.WebDrawing.IsPicture.exists_homeomorph`: the homeomorphism.
-/

open Set Complex Jordan

namespace Skein.WebDrawing

/-- The graph of a function of the height, between two heights. -/
def graph (f : ℝ → ℝ) (u v : ℝ) : Set ℂ := {z | z.im ∈ Icc u v ∧ z.re = f z.im}

/-- The graph of a continuous function is an arc. -/
theorem isArc_graph {f : ℝ → ℝ} {u v : ℝ} (hf : ContinuousOn f (Icc u v)) (h : u < v) :
    IsArc (graph f u v) ⟨f u, u⟩ ⟨f v, v⟩ := by
  have e : graph f u v = (fun y : ℝ => (⟨f y, y⟩ : ℂ)) '' Icc u v := by
    ext z
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨z.im, h₁, Complex.ext h₂.symm rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
  rw [e]
  refine IsArc.of_Icc h ?_ fun y _ y' _ he => congrArg Complex.im he
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hf.prodMk continuousOn_id)

/-- A picture in a strip: `K` strands that go up, the positions being `f`, and finitely many arcs
and tripods between them. -/
structure IsPicture {β : Type*} (W h : ℝ) (K : ℕ) (f : ℕ → ℝ → ℝ) (t : Finset β) (L M : β → Set ℂ)
    (p q r c : β → ℂ) : Prop where
  /-- The strands are continuous. -/
  continuousOn : ∀ k < K, ContinuousOn (f k) (Icc (-h) 0)
  /-- The strands stay in the rectangle. -/
  mem : ∀ k < K, ∀ y ∈ Icc (-h) 0, f k y ∈ Ioo (-1) W
  /-- The strands follow each other from the left to the right. -/
  lt : ∀ k l, k < l → l < K → ∀ y ∈ Icc (-h) 0, f k y < f l y
  /-- The arcs. -/
  isArc : ∀ b, IsArc (L b) (p b) (q b)
  /-- The arcs run in the rectangle. -/
  arc_mem : ∀ b, ∀ z ∈ L b, z.re ∈ Ioo (-1) W ∧ (z = p b ∨ z = q b ∨ z.im ∈ Ioo (-h) 0)
  /-- The arcs end at the top or at the bottom. -/
  ends : ∀ b, ((p b).im = 0 ∨ (p b).im = -h) ∧ ((q b).im = 0 ∨ (q b).im = -h)
  /-- The arcs do not meet the strands. -/
  arc_ne : ∀ b, ∀ z ∈ L b, ∀ k < K, z.re ≠ f k z.im
  /-- The legs. -/
  leg : ∀ b ∈ t, IsArc (M b) (c b) (r b)
  /-- The legs run in the rectangle. -/
  leg_mem : ∀ b ∈ t, ∀ z ∈ M b, z.re ∈ Ioo (-1) W ∧ (z = r b ∨ z.im ∈ Ioo (-h) 0)
  /-- The legs end at the top or at the bottom. -/
  leg_end : ∀ b ∈ t, (r b).im = 0 ∨ (r b).im = -h
  /-- The legs do not meet the strands. -/
  leg_ne : ∀ b ∈ t, ∀ z ∈ M b, ∀ k < K, z.re ≠ f k z.im
  /-- A leg meets its arc at its first point. -/
  inter : ∀ b ∈ t, L b ∩ M b = {c b}
  /-- Different arcs do not meet. -/
  disjoint : ∀ b b', b ≠ b' → Disjoint (L b) (L b')
  /-- A leg does not meet the other arcs. -/
  disjoint_leg : ∀ b, ∀ b' ∈ t, b ≠ b' → Disjoint (L b) (M b')
  /-- Different legs do not meet. -/
  disjoint_legs : ∀ b ∈ t, ∀ b' ∈ t, b ≠ b' → Disjoint (M b) (M b')

variable {β : Type*} {W h : ℝ} {K : ℕ} {f f' : ℕ → ℝ → ℝ} {t : Finset β}
  {L L' M M' : β → Set ℂ} {p q r c c' : β → ℂ}

/-- The rectangle of a picture. -/
theorem rectangle (hW : -1 < W) (hh : 0 < h) :
    IsJordanCurve (frontier (Icc (-1) W ×ℂ Icc (-h) 0)) ∧
      inside (frontier (Icc (-1) W ×ℂ Icc (-h) 0)) = Ioo (-1) W ×ℂ Ioo (-h) 0 ∧
      ∀ z : ℂ, z.re ∈ Icc (-1) W → (z.im = 0 ∨ z.im = -h) →
        z ∈ frontier (Icc (-1) W ×ℂ Icc (-h) 0) := by
  have hc : Convex ℝ (Icc (-1) W ×ℂ Icc (-h) 0) :=
    ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)
  have hK : IsCompact (Icc (-1) W ×ℂ Icc (-h) 0) := isCompact_Icc.reProdIm isCompact_Icc
  have hi : interior (Icc (-1) W ×ℂ Icc (-h) 0) = Ioo (-1) W ×ℂ Ioo (-h) 0 := by
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hn : (interior (Icc (-1) W ×ℂ Icc (-h) 0)).Nonempty := by
    rw [hi]
    exact ⟨⟨(-1 + W) / 2, -h / 2⟩, ⟨by constructor <;> dsimp only <;> linarith,
      by constructor <;> dsimp only <;> linarith⟩⟩
  refine ⟨isJordanCurve_frontier_of_convex hc hK hn, by rw [inside_frontier_of_convex hc hK hn, hi],
    fun z hz hz' => ?_⟩
  rw [hK.isClosed.frontier_eq, hi]
  refine ⟨⟨hz, ?_⟩, fun hz'' => ?_⟩
  · rcases hz' with hz' | hz'
    · exact ⟨by linarith, hz'.le⟩
    · exact ⟨hz'.ge, by linarith⟩
  · rcases hz' with hz' | hz'
    · exact hz''.2.2.ne hz'
    · exact hz''.2.1.ne' hz'

open Classical in
/-- A picture is a family of disjoint arcs and tripods in a rectangle. -/
theorem IsPicture.isTripodFamily [Fintype β] (H : IsPicture W h K f t L M p q r c) (hW : -1 < W)
    (hh : 0 < h) :
    IsTripodFamily (frontier (Icc (-1) W ×ℂ Icc (-h) 0)) ((Finset.range K).disjSum Finset.univ)
      ((∅ : Finset ℕ).disjSum t) (Sum.elim (fun k => graph (f k) (-h) 0) L)
      (Sum.elim (fun _ => ∅) M) (Sum.elim (fun k => ⟨f k (-h), -h⟩) p)
      (Sum.elim (fun k => ⟨f k 0, 0⟩) q) (Sum.elim (fun _ => 0) r) (Sum.elim (fun _ => 0) c) := by
  obtain ⟨-, hin, hfr⟩ := rectangle hW hh
  have h₀ : (0 : ℝ) ∈ Icc (-h) 0 := ⟨by linarith, le_rfl⟩
  have h₁ : -h ∈ Icc (-h) 0 := ⟨le_rfl, by linarith⟩
  have key : ∀ k < K, ∀ z ∈ graph (f k) (-h) 0, z.re ∈ Ioo (-1) W := fun k hk z hz =>
    hz.2 ▸ H.mem k hk _ hz.1
  have hS : ∀ i ∈ (Finset.range K).disjSum (Finset.univ : Finset β),
      (∃ k < K, i = .inl k) ∨ ∃ b, i = .inr b := fun i hi => by
    rcases i with k | b
    · simp only [Finset.inl_mem_disjSum, Finset.mem_range] at hi
      exact .inl ⟨k, hi, rfl⟩
    · exact .inr ⟨b, rfl⟩
  have hT : ∀ i ∈ (∅ : Finset ℕ).disjSum t, ∃ b ∈ t, i = .inr b := fun i hi => by
    rcases i with k | b
    · simp at hi
    · exact ⟨b, by simpa using hi, rfl⟩
  refine ⟨Finset.disjSum_mono (Finset.empty_subset _) (Finset.subset_univ _), fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi j hj hij => ?_, fun i hi j hj hij => ?_⟩
  · obtain ⟨k, hk, rfl⟩ | ⟨b, rfl⟩ := hS i hi
    · exact isArc_graph (H.continuousOn k hk) (by linarith)
    · exact H.isArc b
  · rw [hin]
    obtain ⟨k, hk, rfl⟩ | ⟨b, rfl⟩ := hS i hi
    · intro z hz
      rcases hz.1.1.eq_or_lt with h₂ | h₂
      · exact .inr (.inl (Complex.ext (by rw [hz.2, ← h₂]; rfl) h₂.symm))
      rcases hz.1.2.eq_or_lt with h₃ | h₃
      · exact .inr (.inr (Complex.ext (by rw [hz.2, h₃]; rfl) h₃))
      · exact .inl ⟨key k hk z hz, h₂, h₃⟩
    · intro z hz
      obtain ⟨h₂, h₃ | h₃ | h₃⟩ := H.arc_mem b z hz
      · exact .inr (.inl h₃)
      · exact .inr (.inr h₃)
      · exact .inl ⟨h₂, h₃⟩
  · obtain ⟨k, hk, rfl⟩ | ⟨b, rfl⟩ := hS i hi
    · exact hfr _ (Ioo_subset_Icc_self (H.mem k hk _ h₁)) (.inr rfl)
    · exact hfr _ (Ioo_subset_Icc_self (H.arc_mem b _ (H.isArc b).left_mem).1) (H.ends b).1
  · obtain ⟨k, hk, rfl⟩ | ⟨b, rfl⟩ := hS i hi
    · exact hfr _ (Ioo_subset_Icc_self (H.mem k hk _ h₀)) (.inl rfl)
    · exact hfr _ (Ioo_subset_Icc_self (H.arc_mem b _ (H.isArc b).right_mem).1) (H.ends b).2
  · obtain ⟨b, hb, rfl⟩ := hT i hi
    exact H.leg b hb
  · rw [hin]
    obtain ⟨b, hb, rfl⟩ := hT i hi
    intro z hz
    obtain ⟨h₂, h₃ | h₃⟩ := H.leg_mem b hb z hz
    · exact .inr h₃
    · exact .inl ⟨h₂, h₃⟩
  · obtain ⟨b, hb, rfl⟩ := hT i hi
    exact hfr _ (Ioo_subset_Icc_self (H.leg_mem b hb _ (H.leg b hb).right_mem).1) (H.leg_end b hb)
  · obtain ⟨b, hb, rfl⟩ := hT i hi
    exact H.inter b hb
  · obtain ⟨k, hk, rfl⟩ | ⟨b, rfl⟩ := hS i hi
    · obtain ⟨l, hl, rfl⟩ | ⟨b', rfl⟩ := hS j hj
      · refine disjoint_left.2 fun z hz hz' => ?_
        rcases lt_trichotomy k l with hkl | rfl | hkl
        · exact (H.lt k l hkl hl _ hz.1).ne (hz.2.symm.trans hz'.2)
        · exact hij rfl
        · exact (H.lt l k hkl hk _ hz.1).ne (hz'.2.symm.trans hz.2)
      · exact disjoint_left.2 fun z hz hz' => H.arc_ne b' z hz' k hk hz.2
    · obtain ⟨l, hl, rfl⟩ | ⟨b', rfl⟩ := hS j hj
      · exact disjoint_left.2 fun z hz hz' => H.arc_ne b z hz l hl hz'.2
      · exact H.disjoint b b' fun e => hij (congrArg Sum.inr e)
  · obtain ⟨b', hb', rfl⟩ := hT j hj
    obtain ⟨k, hk, rfl⟩ | ⟨b, rfl⟩ := hS i hi
    · exact disjoint_left.2 fun z hz hz' => H.leg_ne b' hb' z hz' k hk hz.2
    · exact H.disjoint_leg b b' hb' fun e => hij (congrArg Sum.inr e)
  · obtain ⟨b, hb, rfl⟩ := hT i hi
    obtain ⟨b', hb', rfl⟩ := hT j hj
    exact H.disjoint_legs b hb b' hb' fun e => hij (congrArg Sum.inr e)

/-- The points of a picture. -/
def picture (h : ℝ) (K : ℕ) (f : ℕ → ℝ → ℝ) (t : Finset β) (L M : β → Set ℂ) : Set ℂ :=
  (⋃ k < K, graph (f k) (-h) 0) ∪ (⋃ b, L b) ∪ ⋃ b ∈ t, M b

/-- Two pictures with the same ends are carried onto each other by a homeomorphism of the plane that
does not move the points off the strip. -/
theorem IsPicture.exists_homeomorph [Fintype β] (H : IsPicture W h K f t L M p q r c)
    (H' : IsPicture W h K f' t L' M' p q r c') (hW : -1 < W) (hh : 0 < h)
    (h₀ : ∀ k < K, f k 0 = f' k 0) (h₁ : ∀ k < K, f k (-h) = f' k (-h)) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z.im ∉ Ioo (-h) 0 → g z = z) ∧
      g '' picture h K f t L M = picture h K f' t L' M' := by
  classical
  have F := (H'.isTripodFamily hW hh).congr (p' := Sum.elim (fun k => ⟨f k (-h), -h⟩) p)
    (q' := Sum.elim (fun k => ⟨f k 0, 0⟩) q) (r' := Sum.elim (fun _ => 0) r)
    (c' := Sum.elim (fun _ => 0) c') (fun i hi => by
      rcases i with k | b
      · simp only [Finset.inl_mem_disjSum, Finset.mem_range] at hi
        simp [h₁ k hi]
      · rfl) (fun i hi => by
      rcases i with k | b
      · simp only [Finset.inl_mem_disjSum, Finset.mem_range] at hi
        simp [h₀ k hi]
      · rfl) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨hJ, hin, -⟩ := rectangle hW hh
  obtain ⟨g, hg, hL, hM⟩ := exists_homeomorph_of_tripods hJ (H.isTripodFamily hW hh) F
  refine ⟨g, fun z hz => hg z fun hz' => hz ?_, ?_⟩
  · rw [hin] at hz'
    exact hz'.2
  · simp only [picture, image_union, image_iUnion]
    congr 1
    · congr 1
      · exact iUnion₂_congr fun k hk => hL (.inl k) (by simpa using hk)
      · exact iUnion_congr fun b => hL (.inr b) (by simp)
    · exact iUnion₂_congr fun b hb => hM (.inr b) (by simpa using hb)

end Skein.WebDrawing
