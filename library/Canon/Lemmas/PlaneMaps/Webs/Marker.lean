/-
Connected graphs with one vertex of large valency.
-/
import Canon.Lemmas.PlaneMaps.ConnectedPicture
import Canon.Lemmas.PlaneMaps.Deform.OverInfinity
import Canon.Lemmas.PlaneMaps.Moves
import Canon.Lemmas.PlaneMaps.Webs.Figure

/-!
# Connected graphs with one vertex

There are connected drawings with one vertex that has as many ends as one likes.

## Main results

* `CategoryTheory.PivotalCategoryB.exists_marker`
-/

open CategoryTheory MonoidalCategory StringDiagram Set

universe t v u

namespace CategoryTheory.PivotalCategoryB

open GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} {obj : L → C} {K : Empty → SignedCoupon obj}

omit [PivotalCategoryB C] in
/-- The marks of strands are not those of vertices. -/
theorem inr_notMem_rowMarks {a : List (L × Bool)} {γ : ℕ → ℝ → OnePoint ℂ} {y y' : ℝ} {t} :
    (.inr t : Mark obj) ∉ rowMarks a γ y y' := by
  rintro ⟨i, ⟨c, _ | _⟩, -, ⟨_, -, ⟨⟩⟩⟩

omit [PivotalCategoryB C] in
theorem exists_of_inr_mem_shift {z : ℂ} {M : Set (Mark obj)} {t} (h : .inr t ∈ shift z M) :
    ∃ t', .inr t' ∈ M := by
  obtain ⟨_ | t', ht', ⟨⟩⟩ := h
  exact ⟨t', ht'⟩

/-- Many ends of strands that are joined in pairs. -/
theorem exists_caps (x : L) : ∀ n : ℕ, ∃ (l : List (L × Bool))
    (c : drawingRow K l ⟶ drawingRow K []) (_ : drawingRow K [] ⟶ drawingRow K l),
    n ≤ l.length ∧ (∀ t, .inr t ∉ marks K c) ∧
      ∀ (i : Bool) (r : List ((L × Bool) × Bool)) (T : List (NamedVertex obj Bool ⊕ Bool)),
        HasNames K c r [] T → (∀ e ∈ r, e.2 = i) → ∀ t ∈ T, pieceNames t = [i]
  | 0 => ⟨[], 𝟙 _, 𝟙 _, le_rfl, fun _ h => h, fun i r T h _ t ht => by
      rw [h.of_nil.2] at ht
      exact absurd ht List.not_mem_nil⟩
  | n + 1 => by
    obtain ⟨l, c, u, hl, hc, hT⟩ := exists_caps x n
    let d : drawingRow K ([(x, true), (x, !true)] ++ l) ⟶ drawingRow K l :=
      (rightStrands l).map (capRight K x true)
    refine ⟨[(x, true), (x, !true)] ++ l, d ≫ c, u ≫ (rightStrands l).map (cupRight K x true),
      (Nat.succ_le_succ hl).trans (Nat.le_succ _), fun t ht => ?_, fun i r T h hr t ht => ?_⟩
    · rw [marks_comp, show marks K d = _ from marks_right K l (capRight K x true),
        show marks K (capRight K x true) = _ from marks_cap K x true _ _ rfl rfl] at ht
      obtain ((ht | ht) | ht) | ht := ht
      · exact inr_notMem_rowMarks ht
      · exact inr_notMem_rowMarks ht
      · exact inr_notMem_rowMarks ht
      · obtain ⟨t', ht'⟩ := exists_of_inr_mem_shift ht
        exact hc t' ht'
    · obtain ⟨m, T₁, T₂, h₁, h₂, rfl⟩ := h.exists_of_comp
      obtain ⟨Q, r', s', -, rfl, rfl, h₃⟩ := h₁.exists_of_rightStrands
      obtain ⟨e, rfl, rfl, rfl⟩ := hasNames_capRight_iff.1 h₃
      obtain ht | ht := List.mem_append.1 ht
      · obtain rfl := List.mem_singleton.1 ht
        exact congrArg (fun e => [e]) (hr ((x, true), e) List.mem_cons_self)
      · exact hT i Q T₂ h₂ (fun e he => hr e (List.mem_append_right _ he)) t ht

/-- **A connected drawing with one vertex that has many ends.** -/
theorem exists_marker (x : L) (n : ℕ) : ∃ M : drawingRow K [] ⟶ drawingRow K [], 0 < M.length ∧
    _root_.IsPreconnected (picture K M) ∧ ∃ w ∈ picture K M,
      (∀ t, .inr t ∈ marks K M → t.1 = (w : OnePoint ℂ)) ∧
        ∃ t, .inr t ∈ marks K M ∧ n ≤ t.2.1.1.length := by
  obtain ⟨l, c, u, hl, hc, hT⟩ := exists_caps (K := K) x (n + 1)
  have h₁ : ∀ t, .inr t ∈ marks K (vertexLayer K l ((denote K).map u) ≫ c) ↔
      .inr t ∈ pieceMarks K 0 (.inl ⟨l, (denote K).map u⟩) := by
    intro t
    rw [marks_comp, show marks K (vertexLayer K l ((denote K).map u)) = _ from
      marks_drawingLayer K [] (.inl ⟨l, (denote K).map u⟩) [] [] l rfl (List.append_nil l)]
    constructor
    · rintro (((ht | ht) | ht) | ht)
      · exact absurd ht inr_notMem_rowMarks
      · exact absurd ht inr_notMem_rowMarks
      · exact ht
      · obtain ⟨t', ht'⟩ := exists_of_inr_mem_shift ht
        exact absurd ht' (hc t')
    · exact fun ht => .inl (.inr ht)
  obtain ⟨t, ht, hl'⟩ : ∃ t, .inr t ∈ pieceMarks K 0 (.inl ⟨l, (denote K).map u⟩) ∧
      t.2.1.1 = l := ⟨_, ⟨0, rfl⟩, rfl⟩
  have hz : ∀ t, .inr t ∈ pieceMarks K 0 (.inl ⟨l, (denote K).map u⟩) →
      t.1 = ((⟨(0 : ℕ), 1 / 2⟩ : ℂ) : OnePoint ℂ) := by
    rintro _ ⟨k, ⟨⟩⟩
    rfl
  obtain ⟨w, hw, e⟩ := (figure_marks K (vertexLayer K l ((denote K).map u) ≫ c)).subset
    (.inr ⟨t, (h₁ t).2 ht, rfl⟩)
  refine ⟨vertexLayer K l ((denote K).map u) ≫ c, ?_, ?_, w, hw,
    fun t' ht' => (hz t' ((h₁ t').1 ht')).trans ((hz t ht).symm.trans e.symm),
    t, (h₁ t).2 ht, (n.le_succ.trans hl).trans_eq (congrArg _ hl'.symm)⟩
  · exact (Nat.add_pos_left one_pos _).trans_eq
      (Quiver.Path.length_comp (vertexLayer K l ((denote K).map u)) c).symm
  · rw [isPreconnected_picture_iff]
    intro T hT' hmono
    obtain ⟨m, T₁, T₂, h₂, h₃, rfl⟩ := hT'.exists_of_comp
    obtain ⟨⟨m, φ⟩, -, rfl, hv, rfl⟩ := hasNames_vertexLayer_iff.1 h₂
    have hm : m.map _root_.Prod.fst = l := congrArg Sigma.fst hv
    obtain _ | ⟨a, m⟩ := m
    · simp [← hm] at hl
    have ha : ∀ b ∈ a :: m, b.2 = a.2 := fun b hb => hmono _ (List.mem_append_left _
      List.mem_cons_self) _ (List.mem_map_of_mem hb) _ (List.mem_map_of_mem List.mem_cons_self)
    refine ⟨a.2, fun t ht => ?_⟩
    obtain ht | ht := List.mem_append.1 ht
    · obtain rfl := List.mem_singleton.1 ht
      refine ⟨fun j hj => ?_, fun h => absurd h (List.cons_ne_nil _ _)⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hj
      exact ha b hb
    · have h := hT a.2 _ T₂ h₃ ha t ht
      exact ⟨fun j hj => List.mem_singleton.1 (h ▸ hj), fun h' => absurd (h.symm.trans h')
        (List.cons_ne_nil _ _)⟩

end CategoryTheory.PivotalCategoryB
