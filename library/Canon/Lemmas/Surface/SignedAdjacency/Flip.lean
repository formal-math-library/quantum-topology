/-
A diagonal exchange is a mutation of the signed adjacency matrix, punctures allowed.
-/
import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Surface.FlipSide
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency

/-!
# Diagonal exchanges mutate the signed adjacency matrix

Let `side : F → Fin 3 → E` label the sides of finitely many triangles, no label on more than two
sides.  Its signed count `Surface.signedCount side` is the matrix of Fomin, Shapiro and Thurston
read at all labels: a folded label stands for the third side of its triangle.  The diagonal
exchange in two different triangles that share a side turns this matrix into its mutation at the
common label.  Triangles may be folded before or after the exchange, so this is the combinatorial
content of their Proposition 4.8.

The proof separates the corners of the two triangles from those of the others and distinguishes
which of the pairs `a, b`, `c, d`, `b, c`, `d, a` of neighbouring sides of the square are glued.

## Main results

* `Surface.signedCount_flipSide`: the exchange is the mutation.
* `Surface.IdealTriangulation.signedAdjacency_eq_signedCount`: the signed adjacency matrix of an
  ideal triangulation is this count on the arcs.
-/

namespace Surface

variable {F E : Type*} [DecidableEq E]

/-- The negated signed count of corners of a labelling, read at the labels that stand for two
given labels: the matrix of Fomin, Shapiro and Thurston on all labels. -/
def signedCount [Fintype F] (side : F → Fin 3 → E) : Matrix E E ℤ :=
  Matrix.of fun i j =>
    -∑ e ∈ enclosingEdges side i, ∑ e' ∈ enclosingEdges side j, skewAdjacency side e e'

/-- The signed count of the corners of one triangle with the sides `p, q, r`. -/
def triangleTerm (p q r u v : E) : ℤ :=
  let δ := fun e l : E => if e = l then (1 : ℤ) else 0
  (δ p u * δ q v - δ q u * δ p v) + (δ q u * δ r v - δ r u * δ q v)
    + (δ r u * δ p v - δ p u * δ r v)

/-- A matrix whose column at `k` is `P - N`, with `P`, `N` nonnegative and of disjoint supports,
and which changes off the row and column of `k` by `P x * N y - N x * P y`, is mutated at `k`. -/
theorem eq_matrixMutation_of_column {B B' : Matrix E E ℤ} {k : E} (P N : E → ℤ)
    (hB : ∀ x y, B x y = -B y x) (hB' : ∀ x y, B' x y = -B' y x)
    (hP : ∀ x, 0 ≤ P x) (hN : ∀ x, 0 ≤ N x) (hPN : ∀ x, P x * N x = 0)
    (hcol : ∀ x, B x k = P x - N x) (hneg : ∀ x, B' x k = -B x k)
    (hoff : ∀ x y, x ≠ k → y ≠ k → B' x y = B x y + (P x * N y - N x * P y)) :
    B' = Cluster.matrixMutation id B k := by
  have habs : ∀ x, |B x k| = P x + N x := by
    intro x
    rw [hcol]
    rcases mul_eq_zero.1 (hPN x) with h | h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg (hN x), zero_add]
    · rw [h, sub_zero, abs_of_nonneg (hP x), add_zero]
  ext x y
  simp only [Cluster.matrixMutation, Matrix.of_apply, id_eq]
  by_cases hx : x = k
  · rw [if_pos (Or.inl hx), hx, hB', hneg, hB k y]
  by_cases hy : y = k
  · rw [if_pos (Or.inr hy), hy, hneg]
  rw [if_neg (not_or.2 ⟨hx, hy⟩), hoff x y hx hy, hB k y, abs_neg, habs, habs, hcol, hcol]
  have e : (P x + N x) * -(P y - N y) + (P x - N x) * (P y + N y)
      = (P x * N y - N x * P y) * 2 := by ring
  rw [e, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]

section Labelling

variable {side : F → Fin 3 → E}
  (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r)

omit [DecidableEq E] in
include h0 in
/-- A label on two sides is on no further side. -/
theorem eq_or_eq_of_label_eq {p q r : F × Fin 3} (hqr : q ≠ r)
    (h : side q.1 q.2 = side r.1 r.2) (hp : side p.1 p.2 = side q.1 q.2) : p = q ∨ p = r := by
  rcases h0 p q r hp h with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd h1 hqr
  · exact Or.inr h1

variable [Fintype F]

include h0 in
/-- A label that is the sides `k`, `k + 1` of a triangle stands for the side `k + 2`. -/
theorem enclosingEdges_of_label_eq {f : F} {k : Fin 3} (h : side f k = side f (k + 1)) :
    enclosingEdges side (side f k) = {side f (k + 2)} := by
  ext e
  rw [mem_enclosingEdges, Finset.mem_singleton]
  constructor
  · rintro (⟨g, m, h1, h2, rfl⟩ | ⟨h1, -⟩)
    · have hne : ((f, k) : F × Fin 3) ≠ (f, k + 1) := fun e =>
        fin_three_add_one_ne k (congrArg Prod.snd e).symm
      rcases eq_or_eq_of_label_eq h0 (p := (g, m)) hne h h1 with e1 | e1 <;>
      rcases eq_or_eq_of_label_eq h0 (p := (g, m + 1)) hne h h2 with e2 | e2 <;>
      · rw [Prod.mk.injEq] at e1 e2
        have : m = k := by
          have h3 : ∀ m k : Fin 3, (m = k ∨ m = k + 1) → (m + 1 = k ∨ m + 1 = k + 1) → m = k := by
            decide
          exact h3 m k (by tauto) (by tauto)
        rw [this, e1.1]
    · exact absurd h.symm (h1 f k rfl)
  · rintro rfl
    exact Or.inl ⟨f, k, rfl, h.symm, rfl⟩

include h0 in
/-- A label on a side whose two neighbours in the triangle have other labels stands for
itself. -/
theorem enclosingEdges_of_label_ne {f : F} {k : Fin 3} (h1 : side f (k + 1) ≠ side f k)
    (h2 : side f (k + 2) ≠ side f k) : enclosingEdges side (side f k) = {side f k} := by
  refine enclosingEdges_eq_singleton fun g m hm hm' => ?_
  have hne : ((g, m) : F × Fin 3) ≠ (g, m + 1) := fun e =>
    fin_three_add_one_ne m (congrArg Prod.snd e).symm
  rcases eq_or_eq_of_label_eq h0 (p := (f, k)) hne (hm.trans hm'.symm) hm.symm with e | e <;>
    rw [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
  · exact h1 hm'
  · have : m + 1 + 2 = m := by fin_cases m <;> decide
    rw [this] at h2
    exact h2 hm

include h0 in
/-- Exactly one label stands for each label. -/
theorem exists_enclosingEdges_eq (x : E) : ∃ e, enclosingEdges side x = {e} := by
  by_cases h : ∃ f k, side f k = x ∧ side f (k + 1) = x
  · obtain ⟨f, k, h1, h2⟩ := h
    exact ⟨side f (k + 2), h1 ▸ enclosingEdges_of_label_eq h0 (h1.trans h2.symm)⟩
  · exact ⟨x, enclosingEdges_eq_singleton fun f k h1 h2 => h ⟨f, k, h1, h2⟩⟩

/-- The label standing for `x` is `x`, or the third side of a triangle folded along `x`. -/
theorem eq_or_folded_of_enclosingEdges_eq {x e : E} (h : enclosingEdges side x = {e}) :
    e = x ∨ ∃ f k, side f k = x ∧ side f (k + 1) = x ∧ side f (k + 2) = e := by
  have := (mem_enclosingEdges (side := side) (i := x)).1 (h ▸ Finset.mem_singleton_self e)
  tauto

/-- When one label stands for each label, the signed count is the signed count of corners read
at these labels. -/
theorem signedCount_apply {π : E → E} (hπ : ∀ x, enclosingEdges side x = {π x}) (x y : E) :
    signedCount side x y = -skewAdjacency side (π x) (π y) := by
  simp [signedCount, hπ]

/-- The signed count of a labelling is skew-symmetric. -/
theorem signedCount_apply_eq_neg (x y : E) : signedCount side x y = -signedCount side y x := by
  simp only [signedCount, Matrix.of_apply]
  rw [neg_neg, ← Finset.sum_neg_distrib]
  simp only [← Finset.sum_neg_distrib]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  rw [skewAdjacency_apply_eq_neg side e e', neg_neg]

omit [Fintype F] in
/-- The corners of one triangle, as a triangle term read from any of its sides. -/
theorem sum_corners_eq_triangleTerm (f : F) (k : Fin 3) (u v : E) :
    ∑ m : Fin 3, ((if side f m = u ∧ side f (m + 1) = v then (1 : ℤ) else 0)
      - (if side f m = v ∧ side f (m + 1) = u then 1 else 0))
      = triangleTerm (side f k) (side f (k + 1)) (side f (k + 2)) u v := by
  rw [sum_fin_three_from _ k, fin_three_add_one_add_one, fin_three_add_two_add_one]
  have e : ∀ a b c d : E, (if a = c ∧ b = d then (1 : ℤ) else 0)
      = (if a = c then 1 else 0) * (if b = d then 1 else 0) := by
    intro a b c d
    split_ifs <;> simp_all
  simp only [triangleTerm, e]
  ring

end Labelling

/-- The signed count of the corners of the triangles outside two given ones. -/
def outerTerm [Fintype F] [DecidableEq F] (side : F → Fin 3 → E) (f₁ f₂ : F) (u v : E) : ℤ :=
  ∑ f ∈ ((Finset.univ : Finset F).erase f₁).erase f₂, ∑ m : Fin 3,
    ((if side f m = u ∧ side f (m + 1) = v then (1 : ℤ) else 0)
      - (if side f m = v ∧ side f (m + 1) = u then 1 else 0))

section Square

variable [Fintype F] [DecidableEq F] {side : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The corners of a labelling are those of two triangles and those of the others. -/
theorem skewAdjacency_eq_outer_add (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) (u v : E) :
    skewAdjacency side u v = outerTerm side f₁ f₂ u v
      + (triangleTerm (side f₁ k₁) (side f₁ (k₁ + 1)) (side f₁ (k₁ + 2)) u v
        + triangleTerm (side f₂ k₂) (side f₂ (k₂ + 1)) (side f₂ (k₂ + 2)) u v) := by
  simp only [skewAdjacency, Matrix.of_apply, outerTerm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₁), ← Finset.add_sum_erase _ _
    (Finset.mem_erase.2 ⟨hf.symm, Finset.mem_univ f₂⟩), sum_corners_eq_triangleTerm f₁ k₁,
    sum_corners_eq_triangleTerm f₂ k₂]
  ring

/-- The corners after the exchange: the two new triangles and the unchanged others. -/
theorem skewAdjacency_flipSide_eq_outer_add (hf : f₁ ≠ f₂) (u v : E) :
    skewAdjacency (flipSide side f₁ k₁ f₂ k₂) u v = outerTerm side f₁ f₂ u v
      + (triangleTerm (side f₁ k₁) (side f₁ (k₁ + 2)) (side f₂ (k₂ + 1)) u v
        + triangleTerm (side f₂ k₂) (side f₂ (k₂ + 2)) (side f₁ (k₁ + 1)) u v) := by
  rw [skewAdjacency_eq_outer_add hf k₁ k₂, flipSide_fst side f₁ k₁ f₂ k₂ hf,
    flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf, flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf,
    flipSide_snd side f₁ k₁ f₂ k₂ hf, flipSide_snd_add_one side f₁ k₁ f₂ k₂ hf,
    flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf]
  congr 1
  refine Finset.sum_congr rfl fun f hfm => ?_
  simp only [Finset.mem_erase] at hfm
  simp only [flipSide_of_ne side f₁ k₁ f₂ k₂ hfm.2.1 hfm.1]

/-- A label that is on the sides of the two triangles only has no outer corners. -/
theorem outerTerm_eq_zero {l : E} (hl : ∀ f m, side f m = l → f = f₁ ∨ f = f₂) (v : E) :
    outerTerm side f₁ f₂ l v = 0 ∧ outerTerm side f₁ f₂ v l = 0 := by
  constructor <;> refine Finset.sum_eq_zero fun f hfm => Finset.sum_eq_zero fun m _ => ?_ <;>
    simp only [Finset.mem_erase] at hfm <;>
    rw [if_neg (fun h => ?_), if_neg (fun h => ?_), sub_zero] <;>
    · rcases h with ⟨p, q⟩
      first
      | rcases hl _ _ p with e | e <;> exact absurd e (by tauto)
      | rcases hl _ _ q with e | e <;> exact absurd e (by tauto)

variable (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r) (hf : f₁ ≠ f₂) (h12 : side f₁ k₁ = side f₂ k₂)

omit [Fintype F] [DecidableEq F] [DecidableEq E] in
include h0 hf h12 in
/-- The four labels around the square differ from that of the diagonal. -/
theorem square_ne_diag : side f₁ (k₁ + 1) ≠ side f₁ k₁ ∧ side f₁ (k₁ + 2) ≠ side f₁ k₁ ∧
    side f₂ (k₂ + 1) ≠ side f₁ k₁ ∧ side f₂ (k₂ + 2) ≠ side f₁ k₁ := by
  have key := fun p hp => eq_or_eq_of_label_eq h0 (p := p) (q := (f₁, k₁)) (r := (f₂, k₂))
    (fun e => hf (congrArg Prod.fst e)) h12 hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have := key (_, _) h <;>
    simp only [Prod.mk.injEq] at this
  · rcases this with ⟨-, e⟩ | ⟨e, -⟩
    · exact fin_three_add_one_ne k₁ e
    · exact hf e
  · rcases this with ⟨-, e⟩ | ⟨e, -⟩
    · exact fin_three_add_two_ne k₁ e
    · exact hf e
  · rcases this with ⟨e, -⟩ | ⟨-, e⟩
    · exact hf e.symm
    · exact fin_three_add_one_ne k₂ e
  · rcases this with ⟨e, -⟩ | ⟨-, e⟩
    · exact hf e.symm
    · exact fin_three_add_two_ne k₂ e

omit [Fintype F] [DecidableEq F] [DecidableEq E] in
include h0 hf h12 in
/-- The diagonal is on the sides of the two triangles only. -/
theorem diag_mem_square (f : F) (m : Fin 3) (h : side f m = side f₁ k₁) : f = f₁ ∨ f = f₂ := by
  rcases eq_or_eq_of_label_eq h0 (p := (f, m)) (q := (f₁, k₁)) (r := (f₂, k₂))
    (fun e => hf (congrArg Prod.fst e)) h12 h with e | e
  · exact Or.inl (congrArg Prod.fst e)
  · exact Or.inr (congrArg Prod.fst e)

omit [DecidableEq F] in
/-- Only itself and the inner side of a folded triangle of the square can stand for a label on
the square's two triangles only. -/
theorem square_of_enclosingEdges_eq {x l : E} (h : enclosingEdges side x = {l}) (hxl : x ≠ l)
    (hl : ∀ f m, side f m = l → f = f₁ ∨ f = f₂) :
    (x = side f₁ k₁ ∨ x = side f₁ (k₁ + 1) ∨ x = side f₁ (k₁ + 2)) ∨
      (x = side f₂ k₂ ∨ x = side f₂ (k₂ + 1) ∨ x = side f₂ (k₂ + 2)) := by
  rcases eq_or_folded_of_enclosingEdges_eq h with e | ⟨g, m, hm, -, hl'⟩
  · exact absurd e.symm hxl
  · rcases hl g _ hl' with rfl | rfl
    · rcases fin_three_cases k₁ m with rfl | rfl | rfl <;> simp [hm]
    · rcases fin_three_cases k₂ m with rfl | rfl | rfl <;> simp [hm]

omit [Fintype F] [DecidableEq F] [DecidableEq E] in
/-- The labels of the sides after the exchange are still on at most two sides. -/
theorem flipSide_label_le_two [DecidableEq F]
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) (hf : f₁ ≠ f₂) :
    ∀ p q r : F × Fin 3, flipSide side f₁ k₁ f₂ k₂ p.1 p.2 = flipSide side f₁ k₁ f₂ k₂ q.1 q.2 →
      flipSide side f₁ k₁ f₂ k₂ q.1 q.2 = flipSide side f₁ k₁ f₂ k₂ r.1 r.2 →
      p = q ∨ q = r ∨ p = r := by
  let σ : F × Fin 3 → F × Fin 3 := fun p =>
    if p = (f₁, k₁ + 1) then (f₁, k₁ + 2)
    else if p = (f₁, k₁ + 2) then (f₂, k₂ + 1)
    else if p = (f₂, k₂ + 1) then (f₂, k₂ + 2)
    else if p = (f₂, k₂ + 2) then (f₁, k₁ + 1)
    else p
  have hval : ∀ p : F × Fin 3, flipSide side f₁ k₁ f₂ k₂ p.1 p.2 = side (σ p).1 (σ p).2 := by
    rintro ⟨f, k⟩
    simp only [σ, flipSide, if_neg hf, Prod.mk.injEq]
    split_ifs <;> rfl
  have hinj : Function.Injective σ := by
    intro p q
    have := fin_three_add_two_ne_add_one k₁
    have := fin_three_add_two_ne_add_one k₂
    simp only [σ]
    split_ifs <;> intro h <;> simp_all
  intro p q r h1 h2
  rw [hval, hval] at h1 h2
  exact (h0 _ _ _ h1 h2).imp (fun e => hinj e) (Or.imp (fun e => hinj e) fun e => hinj e)

/-- A label on no side of the square stands for the same label after the exchange. -/
theorem enclosingEdges_flipSide_of_outside {x : E}
    (h1 : ∀ m, side f₁ m ≠ x) (h2 : ∀ m, side f₂ m ≠ x) :
    enclosingEdges (flipSide side f₁ k₁ f₂ k₂) x = enclosingEdges side x := by
  by_cases hf : f₁ = f₂
  · have : flipSide side f₁ k₁ f₂ k₂ = side := by
      funext f m
      simp [flipSide, hf]
    rw [this]
  have hout : ∀ g m, flipSide side f₁ k₁ f₂ k₂ g m = x → g ≠ f₁ ∧ g ≠ f₂ := by
    intro g m h
    constructor <;> rintro rfl
    · rcases fin_three_cases k₁ m with rfl | rfl | rfl
      · exact h1 _ (flipSide_fst side g _ f₂ k₂ hf ▸ h)
      · exact h1 _ (flipSide_fst_add_one side g _ f₂ k₂ hf ▸ h)
      · exact h2 _ (flipSide_fst_add_two side g _ f₂ k₂ hf ▸ h)
    · rcases fin_three_cases k₂ m with rfl | rfl | rfl
      · exact h2 _ (flipSide_snd side f₁ k₁ g _ hf ▸ h)
      · exact h2 _ (flipSide_snd_add_one side f₁ k₁ g _ hf ▸ h)
      · exact h1 _ (flipSide_snd_add_two side f₁ k₁ g _ hf ▸ h)
  have hout' : ∀ g m, side g m = x → g ≠ f₁ ∧ g ≠ f₂ := fun g m h =>
    ⟨fun e => h1 m (e ▸ h), fun e => h2 m (e ▸ h)⟩
  ext e
  rw [mem_enclosingEdges, mem_enclosingEdges]
  have heq : ∀ g, g ≠ f₁ → g ≠ f₂ → ∀ m, flipSide side f₁ k₁ f₂ k₂ g m = side g m :=
    fun g a b m => flipSide_of_ne side f₁ k₁ f₂ k₂ a b m
  constructor
  · rintro (⟨g, m, p, q, r⟩ | ⟨p, rfl⟩)
    · obtain ⟨a, b⟩ := hout g m p
      rw [heq g a b] at p q r
      exact Or.inl ⟨g, m, p, q, r⟩
    · refine Or.inr ⟨fun g m hg hg' => ?_, rfl⟩
      obtain ⟨a, b⟩ := hout' g m hg
      exact p g m (heq g a b m ▸ hg) (heq g a b _ ▸ hg')
  · rintro (⟨g, m, p, q, r⟩ | ⟨p, rfl⟩)
    · obtain ⟨a, b⟩ := hout' g m p
      exact Or.inl ⟨g, m, by rw [heq g a b]; exact p, by rw [heq g a b]; exact q,
        by rw [heq g a b]; exact r⟩
    · refine Or.inr ⟨fun g m hg hg' => ?_, rfl⟩
      obtain ⟨a, b⟩ := hout g m hg
      exact p g m (heq g a b m ▸ hg) (heq g a b _ ▸ hg')

end Square

section Exchange

variable [Fintype F] [DecidableEq F] {side : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
  (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r) (hf : f₁ ≠ f₂) (h12 : side f₁ k₁ = side f₂ k₂)

omit [Fintype F] [DecidableEq E] in
/-- The two triangles of the exchange may be named in either order. -/
theorem flipSide_comm : flipSide side f₁ k₁ f₂ k₂ = flipSide side f₂ k₂ f₁ k₁ := by
  by_cases hf : f₁ = f₂
  · funext f m
    simp [flipSide, hf]
  funext f m
  by_cases h1 : f = f₁
  · subst h1
    rcases fin_three_cases k₁ m with rfl | rfl | rfl
    · rw [flipSide_fst side f m f₂ k₂ hf, flipSide_snd side f₂ k₂ f m (Ne.symm hf)]
    · rw [flipSide_fst_add_one side f k₁ f₂ k₂ hf,
        flipSide_snd_add_one side f₂ k₂ f k₁ (Ne.symm hf)]
    · rw [flipSide_fst_add_two side f k₁ f₂ k₂ hf,
        flipSide_snd_add_two side f₂ k₂ f k₁ (Ne.symm hf)]
  by_cases h2 : f = f₂
  · subst h2
    rcases fin_three_cases k₂ m with rfl | rfl | rfl
    · rw [flipSide_snd side f₁ k₁ f m hf, flipSide_fst side f m f₁ k₁ (Ne.symm hf)]
    · rw [flipSide_snd_add_one side f₁ k₁ f k₂ hf,
        flipSide_fst_add_one side f k₂ f₁ k₁ (Ne.symm hf)]
    · rw [flipSide_snd_add_two side f₁ k₁ f k₂ hf,
        flipSide_fst_add_two side f k₂ f₁ k₁ (Ne.symm hf)]
  rw [flipSide_of_ne side f₁ k₁ f₂ k₂ h1 h2, flipSide_of_ne side f₂ k₂ f₁ k₁ h2 h1]

omit [DecidableEq F] in
/-- A label on no side of the square is represented by a label on some other triangle: by none
of those that lie on the two triangles only. -/
theorem label_ne_of_outside {x e l : E} (he : enclosingEdges side x = {e})
    (hk : x ≠ side f₁ k₁) (ha : x ≠ side f₁ (k₁ + 1)) (hb : x ≠ side f₁ (k₁ + 2))
    (hk' : x ≠ side f₂ k₂) (hc : x ≠ side f₂ (k₂ + 1)) (hd : x ≠ side f₂ (k₂ + 2))
    (hl : ∀ f m, side f m = l → f = f₁ ∨ f = f₂) (hxl : x ≠ l) : e ≠ l := by
  rintro rfl
  rcases square_of_enclosingEdges_eq (k₁ := k₁) (k₂ := k₂) he hxl hl with
    (h | h | h) | (h | h | h) <;> contradiction

/-- A label on no side of the square stands for the same label after the exchange, in a form
with the six sides listed. -/
theorem enclosingEdges_flipSide_of_ne {x : E}
    (hk : x ≠ side f₁ k₁) (ha : x ≠ side f₁ (k₁ + 1)) (hb : x ≠ side f₁ (k₁ + 2))
    (hk' : x ≠ side f₂ k₂) (hc : x ≠ side f₂ (k₂ + 1)) (hd : x ≠ side f₂ (k₂ + 2)) :
    enclosingEdges (flipSide side f₁ k₁ f₂ k₂) x = enclosingEdges side x := by
  apply enclosingEdges_flipSide_of_outside
  · intro m
    rcases fin_three_cases k₁ m with rfl | rfl | rfl <;> exact Ne.symm ‹_›
  · intro m
    rcases fin_three_cases k₂ m with rfl | rfl | rfl <;> exact Ne.symm ‹_›

include h0 hf h12 in
/-- The label of the diagonal stands for itself before and after the exchange. -/
theorem enclosingEdges_diag :
    enclosingEdges side (side f₁ k₁) = {side f₁ k₁} ∧
      enclosingEdges (flipSide side f₁ k₁ f₂ k₂) (side f₁ k₁) = {side f₁ k₁} := by
  obtain ⟨ha, hb, hc, -⟩ := square_ne_diag h0 hf h12
  refine ⟨enclosingEdges_of_label_ne h0 ha hb, ?_⟩
  have e0 := flipSide_fst side f₁ k₁ f₂ k₂ hf
  have := enclosingEdges_of_label_ne (flipSide_label_le_two (k₁ := k₁) (k₂ := k₂) h0 hf)
    (f := f₁) (k := k₁) (by rw [e0, flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf]; exact hb)
    (by rw [e0, flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf]; exact hc)
  rwa [e0] at this

include h0 hf h12 in
/-- No neighbouring sides of the square are glued: nothing is folded in it. -/
theorem signedCount_flipSide_of_generic
    (hab : side f₁ (k₁ + 1) ≠ side f₁ (k₁ + 2)) (hcd : side f₂ (k₂ + 1) ≠ side f₂ (k₂ + 2))
    (hbc : side f₁ (k₁ + 2) ≠ side f₂ (k₂ + 1)) (hda : side f₂ (k₂ + 2) ≠ side f₁ (k₁ + 1)) :
    signedCount (flipSide side f₁ k₁ f₂ k₂) =
      Cluster.matrixMutation id (signedCount side) (side f₁ k₁) := by
  obtain ⟨ha, hb, hc, hd⟩ := square_ne_diag h0 hf h12
  obtain ⟨hkk, hkk'⟩ := enclosingEdges_diag h0 hf h12
  have h0' := flipSide_label_le_two (k₁ := k₁) (k₂ := k₂) h0 hf
  have hR : ∀ v, outerTerm side f₁ f₂ (side f₁ k₁) v = 0 ∧
      outerTerm side f₁ f₂ v (side f₁ k₁) = 0 :=
    outerTerm_eq_zero (diag_mem_square h0 hf h12)
  choose π hπ using exists_enclosingEdges_eq h0
  choose π' hπ' using exists_enclosingEdges_eq h0'
  set k := side f₁ k₁ with hkdef
  set a := side f₁ (k₁ + 1) with hadef
  set b := side f₁ (k₁ + 2) with hbdef
  set c := side f₂ (k₂ + 1) with hcdef
  set d := side f₂ (k₂ + 2) with hddef
  -- where each label stands
  have hk : π k = k ∧ π' k = k := by
    constructor
    · simpa [hπ] using hkk
    · simpa [hπ'] using hkk'
  have sq : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d → π x = x ∧ π' x = x := by
    have hA := flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf
    have hB := flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf
    have hC := flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf
    have hD := flipSide_snd_add_one side f₁ k₁ f₂ k₂ hf
    have hK := flipSide_fst side f₁ k₁ f₂ k₂ hf
    have hK' := flipSide_snd side f₁ k₁ f₂ k₂ hf
    rintro x (rfl | rfl | rfl | rfl)
    · refine ⟨?_, ?_⟩
      · have := enclosingEdges_of_label_ne h0 (f := f₁) (k := k₁ + 1)
          (by rw [fin_three_add_one_add_one]; exact Ne.symm hab)
          (by rw [show k₁ + 1 + 2 = k₁ by grind]; exact Ne.symm ha)
        simpa [hπ] using this
      · have := enclosingEdges_of_label_ne h0' (f := f₂) (k := k₂ + 2)
          (by rw [fin_three_add_two_add_one, hK', hA, ← h12]; exact Ne.symm ha)
          (by rw [show k₂ + 2 + 2 = k₂ + 1 by grind, hA, hD]; exact hda)
        rw [hA] at this
        simpa [hπ'] using this
    · refine ⟨?_, ?_⟩
      · have := enclosingEdges_of_label_ne h0 (f := f₁) (k := k₁ + 2)
          (by rw [fin_three_add_two_add_one]; exact Ne.symm hb)
          (by rw [show k₁ + 2 + 2 = k₁ + 1 by grind]; exact hab)
        simpa [hπ] using this
      · have := enclosingEdges_of_label_ne h0' (f := f₁) (k := k₁ + 1)
          (by rw [fin_three_add_one_add_one, hC, hB]; exact Ne.symm hbc)
          (by rw [show k₁ + 1 + 2 = k₁ by grind, hK, hB]; exact Ne.symm hb)
        rw [hB] at this
        simpa [hπ'] using this
    · refine ⟨?_, ?_⟩
      · have := enclosingEdges_of_label_ne h0 (f := f₂) (k := k₂ + 1)
          (by rw [fin_three_add_one_add_one]; exact Ne.symm hcd)
          (by rw [show k₂ + 1 + 2 = k₂ by grind, ← h12]; exact Ne.symm hc)
        simpa [hπ] using this
      · have := enclosingEdges_of_label_ne h0' (f := f₁) (k := k₁ + 2)
          (by rw [fin_three_add_two_add_one, hK, hC]; exact Ne.symm hc)
          (by rw [show k₁ + 2 + 2 = k₁ + 1 by grind, hB, hC]; exact hbc)
        rw [hC] at this
        simpa [hπ'] using this
    · refine ⟨?_, ?_⟩
      · have := enclosingEdges_of_label_ne h0 (f := f₂) (k := k₂ + 2)
          (by rw [fin_three_add_two_add_one, ← h12]; exact Ne.symm hd)
          (by rw [show k₂ + 2 + 2 = k₂ + 1 by grind]; exact hcd)
        simpa [hπ] using this
      · have := enclosingEdges_of_label_ne h0' (f := f₂) (k := k₂ + 1)
          (by rw [fin_three_add_one_add_one, hA, hD]; exact Ne.symm hda)
          (by rw [show k₂ + 1 + 2 = k₂ by grind, hK', hD, ← h12]; exact Ne.symm hd)
        rw [hD] at this
        simpa [hπ'] using this
  have hπeq : ∀ x, π' x = π x ∧ (x ≠ k → π x ≠ k) := by
    intro x
    by_cases hxk : x = k
    · simp [hxk, hk]
    by_cases hsq : x = a ∨ x = b ∨ x = c ∨ x = d
    · obtain ⟨p, q⟩ := sq x hsq
      exact ⟨q.trans p.symm, fun h => by rwa [p]⟩
    simp only [not_or] at hsq
    obtain ⟨n1, n2, n3, n4⟩ := hsq
    have n5 : x ≠ side f₂ k₂ := h12 ▸ hxk
    refine ⟨?_, fun _ => label_ne_of_outside (hπ x) hxk n1 n2 n5 n3 n4
      (diag_mem_square h0 hf h12) hxk⟩
    have := enclosingEdges_flipSide_of_ne hxk n1 n2 n5 n3 n4
    simpa [hπ, hπ'] using this
  refine eq_matrixMutation_of_column
    (fun x => (if a = π x then 1 else 0) + (if c = π x then 1 else 0))
    (fun x => (if b = π x then 1 else 0) + (if d = π x then 1 else 0))
    signedCount_apply_eq_neg signedCount_apply_eq_neg ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; split_ifs <;> simp
  · intro x; split_ifs <;> simp
  · intro x; split_ifs <;> simp_all
  · intro x
    rw [signedCount_apply hπ, hk.1, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12, (hR _).2]
    simp only [← hkdef, ← hadef, ← hbdef, ← hcdef, ← hddef]
    simp [triangleTerm, ha, hb, hc, hd]
    ring
  · intro x
    rw [signedCount_apply hπ, signedCount_apply hπ', (hπeq x).1, hk.1, hk.2,
      skewAdjacency_flipSide_eq_outer_add hf, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12,
      (hR _).2]
    simp only [← hkdef, ← hadef, ← hbdef, ← hcdef, ← hddef]
    simp [triangleTerm, ha, hb, hc, hd]
    ring
  · intro x y hx hy
    rw [signedCount_apply hπ, signedCount_apply hπ', (hπeq x).1, (hπeq y).1,
      skewAdjacency_flipSide_eq_outer_add hf, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12]
    simp only [triangleTerm, ← hkdef, ← hadef, ← hbdef, ← hcdef, ← hddef,
      if_neg (Ne.symm ((hπeq x).2 hx)), if_neg (Ne.symm ((hπeq y).2 hy))]
    ring

include h0 hf h12 in
/-- The sides `a`, `b` of the square are glued, so the first triangle is folded, and `c`, `d` are
not. -/
theorem signedCount_flipSide_of_folded_before
    (hab : side f₁ (k₁ + 1) = side f₁ (k₁ + 2)) (hcd : side f₂ (k₂ + 1) ≠ side f₂ (k₂ + 2)) :
    signedCount (flipSide side f₁ k₁ f₂ k₂) =
      Cluster.matrixMutation id (signedCount side) (side f₁ k₁) := by
  obtain ⟨ha, -, hc, hd⟩ := square_ne_diag h0 hf h12
  obtain ⟨hkk, hkk'⟩ := enclosingEdges_diag h0 hf h12
  have h0' := flipSide_label_le_two (k₁ := k₁) (k₂ := k₂) h0 hf
  have honly : ∀ g m, side g m = side f₁ (k₁ + 1) → g = f₁ := by
    intro g m hgm
    rcases eq_or_eq_of_label_eq h0 (p := (g, m)) (q := (f₁, k₁ + 1)) (r := (f₁, k₁ + 2))
      (fun e => fin_three_add_two_ne_add_one k₁ (congrArg Prod.snd e).symm) hab hgm with e | e <;>
      exact congrArg Prod.fst e
  have hac : side f₂ (k₂ + 1) ≠ side f₁ (k₁ + 1) := fun e => hf (honly _ _ e).symm
  have had : side f₂ (k₂ + 2) ≠ side f₁ (k₁ + 1) := fun e => hf (honly _ _ e).symm
  have hR : ∀ v, outerTerm side f₁ f₂ (side f₁ k₁) v = 0 ∧
      outerTerm side f₁ f₂ v (side f₁ k₁) = 0 :=
    outerTerm_eq_zero (diag_mem_square h0 hf h12)
  have hRa : ∀ v, outerTerm side f₁ f₂ (side f₁ (k₁ + 1)) v = 0 ∧
      outerTerm side f₁ f₂ v (side f₁ (k₁ + 1)) = 0 :=
    outerTerm_eq_zero fun g m hgm => Or.inl (honly g m hgm)
  choose π hπ using exists_enclosingEdges_eq h0
  choose π' hπ' using exists_enclosingEdges_eq h0'
  set k := side f₁ k₁ with hkdef
  set a := side f₁ (k₁ + 1) with hadef
  set c := side f₂ (k₂ + 1) with hcdef
  set d := side f₂ (k₂ + 2) with hddef
  have hk : π k = k ∧ π' k = k := by
    constructor
    · simpa [hπ] using hkk
    · simpa [hπ'] using hkk'
  have hA := flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf
  have hB := flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf
  have hC := flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf
  have hD := flipSide_snd_add_one side f₁ k₁ f₂ k₂ hf
  have hK := flipSide_fst side f₁ k₁ f₂ k₂ hf
  have hK' := flipSide_snd side f₁ k₁ f₂ k₂ hf
  have hπa : π a = k ∧ π' a = a := by
    constructor
    · have := enclosingEdges_of_label_eq h0 (f := f₁) (k := k₁ + 1)
        (by rw [fin_three_add_one_add_one, ← hadef]; exact hab)
      rw [show k₁ + 1 + 2 = k₁ by grind] at this
      simpa [hπ] using this
    · have := enclosingEdges_of_label_ne h0' (f := f₂) (k := k₂ + 2)
        (by rw [fin_three_add_two_add_one, hK', hA, ← h12]; exact Ne.symm ha)
        (by rw [show k₂ + 2 + 2 = k₂ + 1 by grind, hA, hD]; exact had)
      rw [hA] at this
      simpa [hπ'] using this
  have hπcd : ∀ x, x = c ∨ x = d → π x = x ∧ π' x = x := by
    rintro x (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · have := enclosingEdges_of_label_ne h0 (f := f₂) (k := k₂ + 1)
          (by rw [fin_three_add_one_add_one]; exact Ne.symm hcd)
          (by rw [show k₂ + 1 + 2 = k₂ by grind, ← h12]; exact Ne.symm hc)
        simpa [hπ] using this
      · have := enclosingEdges_of_label_ne h0' (f := f₁) (k := k₁ + 2)
          (by rw [fin_three_add_two_add_one, hK, hC]; exact Ne.symm hc)
          (by rw [show k₁ + 2 + 2 = k₁ + 1 by grind, hB, hC, ← hab]; exact Ne.symm hac)
        rw [hC] at this
        simpa [hπ'] using this
    · refine ⟨?_, ?_⟩
      · have := enclosingEdges_of_label_ne h0 (f := f₂) (k := k₂ + 2)
          (by rw [fin_three_add_two_add_one, ← h12]; exact Ne.symm hd)
          (by rw [show k₂ + 2 + 2 = k₂ + 1 by grind]; exact hcd)
        simpa [hπ] using this
      · have := enclosingEdges_of_label_ne h0' (f := f₂) (k := k₂ + 1)
          (by rw [fin_three_add_one_add_one, hA, hD]; exact Ne.symm had)
          (by rw [show k₂ + 1 + 2 = k₂ by grind, hK', hD, ← h12]; exact Ne.symm hd)
        rw [hD] at this
        simpa [hπ'] using this
  have key : ∀ x, x ≠ k → (π x = k ∧ π' x = a) ∨ (π' x = π x ∧ π x ≠ k ∧ π x ≠ a) := by
    intro x hxk
    by_cases hxa : x = a
    · exact Or.inl (by rw [hxa]; exact hπa)
    right
    by_cases hsq : x = c ∨ x = d
    · obtain ⟨p, q⟩ := hπcd x hsq
      exact ⟨q.trans p.symm, by rwa [p], by rwa [p]⟩
    simp only [not_or] at hsq
    obtain ⟨n3, n4⟩ := hsq
    have n2 : x ≠ side f₁ (k₁ + 2) := hab ▸ hxa
    have n5 : x ≠ side f₂ k₂ := h12 ▸ hxk
    refine ⟨?_, label_ne_of_outside (hπ x) hxk hxa n2 n5 n3 n4
      (diag_mem_square h0 hf h12) hxk, label_ne_of_outside (hπ x) hxk hxa n2 n5 n3 n4
      (fun g m hgm => Or.inl (honly g m hgm)) hxa⟩
    simpa [hπ, hπ'] using enclosingEdges_flipSide_of_ne hxk hxa n2 n5 n3 n4
  refine eq_matrixMutation_of_column
    (fun x => if c = π x then 1 else 0) (fun x => if d = π x then 1 else 0)
    signedCount_apply_eq_neg signedCount_apply_eq_neg ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; split_ifs <;> simp
  · intro x; split_ifs <;> simp
  · intro x; split_ifs <;> simp_all
  · intro x
    rw [signedCount_apply hπ, hk.1, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12, (hR _).2]
    simp only [← hkdef, ← hadef, ← hab, ← hcdef, ← hddef]
    simp [triangleTerm, ha, hc, hd]
    ring
  · intro x
    rw [signedCount_apply hπ, signedCount_apply hπ', hk.1, hk.2,
      skewAdjacency_flipSide_eq_outer_add hf, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12,
      (hR _).2, (hR _).2]
    simp only [← hkdef, ← hadef, ← hab, ← hcdef, ← hddef]
    by_cases hxk : x = k
    · simp [hxk, hk, triangleTerm, ha, hc, hd]
    rcases key x hxk with ⟨p, q⟩ | ⟨p, q, r⟩
    · simp [p, q, triangleTerm, ha, hc, hd, hac, had]
    · simp [p, Ne.symm r, triangleTerm, ha, hc, hd]
      ring
  · intro x y hx hy
    rw [signedCount_apply hπ, signedCount_apply hπ',
      skewAdjacency_flipSide_eq_outer_add hf, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12]
    simp only [← hkdef, ← hadef, ← hab, ← hcdef, ← hddef]
    rcases key x hx with ⟨p, q⟩ | ⟨p, q, r⟩ <;> rcases key y hy with ⟨p', q'⟩ | ⟨p', q', r'⟩
    · simp [p, q, p', q', triangleTerm, hR, hRa, ha, hc, hd, hac, had]
    · simp [p, q, p', Ne.symm q', Ne.symm r', triangleTerm, hR, hRa, ha, Ne.symm ha, hc, hd, hac,
        had]
    · simp [p, Ne.symm q, Ne.symm r, p', q', triangleTerm, hR, hRa, ha, Ne.symm ha, hc, hd, hac,
        had]
    · simp only [p, p', triangleTerm, if_neg (Ne.symm q), if_neg (Ne.symm q'), if_neg (Ne.symm r),
        if_neg (Ne.symm r')]
      ring

include h0 hf h12 in
/-- The sides `b`, `c` of the square are glued, so the first new triangle is folded, and `d`, `a`
are not. -/
theorem signedCount_flipSide_of_folded_after
    (hbc : side f₁ (k₁ + 2) = side f₂ (k₂ + 1)) (hda : side f₂ (k₂ + 2) ≠ side f₁ (k₁ + 1)) :
    signedCount (flipSide side f₁ k₁ f₂ k₂) =
      Cluster.matrixMutation id (signedCount side) (side f₁ k₁) := by
  obtain ⟨ha, hb, -, hd⟩ := square_ne_diag h0 hf h12
  obtain ⟨hkk, hkk'⟩ := enclosingEdges_diag h0 hf h12
  have h0' := flipSide_label_le_two (k₁ := k₁) (k₂ := k₂) h0 hf
  have honly : ∀ g m, side g m = side f₁ (k₁ + 2) →
      (g, m) = (f₁, k₁ + 2) ∨ (g, m) = (f₂, k₂ + 1) := fun g m hgm =>
    eq_or_eq_of_label_eq h0 (p := (g, m)) (fun e => hf (congrArg Prod.fst e)) hbc hgm
  have hab : side f₁ (k₁ + 1) ≠ side f₁ (k₁ + 2) := fun e => by
    rcases honly _ _ e with e' | e'
    · exact fin_three_add_two_ne_add_one k₁ (congrArg Prod.snd e').symm
    · exact hf (congrArg Prod.fst e')
  have hbd : side f₂ (k₂ + 2) ≠ side f₁ (k₁ + 2) := fun e => by
    rcases honly _ _ e with e' | e'
    · exact hf (congrArg Prod.fst e').symm
    · exact fin_three_add_two_ne_add_one k₂ (congrArg Prod.snd e')
  have hbl : ∀ g m, side g m = side f₁ (k₁ + 2) → g = f₁ ∨ g = f₂ := fun g m hgm =>
    (honly g m hgm).imp (congrArg Prod.fst) (congrArg Prod.fst)
  have hR : ∀ v, outerTerm side f₁ f₂ (side f₁ k₁) v = 0 ∧
      outerTerm side f₁ f₂ v (side f₁ k₁) = 0 :=
    outerTerm_eq_zero (diag_mem_square h0 hf h12)
  have hRb : ∀ v, outerTerm side f₁ f₂ (side f₁ (k₁ + 2)) v = 0 ∧
      outerTerm side f₁ f₂ v (side f₁ (k₁ + 2)) = 0 := outerTerm_eq_zero hbl
  choose π hπ using exists_enclosingEdges_eq h0
  choose π' hπ' using exists_enclosingEdges_eq h0'
  set k := side f₁ k₁ with hkdef
  set a := side f₁ (k₁ + 1) with hadef
  set b := side f₁ (k₁ + 2) with hbdef
  set d := side f₂ (k₂ + 2) with hddef
  have hk : π k = k ∧ π' k = k := by
    constructor
    · simpa [hπ] using hkk
    · simpa [hπ'] using hkk'
  have hA := flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf
  have hB := flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf
  have hC := flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf
  have hD := flipSide_snd_add_one side f₁ k₁ f₂ k₂ hf
  have hK := flipSide_fst side f₁ k₁ f₂ k₂ hf
  have hK' := flipSide_snd side f₁ k₁ f₂ k₂ hf
  have hπb : π b = b ∧ π' b = k := by
    constructor
    · have := enclosingEdges_of_label_ne h0 (f := f₁) (k := k₁ + 2)
        (by rw [fin_three_add_two_add_one]; exact Ne.symm hb)
        (by rw [show k₁ + 2 + 2 = k₁ + 1 by grind]; exact hab)
      simpa [hπ] using this
    · have := enclosingEdges_of_label_eq h0' (f := f₁) (k := k₁ + 1)
        (by rw [fin_three_add_one_add_one, hB, hC, ← hbdef]; exact hbc)
      rw [show k₁ + 1 + 2 = k₁ by grind, hB, hK] at this
      simpa [hπ'] using this
  have hπad : ∀ x, x = a ∨ x = d → π x = x ∧ π' x = x := by
    rintro x (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · have := enclosingEdges_of_label_ne h0 (f := f₁) (k := k₁ + 1)
          (by rw [fin_three_add_one_add_one]; exact Ne.symm hab)
          (by rw [show k₁ + 1 + 2 = k₁ by grind]; exact Ne.symm ha)
        simpa [hπ] using this
      · have := enclosingEdges_of_label_ne h0' (f := f₂) (k := k₂ + 2)
          (by rw [fin_three_add_two_add_one, hK', hA, ← h12]; exact Ne.symm ha)
          (by rw [show k₂ + 2 + 2 = k₂ + 1 by grind, hA, hD]; exact hda)
        rw [hA] at this
        simpa [hπ'] using this
    · refine ⟨?_, ?_⟩
      · have := enclosingEdges_of_label_ne h0 (f := f₂) (k := k₂ + 2)
          (by rw [fin_three_add_two_add_one, ← h12]; exact Ne.symm hd)
          (by rw [show k₂ + 2 + 2 = k₂ + 1 by grind, ← hbc]; exact Ne.symm hbd)
        simpa [hπ] using this
      · have := enclosingEdges_of_label_ne h0' (f := f₂) (k := k₂ + 1)
          (by rw [fin_three_add_one_add_one, hA, hD]; exact Ne.symm hda)
          (by rw [show k₂ + 1 + 2 = k₂ by grind, hK', hD, ← h12]; exact Ne.symm hd)
        rw [hD] at this
        simpa [hπ'] using this
  have key : ∀ x, x ≠ k → (π x = b ∧ π' x = k) ∨ (π' x = π x ∧ π x ≠ k ∧ π x ≠ b) := by
    intro x hxk
    by_cases hxb : x = b
    · exact Or.inl (by rw [hxb]; exact hπb)
    right
    by_cases hsq : x = a ∨ x = d
    · obtain ⟨p, q⟩ := hπad x hsq
      exact ⟨q.trans p.symm, by rwa [p], by rwa [p]⟩
    simp only [not_or] at hsq
    obtain ⟨n1, n4⟩ := hsq
    have n3 : x ≠ side f₂ (k₂ + 1) := hbc ▸ hxb
    have n5 : x ≠ side f₂ k₂ := h12 ▸ hxk
    refine ⟨?_, label_ne_of_outside (hπ x) hxk n1 hxb n5 n3 n4
      (diag_mem_square h0 hf h12) hxk, label_ne_of_outside (hπ x) hxk n1 hxb n5 n3 n4 hbl hxb⟩
    simpa [hπ, hπ'] using enclosingEdges_flipSide_of_ne hxk n1 hxb n5 n3 n4
  refine eq_matrixMutation_of_column
    (fun x => if a = π x then 1 else 0) (fun x => if d = π x then 1 else 0)
    signedCount_apply_eq_neg signedCount_apply_eq_neg ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; split_ifs <;> simp
  · intro x; split_ifs <;> simp
  · intro x; split_ifs <;> simp_all
  · intro x
    rw [signedCount_apply hπ, hk.1, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12, (hR _).2]
    simp only [← hkdef, ← hadef, ← hbdef, ← hbc, ← hddef]
    simp [triangleTerm, ha, hb, hd]
    ring
  · intro x
    rw [signedCount_apply hπ, signedCount_apply hπ', hk.1, hk.2,
      skewAdjacency_flipSide_eq_outer_add hf, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12,
      (hR _).2, (hR _).2]
    simp only [← hkdef, ← hadef, ← hbdef, ← hbc, ← hddef]
    by_cases hxk : x = k
    · simp [hxk, hk, triangleTerm, ha, hb, hd]
    rcases key x hxk with ⟨p, q⟩ | ⟨p, q, r⟩
    · simp [p, q, triangleTerm, ha, hb, hd, hab, hbd]
    · simp [p, Ne.symm r, triangleTerm, ha, hb, hd]
  · intro x y hx hy
    rw [signedCount_apply hπ, signedCount_apply hπ',
      skewAdjacency_flipSide_eq_outer_add hf, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12]
    simp only [← hkdef, ← hadef, ← hbdef, ← hbc, ← hddef]
    rcases key x hx with ⟨p, q⟩ | ⟨p, q, r⟩ <;> rcases key y hy with ⟨p', q'⟩ | ⟨p', q', r'⟩
    · simp [p, q, p', q', triangleTerm, hR, hRb, ha, hb, hd, hab, hbd]
    · simp [p, q, p', Ne.symm q', Ne.symm r', triangleTerm, hR, hRb, ha, hb, Ne.symm hb, hd, hab,
        hbd]
      ring
    · simp [p, Ne.symm q, Ne.symm r, p', q', triangleTerm, hR, hRb, ha, hb, Ne.symm hb, hd, hab,
        hbd]
      ring
    · simp only [p, p', triangleTerm, if_neg (Ne.symm q), if_neg (Ne.symm q'), if_neg (Ne.symm r),
        if_neg (Ne.symm r')]
      ring

include h0 hf h12 in
/-- Both pairs `a, b` and `c, d` are glued: both triangles are folded along their loop. -/
theorem signedCount_flipSide_of_double_before
    (hab : side f₁ (k₁ + 1) = side f₁ (k₁ + 2)) (hcd : side f₂ (k₂ + 1) = side f₂ (k₂ + 2)) :
    signedCount (flipSide side f₁ k₁ f₂ k₂) =
      Cluster.matrixMutation id (signedCount side) (side f₁ k₁) := by
  obtain ⟨ha, -, hc, -⟩ := square_ne_diag h0 hf h12
  obtain ⟨hkk, hkk'⟩ := enclosingEdges_diag h0 hf h12
  have h0' := flipSide_label_le_two (k₁ := k₁) (k₂ := k₂) h0 hf
  have honly : ∀ g m, side g m = side f₁ (k₁ + 1) → g = f₁ := fun g m hgm =>
    (eq_or_eq_of_label_eq h0 (p := (g, m)) (q := (f₁, k₁ + 1)) (r := (f₁, k₁ + 2))
      (fun e => fin_three_add_two_ne_add_one k₁ (congrArg Prod.snd e).symm) hab hgm).elim
      (congrArg Prod.fst) (congrArg Prod.fst)
  have honly' : ∀ g m, side g m = side f₂ (k₂ + 1) → g = f₂ := fun g m hgm =>
    (eq_or_eq_of_label_eq h0 (p := (g, m)) (q := (f₂, k₂ + 1)) (r := (f₂, k₂ + 2))
      (fun e => fin_three_add_two_ne_add_one k₂ (congrArg Prod.snd e).symm) hcd hgm).elim
      (congrArg Prod.fst) (congrArg Prod.fst)
  have hac : side f₂ (k₂ + 1) ≠ side f₁ (k₁ + 1) := fun e => hf (honly _ _ e).symm
  have hR := outerTerm_eq_zero (diag_mem_square h0 hf h12)
  have hRa := outerTerm_eq_zero (f₁ := f₁) (f₂ := f₂) fun g m hgm => Or.inl (honly g m hgm)
  have hRc := outerTerm_eq_zero (f₁ := f₁) (f₂ := f₂) fun g m hgm => Or.inr (honly' g m hgm)
  choose π hπ using exists_enclosingEdges_eq h0
  choose π' hπ' using exists_enclosingEdges_eq h0'
  set k := side f₁ k₁ with hkdef
  set a := side f₁ (k₁ + 1) with hadef
  set c := side f₂ (k₂ + 1) with hcdef
  have hk : π k = k ∧ π' k = k := by
    constructor
    · simpa [hπ] using hkk
    · simpa [hπ'] using hkk'
  have hA := flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf
  have hB := flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf
  have hC := flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf
  have hK := flipSide_fst side f₁ k₁ f₂ k₂ hf
  have hK' := flipSide_snd side f₁ k₁ f₂ k₂ hf
  have hπa : π a = k ∧ π' a = a := by
    constructor
    · have := enclosingEdges_of_label_eq h0 (f := f₁) (k := k₁ + 1)
        (by rw [fin_three_add_one_add_one, ← hadef]; exact hab)
      rw [show k₁ + 1 + 2 = k₁ by grind] at this
      simpa [hπ] using this
    · have := enclosingEdges_of_label_ne h0' (f := f₁) (k := k₁ + 1)
        (by rw [fin_three_add_one_add_one, hC, hB, ← hab]; exact hac)
        (by rw [show k₁ + 1 + 2 = k₁ by grind, hK, hB, ← hab]; exact Ne.symm ha)
      rw [hB, ← hab] at this
      simpa [hπ'] using this
  have hπc : π c = k ∧ π' c = c := by
    constructor
    · have := enclosingEdges_of_label_eq h0 (f := f₂) (k := k₂ + 1)
        (by rw [fin_three_add_one_add_one, ← hcdef]; exact hcd)
      rw [show k₂ + 1 + 2 = k₂ by grind, ← h12] at this
      simpa [hπ] using this
    · have := enclosingEdges_of_label_ne h0' (f := f₁) (k := k₁ + 2)
        (by rw [fin_three_add_two_add_one, hK, hC]; exact Ne.symm hc)
        (by rw [show k₁ + 2 + 2 = k₁ + 1 by grind, hB, hC, ← hab]; exact Ne.symm hac)
      rw [hC] at this
      simpa [hπ'] using this
  have key : ∀ x, (π x = k ∧ (π' x = k ∨ π' x = a ∨ π' x = c)) ∨
      (π' x = π x ∧ π x ≠ k ∧ π x ≠ a ∧ π x ≠ c) := by
    intro x
    by_cases hxk : x = k
    · exact Or.inl (by simp [hxk, hk])
    by_cases hxa : x = a
    · exact Or.inl (by simp [hxa, hπa])
    by_cases hxc : x = c
    · exact Or.inl (by simp [hxc, hπc])
    right
    have n2 : x ≠ side f₁ (k₁ + 2) := hab ▸ hxa
    have n4 : x ≠ side f₂ (k₂ + 2) := hcd ▸ hxc
    have n5 : x ≠ side f₂ k₂ := h12 ▸ hxk
    refine ⟨?_, label_ne_of_outside (hπ x) hxk hxa n2 n5 hxc n4
      (diag_mem_square h0 hf h12) hxk, label_ne_of_outside (hπ x) hxk hxa n2 n5 hxc n4
      (fun g m hgm => Or.inl (honly g m hgm)) hxa, label_ne_of_outside (hπ x) hxk hxa n2 n5 hxc n4
      (fun g m hgm => Or.inr (honly' g m hgm)) hxc⟩
    simpa [hπ, hπ'] using enclosingEdges_flipSide_of_ne hxk hxa n2 n5 hxc n4
  have heq : ∀ x y, signedCount (flipSide side f₁ k₁ f₂ k₂) x y = signedCount side x y := by
    intro x y
    rw [signedCount_apply hπ, signedCount_apply hπ',
      skewAdjacency_flipSide_eq_outer_add hf, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12]
    simp only [← hkdef, ← hadef, ← hab, ← hcdef, ← hcd]
    rcases key x with ⟨p, q | q | q⟩ | ⟨p, q⟩ <;> rcases key y with ⟨p', q' | q' | q'⟩ | ⟨p', q'⟩ <;>
      simp only [p, p', q, q', hR, hRa, hRc, triangleTerm] <;> ring
  refine eq_matrixMutation_of_column (fun _ => 0) (fun _ => 0)
    signedCount_apply_eq_neg signedCount_apply_eq_neg (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => mul_zero 0) ?_ ?_ fun x y _ _ => by simp [heq]
  · intro x
    rw [signedCount_apply hπ, hk.1, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12, (hR _).2]
    simp only [← hkdef, ← hadef, ← hab, ← hcdef, ← hcd, triangleTerm]
    ring
  · intro x
    rw [heq, signedCount_apply hπ, hk.1, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12, (hR _).2]
    simp only [← hkdef, ← hadef, ← hab, ← hcdef, ← hcd, triangleTerm]
    ring

include h0 hf h12 in
/-- Both pairs `b, c` and `d, a` are glued: both new triangles are folded along their loop. -/
theorem signedCount_flipSide_of_double_after
    (hbc : side f₁ (k₁ + 2) = side f₂ (k₂ + 1)) (hda : side f₂ (k₂ + 2) = side f₁ (k₁ + 1)) :
    signedCount (flipSide side f₁ k₁ f₂ k₂) =
      Cluster.matrixMutation id (signedCount side) (side f₁ k₁) := by
  obtain ⟨ha, hb, -, -⟩ := square_ne_diag h0 hf h12
  obtain ⟨hkk, hkk'⟩ := enclosingEdges_diag h0 hf h12
  have h0' := flipSide_label_le_two (k₁ := k₁) (k₂ := k₂) h0 hf
  have hbl : ∀ g m, side g m = side f₁ (k₁ + 2) → g = f₁ ∨ g = f₂ := fun g m hgm =>
    (eq_or_eq_of_label_eq h0 (p := (g, m)) (q := (f₁, k₁ + 2)) (r := (f₂, k₂ + 1))
      (fun e => hf (congrArg Prod.fst e)) hbc hgm).imp (congrArg Prod.fst) (congrArg Prod.fst)
  have hal : ∀ g m, side g m = side f₁ (k₁ + 1) → g = f₁ ∨ g = f₂ := fun g m hgm =>
    (eq_or_eq_of_label_eq h0 (p := (g, m)) (q := (f₂, k₂ + 2)) (r := (f₁, k₁ + 1))
      (fun e => hf (congrArg Prod.fst e).symm) hda (hgm.trans hda.symm)).elim
      (fun e => Or.inr (congrArg Prod.fst e)) (fun e => Or.inl (congrArg Prod.fst e))
  have hab : side f₁ (k₁ + 1) ≠ side f₁ (k₁ + 2) := fun e => by
    rcases eq_or_eq_of_label_eq h0 (p := (f₁, k₁ + 1)) (q := (f₁, k₁ + 2)) (r := (f₂, k₂ + 1))
      (fun e => hf (congrArg Prod.fst e)) hbc e with e' | e'
    · exact fin_three_add_two_ne_add_one k₁ (congrArg Prod.snd e').symm
    · exact hf (congrArg Prod.fst e')
  have hR := outerTerm_eq_zero (diag_mem_square h0 hf h12)
  have hRa := outerTerm_eq_zero (f₁ := f₁) (f₂ := f₂) hal
  have hRb := outerTerm_eq_zero (f₁ := f₁) (f₂ := f₂) hbl
  choose π hπ using exists_enclosingEdges_eq h0
  choose π' hπ' using exists_enclosingEdges_eq h0'
  set k := side f₁ k₁ with hkdef
  set a := side f₁ (k₁ + 1) with hadef
  set b := side f₁ (k₁ + 2) with hbdef
  have hk : π k = k ∧ π' k = k := by
    constructor
    · simpa [hπ] using hkk
    · simpa [hπ'] using hkk'
  have hA := flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf
  have hB := flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf
  have hC := flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf
  have hD := flipSide_snd_add_one side f₁ k₁ f₂ k₂ hf
  have hK := flipSide_fst side f₁ k₁ f₂ k₂ hf
  have hK' := flipSide_snd side f₁ k₁ f₂ k₂ hf
  have hπb : π b = b ∧ π' b = k := by
    constructor
    · have := enclosingEdges_of_label_ne h0 (f := f₁) (k := k₁ + 2)
        (by rw [fin_three_add_two_add_one]; exact Ne.symm hb)
        (by rw [show k₁ + 2 + 2 = k₁ + 1 by grind]; exact hab)
      simpa [hπ] using this
    · have := enclosingEdges_of_label_eq h0' (f := f₁) (k := k₁ + 1)
        (by rw [fin_three_add_one_add_one, hB, hC, ← hbdef]; exact hbc)
      rw [show k₁ + 1 + 2 = k₁ by grind, hB, hK] at this
      simpa [hπ'] using this
  have hπa : π a = a ∧ π' a = k := by
    constructor
    · have := enclosingEdges_of_label_ne h0 (f := f₁) (k := k₁ + 1)
        (by rw [fin_three_add_one_add_one]; exact Ne.symm hab)
        (by rw [show k₁ + 1 + 2 = k₁ by grind]; exact Ne.symm ha)
      simpa [hπ] using this
    · have := enclosingEdges_of_label_eq h0' (f := f₂) (k := k₂ + 1)
        (by rw [fin_three_add_one_add_one, hD, hA, ← hadef]; exact hda)
      rw [show k₂ + 1 + 2 = k₂ by grind, hD, hK', ← h12, hda] at this
      simpa [hπ'] using this
  have key : ∀ x, (π' x = k ∧ (π x = k ∨ π x = a ∨ π x = b)) ∨
      (π' x = π x ∧ π x ≠ k ∧ π x ≠ a ∧ π x ≠ b) := by
    intro x
    by_cases hxk : x = k
    · exact Or.inl (by simp [hxk, hk])
    by_cases hxa : x = a
    · exact Or.inl (by simp [hxa, hπa])
    by_cases hxb : x = b
    · exact Or.inl (by simp [hxb, hπb])
    right
    have n3 : x ≠ side f₂ (k₂ + 1) := hbc ▸ hxb
    have n4 : x ≠ side f₂ (k₂ + 2) := fun e => hxa (e.trans hda)
    have n5 : x ≠ side f₂ k₂ := h12 ▸ hxk
    refine ⟨?_, label_ne_of_outside (hπ x) hxk hxa hxb n5 n3 n4
      (diag_mem_square h0 hf h12) hxk, label_ne_of_outside (hπ x) hxk hxa hxb n5 n3 n4 hal hxa,
      label_ne_of_outside (hπ x) hxk hxa hxb n5 n3 n4 hbl hxb⟩
    simpa [hπ, hπ'] using enclosingEdges_flipSide_of_ne hxk hxa hxb n5 n3 n4
  have heq : ∀ x y, signedCount (flipSide side f₁ k₁ f₂ k₂) x y = signedCount side x y := by
    intro x y
    rw [signedCount_apply hπ, signedCount_apply hπ',
      skewAdjacency_flipSide_eq_outer_add hf, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12]
    simp only [← hkdef, ← hadef, ← hbdef, ← hbc, hda]
    rcases key x with ⟨p, q | q | q⟩ | ⟨p, q⟩ <;> rcases key y with ⟨p', q' | q' | q'⟩ | ⟨p', q'⟩ <;>
      simp only [p, p', q, q', hR, hRa, hRb, triangleTerm] <;> ring
  refine eq_matrixMutation_of_column (fun _ => 0) (fun _ => 0)
    signedCount_apply_eq_neg signedCount_apply_eq_neg (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => mul_zero 0) ?_ ?_ fun x y _ _ => by simp [heq]
  · intro x
    rw [signedCount_apply hπ, hk.1, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12, (hR _).2]
    simp only [← hkdef, ← hadef, ← hbdef, ← hbc, hda, triangleTerm]
    ring
  · intro x
    rw [heq, signedCount_apply hπ, hk.1, skewAdjacency_eq_outer_add hf k₁ k₂, ← h12, (hR _).2]
    simp only [← hkdef, ← hadef, ← hbdef, ← hbc, hda, triangleTerm]
    ring

include h0 hf h12 in
/-- **Diagonal exchanges are mutations** of the signed count: folded triangles and punctures are
allowed. -/
theorem signedCount_flipSide :
    signedCount (flipSide side f₁ k₁ f₂ k₂) =
      Cluster.matrixMutation id (signedCount side) (side f₁ k₁) := by
  by_cases hab : side f₁ (k₁ + 1) = side f₁ (k₁ + 2)
  · by_cases hcd : side f₂ (k₂ + 1) = side f₂ (k₂ + 2)
    · exact signedCount_flipSide_of_double_before h0 hf h12 hab hcd
    · exact signedCount_flipSide_of_folded_before h0 hf h12 hab hcd
  by_cases hcd : side f₂ (k₂ + 1) = side f₂ (k₂ + 2)
  · rw [flipSide_comm, h12]
    exact signedCount_flipSide_of_folded_before h0 hf.symm h12.symm hcd hab
  by_cases hbc : side f₁ (k₁ + 2) = side f₂ (k₂ + 1)
  · by_cases hda : side f₂ (k₂ + 2) = side f₁ (k₁ + 1)
    · exact signedCount_flipSide_of_double_after h0 hf h12 hbc hda
    · exact signedCount_flipSide_of_folded_after h0 hf h12 hbc hda
  by_cases hda : side f₂ (k₂ + 2) = side f₁ (k₁ + 1)
  · rw [flipSide_comm, h12]
    exact signedCount_flipSide_of_folded_after h0 hf.symm h12.symm hda hbc
  exact signedCount_flipSide_of_generic h0 hf h12 hab hcd hbc hda

end Exchange

namespace IdealTriangulation

variable [Fintype F] {S : Type*} [TopologicalSpace S]

/-- The signed adjacency matrix of an ideal triangulation is the signed count of its labelling
on the arcs. -/
theorem signedAdjacency_eq_signedCount (T : IdealTriangulation S F E)
    (i j : {e : E // ¬ T.IsBoundaryEdge e}) : T.signedAdjacency i j = signedCount T.side i j :=
  rfl

end IdealTriangulation

end Surface
