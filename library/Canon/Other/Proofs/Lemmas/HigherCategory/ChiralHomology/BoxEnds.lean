import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.GradedPoset
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Topology.ContinuousMap.Ordered

/-!
# The poset of ends of interior boxes

For an index over the index of a family of grids and a simplex over its parameters, the ends of
interior boxes are ordered by inclusion of boxes. They can be spliced and joined at each rank of
edges, and so can those which contain given boxes. So each such poset has a weakly contractible
nerve as soon as it is not empty.

## Main results

* `Canon.Bordism.BoxEnds.isWeakEquivalence_terminalFrom_nerve`
-/

open CategoryTheory Limits Set OrderDual

namespace Canon.Bordism

variable {n : ℕ} {k : MultiSimplex n} {a : SimplexCategory}

/-- Pairs of continuous ends for the edges of an index over `k`, ordered by inclusion. -/
abbrev BoxEnds (θ : Over k) (A : Over a) : Type :=
  (Σ i, Fin (θ.left i).len) →
    C(TopologicalSimplex A.left.len, ℝ)ᵒᵈ × C(TopologicalSimplex A.left.len, ℝ)

namespace BoxEnds

variable {I : IntervalGrid (fun i ↦ (k i).len) a.len} {θ : Over k} {A A' A'' : Over a}

/-- The left end at an edge. -/
abbrev left (z : BoxEnds θ A) (i : Fin n) (e : Fin (θ.left i).len) :
    C(TopologicalSimplex A.left.len, ℝ) :=
  ofDual (z ⟨i, e⟩).1

/-- The right end at an edge. -/
abbrev right (z : BoxEnds θ A) (i : Fin n) (e : Fin (θ.left i).len) :
    C(TopologicalSimplex A.left.len, ℝ) :=
  (z ⟨i, e⟩).2

/-- The ends are those of interior boxes in the grid. -/
structure IsBoxes (I : IntervalGrid (fun i ↦ (k i).len) a.len) (z : BoxEnds θ A) : Prop where
  left_lt_right : ∀ i e s, z.left i e s < z.right i e s
  left_mem : ∀ i e s, z.left i e s ∈
    Ioo ((I i).lo ((θ.hom i).toOrderHom e.castSucc) (TopologicalSimplex.map A.hom s))
      ((I i).hi ((θ.hom i).toOrderHom e.castSucc) (TopologicalSimplex.map A.hom s))
  right_mem : ∀ i e s, z.right i e s ∈
    Ioo ((I i).lo ((θ.hom i).toOrderHom e.succ) (TopologicalSimplex.map A.hom s))
      ((I i).hi ((θ.hom i).toOrderHom e.succ) (TopologicalSimplex.map A.hom s))
  ordered : ∀ i e e', e < e' → ∀ s, z.right i e s < z.left i e' s

/-- Pullback of ends along a map of simplices over `Δ^a`. -/
noncomputable def pull (g : A ⟶ A') : BoxEnds θ A' →o BoxEnds θ A where
  toFun z j := (toDual ((ofDual (z j).1).comp (TopologicalSimplex.map g.left)),
    (z j).2.comp (TopologicalSimplex.map g.left))
  monotone' _ _ h j := ⟨fun _ ↦ (h j).1 _, fun _ ↦ (h j).2 _⟩

@[simp]
theorem left_pull (g : A ⟶ A') (z : BoxEnds θ A') (i : Fin n) (e : Fin (θ.left i).len)
    (s : TopologicalSimplex A.left.len) :
    (pull g z).left i e s = z.left i e (TopologicalSimplex.map g.left s) :=
  rfl

@[simp]
theorem right_pull (g : A ⟶ A') (z : BoxEnds θ A') (i : Fin n) (e : Fin (θ.left i).len)
    (s : TopologicalSimplex A.left.len) :
    (pull g z).right i e s = z.right i e (TopologicalSimplex.map g.left s) :=
  rfl

theorem ext {x y : BoxEnds θ A} (h₁ : ∀ i e s, x.left i e s = y.left i e s)
    (h₂ : ∀ i e s, x.right i e s = y.right i e s) : x = y :=
  funext fun ⟨i, e⟩ ↦ Prod.ext
    (congrArg toDual (ContinuousMap.ext (h₁ i e)) : toDual (x.left i e) = toDual (y.left i e))
    (ContinuousMap.ext (h₂ i e))

theorem pull_id (z : BoxEnds θ A) : pull (𝟙 A) z = z :=
  ext (fun i e s ↦ by simp) fun i e s ↦ by simp

theorem pull_comp (g : A ⟶ A') (g' : A' ⟶ A'') (z : BoxEnds θ A'') :
    pull (g ≫ g') z = pull g (pull g' z) :=
  ext (fun i e s ↦ by simp) fun i e s ↦ by simp

theorem IsBoxes.pull (g : A ⟶ A') {z : BoxEnds θ A'} (hz : z.IsBoxes I) :
    (BoxEnds.pull g z).IsBoxes I where
  left_lt_right i e s := hz.left_lt_right i e _
  left_mem i e s := by
    rw [← Over.w g, TopologicalSimplex.map_comp]
    exact hz.left_mem i e _
  right_mem i e s := by
    rw [← Over.w g, TopologicalSimplex.map_comp]
    exact hz.right_mem i e _
  ordered i e e' h s := hz.ordered i e e' h _

/-- The ends of the first tuple under the rank `t` and of the second from there on. -/
def splice (t : ℕ) (x y : BoxEnds θ A) : BoxEnds θ A := fun j ↦
  if j.2.val < t then x j else y j

/-- The ends of the first tuple under the rank `t`, the hulls at `t`, and the boxes with both
ends moved to the right above. -/
def join (t : ℕ) (x y : BoxEnds θ A) : BoxEnds θ A := fun j ↦
  if j.2.val < t then x j else if j.2.val = t then x j ⊔ y j
  else (toDual (ofDual (x j).1 ⊔ ofDual (y j).1), (x j).2 ⊔ (y j).2)

theorem splice_of_lt {t : ℕ} (x y : BoxEnds θ A) {i : Fin n} {e : Fin (θ.left i).len}
    (h : e.val < t) :
    (splice t x y).left i e = x.left i e ∧ (splice t x y).right i e = x.right i e := by
  simp [left, right, splice, h]

theorem splice_of_le {t : ℕ} (x y : BoxEnds θ A) {i : Fin n} {e : Fin (θ.left i).len}
    (h : t ≤ e.val) :
    (splice t x y).left i e = y.left i e ∧ (splice t x y).right i e = y.right i e := by
  simp [left, right, splice, not_lt.2 h]

theorem join_of_lt {t : ℕ} (x y : BoxEnds θ A) {i : Fin n} {e : Fin (θ.left i).len}
    (h : e.val < t) : (join t x y).left i e = x.left i e ∧ (join t x y).right i e =
    x.right i e := by
  simp [left, right, join, h]

theorem join_of_eq {t : ℕ} (x y : BoxEnds θ A) {i : Fin n} {e : Fin (θ.left i).len}
    (h : e.val = t) : (join t x y).left i e = x.left i e ⊓ y.left i e ∧
      (join t x y).right i e = x.right i e ⊔ y.right i e := by
  simp [left, right, join, h]

theorem join_of_gt {t : ℕ} (x y : BoxEnds θ A) {i : Fin n} {e : Fin (θ.left i).len}
    (h : t < e.val) : (join t x y).left i e = x.left i e ⊔ y.left i e ∧
      (join t x y).right i e = x.right i e ⊔ y.right i e := by
  simp [left, right, join, not_lt.2 h.le, h.ne']

theorem IsBoxes.splice {t : ℕ} {x y : BoxEnds θ A} (hx : x.IsBoxes I) (hy : y.IsBoxes I)
    (h : ∀ j, j.2.val < t → x j ≤ y j) : (BoxEnds.splice t x y).IsBoxes I := by
  refine ⟨fun i e s ↦ ?_, fun i e s ↦ ?_, fun i e s ↦ ?_, fun i e e' he s ↦ ?_⟩
  rotate_left 3
  · rcases lt_or_ge e'.val t with h' | h'
    · rw [(splice_of_lt x y (lt_trans (Fin.lt_def.1 he) h')).2, (splice_of_lt x y h').1]
      exact hx.ordered i e e' he s
    · rw [(splice_of_le x y h').1]
      rcases lt_or_ge e.val t with h'' | h''
      · rw [(splice_of_lt x y h'').2]
        exact lt_of_le_of_lt ((h ⟨i, e⟩ h'').2 s) (hy.ordered i e e' he s)
      · rw [(splice_of_le x y h'').2]
        exact hy.ordered i e e' he s
  all_goals rcases lt_or_ge e.val t with h' | h'
  all_goals first
    | (obtain ⟨h₁, h₂⟩ := splice_of_lt x y h'; simp only [h₁, h₂]
       first | exact hx.left_lt_right i e s | exact hx.left_mem i e s | exact hx.right_mem i e s)
    | (obtain ⟨h₁, h₂⟩ := splice_of_le x y h'; simp only [h₁, h₂]
       first | exact hy.left_lt_right i e s | exact hy.left_mem i e s | exact hy.right_mem i e s)

theorem IsBoxes.join {t : ℕ} {x y : BoxEnds θ A} (hx : x.IsBoxes I) (hy : y.IsBoxes I)
    (h : ∀ j, j.2.val < t → x j = y j) : (BoxEnds.join t x y).IsBoxes I := by
  refine ⟨fun i e s ↦ ?_, fun i e s ↦ ?_, fun i e s ↦ ?_, fun i e e' he s ↦ ?_⟩
  · rcases lt_trichotomy e.val t with h' | h' | h'
    · simpa [(join_of_lt x y h').1, (join_of_lt x y h').2] using hx.left_lt_right i e s
    · simp only [(join_of_eq x y h').1, (join_of_eq x y h').2, ContinuousMap.inf_apply,
        ContinuousMap.sup_apply]
      exact lt_of_le_of_lt inf_le_left ((hx.left_lt_right i e s).trans_le le_sup_left)
    · simp only [(join_of_gt x y h').1, (join_of_gt x y h').2, ContinuousMap.sup_apply]
      exact max_lt_max (hx.left_lt_right i e s) (hy.left_lt_right i e s)
  · obtain ⟨hx₁, hx₂⟩ := hx.left_mem i e s
    obtain ⟨hy₁, hy₂⟩ := hy.left_mem i e s
    rcases lt_trichotomy e.val t with h' | h' | h'
    · rw [(join_of_lt x y h').1]
      exact ⟨hx₁, hx₂⟩
    · rw [(join_of_eq x y h').1]
      exact ⟨lt_min hx₁ hy₁, min_lt_iff.2 (Or.inl hx₂)⟩
    · rw [(join_of_gt x y h').1]
      exact ⟨lt_max_iff.2 (Or.inl hx₁), max_lt hx₂ hy₂⟩
  · obtain ⟨hx₁, hx₂⟩ := hx.right_mem i e s
    obtain ⟨hy₁, hy₂⟩ := hy.right_mem i e s
    rcases lt_trichotomy e.val t with h' | h' | h'
    · rw [(join_of_lt x y h').2]
      exact ⟨hx₁, hx₂⟩
    · rw [(join_of_eq x y h').2]
      exact ⟨lt_max_iff.2 (Or.inl hx₁), max_lt hx₂ hy₂⟩
    · rw [(join_of_gt x y h').2]
      exact ⟨lt_max_iff.2 (Or.inl hx₁), max_lt hx₂ hy₂⟩
  · have hxy : e.val < t → x.right i e = y.right i e := fun h' ↦ congrArg Prod.snd (h ⟨i, e⟩ h')
    have he' : e.val < e'.val := he
    rcases lt_trichotomy e'.val t with h' | h' | h'
    · rw [(join_of_lt x y (he'.trans h')).2, (join_of_lt x y h').1]
      exact hx.ordered i e e' he s
    · rw [(join_of_lt x y (h' ▸ he')).2, (join_of_eq x y h').1]
      exact lt_min (hx.ordered i e e' he s) (hxy (h' ▸ he') ▸ hy.ordered i e e' he s)
    · rw [(join_of_gt x y h').1]
      rcases lt_trichotomy e.val t with h'' | h'' | h''
      · rw [(join_of_lt x y h'').2]
        exact lt_max_iff.2 (Or.inl (hx.ordered i e e' he s))
      · rw [(join_of_eq x y h'').2]
        exact max_lt_max (hx.ordered i e e' he s) (hy.ordered i e e' he s)
      · rw [(join_of_gt x y h'').2]
        exact max_lt_max (hx.ordered i e e' he s) (hy.ordered i e e' he s)

section

variable {T : Type} [TopologicalSpace T] {j : MultiSimplex n}

/-- The boxes with these ends contain, along a map of parameters and of indices, boxes with the
given ends. -/
def Contains (z : BoxEnds θ A) (f : C(T, TopologicalSimplex A.left.len)) (ψ : θ.left ⟶ j)
    (L R : ∀ i, Fin (j i).len → C(T, ℝ)) : Prop :=
  ∀ i e γ, SegalGamma.Covers (ψ i) γ e → ∀ s, z.left i γ (f s) ≤ L i e s ∧
    R i e s ≤ z.right i γ (f s)

variable {f : C(T, TopologicalSimplex A.left.len)} {ψ : θ.left ⟶ j}
  {L R : ∀ i, Fin (j i).len → C(T, ℝ)}
  {t : ℕ} {x y : BoxEnds θ A}

theorem Contains.splice (hx : x.Contains f ψ L R) (hy : y.Contains f ψ L R) :
    (BoxEnds.splice t x y).Contains f ψ L R := fun i e γ h s ↦ by
  rcases lt_or_ge γ.val t with h' | h'
  · rw [(splice_of_lt x y h').1, (splice_of_lt x y h').2]
    exact hx i e γ h s
  · rw [(splice_of_le x y h').1, (splice_of_le x y h').2]
    exact hy i e γ h s

theorem Contains.join (hx : x.Contains f ψ L R) (hy : y.Contains f ψ L R) :
    (BoxEnds.join t x y).Contains f ψ L R := fun i e γ h s ↦ by
  obtain ⟨hx₁, hx₂⟩ := hx i e γ h s
  obtain ⟨hy₁, hy₂⟩ := hy i e γ h s
  rcases lt_trichotomy γ.val t with h' | h' | h'
  · rw [(join_of_lt x y h').1, (join_of_lt x y h').2]
    exact ⟨hx₁, hx₂⟩
  · rw [(join_of_eq x y h').1, (join_of_eq x y h').2]
    exact ⟨min_le_of_left_le hx₁, le_max_of_le_left hx₂⟩
  · rw [(join_of_gt x y h').1, (join_of_gt x y h').2]
    exact ⟨max_le hx₁ hy₁, le_max_of_le_left hx₂⟩

end

/-- A non-empty class of ends of interior boxes which is closed under splicing and joining has a
weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve {P : Set (BoxEnds θ A)} (hP : P.Nonempty)
    (hbox : ∀ z ∈ P, z.IsBoxes I)
    (hsplice : ∀ t, ∀ x ∈ P, ∀ y ∈ P, (BoxEnds.splice t x y).IsBoxes I → splice t x y ∈ P)
    (hjoin : ∀ t, ∀ x ∈ P, ∀ y ∈ P, (BoxEnds.join t x y).IsBoxes I → join t x y ∈ P) :
    IsWeakEquivalence (terminal.from (nerve P)) := by
  refine isWeakEquivalence_terminalFrom_nerve_of_splice_of_sup (fun j ↦ j.2.val)
    (N := ∑ i, (θ.left i).len) (fun j ↦ j.2.isLt.trans_le
      (Finset.single_le_sum (f := fun i ↦ (θ.left i).len) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ _))) hP ?_ ?_
  · intro t x hx y hy h
    exact ⟨_, hsplice t x hx y hy ((hbox x hx).splice (hbox y hy) h),
      fun j hj ↦ if_pos hj, fun j hj ↦ if_neg (not_lt.2 hj)⟩
  · intro t x hx y hy h
    exact ⟨_, hjoin t x hx y hy ((hbox x hx).join (hbox y hy) h),
      fun j hj ↦ if_pos hj, fun j hj ↦ (if_neg (not_lt.2 hj.ge)).trans (if_pos hj)⟩

end BoxEnds

end Canon.Bordism
