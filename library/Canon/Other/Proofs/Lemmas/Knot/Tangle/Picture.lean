import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Families.RationalTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity

/-!
# Pictures of tangle codes in space

A picture of a tangle code in a set of space puts the branches at each crossing and the ends at
points of the set and draws each edge by a path between them that passes over no other crossing,
leaving a crossing in the direction given to the slot. Pictures may be put side by side, lengthened
at their ends, renumbered and glued where two ends are at one point, and so follow the operations
that build rational tangles and their closures.

## Main definitions

* `Canon.UnorientedVirtualTangleDiagram.Picture`

## Main results

* `Canon.UnorientedVirtualTangleDiagram.Picture.juxtapose`
* `Canon.UnorientedVirtualTangleDiagram.Picture.joinLast`
* `Canon.UnorientedVirtualTangleDiagram.Picture.extend`
-/

noncomputable section

open Set Sum

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Two paths run one after the other, each at double speed. -/
def joinPath {X : Type*} (γ δ : ℝ → X) (t : ℝ) : X :=
  if t ≤ 1 / 2 then γ (2 * t) else δ (2 * t - 1)

section JoinPath

variable {X : Type*} {γ δ : ℝ → X}

lemma joinPath_zero : joinPath γ δ 0 = γ 0 := by simp [joinPath]

lemma joinPath_left {t : ℝ} (ht : t ≤ 1) : joinPath γ δ (t / 2) = γ t := by
  rw [joinPath, if_pos (by linarith), mul_div_cancel₀ t two_ne_zero]

lemma joinPath_right (h : γ 1 = δ 0) {t : ℝ} (ht : 0 ≤ t) :
    joinPath γ δ ((1 + t) / 2) = δ t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [joinPath, h]
  · rw [joinPath, if_neg (by linarith)]
    congr 1
    ring

/-- Every value of the concatenation is a value of one of the two paths. -/
lemma joinPath_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    joinPath γ δ t ∈ γ '' Icc 0 1 ∪ δ '' Icc 0 1 := by
  unfold joinPath
  split_ifs with h
  · exact .inl ⟨_, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
  · exact .inr ⟨_, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

/-- The concatenation misses a set that the insides and the middle miss. -/
lemma joinPath_notMem {B : Set X} (hγ : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ B) (h1 : γ 1 ∉ B)
    (hδ : ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∉ B) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    joinPath γ δ t ∉ B := by
  unfold joinPath
  split_ifs with h
  · rcases h.eq_or_lt with h | h
    · rwa [h, mul_one_div_cancel two_ne_zero]
    · exact hγ _ ⟨by linarith [ht.1], by linarith⟩
  · exact hδ _ ⟨by linarith, by linarith [ht.2]⟩

/-- The concatenation of the reversed paths is the reverse of the concatenation. -/
lemma joinPath_reverse {γ' δ' : ℝ → X} (h : γ 1 = δ 0)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ' s = δ (1 - s)) (hδ : ∀ s ∈ Icc (0 : ℝ) 1, δ' s = γ (1 - s))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : joinPath γ' δ' t = joinPath γ δ (1 - t) := by
  unfold joinPath
  rcases lt_trichotomy t (1 / 2) with h' | rfl | h'
  · rw [if_pos h'.le, if_neg (by linarith), hγ _ ⟨by linarith [ht.1], by linarith⟩]
    congr 1
    ring
  · rw [if_pos le_rfl, if_pos (by norm_num), hγ _ ⟨by norm_num, by norm_num⟩]
    norm_num [h]
  · rw [if_neg (by linarith), if_pos (by linarith), hδ _ ⟨by linarith, by linarith [ht.2]⟩]
    congr 1
    ring

variable [TopologicalSpace X]

lemma continuousOn_joinPath (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (h : γ 1 = δ 0) : ContinuousOn (joinPath γ δ) (Icc 0 1) := by
  rw [← Icc_union_Icc_eq_Icc (b := 1 / 2) (by norm_num) (by norm_num)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine (hγ.comp (f := fun t : ℝ => 2 * t) (by fun_prop) fun t ht => ?_).congr
      fun t ht => if_pos ht.2
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine (hδ.comp (f := fun t : ℝ => 2 * t - 1) (by fun_prop) fun t ht => ?_).congr
      fun t ht => ?_
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rcases ht.1.eq_or_lt with rfl | h'
      · norm_num [joinPath, h]
      · exact if_neg (by linarith)

end JoinPath

namespace UnorientedVirtualTangleDiagram

variable {b b' : ℕ}

lemma juxtaposeEquiv_symm_castAdd {n m : ℕ} (c : Fin n) (s : Fin 4) :
    (juxtaposeEquiv n m b b').symm (.inl (Fin.castAdd m c, s)) = .inl (.inl (c, s)) := by
  rw [Equiv.symm_apply_eq]
  simp [juxtaposeEquiv]

lemma juxtaposeEquiv_symm_natAdd {n m : ℕ} (c : Fin m) (s : Fin 4) :
    (juxtaposeEquiv n m b b').symm (.inl (Fin.natAdd n c, s)) = .inr (.inl (c, s)) := by
  rw [Equiv.symm_apply_eq]
  simp [juxtaposeEquiv]

lemma juxtaposeEquiv_symm_end_castAdd {n m : ℕ} (i : Fin b) :
    (juxtaposeEquiv n m b b').symm (.inr (Fin.castAdd b' i)) = .inl (.inr i) := by
  rw [Equiv.symm_apply_eq]
  simp [juxtaposeEquiv]

lemma juxtaposeEquiv_symm_end_natAdd {n m : ℕ} (i : Fin b') :
    (juxtaposeEquiv n m b b').symm (.inr (Fin.natAdd b i)) = .inr (.inr i) := by
  rw [Equiv.symm_apply_eq]
  simp [juxtaposeEquiv]

/-- A picture of a code in the set `A` of space, `dbl` being the set of its points with two
branches over one point of the plane. The branch points of the slots `0, 2` and `1, 3` of a
crossing lie over one point of the plane, the first lower; the directions of the slots turn
anticlockwise; each edge is a path in `A`, with no point of `dbl` inside it, that leaves a
crossing in the direction of its slot. -/
structure Picture (T : UnorientedVirtualTangleDiagram b) (A dbl : Set E) where
  /-- The point of each slot and end. -/
  pos : T.Place → E
  /-- The direction of each slot. -/
  vel : Fin T.numCrossings × Fin 4 → E
  /-- The path along the edge from each slot and end. -/
  arc : T.Place → ℝ → E
  pos_add_two : ∀ c s, pos (.inl (c, s + 2)) = pos (.inl (c, s))
  shadow_eq : ∀ c, (pos (.inl (c, 1)) 0, pos (.inl (c, 1)) 1) =
    (pos (.inl (c, 0)) 0, pos (.inl (c, 0)) 1)
  height_lt : ∀ c, pos (.inl (c, 0)) 2 < pos (.inl (c, 1)) 2
  cross_pos : ∀ c s, 0 < Link.planeCross (vel (c, s) 0, vel (c, s) 1)
    (vel (c, s + 1) 0, vel (c, s + 1) 1)
  pos_inj : ∀ x y, pos (.inl x) = pos (.inl y) → x.1 = y.1
  pos_mem : ∀ x, pos (.inl x) ∈ dbl
  end_notMem : ∀ i, pos (.inr i) ∉ dbl
  arc_edge : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, arc (T.edge x) t = arc x (1 - t)
  arc_zero : ∀ x, arc x 0 = pos x
  continuousOn_arc : ∀ x, ContinuousOn (arc x) (Icc 0 1)
  arc_notMem : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, arc x t ∉ dbl
  germ : ∀ y, ∃ r : ℝ, 0 < r ∧ HasDerivWithinAt (arc (.inl y)) (r • vel y) (Ici 0) 0
  cover : ∀ q, q ∈ A ↔ ∃ x, ∃ t ∈ Icc (0 : ℝ) 1, arc x t = q

namespace Picture

variable {T : UnorientedVirtualTangleDiagram b} {A A' dbl : Set E} (P : T.Picture A dbl)

lemma arc_one (x : T.Place) : P.arc x 1 = P.pos (T.edge x) := by
  have h := P.arc_edge x 0 (by simp)
  rw [P.arc_zero, sub_zero] at h
  exact h.symm

lemma arc_mem {x : T.Place} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : P.arc x t ∈ A :=
  (P.cover _).2 ⟨x, t, ht, rfl⟩

lemma pos_mem_carrier (x : T.Place) : P.pos x ∈ A := by
  rw [← P.arc_zero]
  exact P.arc_mem (by simp)

/-- A point with a second branch is the point of a slot. -/
lemma exists_pos_of_mem {q : E} (hA : q ∈ A) (hd : q ∈ dbl) : ∃ y, P.pos (.inl y) = q := by
  obtain ⟨x, t, ht, rfl⟩ := (P.cover q).1 hA
  have key : ∀ z, P.pos z = P.arc x t → ∃ y, P.pos (.inl y) = P.arc x t := fun z hz => by
    rcases z with y | i
    exacts [⟨y, hz⟩, absurd (hz.symm ▸ hd) (P.end_notMem i)]
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact key x (P.arc_zero x).symm
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact key _ (P.arc_one x).symm
  · exact absurd hd (P.arc_notMem x t ⟨h0, h1⟩)

/-- A picture in a set is one in an equal set. -/
def congrSet (h : A = A') : T.Picture A' dbl where
  __ := P
  cover := h ▸ P.cover

/-- Renumbering the ends renumbers a picture. -/
def renumber (e : Fin b ≃ Fin b') : (T.renumberEnds e).Picture A dbl where
  pos x := P.pos ((Equiv.sumCongr (Equiv.refl _) e).symm x)
  vel := P.vel
  arc x := P.arc ((Equiv.sumCongr (Equiv.refl _) e).symm x)
  pos_add_two := P.pos_add_two
  shadow_eq := P.shadow_eq
  height_lt := P.height_lt
  cross_pos := P.cross_pos
  pos_inj := P.pos_inj
  pos_mem := P.pos_mem
  end_notMem _ := P.end_notMem _
  arc_edge x t ht := by
    obtain ⟨y, rfl⟩ := (Equiv.sumCongr (Equiv.refl _) e).surjective x
    show P.arc ((Equiv.sumCongr _ e).symm (Equiv.permCongr (Equiv.sumCongr _ e) T.edge _)) t = _
    erw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact P.arc_edge y t ht
  arc_zero _ := P.arc_zero _
  continuousOn_arc _ := P.continuousOn_arc _
  arc_notMem _ := P.arc_notMem _
  germ := P.germ
  cover q := (P.cover q).trans
    ⟨fun ⟨x, h⟩ => ⟨Equiv.sumCongr (Equiv.refl _) e x, by erw [Equiv.symm_apply_apply]; exact h⟩,
      fun ⟨x, h⟩ => ⟨_, h⟩⟩

@[simp] lemma renumber_pos_inr (e : Fin b ≃ Fin b') (i : Fin b') :
    (P.renumber e).pos (.inr i) = P.pos (.inr (e.symm i)) := rfl

section Juxtapose

variable {S : UnorientedVirtualTangleDiagram b'} (Q : S.Picture A' dbl)

/-- Pictures in sets without a common crossing make a picture of the juxtaposition. -/
def juxtapose (h : ∀ x y, P.pos (.inl x) ≠ Q.pos (.inl y)) :
    (T.juxtapose S).Picture (A ∪ A') dbl where
  pos x := Sum.elim P.pos Q.pos ((juxtaposeEquiv _ _ b b').symm x)
  vel x := Fin.addCases (fun c => P.vel (c, x.2)) (fun c => Q.vel (c, x.2)) x.1
  arc x := Sum.elim P.arc Q.arc ((juxtaposeEquiv _ _ b b').symm x)
  pos_add_two c s := by
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
    · erw [juxtaposeEquiv_symm_castAdd, juxtaposeEquiv_symm_castAdd]
      exact P.pos_add_two c s
    · erw [juxtaposeEquiv_symm_natAdd, juxtaposeEquiv_symm_natAdd]
      exact Q.pos_add_two c s
  shadow_eq c := by
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
    · erw [juxtaposeEquiv_symm_castAdd, juxtaposeEquiv_symm_castAdd]
      exact P.shadow_eq c
    · erw [juxtaposeEquiv_symm_natAdd, juxtaposeEquiv_symm_natAdd]
      exact Q.shadow_eq c
  height_lt c := by
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
    · erw [juxtaposeEquiv_symm_castAdd, juxtaposeEquiv_symm_castAdd]
      exact P.height_lt c
    · erw [juxtaposeEquiv_symm_natAdd, juxtaposeEquiv_symm_natAdd]
      exact Q.height_lt c
  cross_pos c s := by
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
    · erw [Fin.addCases_left, Fin.addCases_left]
      exact P.cross_pos c s
    · erw [Fin.addCases_right, Fin.addCases_right]
      exact Q.cross_pos c s
  pos_inj := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ hh
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c <;>
      obtain ⟨c' | c', rfl⟩ := finSumFinEquiv.surjective c'
    · erw [juxtaposeEquiv_symm_castAdd, juxtaposeEquiv_symm_castAdd] at hh
      exact congrArg finSumFinEquiv (congrArg Sum.inl (P.pos_inj _ _ hh))
    · erw [juxtaposeEquiv_symm_castAdd, juxtaposeEquiv_symm_natAdd] at hh
      exact absurd hh (h _ _)
    · erw [juxtaposeEquiv_symm_natAdd, juxtaposeEquiv_symm_castAdd] at hh
      exact absurd hh.symm (h _ _)
    · erw [juxtaposeEquiv_symm_natAdd, juxtaposeEquiv_symm_natAdd] at hh
      exact congrArg finSumFinEquiv (congrArg Sum.inr (Q.pos_inj _ _ hh))
  pos_mem := by
    rintro ⟨c, s⟩
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
    · erw [juxtaposeEquiv_symm_castAdd]
      exact P.pos_mem (c, s)
    · erw [juxtaposeEquiv_symm_natAdd]
      exact Q.pos_mem (c, s)
  end_notMem i := by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · erw [juxtaposeEquiv_symm_end_castAdd]
      exact P.end_notMem i
    · erw [juxtaposeEquiv_symm_end_natAdd]
      exact Q.end_notMem i
  arc_edge x t ht := by
    obtain ⟨y, rfl⟩ := (juxtaposeEquiv _ _ b b').surjective x
    show Sum.elim P.arc Q.arc ((juxtaposeEquiv _ _ b b').symm
      (Equiv.permCongr (juxtaposeEquiv _ _ b b') (Equiv.sumCongr T.edge S.edge) _)) t = _
    erw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases y
    exacts [P.arc_edge _ t ht, Q.arc_edge _ t ht]
  arc_zero x := by
    obtain ⟨y | y, rfl⟩ := (juxtaposeEquiv _ _ b b').surjective x <;>
      simp [P.arc_zero, Q.arc_zero]
  continuousOn_arc x := by
    obtain ⟨y | y, rfl⟩ := (juxtaposeEquiv _ _ b b').surjective x <;>
      simp [P.continuousOn_arc, Q.continuousOn_arc]
  arc_notMem x := by
    obtain ⟨y | y, rfl⟩ := (juxtaposeEquiv _ _ b b').surjective x <;>
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    exacts [P.arc_notMem y, Q.arc_notMem y]
  germ := by
    rintro ⟨c, s⟩
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
    · erw [juxtaposeEquiv_symm_castAdd, Fin.addCases_left]
      exact P.germ (c, s)
    · erw [juxtaposeEquiv_symm_natAdd, Fin.addCases_right]
      exact Q.germ (c, s)
  cover q := by
    rw [mem_union, P.cover, Q.cover]
    constructor
    · rintro (⟨x, h⟩ | ⟨x, h⟩)
      exacts [⟨juxtaposeEquiv _ _ b b' (.inl x), by simpa using h⟩,
        ⟨juxtaposeEquiv _ _ b b' (.inr x), by simpa using h⟩]
    · rintro ⟨x, h⟩
      obtain ⟨y | y, rfl⟩ := (juxtaposeEquiv _ _ b b').surjective x
      exacts [.inl ⟨y, by simpa using h⟩, .inr ⟨y, by simpa using h⟩]

lemma juxtapose_pos_castAdd (h : ∀ x y, P.pos (.inl x) ≠ Q.pos (.inl y)) (i : Fin b) :
    (P.juxtapose Q h).pos (.inr (Fin.castAdd b' i)) = P.pos (.inr i) := by
  show Sum.elim P.pos Q.pos _ = _
  erw [juxtaposeEquiv_symm_end_castAdd]
  rfl

lemma juxtapose_pos_natAdd (h : ∀ x y, P.pos (.inl x) ≠ Q.pos (.inl y)) (i : Fin b') :
    (P.juxtapose Q h).pos (.inr (Fin.natAdd b i)) = Q.pos (.inr i) := by
  show Sum.elim P.pos Q.pos _ = _
  erw [juxtaposeEquiv_symm_end_natAdd]
  rfl

end Juxtapose

section JoinLast

variable {D : UnorientedVirtualTangleDiagram (b + 2)} (R : D.Picture A dbl)

/-- The path along the edge that may run on through the join of the last two ends. -/
def joinArc (z : (Fin D.numCrossings × Fin 4) ⊕ Fin b) : ℝ → E :=
  let k := keepEnds D.numCrossings z
  if D.edge k = .inr ⟨b, by omega⟩ then joinPath (R.arc k) (R.arc (.inr ⟨b + 1, by omega⟩))
  else if D.edge k = .inr ⟨b + 1, by omega⟩ then
    joinPath (R.arc k) (R.arc (.inr ⟨b, by omega⟩))
  else R.arc k

lemma joinArc_edge (h : R.pos (.inr ⟨b, by omega⟩) = R.pos (.inr ⟨b + 1, by omega⟩))
    (z : (Fin D.numCrossings × Fin 4) ⊕ Fin b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    R.joinArc (dropEnds z (D.throughJoin z)) t = R.joinArc z (1 - t) := by
  have hspec := (D.throughJoin_spec z).1
  have hp := keepEnds_ne z (⟨b, by omega⟩ : Fin (b + 2)) le_rfl
  have hq := keepEnds_ne z (⟨b + 1, by omega⟩ : Fin (b + 2)) (by simp)
  generalize dropEnds z (D.throughJoin z) = z' at hspec ⊢
  unfold throughJoin at hspec
  simp only [joinArc, hspec]
  set k := keepEnds D.numCrossings z
  set p : D.Place := .inr ⟨b, by omega⟩ with hp'
  set q : D.Place := .inr ⟨b + 1, by omega⟩ with hq'
  have hpq : p ≠ q := by simp [hp', hq', Fin.ext_iff]
  by_cases h1 : D.edge k = p
  · have e : D.edge p = k := by rw [← h1, D.edge_edge]
    simp only [h1, if_true, D.edge_edge, hpq.symm, if_false]
    refine joinPath_reverse ?_ (fun s hs => ?_) (fun s hs => ?_) ht
    · rw [R.arc_one, h1, R.arc_zero, h]
    · exact R.arc_edge q s hs
    · rw [← h1]; exact R.arc_edge k s hs
  · by_cases h2 : D.edge k = q
    · simp only [h2, if_true, D.edge_edge, hpq.symm, if_false]
      refine joinPath_reverse ?_ (fun s hs => ?_) (fun s hs => ?_) ht
      · rw [R.arc_one, h2, R.arc_zero, h]
      · exact R.arc_edge p s hs
      · rw [← h2]; exact R.arc_edge k s hs
    · simp only [h1, h2, if_false, D.edge_edge, hp, hq]
      exact R.arc_edge k t ht

lemma joinArc_germ (y : Fin D.numCrossings × Fin 4) : ∃ r : ℝ, 0 < r ∧
    HasDerivWithinAt (R.joinArc (.inl y)) (r • R.vel y) (Ici 0) 0 := by
  obtain ⟨r, hr, hd⟩ := R.germ y
  have key : ∀ δ : ℝ → E, ∃ r : ℝ, 0 < r ∧
      HasDerivWithinAt (joinPath (R.arc (.inl y)) δ) (r • R.vel y) (Ici 0) 0 := by
    intro δ
    refine ⟨2 * r, by positivity, ?_⟩
    have hin : HasDerivWithinAt (fun t : ℝ => 2 * t) 2 (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).hasDerivWithinAt
    have := hd.scomp_of_eq 0 hin (fun t (ht : 0 ≤ t) => by simpa using ht) (by simp)
    rw [smul_smul] at this
    refine this.congr_of_eventuallyEq ?_ (by simp [joinPath_zero])
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t ht
    exact if_pos ht.le
  have hk : keepEnds D.numCrossings (.inl y : (Fin D.numCrossings × Fin 4) ⊕ Fin b) = .inl y := rfl
  unfold joinArc
  simp only [hk]
  by_cases h1 : D.edge (.inl y) = .inr ⟨b, by omega⟩
  · rw [if_pos h1]; exact key _
  by_cases h2 : D.edge (.inl y) = .inr ⟨b + 1, by omega⟩
  · rw [if_neg h1, if_pos h2]; exact key _
  · rw [if_neg h1, if_neg h2]; exact ⟨r, hr, hd⟩

/-- A picture whose last two ends are at one point and not on one edge is a picture of the code
with these ends joined. -/
def joinLast (h : R.pos (.inr ⟨b, by omega⟩) = R.pos (.inr ⟨b + 1, by omega⟩))
    (hne : D.edge (.inr ⟨b, by omega⟩) ≠ .inr ⟨b + 1, by omega⟩) :
    D.joinLastEnds.Picture A dbl where
  pos z := R.pos (keepEnds D.numCrossings z)
  vel := R.vel
  arc := R.joinArc
  pos_add_two := R.pos_add_two
  shadow_eq := R.shadow_eq
  height_lt := R.height_lt
  cross_pos := R.cross_pos
  pos_inj := R.pos_inj
  pos_mem := R.pos_mem
  end_notMem _ := R.end_notMem _
  arc_edge z t ht := R.joinArc_edge h z ht
  arc_zero z := by
    simp only [joinArc]
    split_ifs <;> simp [joinPath_zero, R.arc_zero]
  continuousOn_arc z := by
    simp only [joinArc]
    split_ifs with h1 h2
    · exact continuousOn_joinPath (R.continuousOn_arc _) (R.continuousOn_arc _)
        (by rw [R.arc_one, h1, R.arc_zero, h])
    · exact continuousOn_joinPath (R.continuousOn_arc _) (R.continuousOn_arc _)
        (by rw [R.arc_one, h2, R.arc_zero, h])
    · exact R.continuousOn_arc _
  arc_notMem z t ht := by
    simp only [joinArc]
    split_ifs with h1 h2
    · exact joinPath_notMem (R.arc_notMem _) (by rw [R.arc_one, h1]; exact R.end_notMem _)
        (R.arc_notMem _) ht
    · exact joinPath_notMem (R.arc_notMem _) (by rw [R.arc_one, h2]; exact R.end_notMem _)
        (R.arc_notMem _) ht
    · exact R.arc_notMem _ t ht
  germ := R.joinArc_germ
  cover a := by
    rw [R.cover]
    set p : D.Place := .inr ⟨b, by omega⟩ with hp'
    set q : D.Place := .inr ⟨b + 1, by omega⟩ with hq'
    have hqp : D.edge q ≠ p := fun e => hne (by rw [← e, D.edge_edge])
    constructor
    · have key : ∀ x, x ≠ p → x ≠ q → ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, ∃ u ∈ Icc (0 : ℝ) 1,
          R.joinArc z u = R.arc x t := by
        intro x hxp hxq t ht
        obtain ⟨z, rfl⟩ : ∃ z, keepEnds D.numCrossings z = x := by
          rcases x with y | i
          · exact ⟨.inl y, rfl⟩
          · have hi : (i : ℕ) < b := by
              simp only [hp', hq', ne_eq, inr.injEq, Fin.ext_iff] at hxp hxq
              omega
            exact ⟨.inr ⟨i, hi⟩, by simp [keepEnds]⟩
        have hhalf : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp only [joinArc]
        by_cases h1 : D.edge (keepEnds D.numCrossings z) = p
        · exact ⟨z, t / 2, hhalf, by rw [if_pos h1, joinPath_left ht.2]⟩
        by_cases h2 : D.edge (keepEnds D.numCrossings z) = q
        · exact ⟨z, t / 2, hhalf, by rw [if_neg h1, if_pos h2, joinPath_left ht.2]⟩
        · exact ⟨z, t, ht, by rw [if_neg h1, if_neg h2]⟩
      rintro ⟨x, t, ht, rfl⟩
      by_cases hx : x = p ∨ x = q
      · have h1 : D.edge x ≠ p ∧ D.edge x ≠ q := by
          rcases hx with rfl | rfl
          exacts [⟨D.edge_ne _, hne⟩, ⟨hqp, D.edge_ne _⟩]
        obtain ⟨z, u, hu, e⟩ := key _ h1.1 h1.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine ⟨z, u, hu, e.trans ?_⟩
        rw [R.arc_edge x _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]
      · simp only [not_or] at hx
        exact key x hx.1 hx.2 t ht
    · rintro ⟨z, u, hu, rfl⟩
      have : ∀ γ δ : D.Place, joinPath (R.arc γ) (R.arc δ) u ∈ A := fun γ δ => by
        rcases joinPath_mem (γ := R.arc γ) (δ := R.arc δ) hu with ⟨s, hs, e⟩ | ⟨s, hs, e⟩ <;>
          exact e ▸ R.arc_mem hs
      rw [← R.cover]
      simp only [joinArc]
      split_ifs
      exacts [this _ _, this _ _, R.arc_mem hu]

lemma joinLast_pos_inr (h : R.pos (.inr ⟨b, by omega⟩) = R.pos (.inr ⟨b + 1, by omega⟩))
    (hne : D.edge (.inr ⟨b, by omega⟩) ≠ .inr ⟨b + 1, by omega⟩) (i : Fin b) :
    (R.joinLast h hne).pos (.inr i) = R.pos (.inr (Fin.castAdd 2 i)) := rfl

end JoinLast

section Extend

/-- The path along an edge lengthened at the end `i`. -/
def extendArc (i : Fin b) (γ : ℝ → E) (x : T.Place) : ℝ → E :=
  if x = .inr i then joinPath (fun t => γ (1 - t)) (P.arc x)
  else if T.edge x = .inr i then joinPath (P.arc x) γ
  else P.arc x

/-- A picture lengthened at one end by a path that passes over no crossing. -/
def extend (i : Fin b) (γ : ℝ → E) (h0 : γ 0 = P.pos (.inr i))
    (hc : ContinuousOn γ (Icc 0 1)) (hd : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ dbl) :
    T.Picture (A ∪ γ '' Icc 0 1) dbl where
  pos x := if x = .inr i then γ 1 else P.pos x
  vel := P.vel
  arc := P.extendArc i γ
  pos_add_two c s := by simp [P.pos_add_two]
  shadow_eq c := by simp [P.shadow_eq]
  height_lt c := by simp [P.height_lt]
  cross_pos := P.cross_pos
  pos_inj x y := by simpa using P.pos_inj x y
  pos_mem x := by simp [P.pos_mem]
  end_notMem j := by
    split_ifs
    exacts [hd 1 (by simp), P.end_notMem j]
  arc_edge x t ht := by
    simp only [extendArc, T.edge_edge]
    by_cases hx : x = .inr i
    · subst hx
      rw [if_neg (T.edge_ne _), if_pos rfl, if_pos rfl]
      refine joinPath_reverse ?_ (fun s hs => ?_) (fun s _ => ?_) ht
      · simp [h0, P.arc_zero]
      · exact P.arc_edge _ s hs
      · simp
    · by_cases he : T.edge x = .inr i
      · rw [if_pos he, if_neg hx, if_pos he]
        refine joinPath_reverse ?_ (fun s _ => rfl) (fun s hs => ?_) ht
        · rw [P.arc_one, he, h0]
        exact P.arc_edge x s hs
      · rw [if_neg he, if_neg hx, if_neg hx, if_neg he]
        exact P.arc_edge x t ht
  arc_zero x := by
    simp only [extendArc]
    split_ifs <;> simp [joinPath_zero, P.arc_zero, *]
  continuousOn_arc x := by
    simp only [extendArc]
    split_ifs with h1 h2
    · exact continuousOn_joinPath (hc.comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩) (P.continuousOn_arc _)
        (by simp [h0, P.arc_zero, h1])
    · exact continuousOn_joinPath (P.continuousOn_arc _) hc (by rw [P.arc_one, h2, h0])
    · exact P.continuousOn_arc _
  arc_notMem x t ht := by
    simp only [extendArc]
    split_ifs with h1 h2
    · exact joinPath_notMem (fun s hs => hd _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        (by simpa [h0] using P.end_notMem i) (P.arc_notMem _) ht
    · exact joinPath_notMem (P.arc_notMem _) (by rw [P.arc_one, h2]; exact P.end_notMem i)
        (fun s hs => hd s ⟨hs.1, hs.2.le⟩) ht
    · exact P.arc_notMem x t ht
  germ y := by
    obtain ⟨r, hr, hy⟩ := P.germ y
    simp only [extendArc, reduceCtorEq, if_false]
    split_ifs with h
    · refine ⟨2 * r, by positivity, ?_⟩
      have hin : HasDerivWithinAt (fun t : ℝ => 2 * t) 2 (Ici 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).hasDerivWithinAt
      have := hy.scomp_of_eq 0 hin (fun t (ht : 0 ≤ t) => by simpa using ht) (by simp)
      rw [smul_smul] at this
      refine this.congr_of_eventuallyEq ?_ (by simp [joinPath_zero])
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t ht
      exact if_pos ht.le
    · exact ⟨r, hr, hy⟩
  cover q := by
    constructor
    · rintro (hq | ⟨s, hs, rfl⟩)
      · obtain ⟨x, t, ht, rfl⟩ := (P.cover q).1 hq
        simp only [extendArc]
        by_cases hx : x = .inr i
        · exact ⟨x, (1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
            rw [if_pos hx, joinPath_right (by simp [h0, P.arc_zero, hx]) ht.1]⟩
        by_cases he : T.edge x = .inr i
        · exact ⟨x, t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
            rw [if_neg hx, if_pos he, joinPath_left ht.2]⟩
        · exact ⟨x, t, ht, by rw [if_neg hx, if_neg he]⟩
      · refine ⟨.inr i, (1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
        simp only [extendArc, if_true]
        rw [joinPath_left (by linarith [hs.1]), sub_sub_cancel]
    · rintro ⟨x, u, hu, rfl⟩
      simp only [extendArc]
      split_ifs
      · rcases joinPath_mem (γ := fun t => γ (1 - t)) (δ := P.arc x) hu with
          ⟨s, hs, e⟩ | ⟨s, hs, e⟩
        · exact .inr ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, e⟩
        · exact .inl (e ▸ P.arc_mem hs)
      · rcases joinPath_mem (γ := P.arc x) (δ := γ) hu with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
        · exact .inl (e ▸ P.arc_mem hs)
        · exact .inr ⟨s, hs, e⟩
      · exact .inl (P.arc_mem hu)

lemma extend_pos (i : Fin b) (γ : ℝ → E) (h0 : γ 0 = P.pos (.inr i))
    (hc : ContinuousOn γ (Icc 0 1)) (hd : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ dbl) (j : Fin b) :
    (P.extend i γ h0 hc hd).pos (.inr j) = if j = i then γ 1 else P.pos (.inr j) := by
  simp [extend]

end Extend

end Picture

end UnorientedVirtualTangleDiagram

end Canon

end
