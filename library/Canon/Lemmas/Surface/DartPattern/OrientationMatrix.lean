import Canon.Lemmas.Surface.DartPattern.Adjacency
import Canon.Lemmas.Surface.DartPattern.OfSide
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Surface.IdealVertex
import Canon.Surface.IdealTriangulation.ExchangeMatrix

/-!
# Compatibility of the orientation matrix and the skew-adjacency matrix

For a triangulation without interior vertices the product of the orientation matrix and the
skew-adjacency matrix is four times the identity in the columns of the interior edges: this is
the compatibility of the pair of matrices of the quantum seed of a triangulation of a marked
surface (Muller, Proposition 7.8).

The proof counts ends.  Around a vertex the corners form a chain.  For a fixed edge `i`, let
`L c` be the number of sides labelled `i` that start at a corner at or before `c`, and `U c` the
number of sides labelled `i` that end at a corner at or after `c`.  The entry of the orientation
matrix at `i` and the label of a dart `o` is `(L - U) o + (L - U) (nx o)`, and `L - U` changes by
twice the indicator of `i` across an interior dart.

## Main results

* `Surface.DartPattern.NoPuncture.ori_mul_adj`: the compatibility for labelled dart patterns.
* `Surface.DartPattern.orientationMatrix_mul_skewAdjacency_of_noPuncture`: the same for side
  labellings.
* `Surface.IdealTriangulation.orientationMatrix_mul_skewAdjacency_apply`,
  `Surface.IdealTriangulation.orientationMatrix_mul_exchangeMatrix`: the same for ideal
  triangulations all of whose ideal vertices lie on the boundary.
-/

open Finset

namespace Surface

namespace DartPattern

variable {D E : Type*} {P : DartPattern D}

/-- The corner `c'` is reached from the corner `c` by going counterclockwise around their vertex
through zero or more corners: each step goes from the rotation of an interior corner back to
that corner. -/
def Before (P : DartPattern D) (c c' : D) : Prop :=
  Relation.ReflTransGen (fun p q => P.tw q ≠ q ∧ p = P.rot q) c c'

/-- Every corner is reached from itself. -/
theorem before_refl (P : DartPattern D) (c : D) : P.Before c c := Relation.ReflTransGen.refl

/-- A corner that comes before another one is not farther from the end of the fan. -/
theorem NoPuncture.dist_le_of_before (hP : P.NoPuncture) {c c' : D} (h : P.Before c c') :
    P.dist c ≤ P.dist c' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    obtain ⟨hq, rfl⟩ := hstep
    have := hP.dist_rot hq
    omega

/-- The corners at or before an interior corner are that corner and the corners at or before
its rotation. -/
theorem before_iff_of_interior {c q : D} (hq : P.tw q ≠ q) :
    P.Before c q ↔ c = q ∨ P.Before c (P.rot q) := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨b, hb, -, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr hb
  · rintro (rfl | h)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail h ⟨hq, rfl⟩

/-- An interior corner does not come before its rotation. -/
theorem NoPuncture.not_before_rot (hP : P.NoPuncture) {q : D} (hq : P.tw q ≠ q) :
    ¬ P.Before q (P.rot q) := fun h => by
  have h1 := hP.dist_le_of_before h
  have h2 := hP.dist_rot hq
  omega

/-- The corners at or after the rotation of an interior corner are that rotation and the
corners at or after the corner. -/
theorem before_rot_iff {q c' : D} (hq : P.tw q ≠ q) :
    P.Before (P.rot q) c' ↔ c' = P.rot q ∨ P.Before q c' := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨b, ⟨-, hb⟩, hbc⟩
    · exact Or.inl h.symm
    · rw [P.rot_injective hb]
      exact Or.inr hbc
  · rintro (rfl | h)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head ⟨hq, rfl⟩ h

/-- No corner comes before the corner of a boundary dart. -/
theorem before_iff_of_bdry {c o : D} (ho : P.tw o = o) : P.Before c o ↔ c = o := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨b, -, hb, -⟩
    · exact h.symm
    · exact absurd ho hb
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- No corner comes after the corner at the head of a boundary dart. -/
theorem before_nx_iff_of_bdry {o c' : D} (ho : P.tw o = o) :
    P.Before (P.nx o) c' ↔ c' = P.nx o := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨b, ⟨hb, hb'⟩, -⟩
    · exact h.symm
    · exfalso
      have h1 : P.tw b = o := P.nx.injective hb'.symm
      have h2 : b = o := by
        have := congrArg P.tw h1
        rwa [P.tw_tw, ho] at this
      exact hb (by rw [h2, ho])
  · rintro rfl
    exact Relation.ReflTransGen.refl

section Count

variable [Fintype D] [DecidableEq E]

open Classical in
/-- The number of darts labelled `i` that start at a corner at or before the corner `c'`. -/
noncomputable def startsBefore (P : DartPattern D) (lab : D → E) (i : E) (c' : D) : ℤ :=
  ∑ c, if P.Before c c' then ind (lab c) i else 0

open Classical in
/-- The number of darts labelled `i` that end at a corner at or after the corner `c`. -/
noncomputable def endsAfter (P : DartPattern D) (lab : D → E) (i : E) (c : D) : ℤ :=
  ∑ c', if P.Before c c' then ind (lab (P.nx (P.nx c'))) i else 0

open Classical in
/-- The orientation matrix of a labelled dart pattern: the signed count of the pairs of a dart
that starts at a corner and a dart that ends at the same corner or at a later corner of the same
vertex. -/
noncomputable def ori (P : DartPattern D) (lab : D → E) : Matrix E E ℤ :=
  Matrix.of fun i j => ∑ c, ∑ c', if P.Before c c' then
    ind (lab c) i * ind (lab (P.nx (P.nx c'))) j - ind (lab c) j * ind (lab (P.nx (P.nx c'))) i
  else 0

variable {lab : D → E}

/-- The starts at or before an interior corner: one more than before its rotation if the dart
of the corner has the label. -/
theorem NoPuncture.startsBefore_of_interior (hP : P.NoPuncture) (i : E) {q : D}
    (hq : P.tw q ≠ q) :
    startsBefore P lab i q = startsBefore P lab i (P.rot q) + ind (lab q) i := by
  classical
  unfold startsBefore
  have key : ∀ c, (if P.Before c q then ind (lab c) i else 0) =
      (if P.Before c (P.rot q) then ind (lab c) i else 0) + if c = q then ind (lab q) i else 0 := by
    intro c
    by_cases hc : c = q
    · subst hc
      rw [if_pos (before_refl P _), if_neg (hP.not_before_rot hq), if_pos rfl, zero_add]
    · rw [if_neg hc, add_zero]
      by_cases hb : P.Before c (P.rot q)
      · rw [if_pos hb, if_pos ((before_iff_of_interior hq).2 (Or.inr hb))]
      · rw [if_neg hb, if_neg fun h => hb (((before_iff_of_interior hq).1 h).resolve_left hc)]
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- The ends at or after the rotation of an interior corner: one more than after the corner if
the dart of the corner has the label. -/
theorem NoPuncture.endsAfter_rot (hP : P.NoPuncture) (hlab : IsLabelling P lab) (i : E) {q : D}
    (hq : P.tw q ≠ q) :
    endsAfter P lab i (P.rot q) = endsAfter P lab i q + ind (lab q) i := by
  classical
  unfold endsAfter
  have hlast : lab (P.nx (P.nx (P.rot q))) = lab q := by
    rw [rot, P.nx_cube, hlab.lab_tw]
  have key : ∀ c', (if P.Before (P.rot q) c' then ind (lab (P.nx (P.nx c'))) i else 0) =
      (if P.Before q c' then ind (lab (P.nx (P.nx c'))) i else 0) +
        if c' = P.rot q then ind (lab q) i else 0 := by
    intro c'
    by_cases hc : c' = P.rot q
    · subst hc
      rw [if_pos (before_refl P _), if_neg (hP.not_before_rot hq), if_pos rfl, zero_add, hlast]
    · rw [if_neg hc, add_zero]
      by_cases hb : P.Before q c'
      · rw [if_pos hb, if_pos ((before_rot_iff hq).2 (Or.inr hb))]
      · rw [if_neg hb, if_neg fun h => hb (((before_rot_iff hq).1 h).resolve_left hc)]
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- The starts at or before the corner of a boundary dart: the dart itself. -/
theorem startsBefore_of_bdry (i : E) {o : D} (ho : P.tw o = o) :
    startsBefore P lab i o = ind (lab o) i := by
  classical
  unfold startsBefore
  simp only [before_iff_of_bdry ho]
  rw [Finset.sum_ite_eq']
  simp

/-- The ends at or after the corner at the head of a boundary dart: the dart itself. -/
theorem endsAfter_nx_of_bdry (i : E) {o : D} (ho : P.tw o = o) :
    endsAfter P lab i (P.nx o) = ind (lab o) i := by
  classical
  unfold endsAfter
  simp only [before_nx_iff_of_bdry ho]
  rw [Finset.sum_ite_eq']
  simp [P.nx_cube]

/-- The entries of the orientation matrix in terms of the two counts. -/
theorem ori_apply (P : DartPattern D) (lab : D → E) (i k : E) :
    ori P lab i k = ∑ c', ind (lab (P.nx (P.nx c'))) k * startsBefore P lab i c' -
      ∑ c, ind (lab c) k * endsAfter P lab i c := by
  classical
  have h1 : ori P lab i k =
      ∑ c, ∑ c', (if P.Before c c' then ind (lab c) i else 0) * ind (lab (P.nx (P.nx c'))) k -
        ∑ c, ∑ c', ind (lab c) k *
          (if P.Before c c' then ind (lab (P.nx (P.nx c'))) i else 0) := by
    simp only [ori, Matrix.of_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  congr 1
  · refine Finset.sum_congr rfl fun c' _ => ?_
    rw [startsBefore, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [endsAfter, Finset.mul_sum]

/-- The orientation matrix of a labelled dart pattern is skew-symmetric. -/
theorem ori_skew (P : DartPattern D) (lab : D → E) (i j : E) :
    ori P lab i j = -ori P lab j i := by
  classical
  simp only [ori, Matrix.of_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  split_ifs <;> ring

/-- A sum over the darts with the label of an interior dart has two terms. -/
theorem IsLabelling.sum_ind_of_interior (hlab : IsLabelling P lab) {x : D} (hx : P.tw x ≠ x)
    (g : D → ℤ) : ∑ d, ind (lab d) (lab x) * g d = g x + g (P.tw x) := by
  classical
  have key : ∀ d, ind (lab d) (lab x) * g d =
      (if d = x then g x else 0) + if d = P.tw x then g (P.tw x) else 0 := by
    intro d
    by_cases h1 : d = x
    · subst h1
      rw [ind_self, one_mul, if_pos rfl, if_neg (Ne.symm hx), add_zero]
    · by_cases h2 : d = P.tw x
      · subst h2
        rw [hlab.lab_tw, ind_self, one_mul, if_neg h1, if_pos rfl, zero_add]
      · rw [if_neg h1, if_neg h2, add_zero, ind_of_ne, zero_mul]
        intro h
        rcases (hlab x d).1 h.symm with h3 | h3
        · exact h1 h3
        · exact h2 h3
  rw [Finset.sum_congr rfl fun d _ => key d, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

/-- A sum over the darts with the label of a boundary dart has one term. -/
theorem IsLabelling.sum_ind_of_bdry (hlab : IsLabelling P lab) {x : D} (hx : P.tw x = x)
    (g : D → ℤ) : ∑ d, ind (lab d) (lab x) * g d = g x := by
  classical
  have key : ∀ d, ind (lab d) (lab x) * g d = if d = x then g x else 0 := by
    intro d
    by_cases h1 : d = x
    · subst h1
      rw [ind_self, one_mul, if_pos rfl]
    · rw [if_neg h1, ind_of_ne, zero_mul]
      intro h
      rcases (hlab x d).1 h.symm with h3 | h3
      · exact h1 h3
      · exact h1 (h3.trans hx)
  rw [Finset.sum_congr rfl fun d _ => key d, Finset.sum_ite_eq']
  simp

/-- A sum over the corners at which a dart with a given label ends is a sum over the darts with
that label. -/
theorem sum_ind_nx_nx (P : DartPattern D) (lab : D → E) (k : E) (g : D → ℤ) :
    ∑ c', ind (lab (P.nx (P.nx c'))) k * g c' = ∑ d, ind (lab d) k * g (P.nx d) := by
  rw [← Equiv.sum_comp P.nx fun c' => ind (lab (P.nx (P.nx c'))) k * g c']
  simp only [P.nx_cube]

/-- The entry of the orientation matrix at a label `i` and the label of a dart `o`: the excess
of the starts at or before over the ends at or after, at the two corners of the dart. -/
theorem NoPuncture.ori_apply_lab (hP : P.NoPuncture) (hlab : IsLabelling P lab) (i : E) (o : D) :
    ori P lab i (lab o) = (startsBefore P lab i o - endsAfter P lab i o) +
      (startsBefore P lab i (P.nx o) - endsAfter P lab i (P.nx o)) := by
  rw [ori_apply, sum_ind_nx_nx]
  by_cases ho : P.tw o = o
  · rw [hlab.sum_ind_of_bdry ho, hlab.sum_ind_of_bdry ho, startsBefore_of_bdry i ho,
      endsAfter_nx_of_bdry i ho]
    ring
  · rw [hlab.sum_ind_of_interior ho, hlab.sum_ind_of_interior ho]
    have h1 := hP.startsBefore_of_interior (lab := lab) i ho
    have h2 := hP.endsAfter_rot hlab i (P.tw_tw_ne ho)
    rw [P.rot_tw, hlab.lab_tw] at h2
    rw [rot] at h1
    rw [h1, h2]
    ring

/-- **Compatibility.** Without interior vertices, the product of the orientation matrix and the
signed adjacency matrix has the entry `4` at the label of an interior dart and itself, and `0`
at that label and every other label. -/
theorem NoPuncture.ori_mul_adj [Fintype E] (hP : P.NoPuncture) (hlab : IsLabelling P lab)
    (i : E) {x : D} (hx : P.tw x ≠ x) :
    (ori P lab * adj P lab) i (lab x) = 4 * ind (lab x) i := by
  classical
  have h1 : (ori P lab * adj P lab) i (lab x) =
      ∑ d, (ori P lab i (lab d) * ind (lab (P.nx d)) (lab x) -
        ind (lab d) (lab x) * ori P lab i (lab (P.nx d))) := by
    rw [Matrix.mul_apply]
    simp only [adj_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h2 : ∀ k, ori P lab i k * (ind (lab d) k * ind (lab (P.nx d)) (lab x) -
        ind (lab d) (lab x) * ind (lab (P.nx d)) k) =
        (if k = lab d then ori P lab i (lab d) * ind (lab (P.nx d)) (lab x) else 0) -
          if k = lab (P.nx d) then ind (lab d) (lab x) * ori P lab i (lab (P.nx d)) else 0 := by
      intro k
      unfold ind
      by_cases hk1 : k = lab d <;> by_cases hk2 : k = lab (P.nx d)
      · subst hk1
        simp [← hk2]
      · subst hk1
        simp [hk2, Ne.symm hk2]
      · subst hk2
        simp [hk1, Ne.symm hk1]
      · simp [hk1, hk2, Ne.symm hk1, Ne.symm hk2]
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp
  set W : D → ℤ := fun c => startsBefore P lab i c - endsAfter P lab i c with hW
  have h3 : ∀ o, ori P lab i (lab o) = W o + W (P.nx o) := fun o => hP.ori_apply_lab hlab i o
  have h4 : ∑ d, (ori P lab i (lab d) * ind (lab (P.nx d)) (lab x) -
      ind (lab d) (lab x) * ori P lab i (lab (P.nx d))) =
      ∑ d, ind (lab d) (lab x) * (W d - W (P.nx d)) := by
    rw [Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp (P.nx.trans P.nx)
      fun d => ori P lab i (lab d) * ind (lab (P.nx d)) (lab x)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Equiv.trans_apply, P.nx_cube]
    rw [h3, h3, P.nx_cube]
    ring
  rw [h1, h4, hlab.sum_ind_of_interior hx]
  have h5 := hP.startsBefore_of_interior (lab := lab) i hx
  have h6 := hP.endsAfter_rot hlab i hx
  have h7 := hP.startsBefore_of_interior (lab := lab) i (P.tw_tw_ne hx)
  have h8 := hP.endsAfter_rot hlab i (P.tw_tw_ne hx)
  rw [P.rot_tw, hlab.lab_tw] at h7 h8
  rw [rot] at h5 h6
  simp only [hW]
  rw [h5, h7, h6, h8]
  ring

end Count

section OfSide

variable {F : Type*} [Fintype F] [DecidableEq E] (side : F → Fin 3 → E)
  (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r)

omit [Fintype F] [DecidableEq E] in
/-- The labels of the sides are a labelling of the dart pattern of a side labelling. -/
theorem isLabelling_ofSide :
    IsLabelling (ofSide side h0) (fun p : F × Fin 3 => side p.1 p.2) := by
  intro d e
  constructor
  · intro h
    by_cases hed : e = d
    · exact Or.inl hed
    · exact Or.inr (sideTwin_eq_of side h0 hed h.symm).symm
  · rintro (rfl | rfl)
    · rfl
    · exact (side_sideTwin side d).symm

/-- The signed adjacency matrix of the dart pattern of a side labelling is its skew-adjacency
matrix. -/
theorem adj_ofSide :
    adj (ofSide side h0) (fun p : F × Fin 3 => side p.1 p.2) = skewAdjacency side := by
  ext i j
  simp only [adj, skewAdjacency, Matrix.of_apply, ofSide_nx]
  rw [Fintype.sum_prod_type]
  rfl

/-- The orientation matrix of the dart pattern of a side labelling is its orientation matrix. -/
theorem ori_ofSide :
    ori (ofSide side h0) (fun p : F × Fin 3 => side p.1 p.2) = orientationMatrix side := by
  classical
  ext i j
  simp only [ori, orientationMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  have hrel : (fun p q : F × Fin 3 => CornerGlued side q p) =
      fun p q => (ofSide side h0).tw q ≠ q ∧ p = (ofSide side h0).rot q := by
    funext p q
    exact propext (cornerGlued_iff_rot side h0 q p)
  have hiff : Relation.ReflTransGen (fun p q : F × Fin 3 => CornerGlued side q p) c c' ↔
      (ofSide side h0).Before c c' := by
    rw [hrel]
    rfl
  have hnx : (ofSide side h0).nx ((ofSide side h0).nx c') = (c'.1, c'.2 + 2) := by
    rw [ofSide_nx, ofSide_nx]
    exact Prod.ext rfl (by rw [add_assoc]; rfl)
  by_cases h : (ofSide side h0).Before c c'
  · rw [if_pos h, if_pos (hiff.2 h), hnx]
    simp only [ind, ite_and]
    split_ifs <;> simp
  · rw [if_neg h, if_neg fun h' => h (hiff.1 h')]

/-- **Muller's Proposition 7.8, for side labellings.**  For a labelling of the sides of finitely
many triangles with no label used three times and without interior vertices, the product of the
orientation matrix and the skew-adjacency matrix has, in the column of a label carried by two
sides, the entry `4` on the diagonal and `0` elsewhere. -/
theorem orientationMatrix_mul_skewAdjacency_of_noPuncture [Fintype E]
    (hP : (ofSide side h0).NoPuncture) (i : E) (d : F × Fin 3)
    (hd : ¬ ∃! p : F × Fin 3, side p.1 p.2 = side d.1 d.2) :
    (orientationMatrix side * skewAdjacency side) i (side d.1 d.2) =
      if i = side d.1 d.2 then 4 else 0 := by
  have hx : (ofSide side h0).tw d ≠ d := fun h => hd ((sideTwin_eq_self_iff side d).1 h)
  have h := hP.ori_mul_adj (isLabelling_ofSide side h0) i hx
  rw [ori_ofSide, adj_ofSide] at h
  rw [h, ind]
  by_cases hi : i = side d.1 d.2
  · rw [if_pos hi, if_pos hi.symm, mul_one]
  · rw [if_neg hi, if_neg (Ne.symm hi), mul_zero]

end OfSide

end DartPattern

namespace IdealTriangulation

open DartPattern

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]

/-- **Muller's Proposition 7.8, entries.**  For an ideal triangulation all of whose ideal
vertices lie on the boundary, the product of the orientation matrix and the skew-adjacency
matrix has, in the column of an edge that is not a boundary edge, the entry `4` on the diagonal
and `0` elsewhere. -/
theorem orientationMatrix_mul_skewAdjacency_apply (T : IdealTriangulation S F E)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) (i j : E) (hj : ¬ T.IsBoundaryEdge j) :
    (T.orientationMatrix * T.skewAdjacency) i j = if i = j then 4 else 0 := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective j
  rw [T.skewAdjacency_eq]
  exact orientationMatrix_mul_skewAdjacency_of_noPuncture T.side T.side_le_two
    (noPuncture_ofSide T.side T.side_le_two (T.exists_boundary_end_of_isBoundaryVertex hT))
    i (f, k) hj

/-- **Muller's Proposition 7.8.**  For an ideal triangulation all of whose ideal vertices lie on
the boundary, the orientation matrix and the exchange matrix are compatible: their product is
four times the inclusion of the edges that are not boundary edges. -/
theorem orientationMatrix_mul_exchangeMatrix (T : IdealTriangulation S F E)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) :
    T.orientationMatrix * T.exchangeMatrix =
      Matrix.diagonal (fun _ : E => (4 : ℤ)) * Matrix.of fun (i : E)
        (j : {e : E // ¬ T.IsBoundaryEdge e}) => if i = (j : E) then (1 : ℤ) else 0 := by
  ext i j
  have h := T.orientationMatrix_mul_skewAdjacency_apply hT i j j.2
  rw [Matrix.mul_apply] at h
  have h2 : (Matrix.diagonal (fun _ : E => (4 : ℤ)) * Matrix.of fun (i : E)
      (j : {e : E // ¬ T.IsBoundaryEdge e}) => if i = (j : E) then (1 : ℤ) else 0) i j =
      4 * if i = (j : E) then (1 : ℤ) else 0 := Matrix.diagonal_mul _ _ _ _
  rw [h2, Matrix.mul_apply]
  simp only [exchangeMatrix, Matrix.submatrix_apply, id_eq]
  rw [h]
  split_ifs <;> simp

end IdealTriangulation

end Surface
