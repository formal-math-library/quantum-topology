import Canon.Lemmas.Surface.DartPattern.Select
import Canon.Lemmas.Cluster.ExchangeType

/-!
# The signed adjacency matrix of a labelled dart pattern

The edges of a dart pattern are named by a labelling `lab : D → E` of the darts such that two
darts have the same label exactly when they are equal or twins.  The signed adjacency matrix
counts, for two labels `i` and `j`, the corners at which a dart labelled `i` is followed by a
dart labelled `j`, minus the corners in the opposite position.

The main result is that, in a pattern without interior vertices, the flip at an interior dart
changes the matrix by the matrix mutation at the label of the dart.
-/

open Finset

namespace Surface

namespace DartPattern

variable {D E : Type*}

/-- A labelling of the darts by edges: two darts have the same label exactly when they are equal
or twins. -/
def IsLabelling (P : DartPattern D) (lab : D → E) : Prop :=
  ∀ d e, lab d = lab e ↔ e = d ∨ e = P.tw d

/-- Twin darts have the same label. -/
theorem IsLabelling.lab_tw {P : DartPattern D} {lab : D → E} (h : IsLabelling P lab) (d : D) :
    lab (P.tw d) = lab d :=
  ((h d (P.tw d)).2 (Or.inr rfl)).symm

/-- A label is carried by one dart only exactly when that dart is a boundary dart. -/
theorem IsLabelling.existsUnique_iff {P : DartPattern D} {lab : D → E} (h : IsLabelling P lab)
    (x : D) : (∃! d, lab d = lab x) ↔ P.tw x = x := by
  constructor
  · rintro ⟨d, -, hd⟩
    rw [hd (P.tw x) (h.lab_tw x), hd x rfl]
  · intro hx
    refine ⟨x, rfl, fun d hd => ?_⟩
    rcases (h x d).1 hd.symm with h1 | h1
    · exact h1
    · rw [h1, hx]

/-- Without interior vertices, the side after an interior dart is not glued to the side before
its twin. -/
theorem NoPuncture.tw_nx_ne {P : DartPattern D} (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x) :
    P.tw (P.nx x) ≠ P.nx (P.nx (P.tw x)) := by
  intro h
  have ha : P.tw (P.nx x) ≠ P.nx x := by
    rw [h]
    exact (hP.flipFacts hx).a_d.symm
  have h1 := hP.dist_rot ha
  have h2 := hP.dist_rot (P.tw_tw_ne hx)
  rw [rot, h, P.nx_cube] at h1
  rw [P.rot_tw] at h2
  omega

/-- The part of `max` used in the mutation rule, for a difference of two non-negative integers
with product zero. -/
theorem max_sub_of_mul_eq_zero {p n : ℤ} (hp : 0 ≤ p) (hn : 0 ≤ n) (h : p * n = 0) :
    max (n - p) 0 = n := by
  rcases mul_eq_zero.1 h with h | h
  · subst h
    simpa using hn
  · subst h
    simpa using hp

section Matrix

variable [Fintype D] [DecidableEq E]

/-- The signed adjacency matrix of a labelled dart pattern: the entry at the labels `i`, `j` is
the number of darts labelled `i` whose successor is labelled `j`, minus the number of darts
labelled `j` whose successor is labelled `i`. -/
def adj (P : DartPattern D) (lab : D → E) : Matrix E E ℤ :=
  Matrix.of fun i j => ∑ d, ((if lab d = i ∧ lab (P.nx d) = j then 1 else 0) -
    (if lab d = j ∧ lab (P.nx d) = i then 1 else 0))

/-- The indicator of the equality of two labels. -/
def ind (p i : E) : ℤ := if p = i then 1 else 0

theorem ind_self (p : E) : ind p p = 1 := if_pos rfl

theorem ind_of_ne {p i : E} (h : p ≠ i) : ind p i = 0 := if_neg h

theorem ind_nonneg (p i : E) : 0 ≤ ind p i := by
  unfold ind
  split_ifs <;> simp

/-- The indicators of two different labels are not both nonzero. -/
theorem ind_mul_ind_of_ne {p q : E} (h : p ≠ q) (i : E) : ind p i * ind q i = 0 := by
  unfold ind
  by_cases h1 : p = i
  · have h2 : q ≠ i := fun h2 => h (h1.trans h2.symm)
    simp [h2]
  · simp [h1]

/-- The entries of the signed adjacency matrix, with indicators. -/
theorem adj_apply (P : DartPattern D) (lab : D → E) (i j : E) :
    adj P lab i j = ∑ d, (ind (lab d) i * ind (lab (P.nx d)) j -
      ind (lab d) j * ind (lab (P.nx d)) i) := by
  simp only [adj, Matrix.of_apply, ind, ite_and]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- The signed adjacency matrix is skew-symmetric. -/
theorem adj_skew (P : DartPattern D) (lab : D → E) (i j : E) :
    adj P lab i j = -adj P lab j i := by
  rw [adj_apply, adj_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

end Matrix

section Flip

variable [Fintype D] [DecidableEq D] [DecidableEq E] {P : DartPattern D} {lab : D → E}

/-- A sum over all darts of a function that vanishes away from the two triangles at an interior
dart is the sum of its six values on these triangles. -/
theorem FlipFacts.sum_eq {x : D} (F : FlipFacts P x) (f : D → ℤ)
    (hf : ∀ d, d ≠ x → d ≠ P.nx x → d ≠ P.nx (P.nx x) → d ≠ P.tw x → d ≠ P.nx (P.tw x) →
      d ≠ P.nx (P.nx (P.tw x)) → f d = 0) :
    ∑ d, f d = f x + f (P.nx x) + f (P.nx (P.nx x)) + f (P.tw x) + f (P.nx (P.tw x)) +
      f (P.nx (P.nx (P.tw x))) := by
  rw [← Finset.sum_subset (Finset.subset_univ ({x, P.nx x, P.nx (P.nx x), P.tw x,
    P.nx (P.tw x), P.nx (P.nx (P.tw x))} : Finset D))]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_singleton]
    · ring
    all_goals simp [F.x_a, F.x_b, F.x_x', F.x_c, F.x_d, F.a_b, F.x'_a.symm, F.a_c, F.a_d,
      F.x'_b.symm, F.b_c, F.b_d, F.x'_c, F.x'_d, F.c_d]
  · intro d _ hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact hf d hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2

/-- **A flip is a mutation.**  In a pattern without interior vertices, the flip at an interior
dart changes the signed adjacency matrix by the mutation at the label of the dart. -/
theorem NoPuncture.adj_flip (hP : P.NoPuncture) (hlab : IsLabelling P lab) {x : D}
    (hx : P.tw x ≠ x) :
    adj (P.flip x) lab = Cluster.matrixMutation id (adj P lab) (lab x) := by
  have F := hP.flipFacts hx
  have hne : ∀ {p q : D}, p ≠ q → P.tw p ≠ q → lab p ≠ lab q := fun {p q} h1 h2 h =>
    ((hlab p q).1 h).elim (fun h3 => h1 h3.symm) (fun h3 => h2 h3.symm)
  have uA : lab x ≠ lab (P.nx x) := hne F.x_a F.x'_a
  have uB : lab x ≠ lab (P.nx (P.nx x)) := hne F.x_b F.x'_b
  have uC : lab x ≠ lab (P.nx (P.tw x)) := hne F.x_c F.x'_c
  have uD : lab x ≠ lab (P.nx (P.nx (P.tw x))) := hne F.x_d F.x'_d
  have AB : lab (P.nx x) ≠ lab (P.nx (P.nx x)) := hne F.a_b (hP.tw_ne_nx _)
  have AD : lab (P.nx x) ≠ lab (P.nx (P.nx (P.tw x))) := hne F.a_d (hP.tw_nx_ne hx)
  have CD : lab (P.nx (P.tw x)) ≠ lab (P.nx (P.nx (P.tw x))) := hne F.c_d (hP.tw_ne_nx _)
  have CB : lab (P.nx (P.tw x)) ≠ lab (P.nx (P.nx x)) := by
    refine hne F.b_c.symm ?_
    have := hP.tw_nx_ne (P.tw_tw_ne hx)
    rwa [P.tw_tw] at this
  have hx' : lab (P.tw x) = lab x := hlab.lab_tw x
  -- the row of the label of the flipped dart
  have row : ∀ j, adj P lab (lab x) j = ind (lab (P.nx x)) j + ind (lab (P.nx (P.tw x))) j -
      (ind (lab (P.nx (P.nx x))) j + ind (lab (P.nx (P.nx (P.tw x)))) j) := by
    intro j
    rw [adj_apply, F.sum_eq]
    · simp only [P.nx_cube, hx', ind_self, ind_of_ne uA.symm, ind_of_ne uB.symm,
        ind_of_ne uC.symm, ind_of_ne uD.symm]
      ring
    · intro d h1 h2 h3 h4 h5 h6
      have e1 : lab d ≠ lab x := (hne h1.symm (Ne.symm h4)).symm
      have e2 : lab (P.nx d) ≠ lab x := by
        refine (hne (fun h => h3 ?_) (fun h => h6 ?_)).symm
        · rw [h, P.nx_cube]
        · rw [h, P.nx_cube]
      rw [ind_of_ne e1, ind_of_ne e2]
      ring
  -- the change of an entry
  have key : ∀ i j, adj (P.flip x) lab i j = adj P lab i j +
      2 * ind (lab x) i * ((ind (lab (P.nx (P.nx x))) j + ind (lab (P.nx (P.nx (P.tw x)))) j) -
        (ind (lab (P.nx x)) j + ind (lab (P.nx (P.tw x))) j)) +
      2 * ind (lab x) j * ((ind (lab (P.nx x)) i + ind (lab (P.nx (P.tw x))) i) -
        (ind (lab (P.nx (P.nx x))) i + ind (lab (P.nx (P.nx (P.tw x)))) i)) +
      ((ind (lab (P.nx (P.nx x))) i + ind (lab (P.nx (P.nx (P.tw x)))) i) *
          (ind (lab (P.nx x)) j + ind (lab (P.nx (P.tw x))) j) -
        (ind (lab (P.nx x)) i + ind (lab (P.nx (P.tw x))) i) *
          (ind (lab (P.nx (P.nx x))) j + ind (lab (P.nx (P.nx (P.tw x)))) j)) := by
    intro i j
    have h : adj (P.flip x) lab i j - adj P lab i j =
        ∑ d, ((ind (lab d) i * ind (lab ((P.flip x).nx d)) j -
          ind (lab d) j * ind (lab ((P.flip x).nx d)) i) -
          (ind (lab d) i * ind (lab (P.nx d)) j - ind (lab d) j * ind (lab (P.nx d)) i)) := by
      rw [adj_apply, adj_apply, ← Finset.sum_sub_distrib]
    rw [F.sum_eq] at h
    · simp only [F.nx_x, F.nx_a, F.nx_b, F.nx_x', F.nx_c, F.nx_d, P.nx_cube, hx'] at h
      linear_combination h
    · intro d h1 h2 h3 h4 h5 h6
      rw [flip_nx_of_ne h1 h2 h3 h4 h5 h6]
      ring
  have hPN : ∀ i, (ind (lab (P.nx x)) i + ind (lab (P.nx (P.tw x))) i) *
      (ind (lab (P.nx (P.nx x))) i + ind (lab (P.nx (P.nx (P.tw x)))) i) = 0 := by
    intro i
    have h1 := ind_mul_ind_of_ne AB i
    have h2 := ind_mul_ind_of_ne AD i
    have h3 := ind_mul_ind_of_ne CB i
    have h4 := ind_mul_ind_of_ne CD i
    linear_combination h1 + h2 + h3 + h4
  have hPnn : ∀ i, 0 ≤ ind (lab (P.nx x)) i + ind (lab (P.nx (P.tw x))) i := fun i =>
    add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
  have hNnn : ∀ i, 0 ≤ ind (lab (P.nx (P.nx x))) i + ind (lab (P.nx (P.nx (P.tw x)))) i :=
    fun i => add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
  ext i j
  by_cases hi : i = lab x
  · rw [Cluster.matrixMutation_of_eq id _ _ i j (Or.inl hi), key, hi, row, ind_self,
      ind_of_ne uA.symm, ind_of_ne uB.symm, ind_of_ne uC.symm, ind_of_ne uD.symm]
    ring
  by_cases hj : j = lab x
  · rw [Cluster.matrixMutation_of_eq id _ _ i j (Or.inr hj), key, hj, adj_skew P lab i (lab x),
      row, ind_self, ind_of_ne uA.symm, ind_of_ne uB.symm, ind_of_ne uC.symm, ind_of_ne uD.symm,
      ind_of_ne (Ne.symm hi)]
    ring
  · rw [Cluster.matrixMutation_of_ne id _ _ i j hi hj, key, ind_of_ne (Ne.symm hi),
      ind_of_ne (Ne.symm hj), adj_skew P lab i (lab x)]
    simp only [id, row]
    have m1 := max_sub_of_mul_eq_zero (hPnn i) (hNnn i) (hPN i)
    have m2 := max_sub_of_mul_eq_zero (hPnn j) (hNnn j) (hPN j)
    rw [show -(ind (lab (P.nx x)) i + ind (lab (P.nx (P.tw x))) i -
        (ind (lab (P.nx (P.nx x))) i + ind (lab (P.nx (P.nx (P.tw x)))) i)) =
        ind (lab (P.nx (P.nx x))) i + ind (lab (P.nx (P.nx (P.tw x)))) i -
        (ind (lab (P.nx x)) i + ind (lab (P.nx (P.tw x))) i) by ring, m1,
      show -(ind (lab (P.nx x)) j + ind (lab (P.nx (P.tw x))) j -
        (ind (lab (P.nx (P.nx x))) j + ind (lab (P.nx (P.nx (P.tw x)))) j)) =
        ind (lab (P.nx (P.nx x))) j + ind (lab (P.nx (P.nx (P.tw x)))) j -
        (ind (lab (P.nx x)) j + ind (lab (P.nx (P.tw x))) j) by ring, m2]
    ring

end Flip

end DartPattern

end Surface
