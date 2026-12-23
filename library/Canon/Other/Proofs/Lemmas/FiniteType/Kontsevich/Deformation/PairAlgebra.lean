import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.FourTerm
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.WordAlgebra
import Canon.Other.Proofs.FiniteType.HorizontalChord
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The algebra of pairs of arcs

The classes of words give operators for the pairs of arcs. They form an infinitesimal braid
family. At a critical point, when only letters off its two arcs are nearer to it, the read-off
value kills the letter between the two arcs and the sum of the two letters to a third arc.
-/

noncomputable section

open Set Function

namespace Canon.Kontsevich

open FiniteType

variable {n : ℕ}

namespace BoundedWordMap

variable {L V : Type*} [AddCommGroup V] [Module ℂ V] [Finite L] {m : ℕ} {σ : BoundedWordMap L V m}

/-- If the read-off value kills `R` before every word, it kills `R` before any operator. -/
theorem readOff_mul_eq_zero {R : σ.Operator}
    (h : ∀ y : List L, σ.readOff (R * (y.map σ.op).prod) = 0) (Y : σ.Operator) :
    σ.readOff (R * Y) = 0 := by
  obtain ⟨⟨F, hF⟩, hz⟩ := σ.coord.surjective (Y σ.root)
  show (σ.coord.symm (R (Y σ.root)) : List L → V) [] = 0
  rw [← hz]
  clear hz
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨y, rfl⟩ := hF
    have hy : (y.map σ.op).prod σ.root = σ.coord ⟨σ.context y, Submodule.subset_span ⟨y, rfl⟩⟩ := by
      refine σ.coord.symm.injective (Subtype.ext (funext fun v => ?_))
      rw [root, σ.prod_op_apply]
      simp [context]
    rw [← hy]
    exact h y
  | zero => simp [show (⟨0, Submodule.zero_mem _⟩ : σ.Space) = 0 from rfl]
  | add F G hF hG hF' hG' =>
    rw [show (⟨F + G, Submodule.add_mem _ hF hG⟩ : σ.Space) = ⟨F, hF⟩ + ⟨G, hG⟩ from rfl]
    simp only [map_add, Submodule.coe_add, Pi.add_apply, hF', hG', add_zero]
  | smul r F hF hF' =>
    rw [show (⟨r • F, Submodule.smul_mem _ r hF⟩ : σ.Space) = r • ⟨F, hF⟩ from rfl]
    simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, hF', smul_zero]

/-- If the read-off value kills `R` after every word, it kills `R` after any operator. -/
theorem readOff_mul_eq_zero_right {R : σ.Operator}
    (h : ∀ x : List L, σ.readOff ((x.map σ.op).prod * R) = 0) (X : σ.Operator) :
    σ.readOff (X * R) = 0 := by
  have h0 : R σ.root = 0 := by
    refine σ.coord.symm.injective (Subtype.ext (funext fun v => ?_))
    have hv : (σ.coord.symm ((v.map σ.op).prod (R σ.root)) : List L → V) [] = 0 := h v
    rw [← σ.coord.apply_symm_apply (R σ.root), σ.prod_op_apply, List.nil_append] at hv
    simpa using hv
  show (σ.coord.symm (X (R σ.root)) : List L → V) [] = 0
  simp [h0]

end BoundedWordMap

namespace Mesh

variable (M : Mesh n) (up : M.Arc → Prop) (m : ℕ)

/-- The arcs of the ends of a list of pairs. -/
def arcsOf (u : List (M.Arc × M.Arc)) (h : u.length = m) (e : Fin m × Bool) : M.Arc :=
  if e.2 then (u[(e.1 : ℕ)]'(h ▸ e.1.isLt)).2 else (u[(e.1 : ℕ)]'(h ▸ e.1.isLt)).1

/-- The class of a list of `m` pairs of arcs, zero for other lengths. -/
def listClass (u : List (M.Arc × M.Arc)) : ChordSpace ℂ (Skeleton.circles n) m :=
  if h : u.length = m then M.arcsClass up (M.arcsOf m u h) else 0

/-- The classes of words in the pairs, as a functional on words of bounded length. -/
def pairMap : BoundedWordMap M.Pair (ChordSpace ℂ (Skeleton.circles n) m) m where
  toFun w := M.listClass up m (w.map Subtype.val)
  eq_zero w hw := dif_neg (by simp; omega)

variable {M up m}

/-- Interchanging two letters renames the positions. -/
lemma arcsOf_swap {v w : List (M.Arc × M.Arc)} {x y : M.Arc × M.Arc}
    (h : (v ++ x :: y :: w).length = m) (h' : (v ++ y :: x :: w).length = m) {j k : Fin m}
    (hj : (j : ℕ) = v.length) (hk : (k : ℕ) = v.length + 1) :
    (fun e : Fin m × Bool => M.arcsOf m (v ++ x :: y :: w) h (Equiv.swap j k e.1, e.2)) =
      M.arcsOf m (v ++ y :: x :: w) h' := by
  funext ⟨i, s⟩
  have key : (v ++ x :: y :: w)[(Equiv.swap j k i : ℕ)]'(h ▸ (Equiv.swap j k i).isLt) =
      (v ++ y :: x :: w)[(i : ℕ)]'(h' ▸ i.isLt) := by
    rcases lt_trichotomy (i : ℕ) v.length with hi | hi | hi
    · simp [Equiv.swap_apply_of_ne_of_ne (a := j) (b := k) (x := i) (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega)), List.getElem_append_left hi]
    · obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
      simp [hj, hk]
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with hi' | hi'
      · obtain rfl : i = k := Fin.ext (by omega)
        simp [hj, hk]
      · obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = v.length + (d + 2) := ⟨(i : ℕ) - v.length - 2, by omega⟩
        simp [Equiv.swap_apply_of_ne_of_ne (a := j) (b := k) (x := i) (Fin.ne_of_val_ne (by omega))
          (Fin.ne_of_val_ne (by omega)), hd]
  simp only [arcsOf, key]

/-- Changing one letter changes the arcs at its position. -/
lemma arcsOf_middle {v w : List (M.Arc × M.Arc)} {x : M.Arc × M.Arc}
    (h : (v ++ x :: w).length = m) (e : Fin m × Bool) :
    M.arcsOf m (v ++ x :: w) h e =
      if _he : (e.1 : ℕ) = v.length then (if e.2 then x.2 else x.1) else
        if e.2 then ((v ++ w)[if (e.1 : ℕ) < v.length then (e.1 : ℕ) else (e.1 : ℕ) - 1]'(by
          have := e.1.isLt; simp at h ⊢; split_ifs <;> omega)).2
        else ((v ++ w)[if (e.1 : ℕ) < v.length then (e.1 : ℕ) else (e.1 : ℕ) - 1]'(by
          have := e.1.isLt; simp at h ⊢; split_ifs <;> omega)).1 := by
  obtain ⟨i, s⟩ := e
  simp only [arcsOf]
  rcases lt_trichotomy (i : ℕ) v.length with hi | hi | hi
  · simp [hi, hi.ne, List.getElem_append_left hi]
  · simp [hi]
  · obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = v.length + (d + 1) := ⟨(i : ℕ) - v.length - 1, by omega⟩
    simp [hd, show ¬(v.length + (d + 1) < v.length) by omega,
      show v.length + (d + 1) - 1 = v.length + d by omega]

/-- In a list of pairs of different arcs every letter has different arcs. -/
lemma arcsOf_ne {u : List (M.Arc × M.Arc)} (hu : ∀ z ∈ u, z.1 ≠ z.2) (h : u.length = m)
    (i : Fin m) : M.arcsOf m u h (i, false) ≠ M.arcsOf m u h (i, true) := by
  simpa [arcsOf] using hu _ (List.getElem_mem (h ▸ i.isLt))

/-- The two arcs of a letter may be given in either order. -/
lemma listClass_flip {v w : List (M.Arc × M.Arc)} {a b : M.Arc} (hab : a ≠ b)
    (hv : ∀ z ∈ v, z.1 ≠ z.2) (hw : ∀ z ∈ w, z.1 ≠ z.2) :
    M.listClass up m (v ++ (b, a) :: w) = M.listClass up m (v ++ (a, b) :: w) := by
  by_cases h : (v ++ (a, b) :: w).length = m
  swap
  · rw [listClass, listClass, dif_neg h, dif_neg (by simpa using h)]
  rw [listClass, listClass, dif_pos h, dif_pos (by simpa using h)]
  have hu : ∀ z ∈ v ++ (a, b) :: w, z.1 ≠ z.2 := by
    simp only [List.mem_append, List.mem_cons]
    rintro z (hz | rfl | hz)
    exacts [hv z hz, hab, hw z hz]
  rw [← arcsClass_flip (arcsOf_ne hu h) fun i => decide ((i : ℕ) = v.length)]
  congr 1
  funext ⟨i, s⟩
  rw [arcsOf_middle, arcsOf_middle]
  by_cases hi : (i : ℕ) = v.length <;> cases s <;> simp [hi]

/-- Neighbouring letters on four different arcs may be interchanged. -/
lemma listClass_swap {v w : List (M.Arc × M.Arc)} {x y : M.Arc × M.Arc} (hx : x.1 ≠ x.2)
    (hy : y.1 ≠ y.2) (h1 : x.1 ≠ y.1) (h2 : x.1 ≠ y.2) (h3 : x.2 ≠ y.1) (h4 : x.2 ≠ y.2)
    (hv : ∀ z ∈ v, z.1 ≠ z.2) (hw : ∀ z ∈ w, z.1 ≠ z.2) :
    M.listClass up m (v ++ y :: x :: w) = M.listClass up m (v ++ x :: y :: w) := by
  by_cases h : (v ++ x :: y :: w).length = m
  swap
  · rw [listClass, listClass, dif_neg h, dif_neg (by simpa using h)]
  rw [listClass, listClass, dif_pos h, dif_pos (by simpa using h)]
  have hu : ∀ z ∈ v ++ x :: y :: w, z.1 ≠ z.2 := by
    simp only [List.mem_append, List.mem_cons]
    rintro z (hz | rfl | rfl | hz)
    exacts [hv z hz, hx, hy, hw z hz]
  have hlen : v.length + 1 < m := by simp at h; omega
  rw [← arcsOf_swap h (by simpa using h) (j := ⟨v.length, by omega⟩) (k := ⟨v.length + 1, hlen⟩)
    rfl rfl]
  refine arcsClass_swap (arcsOf_ne hu h) rfl fun s s' => ?_
  cases s <;> cases s' <;> simp [arcsOf] <;> assumption

/-- The four-term relation between neighbouring letters. -/
lemma listClass_fourTerm {v w : List (M.Arc × M.Arc)} {a b c : M.Arc} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hv : ∀ z ∈ v, z.1 ≠ z.2) (hw : ∀ z ∈ w, z.1 ≠ z.2) :
    (M.listClass up m (v ++ (a, b) :: (a, c) :: w) -
        M.listClass up m (v ++ (a, c) :: (a, b) :: w)) +
      (M.listClass up m (v ++ (a, b) :: (b, c) :: w) -
        M.listClass up m (v ++ (b, c) :: (a, b) :: w)) = 0 := by
  by_cases h : (v ++ (a, b) :: (a, c) :: w).length = m
  swap
  · simp only [listClass]
    rw [dif_neg h, dif_neg (by simpa using h), dif_neg (by simpa using h),
      dif_neg (by simpa using h)]
    simp
  simp only [listClass]
  rw [dif_pos h, dif_pos (by simpa using h), dif_pos (by simpa using h),
    dif_pos (by simpa using h)]
  have hu : ∀ z ∈ v ++ (a, b) :: (a, c) :: w, z.1 ≠ z.2 := by
    simp only [List.mem_append, List.mem_cons]
    rintro z (hz | rfl | rfl | hz)
    exacts [hv z hz, hab, hac, hw z hz]
  have hlen : v.length + 1 < m := by simp at h; omega
  set j : Fin m := ⟨v.length, by omega⟩
  set k : Fin m := ⟨v.length + 1, hlen⟩
  have hj : M.arcsOf m _ h (j, false) = a ∧ M.arcsOf m _ h (j, true) = b := by
    simp [arcsOf, j]
  have hupd : update (M.arcsOf m _ h) (k, false) (M.arcsOf m _ h (j, true)) =
      M.arcsOf m (v ++ (a, b) :: (b, c) :: w) (by simpa using h) := by
    rw [hj.2]
    have h1 : (v ++ [(a, b)] ++ (a, c) :: w).length = m := by simpa using h
    have h2 : (v ++ [(a, b)] ++ (b, c) :: w).length = m := by simpa using h
    funext ⟨i, s⟩
    have e1 : M.arcsOf m _ h (i, s) = M.arcsOf m _ h1 (i, s) := by simp [arcsOf]
    have e2 : M.arcsOf m (v ++ (a, b) :: (b, c) :: w) (by simpa using h) (i, s) =
        M.arcsOf m _ h2 (i, s) := by simp [arcsOf]
    rw [e2, update_apply, e1, arcsOf_middle h1, arcsOf_middle h2]
    by_cases hi : (i : ℕ) = v.length + 1
    · obtain rfl : i = k := Fin.ext hi
      cases s <;> simp [k]
    · have hik : i ≠ k := fun hh => hi (by rw [hh])
      cases s <;> simp [hi, hik]
  have h4 := arcsClass_fourTerm (up := up) (arcsOf_ne hu h) (j := j) (k := k) rfl
    (by simp [arcsOf, j, k]) (fun s => by
      cases s <;> simp [arcsOf, j, k] <;> first | exact hac.symm | exact hbc.symm)
  rwa [arcsOf_swap h (by simpa using h) (j := j) (k := k) rfl rfl, hupd,
    arcsOf_swap (by simpa using h) (by simpa using h) (j := j) (k := k) rfl rfl] at h4

variable (up) in
/-- Only letters off the two arcs at the critical point where `a` stops are nearer to it than the
position between `v` and `w`. -/
def AvoidsNearer (a : M.Arc) (v w : List (M.Arc × M.Arc)) : Prop :=
  (up a → ∀ z ∈ v, z.1 ≠ a ∧ z.1 ≠ M.next a ∧ z.2 ≠ a ∧ z.2 ≠ M.next a) ∧
    (¬up a → ∀ z ∈ w, z.1 ≠ a ∧ z.1 ≠ M.next a ∧ z.2 ≠ a ∧ z.2 ≠ M.next a)

/-- What is nearer the critical point than the position lies on other arcs. -/
lemma AvoidsNearer.not_nearer {a : M.Arc} {v w : List (M.Arc × M.Arc)} {x : M.Arc × M.Arc}
    (hav : AvoidsNearer up a v w) (h : (v ++ x :: w).length = m) {e : Fin m × Bool}
    (he : M.arcsOf m (v ++ x :: w) h e = a ∨ M.arcsOf m (v ++ x :: w) h e = M.next a) {j : Fin m}
    (hj : (j : ℕ) = v.length) : ¬Nearer up a e.1 j := by
  obtain ⟨i, s⟩ := e
  rintro (⟨hu, hlt⟩ | ⟨hu, hlt⟩)
  · have hi : (i : ℕ) < v.length := hj ▸ hlt
    have := hav.1 hu _ (List.getElem_mem hi)
    simp [arcsOf, List.getElem_append_left hi] at he
    cases s <;> simp_all
  · have hi : v.length < (i : ℕ) := hj ▸ hlt
    obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = v.length + (d + 1) := ⟨(i : ℕ) - v.length - 1, by omega⟩
    have hdw : d < w.length := by have := i.isLt; simp at h; omega
    have := hav.2 hu _ (List.getElem_mem hdw)
    simp [arcsOf, hd] at he
    cases s <;> simp_all

/-- A letter to a third arc slides over a critical point with a change of sign. -/
lemma listClass_slide {v w : List (M.Arc × M.Arc)} {a c : M.Arc} (hup : up (M.next a) ↔ ¬up a)
    (hca : c ≠ a) (hcn : c ≠ M.next a) (hav : AvoidsNearer up a v w)
    (hv : ∀ z ∈ v, z.1 ≠ z.2) (hw : ∀ z ∈ w, z.1 ≠ z.2) :
    M.listClass up m (v ++ (a, c) :: w) + M.listClass up m (v ++ (M.next a, c) :: w) = 0 := by
  by_cases h : (v ++ (a, c) :: w).length = m
  swap
  · rw [listClass, listClass, dif_neg h, dif_neg (by simpa using h), add_zero]
  rw [listClass, listClass, dif_pos h, dif_pos (by simpa using h)]
  have hu : ∀ z ∈ v ++ (a, c) :: w, z.1 ≠ z.2 := by
    simp only [List.mem_append, List.mem_cons]
    rintro z (hz | rfl | hz)
    exacts [hv z hz, hca.symm, hw z hz]
  have hlen : v.length < m := by simp at h; omega
  set j : Fin m := ⟨v.length, hlen⟩
  have key := arcsClass_slide (up := up) (arcsOf_ne hu h) hup (e₀ := (j, false))
    (by simp [arcsOf, j]) (by simpa [arcsOf, j] using hcn) fun e _ he => hav.not_nearer h he rfl
  have hupd : update (M.arcsOf m _ h) (j, false) (M.next a) =
      M.arcsOf m (v ++ (M.next a, c) :: w) (by simpa using h) := by
    funext ⟨i, s⟩
    rw [update_apply, arcsOf_middle, arcsOf_middle]
    by_cases hi : (i : ℕ) = v.length
    · obtain rfl : i = j := Fin.ext hi
      cases s <;> simp [j]
    · have hij : i ≠ j := fun hh => hi (by rw [hh])
      cases s <;> simp [hi, hij]
  rw [← hupd, key, add_neg_cancel]

/-- The letter between the two arcs at a critical point is isolated. -/
lemma listClass_junction {v w : List (M.Arc × M.Arc)} {a : M.Arc} (hup : up (M.next a) ↔ ¬up a)
    (han : a ≠ M.next a) (hav : AvoidsNearer up a v w)
    (hv : ∀ z ∈ v, z.1 ≠ z.2) (hw : ∀ z ∈ w, z.1 ≠ z.2) :
    M.listClass up m (v ++ (a, M.next a) :: w) = 0 := by
  by_cases h : (v ++ (a, M.next a) :: w).length = m
  swap
  · rw [listClass, dif_neg h]
  rw [listClass, dif_pos h]
  have hu : ∀ z ∈ v ++ (a, M.next a) :: w, z.1 ≠ z.2 := by
    simp only [List.mem_append, List.mem_cons]
    rintro z (hz | rfl | hz)
    exacts [hv z hz, han, hw z hz]
  have hlen : v.length < m := by simp at h; omega
  exact arcsClass_eq_zero_of_junction (arcsOf_ne hu h) hup (j := ⟨v.length, hlen⟩)
    (by simp [arcsOf]) (by simp [arcsOf]) fun e he => hav.not_nearer h he rfl

variable (M up m)

open scoped Classical in
/-- The pair of two arcs in the listed order. -/
def pairList (a b : M.Arc) : List M.Pair :=
  if h : M.Precedes a b then [⟨(a, b), h⟩]
  else if h' : M.Precedes b a then [⟨(b, a), h'⟩] else []

open scoped Classical in
/-- The operator of two arcs, zero if they agree. -/
def pairOp (a b : M.Arc) : (M.pairMap up m).Operator :=
  if h : M.Precedes a b then (M.pairMap up m).op ⟨(a, b), h⟩
  else if h' : M.Precedes b a then (M.pairMap up m).op ⟨(b, a), h'⟩ else 0

variable {M up m}

/-- No two arcs precede each other both ways. -/
lemma Precedes.not_swap {a b : M.Arc} (h : M.Precedes a b) : ¬M.Precedes b a := by
  rintro (h' | ⟨e, h'⟩) <;> rcases h with g | ⟨e', g⟩
  · exact lt_asymm h' g
  · exact h'.ne e'.symm
  · exact g.ne e.symm
  · exact lt_asymm h' g

/-- The operator of two arcs is symmetric. -/
lemma pairOp_comm (a b : M.Arc) : M.pairOp up m a b = M.pairOp up m b a := by
  unfold pairOp
  by_cases h : M.Precedes a b
  · simp [h, h.not_swap]
  · by_cases h' : M.Precedes b a <;> simp [h, h']

/-- The operator of an arc with itself vanishes. -/
lemma pairOp_self (a : M.Arc) : M.pairOp up m a a = 0 := by
  have h : ¬M.Precedes a a := fun h => h.not_swap h
  simp [pairOp, h]

/-- The operator of two different arcs is the product over their list. -/
lemma pairOp_eq_prod {a b : M.Arc} (hab : a ≠ b) :
    M.pairOp up m a b = ((M.pairList a b).map (M.pairMap up m).op).prod := by
  rcases M.precedes_or hab with h | h
  · simp [pairOp, pairList, h]
  · simp [pairOp, pairList, h, h.not_swap]

/-- In the class of a word a letter may be given by its arcs in either order. -/
lemma toFun_pairList {a b : M.Arc} (hab : a ≠ b) (x y : List M.Pair) :
    (M.pairMap up m).toFun (x ++ M.pairList a b ++ y) =
      M.listClass up m (x.map Subtype.val ++ (a, b) :: y.map Subtype.val) := by
  have hval : ∀ u : List M.Pair, ∀ z ∈ u.map Subtype.val, z.1 ≠ z.2 := fun u z hz => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
    exact Mesh.Pair.fst_ne_snd M p
  show M.listClass up m _ = _
  rcases M.precedes_or hab with h | h
  · simp [pairList, h]
  · simp [pairList, h, h.not_swap, listClass_flip hab (hval x) (hval y)]

/-- The letters of pairs are pairs of different arcs. -/
lemma val_ne (u : List M.Pair) : ∀ z ∈ u.map Subtype.val, z.1 ≠ z.2 := fun z hz => by
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
  exact Mesh.Pair.fst_ne_snd M p

variable (M up m) in
/-- The operators of the pairs, with the arcs numbered. -/
def arcFamily (i k : Fin (Fintype.card M.Arc)) : (M.pairMap up m).Operator :=
  M.pairOp up m ((Fintype.equivFin M.Arc).symm i) ((Fintype.equivFin M.Arc).symm k)

set_option maxSynthPendingDepth 3 in
/-- The operators of the pairs form an infinitesimal braid family. -/
theorem isInfinitesimalBraidFamily_arcFamily :
    IsInfinitesimalBraidFamily (M.arcFamily up m) := by
  have hne : ∀ {i k : Fin (Fintype.card M.Arc)}, i ≠ k →
      (Fintype.equivFin M.Arc).symm i ≠ (Fintype.equivFin M.Arc).symm k := fun h => by simpa using h
  refine ⟨fun i k => pairOp_comm _ _, fun i => pairOp_self _, ?_, ?_⟩
  · intro i k i' k' h1 h2 h3 h4 h5 h6
    unfold arcFamily
    have n1 := hne h1; have n2 := hne h2; have n3 := hne h3
    have n4 := hne h4; have n5 := hne h5; have n6 := hne h6
    generalize (Fintype.equivFin M.Arc).symm i = a at *
    generalize (Fintype.equivFin M.Arc).symm k = b at *
    generalize (Fintype.equivFin M.Arc).symm i' = c at *
    generalize (Fintype.equivFin M.Arc).symm k' = d at *
    rw [commute_iff_eq, ← sub_eq_zero, pairOp_eq_prod n1, pairOp_eq_prod n2]
    have key := (M.pairMap up m).sum_prod_eq_zero (Finset.univ : Finset (Fin 2)) ![1, -1]
      ![M.pairList a b ++ M.pairList c d, M.pairList c d ++ M.pairList a b] fun v w => ?_
    · simpa [Fin.sum_univ_two, sub_eq_add_neg, neg_one_smul] using key
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, neg_one_smul]
      rw [← sub_eq_add_neg, sub_eq_zero]
      rcases M.precedes_or n2 with h | h <;> rcases M.precedes_or n1 with h' | h' <;>
        simp only [pairList, dif_pos, dif_neg, h, h', h.not_swap, h'.not_swap, not_false_iff] <;>
        simp only [List.cons_append, List.nil_append, List.append_assoc] <;>
        (show M.listClass up m _ = M.listClass up m _) <;>
        simp only [List.map_append, List.map_cons] <;>
        refine (listClass_swap ?_ ?_ ?_ ?_ ?_ ?_ (val_ne v) (val_ne w)).symm <;>
        first | assumption | exact n1.symm | exact n2.symm
  · intro i k l h1 h2 h3
    unfold arcFamily
    have n1 := hne h1; have n2 := hne h2; have n3 := hne h3
    generalize (Fintype.equivFin M.Arc).symm i = a at *
    generalize (Fintype.equivFin M.Arc).symm k = b at *
    generalize (Fintype.equivFin M.Arc).symm l = c at *
    rw [commute_iff_eq, ← sub_eq_zero, pairOp_eq_prod n1, pairOp_eq_prod n2, pairOp_eq_prod n3]
    have key := (M.pairMap up m).sum_prod_eq_zero (Finset.univ : Finset (Fin 4)) ![1, -1, 1, -1]
      ![M.pairList a b ++ M.pairList a c, M.pairList a c ++ M.pairList a b,
        M.pairList a b ++ M.pairList b c, M.pairList b c ++ M.pairList a b] fun v w => ?_
    · simp [Fin.sum_univ_four] at key
      rw [mul_add, add_mul, ← key]
      abel
    · have hv := val_ne (M := M) v
      have hw := val_ne (M := M) w
      have e : ∀ {p q r s : M.Arc}, p ≠ q → r ≠ s →
          (M.pairMap up m).toFun (v ++ (M.pairList p q ++ M.pairList r s) ++ w) =
            M.listClass up m (v.map Subtype.val ++ (p, q) :: (r, s) :: w.map Subtype.val) := by
        intro p q r s hpq hrs
        rw [show v ++ (M.pairList p q ++ M.pairList r s) ++ w =
          v ++ M.pairList p q ++ (M.pairList r s ++ w) by simp, toFun_pairList hpq]
        rcases M.precedes_or hrs with h | h
        · simp [pairList, h]
        · simp only [pairList, h.not_swap, h, dif_neg, dif_pos, not_false_iff, List.cons_append,
            List.nil_append, List.map_cons]
          simpa using listClass_flip (up := up) (m := m) (v := v.map Subtype.val ++ [(p, q)]) hrs
            (fun z hz => by
              rcases List.mem_append.1 hz with hz | hz
              · exact hv z hz
              · rw [List.mem_singleton.1 hz]; exact hpq) hw
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        e n1 n2, e n2 n1, e n1 n3, e n3 n1, one_smul, neg_one_smul]
      have := listClass_fourTerm (up := up) (m := m) n1 n2 n3 hv hw
      rw [← this]
      abel

variable (up m) in
/-- The letters nearer the critical point at the end of `a` that are off its two arcs. -/
def avoiding (a : M.Arc) : Subalgebra ℂ (M.pairMap up m).Operator :=
  Algebra.adjoin ℂ ((M.pairMap up m).op ''
    {p | p.1.1 ≠ a ∧ p.1.1 ≠ M.next a ∧ p.1.2 ≠ a ∧ p.1.2 ≠ M.next a})

/-- Products of the letters of a set span the algebra they generate. -/
lemma mem_avoiding_induction {a : M.Arc} {P : (M.pairMap up m).Operator → Prop}
    (hprod : ∀ u : List M.Pair, (∀ p ∈ u, p.1.1 ≠ a ∧ p.1.1 ≠ M.next a ∧ p.1.2 ≠ a ∧
      p.1.2 ≠ M.next a) → P (u.map (M.pairMap up m).op).prod)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : ℂ) x, P x → P (c • x))
    {X : (M.pairMap up m).Operator} (hX : X ∈ avoiding up m a) : P X := by
  replace hX : X ∈ Subalgebra.toSubmodule (avoiding up m a) := hX
  rw [avoiding, Algebra.adjoin_eq_span] at hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    have hlist : ∀ l : List (M.pairMap up m).Operator,
        (∀ y ∈ l, y ∈ (M.pairMap up m).op ''
          {p | p.1.1 ≠ a ∧ p.1.1 ≠ M.next a ∧ p.1.2 ≠ a ∧ p.1.2 ≠ M.next a}) →
        ∃ u : List M.Pair, (∀ p ∈ u, p.1.1 ≠ a ∧ p.1.1 ≠ M.next a ∧ p.1.2 ≠ a ∧ p.1.2 ≠ M.next a) ∧
          u.map (M.pairMap up m).op = l := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨[], by simp, rfl⟩
      | cons y l ih =>
        intro hy
        obtain ⟨p, hp, rfl⟩ := hy y (by simp)
        obtain ⟨u, hu, rfl⟩ := ih fun z hz => hy z (by simp [hz])
        exact ⟨p :: u, fun q hq => (List.mem_cons.1 hq).elim (fun h => h ▸ hp) (hu q), rfl⟩
    obtain ⟨u, hu, rfl⟩ := hlist l hl
    exact hprod u hu
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

set_option maxSynthPendingDepth 3 in
/-- At a critical point, with only letters off its two arcs nearer to it, the read-off value kills
the letter between the arcs and the sum of the two letters to any other arc. -/
theorem readOff_junction {a c : M.Arc} (hup : up (M.next a) ↔ ¬up a)
    {X Y : (M.pairMap up m).Operator} (hX : up a → X ∈ avoiding up m a)
    (hY : ¬up a → Y ∈ avoiding up m a) :
    (c ≠ a → c ≠ M.next a →
        (M.pairMap up m).readOff (X * (M.pairOp up m a c + M.pairOp up m (M.next a) c) * Y) = 0) ∧
      (M.pairMap up m).readOff (X * M.pairOp up m a (M.next a) * Y) = 0 := by
  have han : a ≠ M.next a := fun h => by rw [← h] at hup; tauto
  have hsum : ∀ S : (M.pairMap up m).Operator, (∀ x y : List M.Pair,
      AvoidsNearer up a (x.map Subtype.val) (y.map Subtype.val) → (M.pairMap up m).readOff
        ((x.map (M.pairMap up m).op).prod * S * (y.map (M.pairMap up m).op).prod) = 0) →
      (M.pairMap up m).readOff (X * S * Y) = 0 := by
    intro S hS
    by_cases hu : up a
    · refine mem_avoiding_induction (P := fun X => (M.pairMap up m).readOff (X * S * Y) = 0)
        (fun u hu' => ?_) (by simp) (fun x y hx hy => by simp [add_mul, hx, hy])
        (fun c x hx => by simp [hx]) (hX hu)
      refine BoundedWordMap.readOff_mul_eq_zero (fun y => ?_) Y
      refine hS u y ⟨fun _ z hz => ?_, fun h => absurd hu h⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact hu' p hp
    · refine mem_avoiding_induction (P := fun Y => (M.pairMap up m).readOff (X * S * Y) = 0)
        (fun u hu' => ?_) (by simp) (fun x y hx hy => by simp [mul_add, hx, hy])
        (fun c x hx => by simp [hx]) (hY hu)
      rw [mul_assoc]
      refine BoundedWordMap.readOff_mul_eq_zero_right (fun x => ?_) X
      rw [← mul_assoc]
      refine hS x u ⟨fun h => absurd h hu, fun _ z hz => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact hu' p hp
  have hread : ∀ (x y : List M.Pair) {p q : M.Arc}, p ≠ q →
      (M.pairMap up m).readOff
          ((x.map (M.pairMap up m).op).prod * M.pairOp up m p q * (y.map (M.pairMap up m).op).prod)
              =
        M.listClass up m (x.map Subtype.val ++ (p, q) :: y.map Subtype.val) := fun x y p q hpq => by
    rw [pairOp_eq_prod hpq, ← List.prod_append, ← List.map_append, ← List.prod_append,
      ← List.map_append, (M.pairMap up m).readOff_prod, toFun_pairList hpq]
  refine ⟨fun hca hcn => hsum _ fun x y hav => ?_, hsum _ fun x y hav => ?_⟩
  · rw [mul_add, add_mul, map_add, hread x y hca.symm, hread x y hcn.symm]
    exact listClass_slide hup hca hcn hav (val_ne x) (val_ne y)
  · rw [hread x y han]
    exact listClass_junction hup han hav (val_ne x) (val_ne y)

end Mesh

end Canon.Kontsevich
