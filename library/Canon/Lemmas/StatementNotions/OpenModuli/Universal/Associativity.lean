/-
Products of three intervals.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.ChainCone
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.SmallDiscs

/-!
# Associativity of the products of intervals

The disc of a block of intervals fed into the disc of the intervals that are left is the disc of all
intervals. So the two products of three intervals are the same disc with two filling systems, and
the cones over them bound their difference.

## Main results

* `StatementNotions.OpenModuli.Universal.isVertex_relationTerm`: a disc feeding another disc.
* `StatementNotions.OpenModuli.Universal.d_discCone_relationSum`: associativity up to a boundary.
-/

open CategoryTheory ChainFactorization Simplicial

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open ChainDGCategory DGSymmetricMonoidalCategory OrientedCategory OrientedSimplicialSet
  FlaggedFamily SurfaceFamily

variable {L : Type u} {K : Type u} [CommRing K] {d : ℤ}

/-- The disc of a block of intervals fed into the disc of the intervals that are left. -/
theorem isVertex_relationTerm {disc : ∀ g : Disc L, (sequence g.source :
    ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶ sequence g.target} (P : List L)
    (hP : 3 ≤ P.length) {r s : ℕ} (h : r + s < P.length) (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length)
    (h₁ : IsVertex pathMarks (fun _ t => s * t.toNat)
      (disc (.mult (block P r s) (length_block P r s h hs))))
    (h₂ : IsVertex pathMarks (fun _ t => (P.length - s) * t.toNat)
      (disc (.mult (outer P r s) (length_outer P r s h hs')))) :
    IsVertex pathMarks (fun _ t => (P.length - 1) * t.toNat)
      (relationTerm disc P hP r s h hs hs') := by
  have e₁ : (arcs (P.take (r + 1))).length = r := by
    rw [length_arcs, List.length_take]
    omega
  have e₂ : (arcs (block P r s)).length = s := by
    rw [length_arcs, length_block_eq P h, Nat.add_sub_cancel]
  let o (k : ℕ) : ℕ := if k ≤ r then k else k + s - 1
  have ho : Function.Injective o := fun k l h => by
    simp only [o] at h
    split_ifs at h <;> omega
  have h5 := (h₁.map (add_right_injective r)).between_comp (c := arcs (P.take (r + 1)))
    (e := arcs (P.drop (r + s))) (((h₂.map ho).of_agree ((agree_same_comp (arcs_outer P r s h)
      _).trans (agree_comp_same _ (span_outer P r s h
        (List.ne_nil_of_length_pos (by have := length_outer P r s h hs'; omega))
          (List.ne_nil_of_length_pos (by omega))))))) fun k t k' t' hk => by
    obtain ⟨j, hj, hj'⟩ : ∃ j ≤ s, endMarks (fun i t => r + pathMarks i t)
        (fun _ t => r + s * t.toNat) k t = r + j := by
      rcases k with k | k
      · have := k.2.trans_eq e₂
        exact ⟨pathMarks k t, by cases t <;> simp [pathMarks] <;> omega, rfl⟩
      · exact ⟨s * t.toNat, by cases t <;> simp, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, o i = r + j := by
      rcases k' with k' | k'
      exacts [⟨_, hk.symm.trans hj'⟩, ⟨_, hk.symm.trans hj'⟩]
    rw [hj', e₁]
    obtain rfl | rfl : j = 0 ∨ j = s := by
      simp only [o] at hi
      split_ifs at hi <;> omega
    · exact ⟨false, by simp, by simp [pathMarks, o]⟩
    · exact ⟨true, by simp, by simp [pathMarks, o]⟩
  refine (h5.of_agree (agree_same_comp _ _)).congr ?_
  rintro (i | i) t
  · simp only [endMarks, Sum.elim_inl, betweenMarks]
    rw [e₁, show (Disc.source (.mult (block P r s) (length_block P r s h hs))).length = s from e₂]
    have := Bool.toNat_le t
    split_ifs <;> dsimp only [pathMarks, o] <;> first | omega | split_ifs <;> omega
  · cases t
    · simp [endMarks, o]
    · simp only [endMarks, o, Sum.elim_inr, Bool.toNat_true, mul_one]
      rw [if_neg (by omega)]
      omega

/-- The relation between the products of three intervals. -/
theorem relationSum_of_length_eq {S : OrientedCategory L} {disc : ∀ g : Disc L, (sequence g.source :
    ChainCategory S K d) ⟶ sequence g.target} {P : List L} (hP : P.length = 4) (h : 3 ≤ P.length) :
    relationSum disc P h = relationTerm disc P h 0 2 (by omega) le_rfl hP.ge -
      relationTerm disc P h 1 2 (by omega) le_rfl hP.ge := by
  obtain ⟨p, Q, rfl⟩ := List.exists_cons_of_length_eq_add_one hP
  obtain ⟨q, r, s, rfl⟩ := List.length_eq_three.1 (Nat.succ_injective hP)
  simp [relationSum, Finset.sum_range_succ, Int.negOnePow_even 2 even_two, sub_eq_add_neg]

/-- The marks of the sides of the intervals of a path determine their order. -/
theorem exists_pathMarks_eq {m n : ℕ} (h : m = n) (e : Fin m ⊕ Fin 1) : ∃ e' : Fin m ⊕ Fin 1,
    endMarks pathMarks (fun _ t => n * t.toNat) e e.isRight =
      endMarks pathMarks (fun _ t => n * t.toNat) e' e'.isLeft := by
  subst h
  have key : ∀ k ≤ m, ∃ e' : Fin m ⊕ Fin 1,
      k = endMarks pathMarks (fun _ t => m * t.toNat) e' e'.isLeft := fun k hk => by
    rcases k with _ | k
    exacts [⟨.inr 0, rfl⟩, ⟨.inl ⟨k, hk⟩, rfl⟩]
  rcases e with i | i
  exacts [key i i.2.le, (key m le_rfl).imp fun _ h => (mul_one m).trans h]

/-- **Associativity**: the difference of the two products of three intervals is the boundary of its
contraction. -/
theorem d_discCone_relationSum {P : List L} (hP : P.length = 4) (h : 3 ≤ P.length) :
    ChainDGCategory.d _ _ (discCone (orientationTheory L) K d _ _
      (relationSum (smallDisc K d) P h)) = relationSum (smallDisc K d) P h := by
  have key : ∀ r (hr : r + 2 < P.length), IsVertex pathMarks (fun _ t => (P.length - 1) * t.toNat)
      (relationTerm (smallDisc K d) P h r 2 hr le_rfl hP.ge) := fun r hr =>
    isVertex_relationTerm P h hr le_rfl hP.ge (isVertex_mult (length_block_eq P hr) _)
      ((congrArg (fun n => IsVertex _ (fun _ t => n * t.toNat) _) (by omega : P.length - 2 = 2)).mpr
        (isVertex_mult ((length_outer_eq P hr one_le_two).trans (by omega)) _))
  obtain ⟨x, hx, ex⟩ := key 0 (by omega)
  obtain ⟨y, hy, ey⟩ := key 1 (by omega)
  have := hx.isPolygon.simplyConnectedSpace
  have := hy.isPolygon.simplyConnectedSpace
  let x' : FlaggedFamily (orientationTheory L) (openBoundary (arcs P))
    (openBoundary (Disc.mult P h).target) 0 (Fin (0 + 1)) := ⟨x.surface, x.orientation,
      fun _ => x.surface.leastArcs, fun _ => isFilling_leastArcs, fun _ _ _ => le_rfl⟩
  let y' : FlaggedFamily (orientationTheory L) (openBoundary (arcs P))
    (openBoundary (Disc.mult P h).target) 0 (Fin (0 + 1)) := ⟨y.surface, y.orientation,
      fun _ => y.surface.leastArcs, fun _ => isFilling_leastArcs, fun _ _ _ => le_rfl⟩
  have hx' : x'.IsDisc (endMarks pathMarks fun _ t => (P.length - 1) * t.toNat) :=
    ⟨hx.isPolygon, hx.isStandard⟩
  have hy' : y'.IsDisc (endMarks pathMarks fun _ t => (P.length - 1) * t.toNat) :=
    ⟨hy.isPolygon, hy.isStandard⟩
  have e : flagClass (α := seqBoundary _) (β := seqBoundary _) x' =
      flagClass (α := seqBoundary _) (β := seqBoundary _) y' := by
    have hn : Nonempty (Fin (seqBoundary (arcs P)).1.numOpen ⊕
        Fin (seqBoundary (Disc.mult P h).target).1.numOpen) := ⟨.inr (0 : Fin 1)⟩
    exact flagClass_eq.2 (hx'.joined hy' (hx.isPolygon.next_eq_of_marks hy.isPolygon
      (exists_pathMarks_eq (length_arcs P))) (fun _ => rfl) fun _ => rfl)
  rw [relationSum_of_length_eq hP h, ex, ey]
  have h1 := d_discCone_vertex (T := orientationTheory L) (K := K) (d := d) (a := arcs P)
    (b := (Disc.mult P h).target) (v := x) (w := x') rfl rfl rfl
  have h2 := d_discCone_vertex (T := orientationTheory L) (K := K) (d := d) (a := arcs P)
    (b := (Disc.mult P h).target) (v := y) (w := y') rfl rfl rfl
  rw [map_sub, map_sub]
  refine (congrArg₂ (· - ·) h1 h2).trans ?_
  rw [e]
  exact sub_sub_sub_cancel_right _ _ _

end StatementNotions.OpenModuli.Universal
