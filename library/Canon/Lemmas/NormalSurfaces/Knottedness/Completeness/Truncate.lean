/-
Truncation of opened bridges keeps a stage useful.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateContract
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateQuad
import Mathlib.Data.Prod.Lex

/-!
# Truncation keeps useful

A disc in a truncated stage that returns to an edge of a new lake or runs round one of its corners
is moved over it, crossing the marks no more often and with fewer points on the long edges or in
all. One that runs from a short edge to the other is moved over both corners at one end, so that
its points on short edges come nearer to the end of the chain of bridges. What is left is straight,
and so a disc of the stage before the truncation.

## Main results

* `PatternedComplex.IsUseful.truncateSeamed`: truncation of opened bridges keeps useful.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Long edges are told apart by their bridges. -/
theorem truncEquiv_side_eq_iff {E : Fin C.size → Bool} {h k : {d // E d = true}} :
    truncEquiv E (.side h) = truncEquiv E (.side k) ↔ h.1 = k.1 := by
  simp [Subtype.ext_iff]

/-- Short edges are told apart by their bridges. -/
theorem truncEquiv_across_eq_iff {E : Fin C.size → Bool} {h k : {d // E d = true}} :
    truncEquiv E (.across h) = truncEquiv E (.across k) ↔ h.1 = k.1 := by
  simp [Subtype.ext_iff]

/-- Two disjoint losses of a pair against two gains of one point. -/
theorem eq_of_add_pair_eq {r p : ℕ} {A B X Y : Prop} {_ : Decidable A} {_ : Decidable B}
    {_ : Decidable X} {_ : Decidable Y}
    (h : r + (if A then 2 else 0) + (if B then 2 else 0) =
      p + ((if Y then 1 else 0) + if X then 1 else 0))
    (hA : ¬ A) (hB : B ↔ X ∨ Y) (hXY : ¬ (X ∧ Y)) :
    r + ((if X then 1 else 0) + if Y then 1 else 0) = p := by
  by_cases hX : X <;> by_cases hY : Y <;> simp_all

/-- The loss of a pair where an equivalent condition holds. -/
theorem add_two_mul_ite_eq {r p : ℕ} {A X : Prop} {_ : Decidable A} [Decidable X]
    (h : r + (if A then 2 else 0) = p) (hA : A ↔ X) :
    r + 2 * (if X then 1 else 0) = p := by
  subst h
  by_cases hX : X <;> simp [hX, hA]

/-- No loss where the condition fails. -/
theorem eq_of_add_ite_false {r p : ℕ} {A : Prop} {_ : Decidable A}
    (h : r + (if A then 2 else 0) = p) (hA : ¬ A) : r = p := by
  rwa [if_neg hA, Nat.add_zero] at h

/-- **The weight by ranks drops** when the points of an edge and its mate move to those after
them, toward the end of the chain. -/
theorem IsTruncatable.sum_mul_rank_lt (hE : C.IsTruncatable C.openBridge) {r : Fin C.size → ℕ}
    (hr : ∀ d, C.openBridge d = true → C.openBridge (C.glue d) = true → r (C.flip (C.glue d)) < r d)
    {e : {d // C.openBridge d = true}} (he : r e.1 ≤ r (C.flip e.1))
    {fR fP : {d // C.openBridge d = true} → ℕ}
    (hA : ∀ h, fR h + ((if h.1 = e.1 then 1 else 0) + if h.1 = C.flip e.1 then 1 else 0) =
      fP h + ((if h.1 = C.flip (C.glue e.1) then 1 else 0) +
        if h.1 = C.glue e.1 then 1 else 0)) :
    ∑ k, fR k * (min (r k.1) (r (C.flip k.1)) + 1) <
      ∑ k, fP k * (min (r k.1) (r (C.flip k.1)) + 1) := by
  classical
  let φ : Fin C.size → ℕ := fun d => min (r d) (r (C.flip d)) + 1
  show ∑ k, fR k * φ k.1 < ∑ k, fP k * φ k.1
  have hsum : ∀ {d : Fin C.size} (hd : C.openBridge d = true),
      ∑ k : {x // C.openBridge x = true}, (if k.1 = d then 1 else 0) * φ k.1 = φ d := by
    intro d hd
    rw [Finset.sum_eq_single (⟨d, hd⟩ : {x // C.openBridge x = true})] <;>
      simp +contextual [Subtype.ext_iff]
  have hfe : φ (C.flip e.1) = φ e.1 := by simp only [φ, C.flip_flip, min_comm]
  have heq : ∑ k : {d // C.openBridge d = true}, fR k * φ k.1 + (φ e.1 + φ e.1) =
      ∑ k : {d // C.openBridge d = true}, fP k * φ k.1 +
      (∑ k : {x // C.openBridge x = true},
          (if k.1 = C.flip (C.glue e.1) then 1 else 0) * φ k.1 +
        ∑ k : {x // C.openBridge x = true}, (if k.1 = C.glue e.1 then 1 else 0) * φ k.1) := by
    rw [show φ e.1 + φ e.1 = φ e.1 + φ (C.flip e.1) by rw [hfe], ← hsum e.2,
      ← hsum ((hE.flip e.1).trans e.2)]
    simp only [← Finset.sum_add_distrib, ← Nat.add_mul]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * φ k.1) (hA k)
  by_cases hg : C.openBridge (C.glue e.1) = true
  · rw [hsum ((hE.flip _).trans hg), hsum hg] at heq
    have := hr e.1 e.2 hg
    simp only [φ, C.flip_flip] at heq ⊢
    omega
  · have h0 : ∀ d, C.openBridge d ≠ true →
        ∑ k : {x // C.openBridge x = true}, (if k.1 = d then 1 else 0) * φ k.1 = 0 :=
      fun d hd => Finset.sum_eq_zero fun k _ => by
        rw [if_neg fun h : k.1 = d => hd (h ▸ k.2), Nat.zero_mul]
    rw [h0 _ fun h => hg ((hE.flip _).symm.trans h), h0 _ hg] at heq
    simp only [φ] at heq ⊢
    omega

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge)
  (hend : ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
    C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued)
  {P : (C.truncateSeamed hE).Pattern} (hP : P.IsDisc)
include hC hend hP

/-- **An arc from a long edge to the short one after it is moved over the corner.** -/
theorem exists_move_side_across (e : {d // C.openBridge d = true}) {a : Point P.count}
    (ha : a.1 = truncEquiv _ (.across e)) (ha₀ : a.2.1 = 0)
    (harc : (P.arc a).1 = truncEquiv _ (.side e))
    (hlast : (P.arc a).2.1 + 1 = P.count (truncEquiv _ (.side e))) :
    P.HasTrivialBoundary ∨ ∃ R : (C.truncateSeamed hE).Pattern, R.IsDisc ∧
      (R.HasTrivialBoundary → P.HasTrivialBoundary) ∧ R.crossings ≤ P.crossings ∧
      ∀ h : {d // C.openBridge d = true}, R.count (truncEquiv _ (.side h)) +
          ((if h.1 = e.1 then 1 else 0) + if h.1 = C.glue e.1 then 1 else 0) =
        P.count (truncEquiv _ (.side h)) := by
  obtain ⟨-, -, -, -, hsep, hreg, hlinks, -⟩ := hC.invariants_truncateSeamed hE
  obtain ⟨m, hm⟩ := hC.exists_marks_across hE e
  have hk : ∀ h, (C.truncateSeamed hE).kind (truncEquiv _ (.across h)) = .lake := fun h =>
    truncateSeamed_kind hE _
  have hpos : 0 < P.count (truncEquiv _ (.across e)) := by
    have := a.2.2
    have := congrArg P.count ha
    omega
  rcases hP.exists_moveOverCorner hsep hreg hlinks (hk e) hm hpos ha ha₀ (hE.next_side e)
      (fun e' => absurd ((truncEquiv _).injective e') (by simp))
      (fun e' => hC.boundaryMate_across_ne_side hE e e e'.symm) harc hlast with
    h | ⟨R, hR, htr, hcount⟩
  · exact Or.inl h
  refine Or.inr ⟨R, hR, htr, Pattern.crossings_le_of_count_vertexLow hsep hm
    ⟨hC.mark_truncateSeamed_across hE e, hk e⟩ (fun d _ hd => ?_), fun h => ?_⟩
  · have := hcount d hd
    omega
  have h₁ := hcount (truncEquiv _ (.side h)) (truncateSeamed_kind hE _)
  rw [hC.vertexLow_across_side hE hend e h] at h₁
  have n₁ : ¬ (truncEquiv C.openBridge (.side h) = truncEquiv _ (.across e) ∨
      truncEquiv C.openBridge (.side h) =
        (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.across e))) := fun e' =>
    e'.elim (fun e' => absurd ((truncEquiv _).injective e') (by simp))
      fun e' => hC.boundaryMate_across_ne_side hE e h e'.symm
  have n₂ : (truncEquiv C.openBridge (.side h) = truncEquiv _ (.side e) ∨
      truncEquiv C.openBridge (.side h) =
        (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.side e))) ↔
      h.1 = e.1 ∨ h.1 = C.glue e.1 :=
    or_congr truncEquiv_side_eq_iff (eq_comm.trans (hC.boundaryMate_side_eq_iff hE e h))
  exact eq_of_add_pair_eq h₁ n₁ n₂ fun h' => (C.glue_ne_iff e.1).2 (hE.kind _ e.2)
    (h'.2.symm.trans h'.1)

/-- **An arc from a short edge to the long one after it is moved over the corner.** -/
theorem exists_move_across_side (u : {d // C.openBridge d = true}) {a : Point P.count}
    (ha : a.1 = truncEquiv _ (.side u)) (ha₀ : a.2.1 = 0)
    (harc : (P.arc a).1 = truncEquiv _ (.across ⟨C.flip u.1, (hE.flip u.1).trans u.2⟩))
    (hlast : (P.arc a).2.1 + 1 =
      P.count (truncEquiv _ (.across ⟨C.flip u.1, (hE.flip u.1).trans u.2⟩))) :
    P.HasTrivialBoundary ∨ ∃ R : (C.truncateSeamed hE).Pattern, R.IsDisc ∧
      (R.HasTrivialBoundary → P.HasTrivialBoundary) ∧ R.crossings ≤ P.crossings ∧
      (∀ h : {d // C.openBridge d = true}, R.count (truncEquiv _ (.side h)) +
          ((if h.1 = u.1 then 1 else 0) + if h.1 = C.glue u.1 then 1 else 0) =
        P.count (truncEquiv _ (.side h))) ∧
      ∀ h : {d // C.openBridge d = true}, R.count (truncEquiv _ (.across h)) +
          (if h.1 = C.flip u.1 then 1 else 0) =
        P.count (truncEquiv _ (.across h)) + if h.1 = C.glue u.1 then 1 else 0 := by
  obtain ⟨-, -, -, -, hsep, hreg, hlinks, -⟩ := hC.invariants_truncateSeamed hE
  obtain ⟨m, hm⟩ := hC.exists_marks_side hE u
  set e : {d // C.openBridge d = true} := ⟨C.flip u.1, (hE.flip u.1).trans u.2⟩
  have hk : ∀ h, (C.truncateSeamed hE).kind (truncEquiv _ (.across h)) = .lake := fun h =>
    truncateSeamed_kind hE _
  have hnext : (C.truncateSeamed hE).next (truncEquiv _ (.across e)) = truncEquiv _ (.side u) :=
    (hE.next_across e).trans (congrArg _ (congrArg TruncDart.side (Subtype.ext (C.flip_flip _))))
  have hpos : 0 < P.count (truncEquiv _ (.back e)) := by
    rw [Pattern.count_back]
    omega
  rcases hP.exists_moveOverCorner hsep hreg hlinks (truncateSeamed_kind hE (.side u)) hm hpos ha
      ha₀ hnext (fun e' => absurd ((truncEquiv _).injective e') (by simp))
      (fun e' => hC.boundaryMate_side_ne_across hE u e e'.symm) harc hlast with
    h | ⟨R, hR, htr, hcount⟩
  · exact Or.inl h
  refine Or.inr ⟨R, hR, htr, Pattern.crossings_le_of_count_vertexLow hsep hm
    ⟨hC.mark_truncateSeamed_across hE e, hk e⟩ (fun d _ hd => ?_), fun h => ?_, fun h => ?_⟩
  · have := hcount d hd
    omega
  · have h₁ := hcount (truncEquiv _ (.side h)) (truncateSeamed_kind hE _)
    rw [hC.vertexLow_side_side hE hend u h] at h₁
    have n₁ : (truncEquiv C.openBridge (.side h) = truncEquiv _ (.side u) ∨
        truncEquiv C.openBridge (.side h) =
          (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.side u))) ↔
        h.1 = u.1 ∨ h.1 = C.glue u.1 :=
      or_congr truncEquiv_side_eq_iff (eq_comm.trans (hC.boundaryMate_side_eq_iff hE u h))
    have n₂ : ¬ (truncEquiv C.openBridge (.side h) = truncEquiv _ (.across e) ∨
        truncEquiv C.openBridge (.side h) =
          (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.across e))) := fun e' =>
      e'.elim (fun e' => absurd ((truncEquiv _).injective e') (by simp))
        fun e' => hC.boundaryMate_across_ne_side hE e h e'.symm
    exact eq_of_add_pair_eq ((Nat.add_right_comm _ _ _).trans (h₁.trans
      (congrArg _ (Nat.add_comm _ _)))) n₂ n₁
      fun h' => (C.glue_ne_iff u.1).2 (hE.kind _ u.2) (h'.2.symm.trans h'.1)
  · have h₁ := hcount (truncEquiv _ (.across h)) (hk h)
    rw [hC.vertexLow_side_across hE hend u h] at h₁
    have n₁ : ¬ (truncEquiv C.openBridge (.across h) = truncEquiv _ (.side u) ∨
        truncEquiv C.openBridge (.across h) =
          (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.side u))) := fun e' =>
      e'.elim (fun e' => absurd ((truncEquiv _).injective e') (by simp))
        fun e' => hC.boundaryMate_side_ne_across hE u h e'.symm
    have n₂ : (truncEquiv C.openBridge (.across h) = truncEquiv _ (.across e) ∨
        truncEquiv C.openBridge (.across h) =
          (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.across e))) ↔
        h.1 = C.flip u.1 := by
      rw [hC.boundaryMate_truncEquiv_across hE e, truncEquiv_across_eq_iff]
      exact or_iff_left fun e' => absurd ((truncEquiv _).injective e') (by simp)
    have := add_two_mul_ite_eq
      (eq_of_add_ite_false ((Nat.add_right_comm _ _ _).trans h₁) n₁) n₂
    omega

/-- **An arc between the two short edges of a new lake is moved over both corners at one end.** -/
theorem exists_move_across (e : {d // C.openBridge d = true}) {a : Point P.count}
    (ha : a.1 = truncEquiv _ (.across e)) (ha₀ : a.2.1 = 0)
    (harc : (P.arc a).1 = truncEquiv _ (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩))
    (hone : P.count (truncEquiv _ (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) = 1)
    (hside : P.count (truncEquiv _ (.side e)) = 0) :
    P.HasTrivialBoundary ∨ ∃ R : (C.truncateSeamed hE).Pattern, R.IsDisc ∧
      (R.HasTrivialBoundary → P.HasTrivialBoundary) ∧ R.crossings ≤ P.crossings ∧
      (∀ h : {d // C.openBridge d = true},
        R.count (truncEquiv _ (.side h)) = P.count (truncEquiv _ (.side h))) ∧
      ∀ h : {d // C.openBridge d = true}, R.count (truncEquiv _ (.across h)) +
          ((if h.1 = e.1 then 1 else 0) + if h.1 = C.flip e.1 then 1 else 0) =
        P.count (truncEquiv _ (.across h)) +
          ((if h.1 = C.flip (C.glue e.1) then 1 else 0) + if h.1 = C.glue e.1 then 1 else 0) := by
  obtain ⟨-, -, -, -, hsep, hreg, hlinks, -⟩ := hC.invariants_truncateSeamed hE
  obtain ⟨m, hm⟩ := hC.exists_marks_across hE e
  set f : {d // C.openBridge d = true} := ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩
  have hk : ∀ h, (C.truncateSeamed hE).kind (truncEquiv _ (.across h)) = .lake := fun h =>
    truncateSeamed_kind hE _
  have hpos : 0 < P.count (truncEquiv _ (.across e)) := by
    have := a.2.2
    have := congrArg P.count ha
    omega
  have hmate := hC.boundaryMate_truncEquiv_across hE e
  rcases hP.exists_moveOverVertex hsep hreg hlinks (hk e) hm hpos ha ha₀ with
    h | ⟨Q, hQ, htr, hcount, harcQ⟩
  · exact Or.inl h
  have hS : ∀ h : {d // C.openBridge d = true}, Q.count (truncEquiv _ (.side h)) =
      P.count (truncEquiv _ (.side h)) +
        ((if h.1 = C.glue e.1 then 1 else 0) + if h.1 = e.1 then 1 else 0) := fun h => by
    have h₁ := hcount (truncEquiv _ (.side h)) (truncateSeamed_kind hE _)
    rw [hC.vertexLow_across_side hE hend e h, if_neg fun e' => e'.elim
      (fun e' => absurd ((truncEquiv _).injective e') (by simp))
      fun e' => hC.boundaryMate_across_ne_side hE e h e'.symm] at h₁
    exact h₁
  have hX : ∀ h : {d // C.openBridge d = true}, Q.count (truncEquiv _ (.across h)) +
      2 * (if h.1 = e.1 then 1 else 0) = P.count (truncEquiv _ (.across h)) +
        ((if h.1 = e.1 then 1 else 0) + if h.1 = C.flip (C.glue e.1) then 1 else 0) := fun h => by
    have h₁ := hcount (truncEquiv _ (.across h)) (hk h)
    have n₁ : (truncEquiv C.openBridge (.across h) = truncEquiv _ (.across e) ∨
        truncEquiv C.openBridge (.across h) =
          (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.across e))) ↔ h.1 = e.1 := by
      rw [hmate, truncEquiv_across_eq_iff]
      exact or_iff_left fun e' => absurd ((truncEquiv _).injective e') (by simp)
    rw [hC.vertexLow_across_across hE hend e h] at h₁
    exact add_two_mul_ite_eq h₁ n₁
  have hQe : Q.count (truncEquiv _ (.side e)) = 1 := by
    have h₁ := hS e
    rw [hside, if_neg ((C.glue_ne_iff e.1).2 (hE.kind _ e.2)).symm, if_pos rfl] at h₁
    exact h₁
  have hQf : Q.count (truncEquiv _ (.across f)) = 1 := by
    have h₁ := hX f
    rw [hone, if_neg (show f.1 ≠ e.1 from C.flip_ne _),
      if_neg (show f.1 ≠ C.flip (C.glue e.1) from
        fun e' => (C.glue_ne_iff e.1).2 (hE.kind _ e.2) (C.flip.injective e').symm)] at h₁
    omega
  let q : Point Q.count := ⟨truncEquiv _ (.side e), ⟨0, by omega⟩⟩
  have hfe : (truncEquiv C.openBridge (.across f)) ≠ truncEquiv _ (.across e) := fun e' =>
    C.flip_ne e.1 (truncEquiv_across_eq_iff.1 e')
  obtain ⟨hq₁, -⟩ := harcQ q (hE.next_side e)
    (fun e' => absurd ((truncEquiv _).injective e') (by simp))
    (fun e' => hC.boundaryMate_across_ne_side hE e e e'.symm)
    (fun e' => hfe (harc.symm.trans e'))
    (fun e' => by
      have := harc.symm.trans (e'.trans hmate)
      exact absurd ((truncEquiv _).injective this) (by simp))
    (by show 0 + 1 = Q.count (truncEquiv _ (.side e)); omega)
  rw [harc] at hq₁
  rcases hC.exists_move_across_side hE hend hQ e (a := q) rfl rfl hq₁ (by
      have := (Q.arc q).2.2
      have := (congrArg Q.count hq₁).trans hQf
      show _ + 1 = Q.count (truncEquiv _ (.across f))
      omega) with h | ⟨R, hR, htr', hcr, hS', hX'⟩
  · exact Or.inl (htr h)
  refine Or.inr ⟨R, hR, fun h => htr (htr' h), hcr.trans ?_, fun h => ?_, fun h => ?_⟩
  · refine Pattern.crossings_le_of_count_vertexLow hsep hm
      ⟨hC.mark_truncateSeamed_across hE e, hk e⟩ fun d _ hd => ?_
    exact (hcount d hd).le
  · have := hS h
    have := hS' h
    omega
  · have h₁ := hX h
    have h₂ := hX' h
    omega

omit hC hend hP in
/-- Of the two short edges of a new lake, one is at the end of the lower rank. -/
theorem exists_lower_end (r : Fin C.size → ℕ) (e₀ : {d // C.openBridge d = true})
    (hone : P.count (truncEquiv _ (.across e₀)) = 1)
    (hn : P.count (truncEquiv _ (.across ⟨C.flip e₀.1, (hE.flip e₀.1).trans e₀.2⟩)) =
      P.count (truncEquiv _ (.across e₀)))
    (hs : P.count (truncEquiv _ (.side e₀)) = 0)
    (hs' : P.count (truncEquiv _ (.side ⟨C.flip e₀.1, (hE.flip e₀.1).trans e₀.2⟩)) = 0)
    (harc : ∀ p : Point P.count, p.1 = truncEquiv _ (.across e₀) →
      (P.arc p).1 = truncEquiv _ (.across ⟨C.flip e₀.1, (hE.flip e₀.1).trans e₀.2⟩)) :
    ∃ e : {d // C.openBridge d = true},
      r e.1 ≤ r (C.flip e.1) ∧ P.count (truncEquiv _ (.across e)) = 1 ∧
      P.count (truncEquiv _ (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) = 1 ∧
      P.count (truncEquiv _ (.side e)) = 0 ∧
      ∀ p : Point P.count, p.1 = truncEquiv _ (.across e) →
      (P.arc p).1 = truncEquiv _ (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩) := by
  set f₀ : {d // C.openBridge d = true} := ⟨C.flip e₀.1, (hE.flip e₀.1).trans e₀.2⟩
  have hpos : 0 < P.count (truncEquiv _ (.across e₀)) := by omega
  by_cases h : r e₀.1 ≤ r (C.flip e₀.1)
  · exact ⟨e₀, h, hone, hn.trans hone, hs, harc⟩
  have hf : (⟨C.flip f₀.1, (hE.flip f₀.1).trans f₀.2⟩ : {d // C.openBridge d = true}) =
      e₀ :=
    Subtype.ext (C.flip_flip e₀.1)
  refine ⟨f₀, by
      show r (C.flip e₀.1) ≤ r (C.flip (C.flip e₀.1))
      rw [C.flip_flip]
      omega,
    hn.trans hone, by rw [hf]; exact hone, hs', fun p hp => ?_⟩
  rw [hf]
  let a₀ : Point P.count := ⟨truncEquiv _ (.across e₀), ⟨0, hpos⟩⟩
  have h₁ := harc a₀ rfl
  have e' : P.arc a₀ = p := Point.ext_val (h₁.trans hp.symm) (by
    have := (P.arc a₀).2.2
    have := congrArg P.count h₁
    have := p.2.2
    have := congrArg P.count hp
    omega)
  rw [← e', P.arc_arc]

omit hend hP in
/-- Two short edges of a new lake with as many points have one each under at most three
crossings. -/
theorem count_across_eq_one (hcr : P.crossings ≤ 3) (e : {d // C.openBridge d = true})
    (hpos : 0 < P.count (truncEquiv _ (.across e)))
    (hn : P.count (truncEquiv _ (.across ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) =
      P.count (truncEquiv _ (.across e))) :
    P.count (truncEquiv _ (.across e)) = 1 := by
  set f : {d // C.openBridge d = true} := ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩
  let S : Finset (Fin (truncSize C.openBridge)) := {truncEquiv _ (.across e),
    truncEquiv _ (.back e), truncEquiv _ (.across f), truncEquiv _ (.back f)}
  have hS : ∀ d ∈ S, (C.truncateSeamed hE).mark d = true ∧
      (C.truncateSeamed hE).kind d = .lake := by
    have h : ∀ g : {d // C.openBridge d = true},
        ((C.truncateSeamed hE).mark (truncEquiv _ (.across g)) = true ∧
          (C.truncateSeamed hE).kind (truncEquiv _ (.across g)) = .lake) ∧
        ((C.truncateSeamed hE).mark (truncEquiv _ (.back g)) = true ∧
          (C.truncateSeamed hE).kind (truncEquiv _ (.back g)) = .lake) := fun g =>
      ⟨⟨hC.mark_truncateSeamed_across hE g, truncateSeamed_kind hE _⟩,
        (truncateSeamed_mark hE _).trans (decide_eq_true (hC.kind_third _ g.2)),
        (truncateSeamed_kind hE _).trans (hC.kind_third _ g.2)⟩
    exact Finset.forall_mem_insert .. |>.2 ⟨(h e).1, Finset.forall_mem_insert .. |>.2 ⟨(h e).2,
      Finset.forall_mem_insert .. |>.2
        ⟨(h f).1, fun d hd => Finset.mem_singleton.1 hd ▸ (h f).2⟩⟩⟩
  have hne : e ≠ f := fun e' => C.flip_ne e.1 (congrArg Subtype.val e').symm
  have h₁ : ∑ d ∈ S, P.count d = P.count (truncEquiv _ (.across e)) +
      (P.count (truncEquiv _ (.back e)) + (P.count (truncEquiv _ (.across f)) +
        P.count (truncEquiv _ (.back f)))) :=
    (Finset.sum_insert (by simp [hne])).trans (congrArg _ ((Finset.sum_insert
      (by simp [hne])).trans (congrArg _ ((Finset.sum_insert (by simp)).trans
        (congrArg _ (Finset.sum_singleton _ _))))))
  have h₂ : (∑ d ∈ S, P.count d) / 2 ≤ 3 := le_trans
    (Nat.div_le_div_right (Finset.sum_le_sum_of_subset (fun d hd =>
      (@Finset.mem_filter _ _ (_) _ d).2 ⟨Finset.mem_univ _, hS d hd⟩))) hcr
  rw [h₁, Pattern.count_back, Pattern.count_back, hn] at h₂
  omega

end IsOpenedStage

/-- **Truncation of opened bridges keeps a stage useful.** -/
theorem IsUseful.truncateSeamed (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge)
    (hend : ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
      C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued)
    (hu : C.IsUseful) : (C.truncateSeamed hE).IsUseful := by
  classical
  obtain ⟨r, hr⟩ := hE.exists_rank
  obtain ⟨-, -, -, -, hsep, -⟩ := hC.invariants_truncateSeamed hE
  let φ : Fin C.size → ℕ := fun d => min (r d) (r (C.flip d)) + 1
  let A : (C.truncateSeamed hE).Pattern → ℕ := fun P =>
    ∑ e : {d // C.openBridge d = true}, P.count (truncEquiv _ (.side e))
  let B : (C.truncateSeamed hE).Pattern → ℕ := fun P =>
    ∑ e : {d // C.openBridge d = true}, P.count (truncEquiv _ (.across e)) * φ e.1
  let μ : (C.truncateSeamed hE).Pattern → ℕ ×ₗ (ℕ ×ₗ ℕ) := fun P =>
    toLex (A P, toLex (B P, ∑ d, P.count d))
  intro P
  induction P using (InvImage.wf μ wellFounded_lt).induction with | _ P ih => ?_
  intro hP hcr
  have hnext : ∀ R, A R < A P → μ R < μ P := fun R h => Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  rcases P.return_or_corner_or_across_or_isStraight with ⟨p, q, ⟨e, hpe⟩, hd, hi, harc⟩ |
    ⟨p, q, ⟨e, hpe⟩, hlast, hq, hq₀, harc⟩ | ⟨e₀, hpos, hn, hs, hs', harc⟩ | hs
  · -- a return
    have hk : (C.truncateSeamed hE).kind p.1 = .lake := by
      rcases hpe with h | h <;> rw [h] <;> exact truncateSeamed_kind hE _
    rcases hP.exists_removePair hsep hd hi hk harc with h | ⟨R, hR, hrem, htr⟩
    · exact h
    refine htr (ih R (Prod.Lex.toLex_lt_toLex.2 ?_) hR ?_)
    · have hA : A R ≤ A P := Finset.sum_le_sum fun e _ => hrem.count_le _
      have hB : B R ≤ B P := Finset.sum_le_sum fun e _ => Nat.mul_le_mul_right _ (hrem.count_le _)
      have hT : ∑ d, R.count d < ∑ d, P.count d := by
        refine Finset.sum_lt_sum (fun d _ => hrem.count_le d) ⟨p.1, Finset.mem_univ _, ?_⟩
        have := hrem.count_lake p.1 hk
        rw [if_pos (Or.inl rfl)] at this
        omega
      rcases hA.lt_or_eq with h | h
      · exact Or.inl h
      refine Or.inr ⟨h, Prod.Lex.toLex_lt_toLex.2 ?_⟩
      rcases hB.lt_or_eq with h' | h'
      exacts [Or.inl h', Or.inr ⟨h', hT⟩]
    · refine le_trans (Nat.div_le_div_right (Finset.sum_le_sum fun d _ => hrem.count_le d)) hcr
  · -- a corner
    have ha : P.arc q = p := by rw [← harc, P.arc_arc]
    have hlast' : (P.arc q).2.1 + 1 = P.count p.1 := by rw [ha]; exact hlast
    rcases hpe with h | h
    · rcases hC.exists_move_side_across hE hend hP e
          (a := q) (hq.trans ((congrArg _ h).trans (hE.next_side e))) hq₀
          ((congrArg Sigma.fst ha).trans h) (by rw [← h]; exact hlast') with
        h | ⟨R, hR, htr, hcR, hS⟩
      · exact h
      refine htr (ih R (hnext R ?_) hR (hcR.trans hcr))
      refine Finset.sum_lt_sum (fun k _ => by have := hS k; omega) ⟨e, Finset.mem_univ _, ?_⟩
      have := hS e
      rw [if_pos rfl] at this
      omega
    · set u : {d // C.openBridge d = true} := ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩
      have he : (⟨C.flip u.1, (hE.flip u.1).trans u.2⟩ : {d // C.openBridge d = true}) = e :=
        Subtype.ext (C.flip_flip e.1)
      rcases hC.exists_move_across_side hE hend hP u
          (a := q) (hq.trans ((congrArg _ h).trans (hE.next_across e))) hq₀
          (by rw [he]; exact (congrArg Sigma.fst ha).trans h)
          (by rw [he, ← h]; exact hlast') with h | ⟨R, hR, htr, hcR, hS, -⟩
      · exact h
      refine htr (ih R (hnext R ?_) hR (hcR.trans hcr))
      refine Finset.sum_lt_sum (fun k _ => by have := hS k; omega) ⟨u, Finset.mem_univ _, ?_⟩
      have := hS u
      rw [if_pos rfl] at this
      omega
  · -- from one short edge to the other
    have hone := hC.count_across_eq_one hE hcr e₀ hpos hn
    -- the end with the lower rank
    obtain ⟨e, he, hX, hX', hSe, harc'⟩ :=
      IsOpenedStage.exists_lower_end hE r e₀ hone hn hs hs' harc
    let a : Point P.count := ⟨truncEquiv _ (.across e), ⟨0, by omega⟩⟩
    rcases hC.exists_move_across hE hend hP e (a := a) rfl rfl (harc' a rfl) hX' hSe with
      h | ⟨R, hR, htr, hcR, hS, hA⟩
    · exact h
    refine htr (ih R (Prod.Lex.toLex_lt_toLex.2 (Or.inr
      ⟨(Finset.sum_congr rfl fun k _ => hS k : A R = A P),
      Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)⟩)) hR (hcR.trans hcr))
    exact hE.sum_mul_rank_lt hr he hA
  · exact hC.hasTrivialBoundary_of_isStraight hE hend hu hs hP hcr

end NormalSurfaces.Knottedness.PatternedComplex
