/-
Simple operators keep regular functionals regular.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SimpleCollapse
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateSums
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Plugging
import Canon.Lemmas.QuantisationTheory.BVBFV.SublistSplits

/-!
# Simple operators on regular functionals

Residual variables in front of the fields are spectators.  On fields of given kinds finitely many
words and powers of `ħ` contribute, and the collapsed fields with a smooth coefficient, put in
the place of one field of a regular functional or integrated, give a regular functional.

## Main definitions

* `QuantisationTheory.BVBFV.frontTerm`: a term with residual variables in front.

## Main results

* `QuantisationTheory.BVBFV.isLogSum_frontTerm`: one term is regular.
* `QuantisationTheory.BVBFV.isLogSum_seriesOperator`: so is the image of a regular
  functional.

This file contains lemmas and auxiliary definitions only.
-/

open Module Function
open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section General

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R]

/-- Only divisions into sublists count. -/
theorem splitSum_congr_sublist {Φ Ψ : List W.Point → List W.Point → R} {l : List W.Point}
    (h : ∀ S T, S.Sublist l → T.Sublist l → Φ S T = Ψ S T) : splitSum Φ l = splitSum Ψ l :=
  congrArg List.sum (List.map_congr_left fun s hs => by
    rw [h _ _ (sublist_of_mem_splits hs).1 (sublist_of_mem_splits hs).2])

/-- Variables in front that the first part never takes are passed by it. -/
theorem splitSum_front : ∀ (A : List W.Point) (Φ : List W.Point → List W.Point → R)
    (l : List W.Point), (∀ S T, ∀ x ∈ A, x ∈ S → Φ S T = 0) →
      splitSum Φ (A ++ l) =
        splitSum (fun S T => koszulSign R (W.listDegree A) (W.listDegree S) * Φ S (A ++ T)) l := by
  intro A
  induction A with
  | nil =>
    intro Φ l _
    simp [GradedSpace.listDegree, koszulSign]
  | cons x A ih =>
    intro Φ l h
    have h0 : splitSum (fun S T => Φ (x :: S) T) (A ++ l) = 0 := by
      rw [splitSum_congr (Ψ := fun _ _ => 0) fun S T _ =>
        h _ T x List.mem_cons_self List.mem_cons_self]
      simp [splitSum]
    rw [List.cons_append, splitSum_cons, h0, zero_add, ih]
    · refine splitSum_congr fun S T _ => ?_
      rw [listDegree_cons, koszulSign_add_left, List.cons_append]
      ring
    · intro S T z hz hzS
      rw [h S _ z (List.mem_cons_of_mem _ hz) hzS, mul_zero]

end General

/-- The two recursions of the exponent of fields agree. -/
theorem formParity_eq_fieldExponent (l : List (ℕ × ℤ)) : formParity l = fieldExponent l := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [formParity, fieldExponent, ih]

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The list of fields of given kinds. -/
abbrev collapsedFields {k : ℕ} (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    List (compositeSpace n N ι ρ aPart deg).Point :=
  List.ofFn fun a => ⟨Sum.inr ((c a).inDegree (q a)), β a⟩

/-- The weight of a sublist is at most that of the list. -/
theorem listWeight_le_of_sublist {S l : List (compositeSpace n N ι ρ aPart deg).Point}
    (h : S.Sublist l) : listWeight S ≤ listWeight l := by
  induction h with
  | slnil => rfl
  | cons x _ ih =>
    refine ih.trans ?_
    simp only [listWeight, List.map_cons, List.sum_cons, le_add_iff_nonneg_left]
    rcases x.1 with r | c <;> simp
  | cons_cons x _ ih =>
    simp only [listWeight, List.map_cons, List.sum_cons] at ih ⊢
    linarith

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

/-- One term with the residual variables `r` in front, passed by the collapsed fields. -/
def frontTerm (inA : Bool) (J : List ι) (γ : GradedForm n N)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (r : List ((Bool × ι × ρ) × ℝ)) (S T : List (compositeSpace n N ι ρ aPart deg).Point)
    (m : ℤ) : ℂ :=
  koszulSign ℂ ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable))
      ((compositeSpace n N ι ρ aPart deg).listDegree S) *
    collapsedTerm oN inA J γ F S (r.map residualVariable ++ T) m

/-- The contribution of one word and power with residual variables in front. -/
def simpleFrontTerm (L : OperatorCoefficients n N ι)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) (e : ℤ)
    (r : List ((Bool × ι × ρ) × ℝ)) (inA : Bool) (Je : List ι × ℤ)
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) : ℂ :=
  if OnPart inA S then
    frontTerm oN inA Je.1 (coefficientForm L inA Je.1 (S.map fieldWord) Je.2 true) F r S T
        (e - Je.2) +
      Complex.I *
        frontTerm oN inA Je.1 (coefficientForm L inA Je.1 (S.map fieldWord) Je.2 false) F r S T
          (e - Je.2)
  else 0

variable {L : OperatorCoefficients n N ι}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- **On lists of given words a finite sum with the residual variables passed.** -/
theorem exists_finset_seriesOperator_front (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c) (e : ℤ) (r : List ((Bool × ι × ρ) × ℝ))
    (Ks : List (List ι)) (w : ℤ) :
    ∃ s : Finset (List ι × ℤ), ∀ l : List (compositeSpace n N ι ρ aPart deg).Point,
      l.map fieldWord = Ks → listWeight l ≤ w →
        seriesOperator oN L F (r.map residualVariable ++ l) e =
          splitSum (fun S T => ∑ inA : Bool, ∑ Je ∈ s,
            simpleFrontTerm oN L F e r inA Je S T) l := by
  choose s hs using fun p : Bool × List (List ι) =>
    exists_finset_simpleTerm oN hL hF hc p.1 p.2 e ((r.length : ℤ) + w)
  refine ⟨((Finset.univ : Finset Bool) ×ˢ Ks.sublists.toFinset).biUnion s, fun l hl hw => ?_⟩
  rw [seriesOperator_eq_splitSum, splitSum_front]
  · refine splitSum_congr_sublist fun S T hS hT => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun inA _ => ?_
    have hterm : ∀ Je, koszulSign ℂ
          ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable))
          ((compositeSpace n N ι ρ aPart deg).listDegree S) *
        simpleTerm oN L F e inA Je S (r.map residualVariable ++ T) =
          simpleFrontTerm oN L F e r inA Je S T := fun Je => by
      unfold simpleTerm simpleFrontTerm frontTerm
      split_ifs <;> ring
    rw [finsum_eq_finsetSum_of_support_subset (s :=
      ((Finset.univ : Finset Bool) ×ˢ Ks.sublists.toFinset).biUnion s), Finset.mul_sum]
    · exact Finset.sum_congr rfl fun Je _ => hterm Je
    · intro Je hJe
      refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(inA, S.map fieldWord),
        Finset.mem_product.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 (List.mem_sublists.2
          (hl ▸ hS.map fieldWord))⟩, by_contra fun h => hJe (hs (inA, S.map fieldWord) S _ rfl
            ?_ Je h)⟩)
      have hT' := (listWeight_le_of_sublist hT).trans hw
      have hlen : listWeight (r.map residualVariable ++ T :
          List (compositeSpace n N ι ρ aPart deg).Point) = (r.length : ℤ) + listWeight T := by
        simp [listWeight, residualVariable, Function.comp_def]
      omega
  · intro S T x hx hxS
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    refine Finset.sum_eq_zero fun inA _ => finsum_eq_zero_of_forall_eq_zero fun Je => if_neg ?_
    intro hon
    obtain ⟨I, hI⟩ := hon _ hxS
    simp [residualVariable, CompositeIndex.block?] at hI

variable {k a b : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin k) (hl : StrictMono fun x => σ (Sum.inl x))
  (hr : StrictMono fun y => σ (Sum.inr y)) (c : Fin k → WordKind ι) {inA : Bool} {J : List ι}
  {γ : GradedForm n N} (r : List ((Bool × ι × ρ) × ℝ))

include hl hr in
/-- **One term is regular**: a smooth coefficient times some of the fields in the place of one
field of a regular functional, or integrated. -/
theorem isLogSum_frontTerm (hn : 1 ≤ n)
    (hγ : γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hreg : ∀ (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN c (orderCoefficient F r c e)) (m : ℤ) :
    IsLogSum oN c fun q β =>
      ((((crossExponent σ
          (fun x => compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
            (q (σ (Sum.inl x)) : ℤ))
          fun y => compositeDegree n (c (σ (Sum.inr y))).1 (c (σ (Sum.inr y))).2.1.length -
            (q (σ (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        frontTerm oN inA J γ F r
          (collapsedFields (fun x => c (σ (Sum.inl x))) (fun x => q (σ (Sum.inl x)))
            fun x => β (σ (Sum.inl x)))
          (collapsedFields (fun y => c (σ (Sum.inr y))) (fun y => q (σ (Sum.inr y)))
            fun y => β (σ (Sum.inr y))) m := by
  set R : ℤ := (compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable) with hR
  set d : ℕ := γ.1 with hd
  set sumD : ℤ := ∑ x, compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length
    with hsumD
  let D₀ : ℤ := if J = [] then (n : ℤ) else compositeDegree n inA J.length
  let C : ℤ := R * (sumD + D₀ + d) + (d : ℤ) * sumD
  -- the degrees and signs on given fields
  have hP : ∀ (q : Fin k → ℕ) (β : ∀ i, KindForms n N aPart ((c i).inDegree (q i))),
      (compositeSpace n N ι ρ aPart deg).listDegree
          (collapsedFields (fun x => c (σ (Sum.inl x))) (fun x => q (σ (Sum.inl x)))
            fun x => β (σ (Sum.inl x))) = sumD - ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ) ∧
      ((collapsedFields (ρ := ρ) (deg := deg) (fun x => c (σ (Sum.inl x)))
          (fun x => q (σ (Sum.inl x)))
          fun x => β (σ (Sum.inl x))).map fieldDegree).sum = ∑ x, q (σ (Sum.inl x)) := by
    intro q β
    refine ⟨?_, ?_⟩
    · rw [GradedSpace.listDegree, List.map_ofFn, List.sum_ofFn, hsumD, Nat.cast_sum,
        ← Finset.sum_sub_distrib]
      rfl
    · rw [List.map_ofFn, List.sum_ofFn]
      rfl
  have hfe : ∀ (q : Fin k → ℕ) (β : ∀ i, KindForms n N aPart ((c i).inDegree (q i))),
      fieldSign (ρ := ρ) (deg := deg) d (collapsedFields (fun x => c (σ (Sum.inl x)))
          (fun x => q (σ (Sum.inl x))) fun x => β (σ (Sum.inl x))) =
        ((d : ℤ) * (sumD - ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ)) +
          fieldExponent (List.ofFn fun x => (q (σ (Sum.inl x)),
            compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
              (q (σ (Sum.inl x)) : ℤ)))).negOnePow := by
    intro q β
    rw [fieldSign, formParity, formParity_eq_fieldExponent]
    refine congrArg Int.negOnePow (congrArg₂ (· + ·) (congrArg (_ * ·) ?_) ?_)
    · rw [List.map_map, ← (hP q β).1, GradedSpace.listDegree]
      rfl
    · rw [List.map_ofFn]
      rfl
  by_cases hJ : J = []
  · have h1 := isLogSum_collapsedPoint (oN := oN) (aPart := aPart)
      (fun x => c (σ (Sum.inl x))) hγ.1
    convert (isLogSum_block_mul hn σ hl hr c h1
      (hreg b (fun y => c (σ (Sum.inr y))) m)).const_mul ((C.negOnePow : ℤ) : ℂ) using 1
    funext q β
    unfold frontTerm collapsedTerm
    rw [(hP q β).2, (hP q β).1]
    erw [hfe q β]
    simp only [collapsedValue, dif_neg (not_not.2 hJ), HahnSeries.coeff_smul, smul_eq_mul, ← hd,
      orderCoefficient, variableList]
    have hform : (fieldProduct γ (collapsedFields (ρ := ρ) (deg := deg) (fun x => c (σ (Sum.inl x)))
          (fun x => q (σ (Sum.inl x))) fun x => β (σ (Sum.inl x)))
          (d + ∑ x, q (σ (Sum.inl x)))) = fun y =>
        show TangentSpace (𝓡 n) y [⋀^Fin (d + ∑ x, q (σ (Sum.inl x)))]→L[ℝ] ℝ from
          wedgeForm _ ((⟨d, γ.2 y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) :: List.ofFn fun x =>
            (⟨q (σ (Sum.inl x)), (β (σ (Sum.inl x))).1 y⟩ :
              HomForm (EuclideanSpace ℝ (Fin n)))) := by
      funext y
      show wedgeForm _ _ = wedgeForm _ _
      simp only [List.map_cons, List.map_ofFn, Function.comp_def]
      rfl
    rw [hform]
    generalize hI : (Manifold.integral (𝓡 n) oN _ : ℝ) = I
    by_cases hdeg : d + ∑ x, q (σ (Sum.inl x)) = n
    swap
    · have hI0 : I = 0 := hI ▸ by
        rw [Manifold.integral, dif_neg fun e => hdeg (e.trans finrank_euclideanSpace_fin)]
      simp [hI0]
    have hsign : (R * (sumD - ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ))).negOnePow *
          ((d : ℤ) * (sumD - ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ)) +
            fieldExponent (List.ofFn fun x => (q (σ (Sum.inl x)),
              compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
                (q (σ (Sum.inl x)) : ℤ)))).negOnePow =
        C.negOnePow * (fieldExponent (List.ofFn fun x => (q (σ (Sum.inl x)),
            compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
              (q (σ (Sum.inl x)) : ℤ))) +
          ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ) * d).negOnePow := by
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      have hn' : (n : ℤ) = (d : ℤ) + ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ) := by
        exact_mod_cast hdeg.symm
      simp only [C, D₀, if_pos hJ, hn']
      exact ⟨-(R * d) - R * ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ) -
        (d : ℤ) * ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ), by ring⟩
    have hs := congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) hsign
    simp only [Units.val_mul, Int.cast_mul] at hs
    simp only [koszulSign, ← hR]
    linear_combination
      ((((crossExponent σ
          (fun x => compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
            (q (σ (Sum.inl x)) : ℤ))
          fun y => compositeDegree n (c (σ (Sum.inr y))).1 (c (σ (Sum.inr y))).2.1.length -
            (q (σ (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) * (I : ℂ) *
        (F (r.map residualVariable ++ collapsedFields (fun y => c (σ (Sum.inr y)))
          (fun y => q (σ (Sum.inr y))) fun y => β (σ (Sum.inr y)))).coeff m * hs
  · let c₀ : WordKind ι := (inA, ⟨J, hJ⟩)
    have he : ∀ (q : Fin k → ℕ) (β : ∀ i, KindForms n N aPart ((c i).inDegree (q i))),
        fieldProduct γ (collapsedFields (ρ := ρ) (deg := deg) (fun x => c (σ (Sum.inl x)))
          (fun x => q (σ (Sum.inl x))) fun x => β (σ (Sum.inl x)))
            (d + ∑ x, q (σ (Sum.inl x))) ∈
          sideForms n N (bif inA then aPart else aPartᶜ) (d + ∑ x, q (σ (Sum.inl x))) :=
      fun q β => fieldProduct_mem_sideForms hγ _ _
    convert (isLogSum_substitution (oN := oN) σ hl hr c c₀ hγ.1
      (hreg (b + 1) (Fin.cons c₀ fun y => c (σ (Sum.inr y))) m)
      (fun q β => ⟨_, he q β⟩) (fun q β y => by
        show wedgeForm _ _ = wedgeForm _ _
        simp only [List.map_cons, List.map_ofFn, Function.comp_def]
        rfl)).const_mul ((C.negOnePow : ℤ) : ℂ) using 1
    funext q β
    unfold frontTerm collapsedTerm collapsedValue
    rw [(hP q β).2, (hP q β).1]
    erw [hfe q β, dif_pos hJ, dif_pos (he q β)]
    set z : (compositeSpace n N ι ρ aPart deg).Point :=
      ⟨Sum.inr (inA, ⟨J, hJ⟩, d + ∑ x, q (σ (Sum.inl x))),
        (⟨_, he q β⟩ : sideForms n N (bif inA then aPart else aPartᶜ) _)⟩
    set T := collapsedFields (ρ := ρ) (deg := deg) (fun y => c (σ (Sum.inr y)))
      (fun y => q (σ (Sum.inr y))) fun y => β (σ (Sum.inr y))
    have hmove : (F (z :: (r.map residualVariable ++ T))).coeff m =
        koszulSign ℂ (compositeDegree n inA J.length - ((d + ∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ)) R *
          (F (r.map residualVariable ++ z :: T)).coeff m := by
      rw [FieldTheoryResults.BVBFV.map_moveFront hF (r.map residualVariable) T z, coeff_koszulSign_mul,
        ← hR, show (compositeSpace n N ι ρ aPart deg).degree z.1 =
          compositeDegree n inA J.length - ((d + ∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ) from rfl,
        ← mul_assoc, koszulSign_mul_self, one_mul]
    have hΨ : orderCoefficient F r (Fin.cons c₀ fun y => c (σ (Sum.inr y))) m
        (Fin.cons (d + ∑ x, q (σ (Sum.inl x))) fun y => q (σ (Sum.inr y)))
        (Fin.cases ⟨_, he q β⟩ fun y => β (σ (Sum.inr y))) =
          (F (r.map residualVariable ++ z :: T)).coeff m := by
      simp only [orderCoefficient, variableList, List.ofFn_succ]
      rfl
    erw [hmove, hΨ]
    have hsign : (R * (sumD - ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ))).negOnePow *
          ((d : ℤ) * (sumD - ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ)) +
            fieldExponent (List.ofFn fun x => (q (σ (Sum.inl x)),
              compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
                (q (σ (Sum.inl x)) : ℤ)))).negOnePow *
          ((compositeDegree n inA J.length - ((d + ∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ)) *
            R).negOnePow =
        C.negOnePow * (fieldExponent (List.ofFn fun x => (q (σ (Sum.inl x)),
            compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
              (q (σ (Sum.inl x)) : ℤ))) +
          ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ) * d).negOnePow := by
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      simp only [C, D₀, if_neg hJ]
      push_cast
      exact ⟨-(R * ∑ x, (q (σ (Sum.inl x)) : ℤ)) - R * d -
        (d : ℤ) * ∑ x, (q (σ (Sum.inl x)) : ℤ), by ring⟩
    have hs := congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) hsign
    simp only [Units.val_mul, Int.cast_mul, Int.negOnePow_add] at hs ⊢
    simp only [koszulSign, ← hR]
    linear_combination
      ((((crossExponent σ
          (fun x => compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
            (q (σ (Sum.inl x)) : ℤ))
          fun y => compositeDegree n (c (σ (Sum.inr y))).1 (c (σ (Sum.inr y))).2.1.length -
            (q (σ (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        (F (r.map residualVariable ++ z :: T)).coeff m * hs

omit [T2Space N] [CompactSpace N] in
/-- A division of fields of given kinds. -/
theorem map_collapsedFields_get {k : ℕ} (L : List (Fin k))
    (v : Fin k → (compositeSpace n N ι ρ aPart deg).Point) :
    L.map v = List.ofFn fun i => v (L.get i) := by
  conv_lhs => rw [← List.ofFn_get L]
  rw [List.map_ofFn]
  rfl

omit [T2Space N] [CompactSpace N] in
/-- The words of fields of given kinds. -/
theorem map_fieldWord_collapsedFields {k : ℕ} (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    (collapsedFields (ρ := ρ) (deg := deg) c q β).map fieldWord = List.ofFn fun a => (c a).2.1 := by
  rw [List.map_ofFn]
  rfl

omit [T2Space N] [CompactSpace N] in
/-- Whether fields of given kinds are on a part depends on the kinds alone. -/
theorem onPart_collapsedFields_iff {k : ℕ} (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) (inA : Bool) :
    OnPart inA (collapsedFields (ρ := ρ) (deg := deg) c q β) ↔ ∀ a, (c a).1 = inA := by
  constructor
  · intro h a
    obtain ⟨I, hI⟩ := h _ (List.mem_ofFn.2 ⟨a, rfl⟩)
    exact (Prod.ext_iff.1 (Option.some.inj hI)).1
  · intro h x hx
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨(c a).2.1, congrArg some (Prod.ext (h a) rfl)⟩

/-- One word and power give a regular functional of fields. -/
theorem isLogSum_simpleFrontTerm (hn : 1 ≤ n) (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hreg : ∀ (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN c (orderCoefficient F r c e)) (e : ℤ) (inA : Bool) (Je : List ι × ℤ)
    (c : Fin k → WordKind ι) (T : Fin k → Bool) :
    IsLogSum oN c fun q β =>
      ((((crossExponent (splitBlocks T)
          (fun x => compositeDegree n (c (splitBlocks T (Sum.inl x))).1
            (c (splitBlocks T (Sum.inl x))).2.1.length - (q (splitBlocks T (Sum.inl x)) : ℤ))
          fun y => compositeDegree n (c (splitBlocks T (Sum.inr y))).1
            (c (splitBlocks T (Sum.inr y))).2.1.length -
              (q (splitBlocks T (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        simpleFrontTerm oN L F e r inA Je
          (collapsedFields (fun x => c (splitBlocks T (Sum.inl x)))
            (fun x => q (splitBlocks T (Sum.inl x))) fun x => β (splitBlocks T (Sum.inl x)))
          (collapsedFields (fun y => c (splitBlocks T (Sum.inr y)))
            (fun y => q (splitBlocks T (Sum.inr y))) fun y => β (splitBlocks T (Sum.inr y))) := by
  by_cases hside : ∀ x, (c (splitBlocks T (Sum.inl x))).1 = inA
  · have hone := fun b => isLogSum_frontTerm oN (splitBlocks T)
      (strictMono_splitBlocks_inl T) (strictMono_splitBlocks_inr T) c r hn (J := Je.1)
      (coefficientForm_mem hL inA Je.1
        (List.ofFn fun x => (c (splitBlocks T (Sum.inl x))).2.1) Je.2 b) hF hreg (e - Je.2)
    convert (hone true).add ((hone false).const_mul Complex.I) using 1
    funext q β
    simp only [simpleFrontTerm, if_pos ((onPart_collapsedFields_iff _ _ _ _).2 hside),
      map_fieldWord_collapsedFields]
    ring
  · convert isLogSum_zero oN c using 1
    funext q β
    rw [simpleFrontTerm, if_neg fun h => hside ((onPart_collapsedFields_iff _ _ _ _).1 h), mul_zero]

/-- **The image of a regular functional is regular**, order by order. -/
theorem isLogSum_seriesOperator (hn : 1 ≤ n) (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c₀ : ℤ} (hc : VanishesBelow F c₀)
    (hreg : ∀ (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN c (orderCoefficient F r c e)) (e : ℤ) (c : Fin k → WordKind ι) :
    IsLogSum oN c fun q β =>
      seriesOperator oN L F (variableList r (fun a => (c a).inDegree (q a)) β) e := by
  obtain ⟨s, hs⟩ := exists_finset_seriesOperator_front oN hL hF hc e r
    (List.ofFn fun a => (c a).2.1) (∑ a, ((c a).2.1.length : ℤ))
  convert isLogSum_finsetSum (Finset.univ : Finset (Fin k → Bool))
    (fun T _ => isLogSum_finsetSum (Finset.univ : Finset Bool) fun inA _ =>
      isLogSum_finsetSum s fun Je _ =>
        isLogSum_simpleFrontTerm oN r hn hL hF hreg e inA Je c T) using 1
  funext q β
  show seriesOperator oN L F (r.map residualVariable ++ collapsedFields c q β) e = _
  rw [hs _ (map_fieldWord_collapsedFields c q β) (by
    simp [listWeight, List.sum_ofFn, Function.comp_def]), splitSum_ofFn]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [divisionExponent_eq_crossExponent, map_collapsedFields_get, map_collapsedFields_get,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun inA _ => ?_
  rw [Finset.mul_sum]
  rfl

end QuantisationTheory.BVBFV
