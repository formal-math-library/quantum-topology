import Canon.Lemmas.WFoam.StrandMap.Coproduct
import Canon.Lemmas.WFoam.StrandMap.Sign

/-!
# Coproduct, switches and signs by tails

The orientation switch and the sign by tails commute with the coproduct of arrow diagrams, so
they carry group-like series to group-like series.

## Main results

* `WFoamB.StrandWords.comul_tailSign`, `WFoamB.StrandWords.comul_switchStrands`.
* `WFoamB.StrandWords.IsGroupLike.tailSignSeries`, `WFoamB.StrandWords.IsGroupLike.switchSeries`.
-/

open scoped TensorProduct

namespace WFoamB

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-- The letters on the strands of `S`. -/
def lettersOn (S : Fin n → Bool) (w : Words n) : List Letter :=
  ((List.finRange n).filter S).flatMap (toLists w)

/-- The words with the strands of `S` read backwards. -/
def flipWords (S : Fin n → Bool) (w : Words n) : Words n :=
  fun i => FreeMonoid.ofList (if S i then (toLists w i).reverse else toLists w i)

theorem letters_flipWords_perm (S : Fin n → Bool) (w : Words n) :
    (letters (flipWords S w)).Perm (letters w) :=
  StrandDiagram.ends_reverseOn_perm S _

theorem keep_flipWords (P : ℕ → Bool) (S : Fin n → Bool) (w : Words n) :
    keep P (flipWords S w) = flipWords S (keep P w) := by
  funext i
  apply FreeMonoid.toList.injective
  change toLists (keep P (flipWords S w)) i = toLists (flipWords S (keep P w)) i
  rw [toLists_keep]
  change (if S i then (toLists w i).reverse else toLists w i).filter _ =
    if S i then (toLists (keep P w) i).reverse else toLists (keep P w) i
  rw [toLists_keep]
  split_ifs
  · exact List.filter_reverse
  · rfl

theorem countP_lettersOn_keep (p : Letter → Bool) (S : Fin n → Bool) (T : Finset ℕ)
    (w : Words n) :
    (lettersOn S (keep (inSet T) w)).countP p + (lettersOn S (keep (outSet T) w)).countP p =
      (lettersOn S w).countP p := by
  have h : ∀ P : ℕ → Bool, lettersOn S (keep P w) =
      (lettersOn S w).filter fun x => P (Sum.elim id id x) := fun P => by
    unfold lettersOn
    rw [List.filter_flatMap]
    exact List.flatMap_congr fun i _ => toLists_keep P w i
  rw [h, h]
  induction lettersOn S w with
  | nil => rfl
  | cons x l ih =>
    simp only [inSet, outSet, decide_not] at ih ⊢
    by_cases hx : Sum.elim id id x ∈ T <;> simp [List.countP_cons, hx] <;> omega

theorem tailsOn_eq_countP (S : Fin n → Bool) (D : StrandDiagram n) :
    D.tailsOn S = (lettersOn S fun i => FreeMonoid.ofList (D.1 i)).countP Sum.isLeft := rfl

theorem endsOn_eq_countP (S : Fin n → Bool) (D : StrandDiagram n) :
    D.endsOn S = (lettersOn S fun i => FreeMonoid.ofList (D.1 i)).countP fun _ => true :=
  (congrFun List.countP_true _).symm

theorem countP_lettersOn_rename {p : Letter → Bool}
    (hp : ∀ (σ : ℕ → ℕ) x, p (Sum.map σ σ x) = p x) (S : Fin n → Bool) {w : Words n}
    (hc : Complete w) :
    (lettersOn S fun i => FreeMonoid.ofList
      ((StrandDiagram.ofWord (ArrowWord.rename (number w) (toLists w))).1 i)).countP p =
      (lettersOn S w).countP p := by
  unfold lettersOn
  change (((List.finRange n).filter S).flatMap
    (StrandDiagram.ofWord (ArrowWord.rename (number w) (toLists w))).1).countP p = _
  rw [StrandDiagram.ofWord_val (isValid_number hc)]
  unfold ArrowWord.rename
  rw [← List.map_flatMap, List.countP_map]
  exact List.countP_congr fun x _ => by simp [hp]

theorem tailSign_wordClass (S : Fin n → Bool) (w : Words n) :
    ArrowAlgebra.tailSign K S (wordClass K w) =
      (-1 : K) ^ (lettersOn S w).countP Sum.isLeft • wordClass K w := by
  by_cases hc : Complete w
  swap
  · rw [wordClass_of_not_complete K hc, map_zero, smul_zero]
  rw [wordClass_eq_of_rename K hc (number w) (isValid_number hc), ArrowAlgebra.tailSign_of,
    tailsOn_eq_countP, countP_lettersOn_rename (fun σ x => by cases x <;> rfl) S hc]

theorem switchStrands_wordClass (S : Fin n → Bool) (w : Words n) :
    ArrowAlgebra.switchStrands K S (wordClass K w) =
      (-1 : K) ^ ((lettersOn S w).countP fun _ => true) • wordClass K (flipWords S w) := by
  by_cases hc : Complete w
  swap
  · rw [wordClass_of_not_complete K hc, wordClass_of_not_complete K
      (mt (complete_iff_of_perm (letters_flipWords_perm S w)).1 hc), map_zero, smul_zero]
  have hv := isValid_number hc
  have hc' := (complete_iff_of_perm (letters_flipWords_perm S w)).2 hc
  have he : ArrowWord.rename (number w) (toLists (flipWords S w)) = fun i =>
      if S i then (ArrowWord.rename (number w) (toLists w) i).reverse
      else ArrowWord.rename (number w) (toLists w) i := by
    funext i
    unfold ArrowWord.rename
    change (if S i then (toLists w i).reverse else toLists w i).map _ = _
    split_ifs
    · exact List.map_reverse
    · rfl
  have hv' : ArrowWord.IsValid (ArrowWord.rename (number w) (toLists (flipWords S w))) :=
    he ▸ (ArrowWord.isValid_iff_of_perm (StrandDiagram.ends_reverseOn_perm S _)).2 hv
  rw [wordClass_eq_of_rename K hc (number w) hv, wordClass_eq_of_rename K hc' (number w) hv',
    ArrowAlgebra.switchStrands_of, endsOn_eq_countP,
    countP_lettersOn_rename (fun _ _ => rfl) S hc]
  congr 2
  refine Subtype.ext ?_
  rw [StrandDiagram.reverseOn_val, StrandDiagram.ofWord_val hv, StrandDiagram.ofWord_val hv', he]

/-- The sign by tails commutes with the coproduct. -/
theorem comul_tailSign (S : Fin n → Bool) (x : ArrowAlgebra K n) :
    comul K n (ArrowAlgebra.tailSign K S x) =
      TensorProduct.map (ArrowAlgebra.tailSign K S).toLinearMap
        (ArrowAlgebra.tailSign K S).toLinearMap (comul K n x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul]
    rw [ArrowAlgebra.tailSign_of, map_smul, comul_of, map_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      tailSign_wordClass, tailSign_wordClass, TensorProduct.smul_tmul_smul, ← pow_add,
      countP_lettersOn_keep, tailsOn_eq_countP]

/-- The orientation switch commutes with the coproduct. -/
theorem comul_switchStrands (S : Fin n → Bool) (x : ArrowAlgebra K n) :
    comul K n (ArrowAlgebra.switchStrands K S x) =
      TensorProduct.map (ArrowAlgebra.switchStrands K S) (ArrowAlgebra.switchStrands K S)
        (comul K n x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    have hw : (fun i => FreeMonoid.ofList ((D.reverseOn S).1 i)) =
        flipWords S fun i => FreeMonoid.ofList (D.1 i) := by
      funext i
      rw [StrandDiagram.reverseOn_val]
      rfl
    simp only [map_smul]
    rw [ArrowAlgebra.switchStrands_of, map_smul, comul_of, comul_of, map_sum, Finset.smul_sum,
      StrandDiagram.degree_reverseOn, hw]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [TensorProduct.map_tmul, switchStrands_wordClass, switchStrands_wordClass,
      TensorProduct.smul_tmul_smul, ← pow_add, countP_lettersOn_keep, endsOn_eq_countP,
      keep_flipWords, keep_flipWords]

/-- The sign by tails keeps group-like series group-like. -/
theorem IsGroupLike.tailSignSeries {X : GradedCompletion (ArrowAlgebra.degreePart K n)}
    (hX : IsGroupLike X) (S : Fin n → Bool) :
    IsGroupLike (ArrowAlgebra.tailSignSeries K S X) := fun d => by
  simp only [ArrowAlgebra.component_tailSignSeries, comul_tailSign, hX d, map_sum,
    TensorProduct.map_tmul, AlgHom.toLinearMap_apply]

/-- The orientation switch keeps group-like series group-like. -/
theorem IsGroupLike.switchSeries {X : GradedCompletion (ArrowAlgebra.degreePart K n)}
    (hX : IsGroupLike X) (S : Fin n → Bool) :
    IsGroupLike (ArrowAlgebra.switchSeries K S X) := fun d => by
  simp only [ArrowAlgebra.component_switchSeries, comul_switchStrands, hX d, map_sum,
    TensorProduct.map_tmul]

end StrandWords

end WFoamB
