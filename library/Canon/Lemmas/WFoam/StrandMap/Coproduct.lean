import Canon.Lemmas.WFoam.Structure.Primitive
import Canon.Lemmas.WFoam.Eval.Series

/-!
# Coproduct, degree and strand maps

Joining strands commutes with the coproduct of arrow diagrams, so it carries group-like series
to group-like series. The terms of a given degree are picked out by a linear map, which reads
the parts of a coproduct by bidegree.

## Main definitions

* `WFoamB.ArrowAlgebra.degreeProj`: the projection to the diagrams with `p` arrows.

## Main results

* `WFoamB.StrandWords.comul_reword`.
* `WFoamB.StrandWords.IsGroupLike.rewordSeries`, `WFoamB.StrandWords.IsGroupLike.placeSeries`.
-/

open scoped TensorProduct

namespace WFoamB

namespace ArrowAlgebra

variable {n : ℕ} {K : Type*} [Field K]

theorem degree_reattach (D : StrandDiagram n) {x y : ℕ ⊕ ℕ} (hx : Sum.elim id id x < D.degree)
    (hy : Sum.elim id id y < D.degree) (hne : x ≠ y) (b : Bool) :
    (D.reattach x y b).degree = D.degree := by
  have hx' := (ArrowWord.IsValid.mem_ends D.2 x).2 hx
  have hy' := (ArrowWord.IsValid.mem_ends D.2 y).2 hy
  unfold StrandDiagram.degree
  rw [StrandDiagram.reattach_val D hx' hy' hne]
  exact (ArrowWord.isValid_move D.2 hx' hy' hne b).1

theorem respects_degreeProj (p : ℕ) :
    Respects K fun D : StrandDiagram n => if D.degree = p then of K D else 0 := by
  refine ⟨fun D D' σ h => ?_, fun D a b ha hb hab => ?_, fun D a b ha hb hab => ?_,
    fun D a ha => ?_⟩
  · have hd : D'.degree = D.degree := by
      unfold StrandDiagram.degree ArrowWord.degree ArrowWord.ends
      rw [h]
      simp [ArrowWord.rename, List.length_flatMap]
    rw [hd, of_eq_of_rename' σ h]
  · have h := (respects_of (K := K)).tc D a b ha hb hab
    simp only [sumTerms, StrandDiagram.tcTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, degree_reattach D (x := Sum.inl a) (y := Sum.inl b) ha hb
      (fun e => hab (Sum.inl.inj e))] at h ⊢
    split_ifs
    · exact h
    · simp
  · have h := (respects_of (K := K)).fourT D a b ha hb hab
    simp only [sumTerms, StrandDiagram.fourTTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, degree_reattach D (x := Sum.inr a) (y := Sum.inl b) ha hb Sum.inr_ne_inl,
      degree_reattach D (x := Sum.inr a) (y := Sum.inr b) ha hb
        (fun e => hab (Sum.inr.inj e))] at h ⊢
    split_ifs
    · exact h
    · simp
  · have h := (respects_of (K := K)).ri D a ha
    simp only [sumTerms, StrandDiagram.riTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, degree_reattach D (x := Sum.inr a) (y := Sum.inl a) ha ha
      Sum.inr_ne_inl] at h ⊢
    split_ifs
    · exact h
    · simp

/-- The projection to the classes of diagrams with `p` arrows. -/
noncomputable def degreeProj (K : Type*) [Field K] (n p : ℕ) : ArrowAlgebra K n →ₗ[K] ArrowAlgebra K n :=
  lift (fun D => if D.degree = p then of K D else 0) (respects_degreeProj p)

theorem degreeProj_of_mem {d : ℕ} {x : ArrowAlgebra K n} (hx : x ∈ degreePart K n d) (p : ℕ) :
    degreeProj K n p x = if d = p then x else 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul c x _ h => rw [map_smul, h]; split_ifs <;> simp
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    subst hD
    exact lift_of _ _ D

end ArrowAlgebra

namespace StrandWords

variable {n m : ℕ} {K : Type*} [Field K]

/-- Joining the words of strands. -/
def joinWords (g : Fin m → List (Fin n)) (w : Words n) : Words m :=
  fun q => FreeMonoid.ofList ((g q).flatMap (toLists w))

theorem letters_joinWords_perm {g : Fin m → List (Fin n)} (hg : IsRewiring g) (w : Words n) :
    (letters (joinWords g w)).Perm (letters w) :=
  ArrowWord.ends_reword_perm hg _

theorem wordClass_joinWords {g : Fin m → List (Fin n)} (hg : IsRewiring g) (w : Words n) :
    wordClass K (joinWords g w) = ArrowAlgebra.reword K g hg (wordClass K w) := by
  by_cases hc : Complete w
  swap
  · rw [wordClass_of_not_complete K hc, wordClass_of_not_complete K
      (mt (complete_iff_of_perm (letters_joinWords_perm hg w)).1 hc), map_zero]
  have hv := isValid_number hc
  have hc' := (complete_iff_of_perm (letters_joinWords_perm hg w)).2 hc
  have he : ArrowWord.rename (number w) (toLists (joinWords g w)) =
      fun q => (g q).flatMap (ArrowWord.rename (number w) (toLists w)) := by
    funext q
    exact List.map_flatMap
  have hv' : ArrowWord.IsValid (ArrowWord.rename (number w) (toLists (joinWords g w))) :=
    he ▸ (ArrowWord.isValid_reword hg hv).2
  rw [wordClass_eq_of_rename K hc' (number w) hv', wordClass_eq_of_rename K hc (number w) hv,
    ArrowAlgebra.reword_of]
  congr 1
  refine Subtype.ext ?_
  rw [StrandDiagram.ofWord_val hv', StrandDiagram.reword_val hg, StrandDiagram.ofWord_val hv, he]

theorem keep_joinWords (P : ℕ → Bool) (g : Fin m → List (Fin n)) (w : Words n) :
    keep P (joinWords g w) = joinWords g (keep P w) := by
  funext q
  apply FreeMonoid.toList.injective
  change toLists (keep P (joinWords g w)) q = toLists (joinWords g (keep P w)) q
  rw [toLists_keep]
  change ((g q).flatMap (toLists w)).filter _ = (g q).flatMap (toLists (keep P w))
  rw [List.filter_flatMap]
  exact List.flatMap_congr fun i _ => (toLists_keep P w i).symm

/-- Joining strands commutes with the coproduct. -/
theorem comul_reword {g : Fin m → List (Fin n)} (hg : IsRewiring g) (x : ArrowAlgebra K n) :
    comul K m (ArrowAlgebra.reword K g hg x) =
      TensorProduct.map (ArrowAlgebra.reword K g hg) (ArrowAlgebra.reword K g hg)
        (comul K n x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    have hw : (fun q => FreeMonoid.ofList ((D.reword g).1 q)) =
        joinWords g fun i => FreeMonoid.ofList (D.1 i) := by
      funext q
      rw [StrandDiagram.reword_val hg]
      rfl
    simp only [map_smul]
    rw [ArrowAlgebra.reword_of, comul_of, comul_of, map_sum, StrandDiagram.degree_reword hg, hw]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [keep_joinWords, keep_joinWords, TensorProduct.map_tmul, wordClass_joinWords hg,
      wordClass_joinWords hg]

/-- Joining strands keeps group-like series group-like. -/
theorem IsGroupLike.rewordSeries {g : Fin m → List (Fin n)} (hg : IsRewiring g)
    {X : GradedCompletion (ArrowAlgebra.degreePart K n)} (hX : IsGroupLike X) :
    IsGroupLike (ArrowAlgebra.rewordSeries K g hg X) := fun d => by
  simp only [ArrowAlgebra.component_rewordSeries, comul_reword, hX d, map_sum,
    TensorProduct.map_tmul]

/-- Drawing the strands of a group-like series on other strands gives a group-like series. -/
theorem IsGroupLike.placeSeries {f : Fin n → Fin m} (hf : Function.Injective f)
    {X : GradedCompletion (ArrowAlgebra.degreePart K n)} (hX : IsGroupLike X) :
    IsGroupLike (ArrowAlgebra.placeSeries K f hf X) := fun d => by
  simp only [ArrowAlgebra.component_placeSeries, ArrowAlgebra.placeHom_apply, comul_reword, hX d,
    map_sum, TensorProduct.map_tmul]

end StrandWords

end WFoamB
