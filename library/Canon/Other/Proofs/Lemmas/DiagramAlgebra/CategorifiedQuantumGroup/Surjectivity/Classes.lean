import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.CategorificationMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Powers
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.SortedRing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TorsionFree
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.IntegralFormMap

/-!
# The classes of sorted 1-arrows

The classes of projective `R(ν)`-modules are combinations of those of words of divided powers. A
multiple of the latter is the module of one colour sequence, whose sorted 1-arrow is a path, so,
as `K₀` has no torsion, every class of the sorted 1-arrows is a combination of the classes of
products of divided powers.

## Main statements

* `Canon.CategorifiedQuantumGroup.sortedPairClass_mem`
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Canon

namespace KLR

variable {I k : Type*} [Field k] {D : CartanDatum I} (P : KLRParameters D k)

open scoped Classical

/-- The classes of words of divided powers of weight `ν` span `K₀(R(ν))`. -/
lemma mem_span_seqModule {ν : I →₀ ℕ} (z : GradedProjective.K0 (degreePiece P ν)) :
    z ∈ Submodule.span (LaurentPolynomial ℤ)
      {x | ∃ w, seqWeight w = ν ∧
        x = DirectSum.component (LaurentPolynomial ℤ) _ _ ν (K0.of P (seqModule P w))} := by
  set f : K0 P →ₗ[LaurentPolynomial ℤ] GradedProjective.K0 (degreePiece P ν) :=
    DirectSum.component (LaurentPolynomial ℤ) _ _ ν
  obtain ⟨c, hc⟩ := wordsToK0_surjective (P := P)
    (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
      (fun μ => GradedProjective.K0 (degreePiece P μ)) ν z)
  have h := congrArg f hc
  rw [show f (DirectSum.lof (LaurentPolynomial ℤ) _ _ ν z) = z from
      DirectSum.component.lof_self _ _ _, wordsToK0, Finsupp.linearCombination_apply,
    map_finsuppSum] at h
  rw [← h]
  refine sum_mem fun w _ => ?_
  show f (c w • _) ∈ _
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases hw : seqWeight w = ν
  · exact Submodule.subset_span ⟨w, hw, rfl⟩
  · simp [f, K0.of, DirectSum.component.of, hw]

lemma seqWeight_expandWord (w : List (I × ℕ)) : seqWeight (expandWord w) = seqWeight w := by
  rw [seqWeight_eq_sum, seqWeight_eq_sum]
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [show expandWord (p :: w) = List.replicate p.2 (p.1, 1) ++ expandWord w from
      List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, List.map_cons, List.sum_cons, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- A multiple of the class of a word of divided powers is that of its colour sequence. -/
lemma exists_seq_eq_smul_seqModule (w : List (I × ℕ)) :
    ∃ s : Seq (seqWeight w), s.1 = w.flatMap (fun p => List.replicate p.2 p.1) ∧
      GradedProjective.K0.of (GradedProjective.ofIdempotent (𝒜 := degreePiece P (seqWeight w)) 0
          (e P s) (e_mem_degreePiece P s) (by simp [e_mul_e])) =
        wordFactorial D w • GradedProjective.K0.of (seqModule P w) := by
  obtain ⟨s, hs, hsw⟩ := exists_seqIdempotent_eq_e P (w.flatMap fun p => List.replicate p.2 p.1)
  have hν : seqWeight ((w.flatMap fun p => List.replicate p.2 p.1).map fun i => (i, 1)) =
      seqWeight w := by
    rw [← expandWord_eq_map, seqWeight_expandWord]
  let s' : Seq (seqWeight w) := ⟨s.1, hν ▸ s.2⟩
  refine ⟨s', hsw, ?_⟩
  have h₁ : K0.of P (seqModule P ((w.flatMap fun p => List.replicate p.2 p.1).map
        fun i => (i, 1))) =
      K0.of P (GradedProjective.ofIdempotent (𝒜 := degreePiece P (seqWeight w)) 0 (e P s')
        (e_mem_degreePiece P s') (by simp [e_mul_e])) :=
    K0.of_eq_of_presentation P hν _ _ (Equiv.refl Unit)
      (fun _ => by
        show (0 : ℤ) = -seqShift D _
        rw [seqShift_map_one, neg_zero])
      fun _ _ => by
        show e P s' = weightCast P hν (reflectedSeqIdempotent P _)
        rw [hs, weightCast_e]
  have h₂ := of_seqModule_expandWord P w
  rw [expandWord_eq_map, h₁, K0.of, K0.of, ← map_smul] at h₂
  have h₃ := congrArg (DirectSum.component (LaurentPolynomial ℤ) (I →₀ ℕ)
    (fun μ => GradedProjective.K0 (degreePiece P μ)) (seqWeight w)) h₂
  rwa [DirectSum.component.lof_self, DirectSum.component.lof_self] at h₃

end KLR

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  (R : RootDatum D X) (P : KLRParameters D k)

namespace CategorifiedQuantumGroup

open TwoPresentation KLR SignedIndex

open scoped Classical

/-- The combinations of the classes of products of divided powers. -/
def dividedClasses (lam mu : X) :
    Submodule (LaurentPolynomial ℤ) (TwoPresentation.K0 (presentation R P) lam mu) :=
  Submodule.span _ {x | ∃ (s : List (SignedIndex I × ℕ))
    (h : lam + R.seqWeight (expandDivided s) = mu),
    x = TwoPresentation.K0.of (dividedPowerSequence R P s h)}

/-- The class of the 1-arrow of `Z ⊠ Z' ⊠` the closed diagrams, bilinearly in the classes of the
modules `Z` and `Z'`. -/
def sortedPairClass (lam : X) (ν ν' : I →₀ ℕ) :
    GradedProjective.K0 (degreePiece P ν) →ₗ[LaurentPolynomial ℤ]
      GradedProjective.K0 (degreePiece P ν') →ₗ[LaurentPolynomial ℤ]
        TwoPresentation.K0 (presentation R P) lam (sortedWeight R lam ν ν') :=
  ((GradedProjective.K0.pair (𝒜 := degreePiece P ν)
      (ℬ := tensorPiece (degreePiece P ν') (circlePiece R P lam))
      (NonUnitalAlgHom.id k (SortedAlgebra R P lam ν ν'))
      fun _ _ _ _ ha hb => tmul_mem_tensorPiece ha hb).compr₂
    (projectiveClass (seqWeight_sortedPaths (R := R) P lam ν ν') (sortedMap R P lam ν ν')
      fun h => sortedMap_mem_homogeneous R P lam ν ν' h)).compl₂
    ((GradedProjective.K0.pair (𝒜 := degreePiece P ν') (ℬ := circlePiece R P lam)
      (NonUnitalAlgHom.id k (KLRAlgebra P ν' ⊗[k] CircleRing R P lam))
      fun _ _ _ _ ha hb => tmul_mem_tensorPiece ha hb).flip
        (GradedProjective.K0.of (GradedProjective.free 0)))

lemma sortedPairClass_of (lam : X) {ν ν' : I →₀ ℕ} (Z : Proj P ν) (Z' : Proj P ν') :
    sortedPairClass R P lam ν ν' (GradedProjective.K0.of Z) (GradedProjective.K0.of Z') =
      TwoPresentation.K0.of ((sortedFunctor R P lam ν ν').obj
        (GradedProjective.boxObj Z (GradedProjective.boxObj Z' (GradedProjective.free 0)))) := by
  simp only [sortedPairClass, LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.flip_apply]
  exact projectiveClass_of _ _ _ _

/-- The modules of two colour sequences go to the path of the sorted sequence. -/
lemma sortedPairClass_e (lam : X) {ν ν' : I →₀ ℕ} (s : Seq ν) (t : Seq ν') {x : SignedSequence I}
    (hx : sortedPaths ν ν' (s, (t, ())) = x) (h : lam + R.seqWeight x = sortedWeight R lam ν ν') :
    sortedPairClass R P lam ν ν'
        (GradedProjective.K0.of (GradedProjective.ofIdempotent 0 (e P s) (e_mem_degreePiece P s)
          (by simp [e_mul_e])))
        (GradedProjective.K0.of (GradedProjective.ofIdempotent 0 (e P t) (e_mem_degreePiece P t)
          (by simp [e_mul_e]))) =
      TwoPresentation.K0.ofPath x h := by
  subst hx
  have hmem : e P s ⊗ₜ[k] (e P t ⊗ₜ[k] (1 : CircleRing R P lam)) ∈
      sortedPiece R P lam ν ν' 0 :=
    tmul_mem_tensorPiece (i := 0) (j := 0) (e_mem_degreePiece P s)
      (tmul_mem_tensorPiece (i := 0) (j := 0) (e_mem_degreePiece P t) SetLike.GradedOne.one_mem)
  have hid : (e P s ⊗ₜ[k] (e P t ⊗ₜ[k] (1 : CircleRing R P lam))) *
      (e P s ⊗ₜ[k] (e P t ⊗ₜ[k] (1 : CircleRing R P lam))) =
      e P s ⊗ₜ[k] (e P t ⊗ₜ[k] (1 : CircleRing R P lam)) := by
    simp [e_mul_e]
  rw [sortedPairClass_of]
  refine SplitK0.of_eq_of_iso ((sortedFunctor R P lam ν ν').mapIso
    (GradedProjective.isoOfEquiv (Y := GradedProjective.ofIdempotent 0 _ hmem hid)
      ⟨fun _ => (), fun _ => ((), ((), ())), fun _ => rfl, fun _ => rfl⟩ (fun _ => ?_) ?_) ≪≫
    projectiveUnitIso _ _ _ hmem hid (s, (t, ())) (sortedMap_e R P lam s t) 0)
  · show (0 : ℤ) = 0 + (0 + 0)
    simp
  · exact Matrix.ext fun _ _ => rfl

variable [Finite I] [P.IsCyclic]

/-- The classes of sorted 1-arrows are combinations of those of products of divided powers. -/
theorem sortedPairClass_mem (lam : X) {ν ν' : I →₀ ℕ} (z : GradedProjective.K0 (degreePiece P ν))
    (z' : GradedProjective.K0 (degreePiece P ν')) :
    sortedPairClass R P lam ν ν' z z' ∈ dividedClasses R P lam (sortedWeight R lam ν ν') := by
  refine Submodule.map₂_le.1 ?_ z (mem_span_seqModule P z) z' (mem_span_seqModule P z')
  rw [Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨_, ⟨w, rfl, rfl⟩, _, ⟨w', rfl, rfl⟩, rfl⟩
  simp only [KLR.K0.of, DirectSum.component.lof_self]
  obtain ⟨s, hs, es⟩ := exists_seq_eq_smul_seqModule P w
  obtain ⟨t, ht, et⟩ := exists_seq_eq_smul_seqModule P w'
  set L : List (SignedIndex I × ℕ) :=
    w.map (fun p => (pos p.1, p.2)) ++ w'.reverse.map fun p => (neg p.1, p.2) with hL
  have hrev : ∀ u : List (I × ℕ),
      ((u.flatMap fun p => List.replicate p.2 (neg p.1)).reverse : SignedSequence I) =
        expandDivided (u.reverse.map fun p => (neg p.1, p.2)) := fun u => by
    induction u with
    | nil => rfl
    | cons p u ih => simp [expandDivided, ih, List.flatMap_append]
  have hx : sortedPaths (seqWeight w) (seqWeight w') (s, (t, ())) = expandDivided L := by
    show upwardSequence s ++ (downwardSequence t ++ []) = _
    rw [List.append_nil, hL, expandDivided_append, ← hrev]
    simp [upwardSequence, downwardSequence, swapReverse, expandDivided, hs, ht, List.map_flatMap,
      List.flatMap_map]
  have hf : powersFactorial D L = wordFactorial D w * wordFactorial D w' := by
    simp [powersFactorial, wordFactorial, hL, Function.comp_def, SignedIndex.index,
      List.prod_reverse]
  have h : lam + R.seqWeight (expandDivided L) =
      sortedWeight R lam (seqWeight w) (seqWeight w') := by
    rw [← hx]
    exact seqWeight_sortedPaths (R := R) P lam _ _ _
  have key := sortedPairClass_e R P lam s t hx h
  rw [es, et, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm, ← hf,
    ofPath_expandDivided (fun _ _ s m h => ofPath_replicate _ _ s m h)] at key
  refine Submodule.subset_span ⟨L, h, sub_eq_zero.1 ?_⟩
  have hc : powersFactorial D L ≠ 0 := fun h0 =>
    integralLaurentHom_powersFactorial_ne_zero (D := D) L (by rw [h0, map_zero])
  refine eq_zero_of_smul_eq_zero R P lam _ hc ?_
  rw [smul_sub, sub_eq_zero]
  exact key

end CategorifiedQuantumGroup

end Canon

end
