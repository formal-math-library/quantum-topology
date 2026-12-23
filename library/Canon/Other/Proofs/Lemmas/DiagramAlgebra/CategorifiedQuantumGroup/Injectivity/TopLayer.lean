import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.CategorificationMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.LayerRank
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.SortedImage
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.FormOnWords
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.RestrictionCoproduct
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SerreClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleRestriction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Star
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedTriangular

/-!
# Injectivity of the categorification map

Let the top layer of each colour have tests. In a relation among classes of sorted sequences the
multiplicities in the layer of a colour of greatest length see only the terms of that colour, so
these give a relation in `K₀(R(ν)) ⊗ K₀(R(ν'))`, hence in `f ⊗ f` and in `U̇ 1_λ`. As sorted words
span `U̇ 1_λ`, a map from the integral form that sends monomials to classes of paths is injective.

## Main statements

* `Canon.CategorifiedQuantumGroup.residue_sum_eq_zero`: relations among sorted classes hold in
  `U̇ 1_λ`.
* `Canon.CategorifiedQuantumGroup.injective_of_hasTopTests`: injectivity.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Canon

attribute [local instance] KLR.laurentAlgebra

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam mu : X} {ν ν' : I →₀ ℕ}

namespace CategorifiedQuantumGroup

open TwoPresentation TwoPresentation.K0 KLR SignedIndex NegativeHalf RootDatum

open scoped Classical

/-- The pair of lists of a sorted sequence of the layer. -/
def layerLists (x : Seq ν × Seq ν') : List I × List I := (x.1.1, x.2.1.reverse)

lemma layerLists_injective : Function.Injective (layerLists (ν := ν) (ν' := ν')) := fun x y h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  apply Prod.ext <;> apply KLR.Seq.ext
  exacts [h₁, List.reverse_injective h₂]

/-- A sorted word that is not longer than those of a colour and not of it is lower. -/
lemma isLower_sortedSequence {x : List I × List I}
    (hle : x.1.length + x.2.length ≤
      (Finsupp.toMultiset ν).card + (Finsupp.toMultiset ν').card)
    (hx : x ∉ Set.range (layerLists (ν := ν) (ν' := ν'))) :
    IsLower ν ν' (sortedSequence x.1 x.2) := by
  refine ⟨by simpa [sortedSequence] using hle, fun h => hx ?_⟩
  have hp := congrArg (Multiset.filterMap fun s => match s with
    | pos i => some i
    | SignedIndex.neg _ => none) h
  have hn := congrArg (Multiset.filterMap fun s => match s with
    | pos _ => none
    | SignedIndex.neg i => some i) h
  have h0 : ∀ m : Multiset I, m.filterMap (fun _ => (none : Option I)) = 0 := fun m =>
    Quot.inductionOn m (by simp)
  simp [sortedSequence, List.filterMap_map, Multiset.filterMap_map, Function.comp_def, h0]
    at hp hn
  exact ⟨(⟨x.1, hp⟩, ⟨x.2.reverse, by simpa using hn⟩), by simp [layerLists]⟩

section form

variable (P)

/-- Tensors of classes of sequences satisfy the relations of the tensors of their monomials. -/
lemma sum_theta_eq_zero {T : Finset (Seq ν × Seq ν')}
    {c : Seq ν × Seq ν' → LaurentPolynomial ℤ}
    (h : ∑ x ∈ T, c x • (GradedProjective.K0.of (seqProj P x.1) ⊗ₜ[LaurentPolynomial ℤ]
      GradedProjective.K0.of (seqProj P x.2)) = 0) :
    ∑ x ∈ T, integralLaurentHom (c x) •
      ((x.1.1.map (theta (D := D))).prod ⊗ₜ[RatFunc ℚ] (x.2.1.map (theta (D := D))).prod) = 0 := by
  let E := integralFormEquiv (strandsSatisfySerre (P := P))
    (formAgreesOnWords (P := P) fun _ _ s => isRestriction_shuffleModule _ 0 s)
  let w : ∀ {μ : I →₀ ℕ}, Seq μ → integralForm D := fun s =>
    wordsToForm D (Finsupp.single (s.1.map (·, 1)) 1)
  have hw : ∀ {μ : I →₀ ℕ} (s : Seq μ), (w s : NegativeHalf D) = (s.1.map theta).prod :=
    fun s => by simp [w, coe_wordsToForm, dividedWord_map_one]
  have hE : ∀ {μ : I →₀ ℕ} (s : Seq μ), E.symm (K0.of P (seqProj P s)) = w s := fun s => by
    rw [LinearEquiv.symm_apply_eq, ← of_seqModule_plain, integralFormEquiv_of_eq]
    simp [w, coe_wordsToForm]
  let L : ∀ μ : I →₀ ℕ, GradedProjective.K0 (degreePiece P μ) →ₗ[LaurentPolynomial ℤ] KLR.K0 P :=
    DirectSum.lof (LaurentPolynomial ℤ) _ fun μ => GradedProjective.K0 (degreePiece P μ)
  have h' := congrArg (integralTensorInclusion D ∘
    TensorProduct.map (E.symm.toLinearMap ∘ₗ L ν) (E.symm.toLinearMap ∘ₗ L ν')) h
  simp only [Function.comp_apply, map_sum, map_smul, TensorProduct.map_tmul, map_zero,
    integralTensorInclusion_smul, LinearMap.comp_apply, LinearEquiv.coe_coe] at h'
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h'
  rw [show L ν (GradedProjective.K0.of (seqProj P x.1)) = K0.of P (seqProj P x.1) from rfl,
    show L ν' (GradedProjective.K0.of (seqProj P x.2)) = K0.of P (seqProj P x.2) from rfl,
    hE, hE, integralTensorInclusion_tmul, hw, hw]

/-- Tensors of classes of sequences satisfy the relations of their sorted words in `U̇ 1_λ`. -/
lemma sum_residue_eq_zero_of_tensor {T : Finset (Seq ν × Seq ν')}
    {c : Seq ν × Seq ν' → LaurentPolynomial ℤ}
    (h : ∑ x ∈ T, c x • (GradedProjective.K0.of (seqProj P x.1) ⊗ₜ[LaurentPolynomial ℤ]
      GradedProjective.K0.of (seqProj P x.2)) = 0) :
    ∑ x ∈ T, integralLaurentHom (c x) •
      R.residue lam (word (sortedSequence (layerLists x).1 (layerLists x).2)) = 0 := by
  have h' := congrArg
    (R.upperLowerProduct lam ∘ₗ (NegativeHalf.rev D).lTensor (NegativeHalf D))
    (sum_theta_eq_zero P h)
  simp only [map_sum, map_smul, map_zero, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    rev_prod_theta, upperLowerProduct_tmul_prod] at h'
  exact h'

end form

/-- The class of a sequence pair is the class of its sorted sequence. -/
lemma layerClass_tensorHom [P.IsCyclic] (hμ : sortedWeight R lam ν ν' = mu) (s : Seq ν)
    (t : Seq ν') :
    layerClass R P hμ (GradedProjective.K0.tensorHom (degreePiece P ν) (degreePiece P ν')
        (GradedProjective.K0.of (seqProj P s) ⊗ₜ GradedProjective.K0.of (seqProj P t))) =
      K0.ofPath (sortedPaths ν ν' (s, (t, ()))) (lam_add_pathWeight hμ _) := by
  have he : e P s ⊗ₜ[k] e P t ∈ layerPiece P ν ν' 0 := by
    simpa using tmul_mem_tensorPiece (e_mem_degreePiece P s) (e_mem_degreePiece P t)
  have hee : e P s ⊗ₜ[k] e P t * e P s ⊗ₜ[k] e P t = e P s ⊗ₜ[k] e P t := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, e_mul_self, e_mul_self]
  rw [GradedProjective.K0.tensorHom_tmul]
  refine (congrArg (layerClass R P hμ) (GradedProjective.K0.of_eq_of_iso
    (GradedProjective.isoOfEquiv (Y := GradedProjective.ofIdempotent 0 _ he hee)
      (Equiv.punitProd PUnit) (fun _ => ?_) (Matrix.ext fun _ _ => rfl)))).trans
        ((projectiveClass_of _ _ _ _).trans ?_)
  · show (0 : ℤ) = 0 + 0
    rw [add_zero]
  exact SplitK0.of_eq_of_iso (projectiveUnitIso (lam_add_pathWeight hμ) _ _ he hee _
    (sortedMap_e R P lam s t) 0)

/-- The class of a sorted word from `λ` to `μ`, zero for the others. -/
def sortedPathClass (R : RootDatum D X) (P : KLRParameters D k) (lam mu : X)
    (x : List I × List I) : K0 (presentation R P) lam mu :=
  if h : lam + R.seqWeight (sortedSequence x.1 x.2) = mu then
    K0.ofPath (sortedSequence x.1 x.2) h
  else 0

lemma sortedPathClass_eq {x : List I × List I}
    (h : lam + R.seqWeight (sortedSequence x.1 x.2) = mu) :
    sortedPathClass R P lam mu x = K0.ofPath (sortedSequence x.1 x.2) h :=
  dif_pos h

variable [Finite I] [P.IsCyclic]

/-- The terms of one colour of a relation between sorted words not longer than those of that
colour form a relation, in `K₀` and in `U̇ 1_λ`. -/
lemma sum_top_eq_zero (hT : HasTopTests R P lam) (hμ : sortedWeight R lam ν ν' = mu)
    {S : Finset (List I × List I)} {a : List I × List I → LaurentPolynomial ℤ}
    (hS : ∀ x ∈ S, lam + R.seqWeight (sortedSequence x.1 x.2) = mu)
    (hle : ∀ x ∈ S, x.1.length + x.2.length ≤
      (Finsupp.toMultiset ν).card + (Finsupp.toMultiset ν').card)
    (h : ∑ x ∈ S, a x • sortedPathClass R P lam mu x = 0) :
    (∑ x ∈ S with x ∈ Set.range (layerLists (ν := ν) (ν' := ν')),
        a x • sortedPathClass R P lam mu x = 0) ∧
      ∑ x ∈ S with x ∈ Set.range (layerLists (ν := ν) (ν' := ν')),
        integralLaurentHom (a x) • R.residue lam (word (sortedSequence x.1 x.2)) = 0 := by
  set T : Finset (Seq ν × Seq ν') := Finset.univ.filter fun x => layerLists x ∈ S
  have hST : S.filter (fun x => x ∈ Set.range (layerLists (ν := ν) (ν' := ν'))) =
      T.image layerLists := by
    ext x
    simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    exact ⟨fun ⟨hx, y, e⟩ => ⟨y, by rwa [e], e⟩, fun ⟨y, hy, e⟩ => ⟨e ▸ hy, y, e⟩⟩
  let u := ∑ x ∈ T, a (layerLists x) • (GradedProjective.K0.of (seqProj P x.1)
    ⊗ₜ[LaurentPolynomial ℤ] GradedProjective.K0.of (seqProj P x.2))
  let v := GradedProjective.K0.tensorHom (degreePiece P ν) (degreePiece P ν') u
  have hv : layerClass R P hμ v =
      ∑ x ∈ S with x ∈ Set.range (layerLists (ν := ν) (ν' := ν')),
        a x • sortedPathClass R P lam mu x := by
    rw [hST, Finset.sum_image layerLists_injective.injOn]
    simp only [v, u, map_sum, map_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [layerClass_tensorHom hμ, sortedPathClass_eq (hS _ (Finset.mem_filter.1 hx).2)]
    congr 2
    exact sortedPaths_eq _
  have hv0 : v = 0 := by
    refine GradedProjective.eq_zero_of_multiplicity
      (tensorPiece_fg (degreePiece_fg P) (degreePiece_bddBelow P) (degreePiece_fg P)
        (degreePiece_bddBelow P))
      (tensorPiece_bddBelow (degreePiece_bddBelow P) (degreePiece_bddBelow P))
      isAbsolutelyLocal_layer fun Y hY => ?_
    rw [← layerRank_layerClass hT hμ hY, hv]
    have h' := congrArg (layerRank hT hμ hY) h
    rw [← Finset.sum_filter_add_sum_filter_not S
      (fun x => x ∈ Set.range (layerLists (ν := ν) (ν' := ν'))), map_add, map_zero] at h'
    refine Eq.trans ?_ h'
    refine (add_eq_left.2 ?_).symm
    rw [map_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_filter] at hx
    rw [sortedPathClass_eq (hS x hx.1)]
    exact layerRank_smul_ofPath_eq_zero hT hμ hY (isLower_sortedSequence (hle x hx.1) hx.2) _ _
  refine ⟨by rw [← hv, hv0, map_zero], ?_⟩
  rw [hST, Finset.sum_image layerLists_injective.injOn]
  exact sum_residue_eq_zero_of_tensor P
    ((bijective_tensorHom P ν ν').1 (hv0.trans (map_zero _).symm))

/-- A relation between the classes of sorted sequences holds in `U̇ 1_λ`. -/
theorem residue_sum_eq_zero (hT : HasTopTests R P lam)
    {a : List I × List I → LaurentPolynomial ℤ} (S : Finset (List I × List I))
    (hS : ∀ x ∈ S, lam + R.seqWeight (sortedSequence x.1 x.2) = mu)
    (h : ∑ x ∈ S, a x • sortedPathClass R P lam mu x = 0) :
    ∑ x ∈ S, integralLaurentHom (a x) • R.residue lam (word (sortedSequence x.1 x.2)) = 0 := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨⟨p, q⟩, hm, hmax⟩ := S.exists_max_image (fun x => x.1.length + x.2.length) hne
    set ν : I →₀ ℕ := Multiset.toFinsupp (p : Multiset I) with hν
    set ν' : I →₀ ℕ := Multiset.toFinsupp (q : Multiset I) with hν'
    let s : Seq ν := ⟨p, by simp [hν]⟩
    let t : Seq ν' := ⟨q.reverse, by simp [hν']⟩
    have hl : layerLists (s, t) = (p, q) := by simp [layerLists, s, t]
    have hμ : sortedWeight R lam ν ν' = mu := by
      rw [← seqWeight_sortedPaths (R := R) P lam ν ν' (s, (t, ())),
        sortedPaths_eq]
      simpa [s, t] using hS _ hm
    obtain ⟨h₁, h₂⟩ := sum_top_eq_zero (ν := ν) (ν' := ν') hT hμ hS
      (fun x hx => by simpa [hν, hν'] using hmax x hx) h
    rw [← Finset.sum_filter_add_sum_filter_not S
      (fun x => x ∈ Set.range (layerLists (ν := ν) (ν' := ν')))] at h ⊢
    rw [h₁, zero_add] at h
    rw [h₂, zero_add]
    refine ih _ (Finset.filter_ssubset.2 ⟨_, hm, not_not.2 ⟨_, hl⟩⟩)
      (fun x hx => hS x (Finset.mem_filter.1 hx).1) h

/-- When the top layers have tests, a map from the integral form that sends each monomial to the
class of its path is injective. -/
theorem injective_of_hasTopTests (hT : HasTopTests R P lam)
    (γ : R.integralForm lam mu →ₗ[integralLaurent] K0 (presentation R P) lam mu)
    (hγ : ∀ (w : SignedSequence I) (h : lam + R.seqWeight w = mu),
      γ (R.integralOfSeq w h) = K0.ofPath w h) : Function.Injective γ := by
  refine (injective_iff_map_eq_zero γ).2 fun x hx => ?_
  have hmem : ∀ y : R.IdempotentedHom lam mu, R.toResidue lam mu y ∈
      Submodule.span (RatFunc ℚ) ((fun x => R.residue lam (word (sortedSequence x.1 x.2))) ''
        {x : List I × List I | lam + R.seqWeight (sortedSequence x.1 x.2) = mu}) := fun y => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := R.toHom_surjective lam mu y
    show R.residue lam z ∈ _
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      refine (Submodule.span_le.2 ?_) (residue_mem_span_posNeg w)
      rintro _ ⟨p, q, h, rfl⟩
      exact Submodule.subset_span ⟨(p, q), by rw [Set.mem_ofPred_eq, sortedSequence, h, hw], rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 (hmem x.1)
  have hS : ∀ y ∈ l.support, lam + R.seqWeight (sortedSequence y.1 y.2) = mu := fun y hy =>
    (Finsupp.mem_supported _ _).1 hl hy
  have := isFractionRing_ratFunc
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (LaurentPolynomial ℤ)) l.support l
  choose! a ha using hd
  have hd0 : integralLaurentHom (d : LaurentPolynomial ℤ) ≠ 0 := fun h =>
    nonZeroDivisors.coe_ne_zero d (integralLaurentHom_injective (h.trans (map_zero _).symm))
  have ha' : ∀ y ∈ l.support,
      integralLaurentHom (a y) = integralLaurentHom (d : LaurentPolynomial ℤ) * l y := fun y hy =>
    (ha y hy).trans (Algebra.smul_def _ _)
  have hsum : R.toResidue lam mu (integralLaurentHom (d : LaurentPolynomial ℤ) • x.1) =
      ∑ y ∈ l.support,
        integralLaurentHom (a y) • R.residue lam (word (sortedSequence y.1 y.2)) := by
    rw [map_smul, ← hlx, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y hy => by rw [smul_smul, ha' y hy]
  let g : List I × List I → R.integralForm lam mu := fun y =>
    if h : lam + R.seqWeight (sortedSequence y.1 y.2) = mu then
      R.integralOfSeq (sortedSequence y.1 y.2) h
    else 0
  have hx' : laurentIso (d : LaurentPolynomial ℤ) • x =
      ∑ y ∈ l.support, laurentIso (a y) • g y := by
    refine Subtype.ext (R.toResidue_injective lam mu ?_)
    rw [AddSubmonoidClass.coe_finsetSum, map_sum]
    refine hsum.trans (Finset.sum_congr rfl fun y hy => ?_)
    simp only [g, dif_pos (hS y hy)]
    show _ = R.toResidue lam mu
      (integralLaurentHom (a y) • R.ofSeq (sortedSequence y.1 y.2) (hS y hy))
    rw [map_smul, toResidue_ofSeq]
  have h0 : ∑ y ∈ l.support, a y • sortedPathClass R P lam mu y = 0 := by
    have h := congrArg γ hx'
    rw [map_smul, hx, smul_zero, map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun y hy => ?_) h.symm
    rw [map_smul, sortedPathClass_eq (hS y hy)]
    simp only [g, dif_pos (hS y hy), hγ]
    exact (congrArg (· • K0.ofPath (S := presentation R P) (sortedSequence y.1 y.2) (hS y hy))
      (laurentIso.symm_apply_apply (a y))).symm
  rw [residue_sum_eq_zero hT _ hS h0] at hsum
  have := R.toResidue_injective lam mu (hsum.trans (map_zero _).symm)
  exact Subtype.ext ((smul_eq_zero.1 this).resolve_left hd0)

end CategorifiedQuantumGroup

end Canon

end
