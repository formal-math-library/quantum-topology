import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.Classes
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.Fullness
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.SortedSpanning
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.Sorting

/-!
# Products of divided powers generate the Grothendieck group

Every 1-arrow is a summand of a sum of 1-arrows of sorted sequences, and the indecomposable
modules over `R(ν) ⊗ R(ν') ⊗` the closed diagrams give 1-arrows that are local modulo those of
fewer strands, with classes among the combinations of products of divided powers. So these
products generate the Grothendieck group, and a homomorphism from the integral form that sends
them to their classes is surjective.

## Main statements

* `Canon.CategorifiedQuantumGroup.dividedClasses_eq_top`
* `Canon.CategorifiedQuantumGroup.surjective_of_dividedPowerSequence`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents TensorProduct

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  (R : RootDatum D X) (P : KLRParameters D k) [Finite I] [P.IsCyclic]

namespace CategorifiedQuantumGroup

open TwoPresentation KLR SignedIndex

open scoped Classical

/-- The classes of modules over the closed diagrams are multiples of that of the free module. -/
lemma span_circle_eq_top (lam : X) :
    Submodule.span (LaurentPolynomial ℤ)
      {GradedProjective.K0.of (GradedProjective.free (𝒜 := circlePiece R P lam) 0)} = ⊤ := by
  refine GradedProjective.span_local_eq_top (circlePiece_fg R P lam) _ fun W hW => ?_
  rcases subsingleton_or_nontrivial (CircleRing R P lam) with h | h
  · have : Subsingleton (End W) := ⟨fun f g => GradedProjective.hom_ext (Subsingleton.elim _ _)⟩
    exact absurd (Subsingleton.elim (1 : End W) 0) one_ne_zero
  obtain ⟨a, ⟨e⟩⟩ := GradedProjective.exists_iso_free_of_scalars
    (fun _ => exists_smul_one_of_mem_circlePiece R P lam) W hW
  rw [← GradedProjective.K0.of_eq_of_iso e, ← zero_add a,
    ← GradedProjective.K0.of_eq_of_iso (GradedProjective.shiftFreeIso 0 a),
    ← GradedProjective.K0.T_smul_of]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The classes of the 1-arrows on sorted sequences are combinations of those of products of
divided powers. -/
theorem sortedFunctor_class_mem (lam : X) {ν ν' : I →₀ ℕ}
    (Z : GradedProjective (sortedPiece R P lam ν ν')) :
    TwoPresentation.K0.of ((sortedFunctor R P lam ν ν').obj Z) ∈
      dividedClasses R P lam (sortedWeight R lam ν ν') := by
  let f := projectiveClass (seqWeight_sortedPaths (R := R) P lam ν ν') (sortedMap R P lam ν ν')
    fun h => sortedMap_mem_homogeneous R P lam ν ν' h
  suffices h : ∀ x, f x ∈ dividedClasses R P lam (sortedWeight R lam ν ν') by
    have := h (GradedProjective.K0.of Z)
    rwa [show f (GradedProjective.K0.of Z) = _ from projectiveClass_of _ _ _ Z] at this
  intro x
  obtain ⟨y, rfl⟩ := (GradedProjective.bijective_tensorHom (degreePiece_fg P)
    (degreePiece_bddBelow P)
    (tensorPiece_fg (degreePiece_fg P) (degreePiece_bddBelow P) (circlePiece_fg R P lam)
      (circlePiece_bddBelow R P lam))
    (tensorPiece_bddBelow (degreePiece_bddBelow P) (circlePiece_bddBelow R P lam))
    (isAbsolutelyLocal_of_isLocalRing P)
    (GradedProjective.isAbsolutelyLocal_tensor (degreePiece_fg P) (degreePiece_bddBelow P)
      (circlePiece_fg R P lam) (circlePiece_bddBelow R P lam) (isAbsolutelyLocal_of_isLocalRing P)
      (isAbsolutelyLocal_circle R P lam))).2 x
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | tmul a b =>
    obtain ⟨w, rfl⟩ := (GradedProjective.bijective_tensorHom (degreePiece_fg P)
      (degreePiece_bddBelow P) (circlePiece_fg R P lam) (circlePiece_bddBelow R P lam)
      (isAbsolutelyLocal_of_isLocalRing P) (isAbsolutelyLocal_circle R P lam)).2 b
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add c c' hc hc' => rw [map_add, tmul_add, map_add, map_add]; exact add_mem hc hc'
    | tmul c w =>
      obtain ⟨p, rfl⟩ := Submodule.mem_span_singleton.1
        ((span_circle_eq_top R P lam).ge (Submodule.mem_top (x := w)))
      simp only [tmul_smul, map_smul]
      exact Submodule.smul_mem _ _ (sortedPairClass_mem R P lam a c)

variable (lam : X) in
/-- The 1-arrow of an indecomposable module on sorted sequences with `n` strands. -/
inductive IsSortedLocal : ∀ {mu : X}, ℕ → Completion (presentation R P) lam mu → Prop
  | mk (ν ν' : I →₀ ℕ) (Z : GradedProjective (sortedPiece R P lam ν ν'))
      (hZ : IsLocalRing (End Z)) :
      IsSortedLocal (size ν + size ν') ((sortedFunctor R P lam ν ν').obj Z)

omit [P.IsCyclic] [Finite I] in
/-- A sequence with the upward strands on the left is a sorted sequence of its weights. -/
lemma exists_sortedPaths_eq {p q : List I} :
    ∃ (ν ν' : I →₀ ℕ) (s : Seq ν) (t : Seq ν'),
      sortedPaths ν ν' (s, (t, ())) = p.map pos ++ q.map neg ∧
        size ν + size ν' = p.length + q.length := by
  refine ⟨Multiset.toFinsupp p, Multiset.toFinsupp q.reverse,
    ⟨p, (Multiset.toFinsupp_toMultiset _).symm⟩,
    ⟨q.reverse, (Multiset.toFinsupp_toMultiset _).symm⟩, ?_, ?_⟩
  · rw [sortedPaths_eq]
    simp [sortedSequence]
  · simp [size]

/-- A sequence with fewer than `n` entries is a summand of a sum of 1-arrows of indecomposables
with fewer than `n` strands. -/
theorem isSummandOfSum_sortedLocal {lam mu : X} {n : ℕ}
    (M : (presentation R P).ShiftedPath lam mu) (hM : ShortPath n M) :
    IsSummandOfSum (fun Y => ∃ m < n, IsSortedLocal R P lam m Y) (Completion.of M) := by
  refine ((isSummandOfSum_posNeg M).map (Mat_.embedding _ ⋙ toKaroubi _)
    (t := fun Y => ∃ N : (presentation R P).ShiftedPath lam mu,
      ((∃ p q : List I, N.path = p.map pos ++ q.map neg) ∧ N.path.length < n) ∧
        Y = Completion.of N) fun N hN => ⟨N, ⟨hN.1, ?_⟩, rfl⟩).trans ?_
  · rcases hN.2 with ⟨h, -⟩ | h
    · exact h.trans_lt hM
    · exact h.trans hM
  rintro _ ⟨⟨w, hw, d⟩, ⟨⟨p, q, rfl : w = p.map pos ++ q.map neg⟩, hlen⟩, rfl⟩
  obtain ⟨ν, ν', s, t, hst, hsize⟩ := exists_sortedPaths_eq (p := p) (q := q)
  have hmu : mu = sortedWeight R lam ν ν' := by
    rw [← hw, ← hst]
    exact seqWeight_sortedPaths (R := R) P lam ν ν' _
  subst hmu
  have hmem : e P s ⊗ₜ[k] (e P t ⊗ₜ[k] (1 : CircleRing R P lam)) ∈
      sortedPiece R P lam ν ν' 0 :=
    tmul_mem_tensorPiece (i := 0) (j := 0) (e_mem_degreePiece P s)
      (tmul_mem_tensorPiece (i := 0) (j := 0) (e_mem_degreePiece P t) SetLike.GradedOne.one_mem)
  have hid : (e P s ⊗ₜ[k] (e P t ⊗ₜ[k] (1 : CircleRing R P lam))) *
      (e P s ⊗ₜ[k] (e P t ⊗ₜ[k] (1 : CircleRing R P lam))) =
      e P s ⊗ₜ[k] (e P t ⊗ₜ[k] (1 : CircleRing R P lam)) := by
    simp [e_mul_e]
  have key : ∀ (w' : SignedSequence I) (hw' : lam + (presentation R P).quiver.pathWeight w' =
      sortedWeight R lam ν ν'), w' = sortedPaths ν ν' (s, (t, ())) →
      IsSummandOfSum (fun Y => ∃ m < n, IsSortedLocal R P lam m Y)
        (Completion.of ⟨w', hw', d⟩) := by
    rintro w' hw' rfl
    obtain ⟨N, Y, i, r, -, -, hsum, hloc, -⟩ :=
      GradedProjective.exists_local_decomposition (sortedPiece_fg R P lam ν ν')
        (GradedProjective.ofIdempotent d _ hmem hid)
    refine (IsSummandOfSum.of_iso
      (projectiveUnitIso (seqWeight_sortedPaths (R := R) P lam ν ν') (sortedMap R P lam ν ν')
        (fun h => sortedMap_mem_homogeneous R P lam ν ν' h) hmem hid (s, (t, ()))
        (sortedMap_e R P lam s t) d).symm
      (s := fun Y => Y = (sortedFunctor R P lam ν ν').obj
        (GradedProjective.ofIdempotent d _ hmem hid)) rfl).trans ?_
    rintro _ rfl
    refine IsSummandOfSum.map (s := fun W => IsLocalRing (End W)) (sortedFunctor R P lam ν ν')
      ⟨Fin N, inferInstance, Y, r, i, hloc, hsum⟩
      fun W hW => ⟨_, ?_, IsSortedLocal.mk ν ν' W hW⟩
    rw [hsize]
    simpa using hlen
  exact key _ hw hst.symm

/-- Every object is a summand of a sum of 1-arrows of indecomposables on sorted sequences. -/
theorem exists_isSummandOfSum_sortedLocal {lam mu : X}
    (Y : Completion (presentation R P) lam mu) :
    ∃ n, IsSummandOfSum (fun Y => ∃ m < n, IsSortedLocal R P lam m Y) Y := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ i : Y.X.ι, (Y.X.X i).path.length < n :=
    ⟨∑ i, (Y.X.X i).path.length + 1, fun i => Nat.lt_succ_of_le
      (Finset.single_le_sum (f := fun i => (Y.X.X i).path.length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))⟩
  refine ⟨n, (isSummandOfSum_of_mem (factorsThrough_of_entries (s := ShortPath n) (𝟙 Y) Y.p
    (fun i j => AddSubgroup.subset_closure ⟨_, 𝟙 _, _, hn i, Category.id_comp _⟩)
    (by rw [Y.idem, Y.idem]; rfl))).trans ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact isSummandOfSum_sortedLocal R P M hM

attribute [local instance] CategoryTheory.Mat_.linear karoubiLinear

/-- The classes of products of divided powers generate the Grothendieck group. -/
theorem dividedClasses_eq_top (lam mu : X) : dividedClasses R P lam mu = ⊤ := by
  have := fun F : Completion (presentation R P) lam mu =>
    finiteDimensional_completion_hom R P F F
  rw [← Submodule.toAddSubgroup_inj, Submodule.top_toAddSubgroup]
  refine SplitK0.eq_top_of_layers k _ (fun n Y => IsSortedLocal R P lam n Y)
    (exists_isSummandOfSum_sortedLocal R P) fun n Y hY => ?_
  cases hY with
  | mk ν ν' Z hZ =>
    refine ⟨sortedFunctor_class_mem R P lam Z,
      isLocalModulo_of_functor (sortedFunctor R P lam ν ν')
        (isAbsolutelyLocal_sorted R P lam ν ν' Z hZ).isUnit_or_isNilpotent fun f => ?_⟩
    obtain ⟨g, hg⟩ := exists_map_sub_mem_factorsThrough (sortedSpanning R P lam) Z Z f
    refine ⟨g, factorsThrough_le ?_ hg⟩
    rintro _ ⟨M, hM, rfl⟩
    exact isSummandOfSum_sortedLocal R P M hM

/-- A linear map from the integral form that sends products of divided powers to their classes is
surjective. -/
theorem surjective_of_dividedPowerSequence {lam mu : X}
    (γ : R.integralForm lam mu →ₗ[integralLaurent] TwoPresentation.K0 (presentation R P) lam mu)
    (hγ : ∀ (s : List (SignedIndex I × ℕ)) (h : lam + R.seqWeight (expandDivided s) = mu),
      γ ⟨R.dividedMonomial s h, R.dividedMonomial_mem_integralForm s h⟩ =
        TwoPresentation.K0.of (dividedPowerSequence R P s h)) :
    Function.Surjective γ := by
  intro x
  have hx : x ∈ dividedClasses R P lam mu := by
    rw [dividedClasses_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, h, rfl⟩ := hx
    exact ⟨_, hγ s h⟩
  | zero => exact ⟨0, map_zero γ⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add γ a b⟩
  | smul c x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨TwoPresentation.K0.laurentIso c • a, ?_⟩
    rw [map_smul]
    show TwoPresentation.K0.laurentIso.symm (TwoPresentation.K0.laurentIso c) • γ a = _
    rw [TwoPresentation.K0.laurentIso.symm_apply_apply]

end CategorifiedQuantumGroup

end Canon

end
