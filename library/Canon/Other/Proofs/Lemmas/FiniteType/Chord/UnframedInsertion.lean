import Canon.Other.Proofs.FiniteType.LieWeightSystem.Jacobi
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Universal
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Coefficient
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Split
import Canon.Other.Proofs.Lemmas.FiniteType.ChordResolution.Deletion

/-!
# Unframed weight systems that detect `u.t₁`

Written in chord diagrams, an element `u.t₁` is killed by deleting a chord, so it survives in
unframed chord diagrams: some functional satisfying the four-term and one-term relations detects it.
Such a functional lies outside the span of the universal Lie weight systems if these all vanish on
`u.t₁`.
-/

noncomputable section

namespace Canon.FiniteType

open Module JacobiDiagram CircleChordSum

namespace JacobiDiagram

/-- In the Mercedes-Benz diagram with a three-point diagram at its vertex every edge at the circle
leads to an internal vertex. -/
theorem mate_insert_mercedesBenz_pointEnd (P : JacobiDiagram (Skeleton.circles 0) (Fin 3))
    (hP : P.IsThreePointDiagram)
    (p q : Fin ((mercedesBenz.insert (0 : Fin 1) P hP).numPoints (.inl 0))) :
    (mercedesBenz.insert (0 : Fin 1) P hP).mate (pointEnd (.inl 0) p) ≠ pointEnd (.inl 0) q := by
  let a : mercedesBenz.InsertEnd (0 : Fin 1) P :=
    .inl ⟨.inr (.inl ⟨.inl 0, p⟩), fun _ h => Sum.inr_ne_inl h⟩
  change (mercedesBenz.insert (0 : Fin 1) P hP).mate (mercedesBenz.insertEnd (0 : Fin 1) P a) ≠ _
  refine ne_of_eq_of_ne (mate_ofBijection _ _ _ _ _ _ a) ?_
  exact Sum.inl_ne_inr

end JacobiDiagram

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A framed combination differs from the deframing of its unframed class by a multiple of `Θ`. -/
theorem exists_theta_mul_eq_sub_deframe (x : FramedChordSpace R Skeleton.circle n) :
    ∃ y, DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
        (FramedChordSpace.ofDiagram R ChordDiagram.theta) * y =
      DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
        (x - ChordSpace.deframe (ChordSpace.ofFramed R x)) := by
  classical
  induction x using FramedChordSpace.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x x' hx hx' =>
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', hy'⟩ := hx'
    exact ⟨y + y', by simp only [mul_add, hy, hy', map_add, map_sub]; abel⟩
  | smul r x hx =>
    obtain ⟨y, hy⟩ := hx
    exact ⟨r • y, by rw [mul_smul_comm, hy, ← map_smul, smul_sub, map_smul, map_smul]⟩
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    set t := DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
      (FramedChordSpace.ofDiagram R ChordDiagram.theta)
    set l := w.word (.inl 0)
    refine ⟨∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase Finset.univ,
      (-t) ^ (n - J.card - 1) * subElem R l J, ?_⟩
    have hu : subElem R l Finset.univ = DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
        (FramedChordSpace.ofDiagram R (.mk w)) := by
      rw [subElem_univ (Fintype.card_fin n), ← ChordWord.classOf_word_fin]
      refine congrArg _ (congrArg _ (funext fun c => ?_))
      rcases c with c | c
      · rw [Subsingleton.elim c 0]
      · exact c.elim0
    rw [map_sub, ChordSpace.ofFramed_ofDiagram, ChordSpace.deframe_ofDiagram_eq, deframeSum,
      Fintype.card_fin]
    simp only [← subElem.eq_def]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin n))),
      Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul, hu, sub_add_cancel_left,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hlt : J.card < n := by
      have h := Finset.card_lt_card (Finset.ssubset_univ_iff.2 (Finset.ne_of_mem_erase hJ))
      simpa using h
    rw [show n - J.card = n - J.card - 1 + 1 by omega, pow_succ', Nat.add_sub_cancel]
    ring

/-- A combination killed by deleting a chord is determined by its unframed class. -/
theorem deframe_ofFramed_of_chordDeletion_eq_zero [Algebra ℚ R]
    (x : FramedChordSpace R Skeleton.circle n)
    (hx : chordDeletion (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n x) = 0) :
    ChordSpace.deframe (ChordSpace.ofFramed R x) = x := by
  obtain ⟨y, hy⟩ := exists_theta_mul_eq_sub_deframe x
  obtain ⟨k, hk⟩ := exists_chordDeletion_iterate_eq_zero y
  have hy0 : y = 0 := eq_zero_of_chordDeletion_theta_mul k hk (by
    rw [hy, map_sub, map_sub, hx, chordDeletion_deframe, sub_zero])
  rw [hy0, mul_zero] at hy
  have h := congrArg (DirectSum.component R ℕ (FramedChordSpace R Skeleton.circle) n) hy
  rw [map_zero, DirectSum.component.lof_self] at h
  exact (sub_eq_zero.1 h.symm).symm

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Deleting a chord kills every resolution of an element `u.t₁`. -/
theorem chordDeletion_resolution_insertMercedesBenz (u : ThreePointSpace K) (m : ℕ) :
    chordDeletion (DirectSum.lof K ℕ (FramedChordSpace K Skeleton.circle) m
      (ChordResolution.resolution K Skeleton.circle m (insertMercedesBenz K u))) = 0 := by
  refine LinearMap.congr_fun (f := chordDeletion ∘ₗ
    DirectSum.lof K ℕ (FramedChordSpace K Skeleton.circle) m ∘ₗ
      ChordResolution.resolution K Skeleton.circle m ∘ₗ insertMercedesBenz K) (g := 0)
    (JacobiModule.linearMap_ext fun P hP => ?_) u
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, insertMercedesBenz]
  refine (congrArg (fun z => chordDeletion (DirectSum.lof K ℕ
    (FramedChordSpace K Skeleton.circle) m (ChordResolution.resolution K Skeleton.circle m z)))
      (insertion_mk _ _ _ P hP)).trans ?_
  rw [ChordResolution.resolution, JacobiModule.lift_mk]
  exact ChordResolution.chordDeletion_resolveDiagram_eq_zero _
    (mate_insert_mercedesBenz_pointEnd P hP) m

omit [CharZero K] in
/-- An element of three-point diagrams with `2 * n - 3` vertices each gives an element `u.t₁` of
degree `n`. -/
theorem insertMercedesBenz_mem_degreePart {u : ThreePointSpace K} {n : ℕ}
    (hu : u ∈ Submodule.span K {v | ∃ (P : JacobiDiagram (Skeleton.circles 0) (Fin 3))
      (hP : P.IsThreePointDiagram), P.numVertices + 3 = 2 * n ∧ JacobiModule.mk P hP = v}) :
    insertMercedesBenz K u ∈ JacobiModule.degreePart K
      (fun D : JacobiDiagram Skeleton.circle Empty => D.HasNoClosedComponent) n := by
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (insertMercedesBenz K)
    (JacobiModule.degreePart K _ n))).2 ?_ hu)
  rintro _ ⟨P, hP, hn, rfl⟩
  refine Submodule.subset_span ⟨mercedesBenz.insert (0 : Fin 1) P hP,
    hasNoClosedComponent_insert_mercedesBenz P hP, ?_, (insertion_mk _ _ _ P hP).symm⟩
  show (1 - 1 + P.numVertices + ∑ _x : Skeleton.circle.Component, 3 + 0) / 2 = n
  simp
  omega

/-- **A non-zero `u.t₁` of degree `n` is seen by an unframed weight system.** A combination `c` of
chord diagrams is `u.t₁`, and a functional with the four-term and one-term relations is non-zero
on it. -/
theorem exists_unframed_functional_insertMercedesBenz (u : ThreePointSpace K) {n : ℕ}
    (hn : insertMercedesBenz K u ∈ JacobiModule.degreePart K
      (fun D : JacobiDiagram Skeleton.circle Empty => D.HasNoClosedComponent) n)
    (hu : insertMercedesBenz K u ≠ 0) :
    ∃ f : ChordDiagram Skeleton.circle n → K, SatisfiesFourTerm f ∧ SatisfiesOneTerm f ∧
      ∃ c : ChordDiagram Skeleton.circle n →₀ K, Finsupp.linearCombination K f c ≠ 0 ∧
        Finsupp.linearCombination K (ChordDiagram.toClosedJacobiSpace K) c =
          insertMercedesBenz K u := by
  obtain ⟨x, hx⟩ := FramedChordSpace.degreePart_le_range_toClosedJacobiSpace hn
  have hd := chordDeletion_resolution_insertMercedesBenz u n
  rw [← hx, ChordResolution.resolution_toClosedJacobiSpace] at hd
  have hne : ChordSpace.ofFramed K x ≠ 0 := fun h => hu <| by
    rw [← hx, ← deframe_ofFramed_of_chordDeletion_eq_zero x hd, h, map_zero, map_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual K (ChordSpace K Skeleton.circle n),
      φ (ChordSpace.ofFramed K x) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne ((Module.forall_dual_apply_eq_zero_iff K _).1 h)
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have key : ∀ {M : Type _} [AddCommGroup M] [Module K M]
      (F : FramedChordSpace K Skeleton.circle n →ₗ[K] M),
      F (Submodule.Quotient.mk c) =
        Finsupp.linearCombination K (fun D => F (FramedChordSpace.ofDiagram K D)) c := by
    intro M _ _ F
    exact LinearMap.congr_fun (f := F ∘ₗ Submodule.mkQ _)
      (g := Finsupp.linearCombination K fun D => F (FramedChordSpace.ofDiagram K D))
      (Finsupp.lhom_ext fun D r => by
        rw [LinearMap.comp_apply, Finsupp.linearCombination_single, ← map_smul]
        exact congrArg F ((congrArg Submodule.Quotient.mk (by simp)).trans
          (Submodule.Quotient.mk_smul _ r (Finsupp.single D 1)))) c
  refine ⟨fun D => φ (ChordSpace.ofDiagram K D), fun T => ?_, fun D hD => ?_, c, ?_, ?_⟩
  · simpa only [map_sum, map_sub, map_zero] using
      congrArg φ (ChordSpace.satisfiesFourTerm_ofDiagram K T)
  · simp only [ChordSpace.satisfiesOneTerm_ofDiagram K D hD, map_zero]
  · rw [key (ChordSpace.ofFramed K), Finsupp.apply_linearCombination] at hφ
    exact hφ
  · rw [← hx, key (FramedChordSpace.toClosedJacobiSpace K)]
    refine congrArg (fun h => Finsupp.linearCombination K h c) (funext fun D => ?_)
    rw [FramedChordSpace.toClosedJacobiSpace, FramedChordSpace.lift_ofDiagram]

variable [Invertible (2 : K)] [NeZero (2 : K)]

omit [CharZero K] in
/-- A functional of the universal weight system is a coefficient of the regular representation on
the closed Jacobi diagram of the chord diagram. -/
theorem dual_universalLieWeightSystem {L : Type*} [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] {g : LieSuperalgebra K L} {B : LinearMap.BilinForm K L}
    (hB : g.IsMetric B) (φ : Dual K g.EnvelopingAlgebra) (D : ChordDiagram Skeleton.circle n) :
    φ (universalLieWeightSystem hB n D) =
      coefficientWeight hB g.regularRepresentation (φ ∘ₗ LinearMap.applyₗ 1)
        (D.toClosedJacobiSpace K) := by
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  refine Eq.trans ?_ (coefficientWeight_mk hB _ _ w.toJacobiDiagram
    w.hasNoClosedComponent_toJacobiDiagram).symm
  show φ (g.envelopingWordValue B (w.word (.inl 0)).get) = _
  rw [g.dual_envelopingWordValue]
  symm
  refine lieValue_eq_contract hB w.toJacobiDiagram rfl _ fun q q' => ?_
  have hlab := w.isEdgeLabelling_toJacobiDiagram
  have hval := fun q => w.wordLabel_point ⟨.inl 0, q⟩
  constructor
  · intro h
    by_cases hq : q = q'
    · exact .inl hq
    · refine .inr (hlab.2 _ _ (fun e => hq ?_) ?_)
      · simpa [pointEnd, eq_comm] using e
      · show ChordWord.wordLabel w.word _ = ChordWord.wordLabel w.word _
        exact (hval q').trans ((congrArg some h.symm).trans (hval q).symm)
  · rintro (rfl | h)
    · rfl
    · have h' := hlab.1 (pointEnd (.inl 0) q)
      rw [h] at h'
      exact (Option.some.inj ((hval q').symm.trans (h'.trans (hval q)))).symm

/-- If the universal weight systems of all direct sums of simple Lie superalgebras vanish on a
combination of chord diagrams, a functional that does not is outside their span. -/
theorem notMem_simpleLieWeightSystems {f : ChordDiagram Skeleton.circle n → K}
    {c : ChordDiagram Skeleton.circle n →₀ K} (hf : Finsupp.linearCombination K f c ≠ 0)
    (h : ∀ (d : ℕ) (g : LieSuperalgebra K (Fin d → K)) (B : LinearMap.BilinForm K (Fin d → K))
      (hB : g.IsMetric B), g.IsDirectSumOfSimple → ∀ φ : Dual K g.EnvelopingAlgebra,
        coefficientWeight hB g.regularRepresentation (φ ∘ₗ LinearMap.applyₗ 1)
          (Finsupp.linearCombination K (ChordDiagram.toClosedJacobiSpace K) c) = 0) :
    f ∉ simpleLieWeightSystems K n := by
  intro hmem
  refine hf ?_
  let E : (ChordDiagram Skeleton.circle n → K) →ₗ[K] K :=
    ∑ D ∈ c.support, c D • LinearMap.proj D
  have hE : ∀ W, Finsupp.linearCombination K W c = E W := fun W => by
    simp [E, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hE]
  refine (Submodule.span_le (p := LinearMap.ker E)).2 ?_ hmem
  rintro _ ⟨d, g, B, hB, hg, φ, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hE, ← h d g B hB hg φ,
    Finsupp.apply_linearCombination]
  exact congrArg (fun W => Finsupp.linearCombination K W c)
    (funext fun D => dual_universalLieWeightSystem hB φ D)

end Canon.FiniteType
