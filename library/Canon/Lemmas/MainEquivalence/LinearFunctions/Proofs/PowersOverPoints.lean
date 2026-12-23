import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.HomologyByDegrees
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.NearSections
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedClasses

/-!
# Homology of powers of a sum over the points of finite subsets

Let a class of sheaves over the Ran space of a proper connected curve be the sum, over the points of
the finite subsets, of the values of a family of local systems at these points.  Its powers are the
sums of the products of values at tuples of points of the subsets.  The homology of these powers
over the Ran space is the homology of the products of values over all tuples of points.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main results

* `MainEquivalence.isPullback_relabelMarks`: marks of two kinds.
* `MainEquivalence.isPushedClass_subset`: the powers are sums over tuples of points.
* `MainEquivalence.isPushedClass_pow_iff`: their homology.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence SatakeTheory.Tori

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- The finite subsets with marks of two kinds are a fibre product over the Ran space. -/
theorem isPullback_relabelMarks (X : Over (Spec (CommRingCat.of k))) {ι κ τ : Type u} {φ : ι → τ}
    {ψ : κ → τ} (h : Function.Bijective (Sum.elim φ ψ)) :
    IsPullback (Hom.points (relabelMarks X φ)) (Hom.points (relabelMarks X ψ))
      (Hom.points (markedRan.subset X ι)) (Hom.points (markedRan.subset X κ)) := by
  refine isPullback_functorDeRham (IsPullback.of_forall_isPullback_app fun R => ?_)
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun p q ⟨h₁, h₂⟩ => ?_, fun p q hpq => ?_⟩
  · refine Subtype.ext (Prod.ext (congrArg (·.1.1) h₁ :) (funext fun i => ?_))
    obtain ⟨i | i, rfl⟩ := h.2 i
    · exact (congrArg (·.1.2 i) h₁ :)
    · exact (congrArg (·.1.2 i) h₂ :)
  · let f := Equiv.ofBijective _ h
    have hf (i) : f.symm (Sum.elim φ ψ i) = i := f.symm_apply_apply i
    refine ⟨⟨(p.1.1, fun i => Sum.elim p.1.2 q.1.2 (f.symm i)), ?_⟩, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      have hq : Set.range q.1.2 ⊆ p.1.1.1 := (congrArg Subtype.val hpq).symm ▸ q.2
      rcases hi : f.symm i with j | j
      · exact p.2 ⟨j, (congrArg (Sum.elim p.1.2 q.1.2) hi).symm⟩
      · exact hq ⟨j, (congrArg (Sum.elim p.1.2 q.1.2) hi).symm⟩
    · exact Subtype.ext (Prod.ext rfl (funext fun i => congrArg (Sum.elim _ _) (hf (.inl i))))
    · exact Subtype.ext (Prod.ext hpq (funext fun i => congrArg (Sum.elim _ _) (hf (.inr i))))

variable [CharZero k]

/-- Along maps with fully faithful pullback, classes are the homology of their pullbacks. -/
theorem isPushedClass_pullbackClass {P S : Prestack k} {p : P ⟶ S}
    (h : (sheafPullback p).Full ∧ (sheafPullback p).Faithful) (a : SheafClasses S) :
    IsPushedClass p (pullbackClass p a) a := by
  obtain ⟨y, rfl⟩ := exists_sheafClass_eq a
  rw [pullbackClass_sheafClass, isPushedClass_sheafClass_iff]
  have := h.1
  have := h.2
  have hu : (sheafPullback p).IsUniversalArrowTo (𝟙 ((sheafPullback p).obj (SSet.hoObj y))) :=
    fun W => by simpa using (Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ W
  exact ⟨_, hu⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {S B : Prestack k}
  {σ : prod S (schemeDeRham X) ⟶ B} {c : SheafClasses B} {e : SheafClasses (prod S (ranSpace X))}

/-- **The powers of a sum over the points** of finite subsets are the sums over tuples of points. -/
theorem isPushedClass_subset (he : IsPushedClass (prod.map (𝟙 S) (markedRan.subset X PUnit))
    (pullbackClass (valueAtMark X σ) c) e) (ι : Type u) [Fintype ι] :
    IsPushedClass (prod.map (𝟙 S) (markedRan.subset X ι))
      (pullbackClass (prod.map (𝟙 S) (markedRan.tuple X ι)) (valuesClass σ fun _ => c))
      (e ^ Fintype.card ι) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  induction n generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
    have : IsIso ((subsetsWithMarks (algebraPoints X) ι).ι ≫ FunctorToTypes.prod.fst) :=
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun R => (isIso_iff_bijective _).2
        ⟨fun p q h => Subtype.ext (Prod.ext h (funext fun i => isEmptyElim i)),
          fun A => ⟨⟨(A, isEmptyElim), by rintro _ ⟨i, -⟩; exact isEmptyElim i⟩, rfl⟩⟩
    have : IsIso (markedRan.subset X ι) := Functor.map_isIso _ _
    have : IsIso (prod.map (𝟙 S) (markedRan.subset X ι)) :=
      ⟨prod.map (𝟙 S) (inv (markedRan.subset X ι)),
        (prodMap_of_comp S (IsIso.hom_inv_id _)).trans (prodMap_id S _),
        (prodMap_of_comp S (IsIso.inv_hom_id _)).trans (prodMap_id S _)⟩
    have := isEquivalence_sheafPullback_of_isIso (prod.map (𝟙 S) (markedRan.subset X ι))
    have h := isPushedClass_pullbackClass (p := prod.map (𝟙 S) (markedRan.subset X ι))
      ⟨inferInstance, inferInstance⟩ 1
    rw [map_one] at h
    rwa [hn, pow_zero, valuesClass, Fintype.prod_empty, map_one]
  | succ n ih =>
    classical
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (hn ▸ n.succ_pos)
    let κ : Type u := {i // i ≠ i₀}
    let φ (_ : PUnit.{u + 1}) : ι := i₀
    let ψ (i : κ) : ι := i
    have hB : Function.Bijective (Sum.elim φ ψ) := by
      refine ⟨Function.Injective.sumElim (fun _ _ _ => rfl) Subtype.val_injective
        fun _ i h => i.2 h.symm, fun i => ?_⟩
      by_cases hi : i = i₀
      · exact ⟨.inl .unit, hi.symm⟩
      · exact ⟨.inr ⟨i, hi⟩, rfl⟩
    have hκ : Fintype.card κ = n := by
      have := Fintype.card_congr (Equiv.ofBijective _ hB)
      rw [Fintype.card_sum, Fintype.card_punit, hn] at this
      omega
    have hl (ι : Type u) : SSet.leftFibrations
        (Hom.points (prod.map (𝟙 S) (markedRan.subset X ι))) :=
      MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (Tori.isPullback_prodMap_id S (markedRan.subset X ι)).flip
          (leftFibrations_markedRan_subset X ι)
    have h₁ := (ih κ hκ).mul_pullback (q := 𝟙 _) (r := 𝟙 _)
      (isUniversallyLeftAdjointable_prodMap_subset X κ S) (hl κ) (IsPullback.id_horiz _) e
    have h₂ := he.mul_pullback (isUniversallyLeftAdjointable_prodMap_subset X PUnit S) (hl _)
      (isPullback_prodMap_square S (isPullback_relabelMarks X hB))
      (pullbackClass (prod.map (𝟙 S) (markedRan.tuple X κ)) (valuesClass σ fun _ => c))
    rw [mul_comm, RankOne.DerivedPoint.pullbackClass_id_apply,
      RankOne.DerivedPoint.pullbackClass_id_apply, ← pow_succ, hκ] at h₁
    have h₃ := h₂.comp_iff.2 h₁
    have e₁ {κ : Type u} (f : κ → ι) := (prodMap_of_comp S (relabelMarks_tuple X f)).trans
      (prodMap_of_comp S rfl).symm
    have e₂ : pullbackClass (valueAtMark X σ) c = pullbackClass (prod.map (𝟙 S)
        (markedRan.tuple X PUnit)) (valuesClass σ fun _ : PUnit => c) := by
      rw [valuesClass, Fintype.prod_unique, pullbackClass_pullbackClass, ← Category.assoc,
        prodMap_of_comp S rfl]
      rfl
    rw [prodMap_of_comp S (relabelMarks_subset X ψ), e₂, pullbackClass_pullbackClass,
      pullbackClass_pullbackClass, e₁, e₁, ← pullbackClass_pullbackClass,
      ← pullbackClass_pullbackClass, ← map_mul] at h₃
    rw [hn, valuesClass_eq_mul hB]
    exact h₃

/-- **Homology of the powers** of a sum over the points of finite subsets. -/
theorem isPushedClass_pow_iff [GeometricallyConnected X.hom]
    (he : IsPushedClass (prod.map (𝟙 S) (markedRan.subset X PUnit))
      (pullbackClass (valueAtMark X σ) c) e) (ι : Type u) [Fintype ι] {g : SheafClasses S} :
    IsPushedClass (prod.fst S (ranSpace X)) (e ^ Fintype.card ι) g ↔
      IsPushedClass (prod.fst S (tuplesDeRham X ι)) (valuesClass σ fun _ => c) g := by
  have h := (isPushedClass_pullbackClass (full_and_faithful_prodMap_tuple S ι)
    (valuesClass σ fun _ => c)).comp_iff (q := prod.fst S (tuplesDeRham X ι)) (g := g)
  rw [← (isPushedClass_subset he ι).comp_iff, ← h, prodMap_fst, prodMap_fst]

end MainEquivalence

end
