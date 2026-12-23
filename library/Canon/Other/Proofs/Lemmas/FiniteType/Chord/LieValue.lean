import Canon.Other.Proofs.FiniteType.WeightSystem
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Inclusion
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.JacobiInvariance

/-!
# Lie values of chord diagrams read from a base point

For a linear functional of a representation, the Lie values of chord diagrams read from a fixed
base point satisfy the four-term relations: no rotation of the circle is needed for them.
-/

namespace Canon.FiniteType

open Module JacobiDiagram

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {g : LieSuperalgebra K L} {B : LinearMap.BilinForm K L}
  {V : Type*} [AddCommGroup V] [Module K V] {G : SuperGrading K V}

/-- The value of a closed diagram without internal vertices is the contraction of the form along
any word that pairs the points as its edges do. -/
theorem lieValue_eq_contract (hB : g.IsMetric B) (D : JacobiDiagram Skeleton.circle Empty)
    (h0 : D.numVertices = 0)
    (Ψ : MultilinearMap K (fun _ : Fin (D.numPoints (.inl 0)) => L) K) {α : Type*} [DecidableEq α]
    {v : Fin (D.numPoints (.inl 0)) → α}
    (hpair : ∀ q q', v q = v q' ↔ q = q' ∨ D.mate (pointEnd (.inl 0) q) = pointEnd (.inl 0) q') :
    D.lieValue g B D.pointsEquiv Ψ = contract g.toSuperGrading B v Ψ := by
  have hb := g.toSuperGrading.isHomogeneousBasis_homogeneousBasis
  let e : Fin (D.numPoints (.inl 0)) ≃ D.Ends :=
    { toFun := fun q => .inr (D.pointsEquiv q)
      invFun := Sum.elim (fun z => (Fin.cast h0 z.1).elim0) D.pointsEquiv.symm
      left_inv := fun q => by simp
      right_inv := Sum.rec (fun z => (Fin.cast h0 z.1).elim0) fun z => by simp }
  have he : ∀ z, (D.rowEquiv D.pointsEquiv).symm (e z) =
      finSumFinEquiv (Sum.inr z) := fun z => by
    simp [e, rowEquiv]
  refine contractInBasis_congr_pairing hb hB.nondegenerate hB.even hB.supersymm D.mate_involutive
    D.mate_ne e (fun q q' => ?_) (D.rowEquiv D.pointsEquiv) (fun q q' => ?_) _ _ fun i _ => ?_
  · rw [hpair, e.injective.eq_iff]
    rfl
  · simp only [Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact .inl h
      · exact .inr ((D.rowEquiv D.pointsEquiv).symm_apply_eq.1 h)
    · rintro (rfl | h)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨by rw [← h, mate_mate, Equiv.symm_apply_apply],
          by rw [h, Equiv.symm_apply_apply]⟩
  · rw [D.blockForm_rowEquiv D.pointsEquiv g.toSuperGrading.homogeneousBasis Ψ, labelForm]
    have hw0 : IsEmpty (Fin D.numVertices) := ⟨fun w => (Fin.cast h0 w).elim0⟩
    rw [Fintype.prod_empty, one_mul]
    have hsign : orderSign K (e.symm) ((D.rowEquiv D.pointsEquiv).symm)
        (g.toSuperGrading.homogeneousParity ∘ i) = 1 := by
      rw [← orderSign_comp e, orderSign_congr (π₁ := (id : _ → Fin (D.numPoints (.inl 0))))
        (π₁' := (id : _ → Fin (D.numPoints (.inl 0)))) (fun x y => by simp)
        (fun x y => by simp [he]), orderSign_self]
    rw [hsign, one_mul]
    rfl

theorem lieValue_toJacobiDiagram (hB : g.IsMetric B) {n : ℕ}
    (w : ChordWord Skeleton.circle (Fin n))
    (Ψ : ∀ m, MultilinearMap K (fun _ : Fin m => L) K) :
    w.toJacobiDiagram.lieValue g B w.toJacobiDiagram.pointsEquiv (Ψ _) =
      contract g.toSuperGrading B (w.word (.inl 0)).get (Ψ _) :=
  lieValue_eq_contract hB w.toJacobiDiagram rfl _
    fun q q' => by
      constructor
      · intro h
        by_cases hq : q = q'
        · exact .inl hq
        · exact .inr (w.isEdgeLabelling_toJacobiDiagram.2 _ _
            (fun e => hq (by simpa [pointEnd] using e.symm))
            ((w.wordLabel_point ⟨.inl 0, q'⟩).trans
              ((congrArg some h.symm).trans (w.wordLabel_point ⟨.inl 0, q⟩).symm)))
      · rintro (rfl | h)
        · rfl
        · exact (Option.some.inj ((w.wordLabel_point ⟨.inl 0, q'⟩).symm.trans
            ((congrArg (ChordWord.wordLabel w.word) h.symm).trans
              ((w.isEdgeLabelling_toJacobiDiagram.1 _).trans
                (w.wordLabel_point ⟨.inl 0, q⟩))))).symm

/-- An isomorphism that keeps the points on the circle keeps the value of every functional. -/
theorem lieValue_coefficientForm_congr (hB : g.IsMetric B) (ρ : g.Representation G)
    (φ : Module.End K V →ₗ[K] K) {D D' : JacobiDiagram Skeleton.circle Empty} (e : D.Iso D')
    (he : e.pointPerm = fun _ => 1) :
    D'.lieValue g B D'.pointsEquiv (ρ.coefficientForm φ _) =
      D.lieValue g B D.pointsEquiv (ρ.coefficientForm φ _) := by
  have key : ∀ k' (h' : D.numPoints (.inl 0) = k'), IsRenumberedForm g (finCongr h')
      (ρ.coefficientForm φ (D.numPoints (.inl 0))) (ρ.coefficientForm φ k') := by
    rintro k' rfl x t hx ht
    simp [orderSign_self]
  refine lieValue_eq_of_iso hB e D.pointsEquiv D'.pointsEquiv
    (finCongr (congrFun e.numPoints_eq (.inl 0))) (fun q => ?_) (key _ _)
  show relabelEnd e.vertexEquiv e.rotation e.numPoints_eq (fun x => e.pointPerm x) e.legEquiv
    (pointEnd (.inl 0) q) = _
  simp only [he]
  rfl

/-- Functionals of a representation, read from a base point, satisfy the four-term relations. -/
theorem satisfiesFourTerm_of_coefficientForm (hB : g.IsMetric B) (ρ : g.Representation G)
    (φ : Module.End K V →ₗ[K] K) {n : ℕ} {f : ChordDiagram Skeleton.circle n → K}
    (hf : ∀ w : ChordWord Skeleton.circle (Fin n),
      f (ChordDiagram.mk w) =
        contract g.toSuperGrading B (w.word (.inl 0)).get (ρ.coefficientForm φ _)) :
    SatisfiesFourTerm f := by
  intro T
  let F : JacobiDiagram Skeleton.circle Empty → K := fun D =>
    D.lieValue g B D.pointsEquiv (ρ.coefficientForm φ _)
  have hF : ∀ w, f (ChordDiagram.mk w) = F w.toJacobiDiagram := fun w =>
    (hf w).trans (lieValue_toJacobiDiagram hB w fun m => ρ.coefficientForm φ m).symm
  have hstu : ∀ r ∈ T.fixedEnds,
      f (T.insertAfter r) - f (T.insertBefore r) = F (T.mergedDiagram r) := by
    rintro ⟨c, i⟩ -
    obtain rfl : c = .inl 0 := by
      rcases c with c | c
      · exact congrArg _ (Subsingleton.elim _ _)
      · exact c.elim0
    obtain ⟨e, he⟩ := T.exists_iso_swapPoints (p := ⟨.inl 0, i⟩)
    have hp := T.lt_numPoints_afterDiagram ⟨.inl 0, i⟩
    have hm := (T.afterDiagram ⟨.inl 0, i⟩).lieValue_mergePoints hB ρ φ i hp
    refine (congrArg₂ (· - ·) (hF _) (hF _)).trans (Eq.trans ?_ hm.symm)
    exact congrArg (_ - ·) ((lieValue_coefficientForm_congr hB ρ φ e he).trans
      (lieValue_pointsEquiv_rewire _ _ _))
  obtain ⟨p, q, hpq, hends⟩ := Finset.card_eq_two.1 T.card_fixedEnds
  obtain ⟨e, he⟩ := T.exists_iso_flipVertex hpq hends
  rw [Finset.sum_congr rfl hstu, hends, Finset.sum_pair hpq,
    show F (T.mergedDiagram q) = _ from lieValue_coefficientForm_congr hB ρ φ e he]
  exact (congrArg (_ + ·) (lieValue_pointsEquiv_rewire _ _ _)).trans
    (lieValue_add_flipVertex hB (T.mergedDiagram p) _ _ _)

end Canon.FiniteType
