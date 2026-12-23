import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.UntwistField
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.FibreSheaves
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TensorCocones

/-!
# Transports of sheaves keep colimits

In a full family of sheaves on spaces over operations, transport along an operator keeps colimit
cocones in one input of each output, the others being constant up to equivalence, and colimit
cocones over sifted shapes in all inputs.

See more: Lurie, *Higher algebra*, Definition 3.1.1.18.

## Main results

* `SatakeTheory.isColimitCocone_transport_of_input`
* `SatakeTheory.isColimitCocone_transport_of_isSifted`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

section Tensor

variable {k : Type u} [Field k] [CharZero k] {K L : SSet.{u + 1}} {n : ℕ} {V : Prestack k}
  {U : Fin n → Prestack k} {φ : ∀ i, V ⟶ U i} {s : ∀ i, L ⟶ (Prestack.QCoh (U i) : SSet.{u + 1})}
  {x : L ⟶ (Prestack.QCohTensor V : SSet.{u + 1})}
  {r : Fin n → (L ⊗ Δ[1] ⟶ (Prestack.QCohTensor V : SSet.{u + 1}))}
  {b : L ⟶ (Prestack.QCoh V : SSet.{u + 1})}
  {t : L ⊗ Δ[1] ⟶ (Prestack.QCohTensor V : SSet.{u + 1})}
  (ht : IsPointwiseTensorOf (Prestack.qcohProj V)
    (fun i => s i ≫ Prestack.underlyingPullback (φ i)) x r b t) (hK : ∀ n, Small.{u} (K.obj n))
  {D : K ⊗ Δ[1] ⟶ L} {d : L _⦋0⦌} (hD : ι₁ ≫ D = SSet.const d)

include ht hK hD

/-- **Tensor products of pulled back sheaves keep colimits in one factor**, when the others are
constant up to equivalence. -/
theorem isColimitCocone_tensorPullback (i : Fin n)
    (hi : InfinityCat.IsColimitCocone (D ≫ s i) ((s i).app _ d))
    (hj : ∀ j ≠ i, HasInvertibleLegs (D ≫ s j)) :
    InfinityCat.IsColimitCocone (D ≫ b) (b.app _ d) := by
  have := quasicategory_dgAlgebra k
  have := fun i => Prestack.quasicategory_qcoh (U i)
  have := Prestack.quasicategory_qcoh V
  have := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) V
  have hp : PreservesColimitsOfShape K (Prestack.underlyingPullback (φ i)) :=
    (preservesSmallColimits_iff.{u} _).1
      (Prestack.preservesSmallColimits_underlyingPullback_field (φ i)) K hK
  refine isColimitCocone_of_isPointwiseTensorOf
    (Prestack.isCompatibleWithColimitsOfShape_qcohProj_field V K hK) ht i hD ?_
    fun j hji => ?_
  · rw [← Category.assoc]
    exact hp (D ≫ s i) ((s i).app _ d) hi
  · rw [← Category.assoc]
    exact (hj j hji).comp (Prestack.underlyingPullback (φ j))

/-- **Tensor products of pulled back sheaves keep sifted colimits.** -/
theorem isColimitCocone_tensorPullback_of_isSifted (hKs : InfinityCat.IsSifted K)
    (h : ∀ i, InfinityCat.IsColimitCocone (D ≫ s i) ((s i).app _ d)) :
    InfinityCat.IsColimitCocone (D ≫ b) (b.app _ d) := by
  have := quasicategory_dgAlgebra k
  have := fun i => Prestack.quasicategory_qcoh (U i)
  have := Prestack.quasicategory_qcoh V
  have := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) V
  refine isColimitCocone_of_isSifted (C := ⟨_, Prestack.qcohProj V, inferInstance⟩) hKs
    (Prestack.isCompatibleWithColimitsOfShape_qcohProj_field V K hK) ht hD fun i => ?_
  have hp : PreservesColimitsOfShape K (Prestack.underlyingPullback (φ i)) :=
    (preservesSmallColimits_iff.{u} _).1
      (Prestack.preservesSmallColimits_underlyingPullback_field (φ i)) K hK
  rw [← Category.assoc]
  exact hp (D ≫ s i) ((s i).app _ d) (h i)

end Tensor

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W L : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a))
  {P : Set ((operationSheaves ω a) _⦋0⦌)} (hP : IsClosedUnderEquivalences P)
  (hA : IsCoCartesianFibration (fullPartProj P))
  (hend : ∀ e, IsUniversalEdge (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) e →
      (operationSheaves ω a).δ 1 e ∈ P → (operationSheaves ω a).δ 0 e ∈ P)
  {Y Z : O} {f : Y ⟶ Z} (M : ∀ c, OutputMaps hW f c)
  (hM : ∀ c, Prestack.IsUniversallyLeftAdjointable (M c).toOutput)
  {T : (fibre (fullPartProj P) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
    fibre (fullPartProj P) (nerveEquiv.symm Z)}
  (hT : IsAssociatedFunctor (fullPartProj P) (nerve.edgeMk f) T)
  {S : ∀ i, (fibre (fullPartProj P) (ComposableArrows.mk₀ Y) : SSet.{u + 1}) ⟶
    (Prestack.QCoh (positionPrestack hW (ComposableArrows.mk₀ Y) i) : SSet.{u + 1})}
  (hS : ∀ i, IsPositionSheaf hW (S i)) (hL : ∀ n, Small.{u} (L.obj n))
  {D : L ⊗ Δ[1] ⟶ (fibre (fullPartProj P) (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
  {d : (fibre (fullPartProj P) (ComposableArrows.mk₀ Y) : SSet.{u + 1}) _⦋0⦌}
  (hD : ι₁ ≫ D = SSet.const d)

include hP hA hend hM hT hS hL hD

/-- **Transport keeps colimits in one input**, when the sheaves at the others are constant up to
equivalence. -/
theorem isColimitCocone_transport_of_input (h : ∀ c, ∃ i, positionMap π f i = some c ∧
      InfinityCat.IsColimitCocone (D ≫ S i) ((S i).app _ d) ∧
      ∀ j ≠ i, positionMap π f j = some c → HasInvertibleLegs (D ≫ S j)) :
    InfinityCat.IsColimitCocone (D ≫ T) (T.app _ d) := by
  choose S' hS' using exists_isPositionSheaf hW hP (ComposableArrows.mk₀ Z)
  refine isColimitCocone_of_isPositionSheaf hW hP hS' (ι₁_comp_comp_eq_const T hD) fun c => ?_
  obtain ⟨l, x, pr, b, t, hl, ht, e⟩ := exists_transport_formula hW hP hA hend M hM hT hS hS' c
  have := Prestack.quasicategory_qcoh (positionPrestack hW (ComposableArrows.mk₀ Z) c)
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hD).2
    (hl.isColimitCocone (h := D ≫ b) (x := b.app _ d) ?_)
  obtain ⟨i, hi, hc, hj⟩ := h c
  obtain ⟨i, rfl⟩ := ((M c).mem_range i).1 hi
  exact isColimitCocone_tensorPullback ht hL hD i hc fun j hji =>
    hj ((M c).input j) (fun e => hji ((M c).strictMono.injective e))
      (((M c).mem_range _).2 ⟨j, rfl⟩)

/-- **Transport keeps sifted colimits.** -/
theorem isColimitCocone_transport_of_isSifted (hLs : InfinityCat.IsSifted L)
    (h : ∀ i, InfinityCat.IsColimitCocone (D ≫ S i) ((S i).app _ d)) :
    InfinityCat.IsColimitCocone (D ≫ T) (T.app _ d) := by
  choose S' hS' using exists_isPositionSheaf hW hP (ComposableArrows.mk₀ Z)
  refine isColimitCocone_of_isPositionSheaf hW hP hS' (ι₁_comp_comp_eq_const T hD) fun c => ?_
  obtain ⟨l, x, pr, b, t, hl, ht, e⟩ := exists_transport_formula hW hP hA hend M hM hT hS hS' c
  have := Prestack.quasicategory_qcoh (positionPrestack hW (ComposableArrows.mk₀ Z) c)
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hD).2
    (hl.isColimitCocone (h := D ≫ b) (x := b.app _ d) ?_)
  exact isColimitCocone_tensorPullback_of_isSifted ht hL hD hLs fun i => h ((M c).input i)

end SatakeTheory

end
