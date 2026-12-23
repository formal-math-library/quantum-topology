import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeilRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Core
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SumWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ZeroStalks

/-!
# The weights of constant Weil sheaves of rank one

## Main results

* `WebsterWilliamson.Weil.hasWeight_rankOneSheaf_iff`: on the stack of a closed braid, such a sheaf
  has the weight of its Frobenius automorphism, and it has no weights if this is not a Weil number.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

namespace WebsterWilliamson

/-- If the second operator fixes an element that is not zero, then the first one has an eigenvalue
in both sets. -/
theorem IsKilledBy.exists_mem {K : Type} [Field K] [IsAlgClosed K]
    {X : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} {A B : Set K} (hA : IsKilledBy A X)
    (hB : HasEigenvaluesIn B X) {v : X} (hv : v ≠ 0) (hv' : X.ρ (1, .ofAdd 1) v = v) :
    ∃ α ∈ A, α ∈ B :=
  Set.not_disjoint_iff.1 fun h ↦ hv (hA.map_eq_zero hB h (𝟙 X) hv')

/-- Bounds for the eigenvalues on the product of the members of a projective system hold for the
eigenvalues on the limit. -/
theorem mem_of_hasEigenvaluesIn_productRep {O K : Type} [CommRing O] [Field K] [Algebra O K]
    [Module.Flat O K] {A : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O))} {U : Set K}
    (h : HasEigenvaluesIn U ((productRep O ⋙ extendRep O K _).obj A)) {α : K}
    (hα : withEigenvalue α ((mapEndomorphism lim).obj A)) : α ∈ U := by
  obtain ⟨v, hv, h₀⟩ := Module.End.HasEigenvalue.exists_hasEigenvector
    (f := (limitEnd A).baseChange K) hα
  let f := (limitProduct A).baseChange K
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap _ injective_limitProduct
  refine h α (f v) ((map_ne_zero_iff f hf).2 h₀) ?_ ?_
  · have h₁ : productShift A ∘ₗ limitProduct A = limitProduct A := LinearMap.ext fun y ↦ by
      simpa [sub_eq_zero] using (exact_limitProduct (A := A) _).2 ⟨y, rfl⟩
    refine (congrArg (fun g ↦ LinearMap.baseChange K g (f v)) productRep_ρ.2).trans ?_
    exact congr($((LinearMap.baseChange_comp ..).symm.trans
      (congrArg (LinearMap.baseChange K) h₁)) v)
  · refine (congrArg (fun g ↦ LinearMap.baseChange K g (f v)) productRep_ρ.1).trans ?_
    refine congr($((LinearMap.baseChange_comp ..).symm.trans ((congrArg (LinearMap.baseChange K)
      limitProduct_comp.symm).trans (LinearMap.baseChange_comp ..))) v).trans ?_
    exact (congrArg f (Module.End.mem_eigenspace_iff.1 hv)).trans (f.map_smul α v)

/-- A property of the value of a composite functor, in terms of an isomorphic composite. -/
theorem prop_of_comp_iso {A B C D Z : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* Z] {P : ObjectProperty Z} [P.IsClosedUnderIsomorphisms] {L : A ⥤ B} {I : A ⥤ C}
    {T : B ⥤ D} {L' : C ⥤ D} {H : C ⥤ Z} {H' : D ⥤ Z} (e : L ⋙ T ≅ I ⋙ L') (e' : L' ⋙ H' ≅ H)
    {Y : A} (h : P (H'.obj (T.obj (L.obj Y)))) : P (H.obj (I.obj Y)) :=
  P.prop_of_iso (H'.mapIso (e.app Y) ≪≫ e'.app _) h

open QuotientStack

namespace Weil

/-- A unit is a Weil number if its powers in an algebraic closure of `ℚ_ℓ` are. -/
theorem isWeilNumber_of_algebraMap_pow {ℓ : ℕ} [Fact ℓ.Prime]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    {u : IntegerRing E} {q r : ℕ} (hr : r ≠ 0) {v : ℤ}
    (h : IsWeilNumber (q ^ r) v (algebraMap _ (AlgebraicClosure ℚ_[ℓ]) u ^ r)) :
    IsWeilNumber q v (algebraMap _ (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
  have : Algebra.IsAlgebraic (IntegerRing E) (FractionRing (IntegerRing E)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : Algebra.IsAlgebraic (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) :=
    .trans _ (FractionRing (IntegerRing E)) _
  let σ : AlgebraicClosure (FractionRing (IntegerRing E)) →ₐ[IntegerRing E]
    AlgebraicClosure ℚ_[ℓ] := IsAlgClosed.lift
  exact isWeilNumber_of_algHom σ.toRingHom ((σ.commutes u).symm ▸ isWeilNumber_of_pow hr h)

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {u : (IntegerRing E)ˣ}

section Stalks

variable {S : QuotientStack k} [S.IsAlgebraic]

variable (S F u) in
theorem exists_lattice_rankOneSheaf : ∃ L : (latticeComplex S F E).FullSubcategory,
    Nonempty (L.obj ≅ (Plus.singleFunctor _ 0).obj
      (constantSystem S F (scalarAut (adicQuotients ℓ (IntegerRing E)) u))) ∧
    rankOneSheaf S F u = (ofLattice S F E).obj L :=
  ⟨_, ⟨.refl _⟩, rfl⟩

/-- The eigenvalue on the stalks of a constant sheaf of rank one. -/
theorem eigenvalues_rankOneSheaf {P : GeometricPoint S F} {r : ℕ}
    (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (j : ℤ) :
    IsKilledBy {α | algebraMap _ (AlgebraicClosure ℚ_[ℓ]) u.1 ^ r = α ∧ j = 0}
        ((largeCohomology f j).obj ((toLarge S F E).obj (rankOneSheaf S F u))) ∧
      HasEigenvaluesIn {α | algebraMap _ (AlgebraicClosure ℚ_[ℓ]) u.1 ^ r = α ∧ j = 0}
        ((largeCohomology f j).obj ((toLarge S F E).obj (rankOneSheaf S F u))) := by
  obtain ⟨L, ⟨e⟩, h₀⟩ := exists_lattice_rankOneSheaf F u S
  have h (α : AlgebraicClosure ℚ_[ℓ]) (hα : withEigenvalue α ((frobeniusStalk f).obj
      ((Plus.homologyFunctor _ j).obj L.obj))) :
      algebraMap _ (AlgebraicClosure ℚ_[ℓ]) u.1 ^ r = α ∧ j = 0 := by
    obtain rfl | hj := eq_or_ne j 0
    · obtain ⟨i⟩ := nonempty_constantSystem_scalarAut_iso (S := S) (F := F) (u := u)
      exact ⟨(withEigenvalue_rankOneSystem_iff u f).1 (((withEigenvalue α).prop_iff_of_iso
        ((frobeniusStalk f).mapIso ((Plus.homologyFunctor _ 0).mapIso e ≪≫
          (homologySingleIso _).app _ ≪≫ i))).1 hα), rfl⟩
    · exact absurd hα (not_withEigenvalue_frobeniusStalk f fun m ↦ (memberStalk _ m).map_isZero
        (isZero_homology ⟨e ≪≫ (shiftFunctorZero _ ℤ).symm.app _⟩ (by simpa)))
  have := flat_algebraicClosure (E := E)
  rw [h₀]
  refine ⟨prop_largeCohomology (.refl _) f (isKilledBy_productRep (a := (ℓ : IntegerRing E)) ?_
    (isNearlyAdic_homology L.property j P) h),
      prop_largeCohomology (.refl _) f (hasEigenvaluesIn_productRep h)⟩
  rw [map_natCast]
  exact Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

/-- Bounds for the eigenvalues on the stalks hold for the eigenvalue of a constant sheaf. -/
theorem mem_of_hasEigenvaluesIn_rankOneSheaf {P : GeometricPoint S F} {r : ℕ}
    {f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint} {B : Set (AlgebraicClosure ℚ_[ℓ])}
    (h : HasEigenvaluesIn B
      ((largeCohomology f 0).obj ((toLarge S F E).obj (rankOneSheaf S F u)))) :
    algebraMap _ (AlgebraicClosure ℚ_[ℓ]) u.1 ^ r ∈ B := by
  obtain ⟨L, ⟨e⟩, h₀⟩ := exists_lattice_rankOneSheaf F u S
  obtain ⟨i⟩ := nonempty_constantSystem_scalarAut_iso (S := S) (F := F) (u := u)
  have := flat_algebraicClosure (E := E)
  rw [h₀] at h
  let T := ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (Plus (WeilSystem S F (IntegerRing E))) ⋙ Idempotents.toKaroubi _
  have e₁ : ofLattice S F E ⋙ toLarge S F E ≅ (latticeComplex S F E).ι ⋙ T :=
    toLargeIso S F E
  have e₂ : T ⋙ largeCohomology f 0 ≅ (Plus.homologyFunctor _ 0 ⋙ systemStalk f ⋙ productRep _) ⋙
      extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ := homologyStalkIso E f 0
  have e₃ : L.obj ≅ (Plus.singleFunctor _ 0).obj (rankOneSystem S F u) :=
    e ≪≫ (Plus.singleFunctor _ 0).mapIso i
  refine mem_of_hasEigenvaluesIn_productRep (prop_of_comp_iso e₁ e₂ h) ?_
  have h₁ := (withEigenvalue_rankOneSystem_iff (K := AlgebraicClosure ℚ_[ℓ]) u f).2 rfl
  exact ((withEigenvalue _).prop_iff_of_iso ((frobeniusStalk f).mapIso
    ((Plus.homologyFunctor _ 0).mapIso e₃ ≪≫ (homologySingleIso _).app _))).2 h₁

end Stalks

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

theorem hasWeight_rankOneSheaf {a b v : ℤ} (h : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u))
    (hb : v ≤ b) (ha : a ≤ v) : HasWeightLE b (rankOneSheaf (braidStack w k) F u) ∧
      HasWeightGE a (rankOneSheaf (braidStack w k) F u) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨L, ⟨e⟩, h₀⟩ := exists_lattice_rankOneSheaf F u (braidStack w k)
  rw [h₀]
  refine ⟨Weil.hasLattice_iff.2 ⟨L, fun j ↦ ?_, ⟨.refl _⟩⟩,
    Weil.hasLattice_iff.2 ⟨L, fun j ↦ ?_, ⟨.refl _⟩⟩⟩
  · obtain rfl | hj := eq_or_ne j 0
    · exact ((hasStalkWeights_scalarAut h (Set.mem_singleton v)).of_iso
        ((Plus.homologyFunctor _ 0).mapIso e ≪≫ (homologySingleIso _).app _)).hasPointwiseWeights
          (by simpa)
    · exact hasPointwiseWeights_of_isZero
        (isZero_homology ⟨e ≪≫ (shiftFunctorZero _ ℤ).symm.app _⟩ (by simpa)) _
  · obtain ⟨i⟩ : Nonempty (L.obj ≅ (toSystem _ F _).mapDerivedPlus.obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ _) (scalarAut _ u)
          (braidStack.letter w k '' (∅ : Finset (Fin w.length)))))⟦(0 : ℤ)⟧)) := by
      rw [Finset.coe_empty, Set.image_empty]
      exact ⟨e ≪≫ (mapRankOneIso _ F u).symm ≪≫
        Functor.mapIso _ ((shiftFunctorZero _ ℤ).symm.app _)⟩
    exact ((hasPointwiseWeights_dualHomology_sum (v := v) (m := 1) (S := fun _ ↦ ∅)
      (u := fun _ ↦ u) (d := fun _ ↦ 0) (fun _ ↦ (sub_zero v).symm ▸ h)
        ⟨(biproductUniqueIso _).symm⟩ j).of_iso (Functor.mapIso _ i.symm.op)).mono
          (Set.Iic_subset_Iic.2 (by lia))

/-- The weights of a constant sheaf of rank one on the stack of a closed braid. -/
theorem hasWeight_rankOneSheaf_iff {b : ℤ} :
    (HasWeightLE b (rankOneSheaf (braidStack w k) F u) ↔ ∃ v ≤ b, IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) ∧
    (HasWeightGE b (rankOneSheaf (braidStack w k) F u) ↔ ∃ v ≥ b, IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) := by
  have hx := braidStack.isAtlas_universalPoint w k
  refine ⟨⟨fun h ↦ ?_, fun ⟨v, hv, h⟩ ↦ (hasWeight_rankOneSheaf h hv le_rfl).1⟩,
    ⟨fun h ↦ ?_, fun ⟨v, hv, h⟩ ↦ (hasWeight_rankOneSheaf h le_rfl hv).2⟩⟩
  · have h₀ : ¬ IsZero (rankOneSheaf (braidStack w k) F u) := fun h ↦ by
      have h' (d : ℤ) := (shiftFunctor _ d).map_isZero h
      exact absurd (eq_of_nonempty_rankOneSheaf_iso ⟨(h' 0).iso (h' 1)⟩).2 (by simp)
    have hP := mt (isZero_of_isZeroAt hx) h₀
    simp only [IsZeroAt, not_forall] at hP
    obtain ⟨P, r, f, hr, j, x, hx, hx'⟩ := hP
    obtain ⟨_, ⟨v, hv, hα⟩, rfl, rfl⟩ :=
      (isKilledBy_of_hasWeightLE h f hr j).exists_mem (eigenvalues_rankOneSheaf f j).2 hx' hx
    exact ⟨v, by lia, isWeilNumber_of_algebraMap_pow hr hα⟩
  · obtain ⟨U, -, hU⟩ := OpenPart.exists_union (∅ : Set (OpenPart (braidStack w k)))
    replace hU (L : Type) [Field L] [Algebra k L] (y : (braidStack w k).Points L) : y ∉ U.1 L :=
      fun h ↦ (hU L y h).elim fun _ h ↦ h.1
    obtain ⟨P₀, -⟩ := exists_rationalPoint (k := k) (F := F) (∅ : Finset (Fin w.length))
    obtain ⟨J, b, m, c, hb₀, -, hbU, hc⟩ := braidStack.exists_stratum_isSmoothCoordinate F
      (U := U) fun h ↦ hU F P₀.point (h ▸ trivial)
    obtain ⟨O, x₀, -, h₁, h₂, h₃, h₄⟩ := braidStack.exists_isOpen_hasEigenvaluesIn hx.1
      (C := rankOneSheaf (braidStack w k) F u) (e := 0) hb₀ hbU hc (fun P hP ↦ (hU F _ hP).elim)
        fun P _ s φ _ j hj x hx ↦ by
          have h := eigenvalues_rankOneSheaf (u := u) φ j
          simp only [hj, and_false, Set.ofPred_false] at h
          exact h.1.map_eq_zero h.2 (Set.disjoint_empty _) (𝟙 _) hx
    obtain ⟨r, hr, h⟩ := exists_pow_card_pow x₀
    obtain ⟨φ⟩ := nonempty_iterate_atlasPoint_iso F hx.1 x₀ h
    have h₅ := h₄ (atlasPoint F hx.1 x₀) (𝟙 _) h₁ h₂ h₃ φ hr
      (hasEigenvaluesIn_of_hasWeightGE ‹_› φ hr _)
    obtain ⟨β, ⟨v, hv, hβ⟩, h₆⟩ := mem_of_hasEigenvaluesIn_rankOneSheaf h₅
    have h₇ := isWeilNumber_pow_mul (pow_pos Nat.card_pos r) (isWeilNumber_inv hβ) (J.card + m)
    have hβ₀ : β ≠ 0 := left_ne_zero_of_mul (h₆.trans_ne (pow_ne_zero _ (by simp)))
    rw [← h₆, mul_right_comm, mul_inv_cancel₀ hβ₀, one_mul] at h₇
    exact ⟨_, by push_cast; lia, isWeilNumber_of_algebraMap_pow hr h₇⟩

end Weil

end WebsterWilliamson
