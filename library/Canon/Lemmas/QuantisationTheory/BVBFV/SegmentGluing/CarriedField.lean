/-
A residual field of the first of two glued intervals that survives the gluing.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.ComplementPair
import Canon.Lemmas.QuantisationTheory.BVBFV.ScaledFibreIntegral
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic

/-!
# The field carried by the gluing

The free interval glued to the mixed one is free again: the constant on the whole restricts to the
constant on the first piece and the second has no residual fields.  A glued state of the
coordinate of the first piece is thus the coordinate in the new bases, times the Gaussian factor.
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SegmentGluing.CarriedField

/-- The free interval glued to the mixed one. -/
abbrev gluing : BoundaryGluing (interval (∅ : Set Ends)) (interval leftEnd)
    (interval (gluedPart ∅ leftEnd)) :=
  QuantisationTheory.CutInterval.cutBetween ∅ leftEnd (notMem_empty _) ⟨0, rfl⟩

/-- The bases of the first piece. -/
abbrev left : ResidualBases IntervalModel.gauge := IntervalWitness.bases 1

/-- The bases of the second piece, without members. -/
abbrev right : ResidualBases mixedGauge := IntervalWitness.acyclicBases

/-- The glued interval has no `A`-end. -/
theorem gluedPart_eq : gluedPart (∅ : Set Ends) leftEnd = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun u hu => ?_
  rcases u with u | u
  · exact hu.elim (fun ⟨_, h, _⟩ => h) fun ⟨_, _, h⟩ => nomatch h
  · rcases hu with ⟨_, h, -⟩ | ⟨_, ⟨_, rfl⟩, h⟩
    · exact h
    · exact nomatch h

/-- The class of the constant one of the whole. -/
def wholeOne : (interval (gluedPart (∅ : Set Ends) leftEnd)).cohomologyA 0 :=
  (interval (gluedPart (∅ : Set Ends) leftEnd)).classA 0
    (Manifold.IntervalForms.closedOne gluedPart_eq)

/-- It spans. -/
theorem bijective_smul_wholeOne : Function.Bijective fun t : ℝ => t • wholeOne :=
  Manifold.IntervalForms.bijective_smul_classOne gluedPart_eq

/-- The residual coordinates of the pieces. -/
abbrev PairRes : Type := left.gaugeData.Res ⊕ right.gaugeData.Res

/-- Their form degrees. -/
abbrev pairDeg : PairRes → ℕ := Sum.elim left.gaugeData.deg right.gaugeData.deg

/-- The coordinate of the constant of the first piece. -/
abbrev constant : left.gaugeData.Res := ⟨(0 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩

/-- There is no other residual coordinate of the pieces. -/
theorem eq_constant (y : PairRes) : y = Sum.inl constant := by
  rcases y with ⟨p, i⟩ | r
  · fin_cases p
    · exact congrArg (fun i => Sum.inl (Sigma.mk _ i)) (Subsingleton.elim (α := Fin 1) _ _)
    · exact (show Fin 0 from i).elim0
  · exact (show Fin 0 from r.2).elim0

variable {gf : GaugeFixing (interval (gluedPart (∅ : Set Ends) leftEnd))} (c : ResidualBases gf)

/-- The glued interval has one coordinate. -/
theorem exists_coordinate :
    ∃ j : Fin (c.rank 0), ∀ r : c.gaugeData.Res, r = ⟨0, j⟩ := by
  have : Subsingleton (Fin (c.rank 0)) := ⟨fun i k => by
    obtain ⟨s, hs⟩ := bijective_smul_wholeOne.2 (c.basisA 0 i)
    obtain ⟨t, ht⟩ := bijective_smul_wholeOne.2 (c.basisA 0 k)
    by_contra hne
    simp only at hs ht
    have he : t • c.basisA 0 i = s • c.basisA 0 k := by
      rw [← hs, ← ht, smul_smul, smul_smul, mul_comm]
    have ht0 := congrArg (fun v => (c.basisA 0).repr v i) he
    simp [Finsupp.single_eq_of_ne hne] at ht0
    exact (c.basisA 0).ne_zero k (by rw [← ht, ht0, zero_smul])⟩
  have h0 : 0 < c.rank 0 := by
    by_contra h
    have he : IsEmpty (Fin (c.rank 0)) := ⟨fun i => absurd i.pos h⟩
    have hs : Subsingleton ((interval (gluedPart (∅ : Set Ends) leftEnd)).cohomologyA 0) :=
      (c.basisA 0).repr.toEquiv.subsingleton
    exact one_ne_zero (bijective_smul_wholeOne.1 (@Subsingleton.elim _ hs ((1 : ℝ) • wholeOne)
      ((0 : ℝ) • wholeOne)))
  refine ⟨⟨0, h0⟩, fun ⟨p, i⟩ => ?_⟩
  obtain ⟨p, hp⟩ := p
  rcases p with _ | _ | p
  · exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin (c.rank 0)) _ _)
  · have hu : gluedPart (∅ : Set Ends) leftEnd ≠ univ := by
      rw [gluedPart_eq]; exact empty_ne_univ
    have hs : Subsingleton ((interval (gluedPart (∅ : Set Ends) leftEnd)).cohomologyA 1) :=
      Manifold.IntervalForms.subsingleton_cohomology_one hu
    exact absurd (@Subsingleton.elim _ hs _ _) ((c.basisA ⟨1, hp⟩).ne_zero i)
  · omega

variable {b₁ : ∀ g h, ResidualFields (interval (∅ : Set Ends)) g →ₗ[ℝ]
    ResidualFields (interval (∅ : Set Ends)) h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields (interval leftEnd) g →ₗ[ℝ]
    ResidualFields (interval leftEnd) h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields (interval (gluedPart (∅ : Set Ends) leftEnd)) g →ₗ[ℝ]
    ResidualFields (interval (gluedPart (∅ : Set Ends) leftEnd)) h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields (interval (gluedPart (∅ : Set Ends) leftEnd)) g →ₗ[ℝ]
    PairResidual (interval (∅ : Set Ends)) (interval leftEnd) g}
  {j : Fin (c.rank 0)} {t : ℝ} (ht : c.basisA 0 j = t • wholeOne)

include ht in
/-- The multiple is not zero. -/
theorem scale_ne_zero : t ≠ 0 := fun h =>
  (c.basisA 0).ne_zero j (by rw [ht, h]; exact zero_smul _ _)

/-- Different kinds of coordinate do not mix. -/
theorem matrix_off (inA : Bool) (x : c.gaugeData.Res) (y : PairRes) :
    identificationMatrix left right c Unit Φ (inA, (), x) (!inA, (), y) = 0 := by
  rcases x with ⟨p, i⟩
  cases inA <;> rcases y with ⟨p', i'⟩ | ⟨p', i'⟩ <;> rfl

include ht in
/-- The `A`-entry is the multiple: the constant restricts to the constant. -/
theorem matrix_A (hΦ : IsCompatibleIdentification gluing b₁ b₂ b Φ) :
    identificationMatrix left right c Unit Φ (true, (), ⟨0, j⟩) (true, (), Sum.inl constant) =
      t := by
  have e : componentA (interval (∅ : Set Ends)) 0
      (Φ _ (residualA (interval (gluedPart (∅ : Set Ends) leftEnd)) 0 (c.basisA 0 j))).1 =
        t • IntervalEdge.oneClass := by
    let A : (interval (gluedPart (∅ : Set Ends) leftEnd)).closedA 0 :=
      Manifold.IntervalForms.closedOne gluedPart_eq
    let A₁ : (interval (∅ : Set Ends)).closedA 0 := Manifold.IntervalForms.closedOne rfl
    have hcl : c.basisA 0 j = (interval (gluedPart (∅ : Set Ends) leftEnd)).classA 0 (t • A) :=
      ht.trans (((interval (gluedPart (∅ : Set Ends) leftEnd)).classA 0).map_smul t A).symm
    rw [hcl]
    refine (hΦ.2.2.2.1 0 (t • A) (t • A₁) ?_).1.trans
      (((interval (∅ : Set Ends)).classA 0).map_smul t A₁)
    funext (x : (interval (∅ : Set Ends)).M)
    ext v
    symm
    refine (Manifold.pullback_apply ..).trans ?_
    rfl
  refine (dif_pos ⟨rfl, rfl⟩).trans ?_
  refine (congrArg (fun z => ((left.basisA 0).repr z) _) e).trans ?_
  have hb : left.basisA 0 (⟨0, Nat.one_pos⟩ : Fin 1) = IntervalEdge.oneClass :=
    ((Basis.unitsSMul_apply ..).trans (one_smul ℝˣ _)).trans (IntervalWitness.basisA_eq _)
  rw [← hb]
  let i₀ : Fin (left.rank 0) := (⟨0, Nat.one_pos⟩ : Fin 1)
  show ((left.basisA 0).repr (t • left.basisA 0 i₀)) i₀ = t
  rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

include ht in
/-- The `B`-entry is the inverse, as the identification keeps the pairing. -/
theorem matrix_B (hb₁ : IsResidualPairing (interval (∅ : Set Ends)) b₁)
    (hb₂ : IsResidualPairing (interval leftEnd) b₂)
    (hb : IsResidualPairing (interval (gluedPart (∅ : Set Ends) leftEnd)) b)
    (hΦ : IsCompatibleIdentification gluing b₁ b₂ b Φ) :
    identificationMatrix left right c Unit Φ (false, (), ⟨0, j⟩) (false, (), Sum.inl constant) =
      t⁻¹ := by
  have hd := ResidualBases.coordinateRead_coordinateVector (c := c) hb (false, ⟨0, j⟩)
    (false, ⟨0, j⟩)
  rw [ResidualBases.coordinateRead_apply, if_pos rfl] at hd
  have h : coordinatePairing 0 pairDeg
      (identificationMatrix left right c Unit Φ (false, (), ⟨0, j⟩))
      (identificationMatrix left right c Unit Φ (true, (), ⟨0, j⟩)) =
        koszulSign ℝ 1 (1 + ((0 : ℕ) : ℤ) * (1 - (c.gaugeData.deg ⟨0, j⟩ : ℤ))) := by
    rw [identificationMatrix_eq hb₁ hb₂ hΦ, identificationMatrix_eq hb₁ hb₂ hΦ,
      coordinatePairing_componentCoordinates hb₁ hb₂, hΦ.1, if_pos rfl]
    have h := congrArg
      (koszulSign ℝ 1 (1 + ((0 : ℕ) : ℤ) * (1 - (c.gaugeData.deg ⟨0, j⟩ : ℤ))) * ·) hd
    rw [← mul_assoc, coordinateSign_mul_self, one_mul, mul_one] at h
    exact h
  have hu : (Finset.univ : Finset PairRes) = {Sum.inl constant} := by
    ext y; simp [eq_constant y]
  simp only [coordinatePairing, Finset.univ_unique, Finset.sum_singleton, hu] at h
  rw [show (default : Unit) = () from rfl, matrix_A c ht hΦ] at h
  have hoff := matrix_off (Φ := Φ) c false ⟨0, j⟩ (Sum.inl constant)
  simp only [Bool.not_false] at hoff
  rw [hoff] at h
  simp [koszulSign] at h
  exact eq_inv_of_mul_eq_one_left h

/-- The coordinate of the first piece as a functional. -/
def coordinateValue : List (left.gaugeData.variables Unit).Point → StateRing :=
  ComplementPair.residualValue ComplementPair.leftIndex (LinearMap.id (R := ℝ) (M := ℝ))

/-- The constant functional of the second piece. -/
abbrev rightOne : List (right.gaugeData.variables Unit).Point → StateRing := one

/-- It is formal. -/
theorem coordinateValue_mem : coordinateValue ∈ formalFunctionals _ StateRing :=
  ComplementPair.residualValue_mem _ _

/-- The residual coordinate of a vector of the pieces. -/
abbrev entry (v : ℝ) : (gluedVariables left right gluing Unit).Point :=
  ⟨Sum.inl (true, (), Sum.inl constant), v⟩

/-- The pairing of the coordinate and the constant is the coordinate. -/
theorem pairing_entry {F : List (gluedVariables left right gluing Unit).Point → StateRing}
    (hF : IsCompositeSeamPairing gluing coordinateValue rightOne F) (v : ℝ) :
    F [entry v] = algebraMap ℝ StateRing v := by
  have : Subsingleton gluing.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨-, r₁, r₂, hr, hl⟩ := hF
  obtain ⟨w, hw, hw0, he⟩ := hl [entry v]
  obtain ⟨h₁, h₂⟩ := hr (entry v)
  have h0 : ∀ s ∈ splits StateRing [entry v],
      ¬ ((∀ x ∈ s.1, (r₁ x).isSome) ∧ ∀ x ∈ s.2.1, (r₂ x).isSome) → w s.1 s.2.1 = 0 := hw0
  simp only [splits, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he h0 hw
  rw [show w [] [entry v] = 0 from
    h0 (_, _, _) (List.mem_cons_of_mem _ List.mem_cons_self) (by simp [h₂])] at he
  have hc := hw (_, _, _) List.mem_cons_self ⟨by simp [h₁], by simp⟩
  simp only [List.filterMap_cons, List.filterMap_nil, h₁] at hc
  rw [he]
  simp only [mul_zero, add_zero, one_mul]
  refine PowerSeries.ext fun K => ?_
  ext e
  have y : gluing.S := (0 : EuclideanSpace ℝ (Fin 0))
  have hv : coordinateValue [⟨ComplementPair.leftIndex, v⟩] = algebraMap ℝ StateRing v := by
    simp only [coordinateValue, ComplementPair.residualValue]
    exact dif_pos trivial
  rw [coeff_eq_contractionCoeff (seamContractible_point gluing y coordinateValue_mem one_mem) hc
    (m := 0) (fun k hk K' _ i q β => ?_) e, contractionCoeff]
  · have hone : ∀ K' e', (PowerSeries.coeff K' (rightOne [])).coeff e' =
        if K' = 0 ∧ e' = 0 then 1 else 0 := fun K' e' => by
      rw [show rightOne [] = 1 from rfl, PowerSeries.coeff_one]
      by_cases hK : K' = 0
      · rw [if_pos hK, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
        by_cases he' : e' = 0
        · rw [if_pos ⟨hK, he'⟩, he', Finsupp.single_eq_same]
        · rw [if_neg fun h => he' h.2, Finsupp.single_eq_of_ne he']
      · rw [if_neg hK, if_neg fun h => hK h.1]
        rfl
    simp only [zero_add, Finset.sum_range_one, pow_zero, Fintype.sum_unique,
      seamTerm_point_zero gluing y, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      Nat.cast_zero, sub_zero, hone]
    rw [Finset.sum_eq_single K, finsum_eq_single _ e]
    · erw [hv]; simp
    · intro e' he'; simp [sub_eq_zero, Ne.symm he']
    · intro K' hK' hne
      refine finsum_eq_zero_of_forall_eq_zero fun e' => ?_
      rw [Finset.mem_range] at hK'
      simp [show K - K' ≠ 0 by omega]
    · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k from hk)
    rw [List.ofFn_succ]
    exact (congrArg (PowerSeries.coeff K') (by
      rcases i with _
      simp [coordinateValue, ComplementPair.residualValue, seamVariableB])).trans (map_zero _)

/-- The coordinate of the glued interval. -/
abbrev glued (j : Fin (c.rank 0)) : (c.gaugeData.variables Unit).Point :=
  ⟨Sum.inl (true, (), ⟨0, j⟩), (1 : ℝ)⟩

include ht in
/-- The entries of the matrix of a compatible identification. -/
theorem matrix_entries (hb₁ : IsResidualPairing (interval (∅ : Set Ends)) b₁)
    (hb₂ : IsResidualPairing (interval leftEnd) b₂)
    (hb : IsResidualPairing (interval (gluedPart (∅ : Set Ends) leftEnd)) b)
    (hΦ : IsCompatibleIdentification gluing b₁ b₂ b Φ) (inA : Bool) :
    identificationMatrix left right c Unit Φ (inA, (), ⟨0, j⟩) (inA, (), Sum.inl constant) =
      bif inA then t else t⁻¹ := by
  cases inA
  exacts [matrix_B c ht hb₁ hb₂ hb hΦ, matrix_A c ht hΦ]

variable {M : Bool × Unit × c.gaugeData.Res → Bool × Unit × PairRes → ℝ} {r : ℝ}
  (hM : ∀ inA, M (inA, (), ⟨0, j⟩) (inA, (), Sum.inl constant) = bif inA then r else r⁻¹)

include hM in
/-- **A fibre integral has the Gaussian factor `|r|⁻¹` and takes the coordinate to `r` times the
one of the first piece**, for entries `r` and `r⁻¹`. -/
theorem value_of_isFibreIntegral
    {F : List (gluedVariables left right gluing Unit).Point → StateRing}
    (hF : IsCompositeSeamPairing gluing coordinateValue rightOne F)
    {Ψ₀ : List (c.gaugeData.variables Unit).Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral 0 (interval (gluedPart (∅ : Set Ends) leftEnd)).aPart pairDeg
      c.gaugeData.deg M L F Ψ₀ κ) :
    κ = HahnSeries.single 0 ((|r|⁻¹ : ℝ) : ℂ) ∧
      Ψ₀ [glued c j] = algebraMap ℝ StateRing r := by
  obtain ⟨j', hj'⟩ := exists_coordinate c
  have : Subsingleton c.gaugeData.Res := ⟨fun r s => (hj' r).trans (hj' s).symm⟩
  have : Subsingleton PairRes := ⟨fun r s => (eq_constant r).trans (eq_constant s).symm⟩
  refine ⟨(UnionModel.fibreIntegral_unit_nil (Sum.inl constant) ⟨0, j⟩ rfl rfl hM h).1, ?_⟩
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, heq, hexp, -⟩ := h
  obtain rfl : m = 0 := by
    have h2 : Fintype.card (Bool × Unit × PairRes) = 2 := by
      rw [Fintype.card_prod, Fintype.card_prod, show Fintype.card PairRes = 1 from
        Fintype.card_eq_one_iff.2 ⟨Sum.inl constant, fun y => eq_constant y⟩]
      rfl
    have h3 : Fintype.card (Bool × Unit × c.gaugeData.Res) = 2 := by
      rw [Fintype.card_prod, Fintype.card_prod, show Fintype.card c.gaugeData.Res = 1 from
        Fintype.card_eq_one_iff.2 ⟨⟨0, j'⟩, hj'⟩]
      rfl
    have hc := (Fintype.card_congr σ).trans h2
    rw [Fintype.card_sum, h3, Fintype.card_sum, Fintype.card_fin] at hc
    omega
  have hg : g [⟨Sum.inl (glued c j).1, (glued c j).2⟩] = algebraMap ℝ StateRing r := by
    have e' := congrFun heq [⟨Sum.inl (glued c j).1, (glued c j).2⟩]
    rw [IntervalWitness.seriesQuadratic_noLines, IntervalWitness.exp_zero, one_mul'] at e'
    rw [← e']
    show (List.map F (GradedMap.choices _ [_])).sum = _
    have hfil : (Finset.univ.filter fun y : Bool × Unit × PairRes =>
        coordinateDegree pairDeg y = coordinateDegree c.gaugeData.deg (true, (), ⟨0, j⟩)).toList =
          [(true, (), Sum.inl constant)] := by
      have : (Finset.univ.filter fun y : Bool × Unit × PairRes =>
          coordinateDegree pairDeg y = coordinateDegree c.gaugeData.deg (true, (), ⟨0, j⟩)) =
            {(true, (), Sum.inl constant)} := by
        ext ⟨a, ⟨⟩, r⟩
        rw [eq_constant r]
        cases a <;> simp [coordinateDegree, pairDeg, constant]
        · show ¬((0 : ℤ) - 2 = 1 - 0)
          omega
        · rfl
      rw [this, Finset.toList_singleton]
    show (List.map F ((((Finset.univ.filter fun y : Bool × Unit × PairRes =>
      coordinateDegree pairDeg y = coordinateDegree c.gaugeData.deg (true, (), ⟨0, j⟩)).toList).map
        fun y => (⟨Sum.inl y, M (true, (), ⟨0, j⟩) y •
          LinearMap.id (R := ℝ) (M := ℝ)⟩ : Σ i : (gluedVariables left right gluing Unit).Index,
            ℝ →ₗ[ℝ] (gluedVariables left right gluing Unit).space i)).map
        (fun L => (⟨L.1, L.2 1⟩ : (gluedVariables left right gluing Unit).Point)) |>.flatMap
          fun z => [[z]])).sum = _
    rw [hfil]
    refine (add_zero _).trans ((congrArg F ?_).trans (pairing_entry hF r))
    refine congrArg (fun v : ℝ => [entry v]) ?_
    show M (true, (), ⟨0, j⟩) (true, (), Sum.inl constant) * 1 = r
    rw [hM, cond_true, mul_one]
  refine PowerSeries.ext fun K => ?_
  refine (hexp [glued c j] K).2.trans ?_
  rw [finsum_eq_single _ 0 fun i hi => ?_]
  · simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.cast_zero]
    erw [hg]
    simp [hbarMonomial]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp [Function.iterate_succ_apply', seriesContraction]

include hM in
/-- Such fibre integrals exist over the zero subspace. -/
theorem _root_.Supplements.exists_isFibreIntegral_carriedField (hr : r ≠ 0)
    (hoff : ∀ inA x y, M (inA, (), x) (!inA, (), y) = 0) :
    ∃ F Ψ₀ z, IsCompositeSeamPairing gluing coordinateValue rightOne F ∧
      IsFibreIntegral 0 (interval (gluedPart (∅ : Set Ends) leftEnd)).aPart pairDeg
        c.gaugeData.deg M ⊥ F Ψ₀ (HahnSeries.single 0 z) := by
  obtain ⟨j', hj⟩ := exists_coordinate c
  let u₁ : Unique PairRes := @uniqueOfSubsingleton _
    ⟨fun r s => (eq_constant r).trans (eq_constant s).symm⟩ (Sum.inl constant)
  let u₂ : Unique c.gaugeData.Res := @uniqueOfSubsingleton _
    ⟨fun r s => (hj r).trans (hj s).symm⟩ ⟨0, j⟩
  have : Subsingleton gluing.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨F, hF⟩ := exists_isCompositeSeamPairing_of_contractible
    (seamContractible_point gluing (0 : EuclideanSpace ℝ (Fin 0)) coordinateValue_mem one_mem)
    coordinateValue_mem one_mem
  exact ⟨F, _, _, hF, Supplements.isFibreIntegral_scaled (ρ := PairRes) (ρ' := c.gaugeData.Res)
    rfl rfl hr hM (fun inA => hoff inA _ _) hF.1⟩

include hM in
/-- Such fibre integrals exist. -/
theorem exists_isFibreIntegral (hr : r ≠ 0)
    (hoff : ∀ inA x y, M (inA, (), x) (!inA, (), y) = 0) :
    ∃ F Ψ₀ z, IsCompositeSeamPairing gluing coordinateValue rightOne F ∧
      ∃ L, IsFibreIntegral 0 (interval (gluedPart (∅ : Set Ends) leftEnd)).aPart pairDeg
        c.gaugeData.deg M L F Ψ₀ (HahnSeries.single 0 z) := by
  obtain ⟨F, Ψ₀, z, hF, h⟩ := Supplements.exists_isFibreIntegral_carriedField c hM hr hoff
  exact ⟨F, Ψ₀, z, hF, ⊥, h⟩

end QuantisationTheory.BVBFV.SegmentGluing.CarriedField

end
