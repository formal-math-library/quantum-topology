/-
Functionals with boundedly many residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Anticommutator
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exact
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Symmetric
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualCollapseBound
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFormalPreservation
import Canon.FieldTheoryResults.BVBFV.ChangeOfData

/-!
# Functionals with boundedly many residual fields

At each order in the number of vertices the Feynman series carries boundedly many residual fields.
The functionals with this property that are symmetric in the letters of the boundary fields are kept
by the second derivatives in the residual fields, by the differential of these fields and by the
boundary operator, and substitutions of the residual fields take them to such functionals.

## Main definitions

* `QuantisationTheory.BVBFV.boundedFunctionals W ι`: these functionals.
* `QuantisationTheory.BVBFV.twistedLaplacian W c`: the Laplacian past the exponential of the action.

## Main results

* `QuantisationTheory.BVBFV.boundaryOperator_mem_boundedFunctionals`: the boundary operator.
* `QuantisationTheory.BVBFV.comap_mem_boundedFunctionals`: substitutions.
* `QuantisationTheory.BVBFV.feynmanState_mem_boundedFunctionals`: the Feynman series.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Weight

variable {G : GradedSpace.{0}} {w : G.Point → ℕ} {K : ℕ}

/-- A derivation that adds no weight vanishes on light lists if the functional does. -/
theorem agreeUpTo_derivation_of_weight {d : ℤ} (L : GradedMap G G d)
    (hL : ∀ x, ∀ y ∈ L.apply x, w y ≤ w x) (l : List G.Point) {f : List G.Point → StateRing} {C : ℕ}
    (hf : ∀ k, (k.map w).sum ≤ C → AgreeUpTo K (f k) 0) (hl : (l.map w).sum ≤ C) :
    AgreeUpTo K (derivation L f l) 0 := by
  induction l generalizing f C with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons] at hl
    have h1 : AgreeUpTo K ((L.apply x).map fun y => f (y :: l)).sum 0 := fun j hj => by
      rw [map_list_sum, List.map_map, map_zero]
      refine List.sum_eq_zero fun v hv => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      have h2 := hL x y hy
      exact (hf (y :: l) (by rw [List.map_cons, List.sum_cons]; omega) j hj).trans (map_zero _)
    have h2 := (ih (f := insertion x f) (C := C - w x)
      (fun k hk => hf (x :: k) (by rw [List.map_cons, List.sum_cons]; omega))
      (by omega)).mul_left (koszulSign StateRing d (G.degree x.1))
    rw [mul_zero] at h2
    intro j hj
    rw [derivation_cons, map_add, h1 j hj, h2 j hj, map_zero, add_zero]

/-- So does the operator of a collapsing field that adds at most the weight `A`. -/
theorem agreeUpTo_collapseField_of_weight {κ : List G.Point → List (StateRing × List G.Point)}
    {A C : ℕ} (hκ : ∀ S, ∀ c ∈ κ S, (c.2.map w).sum ≤ (S.map w).sum + A)
    {f : List G.Point → StateRing} (hf : ∀ k, (k.map w).sum ≤ C + A → AgreeUpTo K (f k) 0)
    {l : List G.Point} (hl : (l.map w).sum ≤ C) : AgreeUpTo K (collapseField κ f l) 0 :=
  fun j hj => by
    rw [collapseField, splitSum, map_list_sum, List.map_map, map_zero]
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
    have h0 : AgreeUpTo K (listKernelValue (κ s.1) fun m => f (m ++ s.2.1)) 0 := fun i hi => by
      rw [listKernelValue, map_list_sum, List.map_map, map_zero]
      refine List.sum_eq_zero fun v hv => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
      have h1 := sum_map_of_mem_splits w hs
      have h2 := hκ s.1 c hc
      have h3 := (hf (c.2 ++ s.2.1) (by rw [List.map_append, List.sum_append]; omega)).mul_left c.1
      exact (h3 i hi).trans (by rw [mul_zero, map_zero])
    exact (h0.mul_left s.2.2 j hj).trans (by rw [mul_zero, map_zero])

end Weight

/-- **A collapse adds a bounded number of letters.** -/
theorem exists_weight_operatorKernel {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [T2Space N] [CompactSpace N] {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)
    (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ) :
    ∃ A : ℕ, ∀ S, ∀ c ∈ operatorKernel V G oN K S,
      (c.2.map variableWeight).sum ≤ (S.map variableWeight).sum + A := by
  refine ⟨K * ∑ t, V.arity t, fun S c hc => ?_⟩
  rw [operatorKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split at hc
  swap; · cases hc
  obtain ⟨k', hk', hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨τ, -, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨Q, -, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have h1 : (d.2.map variableWeight).sum ≤ (externalWord V G τ S Q).length := by
    rw [collapsedEntry] at hd
    split at hd
    · split at hd
      · obtain rfl := List.mem_singleton.1 hd
        simp [variableWeight]
      · cases hd
    · split at hd
      · obtain rfl := List.mem_singleton.1 hd
        simp
      · cases hd
  have h2 : (externalWord V G τ S Q).length ≤ Fintype.card (HalfEdge V G τ S) := by
    rw [length_externalWord]
    exact Finset.card_le_univ _
  have h3 := card_halfEdge_le V G (k' + 1) τ S
  have h4 := Nat.mul_le_mul_right (∑ t, V.arity t) (show k' + 1 ≤ K from List.mem_range.1 hk')
  refine (h1.trans h2).trans (h3.trans ?_)
  rw [sum_variableWeight S, add_comm]
  exact Nat.add_le_add (Nat.le_add_left _ _) h4

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {W W' : ResidualSpace P}
  {X : List (W.gaugeData.variables ι).Point → StateRing} {K C m : ℕ}

/-- A larger number of residual coordinates may be asked for. -/
theorem VanishesBeyond.mono (hX : VanishesBeyond K C m X) {m' : ℕ} (h : m ≤ m') :
    VanishesBeyond K C m' X :=
  fun res k hres hk hlen => hX res k hres hk (h.trans hlen)

/-- A derivation that keeps residual coordinates and adds no weight keeps the bound. -/
theorem VanishesBeyond.derivation {d : ℤ}
    (L : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) d)
    (hL : ∀ x, ∀ y ∈ L.apply x, CompositeIndex.block? y.1 = none ∧
      variableWeight y ≤ variableWeight x)
    (hX : VanishesBeyond K C m X) : VanishesBeyond K C m (BVBFV.derivation L X) := by
  intro res k hres hk hlen
  induction res generalizing X m with
  | nil =>
    obtain rfl : m = 0 := Nat.le_zero.1 hlen
    exact agreeUpTo_derivation_of_weight L (fun x y hy => (hL x y hy).2) k
      (fun k hk => hX [] k (by simp) hk le_rfl) hk
  | cons x res ih =>
    have hres' := fun y hy => hres y (List.mem_cons_of_mem _ hy)
    have h1 : AgreeUpTo K ((L.apply x).map fun y => X (y :: (res ++ k))).sum 0 := fun j hj => by
      rw [map_list_sum, List.map_map, map_zero]
      refine List.sum_eq_zero fun v hv => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      exact (hX (y :: res) k (List.forall_mem_cons.2 ⟨(hL x y hy).1, hres'⟩) hk hlen j hj).trans
        (map_zero _)
    have h2 := (ih (X := insertion x X) (m := m - 1) (fun res k hr hk hlen =>
      hX (x :: res) k (List.forall_mem_cons.2 ⟨hres x List.mem_cons_self, hr⟩) hk
        (by rw [List.length_cons]; omega)) hres'
      (by rw [List.length_cons] at hlen; omega)).mul_left
        (koszulSign StateRing d ((W.gaugeData.variables ι).degree x.1))
    rw [mul_zero] at h2
    intro j hj
    rw [List.cons_append, derivation_cons, map_add, h1 j hj, h2 j hj, map_zero, add_zero]

/-- The functionals of residual and boundary fields that are symmetric in the letters and, at each
order and weight, vanish on long lists of residual coordinates. -/
def boundedFunctionals (W : ResidualSpace P) (ι : Type) :
    Submodule StateRing (List (W.gaugeData.variables ι).Point → StateRing) where
  carrier := {X | X ∈ boundaryFunctionals n P.N ι W.Res P.aPart W.deg StateRing ∧
    ∀ K C, ∃ m, VanishesBeyond K C m X}
  add_mem' hX hY := ⟨add_mem hX.1 hY.1, fun K C => by
    obtain ⟨m, hm⟩ := hX.2 K C
    obtain ⟨m', hm'⟩ := hY.2 K C
    exact ⟨max m m', (hm.mono (le_max_left _ _)).add (hm'.mono (le_max_right _ _))⟩⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => ⟨0, fun _ _ _ _ _ _ _ => rfl⟩⟩
  smul_mem' a _ hX := ⟨Submodule.smul_mem _ a hX.1, fun K C =>
    (hX.2 K C).imp fun _ hm => hm.smul a⟩

/-- They are symmetric. -/
theorem isSymmetricFunctional_of_mem (hX : X ∈ boundedFunctionals W ι) :
    IsSymmetricFunctional (G := W.gaugeData) X :=
  ⟨hX.1.1, hX.1.2⟩

/-- The differential of the residual fields is a field of these. -/
theorem isResidualField_residualDifferential (W : ResidualSpace P) (ι : Type) :
    IsResidualField (residualDifferential W ι) := by
  rintro (⟨_ | _, j, s⟩ | c) e he
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 he
    exact ⟨rfl, rfl⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 he
    exact ⟨rfl, rfl⟩
  · cases he

/-- Linear fields on the residual coordinates keep them. -/
theorem MovesResidual.derivation_mem {s : ℤ}
    {L : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) s} (hL : MovesResidual L)
    (hX : X ∈ boundedFunctionals W ι) : derivation L X ∈ boundedFunctionals W ι := by
  have hs := isSymmetricFunctional_derivation L (fun inA u v a b q α g _ m => by
    rw [hL.2 _ (by simp [CompositeIndex.block?]), hL.2 _ (by simp [CompositeIndex.block?])]
    simp) (isSymmetricFunctional_of_mem hX)
  refine ⟨⟨hs.1, hs.2⟩, fun K C => (hX.2 K C).imp fun m hm => hm.derivation _ fun x y hy =>
    ⟨hL.1 x y hy, ?_⟩⟩
  obtain ⟨_ | c, v⟩ := x
  · obtain ⟨_ | c, u⟩ := y
    · exact le_rfl
    · cases hL.1 _ _ hy
  · rw [hL.2 _ (by simp [CompositeIndex.block?])] at hy
    cases hy

/-- The differential of the residual fields keeps them. -/
theorem derivation_mem_boundedFunctionals (hX : X ∈ boundedFunctionals W ι) :
    derivation (residualDifferential W ι) X ∈ boundedFunctionals W ι :=
  MovesResidual.derivation_mem (isResidualField_residualDifferential W ι).apply hX

variable [Fintype ι]

/-- Second derivatives in the residual fields keep them. -/
theorem secondOrder_mem_boundedFunctionals (hX : X ∈ boundedFunctionals W ι)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    secondOrder c X ∈ boundedFunctionals W ι :=
  ⟨⟨secondOrder_mem hX.1.1, isWordSymmetric_secondOrder c (isSymmetricFunctional_of_mem hX).2⟩,
    fun K C => (hX.2 K C).imp fun _ hm => (hm.secondOrder c).mono (Nat.sub_le _ _)⟩

/-- The Laplacian `ħ² Δ` of the pairing `c` past the exponential of the residual action: the bracket
with the action adds the differential of the residual fields. -/
def twistedLaplacian (W : ResidualSpace P) (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (X : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  constantCoefficient 1 2 • secondOrder ((2⁻¹ : ℝ) • c) X +
    constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 • derivation (residualDifferential W ι) X

/-- It keeps them. -/
theorem twistedLaplacian_mem_boundedFunctionals (hX : X ∈ boundedFunctionals W ι)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    twistedLaplacian W c X ∈ boundedFunctionals W ι :=
  add_mem (Submodule.smul_mem _ _ (secondOrder_mem_boundedFunctionals hX _))
    (Submodule.smul_mem _ _ (derivation_mem_boundedFunctionals hX))

/-- It is a finite combination at each list and order. -/
theorem hasCombinations_twistedLaplacian
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    HasCombinations (twistedLaplacian W c) := by
  intro K l
  obtain ⟨q, -, hq⟩ := ((IsCombination.list_sum (P := fun _ => True)
    (Finset.univ : Finset ((Bool × ι × W.Res) × (Bool × ι × W.Res))).toList fun yz _ =>
      (isCombination_apply (coordinatePoint W yz.1 :: coordinatePoint W yz.2 :: l)).const_mul
        (algebraMap ℝ StateRing (((2⁻¹ : ℝ) • c) yz.1 yz.2))).const_mul
          (constantCoefficient 1 2)).add
    ((isCombination_derivation_apply (residualDifferential W ι) l).const_mul
      (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1))
  refine ⟨q, fun F j _ => congrArg _ (Eq.trans ?_ (hq F))⟩
  dsimp only
  rw [Finset.sum_map_toList, Fintype.sum_prod_type]
  simp only [twistedLaplacian, secondOrder, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def]

/-- **The boundary operator keeps them**, for the propagator of any space of residual fields. -/
theorem boundaryOperator_mem_boundedFunctionals [DecidableEq ι] {V : Interaction n P.M ι}
    (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V W'.gaugeData) (hX : X ∈ boundedFunctionals W ι) :
    boundaryOperator V { W.gaugeData with eta := W'.propagator } P.boundaryOrientation X ∈
      boundedFunctionals W ι := by
  set G : GaugeData n P.M P.N := { W.gaugeData with eta := W'.propagator }
  set oN := P.boundaryOrientation
  have hG : IsClopen G.aPart := P.isClopen_aPart
  have hs := isSymmetricFunctional_boundaryOperator_of_boundaryData (G := W.gaugeData)
    (η := W'.propagator) (V := V) (oN := oN)
    (fun hF => isSymmetricFunctional_boundaryOperator W' hn hcme hV hhidden hF) hn hG
    (isSymmetricFunctional_of_mem hX)
  refine ⟨⟨hs.1, hs.2⟩, fun K C => ?_⟩
  obtain ⟨A, hA⟩ := exists_weight_operatorKernel V G oN K
  obtain ⟨m, hm⟩ := hX.2 K (C + A)
  refine ⟨m, fun res k hres hk hlen j hj => ?_⟩
  have hf : ∀ k', (k'.map variableWeight).sum ≤ C + A → AgreeUpTo K (X (res ++ k')) 0 :=
    fun k' hk' => hm res k' hres hk' hlen
  have h1 := (agreeUpTo_derivation_of_weight (boundaryMap G hG) (w := variableWeight)
    (fun x y hy => ?_) k hf (hk.trans (Nat.le_add_right C A))).mul_left
      (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1)
  · have h2 : AgreeUpTo K (truncatedOperator G V hG oN K (fun k' => X (res ++ k')) k) 0 :=
      fun i hi => by
        rw [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, h1 i hi,
          agreeUpTo_collapseField_of_weight hA hf hk i hi, mul_zero, map_zero, add_zero]
    refine (agreeUpTo_boundaryOperator G hG V hn oN K X (res ++ k) j hj).trans
      ((congrArg (PowerSeries.coeff j)
        (truncatedOperator_prefix (V := V) (oN := oN) hG K hn res hres hX.1.1 k)).trans ?_)
    exact (h2.mul_left _ j hj).trans (by rw [mul_zero])
  · obtain ⟨_ | ⟨inA, I, q⟩, v⟩ := x
    · cases hy
    · obtain rfl := List.mem_singleton.1 hy
      exact le_rfl

/-- Substitutions of residual coordinates keep the bound on their number. -/
theorem VanishesBeyond.comap (hX : VanishesBeyond K C m X)
    (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) :
    VanishesBeyond K C m (comap (substitutionMap M) X) := by
  have hL : ∀ x : (W'.gaugeData.variables ι).Point, CompositeIndex.block? x.1 = none →
      ∀ y ∈ (substitutionMap M).apply x, CompositeIndex.block? y.1 = none := by
    rintro ⟨x | a, v⟩ hx y hy
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
      rfl
    · cases hx
  intro res k hres hk hlen j hj
  rw [BVBFV.comap, map_list_sum, List.map_map, map_zero]
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := exists_of_mem_choices_append _ hl
  obtain ⟨hlen', hp⟩ := marked_of_mem_choices _ hL hres h₁
  exact (hX k₁ k₂ hp ((sum_map_le_of_mem_choices _
    (variableWeight_le_of_mem_apply_substitutionMap M) h₂).trans hk) (by omega) j hj).trans
      (map_zero _)

/-- A substitution of residual fields takes them to such functionals. -/
theorem comap_mem_boundedFunctionals (hX : X ∈ boundedFunctionals W ι)
    (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) :
    comap (substitutionMap M) X ∈ boundedFunctionals W' ι :=
  ⟨⟨comap_mem _ hX.1.1,
    isWordSymmetric_comap_substitutionMap M (isSymmetricFunctional_of_mem hX).2⟩,
    fun K C => (hX.2 K C).imp fun _ hm => hm.comap M⟩

omit [Fintype ι] in
/-- **The Feynman series is one of them.** -/
theorem feynmanState_mem_boundedFunctionals (V : Interaction n P.M ι) :
    feynmanState V W.gaugeData P.orientation P.boundaryOrientation ∈ boundedFunctionals W ι :=
  ⟨⟨feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V),
    isWordSymmetric_feynmanState V W.gaugeData W.deg_le _ _⟩,
    exists_vanishesBeyond_feynmanState V⟩

end QuantisationTheory.BVBFV

end
