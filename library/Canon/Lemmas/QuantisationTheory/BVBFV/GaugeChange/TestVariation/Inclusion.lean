/-
Test coordinates of one family among those of two.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ProductsDerivative

/-!
# Two families of test coordinates

The space with test coordinates for a family of forms sits in that with test coordinates for two
families.  The inclusion keeps degrees, words, forms and the differentials, and on lists from the
smaller space the boundary operator and the Laplacian are those of that space, up to the sign of
two coordinates of odd total degree in front.

## Main definitions

* `QuantisationTheory.BVBFV.joinedForms`: the two families as one.
* `QuantisationTheory.BVBFV.includeTests`: the inclusion.

## Main results

* `QuantisationTheory.BVBFV.haveSameForms_includeTests`
* `QuantisationTheory.BVBFV.truncatedOperator_includeTests`
* `QuantisationTheory.BVBFV.masterOperator_tests_pair`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  {U : Type} [Fintype U] {p' : U → ℕ} {inA' : U → Bool} {hp' : ∀ u, p' u ≤ n}
  {β' : ∀ u, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p' u)]→L[ℝ] ℝ}
  {ι : Type}

omit [Fintype T] [Fintype U] in
/-- The bounds of the degrees of two families. -/
theorem joinedBound (hp : ∀ t, p t ≤ n) (hp' : ∀ u, p' u ≤ n) : ∀ z, Sum.elim p p' z ≤ n
  | Sum.inl t => hp t
  | Sum.inr u => hp' u

/-- Two families of forms as one. -/
def joinedForms (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)
    (β' : ∀ u, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p' u)]→L[ℝ] ℝ) :
    ∀ z, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (Sum.elim p p' z)]→L[ℝ] ℝ
  | Sum.inl t => β t
  | Sum.inr u => β' u

variable (inA inA' hp hp' β β') in
/-- The space with test coordinates for both families. -/
abbrev joinedTests : GaugeData n P.M P.N :=
  withTests W (Sum.elim inA inA') (joinedBound hp hp') (joinedForms β β')

variable (inA inA' hp hp' β β') in
/-- A variable with the first test coordinates as one with both. -/
def includeTests : ((withTests W inA hp β).variables ι).Point →
    ((joinedTests W inA hp β inA' hp' β').variables ι).Point
  | ⟨Sum.inl (b, j, Sum.inl r), v⟩ => ⟨Sum.inl (b, j, Sum.inl r), v⟩
  | ⟨Sum.inl (b, j, Sum.inr (t, e)), v⟩ => ⟨Sum.inl (b, j, Sum.inr (Sum.inl t, e)), v⟩
  | ⟨Sum.inr c, v⟩ => ⟨Sum.inr c, v⟩

/-- A variable keeps its degree. -/
theorem degree_includeTests (x : ((withTests W inA hp β).variables ι).Point) :
    ((joinedTests W inA hp β inA' hp' β').variables ι).degree
        (includeTests W inA hp β inA' hp' β' x).1 =
      ((withTests W inA hp β).variables ι).degree x.1 := by
  obtain ⟨⟨_ | _, j, r | ⟨t, e⟩⟩ | c, v⟩ := x <;> rfl

/-- The degree of a list is kept. -/
theorem listDegree_map_includeTests (l : List ((withTests W inA hp β).variables ι).Point) :
    ((joinedTests W inA hp β inA' hp' β').variables ι).listDegree
        (l.map (includeTests W inA hp β inA' hp' β')) =
      ((withTests W inA hp β).variables ι).listDegree l := by
  simp only [GradedSpace.listDegree, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => degree_includeTests W x)

/-- A variable keeps its word. -/
theorem block_includeTests (x : ((withTests W inA hp β).variables ι).Point) :
    CompositeIndex.block? (includeTests W inA hp β inA' hp' β' x).1 =
      CompositeIndex.block? x.1 := by
  obtain ⟨⟨b, j, r | ⟨t, e⟩⟩ | c, v⟩ := x <;> rfl

/-- A list has the forms of its image, whatever the propagators. -/
theorem haveSameForms_includeTests (η η' : P.PairForm n)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    HaveSameForms
      (G := (withTests W inA hp β).withForms η (withTests W inA hp β).chi
        (withTests W inA hp β).chiDual)
      (G' := (joinedTests W inA hp β inA' hp' β').withForms η'
        (joinedTests W inA hp β inA' hp' β').chi (joinedTests W inA hp β inA' hp' β').chiDual)
      l (l.map (includeTests W inA hp β inA' hp' β')) := by
  have hlen : l.length = (l.map (includeTests W inA hp β inA' hp' β')).length :=
    (List.length_map _).symm
  have hget : ∀ a : Fin l.length, (l.map (includeTests W inA hp β inA' hp' β')).get
      (Fin.cast hlen a) = includeTests W inA hp β inA' hp' β' (l.get a) := fun a => by simp
  refine ⟨hlen, fun a => ?_, fun a => ?_, fun a d i => ?_, fun a x => ?_, fun a y => ?_⟩
  · exact (congrArg (fun z => CompositeIndex.block? z.1) (hget a)).trans
      (block_includeTests W (l.get a))
  · exact (congrArg (fun z => ((joinedTests W inA hp β inA' hp' β').variables ι).degree z.1)
      (hget a)).trans (degree_includeTests W (l.get a))
  · refine Iff.trans (iff_of_eq (congrArg
      (fun z : ((joinedTests W inA hp β inA' hp' β').variables ι).Point =>
        ∃ r, z.1 = Sum.inl (d, i, r)) (hget a))) ?_
    rcases l.get a with ⟨⟨d', j, r | ⟨t, e⟩⟩ | c, v⟩
    · exact ⟨fun ⟨_, e⟩ => by cases e; exact ⟨_, rfl⟩, fun ⟨_, e⟩ => by cases e; exact ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨_, e⟩ => by cases e; exact ⟨_, rfl⟩, fun ⟨_, e⟩ => by cases e; exact ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨_, e⟩ => (nomatch e), fun ⟨_, e⟩ => (nomatch e)⟩
  · simp only [residualForm]
    rw [hget a]
    rcases l.get a with ⟨⟨_ | _, j, r | ⟨t, _ | _⟩⟩ | c, v⟩ <;> rfl
  · simp only [boundaryForm]
    rw [hget a]
    rcases l.get a with ⟨⟨_ | _, j, r | ⟨t, e⟩⟩ | c, v⟩ <;> rfl

/-- The differential of the boundary fields commutes with the inclusion. -/
theorem apply_boundaryMap_includeTests (hA : IsClopen P.aPart)
    (x : ((withTests W inA hp β).variables ι).Point) :
    (boundaryMap (joinedTests W inA hp β inA' hp' β') hA).apply
        (includeTests W inA hp β inA' hp' β' x) =
      ((boundaryMap (withTests W inA hp β) hA).apply x).map
        (includeTests W inA hp β inA' hp' β') := by
  obtain ⟨⟨b, j, r | ⟨t, e⟩⟩ | ⟨c, I, q⟩, v⟩ := x <;> rfl

/-- The differential of residual fields and test coordinates commutes with the inclusion. -/
theorem apply_testsDifferential_includeTests (x : ((withTests W inA hp β).variables ι).Point) :
    (testsDifferential W (Sum.elim inA inA') (joinedBound hp hp') (joinedForms β β') ι).apply
        (includeTests W inA hp β inA' hp' β' x) =
      ((testsDifferential W inA hp β ι).apply x).map (includeTests W inA hp β inA' hp' β') := by
  obtain ⟨⟨b, j, r | ⟨t, _ | _⟩⟩ | c, v⟩ := x
  · refine (apply_testsDifferential_inl W _ _ _ b j r v).trans ?_
    refine Eq.trans ?_ (congrArg (List.map _) (apply_testsDifferential_inl W inA hp β b j r v).symm)
    rw [List.map_map]
    refine List.map_congr_left fun z _ => ?_
    obtain ⟨⟨b', j', s⟩ | c, u⟩ := z <;> rfl
  · simp only [GradedMap.apply, testsDifferential, includeTests, Sum.elim_inl]
    rcases eq_or_ne b (!inA t) with rfl | hb
    · simp
      rfl
    · simp [hb]
      rfl
  · rfl
  · rfl

/-- The derivation on lists from the smaller space. -/
theorem derivation_testsDifferential_includeTests
    (f : List ((joinedTests W inA hp β inA' hp' β').variables ι).Point → StateRing)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    derivation (testsDifferential W (Sum.elim inA inA') (joinedBound hp hp')
        (joinedForms β β') ι) f (l.map (includeTests W inA hp β inA' hp' β')) =
      derivation (testsDifferential W inA hp β ι)
        (fun m => f (m.map (includeTests W inA hp β inA' hp' β'))) l :=
  derivation_map _ _ _ (degree_includeTests W) (apply_testsDifferential_includeTests W) f l

variable [Fintype ι] (V : Interaction n P.M ι)

/-- **`Ω` on lists from the smaller space is that of that space.** -/
theorem truncatedOperator_includeTests (hA : IsClopen P.aPart) (K : ℕ)
    (f : List ((joinedTests W inA hp β inA' hp' β').variables ι).Point → StateRing)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    truncatedOperator (joinedTests W inA hp β inA' hp' β') V hA P.boundaryOrientation K f
        (l.map (includeTests W inA hp β inA' hp' β')) =
      truncatedOperator (withTests W inA hp β) V hA P.boundaryOrientation K
        (fun m => f (m.map (includeTests W inA hp β inA' hp' β'))) l := by
  simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg (_ * ·)
    (derivation_map _ _ _ (degree_includeTests W) (apply_boundaryMap_includeTests W hA) f l)) ?_
  simp only [collapseField, splitSum_map _ (degree_includeTests W)]
  refine splitSum_congr fun S R _ => ?_
  by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
  · obtain ⟨x, hx, hb⟩ := hS
    rw [operatorKernel_eq_nil_of_mem V (withTests W inA hp β) P.boundaryOrientation K ⟨x, hx, hb⟩,
      operatorKernel_eq_nil_of_mem V (joinedTests W inA hp β inA' hp' β') P.boundaryOrientation K
        ⟨_, List.mem_map_of_mem hx, (block_includeTests W x).trans hb⟩]
    rfl
  obtain ⟨S₀, rfl⟩ := exists_map_boundaryInclusion (withTests W inA hp β) S
    fun x hx hb => hS ⟨x, hx, hb⟩
  have hi : ∀ m : List (((withTests W inA hp β).boundaryData
        (withTests W inA hp β).eta).variables ι).Point,
      (m.map (boundaryInclusion (withTests W inA hp β) (withTests W inA hp β).eta)).map
          (includeTests W inA hp β inA' hp' β') =
        m.map (boundaryInclusion (joinedTests W inA hp β inA' hp' β')
          (joinedTests W inA hp β inA' hp' β').eta) := fun m => by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨⟨_, _, r⟩ | c, v⟩ := x
    · exact (r : Empty).elim
    · rfl
  rw [hi]
  refine (listKernelValue_operatorKernel_inclusion (joinedTests W inA hp β inA' hp' β') S₀
    P.boundaryOrientation K _).trans ?_
  refine Eq.trans ?_ (listKernelValue_operatorKernel_inclusion (withTests W inA hp β) S₀
    P.boundaryOrientation K _).symm
  refine listKernelValue_congr fun c _ => ?_
  exact congrArg f ((congrArg (· ++ R.map (includeTests W inA hp β inA' hp' β'))
    (hi _).symm).trans List.map_append.symm)

/-- The boundary operator on two coordinates of odd total degree in front. -/
theorem boundaryOperator_tests_pair (hn : n ≠ 0)
    {f : List ((joinedTests W inA hp β inA' hp' β').variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((joinedTests W inA hp β inA' hp' β').variables ι) StateRing)
    {x y : ((joinedTests W inA hp β inA' hp' β').variables ι).Point}
    (hx : CompositeIndex.block? x.1 = none) (hy : CompositeIndex.block? y.1 = none)
    (hxy : Odd (((joinedTests W inA hp β inA' hp' β').variables ι).degree x.1 +
      ((joinedTests W inA hp β inA' hp' β').variables ι).degree y.1))
    (l : List ((withTests W inA hp β).variables ι).Point) :
    boundaryOperator V (joinedTests W inA hp β inA' hp' β') P.boundaryOrientation f
        (x :: y :: l.map (includeTests W inA hp β inA' hp' β')) =
      -boundaryOperator V (withTests W inA hp β) P.boundaryOrientation
        (fun m => f (x :: y :: m.map (includeTests W inA hp β inA' hp' β'))) l := by
  refine PowerSeries.ext fun K => ?_
  have hA : IsClopen P.aPart := P.isClopen_aPart
  have h₁ := agreeUpTo_boundaryOperator (joinedTests W inA hp β inA' hp' β') hA V hn
    P.boundaryOrientation K f (x :: y :: l.map (includeTests W inA hp β inA' hp' β')) K le_rfl
  have h₂ := agreeUpTo_boundaryOperator (withTests W inA hp β) hA V hn P.boundaryOrientation K
    (fun m => f (x :: y :: m.map (includeTests W inA hp β inA' hp' β'))) l K le_rfl
  have h₃ := truncatedOperator_pair W V hn hA K hf hx hy hxy
    (l.map (includeTests W inA hp β inA' hp' β'))
  rw [truncatedOperator_includeTests W V hA K (fun k => f (x :: y :: k)) l] at h₃
  simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₃
  rw [map_neg, h₂, ← map_neg, ← h₃]
  exact h₁

/-- The Laplacian on two coordinates of odd total degree in front of the state. -/
theorem residualLaplacian_tests_pair (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    (hβ' : ∀ u, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β' u))
    {x y : ((joinedTests W inA hp β inA' hp' β').variables ι).Point}
    (hxy : Odd (((joinedTests W inA hp β inA' hp' β').variables ι).degree x.1 +
      ((joinedTests W inA hp β inA' hp' β').variables ι).degree y.1))
    (l : List ((withTests W inA hp β).variables ι).Point) :
    residualLaplacian (joinedTests W inA hp β inA' hp' β')
        (feynmanState V (joinedTests W inA hp β inA' hp' β') P.orientation P.boundaryOrientation)
        (x :: y :: l.map (includeTests W inA hp β inA' hp' β')) =
      -residualLaplacian (withTests W inA hp β)
        (fun m => feynmanState V (joinedTests W inA hp β inA' hp' β') P.orientation
          P.boundaryOrientation (x :: y :: m.map (includeTests W inA hp β inA' hp' β'))) l := by
  have hG := isStokesGaugeData_withTests W (inA := Sum.elim inA inA')
    (hp := joinedBound hp hp') (β := joinedForms β β') (Sum.rec hβ hβ')
  have hψ : feynmanState V (joinedTests W inA hp β inA' hp' β') P.orientation
      P.boundaryOrientation ∈
      formalFunctionals ((joinedTests W inA hp β inA' hp' β').variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  simp only [residualLaplacian, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_sum_type _).trans ?_
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset ((T ⊕ U) × Bool))) fun te _ => ?_, add_zero]
  swap
  · refine mul_eq_zero_of_right _ (feynmanState_withTests_dead W V (i := i) (te := te) ?_)
    cases h : Sum.elim inA inA' te.1
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  refine Eq.trans ?_ (Fintype.sum_sum_type _).symm
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (T × Bool))) fun te _ => ?_, add_zero]
  swap
  · refine neg_eq_zero.2 (mul_eq_zero_of_right _
      (feynmanState_withTests_dead W V (i := i) (te := (Sum.inl te.1, te.2)) ?_))
    simp only [List.map_cons, Sum.elim_inl]
    cases h : inA te.1
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_neg]
  refine congrArg (_ * ·) ((apply_swap_pairs hψ _ _ _ _ _).trans ?_)
  rw [degree_residualPoint_add (G := joinedTests W inA hp β inA' hp' β') i (Sum.inl r),
    show koszulSign StateRing (-1) (((joinedTests W inA hp β inA' hp' β').variables ι).degree x.1 +
      ((joinedTests W inA hp β inA' hp' β').variables ι).degree y.1) = -1 by
      rw [koszulSign, Int.negOnePow_odd _ (odd_neg_one.mul hxy)]; simp, neg_one_mul]
  rfl

/-- **The master operator on two coordinates of odd total degree in front of the state.** -/
theorem masterOperator_tests_pair (hn : n ≠ 0)
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    (hβ' : ∀ u, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β' u))
    {x y : ((joinedTests W inA hp β inA' hp' β').variables ι).Point}
    (hx : CompositeIndex.block? x.1 = none) (hy : CompositeIndex.block? y.1 = none)
    (hxy : Odd (((joinedTests W inA hp β inA' hp' β').variables ι).degree x.1 +
      ((joinedTests W inA hp β inA' hp' β').variables ι).degree y.1))
    (l : List ((withTests W inA hp β).variables ι).Point) :
    masterOperator V (joinedTests W inA hp β inA' hp' β') P.boundaryOrientation
        (feynmanState V (joinedTests W inA hp β inA' hp' β') P.orientation P.boundaryOrientation)
        (x :: y :: l.map (includeTests W inA hp β inA' hp' β')) =
      -masterOperator V (withTests W inA hp β) P.boundaryOrientation
        (fun m => feynmanState V (joinedTests W inA hp β inA' hp' β') P.orientation
          P.boundaryOrientation (x :: y :: m.map (includeTests W inA hp β inA' hp' β'))) l := by
  have hG := isStokesGaugeData_withTests W (inA := Sum.elim inA inA')
    (hp := joinedBound hp hp') (β := joinedForms β β') (Sum.rec hβ hβ')
  simp only [masterOperator, Pi.add_apply, residualLaplacian_tests_pair W V hβ hβ' hxy l,
    boundaryOperator_tests_pair W V hn
      (feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)) hx hy hxy l]
  ring

omit [Fintype ι] in
/-- The derivation on two coordinates with one image each in front. -/
theorem derivation_testsDifferential_tests_pair
    (f : List ((joinedTests W inA hp β inA' hp' β').variables ι).Point → StateRing)
    (x y x' y' : ((joinedTests W inA hp β inA' hp' β').variables ι).Point)
    (hx : (testsDifferential W (Sum.elim inA inA') (joinedBound hp hp') (joinedForms β β') ι).apply
      x = [x'])
    (hy : (testsDifferential W (Sum.elim inA inA') (joinedBound hp hp') (joinedForms β β') ι).apply
      y = [y'])
    (l : List ((withTests W inA hp β).variables ι).Point) :
    derivation (testsDifferential W (Sum.elim inA inA') (joinedBound hp hp') (joinedForms β β') ι) f
        (x :: y :: l.map (includeTests W inA hp β inA' hp' β')) =
      f (x' :: y :: l.map (includeTests W inA hp β inA' hp' β')) +
        koszulSign StateRing (-1)
            (((joinedTests W inA hp β inA' hp' β').variables ι).degree x.1) *
          (f (x :: y' :: l.map (includeTests W inA hp β inA' hp' β')) +
            koszulSign StateRing (-1)
                (((joinedTests W inA hp β inA' hp' β').variables ι).degree y.1) *
              derivation (testsDifferential W inA hp β ι)
                (fun m => f (x :: y :: m.map (includeTests W inA hp β inA' hp' β'))) l) := by
  rw [derivation_cons, derivation_cons, hx, hy, derivation_testsDifferential_includeTests]
  simp [insertion]

end QuantisationTheory.BVBFV
