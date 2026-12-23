/-
The master operator on two test coordinates in front.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualSquareOnTests

/-!
# Two residual coordinates in front of the master operator

For residual coordinates `x`, `y` of odd total degree of a space with test coordinates, the master
operator anticommutes with putting `x`, `y` in front of the state, and on lists without test
coordinates it is that of the space.

## Main results

* `QuantisationTheory.BVBFV.truncatedOperator_includeResidual`
* `QuantisationTheory.BVBFV.masterOperator_withTests_pair`
* `QuantisationTheory.BVBFV.derivation_testsDifferential_pair`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  {ι : Type}

/-- A variable keeps its degree with test coordinates. -/
theorem degree_includeResidual (x : (W.gaugeData.variables ι).Point) :
    ((withTests W inA hp β).variables ι).degree (includeResidual W inA hp β x).1 =
      (W.gaugeData.variables ι).degree x.1 := by
  obtain ⟨⟨_ | _, j, r⟩ | c, v⟩ := x <;> rfl

/-- A variable keeps its word with test coordinates. -/
theorem block_includeResidual (x : (W.gaugeData.variables ι).Point) :
    CompositeIndex.block? (includeResidual W inA hp β x).1 = CompositeIndex.block? x.1 := by
  obtain ⟨⟨b, j, r⟩ | c, v⟩ := x <;> rfl

/-- The differential of the boundary fields does not see test coordinates. -/
theorem apply_boundaryMap_includeResidual (hA : IsClopen P.aPart)
    (x : (W.gaugeData.variables ι).Point) :
    (boundaryMap (withTests W inA hp β) hA).apply (includeResidual W inA hp β x) =
      ((boundaryMap W.gaugeData hA).apply x).map (includeResidual W inA hp β) := by
  obtain ⟨⟨b, j, r⟩ | ⟨c, I, q⟩, v⟩ := x <;> rfl

/-- The differential of the residual fields does not see test coordinates. -/
theorem apply_testsDifferential_includeResidual (x : (W.gaugeData.variables ι).Point) :
    (testsDifferential W inA hp β ι).apply (includeResidual W inA hp β x) =
      ((residualDifferential W ι).apply x).map (includeResidual W inA hp β) := by
  obtain ⟨⟨b, j, r⟩ | c, v⟩ := x
  · exact apply_testsDifferential_inl W inA hp β b j r v
  · rfl

/-- The derivation of the residual fields on lists without test coordinates. -/
theorem derivation_testsDifferential_includeResidual
    (f : List ((withTests W inA hp β).variables ι).Point → StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    derivation (testsDifferential W inA hp β ι) f (l.map (includeResidual W inA hp β)) =
      derivation (residualDifferential W ι) (fun m => f (m.map (includeResidual W inA hp β))) l :=
  derivation_map _ _ _ (degree_includeResidual W) (apply_testsDifferential_includeResidual W) f l

variable [Fintype ι] (V : Interaction n P.M ι)

/-- **`Ω` on lists without test coordinates is that of the space.** -/
theorem truncatedOperator_includeResidual (hA : IsClopen P.aPart) (K : ℕ)
    (f : List ((withTests W inA hp β).variables ι).Point → StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    truncatedOperator (withTests W inA hp β) V hA P.boundaryOrientation K f
        (l.map (includeResidual W inA hp β)) =
      truncatedOperator W.gaugeData V hA P.boundaryOrientation K
        (fun m => f (m.map (includeResidual W inA hp β))) l := by
  simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg (_ * ·)
    (derivation_map _ _ _ (degree_includeResidual W) (apply_boundaryMap_includeResidual W hA) f l))
        ?_
  simp only [collapseField, splitSum_map _ (degree_includeResidual W)]
  refine splitSum_congr fun S U _ => ?_
  by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
  · obtain ⟨x, hx, hb⟩ := hS
    rw [operatorKernel_eq_nil_of_mem V W.gaugeData P.boundaryOrientation K ⟨x, hx, hb⟩,
      operatorKernel_eq_nil_of_mem V (withTests W inA hp β) P.boundaryOrientation K
        ⟨_, List.mem_map_of_mem hx, (block_includeResidual W x).trans hb⟩]
    rfl
  obtain ⟨S₀, rfl⟩ := exists_map_boundaryInclusion W.gaugeData S fun x hx hb => hS ⟨x, hx, hb⟩
  have hi : ∀ m : List ((W.gaugeData.boundaryData W.propagator).variables ι).Point,
      (m.map (boundaryInclusion W.gaugeData W.propagator)).map (includeResidual W inA hp β) =
        m.map (boundaryInclusion (withTests W inA hp β) (withTests W inA hp β).eta) := fun m => by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨⟨_, _, r⟩ | c, v⟩ := x
    · exact (r : Empty).elim
    · rfl
  rw [hi]
  refine (listKernelValue_operatorKernel_inclusion (withTests W inA hp β) S₀
    P.boundaryOrientation K _).trans ?_
  refine Eq.trans ?_ (listKernelValue_operatorKernel_inclusion W.gaugeData S₀
    P.boundaryOrientation K _).symm
  refine listKernelValue_congr fun c _ => ?_
  exact congrArg f ((congrArg (· ++ U.map (includeResidual W inA hp β)) (hi _).symm).trans
    List.map_append.symm)

omit [Fintype ι] in
/-- Two coordinates of odd total degree in front anticommute with `Ω`. -/
theorem truncatedOperator_pair (hn : n ≠ 0) (hA : IsClopen P.aPart) (K : ℕ)
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing)
    {x y : ((withTests W inA hp β).variables ι).Point}
    (hx : CompositeIndex.block? x.1 = none) (hy : CompositeIndex.block? y.1 = none)
    (hxy : Odd (((withTests W inA hp β).variables ι).degree x.1 +
      ((withTests W inA hp β).variables ι).degree y.1))
    (l : List ((withTests W inA hp β).variables ι).Point) :
    truncatedOperator (withTests W inA hp β) V hA P.boundaryOrientation K f (x :: y :: l) =
      -truncatedOperator (withTests W inA hp β) V hA P.boundaryOrientation K
        (fun k => f (x :: y :: k)) l := by
  have hnil : ∀ z : ((withTests W inA hp β).variables ι).Point, CompositeIndex.block? z.1 = none →
      (boundaryMap (withTests W inA hp β) hA).apply z = [] := by
    rintro ⟨c | c, v⟩ hz
    · rfl
    · exact absurd hz (Option.some_ne_none _)
  have hsign : koszulSign StateRing (-1) (((withTests W inA hp β).variables ι).degree x.1) *
      koszulSign StateRing (-1) (((withTests W inA hp β).variables ι).degree y.1) = -1 := by
    rw [← koszulSign_add_right, koszulSign, Int.negOnePow_odd _ (odd_neg_one.mul hxy)]
    simp
  have h := collapseField_insertion_insertion hf
    (isOddKernel_operatorKernel V (withTests W inA hp β) hn P.boundaryOrientation K hf) hxy
    (fun S => operatorKernel_eq_nil_of_mem V _ _ K ⟨_, List.mem_cons_self, hx⟩)
    (fun S => operatorKernel_eq_nil_of_mem V _ _ K ⟨_, List.mem_cons_self, hy⟩) l
  simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivation_cons, hnil x
      hx,
    hnil y hy, List.map_nil, List.sum_nil, zero_add,
    show insertion y (insertion x f) = fun k => f (x :: y :: k) from rfl]
  linear_combination h + constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
    derivation (boundaryMap (withTests W inA hp β) hA) (fun k => f (x :: y :: k)) l * hsign

/-- The boundary operator on two coordinates of odd total degree in front. -/
theorem boundaryOperator_pair (hn : n ≠ 0)
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing)
    {x y : ((withTests W inA hp β).variables ι).Point}
    (hx : CompositeIndex.block? x.1 = none) (hy : CompositeIndex.block? y.1 = none)
    (hxy : Odd (((withTests W inA hp β).variables ι).degree x.1 +
      ((withTests W inA hp β).variables ι).degree y.1))
    (l : List (W.gaugeData.variables ι).Point) :
    boundaryOperator V (withTests W inA hp β) P.boundaryOrientation f
        (x :: y :: l.map (includeResidual W inA hp β)) =
      -boundaryOperator V W.gaugeData P.boundaryOrientation
        (fun m => f (x :: y :: m.map (includeResidual W inA hp β))) l := by
  refine PowerSeries.ext fun K => ?_
  have hA : IsClopen P.aPart := P.isClopen_aPart
  have h₁ := agreeUpTo_boundaryOperator (withTests W inA hp β) hA V hn P.boundaryOrientation K f
    (x :: y :: l.map (includeResidual W inA hp β)) K le_rfl
  have h₂ := agreeUpTo_boundaryOperator W.gaugeData hA V hn P.boundaryOrientation K
    (fun m => f (x :: y :: m.map (includeResidual W inA hp β))) l K le_rfl
  have h₃ := truncatedOperator_pair W V hn hA K hf hx hy hxy
    (l.map (includeResidual W inA hp β))
  rw [truncatedOperator_includeResidual W V hA K (fun k => f (x :: y :: k)) l] at h₃
  simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₃
  rw [map_neg, h₂, ← map_neg, ← h₃]
  exact h₁

/-- The Laplacian on two coordinates of odd total degree in front of the state. -/
theorem residualLaplacian_pair (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    {x y : ((withTests W inA hp β).variables ι).Point}
    (hxy : Odd (((withTests W inA hp β).variables ι).degree x.1 +
      ((withTests W inA hp β).variables ι).degree y.1))
    (l : List (W.gaugeData.variables ι).Point) :
    residualLaplacian (withTests W inA hp β)
        (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation)
        (x :: y :: l.map (includeResidual W inA hp β)) =
      -residualLaplacian W.gaugeData
        (fun m => feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation
          (x :: y :: m.map (includeResidual W inA hp β))) l := by
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  have hψ : feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation ∈
      formalFunctionals ((withTests W inA hp β).variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  simp only [residualLaplacian, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_sum_type _).trans ?_
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (T × Bool))) fun te _ => ?_, add_zero]
  swap
  · refine mul_eq_zero_of_right _ (feynmanState_withTests_dead W V (i := i) (te := te) ?_)
    cases h : inA te.1
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_neg]
  refine congrArg (_ * ·) ((apply_swap_pairs hψ _ _ _ _ _).trans ?_)
  rw [degree_residualPoint_add (G := withTests W inA hp β) i (Sum.inl r),
    show koszulSign StateRing (-1) (((withTests W inA hp β).variables ι).degree x.1 +
      ((withTests W inA hp β).variables ι).degree y.1) = -1 by
      rw [koszulSign, Int.negOnePow_odd _ (odd_neg_one.mul hxy)]; simp, neg_one_mul]
  rfl

/-- **The master operator on two coordinates of odd total degree in front of the state.** -/
theorem masterOperator_withTests_pair (hn : n ≠ 0)
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    {x y : ((withTests W inA hp β).variables ι).Point}
    (hx : CompositeIndex.block? x.1 = none) (hy : CompositeIndex.block? y.1 = none)
    (hxy : Odd (((withTests W inA hp β).variables ι).degree x.1 +
      ((withTests W inA hp β).variables ι).degree y.1))
    (l : List (W.gaugeData.variables ι).Point) :
    masterOperator V (withTests W inA hp β) P.boundaryOrientation
        (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation)
        (x :: y :: l.map (includeResidual W inA hp β)) =
      -masterOperator V W.gaugeData P.boundaryOrientation
        (fun m => feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation
          (x :: y :: m.map (includeResidual W inA hp β))) l := by
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  simp only [masterOperator, Pi.add_apply, residualLaplacian_pair W V hβ hxy l,
    boundaryOperator_pair W V hn
      (feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)) hx hy hxy l]
  ring

omit [Fintype ι] in
/-- The derivation on two coordinates with one image each in front. -/
theorem derivation_testsDifferential_pair
    (f : List ((withTests W inA hp β).variables ι).Point → StateRing)
    (x y x' y' : ((withTests W inA hp β).variables ι).Point)
    (hx : (testsDifferential W inA hp β ι).apply x = [x'])
    (hy : (testsDifferential W inA hp β ι).apply y = [y'])
    (l : List (W.gaugeData.variables ι).Point) :
    derivation (testsDifferential W inA hp β ι) f (x :: y :: l.map (includeResidual W inA hp β)) =
      f (x' :: y :: l.map (includeResidual W inA hp β)) +
        koszulSign StateRing (-1) (((withTests W inA hp β).variables ι).degree x.1) *
          (f (x :: y' :: l.map (includeResidual W inA hp β)) +
            koszulSign StateRing (-1) (((withTests W inA hp β).variables ι).degree y.1) *
              derivation (residualDifferential W ι)
                (fun m => f (x :: y :: m.map (includeResidual W inA hp β))) l) := by
  rw [derivation_cons, derivation_cons, hx, hy, derivation_testsDifferential_includeResidual]
  simp [insertion]

end QuantisationTheory.BVBFV
