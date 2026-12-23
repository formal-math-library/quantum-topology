import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedCrossing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedPairMap

/-!
# The braid generators preserve the completion of the braided core

The braid generator of two neighbouring legs conjugates by their bead and exchanges them. It acts
in the two legs by a crossing of the square and leaves the others alone, so for a crossing family,
and a second family whose pairs the crossing expands in their lattice, it takes the completion of
the braided core that keeps track of the second lattice into itself, in both directions.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemma 7.10 and Section 8.7.

## Main results

* `Canon.FormalQuantumGroup.IsCrossingFamily.swap_conj_mem_mixedCompletion`,
  `conj_swap_mem_mixedCompletion`: the two generators.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {D : CartanDatum I} {d : I → ℂˣ} {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
  {u : Fin n → RootPower D.a d 1} (hp : u p = 1) (hq : u q = 1)

include hp hq in
/-- Exchanging two legs in which a tensor is `1` leaves it alone. -/
theorem rootPlace_swap_legTensor :
    rootPlace D.a d (Equiv.swap p q).toEmbedding (legTensor D.a d n u) = legTensor D.a d n u := by
  rw [legTensor_apply, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
  rw [Function.comp_apply]
  by_cases h₁ : i = p
  · subst i
    simp [hp]
  · by_cases h₂ : i = q
    · subst i
      simp [hq]
    · rw [rootPlace_rootPlace]
      congr 2
      exact Function.Embedding.ext fun _ ↦ Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- Exchanging two legs is exchanging the legs of what is placed in them. -/
theorem rootPlace_swap_pairLeg (z : RootPower D.a d 2) :
    rootPlace D.a d (Equiv.swap p q).toEmbedding (rootPlace D.a d (pairLeg hpq) z) =
      rootPlace D.a d (pairLeg hpq)
        (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) z) := by
  rw [rootPlace_rootPlace, rootPlace_rootPlace]
  congr 2
  refine Function.Embedding.ext fun i ↦ ?_
  fin_cases i
  · exact Equiv.swap_apply_left p q
  · exact Equiv.swap_apply_right p q

/-- The inverse bead of two different legs is the placed inverse R-matrix. -/
theorem coe_legBead_inv_of_ne [Fintype I] [DecidableEq I] {w : List I}
    (h : IsStandardData D d w) (hpq : p ≠ q) :
    (↑(legBead h p q)⁻¹ : RootPower D.a d n) =
      rootPlace D.a d (pairLeg hpq) ↑(rootRMatrix h)⁻¹ := by
  rw [legBead, dif_neg hpq, ← map_inv]
  rfl

namespace IsCrossingFamily

variable [Fintype I] [DecidableEq I] {w : List I} {h : IsStandardData D d w}
  {ι : Type*} {e : ι → FormalQuantumGroup D.a d} {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}
  {P : Type*} {ν : P → ℕ} {α : P → I →₀ ℤ}
  {L M : P → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1}
  {a b : P → RootPower D.a d 1} (hF : IsCrossingFamily h e wt s ν α L M a b)
  (he : LinearIndependent (PowerSeries ℂ) (braidedBasis e wt (n := n)))

include hF in
/-- The expansions of the crossing pushed down on transmuted pairs. -/
theorem hasWeightExpansion_over (J : Fin 2 → ι) :
    HasWeightExpansion e wt s (fun x : P × P ↦ max (ν x.1) (ν x.2))
      (fun x : P × P ↦ α x.1 + (wt (J 1) + α x.2))
      (∑ i, wt (J i))
      (∏ i, s (J i)) (crossingOver h (braidedBasis e wt J)) := by
  rw [Fin.sum_univ_two, Fin.prod_univ_two, braidedBasis_pair]
  have hmul : ∀ x y, crossingOver h (x * y) = crossingOver h x * crossingOver h y := fun x y ↦ by
    simp only [crossingOver, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← map_mul, mul_assoc,
      Units.inv_mul_cancel_left]
  rw [hmul]
  have h₀ := hF.hasWeightExpansion_over_first (γ := wt (J 0)) (c := s (J 0))
    (x := rootLeg D.a d 0 (e (J 0))) (Submodule.subset_span ⟨⟨J 0, rfl⟩, rfl⟩)
    (Submodule.subset_span ⟨⟨J 0, rfl⟩, rfl⟩)
  have h₁ := hF.hasWeightExpansion_over_second (J 1)
  have h₂ := HasWeightExpansion.mul h.coe_scaling hF.weight hF.mul_span hF.mul_lattice h₀ h₁
  exact h₂

include hF in
/-- The expansions of the crossing pushed up on transmuted pairs. -/
theorem hasWeightExpansion_under (J : Fin 2 → ι) :
    HasWeightExpansion e wt s (fun x : P × P ↦ max (ν x.1) (ν x.2))
      (fun x : P × P ↦ -α x.1 + (wt (J 1) - α x.2))
      (∑ i, wt (J i))
      (∏ i, s (J i)) (crossingUnder h (braidedBasis e wt J)) := by
  rw [Fin.sum_univ_two, Fin.prod_univ_two, braidedBasis_pair]
  have hmul : ∀ x y, crossingUnder h (x * y) = crossingUnder h x * crossingUnder h y := fun x y ↦ by
    simp only [crossingUnder, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_mul, mul_assoc,
      Units.mul_inv_cancel_left]
  rw [hmul]
  have h₀ := hF.hasWeightExpansion_under_first (γ := wt (J 0)) (c := s (J 0))
    (x := rootLeg D.a d 0 (e (J 0))) (Submodule.subset_span ⟨⟨J 0, rfl⟩, rfl⟩)
    (Submodule.subset_span ⟨⟨J 0, rfl⟩, rfl⟩)
  have h₁ := hF.hasWeightExpansion_under_second (J 1)
  have h₂ := HasWeightExpansion.mul h.coe_scaling hF.weight hF.mul_span hF.mul_lattice h₀ h₁
  exact h₂

include hF in
/-- Two indices of pairs are bounded together. -/
theorem finite_max (j : ℕ) : {x : P × P | max (ν x.1) (ν x.2) ≤ j}.Finite :=
  ((hF.finite j).prod (hF.finite j)).subset fun x (hx : max (ν x.1) (ν x.2) ≤ j) ↦
    ⟨(max_le_iff.1 hx).1, (max_le_iff.1 hx).2⟩

include hF in
/-- The weights of the terms of the crossing pushed down have finite fibres. -/
theorem finite_fibre_over (J : Fin 2 → ι) (g : I →₀ ℤ) :
    {x : P × P | α x.1 + (wt (J 1) + α x.2) = g}.Finite :=
  (hF.finite_weight (g - wt (J 1))).subset fun x (hx : _ = g) ↦ by
    simp only [Set.mem_ofPred_eq, ← hx]
    abel

include hF in
/-- The weights of the terms of the crossing pushed up have finite fibres. -/
theorem finite_fibre_under (J : Fin 2 → ι) (g : I →₀ ℤ) :
    {x : P × P | -α x.1 + (wt (J 1) - α x.2) = g}.Finite :=
  (hF.finite_weight (wt (J 1) - g)).subset fun x (hx : _ = g) ↦ by
    simp only [Set.mem_ofPred_eq, ← hx]
    abel

omit [DecidableEq I] in
/-- The Cartan element of a tensor over two legs with the same `K`. -/
theorem legTensor_two_const (τ : I →₀ ℤ) :
    legTensor D.a d 2 (fun _ ↦ rootLeg D.a d 0 (K D.a d τ)) =
      rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d τ)) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d τ)) := by
  simp [legTensor_apply, List.ofFn_succ]

omit [DecidableEq I] in
/-- The exchanged legs of the same `K`. -/
theorem rootPlace_swap_K (τ : I →₀ ℤ) :
    rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
        (legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d τ)) =
      legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d τ) := by
  rw [legTensor_two_const, map_mul, rootPlace_swap_zero, rootPlace_swap_one]
  exact (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq

include hF he in
/-- The generator pushed down takes the completed braided core into itself. -/
theorem swap_conj_mem_mixedCompletion {p q : Fin n} (hq : (q : ℕ) = p + 1)
    {κ : Type*} {m : κ → FormalQuantumGroup D.a d} {Q : Type*}
    {β' : (Fin 2 → κ) → Q → I →₀ ℤ} (hβ' : ∀ M g, {x | β' M x = g}.Finite)
    (hexpU : ∀ M : Fin 2 → κ, ∃ t : Q → RootPower D.a d 2,
      HasAdicSum (PowerSeries.X : PowerSeries ℂ) t
          (crossingOver h (braidedBasis m (0 : κ → I →₀ ℤ) M)) ∧
        ∀ x, IsLegWeight D d (0 : Fin 2) (β' M x) (t x) ∧
          t x ∈ parameterSpan (braidedBasis m (0 : κ → I →₀ ℤ) (n := 2)))
    {x : RootPower D.a d n} (hx : x ∈ mixedCompletion (braidedCore e wt s n)
      (parameterSpan (braidedBasis m (0 : κ → I →₀ ℤ) (n := n))).toAddSubgroup) :
    rootPlace D.a d (Equiv.swap p q).toEmbedding ((legBead h p q : RootPower D.a d n) * x *
      (↑(legBead h p q)⁻¹ : RootPower D.a d n)) ∈
      mixedCompletion (braidedCore e wt s n)
        (parameterSpan (braidedBasis m (0 : κ → I →₀ ℤ) (n := n))).toAddSubgroup := by
  have hpq : p ≠ q := fun e ↦ by rw [e] at hq; omega
  rw [mul_assoc]
  refine map_mem_mixedCompletion_of_pair h.isFiniteType hF.scale_mem he hpq hq
    ((rootPlace D.a d (Equiv.swap p q).toEmbedding).toLinearMap ∘ₗ
      LinearMap.mulLeft (PowerSeries ℂ) (legBead h p q : RootPower D.a d n) ∘ₗ
        LinearMap.mulRight (PowerSeries ℂ) (↑(legBead h p q)⁻¹ : RootPower D.a d n))
    (crossingOver h) (fun u z hu hv ↦ ?_) (fun z τ ↦ ?_) hF.finite_max
      (fun J g ↦ hF.finite_fibre_over J g)
    hF.hasWeightExpansion_over hβ' hexpU hx
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, crossingOver,
      coe_legBead_of_ne h hpq, coe_legBead_inv_of_ne h hpq]
    rw [← mul_assoc _ (legTensor D.a d n u * _), ← mul_assoc _ (legTensor D.a d n u),
      ← (commute_legTensor_rootPlace_pairLeg hpq hu hv _).eq]
    simp only [map_mul, rootPlace_swap_legTensor hu hv, rootPlace_swap_pairLeg, mul_assoc]
  · simp only [crossingOver, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    conv_lhs => rw [mul_assoc z, legTensor_two_const,
      ← (Commute.units_inv_left (hF.commute_rMatrix τ)).eq, ← legTensor_two_const, ← mul_assoc,
      ← mul_assoc, map_mul, rootPlace_swap_K]
    simp only [mul_assoc]

include hF he in
/-- The generator pushed up takes the completed braided core into itself. -/
theorem conj_swap_mem_mixedCompletion {p q : Fin n} (hq : (q : ℕ) = p + 1)
    {κ : Type*} {m : κ → FormalQuantumGroup D.a d} {Q : Type*}
    {β' : (Fin 2 → κ) → Q → I →₀ ℤ} (hβ' : ∀ M g, {x | β' M x = g}.Finite)
    (hexpU : ∀ M : Fin 2 → κ, ∃ t : Q → RootPower D.a d 2,
      HasAdicSum (PowerSeries.X : PowerSeries ℂ) t
          (crossingUnder h (braidedBasis m (0 : κ → I →₀ ℤ) M)) ∧
        ∀ x, IsLegWeight D d (0 : Fin 2) (β' M x) (t x) ∧
          t x ∈ parameterSpan (braidedBasis m (0 : κ → I →₀ ℤ) (n := 2)))
    {x : RootPower D.a d n} (hx : x ∈ mixedCompletion (braidedCore e wt s n)
      (parameterSpan (braidedBasis m (0 : κ → I →₀ ℤ) (n := n))).toAddSubgroup) :
    (↑(legBead h p q)⁻¹ : RootPower D.a d n) * rootPlace D.a d (Equiv.swap p q).toEmbedding x *
      (legBead h p q : RootPower D.a d n) ∈
      mixedCompletion (braidedCore e wt s n)
        (parameterSpan (braidedBasis m (0 : κ → I →₀ ℤ) (n := n))).toAddSubgroup := by
  have hpq : p ≠ q := fun e ↦ by rw [e] at hq; omega
  rw [mul_assoc]
  refine map_mem_mixedCompletion_of_pair h.isFiniteType hF.scale_mem he hpq hq
    (LinearMap.mulLeft (PowerSeries ℂ) (↑(legBead h p q)⁻¹ : RootPower D.a d n) ∘ₗ
        LinearMap.mulRight (PowerSeries ℂ) (legBead h p q : RootPower D.a d n) ∘ₗ
      (rootPlace D.a d (Equiv.swap p q).toEmbedding).toLinearMap)
    (crossingUnder h) (fun u z hu hv ↦ ?_) (fun z τ ↦ ?_) hF.finite_max
      (fun J g ↦ hF.finite_fibre_under J g)
    hF.hasWeightExpansion_under hβ' hexpU hx
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, crossingUnder, coe_legBead_of_ne h hpq,
      coe_legBead_inv_of_ne h hpq, map_mul (rootPlace D.a d (Equiv.swap p q).toEmbedding),
      rootPlace_swap_legTensor hu hv, rootPlace_swap_pairLeg]
    rw [← mul_assoc _ (legTensor D.a d n u * _), ← mul_assoc _ (legTensor D.a d n u),
      ← (commute_legTensor_rootPlace_pairLeg hpq hu hv _).eq]
    simp only [map_mul, mul_assoc]
  · simp only [crossingUnder, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_mul (rootPlace D.a d (pairLeg _)),
      rootPlace_swap_K]
    rw [mul_assoc _ (legTensor D.a d 2 _) (rootRMatrix h : RootPower D.a d 2), legTensor_two_const,
      ← (hF.commute_rMatrix τ).eq]
    simp only [mul_assoc]

end IsCrossingFamily

end Canon.FormalQuantumGroup

end
