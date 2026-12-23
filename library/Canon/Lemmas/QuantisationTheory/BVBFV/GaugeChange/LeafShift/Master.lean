/-
The differentials of primitives at the leaves as an exact term.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Anticommutator
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PairTests

/-!
# A change of representatives is exact

Let each test form `β t` be a primitive on the side of the residual coordinate `target t`, of
one form degree less, and let the field `primitiveField` replace that coordinate by that of `β t`.
Applied to the state with test coordinates it gives a primitive: `ħ² Δ + Ω` and the differential
of the residual fields take it to the sum of the state with `dβ t` in place of the representative
at a leaf and, times `ħ²`, the second derivatives that pair `β t` with the dual representative.

## Main definitions

* `QuantisationTheory.BVBFV.primitiveField`: the field.
* `QuantisationTheory.BVBFV.leafPrimitive`: the primitive.

## Main results

* `QuantisationTheory.BVBFV.coeff_master_leafPrimitive`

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
  (target : T → W.Res)
  (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)

open Classical in
/-- The field replacing the coordinate of `target t` on the side of `β t` by that of `β t`, with
the sign that the differential of test coordinates takes away. -/
def primitiveField (ι : Type) :
    GradedMap ((withTests W inA hp β).variables ι) ((withTests W inA hp β).variables ι) 1 where
  components
    | Sum.inl (b, j, Sum.inl r) =>
        ((Finset.univ.filter fun t => target t = r ∧ b = !inA t).toList).map fun t =>
          ⟨Sum.inl (b, j, Sum.inr (t, false)),
            show ℝ →ₗ[ℝ] ℝ from (((((withTests W inA hp β).variables ι).degree
              (Sum.inl (b, j, Sum.inr (t, false)))).negOnePow : ℤ) : ℝ) • LinearMap.id⟩
    | _ => []
  degree_eq i e he := by
    rcases i with ⟨b, j, r | te⟩ | i
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 (Finset.mem_toList.1 ht)).2
      have h := htarget t
      have := hp t
      have := W.deg_le (target t)
      show (if (!inA t) = true then 1 - (probeDegree n p inA (t, false) : ℤ)
          else (probeDegree n p inA (t, false) : ℤ) - 2) =
        (if (!inA t) = true then 1 - (W.deg (target t) : ℤ) else (W.deg (target t) : ℤ) - 2) + 1
      cases hb : inA t <;> simp [probeDegree, hb] at h ⊢ <;> omega
    · exact absurd he List.not_mem_nil
    · exact absurd he List.not_mem_nil

/-- It moves residual coordinates only. -/
theorem movesResidual_primitiveField (ι : Type) :
    MovesResidual (primitiveField W (β := β) (hp := hp) target htarget ι) := by
  refine ⟨fun x y hy => ?_, fun x hx => ?_⟩ <;> obtain ⟨⟨b, j, r | te⟩ | c, v⟩ := x
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
    rfl
  · exact absurd hy List.not_mem_nil
  · exact absurd hy List.not_mem_nil
  · exact absurd rfl hx
  · exact absurd rfl hx
  · rfl

variable {ι : Type}

/-- **The primitive**: the field applied to the state with test coordinates. -/
def leafPrimitive (V : Interaction n P.M ι) (l : List (W.gaugeData.variables ι).Point) :
    StateRing :=
  derivation (primitiveField W (β := β) (hp := hp) target htarget ι)
    (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation)
    (l.map (includeResidual W inA hp β))

variable [Fintype ι]

/-- The Laplacian does not see test coordinates under the field, on functions that vanish on the
coordinates of vanishing forms. -/
theorem residualLaplacian_derivation_includeResidual
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hdead : ∀ (i : ι) (te : T × Bool) (m : List ((withTests W inA hp β).variables ι).Point),
      (∃ x ∈ m, x.1 = Sum.inl (inA te.1, i, Sum.inr te)) → f m = 0)
    (l : List (W.gaugeData.variables ι).Point) :
    residualLaplacian (withTests W inA hp β)
        (derivation (primitiveField W (β := β) (hp := hp) target htarget ι) f)
        (l.map (includeResidual W inA hp β)) =
      residualLaplacian W.gaugeData (fun m =>
        derivation (primitiveField W (β := β) (hp := hp) target htarget ι) f
          (m.map (includeResidual W inA hp β))) l := by
  set L := primitiveField W (β := β) (hp := hp) target htarget ι
  simp only [residualLaplacian]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_sum_type _).trans ?_
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (T × Bool))) fun te _ => ?_, add_zero]
  · refine Finset.sum_congr rfl fun r _ => congrArg (_ * ·) ?_
    rfl
  · refine mul_eq_zero_of_right _ ?_
    have hnil : ∀ b, L.apply (residualPoint (withTests W inA hp β) b i (Sum.inr te)) = [] :=
      fun b => rfl
    rw [derivation_cons, derivation_cons, hnil, hnil]
    simp only [List.map_nil, List.sum_nil, zero_add]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    rw [show insertion (residualPoint (withTests W inA hp β) true i (Sum.inr te))
        (insertion (residualPoint (withTests W inA hp β) false i (Sum.inr te)) f) =
      (0 : List ((withTests W inA hp β).variables ι).Point → StateRing) from funext fun m =>
        hdead i te (residualPoint (withTests W inA hp β) false i (Sum.inr te) ::
          residualPoint (withTests W inA hp β) true i (Sum.inr te) :: m) (by
          cases h : inA te.1
          · exact ⟨_, List.mem_cons_self, rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩),
      derivation_zero_functional]
    rfl

open Classical in
/-- **The primitive field on a solution of the master equation with test coordinates.** -/
theorem coeff_master_derivation_primitiveField (hn : n ≠ 0) (V : Interaction n P.M ι)
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing)
    (hdead : ∀ (i : ι) (te : T × Bool) (m : List ((withTests W inA hp β).variables ι).Point),
      (∃ x ∈ m, x.1 = Sum.inl (inA te.1, i, Sum.inr te)) → f m = 0)
    (hmaster : ∀ (i : ℕ) k,
      PowerSeries.coeff i (masterOperator V (withTests W inA hp β) P.boundaryOrientation f k +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (testsDifferential W inA hp β ι) f k) = 0)
    (K : ℕ) (l : List (W.gaugeData.variables ι).Point) :
    let L := primitiveField W (β := β) (hp := hp) target htarget ι
    let D := testsDifferential W inA hp β ι
    let ξ := fun k => derivation L f (k.map (includeResidual W inA hp β))
    let m := l.map (includeResidual W inA hp β)
    let c₁ := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
    PowerSeries.coeff K (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
        c₁ * derivation (residualDifferential W ι) ξ l) =
      PowerSeries.coeff K (c₁ * (derivation (composeField L D) f m +
          derivation (composeField D L) f m) +
        constantCoefficient 1 2 * laplacianCommutator L f m) := by
  intro L D ξ m c₁
  set oN := P.boundaryOrientation
  set a : StateRing := constantCoefficient 1 2
  have hA : IsClopen (withTests W inA hp β).aPart := P.isClopen_aPart
  set Ω := truncatedOperator (withTests W inA hp β) V hA oN K
  have hΩ : ∀ g k, AgreeUpTo K (boundaryOperator V (withTests W inA hp β) oN g k) (Ω g k) :=
    agreeUpTo_boundaryOperator (withTests W inA hp β) hA V hn oN K
  have hΩψ : ∀ k, AgreeUpTo K (Ω f k) (((-a) • residualLaplacian (withTests W inA hp β) f +
      (-c₁) • derivation D f) k) :=
    fun k i hi => by
      have h := hmaster i k
      simp only [masterOperator, Pi.add_apply, map_add] at h
      rw [← hΩ f k i hi]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, map_add, map_neg]
      linear_combination h
  have hLΩ := AgreeUpTo.derivation L hΩψ m
  have hanti : derivation D (derivation L f) m + derivation L (derivation D f) m =
      derivation (composeField D L) f m + derivation (composeField L D) f m := by
    simpa using congrFun (derivation_anticommutator odd_one odd_neg_one L D f) m
  have hW : PowerSeries.coeff K (boundaryOperator V W.gaugeData oN ξ l) =
      PowerSeries.coeff K (Ω (derivation L f) m) := by
    exact (agreeUpTo_boundaryOperator W.gaugeData hA V hn oN K _ l K le_rfl).trans
      (congrArg _ (truncatedOperator_includeResidual W V hA K (derivation L f) l).symm)
  have hD : derivation (residualDifferential W ι) ξ l = derivation D (derivation L f) m :=
    (derivation_testsDifferential_includeResidual W (derivation L f) l).symm
  have h₃ : derivation L ((-a) • residualLaplacian (withTests W inA hp β) f +
      (-c₁) • derivation D f) m =
      -a * derivation L (residualLaplacian (withTests W inA hp β) f) m -
        c₁ * derivation L (derivation D f) m := by
    rw [derivation_add, derivation_smul, derivation_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hΔ := residualLaplacian_derivation_includeResidual W (hp := hp) (β := β) target htarget
    hdead l
  simp only [masterOperator, Pi.add_apply, map_add]
  rw [hW, show Ω (derivation L f) m = -derivation L (Ω f) m from
      truncatedOperator_odd_derivation V hA oN K hn odd_one hf L
        (movesResidual_primitiveField W target htarget ι) m, map_neg, hLΩ K le_rfl, h₃, ← hΔ,
    hD,
    ← residualLaplacian_odd_derivation odd_one L f m, ← map_neg, ← map_add, ← map_add,
    ← map_add]
  refine congrArg _ ?_
  linear_combination c₁ * hanti

variable [DecidableEq ι] (hn : n ≠ 0) {V : Interaction n P.M ι}
  (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)

include hn hcme hV hhidden hβ hβ0

/-- **Changes of representatives are exact**: the leaves with `dβ t`, from the two composites of
the field with the differential, and the pairs of `β t` with dual representatives. -/
theorem coeff_master_leafPrimitive (K : ℕ) (l : List (W.gaugeData.variables ι).Point) :
    let L := primitiveField W (β := β) (hp := hp) target htarget ι
    let D := testsDifferential W inA hp β ι
    let ψ := feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation
    let m := l.map (includeResidual W inA hp β)
    let c₁ := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
    PowerSeries.coeff K (masterOperator V W.gaugeData P.boundaryOrientation
          (leafPrimitive W (β := β) (hp := hp) target htarget V) l +
        c₁ * derivation (residualDifferential W ι)
          (leafPrimitive W (β := β) (hp := hp) target htarget V) l) =
      PowerSeries.coeff K (c₁ * (derivation (composeField L D) ψ m +
          derivation (composeField D L) ψ m) +
        constantCoefficient 1 2 * laplacianCommutator L ψ m) :=
  coeff_master_derivation_primitiveField W target htarget hn V
    (feynmanState_mem_formalFunctionals
      (isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ).deg_le
      ((isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ).feynmanStateConverges V))
    (fun _ _ _ hm => feynmanState_withTests_dead W V hm)
    (fun i k => coeff_master_withTests_add_derivation_eq_zero W hcme hV hhidden hβ hβ0 i k) K l

end QuantisationTheory.BVBFV
