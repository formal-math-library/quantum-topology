/-
A change of representatives with the change of the propagator that goes with it.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Pairs
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PairSum
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ZeroDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage

/-!
# The velocity of a change of representatives is exact

For closed representatives `χ`, moving each target by `dβ t` and the propagator by the form `-μ`,
`μ` the products of the `β t` with the dual representatives, moves the state by
`(ħ² Δ + Ω) ξ / ((-1)^d i ħ)`, with `ξ` the primitive of `GaugeChange.LeafShift.Master`.

## Main results

* `QuantisationTheory.BVBFV.derivation_eq_zero_of_zero_images`
* `QuantisationTheory.BVBFV.coeff_master_leafPrimitive_eq_variation`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section General

variable {A : GradedSpace.{0}} {R : Type*} [CommRing R] {s : ℤ}

/-- A function vanishes on lists with a zero vector. -/
def VanishesAtZero (f : List A.Point → R) : Prop :=
  ∀ l, (∃ x ∈ l, x.2 = 0) → f l = 0

/-- Formal functionals vanish on lists with a zero vector. -/
theorem vanishesAtZero_of_mem [Algebra ℝ R] {f : List A.Point → R}
    (hf : f ∈ formalFunctionals A R) : VanishesAtZero f := by
  rintro l ⟨⟨i, v⟩, hx, hv⟩
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
  have h := hf.2.1 pre post i (0 : ℝ) 0
  rw [zero_smul] at h
  simp only at hv
  rw [hv]
  simpa using h

/-- A derivation keeps this property. -/
theorem VanishesAtZero.derivation {f : List A.Point → R} (hf : VanishesAtZero f)
    (L : GradedMap A A s) : VanishesAtZero (BVBFV.derivation L f) := by
  intro l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rintro ⟨z, hz, hv⟩
    rw [derivation_cons]
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [List.sum_eq_zero fun t ht => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
          obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
          exact hf _ ⟨_, List.mem_cons_self, by rw [hv, map_zero]⟩, zero_add]
      have h : insertion z f = (0 : R) • f :=
        funext fun m => (hf _ ⟨z, List.mem_cons_self, hv⟩).trans (zero_mul _).symm
      rw [h, derivation_smul]
      simp
    · rw [ih (f := insertion x f)
        (fun m ⟨y, hy, hy0⟩ => hf _ ⟨y, List.mem_cons_of_mem _ hy, hy0⟩)
          ⟨z, hz, hv⟩, mul_zero, add_zero]
      exact List.sum_eq_zero fun t ht => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 ht
        exact hf _ ⟨z, List.mem_cons_of_mem _ hz, hv⟩

/-- A field whose images on a list are zero vectors kills functions vanishing there. -/
theorem derivation_eq_zero_of_zero_images {f : List A.Point → R} (hf : VanishesAtZero f)
    (L : GradedMap A A s) (l : List A.Point) (hl : ∀ x ∈ l, ∀ y ∈ L.apply x, y.2 = 0) :
    BVBFV.derivation L f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [derivation_cons, ih (f := insertion x f)
      (fun m ⟨y, hy, hy0⟩ => hf _ ⟨y, List.mem_cons_of_mem _ hy, hy0⟩)
      fun z hz => hl z (List.mem_cons_of_mem _ hz), mul_zero, add_zero]
    exact List.sum_eq_zero fun t ht => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      exact hf _ ⟨y, List.mem_cons_self, hl x List.mem_cons_self y hy⟩

end General

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}

variable {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (target : T → W.Res)
  (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)
  [Fintype ι] [DecidableEq ι] (hn : n ≠ 0) {V : Interaction n P.M ι}
  (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)

include hn hcme hV hhidden hβ hβ0

open Classical in
/-- **The velocity of a change of representatives is exact.** -/
theorem coeff_master_leafPrimitive_eq_variation (hW : ∀ r r', W.differential r r' = 0)
    {μ : (q : P.M × P.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) q [⋀^Fin n]→L[ℝ] ℝ}
    (hμ : ∀ q : P.M × P.M,
      ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        μ q u = ∑ t, (leafPairSign n p inA t : ℝ) *
          (-1) ^ ((withTests W inA hp β).deg (leafPairLeft W target t) + 1) *
            crossValue ((withTests W inA hp β).chi (leafPairLeft W target t) q.1)
              ((withTests W inA hp β).chiDual (leafPairRight W target t) q.2) u)
    (K : ℕ) (l : List (W.gaugeData.variables ι).Point) :
    let m := l.map (includeResidual W inA hp β)
    PowerSeries.coeff K (masterOperator V W.gaugeData P.boundaryOrientation
        (leafPrimitive W (β := β) (hp := hp) target htarget V) l) =
      hbarMonomial ((-1) ^ (n + 1) * Complex.I) 1 *
        (PowerSeries.coeff K (derivation
            (composeField (primitiveField W (β := β) (hp := hp) target htarget ι)
              (testsDifferential W inA hp β ι))
            (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation) m) -
          (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
            ∑ Γ ∈ Finset.univ.filter (IsGraph V (withTests W inA hp β) τ m),
              hbarMonomial (graphConstant Γ *
                ∑ i ∈ edgeSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
                  (edgeFormTerm μ Γ i)) (graphExponent Γ)) := by
  intro m
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  have hψ := feynmanState_mem_formalFunctionals (V := V) hG.deg_le (hG.feynmanStateConverges V)
  have hzero := vanishesAtZero_of_mem hψ
  set L := primitiveField W (β := β) (hp := hp) target htarget ι
  set D := testsDifferential W inA hp β ι
  set ψ := feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation
  have himage : ∀ x ∈ m, ∀ y ∈ D.apply x, y.2 = 0 := by
    intro x hx y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
    have hy' : y ∈ ((residualDifferential W ι).apply x).map (includeResidual W inA hp β) := by
      rw [← apply_testsDifferential_includeResidual (inA := inA) (hp := hp) (β := β) W x]
      exact hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy'
    have h := apply_residualDifferential_eq_zero W hW x z hz
    obtain ⟨⟨_, _, _⟩ | _, _⟩ := z <;> exact h
  have hDL : derivation (composeField D L) ψ m = 0 :=
    derivation_eq_zero_of_zero_images hzero _ m fun x hx y hy => by
      rw [apply_composeField] at hy
      obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
      rw [himage x hx z hz, map_zero]
  have hDξ : derivation (residualDifferential W ι)
      (leafPrimitive W (β := β) (hp := hp) target htarget V) l = 0 :=
    (derivation_testsDifferential_includeResidual W (derivation L ψ) l).symm.trans
      (derivation_eq_zero_of_zero_images (hzero.derivation L) D m himage)
  have h :=
    coeff_master_leafPrimitive W (hp := hp) (β := β) target htarget hn hcme hV hhidden hβ hβ0 K l
  simp only at h
  rw [hDξ, mul_zero, add_zero] at h
  rw [h, hDL, add_zero, laplacianCommutator_primitiveField W target htarget hψ]
  have hr : ∀ t, (withTests W inA hp β).deg (leafPairRight W target t) =
      (withTests W inA hp β).deg (leafPairLeft W target t) + 1 := by
    intro t
    have := htarget t
    have := hp t
    have := W.deg_le (target t)
    cases hb : inA t <;>
      simp [leafPairLeft, leafPairRight, withTests, probeDegree, hb] at * <;> omega
  have hE := coeff_sum_feynmanState_pairList hV hG.deg_le (hG.feynmanStateConverges V) hr hμ K m
  set c₁ : StateRing := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  have hcc : constantCoefficient 1 2 = -(c₁ * c₁) := by
    rw [constantCoefficient_mul, ← neg_one_mul (constantCoefficient _ _),
      show (-1 : StateRing) = constantCoefficient (-1) 0 by
        simp [constantCoefficient, hbarMonomial],
      constantCoefficient_mul]
    congr 1
    rw [mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, Complex.I_mul_I]
    ring
  rw [hcc, map_add, neg_mul, map_neg, mul_assoc, coeff_constantCoefficient_mul,
    coeff_constantCoefficient_mul, mul_sub, sub_eq_add_neg]
  congr 1
  refine congrArg Neg.neg (congrArg (_ * ·) (Eq.trans ?_ hE))
  refine congrArg (fun z => PowerSeries.coeff K (c₁ * z))
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_)
  refine congrArg (· * _) ?_
  simp [constantCoefficient, hbarMonomial]

end QuantisationTheory.BVBFV
