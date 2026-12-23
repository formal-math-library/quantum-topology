/-
Contracting pairs of residual coordinates is shifting the propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PairSum
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Segment
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# Contracting pairs of coordinates shifts the propagator

For gauge data with arbitrary forms, let a form be the combination of the products of pairs of
representatives.  If the integrals of the state converge, they converge along the segment of
propagators to the sum, by induction on the number of edges, and are polynomial in the parameter
there, so the state at the sum is the exponential of the contraction of the pairs of coordinates
applied to the state, order by order.

As the integrand of a graph is polynomial in the parameter, it is the combination with Lagrange's
polynomials of its values at finitely many parameters, so only convergence is needed to
differentiate under the integral.

## Main definitions

* `QuantisationTheory.BVBFV.pairContraction`: one contraction.

## Main results

* `QuantisationTheory.BVBFV.hasDerivAt_configurationIntegral_of_converges`
* `QuantisationTheory.BVBFV.feynmanStateConverges_withForms_add`
* `QuantisationTheory.BVBFV.eventually_coeff_feynmanState_withForms_add`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The derivative of a product of factors affine in a parameter. -/
theorem hasDerivAt_wedgeValue_affine {W J : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (q : J → ℕ) (a b : ∀ j, W [⋀^Fin (q j)]→L[ℝ] ℝ) :
    ∀ (L : List J) (pre : List (HomForm W)) {N : ℕ} (w : Fin N → W) (t : ℝ),
      HasDerivAt (fun t : ℝ => wedgeValue (pre ++ L.map fun j => ⟨q j, a j + t • b j⟩) w)
        (∑ i : Fin L.length, wedgeValue (pre ++ (L.map fun j => ⟨q j, a j + t • b j⟩).set i
          ⟨q (L.get i), b (L.get i)⟩) w) t
  | [], pre, N, w, t => by simpa using hasDerivAt_const t (wedgeValue pre w)
  | j :: L, pre, N, w, t => by
    have ha := hasDerivAt_wedgeValue_affine q a b L (pre ++ [⟨q j, a j⟩]) w t
    have hb := hasDerivAt_wedgeValue_affine q a b L (pre ++ [⟨q j, b j⟩]) w t
    simp only [List.append_assoc, List.singleton_append] at ha hb
    refine ((ha.add ((hasDerivAt_id' t).mul hb)).congr_of_eventuallyEq
      (.of_forall fun s => ?_)).congr_deriv ?_
    · simp [wedgeValue_add, wedgeValue_smul]
    · rw [Finset.mul_sum]
      refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
      simp [wedgeValue_add, wedgeValue_smul, Finset.sum_add_distrib]
      exact add_left_comm _ _ _

/-- A constant factor is affine with velocity zero. -/
theorem sigma_eq_add_smul_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {q : ℕ}
    (a : W [⋀^Fin q]→L[ℝ] ℝ) (t : ℝ) :
    (⟨q, a⟩ : HomForm W) = ⟨q, a + t • (0 : W [⋀^Fin q]→L[ℝ] ℝ)⟩ := by
  rw [smul_zero, add_zero]

/-- Such a product is a polynomial in the parameter, of degree at most the number of factors. -/
theorem exists_polynomial_wedgeValue_affine {W J : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (q : J → ℕ) (a b : ∀ j, W [⋀^Fin (q j)]→L[ℝ] ℝ) :
    ∀ (L : List J) (pre : List (HomForm W)) {N : ℕ} (w : Fin N → W),
      ∃ p : Polynomial ℝ, p.natDegree ≤ L.length ∧
        ∀ t : ℝ, wedgeValue (pre ++ L.map fun j => ⟨q j, a j + t • b j⟩) w = p.eval t
  | [], pre, N, w => ⟨Polynomial.C (wedgeValue pre w), by simp, fun t => by simp⟩
  | j :: L, pre, N, w => by
    obtain ⟨p₁, hp₁, e₁⟩ := exists_polynomial_wedgeValue_affine q a b L (pre ++ [⟨q j, a j⟩]) w
    obtain ⟨p₂, hp₂, e₂⟩ := exists_polynomial_wedgeValue_affine q a b L (pre ++ [⟨q j, b j⟩]) w
    refine ⟨p₁ + Polynomial.X * p₂, ?_, fun t => ?_⟩
    · refine Polynomial.natDegree_add_le_of_degree_le (hp₁.trans (Nat.le_succ _))
        (Polynomial.natDegree_mul_le.trans ?_)
      simp only [Polynomial.natDegree_X, List.length_cons]
      omega
    · simp only [List.append_assoc, List.singleton_append] at e₁ e₂
      simp [wedgeValue_add, wedgeValue_smul, ← e₁, ← e₂]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} [Fintype ι] {V : Interaction n M ι} {G : GaugeData n M N}
  {S : Type} [Fintype S] (c : S → ℝ) (r r' : S → G.Res)

/-- One contraction of the pairs of coordinates. -/
def pairContraction (X : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) : StateRing :=
  constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
    ∑ j, ∑ s, constantCoefficient (c s) 0 * X (pairList l j (r s) (r' s))

/-- The values of a polynomial from the one at zero and finitely many velocities. -/
theorem exists_eval_eq_add_sum_derivative (E : ℕ) (t : ℝ) :
    ∃ d : Fin (E + 1) → ℝ, ∀ p : Polynomial ℝ, p.natDegree ≤ E →
      p.eval t = p.eval 0 + ∑ i, d i * p.derivative.eval ((i : ℕ) : ℝ) := by
  let v : Fin (E + 1) → ℝ := fun i => (i : ℕ)
  refine ⟨fun i => ∫ s in (0 : ℝ)..t, (Lagrange.basis Finset.univ v i).eval s, fun p hp => ?_⟩
  have hinterp : ∀ s : ℝ, p.derivative.eval s =
      ∑ i, p.derivative.eval (v i) * (Lagrange.basis Finset.univ v i).eval s := fun s => by
    have h := congrArg (Polynomial.eval s) (Lagrange.eq_interpolate
      (fun i _ j _ h => Fin.ext (Nat.cast_injective h) :
        Set.InjOn v (Finset.univ : Finset (Fin (E + 1))))
      (lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.1
        ((p.natDegree_derivative_le.trans (Nat.sub_le _ _)).trans hp))
        (by rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self _)))
    simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
    (fun s _ => p.hasDerivAt s) (p.derivative.continuous.intervalIntegrable _ _)
  rw [funext hinterp, intervalIntegral.integral_finsetSum fun i _ =>
    ((Lagrange.basis Finset.univ v i).continuous.const_mul _).intervalIntegrable _ _] at h
  simp only [mul_comm (p.derivative.eval _), intervalIntegral.integral_mul_const, v] at h ⊢
  linarith

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The coefficients of one contraction. -/
theorem seriesCoefficient_pairContraction (X : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) (K : ℕ) (e : ℤ) :
    seriesCoefficient K e (pairContraction c r r' X l) = ((-1) ^ (n + 1) * Complex.I) *
      ∑ j, ∑ s, (c s : ℂ) * seriesCoefficient K (e - 1) (X (pairList l j (r s) (r' s))) := by
  have hlin := isLinearMap_seriesCoefficient K (e - 1)
  rw [pairContraction, seriesCoefficient_constantCoefficient_mul]
  refine congrArg _ ?_
  simp only [← hlin.mk'_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  rw [IsLinearMap.mk'_apply, seriesCoefficient_constantCoefficient_mul, sub_zero]
  rfl

section Segment

variable {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {μ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)

omit [Fintype ι] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Along the segment a factor of a graph is affine, its velocity the form on an edge and zero
elsewhere. -/
theorem exists_slotHom_withForms_affine (hΓ : IsGraph V G τ l Γ) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) (s : GraphSlot V G τ l) :
    ∃ b : ConfigurationVector n k (boundaryCount G l) [⋀^Fin (slotDegree Γ s)]→L[ℝ] ℝ,
      (∀ t : ℝ, slotHom (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) Γ x y s =
        ⟨slotDegree Γ s, slotFormAt Γ x y s + t • b⟩) ∧
      ((∀ g g', s = Sum.inr g → Γ g ≠ Sum.inl g') → b = 0) ∧
      ∀ g g', s = Sum.inr g → Γ g = Sum.inl g' →
        slotHom (G := G.withForms μ G.chi G.chiDual) Γ x y s = ⟨slotDegree Γ s, b⟩ := by
  rcases s with (v | b) | g
  · exact ⟨0, fun t => Eq.trans (Sigma.ext rfl HEq.rfl) (sigma_eq_add_smul_zero _ t),
      fun _ => rfl, fun g g' e => nomatch e⟩
  · refine ⟨0, fun t => ?_, fun _ => rfl, fun g g' e => nomatch e⟩
    refine Eq.trans ?_ (sigma_eq_add_smul_zero _ t)
    refine (slotHom_boundary (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) Γ x y b).trans
      (Eq.trans ?_ (slotHom_boundary Γ x y b).symm)
    refine congrArg (fun A : HomForm (EuclideanSpace ℝ (Fin n)) =>
      A.comp (boundaryProjection n b)) ?_
    show boundaryForm (G := G.withForms (G.eta + t • μ) G.chi G.chiDual)
      ((boundaryPositions G l).get b) (y b) = boundaryForm ((boundaryPositions G l).get b) (y b)
    unfold boundaryForm
    rcases hla : l.get ((boundaryPositions G l).get b) with ⟨c | c, v⟩ <;> rfl
  suffices key : ∀ z : HalfEdge V G τ l ⊕ Fin l.length,
      (∀ p, z = Sum.inr p → CompositeIndex.block? (l.get p).1 = none) →
      ∃ b : ConfigurationVector n k (boundaryCount G l) [⋀^Fin (insertionDegree z)]→L[ℝ] ℝ,
        (∀ t : ℝ, (⟨insertionDegree (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) z,
            insertionFormAt (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) x y g z⟩ :
            HomForm (ConfigurationVector n k (boundaryCount G l))) =
          ⟨insertionDegree z, insertionFormAt x y g z + t • b⟩) ∧
        ((∀ g', z ≠ Sum.inl g') → b = 0) ∧
        ∀ g', z = Sum.inl g' →
          (⟨insertionDegree (G := G.withForms μ G.chi G.chiDual) z,
            insertionFormAt (G := G.withForms μ G.chi G.chiDual) x y g z⟩ :
            HomForm (ConfigurationVector n k (boundaryCount G l))) = ⟨insertionDegree z, b⟩ by
    obtain ⟨b, h₁, h₂, h₃⟩ := key (Γ g) fun p hp => block_eq_none_of_isGraph hΓ g p hp
    exact ⟨b, h₁, fun h => h₂ fun g' => h g g' rfl,
      fun g₀ g' e e' => h₃ g' (by cases e; exact e')⟩
  rintro (g' | p) hz
  · refine ⟨insertionFormAt (G := G.withForms μ G.chi G.chiDual) x y g (Sum.inl g'),
      fun t => Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun u => ?_)),
      fun h => absurd rfl (h g'), fun _ _ => rfl⟩
    rcases g with q | q <;> rcases g' with q' | q' <;> rfl
  · refine ⟨0, fun t => ?_, fun _ => rfl, fun g' e => nomatch e⟩
    refine Eq.trans ?_ (sigma_eq_add_smul_zero _ t)
    have hb := hz p rfl
    have hleaf : ∀ G' : GaugeData n M N, ∀ (l' : List (G'.variables ι).Point) (a : Fin l'.length),
        CompositeIndex.block? (l'.get a).1 = none →
        ∀ (g' : HalfEdge V G' τ l') (y' : Fin (boundaryCount G' l') → N),
        (⟨insertionDegree (Sum.inr a : HalfEdge V G' τ l' ⊕ Fin l'.length),
          insertionFormAt x y' g' (Sum.inr a)⟩ :
            HomForm (ConfigurationVector n k (boundaryCount G' l'))) =
          (residualForm a (g'.point x y')).comp (g'.pointDeriv y') := fun G' l' a ha g' y' => by
      refine Eq.trans ?_ (mk_castDegree_comp _ (residualForm_degree ha (g'.point x y')) _)
      simp only [insertionFormAt, residualFieldForm, dif_pos ha]
      rfl
    refine (hleaf (G.withForms (G.eta + t • μ) G.chi G.chiDual) l p hb g y).trans
      (Eq.trans ?_ (hleaf G l p hb g y).symm)
    refine congrArg₂ HomForm.comp ?_ ?_
    · rw [show HalfEdge.point (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) x y g =
        g.point x y by rcases g with q | q <;> rfl]
      unfold residualForm
      rcases hla : l.get p with ⟨⟨_ | _, i, r⟩ | c, v⟩ <;> rfl
    · rcases g with q | q <;> rfl

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {Γ}

omit [Fintype ι] [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N]
  [CompactSpace N] in
/-- Along the segment the integrand of a graph is polynomial, of degree at most the number of
factors, and its velocity at the start is the sum of the terms with the form on one edge. -/
theorem exists_polynomial_graphIntegrand (hΓ : IsGraph V G τ l Γ) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) → ConfigurationVector n k (boundaryCount G l)) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ (graphSlots V G τ l Γ).length ∧
      (∀ t : ℝ, graphIntegrand V (G.withForms (G.eta + t • μ) G.chi G.chiDual) τ l Γ x y w =
        (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * ((p.eval t : ℝ) : ℂ)) ∧
      (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * ((p.derivative.eval 0 : ℝ) : ℂ) =
        ∑ i ∈ edgeSlotSet Γ, edgeFormTerm μ Γ i x y w := by
  classical
  choose b hb hb₀ hb₁ using exists_slotHom_withForms_affine (μ := μ) Γ hΓ x y
  obtain ⟨p, hp, he⟩ := exists_polynomial_wedgeValue_affine _ (slotFormAt Γ x y) b
    (graphSlots V G τ l Γ) [] w
  refine ⟨p, hp, fun t => ?_, ?_⟩
  · refine (graphIntegrand_eq_graphSign (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) Γ
      ((isGraph_withForms _ _ _).2 hΓ) x y w).trans
        (congrArg₂ (fun (u : ℤˣ) (z : ℝ) => ((u : ℤ) : ℂ) * (z : ℂ)) (graphSign_withForms _ _ _)
          (Eq.trans ?_ (he t)))
    exact congrArg (fun L : List (HomForm (ConfigurationVector n k (boundaryCount G l))) =>
      wedgeValue L w) ((congrArg
        (List.map (slotHom (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) Γ x y))
          (graphSlots_withForms _ _ _)).trans (List.map_congr_left fun s _ => hb s t))
  -- the velocity of the integrand
  rw [(p.hasDerivAt 0).unique ((hasDerivAt_wedgeValue_affine _ _ b (graphSlots V G τ l Γ) [] w
    0).congr_of_eventuallyEq (.of_forall fun t => (he t).symm)), Complex.ofReal_sum,
    Finset.mul_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm.trans
    (Finset.sum_congr rfl fun i hi => ?_)
  · rw [hb₀ _ fun g g' e e' => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, g', e, e'⟩)]
    rw [wedgeValue_eq_zero_of_mem (q := slotDegree Γ ((graphSlots V G τ l Γ).get i))
      (List.mem_append_right _ (List.mem_set (by simp) _))]
    simp
  · obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
    simp only [edgeFormTerm, hb₁ _ g g' hget hg, List.nil_append, zero_smul, add_zero]
    rfl

omit [Fintype ι] in
/-- **The derivative of the integral of a graph along a segment on which it converges.** -/
theorem hasDerivAt_configurationIntegral_of_converges (hΓ : IsGraph V G τ l Γ)
    (hconv : ∀ t : ℝ, IsConfigurationIntegrable oM oN
      (graphIntegrand V (G.withForms (G.eta + t • μ) G.chi G.chiDual) τ l Γ))
    (hterm : ∀ i ∈ edgeSlotSet Γ, IsConfigurationIntegrable oM oN (edgeFormTerm μ Γ i)) :
    HasDerivAt (fun t : ℝ => configurationIntegral oM oN
        (graphIntegrand V (G.withForms (G.eta + t • μ) G.chi G.chiDual) τ l Γ))
      (∑ i ∈ edgeSlotSet Γ, configurationIntegral oM oN (edgeFormTerm μ Γ i)) 0 := by
  classical
  let F : ℝ → (Fin k → M) → (Fin (boundaryCount G l) → N) →
      (Fin (k * (n + 1) + boundaryCount G l * n) → ConfigurationVector n k (boundaryCount G l)) →
        ℂ := fun t => graphIntegrand V (G.withForms (G.eta + t • μ) G.chi G.chiDual) τ l Γ
  set E := (graphSlots V G τ l Γ).length
  let v : Fin (E + 1) → ℝ := fun i => (i : ℕ)
  let P := fun i => Lagrange.basis (Finset.univ : Finset (Fin (E + 1))) v i
  have hv : Set.InjOn v (Finset.univ : Finset (Fin (E + 1))) :=
    fun i _ j _ h => Fin.ext (Nat.cast_injective h)
  choose p hp hF hvel using exists_polynomial_graphIntegrand (μ := μ) hΓ
  -- the integrand at any time from finitely many
  have hinterp : ∀ t x y w, F t x y w = ∑ i, (((P i).eval t : ℝ) : ℂ) * F (v i) x y w := by
    intro t x y w
    have h := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate hv
      (lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.1 (hp x y w))
        (by rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self _)))
    simp only [F, hF]
    rw [h, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Complex.ofReal_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
    ring
  have hpoly : ∀ (d : Fin (E + 1) → ℂ), configurationIntegral oM oN
      (fun x y w => ∑ i, d i * F (v i) x y w) = ∑ i, d i * configurationIntegral oM oN (F (v i)) :=
    fun d => by
      rw [(configurationIntegral_finsetSum Finset.univ (fun i x y w => d i * F (v i) x y w)
        fun i _ => (hconv (v i)).mul_left (d i)).2]
      exact Finset.sum_congr rfl fun i _ => configurationIntegral_mul_left _ _ _ _
  have hI : (fun t : ℝ => configurationIntegral oM oN (F t)) =
      fun t => ∑ i, (((P i).eval t : ℝ) : ℂ) * configurationIntegral oM oN (F (v i)) :=
    funext fun t => by
    rw [← hpoly]
    exact congrArg _ (funext fun x => funext fun y => funext fun w => hinterp t x y w)
  show HasDerivAt (fun t : ℝ => configurationIntegral oM oN (F t)) _ 0
  rw [hI]
  refine (HasDerivAt.fun_sum fun i _ =>
    ((P i).hasDerivAt 0).ofReal_comp.mul_const _).congr_deriv ?_
  rw [← hpoly, ← (configurationIntegral_finsetSum _ _ hterm).2]
  -- the velocity of the integrand
  refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
  have h₁ : HasDerivAt (fun t => F t x y w)
      (∑ i, (((P i).derivative.eval 0 : ℝ) : ℂ) * F (v i) x y w) 0 :=
    (HasDerivAt.fun_sum fun i _ => ((P i).hasDerivAt 0).ofReal_comp.mul_const _)
      |>.congr_of_eventuallyEq (.of_forall fun t => hinterp t x y w)
  rw [← hvel x y w]
  exact h₁.unique (((p x y w).hasDerivAt 0).ofReal_comp.const_mul _ |>.congr_of_eventuallyEq
    (.of_forall fun t => hF x y w t))

variable [DecidableEq ι] {c r r'}

omit [Fintype ι] [DecidableEq ι] in
/-- The velocity of a graph is integrable if the graphs with one of its edges cut into the pairs
are. -/
theorem isConfigurationIntegrable_velocity (hdeg : ∀ s, G.deg s ≤ n + 1)
    (hr : ∀ s, G.deg (r' s) = G.deg (r s) + 1)
    (hμ : ∀ p : M × M, ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ
        (Fin (n + 1)),
        μ p u = ∑ s, c s * (-1) ^ (G.deg (r s) + 1) *
          crossValue (G.chi (r s) p.1) (G.chiDual (r' s) p.2) u)
    (hΓ : IsGraph V G τ l Γ)
    (hpair : ∀ (j : ι) g g', IsCuttable Γ g g' j → ∀ s, IsConfigurationIntegrable oM oN
      (graphIntegrand V G τ (pairList l j (r s) (r' s)) (pairGraph Γ g g' j (r s) (r' s)))) :
    IsConfigurationIntegrable oM oN
      fun x y w => ∑ i ∈ edgeSlotSet Γ, edgeFormTerm μ Γ i x y w := by
  refine (configurationIntegral_finsetSum (oM := oM) (oN := oN) _ _ fun i hi => ?_).1
  obtain ⟨j, g, g', hget, hc⟩ := exists_edge_data hΓ hi
  rw [← funext fun x => funext fun y => funext fun w =>
    sum_mul_pairTerm hc.forward i hget x y (fun u => hμ _ u) w]
  refine (configurationIntegral_finsetSum (oM := oM) (oN := oN) Finset.univ _
    fun a _ => IsConfigurationIntegrable.mul_left _ ?_).1
  have hint := hpair j g g' hc a
  rw [show graphIntegrand V G τ (pairList l j (r a) (r' a))
      (pairGraph Γ g g' j (r a) (r' a)) = _ from funext fun x => funext fun y => funext fun w =>
    graphIntegrand_pairGraph hΓ hc.forward hc.field_left hdeg (hr a) i hget x y w,
    isConfigurationIntegrable_cast oM oN (boundaryCount_relabel
      (boundaryPositions_pairList (G := G) (l := l) (j := j) (r := r a) (r' := r' a)))] at hint
  exact hint

open Classical in
omit [Fintype ι] [DecidableEq ι] in
/-- **Convergence passes along a shift of the propagator by pairs of representatives**: the
velocity of a graph consists of graphs with an edge fewer. -/
theorem feynmanStateConverges_withForms_add (hdeg : ∀ s, G.deg s ≤ n + 1)
    (hr : ∀ s, G.deg (r' s) = G.deg (r s) + 1)
    (hμ : ∀ p : M × M, ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ
        (Fin (n + 1)),
        μ p u = ∑ s, c s * (-1) ^ (G.deg (r s) + 1) *
          crossValue (G.chi (r s) p.1) (G.chiDual (r' s) p.2) u)
    (hconv : FeynmanStateConverges V G oM oN) (t : ℝ) :
    FeynmanStateConverges V (G.withForms (G.eta + t • μ) G.chi G.chiDual) oM oN := by
  suffices h : ∀ (m k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
      (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length), IsGraph V G τ l Γ →
      edgeCount V G τ l Γ = m → ∀ t : ℝ, IsConfigurationIntegrable oM oN
        (graphIntegrand V (G.withForms (G.eta + t • μ) G.chi G.chiDual) τ l Γ) from
    fun k τ l Γ hΓ => h _ k τ l Γ ((isGraph_withForms _ _ _).1 hΓ) rfl t
  intro m
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro k τ l Γ hΓ hm t
  have hΓs : ∀ s : ℝ, IsGraph V (G.withForms (G.eta + s • μ) G.chi G.chiDual) τ l Γ :=
    fun s => (isGraph_withForms _ _ _).2 hΓ
  choose p hp he hvel₀ using exists_polynomial_graphIntegrand (μ := μ) hΓ
  -- the velocities along the segment are those of the moved data
  have hD : ∀ s : ℝ, IsConfigurationIntegrable oM oN fun x y w =>
      (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * (((p x y w).derivative.eval s : ℝ) : ℂ) := fun s => by
    have h := isConfigurationIntegrable_velocity (G := G.withForms (G.eta + s • μ) G.chi G.chiDual)
      (oM := oM) (oN := oN) hdeg hr hμ (hΓs s) fun j g g' hc a =>
        ih _ (lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_of_eq ((edgeCount_pairGraph_add_one hc (r a) (r' a)).trans hm))) k τ
          (pairList l j (r a) (r' a)) (pairGraph Γ g g' j (r a) (r' a))
          ((isGraph_withForms _ _ _).1 (isGraph_pairGraph
            (G := G.withForms (G.eta + s • μ) G.chi G.chiDual) (r := r a) (r' := r' a) hc)) rfl s
    refine (congrArg (IsConfigurationIntegrable oM oN)
      (funext fun x => funext fun y => funext fun w => ?_)).mp h
    obtain ⟨q, -, hq, hq₀⟩ := exists_polynomial_graphIntegrand
      (G := G.withForms (G.eta + s • μ) G.chi G.chiDual) (μ := μ) (hΓs s) x y w
    refine hq₀.symm.trans (((q.hasDerivAt 0).ofReal_comp.const_mul _).unique ?_)
    refine (((p x y w).hasDerivAt (s + 0)).comp_const_add s 0 |>.ofReal_comp.const_mul
      _).congr_deriv (by rw [add_zero]) |>.congr_of_eventuallyEq (.of_forall fun u => ?_)
    refine (hq u).symm.trans (Eq.trans ?_ (he x y w (s + u)))
    exact congrArg (fun η => graphIntegrand V (G.withForms η G.chi G.chiDual) τ l Γ x y w)
      (by rw [add_assoc, ← add_smul])
  obtain ⟨d, hd⟩ := exists_eval_eq_add_sum_derivative (graphSlots V G τ l Γ).length t
  have hzero : IsConfigurationIntegrable oM oN fun x y w =>
      (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * (((p x y w).eval 0 : ℝ) : ℂ) := by
    refine (congrArg (IsConfigurationIntegrable oM oN)
      (funext fun x => funext fun y => funext fun w => ?_)).mp (hconv k τ l Γ hΓ)
    refine Eq.trans ?_ (he x y w 0)
    exact congrArg (fun η => graphIntegrand V (G.withForms η G.chi G.chiDual) τ l Γ x y w)
      (by rw [zero_smul, add_zero])
  refine (congrArg (IsConfigurationIntegrable oM oN)
    (funext fun x => funext fun y => funext fun w => ?_)).mp
      (configurationIntegral_finsetSum (oM := oM) (oN := oN)
        (Finset.univ : Finset (Option (Fin ((graphSlots V G τ l Γ).length + 1))))
        (fun o x y w => o.elim ((((graphSign Γ : ℤˣ) : ℤ) : ℂ) * (((p x y w).eval 0 : ℝ) : ℂ))
          fun i => (d i : ℂ) * ((((graphSign Γ : ℤˣ) : ℤ) : ℂ) *
            (((p x y w).derivative.eval ((i : ℕ) : ℝ) : ℝ) : ℂ)))
        fun o _ => ?_).1
  · rw [Fintype.sum_option, he x y w t, hd _ (hp x y w)]
    simp only [Option.elim_none, Option.elim_some, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul, mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)
  · rcases o with - | i
    · exact hzero
    · exact (hD _).mul_left _

open Classical in
/-- **The derivative of a coefficient of the state is one contraction.** -/
theorem hasDerivAt_seriesCoefficient_of_converges (hV : V.IsUnimodular)
    (hdeg : ∀ s, G.deg s ≤ n + 1) (hr : ∀ s, G.deg (r' s) = G.deg (r s) + 1)
    (hμ : ∀ p : M × M, ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ
        (Fin (n + 1)),
        μ p u = ∑ s, c s * (-1) ^ (G.deg (r s) + 1) *
          crossValue (G.chi (r s) p.1) (G.chiDual (r' s) p.2) u)
    (hconv : ∀ t : ℝ, FeynmanStateConverges V
      (G.withForms (G.eta + t • μ) G.chi G.chiDual) oM oN)
    (K : ℕ) (e : ℤ) (l : List (G.variables ι).Point) :
    HasDerivAt (fun t : ℝ => seriesCoefficient K e
        (feynmanState V (G.withForms (G.eta + t • μ) G.chi G.chiDual) oM oN l))
      (seriesCoefficient K e (pairContraction c r r' (feynmanState V G oM oN) l)) 0 := by
  have hconv₀ : FeynmanStateConverges V G oM oN := by
    have h := hconv 0
    rw [zero_smul, add_zero] at h
    exact h
  classical
  refine HasDerivAt.congr_deriv ?_ (congrArg (fun f : LaurentPolynomial ℂ => f.coeff e)
    (coeff_sum_feynmanState_pairList hV hdeg hconv₀ hr hμ K l)).symm
  simp only [seriesCoefficient, coeff_feynmanState, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul, coeff_hbarMonomial_apply]
  refine (HasDerivAt.fun_sum fun τ _ => ?_).const_mul _
  refine (HasDerivAt.fun_sum (u := @Finset.filter _ (IsGraph V G τ l) (Classical.decPred _)
      Finset.univ)
    (A := fun Γ t => (graphWeight V (G.withForms (G.eta + t • μ) G.chi G.chiDual)
      oM oN τ l Γ).coeff e) fun Γ hΓ => ?_)
    |>.congr_of_eventuallyEq (.of_forall fun t => Finset.sum_congr
      (Finset.ext fun Γ => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans
        ((and_congr_right fun _ => isGraph_withForms _ _ _).trans
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).symm))
      fun _ _ => rfl)
  have hΓ' := (Finset.mem_filter.1 hΓ).2
  have hterm : ∀ i ∈ edgeSlotSet Γ, IsConfigurationIntegrable oM oN (edgeFormTerm μ Γ i) := by
    intro i hi
    obtain ⟨j, g, g', hget, hc⟩ := exists_edge_data hΓ' hi
    rw [← funext fun x => funext fun y => funext fun w =>
      sum_mul_pairTerm hc.forward i hget x y (fun u => hμ _ u) w]
    exact (configurationIntegral_finsetSum _ _ fun s _ =>
      (graphWeight_pairGraph hdeg hconv₀ hΓ' hc hget (hr s)).1.mul_left _).1
  have hd := (hasDerivAt_configurationIntegral_of_converges hΓ'
    (fun t => hconv t K τ l Γ ((isGraph_withForms _ _ _).2 hΓ')) hterm).const_mul (graphConstant Γ)
  by_cases he : graphExponent Γ = e
  · rw [if_pos he]
    refine hd.congr_of_eventuallyEq (.of_forall fun t => ?_)
    exact (congrArg (fun f : LaurentPolynomial ℂ => f.coeff e)
      (graphWeight_eq (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) oM oN Γ)).trans
        ((coeff_hbarMonomial_apply _ _ _).trans (if_pos he))
  · rw [if_neg he]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    exact (congrArg (fun f : LaurentPolynomial ℂ => f.coeff e)
      (graphWeight_eq (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) oM oN Γ)).trans
        ((coeff_hbarMonomial_apply _ _ _).trans (if_neg he))

end Segment

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- The contractions of the state vanish order by order past a number that only the interaction
fixes. -/
theorem coeff_iterate_pairContraction_eq_zero (K m : ℕ) :
    ∀ (res : List ((Bool × ι × G.Res) × ℝ)) (l : List (G.variables ι).Point),
      K * (∑ t, V.arity t) +
        (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum <
          res.length + 2 * m →
      PowerSeries.coeff K ((pairContraction c r r')^[m] (feynmanState V G oM oN)
        (res.map (fun y => (⟨Sum.inl y.1, y.2⟩ : (G.variables ι).Point)) ++ l)) = 0 := by
  induction m with
  | zero => exact fun res l h => coeff_feynmanState_eq_zero_of_lt V G oM oN K res l h
  | succ m ih =>
    intro res l h
    rw [iterate_succ_apply']
    refine LaurentPolynomial.ext fun e => ?_
    refine (seriesCoefficient_pairContraction c r r' _ _ K e).trans ?_
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ =>
      mul_eq_zero_of_right _ ?_)
    have := ih (((false, j, r' s), 1) :: ((true, j, r s), 1) :: res) l
      (by simp only [List.length_cons]; omega)
    exact (congrArg (fun p : LaurentPolynomial ℂ => p.coeff (e - 1)) this).trans (by simp)

variable {c r r'}

/-- **The state at the shifted propagator is the exponential of the contraction.** -/
theorem eventually_coeff_feynmanState_withForms_add [DecidableEq ι] (hV : V.IsUnimodular)
    (hdeg : ∀ s, G.deg s ≤ n + 1) (hr : ∀ s, G.deg (r' s) = G.deg (r s) + 1)
    {μ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    (hμ : ∀ p : M × M, ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ
        (Fin (n + 1)),
        μ p u = ∑ s, c s * (-1) ^ (G.deg (r s) + 1) *
          crossValue (G.chi (r s) p.1) (G.chiDual (r' s) p.2) u)
    (hconv : ∀ t : ℝ, FeynmanStateConverges V
      (G.withForms (G.eta + t • μ) G.chi G.chiDual) oM oN)
    (K : ℕ) (l : List (G.variables ι).Point) :
    ∀ᶠ m : ℕ in Filter.atTop,
      PowerSeries.coeff K (feynmanState V (G.withForms (G.eta + μ) G.chi G.chiDual) oM oN l) =
        PowerSeries.coeff K (∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹) •
          (pairContraction c r r')^[j] (feynmanState V G oM oN) l) := by
  let X : ℝ → List (G.variables ι).Point → StateRing := fun t =>
    feynmanState V (G.withForms (G.eta + t • μ) G.chi G.chiDual) oM oN
  -- the derivative at every time
  have hd : ∀ (l : List (G.variables ι).Point) (e : ℤ) (t : ℝ),
      HasDerivAt (fun u => seriesCoefficient K e (X u l))
        (seriesCoefficient K e (pairContraction c r r' (X t) l)) t := fun l e t => by
    have heq : ∀ u : ℝ, G.eta + t • μ + u • μ = G.eta + (t + u) • μ := fun u => by
      rw [add_assoc, ← add_smul]
    have h := hasDerivAt_seriesCoefficient_of_converges
      (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) hV hdeg hr hμ
      (fun u => by
        have h := hconv (t + u)
        rw [← heq] at h
        exact h) K e l
    have hshift : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
    have h' := HasDerivAt.scomp t (by rwa [sub_self]) hshift
    rw [one_smul] at h'
    refine h'.congr_of_eventuallyEq (.of_forall fun u => ?_)
    have hu : G.eta + u • μ = G.eta + t • μ + (u - t) • μ := by rw [heq, add_sub_cancel]
    exact congrArg (fun η => seriesCoefficient K e
      (feynmanState V (G.withForms η G.chi G.chiDual) oM oN l)) hu
  have hchain : ∀ (m : ℕ) (l : List (G.variables ι).Point) (e : ℤ) (t : ℝ),
      HasDerivAt (fun u => seriesCoefficient K e ((pairContraction c r r')^[m] (X u) l))
        (seriesCoefficient K e ((pairContraction c r r')^[m + 1] (X t) l)) t := by
    intro m
    induction m with
    | zero => exact hd
    | succ m ih =>
      intro l e t
      simp only [iterate_succ_apply' _ (m + 1), seriesCoefficient_pairContraction]
      refine ((HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun s _ =>
        (ih (pairList l j (r s) (r' s)) (e - 1) t).const_mul (c s : ℂ)).const_mul _)
          |>.congr_of_eventuallyEq (.of_forall fun u => ?_)
      simp only [iterate_succ_apply', seriesCoefficient_pairContraction]
  have e₀ : G.eta + (0 : ℝ) • μ = G.eta := by rw [zero_smul, add_zero]
  have e₁ : G.eta + (1 : ℝ) • μ = G.eta + μ := by rw [one_smul]
  have h₀ : X 0 = feynmanState V G oM oN :=
    funext fun l =>
      congrArg (fun η => feynmanState V (G.withForms η G.chi G.chiDual) oM oN l) e₀
  have h₁ : X 1 = feynmanState V (G.withForms (G.eta + μ) G.chi G.chiDual) oM oN :=
    funext fun l =>
      congrArg (fun η => feynmanState V (G.withForms η G.chi G.chiDual) oM oN l) e₁
  refine Filter.eventually_atTop.2 ⟨K * (∑ t, V.arity t) +
    (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum + 1, fun m hm =>
      LaurentPolynomial.ext fun e => ?_⟩
  have hval := eq_sum_of_hasDerivAt_chain
    (fun j t => seriesCoefficient K e ((pairContraction c r r')^[j] (X t) l)) m
    (fun j t => hchain j l e t) fun t => by
      exact (congrArg (fun p : LaurentPolynomial ℂ => p.coeff e)
        (coeff_iterate_pairContraction_eq_zero
          (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) c r r' K m [] l
          (lt_of_lt_of_le (Nat.lt_of_succ_le hm)
            (by simp only [List.length_nil]; omega)))).trans (by simp)
  simp only [iterate_zero_apply, h₁] at hval
  refine hval.trans ?_
  simp only [h₀, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [seriesCoefficient, Complex.real_smul]

end QuantisationTheory.BVBFV
