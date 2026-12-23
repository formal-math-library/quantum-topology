/-
Leveled 3-2 moves between non-degenerate triangulations.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Damped
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.ThreeTwoLast
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.LastEdge

/-!
# Leveled 3-2 moves of non-degenerate triangulations

For `b + b⁻¹ = Q > 0` the product `exp (πiQ²ℓ/4) Z` is unchanged by a leveled shaped 3-2 move
between non-degenerate triangulations.  Both partition functions are limits of integrals damped by
Gaussians of the faces off the new edge, at the edge `34` also of one inner face.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.damped_eq_of_isThreeTwoMove`
-/

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped Real SchwartzMap

namespace QuantumTeichmuller

open OrderedTriangulation

namespace OrderedTriangulation

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ} {κ : Type}

/-- Linear forms whose squares are those of `L` with given weights. -/
def weightedForm (L : (X.Face → ℝ) →ₗ[ℝ] κ → ℝ) (c : κ → ℝ) (k : κ) : (X.Face → ℝ) →ₗ[ℝ] ℝ :=
  √(c k) • (LinearMap.proj k : (κ → ℝ) →ₗ[ℝ] ℝ) ∘ₗ L

theorem weightedForm_apply (L : (X.Face → ℝ) →ₗ[ℝ] κ → ℝ) (c : κ → ℝ) (k : κ) (v : X.Face → ℝ) :
    weightedForm L c k v = √(c k) * L v k :=
  rfl

theorem sum_sq_weightedForm [Fintype κ] (L : (X.Face → ℝ) →ₗ[ℝ] κ → ℝ) {c : κ → ℝ}
    (hc : ∀ k, 0 < c k) (v : X.Face → ℝ) :
    ∑ k, (weightedForm L c k v + (0 : κ → ℝ) k) ^ 2 = ∑ k, c k * L v k ^ 2 :=
  Finset.sum_congr rfl fun k _ => by
    rw [Pi.zero_apply, add_zero, weightedForm_apply, mul_pow, Real.sq_sqrt (hc k).le]

theorem eq_zero_of_weightedForm {L : (X.Face → ℝ) →ₗ[ℝ] κ → ℝ}
    (hL : ∀ n ∈ X.silentSpace, L n = 0 → n = 0) {c : κ → ℝ} (hc : ∀ k, 0 < c k) {n : X.Face → ℝ}
    (hn : n ∈ X.silentSpace) (h : ∀ k, weightedForm L c k n = 0) : n = 0 :=
  hL n hn (funext fun k => (mul_eq_zero.1 (h k)).resolve_left (Real.sqrt_pos.2 (hc k)).ne')

variable [Fintype κ] (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hX : X.IsNondegenerate) (α : X.Shape)
  (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (L : (X.Face → ℝ) →ₗ[ℝ] κ → ℝ)
  (hL : ∀ n ∈ X.silentSpace, L n = 0 → n = 0)
include hQ hb hX hL

/-- Integrals damped by squares of linear forms are absolutely convergent. -/
theorem Shape.integrable_weightedForm {c : κ → ℝ} (hc : ∀ k, 0 < c k) :
    Integrable (fun v => α.integrand b v * φ (X.boundaryValues v) *
      (Real.exp (-∑ k, c k * L v k ^ 2) : ℝ)) X.constraintMeasure := by
  obtain ⟨K, -, hK⟩ := α.exists_norm_integrand_mul_le hQ hb X.decayExponent
  obtain ⟨B, hB⟩ := hX.exists_norm_integral_le
  have h := (hB κ (weightedForm L c) 0 0 (fun v => α.integrand b v * φ (X.boundaryValues v)) _
    (fun n hn h => eq_zero_of_weightedForm hL hc hn h)
    ((α.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues))
    (fun v n hn => by rw [α.integrand_mul_add hQ hb φ v hn]; simp) (hK φ)).1
  simpa only [sum_sq_weightedForm L hc] using h

/-- The partition function is the limit of the integrals damped by squares of linear forms. -/
theorem Shape.tendsto_integral_weightedForm {J : Type} {l : Filter J} [l.IsCountablyGenerated]
    {c : J → κ → ℝ} (hc : ∀ᶠ j in l, ∀ k, 0 < c j k) (hc0 : Tendsto c l (𝓝 0)) :
    Tendsto (fun j => ∫ v, α.integrand b v * φ (X.boundaryValues v) *
      (Real.exp (-∑ k, c j k * L v k ^ 2) : ℝ) ∂X.constraintMeasure) l
        (𝓝 (α.partitionFunction b φ)) := by
  obtain ⟨K, -, hK⟩ := α.exists_norm_integrand_mul_le hQ hb X.decayExponent
  have hcont : Continuous fun v => α.integrand b v * φ (X.boundaryValues v) :=
    (α.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues)
  have h := α.tendsto_integral_damped_sum hQ hb hX φ (l := l) (c := fun j => weightedForm L (c j))
    (w := fun _ => 0) (η := fun _ => 0) (F := fun _ v => α.integrand b v * φ (X.boundaryValues v))
    (hc.mono fun j hj n hn h => eq_zero_of_weightedForm hL hj hn h) (fun k v => ?_)
    tendsto_const_nhds tendsto_const_nhds (Eventually.of_forall fun _ => hcont)
    (Eventually.of_forall fun _ v n hn => by rw [α.integrand_mul_add hQ hb φ v hn]; simp)
    (Eventually.of_forall fun _ => hK φ) fun v => (hcont.tendsto v).comp tendsto_snd
  · refine h.congr' ?_
    filter_upwards [hc] with j hj
    simp only [sum_sq_weightedForm L hj]
  · have h1 : Tendsto (fun p : J × (X.Face → ℝ) => √(c p.1 k)) (l ×ˢ 𝓝 v) (𝓝 0) :=
      (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp
        ((tendsto_pi_nhds.1 hc0 k).comp tendsto_fst)
    have h2 : Tendsto (fun p : J × (X.Face → ℝ) => L p.2 k) (l ×ˢ 𝓝 v) (𝓝 (L v k)) :=
      (((continuous_apply k).comp L.continuous_of_finiteDimensional).tendsto v).comp tendsto_snd
    simpa only [weightedForm_apply, zero_mul] using h1.mul h2

end OrderedTriangulation

/-- Values of the sides of a tetrahedron along which its weight has constant modulus are zero if
three of them are. -/
theorem eq_zero_of_side {f : Fin 4 → ℝ} (h : f 0 - f 1 + f 2 = 0) (h' : f 3 - f 2 = 0) {k : Fin 4}
    (hk : ∀ j, j ≠ k → f j = 0) : f k = 0 := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  fin_cases k <;> simp at * <;> linarith

/-- They are zero too if two of them are, and these are not the last two. -/
theorem eq_zero_of_sides {f : Fin 4 → ℝ} (h : f 0 - f 1 + f 2 = 0) (h' : f 3 - f 2 = 0)
    {i j : Fin 4} (hij : i < j) (h01 : ¬(i = 0 ∧ j = 1)) (hk : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    f i = 0 := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  fin_cases i <;> fin_cases j <;> simp at * <;> linarith

namespace ThreeTwoData

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace}
  (D : ThreeTwoData X Y B)

/-- On the side of three tetrahedra the directions of constant modulus that vanish on the outer
faces, at the edge `34` also on one inner face, are zero. -/
theorem eq_zero_of_outer {n : X.Face → ℝ} (hn : n ∈ X.silentSpace) (h : ∀ o : D.Outer, n o.1 = 0)
    (h34 : D.p = 3 ∧ D.q = 4 → D.valueThree n D.a' D.a'' = 0) : n = 0 := by
  obtain ⟨hf, hs, -⟩ := mem_silentSpace.1 hn
  set V := D.valueThree n with hV
  have sym : ∀ r s, V r s = V s r := D.valueThree_symm n
  have side : ∀ r, (r ≠ D.p ∧ r ≠ D.q) →
      V r (r.succAbove 0) - V r (r.succAbove 1) + V r (r.succAbove 2) = 0 ∧
        V r (r.succAbove 3) - V r (r.succAbove 2) = 0 := fun r hr => by
    refine ⟨(D.faceForms_three n hr).symm.trans (congrFun hf _), ?_⟩
    rw [hV, D.valueThree_of_mem n hr, D.valueThree_of_mem n hr, sidePos_succAbove,
      sidePos_succAbove]
    exact congrFun hs (D.u (.inl ⟨r, hr⟩))
  have outer : ∀ r s, (r ≠ D.p ∧ r ≠ D.q) → (s = D.p ∨ s = D.q) → V r s = 0 := fun r s hr hs => by
    rw [hV, D.valueThree_of_mem n hr]
    exact h ⟨_, _, _, D.corr_side hr hs, rfl⟩
  have one : ∀ r s t, (r ≠ D.p ∧ r ≠ D.q) → r ≠ s → r ≠ t → s ≠ t →
      (∀ w, w = r ∨ w = s ∨ w = t ∨ w = D.p ∨ w = D.q) → V r t = 0 → V r s = 0 := by
    intro r s t hr hrs hrt hst hw ht
    have key := eq_zero_of_side (f := fun k => V r (r.succAbove k)) (side r hr).1 (side r hr).2
      (k := sidePos r s) fun j hj => by
        rcases hw (r.succAbove j) with h | h | h | h
        · exact absurd h (Fin.succAbove_ne r j)
        · exact absurd (by rw [← h, sidePos_succAbove]) hj
        · exact (congrArg (V r) h).trans ht
        · exact outer _ _ hr h
    rwa [succAbove_sidePos hrs] at key
  have h12 : D.a ≠ D.a' := D.a_lt.ne
  have h23 : D.a' ≠ D.a'' := D.a'_lt.ne
  have h13 : D.a ≠ D.a'' := (D.a_lt.trans D.a'_lt).ne
  have v12 : V D.a D.a' = 0 := by
    by_cases h0 : D.p = 3 ∧ D.q = 4
    · rw [sym]
      exact one _ _ D.a'' D.mem_a' h12.symm h23 h13 (fun w => by have := D.cases_five w; tauto)
        (h34 h0)
    · have hpos : ∀ a a' a'' p q : Fin 5, a < a' → a' < a'' → p < q → ¬(p = 3 ∧ q = 4) →
          (∀ r, (r ≠ p ∧ r ≠ q) ↔ (r = a ∨ r = a' ∨ r = a'')) →
          sidePos a a' < sidePos a a'' ∧ ¬(sidePos a a' = 0 ∧ sidePos a a'' = 1) := by
        decide +kernel
      obtain ⟨p1, p2⟩ := hpos _ _ _ _ _ D.a_lt D.a'_lt D.pq_lt h0 D.mem_iff
      have key := eq_zero_of_sides (f := fun k => V D.a (D.a.succAbove k)) (side _ D.mem_a).1
        (side _ D.mem_a).2 p1 p2 fun k hk hk' => by
          refine outer _ _ D.mem_a ?_
          rcases D.cases_five (D.a.succAbove k) with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (Fin.succAbove_ne _ k)
          · exact absurd (by rw [← h, sidePos_succAbove]) hk
          · exact absurd (by rw [← h, sidePos_succAbove]) hk'
      rwa [succAbove_sidePos h12] at key
  have v13 : V D.a D.a'' = 0 :=
    one _ _ D.a' D.mem_a h13 h12 h23.symm (fun w => by have := D.cases_five w; tauto) v12
  have v23 : V D.a' D.a'' = 0 :=
    one _ _ D.a D.mem_a' h23 h12.symm h13.symm (fun w => by have := D.cases_five w; tauto)
      ((sym _ _).trans v12)
  funext f
  obtain ⟨i, rfl⟩ := D.faceSplit₃.surjective f
  have hin : ∀ (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) (s : Fin 5),
      n (D.innerThree r s) = V r.1 s := fun r s => (D.valueThree_of_mem n r.2 s).symm
  rcases i with (o | i) | i
  · exact h o
  · exact (hin ⟨D.a', D.mem_a'⟩ D.a'').trans v23
  · fin_cases i
    exacts [(hin ⟨D.a, D.mem_a⟩ D.a').trans v12, (hin ⟨D.a, D.mem_a⟩ D.a'').trans v13]

/-- On the side of two tetrahedra the directions of constant modulus that vanish on the outer faces
are zero. -/
theorem eq_zero_of_outerTwo {n : Y.Face → ℝ} (hn : n ∈ Y.silentSpace)
    (h : ∀ o : D.Outer, n (D.outerTwo o) = 0) : n = 0 := by
  obtain ⟨hf, hs, -⟩ := mem_silentSpace.1 hn
  have hq : D.q = D.p ∨ D.q = D.q := Or.inr rfl
  have key := eq_zero_of_side (f := fun k => n (Y.face (D.v (.inl ⟨D.q, hq⟩)) k))
    (congrFun hf (D.v (.inl ⟨D.q, hq⟩))) (congrFun hs (D.v (.inl ⟨D.q, hq⟩)))
    (k := sidePos D.q D.p) fun j hj => by
      have hr : D.q.succAbove j ≠ D.p ∧ D.q.succAbove j ≠ D.q :=
        ⟨fun h => hj (by rw [← h, sidePos_succAbove]), Fin.succAbove_ne _ j⟩
      have hc := D.corr_side hr hq
      rw [sidePos_succAbove] at hc
      exact (congrArg n (D.outerTwo_of_corr hc).symm).trans (h _)
  funext f
  obtain ⟨i, rfl⟩ := D.faceSplit₂.surjective f
  rcases i with (o | i) | i
  exacts [h o, i.elim0, key]

/-- The boundary values as functions of the values of the outer faces. -/
def outerBoundary (o : D.Outer → ℝ) (s : X.BoundaryFace) : ℝ :=
  o ⟨X.face s.1.1 s.1.2, s.1, (B s).1, D.corr_boundary s, rfl⟩

theorem outerBoundary_outerTwo (y : Y.Face → ℝ) :
    D.outerBoundary (fun o => y (D.outerTwo o)) = fun s => Y.boundaryValues y (B s) :=
  funext fun s => congrArg y (D.outerTwo_of_corr (D.corr_boundary s))

/-- A test function of the boundary values damped by the outer faces. -/
def dampedTest (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (δ : ℝ) (o : D.Outer → ℝ) : ℂ :=
  φ (D.outerBoundary o) * (Real.exp (-∑ k, δ * o k ^ 2) : ℝ)

/-- The test function of the boundary values of `Y` that corresponds to one of those of `X`. -/
def transferTest (B : X.BoundaryFace ≃ Y.BoundaryFace) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    𝓢(Y.BoundaryFace → ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.funCongrLeft ℝ ℝ B).toContinuousLinearEquiv φ

variable {b c : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {α : X.Shape} {β : Y.Shape}
  (hang : ∀ o, β.angle (D.v (.inr o)) = α.angle (D.u (.inr o))) (hX : X.IsNondegenerate)
  (hY : Y.IsNondegenerate) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ))
include hQ hb

/-- The damped integrals on the side of two tetrahedra. -/
theorem damped_two (hY : Y.IsNondegenerate) :
    (∀ δ, 0 < δ → Integrable (fun y => β.integrand b y * D.dampedTest φ δ fun o => y (D.outerTwo o))
      Y.constraintMeasure) ∧
    Tendsto (fun δ => ∫ y, β.integrand b y * D.dampedTest φ δ (fun o => y (D.outerTwo o))
      ∂Y.constraintMeasure) (𝓝[>] 0) (𝓝 (β.partitionFunction b fun y => φ fun s => y (B s))) := by
  have hL : ∀ n ∈ Y.silentSpace, LinearMap.funLeft ℝ ℝ D.outerTwo n = 0 → n = 0 := fun n hn h =>
    D.eq_zero_of_outerTwo hn fun o => congrFun h o
  have e : ∀ (δ : ℝ) (y : Y.Face → ℝ),
      β.integrand b y * D.dampedTest φ δ (fun o => y (D.outerTwo o)) =
        β.integrand b y * transferTest B φ (Y.boundaryValues y) *
        (Real.exp (-∑ k, δ * LinearMap.funLeft ℝ ℝ D.outerTwo y k ^ 2) : ℝ) := fun δ y => by
    rw [dampedTest, D.outerBoundary_outerTwo, mul_assoc]
    rfl
  simp only [e]
  exact ⟨fun δ hδ => β.integrable_weightedForm hQ hb hY (transferTest B φ) _ hL fun _ => hδ,
    β.tendsto_integral_weightedForm hQ hb hY (transferTest B φ) _ hL (c := fun δ _ => δ)
      (eventually_mem_nhdsWithin.mono fun δ hδ _ => hδ)
      (tendsto_pi_nhds.2 fun _ => nhdsWithin_le_nhds)⟩

include hang hX hY

/-- **The 3-2 move off the edge `34`.** -/
theorem partitionFunction_eq_of_isFiveTerm (h34 : ¬(D.p = 3 ∧ D.q = 4))
    (hfive : D.IsFiveTerm α β b c) :
    α.partitionFunction b φ = c * β.partitionFunction b fun y => φ fun s => y (B s) := by
  obtain ⟨hi, ht⟩ := D.damped_two (β := β) hQ hb φ hY
  have hL : ∀ n ∈ X.silentSpace,
      LinearMap.funLeft ℝ ℝ (Subtype.val : D.Outer → X.Face) n = 0 → n = 0 := fun n hn h =>
    D.eq_zero_of_outer hn (fun o => congrFun h o) fun h => absurd h h34
  have e : ∀ (δ : ℝ) (x : X.Face → ℝ), α.integrand b x * φ (X.boundaryValues x) *
      (Real.exp (-∑ k, δ * LinearMap.funLeft ℝ ℝ (Subtype.val : D.Outer → X.Face) x k ^ 2) : ℝ) =
      α.integrand b x * D.dampedTest φ δ fun o => x o.1 := fun δ x => mul_assoc _ _ _
  have h1 := α.tendsto_integral_weightedForm hQ hb hX φ _ hL (c := fun δ _ => δ) (l := 𝓝[>] 0)
    (eventually_mem_nhdsWithin.mono fun δ hδ _ => hδ)
    (tendsto_pi_nhds.2 fun _ => nhdsWithin_le_nhds)
  refine tendsto_nhds_unique h1 ((ht.const_mul c).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have h2 := α.integrable_weightedForm hQ hb hX φ _ hL fun _ => (show (0 : ℝ) < δ from hδ)
  simp only [e] at h2 ⊢
  exact (D.integral_integrand_eq h34 hang hfive hX.1 hY.1 _ h2 (hi δ hδ)).symm

/-- **The 3-2 move along the edge `34`.** -/
theorem partitionFunction_eq_of_isDualFiveTerm (h34 : D.p = 3 ∧ D.q = 4) {σ : ℤˣ}
    (hσ : ∀ r, X.sign (D.u (.inl r)) = -σ * (-1) ^ (r.1 : ℕ)) (hdual : D.IsDualFiveTerm α β b c) :
    α.partitionFunction b φ = c * β.partitionFunction b fun y => φ fun s => y (B s) := by
  obtain ⟨hi, ht⟩ := D.damped_two (β := β) hQ hb φ hY
  let L : (X.Face → ℝ) →ₗ[ℝ] D.Outer ⊕ Unit → ℝ := LinearMap.funLeft ℝ ℝ
    (Sum.elim Subtype.val fun _ => D.innerThree ⟨D.a', D.mem_a'⟩ D.a'')
  have hin : ∀ x, L x (.inr ()) = D.valueThree x D.a' D.a'' := fun x =>
    (D.valueThree_of_mem x D.mem_a' _).symm
  have hL : ∀ n ∈ X.silentSpace, L n = 0 → n = 0 := fun n hn h =>
    D.eq_zero_of_outer hn (fun o => congrFun h (.inl o)) fun _ =>
      (hin n).symm.trans (congrFun h (.inr ()))
  let w : ℝ × ℝ → D.Outer ⊕ Unit → ℝ := fun p => Sum.elim (fun _ => p.1) fun _ => p.2
  have h1 := α.tendsto_integral_weightedForm hQ hb hX φ L hL (c := w) (l := 𝓝[>] 0 ×ˢ 𝓝[>] 0)
    (by
      filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp k
      rcases k with k | k
      exacts [hp.1, hp.2])
    (tendsto_pi_nhds.2 fun k => by
      rcases k with k | k
      exacts [tendsto_fst.mono_right nhdsWithin_le_nhds, tendsto_snd.mono_right nhdsWithin_le_nhds])
  have e : ∀ (p : ℝ × ℝ) (x : X.Face → ℝ), α.integrand b x * φ (X.boundaryValues x) *
      (Real.exp (-∑ k, w p k * L x k ^ 2) : ℝ) =
      α.integrand b x * D.dampedTest φ p.1 (fun o => x o.1) *
        (Real.exp (-p.2 * D.valueThree x D.a' D.a'' ^ 2) : ℝ) := fun p x => by
    have h : ∑ k, w p k * L x k ^ 2 =
        ∑ k : D.Outer, p.1 * x k.1 ^ 2 + p.2 * D.valueThree x D.a' D.a'' ^ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique fun k : Unit => _, ← hin]
      rfl
    rw [h, neg_add, Real.exp_add, ofReal_mul, neg_mul, dampedTest]
    simp only [mul_assoc]
    rfl
  simp only [e] at h1
  have hcont : ∀ δ, Continuous (D.dampedTest φ δ) := fun δ =>
    (φ.continuous.comp (continuous_pi fun s => continuous_apply _)).mul (by fun_prop)
  refine tendsto_nhds_unique ((closed_nhds_basis (α.partitionFunction b φ)).tendsto_right_iff.2
    fun U hU => ?_) (ht.const_mul c)
  filter_upwards [(h1.eventually hU.1).curry, self_mem_nhdsWithin] with δ hδU hδ
  have h2 := D.tendsto_integral_integrand_last h34 hQ hb hσ hang hdual hX.1 hY.1 (hcont δ)
    (C := SchwartzMap.seminorm ℝ 0 0 φ) (δ := δ) hδ (fun o => ?_) (hi δ hδ)
  · exact hU.2.mem_of_tendsto h2 hδU
  · rw [dampedTest, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Finset.mul_sum,
      neg_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (Real.exp_pos _).le

end ThreeTwoData

/-- **Leveled 3-2 moves** of non-degenerate triangulations: `exp (πiℓ/(4ħ)) Z` is unchanged, `1/ħ`
being `Q²`. -/
theorem OrderedTriangulation.Shape.damped_eq_of_isThreeTwoMove {X Y : OrderedTriangulation} {b : ℂ}
    {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsThreeTwoMove β ℓ ℓ' B) (hX : X.IsNondegenerate)
    (hY : Y.IsNondegenerate) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    exp (((π * Q ^ 2 / 4 * ℓ : ℝ) : ℂ) * I) * α.partitionFunction b φ =
      exp (((π * Q ^ 2 / 4 * ℓ' : ℝ) : ℂ) * I) *
        β.partitionFunction b (fun y => φ fun s => y (B s)) := by
  obtain ⟨D, σ, hsX, hsY, hang, h2π, hedge, hlev⟩ := h.exists_data
  let A : Fin 5 → Fin 3 → ℝ := fun r =>
    if h : r ≠ D.p ∧ r ≠ D.q then α.angle (D.u (.inl ⟨r, h⟩))
    else β.angle (D.v (.inl ⟨r, by tauto⟩))
  have hA3 : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, A r.1 = α.angle (D.u (.inl r)) :=
    fun r => dif_pos r.2
  have hA2 : ∀ r : {r : Fin 5 // r = D.p ∨ r = D.q}, A r.1 = β.angle (D.v (.inl r)) :=
    fun r => dif_neg (by have := r.2; tauto)
  have hne : [D.a, D.a', D.a'', D.p, D.q].Nodup := by
    simp [D.a_lt.ne, (D.a_lt.trans D.a'_lt).ne, D.a'_lt.ne, D.mem_a, D.mem_a', D.mem_a'',
      D.pq_lt.ne]
  have hpos : ∀ r j, 0 < A r j := fun r j => by simp only [A]; split <;> apply Shape.angle_pos
  have hsum : ∀ r, ∑ j, A r j = π := fun r => by simp only [A]; split <;> apply Shape.sum_angle
  have h2π' : fiveAngle D.a D.p D.q (A D.a) + fiveAngle D.a' D.p D.q (A D.a') +
      fiveAngle D.a'' D.p D.q (A D.a'') = 2 * π := by
    rw [← D.sum_three fun r => fiveAngle r D.p D.q (A r)]
    simpa only [hA3] using h2π
  have hedge' : ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {D.p, D.q} →
      fiveAngle D.a i j (A D.a) + fiveAngle D.a' i j (A D.a') + fiveAngle D.a'' i j (A D.a'') =
        fiveAngle D.p i j (A D.p) + fiveAngle D.q i j (A D.q) := fun i j hij hne' => by
    rw [← D.sum_three fun r => fiveAngle r i j (A r), ← D.sum_two fun r => fiveAngle r i j (A r)]
    simpa only [hA3, hA2] using hedge i j hij hne'
  set d : Fin 5 → Fin 3 → ℝ := fun r j =>
    (((-σ * (-1) ^ (r : ℕ) : ℤˣ) : ℤ) : ℝ) * (A r (j + 1) - A r (j - 1)) with hd
  set Δ : ℝ := (6 * π)⁻¹ * (fiveAngle D.a D.p D.q (d D.a) + fiveAngle D.a' D.p D.q (d D.a') +
    fiveAngle D.a'' D.p D.q (d D.a'')) with hΔ
  have hl : ℓ' = ℓ - Δ := by
    rw [hlev, hΔ, ← D.sum_three fun r => fiveAngle r D.p D.q (d r)]
    congr 2
    refine Finset.sum_congr rfl fun r _ => congrArg (fiveAngle r.1 D.p D.q) (funext fun j => ?_)
    simp only [hd, cyclicDiff, hsX r, hA3 r]
  have e : α.partitionFunction b φ = exp (-(π * I * Δ * (b + b⁻¹) ^ 2 / 4)) *
      β.partitionFunction b fun y => φ fun s => y (B s) := by
    by_cases h34 : D.p = 3 ∧ D.q = 4
    · have H := integral_fiveTerm_last hQ hb σ D.a D.a' D.a'' D.p D.q D.a_lt D.a'_lt hne h34 A hpos
        hsum h2π' hedge'
      refine D.partitionFunction_eq_of_isDualFiveTerm hQ hb hang hX hY φ h34 hsX ?_
      intro Z Z' h1 h2 h3 h4 h5 h6
      have e := H Z Z' h1 h2 h3 h4 h5 h6
      simpa only [ThreeTwoData.weightThree, ThreeTwoData.weightTwo, hsY, hsX, ← hA3, ← hA2] using e
    · have H := integral_fiveTerm_of_add_inv hQ hb σ D.a D.a' D.a'' D.p D.q D.a_lt D.a'_lt D.pq_lt
        hne (fun e => h34 (Prod.mk.injEq _ _ _ _ ▸ e)) A hpos hsum h2π' hedge'
      refine D.partitionFunction_eq_of_isFiveTerm hQ hb hang hX hY φ h34 ?_
      intro Z Z' h1 h2 h3 h4 h5 h6
      have e := H Z Z' h1 h2 h3 h4 h5 h6
      simpa only [ThreeTwoData.weightThree, ThreeTwoData.weightTwo, hsY, hsX, ← hA3, ← hA2] using e
  rw [e, ← mul_assoc, ← exp_add, hb, hl]
  congr 2
  push_cast
  ring

end QuantumTeichmuller

end
