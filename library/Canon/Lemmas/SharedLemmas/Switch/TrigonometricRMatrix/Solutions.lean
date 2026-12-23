/-
Generic solutions of the classical Yang–Baxter equation are solutions.
-/
import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator
import Canon.Lemmas.Lie.SpectralYangBaxter.Contraction
import Canon.Lemmas.Lie.SpectralYangBaxter.Extension
import Canon.Lemmas.Lie.TrigonometricRMatrix.Equivalence

/-!
# Generic and equivalent solutions

For a semisimple Lie algebra the three commutators of the classical Yang–Baxter equation add up to
zero exactly when the triple expression of the tensors vanishes. A meromorphic map for which this
holds at the generic arguments near one point is a solution, by the identity theorem in each of the
two variables. So maps equivalent to a solution are solutions.

## Main results

* `SharedLemmas.Trigonometric.sum_commutators_eq_zero_iff`: the equation in terms of tensors.
* `SharedLemmas.Trigonometric.isDifferenceYangBaxterSolution_of_eventually`: generic solutions.
* `SharedLemmas.Trigonometric.isDifferenceYangBaxterSolution_of_isHolomorphicallyEquivalent`:
  equivalent maps.
-/

noncomputable section

open TensorProduct Module UniversalEnvelopingAlgebra LieAlgebra Filter Topology Set
open LieAlgebra.BelavinDrinfeld (pairTriple eq_zero_of_pairTriple)

attribute [local instance] LieRing.ofAssociativeRing

namespace SharedLemmas.Trigonometric

section Legs

variable {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g]

/-- The triple expression of the images of three tensors under endomorphisms of the legs. -/
theorem yangBaxterTriple_map {α β γ : g →ₗ[K] g} (hα : ∀ x y, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (hβ : ∀ x y, β ⁅x, y⁆ = ⁅β x, β y⁆) (hγ : ∀ x y, γ ⁅x, y⁆ = ⁅γ x, γ y⁆) (a b d : g ⊗[K] g) :
    yangBaxterTriple K (TensorProduct.map α β a) (TensorProduct.map α γ b)
      (TensorProduct.map β γ d) =
        TensorProduct.map α (TensorProduct.map β γ) (yangBaxterTriple K a b d) := by
  have h1 : (legBracketOne K).compl₁₂ (TensorProduct.map α β) (TensorProduct.map α γ) =
      (legBracketOne K).compr₂ (TensorProduct.map α (TensorProduct.map β γ)) := by ext; simp [hα]
  have h2 : (legBracketTwo K).compl₁₂ (TensorProduct.map α β) (TensorProduct.map β γ) =
      (legBracketTwo K).compr₂ (TensorProduct.map α (TensorProduct.map β γ)) := by ext; simp [hβ]
  have h3 : (legBracketThree K).compl₁₂ (TensorProduct.map α γ) (TensorProduct.map β γ) =
      (legBracketThree K).compr₂ (TensorProduct.map α (TensorProduct.map β γ)) := by ext; simp [hγ]
  rw [yangBaxterTriple, yangBaxterTriple, map_add, map_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (LinearMap.congr_fun₂ h1 a b)
    (LinearMap.congr_fun₂ h2 a d)) (LinearMap.congr_fun₂ h3 b d)

/-- The image of a triple tensor in the third tensor power of the enveloping algebra. -/
def tripleLegs : g ⊗[K] (g ⊗[K] g) →ₗ[K] ⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g :=
  TensorProduct.lift ((LinearMap.mul K _).compl₁₂ (legι K g 3 0) (legPair K g 3 1 2))

theorem mul_mul_sub_mul_mul {R : Type*} [Ring R] {a b c d : R} (hbc : Commute b c)
    (hda : Commute d a) (hdb : Commute d b) :
    a * b * (c * d) - c * d * (a * b) = (a * c - c * a) * (b * d) := by
  rw [hbc.mul_mul_mul_comm, hda.mul_mul_mul_comm, hdb.eq, sub_mul]

/-- The three commutators of three tensors are the image of their triple expression. -/
theorem sum_commutators_eq_tripleLegs (a b d : g ⊗[K] g) :
    legPair K g 3 0 1 a * legPair K g 3 0 2 b - legPair K g 3 0 2 b * legPair K g 3 0 1 a +
      (legPair K g 3 0 1 a * legPair K g 3 1 2 d - legPair K g 3 1 2 d * legPair K g 3 0 1 a) +
      (legPair K g 3 0 2 b * legPair K g 3 1 2 d - legPair K g 3 1 2 d * legPair K g 3 0 2 b) =
      tripleLegs (yangBaxterTriple K a b d) := by
  have h01 := legι_commute K g 3 (i := 0) (j := 1) (by decide)
  have h02 := legι_commute K g 3 (i := 0) (j := 2) (by decide)
  have h12 := legι_commute K g 3 (i := 1) (j := 2) (by decide)
  let C (i j k l : Fin 3) := (LinearMap.mul K _).compl₁₂ (legPair K g 3 i j) (legPair K g 3 k l) -
    ((LinearMap.mul K _).compl₁₂ (legPair K g 3 k l) (legPair K g 3 i j)).flip
  have h1 : C 0 1 0 2 = (legBracketOne K).compr₂ tripleLegs := by
    ext p q u v
    have h := mul_mul_sub_mul_mul (h01 u q).symm (h02 p v).symm (h12 q v).symm
    rw [← legι_lie] at h
    simpa [C, tripleLegs, legPair_tmul] using h
  have h2 : C 0 1 1 2 = (legBracketTwo K).compr₂ tripleLegs := by
    ext p q u v
    have h := mul_mul_sub_mul_mul (h01 p u) (h12 q v).symm (h02 p v).symm
    rw [← legι_lie, (h01 p _).symm.left_comm, ← (h01 p q).eq] at h
    simpa [C, tripleLegs, legPair_tmul] using h
  have h3 : C 0 2 1 2 = (legBracketThree K).compr₂ tripleLegs := by
    ext p q u v
    have h := mul_mul_sub_mul_mul (h02 p v) (h12 u q) (h01 p u).symm
    rw [← legι_lie, (h02 p _).symm.left_comm, ← (h12 u v).eq, ← (h12 u _).eq, ← (h02 p q).eq] at h
    simpa [C, tripleLegs, legPair_tmul] using h
  rw [yangBaxterTriple, map_add, map_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (LinearMap.congr_fun₂ h1 a b)
    (LinearMap.congr_fun₂ h2 a d)) (LinearMap.congr_fun₂ h3 b d)

variable [FiniteDimensional K g] [IsKilling K g]

/-- The three commutators of three tensors add up to zero when their triple expression vanishes. -/
theorem sum_commutators_eq_zero_iff (a b d : g ⊗[K] g) :
    legPair K g 3 0 1 a * legPair K g 3 0 2 b - legPair K g 3 0 2 b * legPair K g 3 0 1 a +
      (legPair K g 3 0 1 a * legPair K g 3 1 2 d - legPair K g 3 1 2 d * legPair K g 3 0 1 a) +
      (legPair K g 3 0 2 b * legPair K g 3 1 2 d - legPair K g 3 1 2 d * legPair K g 3 0 2 b) = 0 ↔
      yangBaxterTriple K a b d = 0 := by
  rw [sum_commutators_eq_tripleLegs]
  refine ⟨fun h ↦ eq_zero_of_pairTriple (IsKilling.killingForm_nondegenerate K g) fun x y z ↦ ?_,
    fun h ↦ by rw [h, map_zero]⟩
  have key : pairTriple (killingForm K g) x y z = killingTriple x y z ∘ₗ tripleLegs := by
    ext u v w
    simp [tripleLegs, legPair_tmul, ← mul_assoc, killingTriple_legs]
  rw [key, LinearMap.comp_apply, h, map_zero]

end Legs

section Generic

/-- A meromorphic map that vanishes near a point vanishes where it is regular. -/
theorem eq_zero_of_eventually {V : Type*} [AddCommGroup V] [Module ℂ V] {f : ℂ → V}
    (hf : IsMeromorphicMapOn f univ) {z₀ z : ℂ} (h : ∀ᶠ w in 𝓝[≠] z₀, f w = 0)
    (hz : IsRegularAt f z) : f z = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ ?_
  have h' : (fun w ↦ φ (f w)) =ᶠ[𝓝[≠] z] fun _ ↦ 0 :=
    meromorphicOn_propagate isPreconnected_univ (hf φ) (fun _ _ ↦ MeromorphicAt.const 0 _)
      (mem_univ z₀) (h.mono fun w hw ↦ by simp [hw]) (mem_univ z)
  exact tendsto_nhds_unique ((hz φ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' h'.symm)

/-- A bilinear map of two maps with meromorphic or analytic coordinates. -/
theorem bilinear_apply {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] (β : V →ₗ[ℂ] V →ₗ[ℂ] W) {f f' : ℂ → V} :
    (IsMeromorphicMapOn f univ → IsMeromorphicMapOn f' univ →
        IsMeromorphicMapOn (fun z ↦ β (f z) (f' z)) univ) ∧
      ∀ u, IsRegularAt f u → IsRegularAt f' u → IsRegularAt (fun z ↦ β (f z) (f' z)) u := by
  have key : ∀ ψ : Dual ℂ W, (fun z ↦ ψ (β (f z) (f' z))) = fun z ↦
      ∑ i, ∑ j, (finBasis ℂ V).coord i (f z) * ((finBasis ℂ V).coord j (f' z) *
        ψ (β (finBasis ℂ V i) (finBasis ℂ V j))) := fun ψ ↦
    funext fun z ↦ (β.compr₂ ψ).eq_sum_sum_coord_mul (finBasis ℂ V) _ _
  refine ⟨fun h h' ψ u hu ↦ ?_, fun u h h' ψ ↦ ?_⟩
  · rw [key]
    exact MeromorphicAt.fun_sum fun i _ ↦ MeromorphicAt.fun_sum fun j _ ↦
      (h _ u hu).fun_mul ((h' _ u hu).fun_mul (MeromorphicAt.const _ _))
  · rw [key]
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
      (h _).fun_mul ((h' _).fun_mul analyticAt_const)

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

/-- The triple expression of three maps with meromorphic or analytic coordinates. -/
theorem yangBaxterTriple_apply {a b d : ℂ → g ⊗[ℂ] g} :
    (IsMeromorphicMapOn a univ → IsMeromorphicMapOn b univ → IsMeromorphicMapOn d univ →
        IsMeromorphicMapOn (fun z ↦ yangBaxterTriple ℂ (a z) (b z) (d z)) univ) ∧
      ∀ u, IsRegularAt a u → IsRegularAt b u → IsRegularAt d u →
        IsRegularAt (fun z ↦ yangBaxterTriple ℂ (a z) (b z) (d z)) u := by
  refine ⟨fun ha hb hd φ u hu ↦ ?_, fun u ha hb hd φ ↦ ?_⟩
  all_goals simp only [yangBaxterTriple, map_add]
  · exact (((bilinear_apply _).1 ha hb φ u hu).fun_add ((bilinear_apply _).1 ha hd φ u hu)).fun_add
      ((bilinear_apply _).1 hb hd φ u hu)
  · exact (((bilinear_apply _).2 u ha hb φ).fun_add ((bilinear_apply _).2 u ha hd φ)).fun_add
      ((bilinear_apply _).2 u hb hd φ)

/-- A meromorphic map that satisfies the equation at the generic arguments near one point is a
solution. -/
theorem isDifferenceYangBaxterSolution_of_eventually {r : ℂ → g ⊗[ℂ] g}
    (hr : IsMeromorphicMapOn r univ) {x₀ y₀ : ℂ}
    (h : ∀ᶠ x in 𝓝[≠] x₀, ∀ᶠ y in 𝓝[≠] y₀, yangBaxterTriple ℂ (r x) (r (x + y)) (r y) = 0) :
    IsDifferenceYangBaxterSolution r univ := by
  have hc : ∀ t : g ⊗[ℂ] g, IsMeromorphicMapOn (fun _ : ℂ ↦ t) univ ∧
      ∀ u, IsRegularAt (fun _ : ℂ ↦ t) u := fun t ↦
    ⟨fun _ _ _ ↦ MeromorphicAt.const _ _, fun _ _ ↦ analyticAt_const⟩
  have hs : ∀ c, IsMeromorphicMapOn (fun z ↦ r (c + z)) univ ∧
      ∀ u, IsRegularAt r (c + u) → IsRegularAt (fun z ↦ r (c + z)) u := fun c ↦
    ⟨fun φ u _ ↦ (hr φ (c + u) (mem_univ _)).comp_analyticAt (f := fun z ↦ φ (r z))
      (g := fun z ↦ c + z) (analyticAt_const.add analyticAt_id),
    fun u h φ ↦ AnalyticAt.fun_comp (f := fun z ↦ c + z) (h φ) (analyticAt_const.add analyticAt_id)⟩
  have hy : ∀ᶠ x in 𝓝[≠] x₀, ∀ y, IsRegularAt r y → IsRegularAt r (x + y) →
      yangBaxterTriple ℂ (r x) (r (x + y)) (r y) = 0 := h.mono fun x hx y hy hxy ↦
    eq_zero_of_eventually (f := fun y ↦ yangBaxterTriple ℂ (r x) (r (x + y)) (r y))
      (yangBaxterTriple_apply.1 (hc _).1 (hs _).1 hr) hx
      (yangBaxterTriple_apply.2 _ ((hc _).2 _) ((hs _).2 _ hxy) hy)
  refine ⟨hr, fun u₁ u₂ u₃ _ _ _ h12 h13 h23 ↦ ?_⟩
  dsimp only
  rw [sum_commutators_eq_tripleLegs]
  refine (congrArg tripleLegs (?_ : yangBaxterTriple ℂ (r (u₁ - u₂)) (r (u₁ - u₃)) (r (u₂ - u₃)) =
    0)).trans (map_zero _)
  rw [show u₁ - u₃ = u₂ - u₃ + (u₁ - u₂) by ring] at h13 ⊢
  refine eq_zero_of_eventually (z₀ := x₀)
    (f := fun x ↦ yangBaxterTriple ℂ (r x) (r (u₂ - u₃ + x)) (r (u₂ - u₃)))
    (yangBaxterTriple_apply.1 hr (hs _).1 (hc _).1) ?_
    (yangBaxterTriple_apply.2 _ h12 ((hs _).2 _ h13) ((hc _).2 _))
  have ht : Tendsto (fun x ↦ u₂ - u₃ + x) (𝓝[≠] x₀) (𝓝[≠] (u₂ - u₃ + x₀)) :=
    Filter.map_add_left_nhdsNE.le
  filter_upwards [hy, ht.eventually ((eventually_isRegularAt _).2 hr)] with x hx hx'
  rw [add_comm] at hx' ⊢
  exact hx _ h23 hx'

/-- A meromorphic map that is holomorphically equivalent to a solution is a solution. -/
theorem isDifferenceYangBaxterSolution_of_isHolomorphicallyEquivalent [IsKilling ℂ g]
    {r r' : ℂ → g ⊗[ℂ] g} (hr : IsDifferenceYangBaxterSolution r univ)
    (hr' : IsMeromorphicMapOn r' univ) (h : IsHolomorphicallyEquivalent r r') :
    IsDifferenceYangBaxterSolution r' univ := by
  obtain ⟨c, μ, φ, -, hμ, -, he⟩ := h
  have hgood : ∀ z₀, ∀ᶠ z in 𝓝[≠] z₀, IsRegularAt r' z ∧ IsRegularAt r (μ * z) := fun z₀ ↦ by
    have ht : Tendsto (fun z ↦ μ * z) (𝓝[≠] z₀) (𝓝[≠] (μ * z₀)) :=
      ((Homeomorph.mulLeft₀ μ hμ).map_punctured_nhds_eq z₀).le
    exact ((eventually_isRegularAt z₀).2 hr').and
      (ht.eventually ((eventually_isRegularAt _).2 hr.1))
  refine isDifferenceYangBaxterSolution_of_eventually hr' (x₀ := 0) (y₀ := 0) ?_
  filter_upwards [hgood 0] with x hx
  have ht : Tendsto (fun y ↦ x + y) (𝓝[≠] 0) (𝓝[≠] (x + 0)) := Filter.map_add_left_nhdsNE.le
  filter_upwards [hgood 0, ht.eventually (hgood _)] with y hy hxy
  have h12 := he (x + y) y (by simpa using hx.1) (by simpa using hx.2)
  have h13 := he (x + y) 0 (by simpa using hxy.1) (by simpa using hxy.2)
  have h23 := he y 0 (by simpa using hy.1) (by simpa using hy.2)
  have h0 := (sum_commutators_eq_zero_iff _ _ _).1 (hr.2 (μ * (x + y)) (μ * y) 0 (mem_univ _)
    (mem_univ _) (mem_univ _) (by simpa [← mul_sub] using hx.2) (by simpa using hxy.2)
    (by simpa using hy.2))
  simp only [← mul_sub, add_sub_cancel_right, sub_zero] at h12 h13 h23 h0
  have hsmul : ∀ a b d : g ⊗[ℂ] g, yangBaxterTriple ℂ (c • a) (c • b) (c • d) =
      (c * c) • yangBaxterTriple ℂ a b d := fun a b d ↦ by simp [yangBaxterTriple, smul_smul]
  have hlie : ∀ u (x y : g),
      (φ u : g →ₗ[ℂ] g) ⁅x, y⁆ = ⁅(φ u : g →ₗ[ℂ] g) x, (φ u : g →ₗ[ℂ] g) y⁆ := fun u ↦ (φ u).map_lie
  rw [h12, h13, h23, hsmul, yangBaxterTriple_map (hlie _) (hlie _) (hlie _), h0, map_zero,
    smul_zero]

end Generic

end SharedLemmas.Trigonometric
