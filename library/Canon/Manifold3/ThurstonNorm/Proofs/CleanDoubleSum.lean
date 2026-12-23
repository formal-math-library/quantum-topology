/-
The double sum of a transverse pair as a clean level in a fibred class.
-/
import Canon.Lemmas.CircleFibration.RegularFibre
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.Topology.CircleClass
import Canon.Manifold3.ThurstonNorm.Proofs.CleanLevels.BoundaryLevels
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSumBound
import Canon.Manifold3.ThurstonNorm.Proofs.FibreEuler

/-!
# The double sum as a level in a fibred class

Let a transverse pair without pieces of positive weight have fibres of complexities `a` and `b`,
and let the product of their classes be that of a forward map and have norm `a + b`. For small
windows the product of the two steps differs from the forward map by the exponential of a real
function and its regular level over `-1` has at most the complexity of the fibre. So either a piece
of the level of complexity zero is null, or every lift of the level to a simply connected cover is
a retract.

## Main results

* `Manifold3.exists_cleanLevels_doubleSum`
* `Manifold3.exists_jump_or_isRetractOf_doubleSum`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff Real

universe u

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [T2Space N]
  [CompactSpace N] [ConnectedSpace N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
  (o : Manifold.Orientation (𝓡∂ 3) N) {f g : C(N, Circle)} (hfg : Circle.IsTransversePair f g)
  (hr : IsPieceReduced f g) (hr' : IsPieceReduced g f) {a b : ℕ}
  (ha : Surface.HasChiMinus ↥(f ⁻¹' {1}) a) (hb : Surface.HasChiMinus ↥(g ⁻¹' {1}) b)
  {G : C(N, Circle)} (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ))
  {v : (x : N) → TangentSpace (𝓡∂ 3) x}
  (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
  (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
  (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) G x (v x))
  {α β : FundamentalGroup N x₀ →* Multiplicative ℤ}
  (hα : ∀ γ : FundamentalGroup N x₀,
    Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = α γ)
  (hβ : ∀ γ : FundamentalGroup N x₀,
    Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = β γ)
  (hGw : ∀ γ : FundamentalGroup N x₀,
    Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = (α * β) γ)
  (hnorm : thurstonNormOfHom (α * β) = ((a + b : ℕ) : ℕ∞))
include o hfg hr hr' ha hb hG hv htan hpos hα hβ hGw hnorm

/-- **The double sum is a level in the class of the forward map.**  For small windows the product
of the steps of the two maps and the forward map satisfy the hypotheses of the clean levels: a
cover by the fibre cut into pieces of one type, a real difference, a collar over `-1`, and pieces of
at most the complexity of the fibre, which is `a + b`. -/
theorem exists_cleanLevels_doubleSum :
    ∃ ε > (0 : ℝ), ∀ (w : ℝ) (hw : 0 < w) (hw' : w < 1 / 2), w < ε →
      ∃ (b₀ : Circle) (q : C(ℝ × ↥(G ⁻¹' {b₀}), N)) (d g₀ n₀ : ℕ)
        (X : Fin d → Set ↥(G ⁻¹' {b₀})) (L : C(N, ℝ)) (U : Set Circle) (k : ℕ)
        (C : Fin k →
          Set ↥(((Circle.stepMap hw hw').comp g * (Circle.stepMap hw hw').comp f) ⁻¹' {-1}))
        (g' n' : Fin k → ℕ),
        IsCoveringMap q ∧ (∀ x, G (q x) = b₀ * Circle.exp x.1) ∧
        (∀ s y y', q (s, y) = q (s, y') → y = y') ∧
        (∀ x s, G x = b₀ * Circle.exp s → ∃ y, q (s, y) = x) ∧
        (∀ i, IsOpen (X i)) ∧ Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ⋃ i, X i = univ ∧
        (∀ i, Surface.IsOfType (X i) g₀ n₀ 0) ∧ d * Surface.chiMinusOfType g₀ n₀ = a + b ∧
        (∀ x, ((Circle.stepMap hw hw').comp g * (Circle.stepMap hw hw').comp f) x =
          G x * Circle.exp (L x)) ∧
        IsOpen U ∧ (-1 : Circle) ∈ U ∧
        (∃ e : ↥(((Circle.stepMap hw hw').comp g * (Circle.stepMap hw hw').comp f) ⁻¹' U) ≃ₜ
            ↥U × ↥(((Circle.stepMap hw hw').comp g * (Circle.stepMap hw hw').comp f) ⁻¹' {-1}),
          ∀ x, ((e x).1 : Circle) =
            ((Circle.stepMap hw hw').comp g * (Circle.stepMap hw hw').comp f) x) ∧
        (∀ j, IsOpen (C j)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ j, C j = univ ∧
        (∀ j, Surface.IsOfType (C j) (g' j) (n' j) 0) ∧
        ∑ j, Surface.chiMinusOfType (g' j) (n' j) ≤ d * Surface.chiMinusOfType g₀ n₀ := by
  have : Nonempty N := ⟨x₀⟩
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨ε, hε, hbound⟩ :=
    exists_regular_hasChiMinus_stepMap_mul_le o hfg.symm hr' hr hb ha
  refine ⟨ε, hε, fun w hw hw' hwε => ?_⟩
  obtain ⟨hreg, hle⟩ := hbound w hw hw' hwε
  set h : C(N, Circle) := (Circle.stepMap hw hw').comp g * (Circle.stepMap hw hw').comp f
  have hh : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (h y : ℂ) :=
    Circle.contMDiff_mul (Circle.contMDiff_stepMap_comp hw hw' hfg.contMDiff_right)
      (Circle.contMDiff_stepMap_comp hw hw' hfg.contMDiff_left)
  obtain ⟨q, hq, hqf, -, hqi, hqs⟩ := Topology.CircleBundle.exists_cover_of_bundle G
    (Circle.exists_trivialization_of_angularSpeed_pos hG hv htan hpos) (G x₀)
  obtain ⟨d, g₀, n₀, X, hXo, hXd, hXu, hXt, -, hd⟩ :=
    exists_fibre_pieces o hG hv htan hpos hGw
  have hdab : d * Surface.chiMinusOfType g₀ n₀ = a + b := by
    exact_mod_cast hd.symm.trans hnorm
  -- the product of the steps is in the class of the forward map
  obtain ⟨L, hL⟩ : ∃ L : C(N, ℝ), ∀ x, h x = G x * Circle.exp (L x) := by
    have hwn : ∀ z (δ : FundamentalGroup Circle z),
        Circle.windingNumber z δ = Circle.fundamentalGroupEquiv z δ :=
      Circle.ofAdd_round_monodromy_exp
    have hh' : ∀ γ : FundamentalGroup N x₀,
        Circle.windingNumber (h x₀) (FundamentalGroup.map h x₀ γ) = (α * β) γ := fun γ => by
      rw [Circle.windingNumber_mul_apply,
        Circle.windingNumber_eq_of_homotopic_maps (Circle.homotopic_stepMap_comp hw hw' g),
        Circle.windingNumber_eq_of_homotopic_maps (Circle.homotopic_stepMap_comp hw hw' f),
        hβ, hα, MonoidHom.mul_apply, mul_comm]
    obtain ⟨L, hL⟩ := Circle.exists_lift_of_forall_map_eq_one (h * G⁻¹) x₀ fun γ => by
      apply (Circle.fundamentalGroupEquiv ((h * G⁻¹) x₀)).injective
      rw [Circle.fundamentalGroupEquiv_map_mul, Circle.fundamentalGroupEquiv_map_inv', ← hwn,
        ← hwn, hh' γ, hGw γ, mul_inv_cancel, map_one]
    refine ⟨L, fun x => ?_⟩
    rw [hL x]
    exact (mul_inv_cancel_comm_assoc _ _).symm
  obtain ⟨U, e, hU, hp, he⟩ := Circle.exists_homeomorph_prod_of_regular hh (-1) hreg
  obtain ⟨c, hc⟩ := Circle.exists_hasChiMinus_fibre o hh (-1) hreg
  have hc_le := hle c hc
  obtain ⟨k, C, g', n', hCo, hCd, hCu, hCt, rfl⟩ := hc
  exact ⟨G x₀, q, d, g₀, n₀, X, L, U, k, C, g', n', hq, hqf, hqi, hqs, hXo, hXd, hXu, hXt, hdab,
    hL, hU, hp, ⟨e, he⟩, hCo, hCd, hCu, hCt, by omega⟩

/-- **A null piece or retracting levels.**  For small windows either a piece of the double sum of
complexity zero is null, the jump going up to the side where the imaginary part of the product of
the steps is negative, or every level of the height of weights one and one over the values
`c + 1/2` in a simply connected cover is a retract and meets each component of the boundary,
a plane, in a retract of it. -/
theorem exists_jump_or_isRetractOf_doubleSum (hab : 0 < a + b) :
    ∃ ε > (0 : ℝ), ∀ (w : ℝ) (hw : 0 < w) (hw' : w < 1 / 2), w < ε →
      (∃ (T : Set N) (g₁ n₁ : ℕ) (s : N → ℤ), Surface.IsOfType ↥T g₁ n₁ 0 ∧
        Surface.chiMinusOfType g₁ n₁ = 0 ∧ IsConnected T ∧ IsCompact T ∧
        (∃ W, IsOpen W ∧
          T = {x | Circle.stepMap hw hw' (g x) * Circle.stepMap hw hw' (f x) = -1} ∩ W) ∧
        (∀ x ∉ T, ∀ᶠ y in 𝓝 x, s y = s x) ∧
        ∀ x ∈ T, ∀ᶠ y in 𝓝 x, s y = s x +
          if ((Circle.stepMap hw hw' (g y) * Circle.stepMap hw hw' (f y) : Circle) : ℂ).im < 0
          then 1 else 0) ∨
      ∀ (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X] (π' : X → N),
        IsCoveringMap π' → ∀ τ : C(X, ℝ × ℝ),
        (∀ x, Circle.exp (2 * π * (τ x).1) = g (π' x)) →
        (∀ x, Circle.exp (2 * π * (τ x).2) = f (π' x)) → ∀ c : ℤ,
          SimplyConnectedSpace ↥{x | Topology.Grid.heightFn τ hw hw' 1 1 x = c + 1 / 2} ∧
          {x | Topology.Grid.heightFn τ hw hw' 1 1 x = c + 1 / 2}.IsRetractOf univ ∧
          ∀ x₁, π' x₁ ∈ (𝓡∂ 3).boundary N →
            Nonempty (↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) ≃ₜ ℝ × ℝ) ∧
            (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ ∩
              {x | Topology.Grid.heightFn τ hw hw' 1 1 x = c + 1 / 2}).IsRetractOf
                (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  obtain ⟨ε, hε, hdata⟩ :=
    exists_cleanLevels_doubleSum o hfg hr hr' ha hb hG hv htan hpos hα hβ hGw hnorm
  refine ⟨ε, hε, fun w hw hw' hwε => ?_⟩
  obtain ⟨b₀, q, d, g₀, n₀, X, L, U, k, C, g', n', hq, hqf, hqi, hqs, hXo, hXd, hXu, hXt, hd, hL,
    hU, hp, ⟨e, he⟩, hCo, hCd, hCu, hCt, hsum⟩ := hdata w hw hw' hwε
  have hχ : 0 < Surface.chiMinusOfType g₀ n₀ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hd
    omega
  by_cases hclean : ∀ j, Surface.chiMinusOfType (g' j) (n' j) ≠ 0
  · refine Or.inr fun X _ _ π' hπ τ hτg hτf c => ?_
    let Λ : C(X, ℝ) :=
      ⟨fun x => 2 * π * (Topology.Grid.heightFn τ hw hw' 1 1 x - (c + 1 / 2)), by fun_prop⟩
    have hΛ : ∀ x, ((Circle.stepMap hw hw').comp g * (Circle.stepMap hw hw').comp f) (π' x) =
        -1 * Circle.exp (Λ x) := fun x => by
      show Circle.stepMap hw hw' (g (π' x)) * Circle.stepMap hw hw' (f (π' x)) = _
      rw [← hτg, ← hτf, Circle.stepMap_exp, Circle.stepMap_exp, ← Circle.exp_add,
        show Λ x = 2 * π * (Topology.Grid.step w (τ x).1) + 2 * π * Topology.Grid.step w (τ x).2 -
            (π + (c : ℤ) * (2 * π)) by
          show 2 * π * (Topology.Grid.heightFn τ hw hw' 1 1 x - (c + 1 / 2)) = _
          simp [Topology.Grid.heightFn]
          ring,
        Circle.exp_sub, Circle.exp_add π, Circle.exp_eq_one.2 ⟨c, rfl⟩, mul_one,
        show Circle.exp π = -1 from Circle.ext (by
          rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one]; exact Complex.exp_pi_mul_I),
        mul_div_cancel]
    have hlev : {x | Topology.Grid.heightFn τ hw hw' 1 1 x = c + 1 / 2} = {x | Λ x = 0} := by
      ext x
      show _ ↔ 2 * π * (_ - _) = 0
      rw [mul_eq_zero, sub_eq_zero]
      simp [Real.pi_ne_zero]
    rw [hlev]
    have hχ' : 2 < 2 * g₀ + n₀ := by unfold Surface.chiMinusOfType at hχ; omega
    obtain ⟨h1, h2⟩ := CleanLevels.isRetractOf_liftLevel hq hqf hqi hqs hXo hXd hXu hXt hL hU hp he
      hCo hCd hCu hCt hsum hχ' hclean hπ hΛ Circle.exp_zero
    refine ⟨h1, h2, fun x₁ hx₁ => ?_⟩
    obtain ⟨h3, -, -, h4⟩ := CleanLevels.isRetractOf_boundary_liftLevel hq hqf hqi hqs hXo hXd hXu
      hXt hL hU hp he hCo hCd hCu hCt hsum hχ' hclean hπ hΛ Circle.exp_zero hx₁
    exact ⟨h3, h4⟩
  · push Not at hclean
    obtain ⟨j, hj⟩ := hclean
    obtain ⟨s, hs, hjump⟩ := CleanLevels.exists_jump_of_chiMinusOfType_eq_zero hq hqf hqi hqs hXo
      hXd hXu hXt hL hU hp he hCo hCd hCu hCt hsum hχ hj
    refine Or.inl ⟨_, g' j, n' j, s,
      (hCt j).of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage (C j)), hj, ?_, ?_, ?_, hs,
      fun x hx => (hjump x hx).mono fun y hy => hy.trans ?_⟩
    · have := (hCt j).connectedSpace
      exact (isConnected_iff_connectedSpace.2 inferInstance).image _
        continuous_subtype_val.continuousOn
    · have := (hCt j).compactSpace
      exact (isCompact_iff_compactSpace.2 inferInstance).image continuous_subtype_val
    · obtain ⟨W, hW, hWC⟩ := isOpen_induced_iff.1 (hCo j)
      exact ⟨W, hW, by rw [← hWC, Subtype.image_preimage_coe]; rfl⟩
    · refine congrArg (s x + ·) (if_congr ?_ rfl rfl)
      rw [div_neg, div_one, Circle.coe_neg, Complex.neg_im, neg_pos]
      rfl

end Manifold3

end
