/-
The exchanges in the square of a surgery on a binding and one on a knot of infinite order.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SquareSystems
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.FreeSides

/-!
# Exchanges in the square of two surgeries

Two disjoint knots of a based three-manifold are surgered, in both orders.  The angle of the tube of
the first one extends to both manifolds in which it is surgered, as for a binding, and the second
one has infinite order.  Then the exchanges of a circle for a meridian of the first knot are
null-homologous, and those of a circle for a meridian of the second one are exchanges of linearly
independent circles.

## Main results

* `RefinedNotions.IsSurgerySquare.isNullExchange_and_isFreeExchange`: the exchanges.
-/

open Set Filter Function Canon FloerAnalysis FloerAnalysis.BDC Bruschlinsky
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open BasedSurface GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace RefinedNotions

variable {X X₁ X₂ Z : BasedThreeManifold} {K C : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {S : Knot.Tube C} {C₁ : Knot.Link (𝓡 3) X₁.carrier 1} {S₁ : Knot.Tube C₁}
  {K₂ : Knot.Link (𝓡 3) X₂.carrier 1} {T₂ : Knot.Tube K₂}

/-- **The exchanges of two surgeries**, on a knot the angle of which extends and on one of infinite
order: those of the first kind are null-homologous, those of the second kind are exchanges of
linearly independent circles. -/
theorem IsSurgerySquare.isNullExchange_and_isFreeExchange {E₁ : DualTube X X₁ T}
    {E₂ : DualTube X X₂ S} {E₃ : DualTube X₁ Z S₁} {E₄ : DualTube X₂ Z T₂}
    (Q : IsSurgerySquare E₁ E₂ E₃ E₄) (D : LinkSide T S) {f : X.carrier → ℝ}
    (hD : D.side.IsBelow f (T.closedTube ∪ S.closedTube))
    (hfT : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hfS : ∀ x, levelFn S x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn S y)
    (hT : X.basepoint ∉ T.closedTube) (hS : X.basepoint ∉ S.closedTube) (hE₁ : HasTubeAngle E₁)
    (hE₄ : HasTubeAngle E₄) (hC : HasInfiniteCore C) {F : BasedSurface} {i : C(F, X.carrier)}
    {i₁ : C(F, X₁.carrier)} {i₂ : C(F, X₂.carrier)} {i₃ : C(F, Z.carrier)}
    (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) (hr : range i = frontier D.side.carrier)
    (hp : i F.point = X.basepoint) (h₁ : ∀ x, E₁.toBase (i₁ x) = i x)
    (h₂ : ∀ x, E₂.toBase (i₂ x) = i x) (h₃ : ∀ x, E₃.toBase (i₃ x) = i₁ x)
    (u : ∀ x, i x ∈ D.side.carrierᶜ) (u₁ : ∀ x, i₁ x ∈ (E₁.toBase ⁻¹' D.side.carrier)ᶜ)
    (u₂ : ∀ x, i₂ x ∈ (E₂.toBase ⁻¹' D.side.carrier)ᶜ)
    (u₃ : ∀ x, i₃ x ∈ (E₃.toBase ⁻¹' (E₁.toBase ⁻¹' D.side.carrier))ᶜ)
    (v : ∀ x, i₃ x ∈ closure (E₃.toBase ⁻¹' (E₁.toBase ⁻¹' D.side.carrier)))
    {P M M' R : BodyPair F} (hPl : P.lower = dyingLoops i₃ v) (hP : P.upper = dyingLoops i₃ u₃)
    (hM : M.upper = dyingLoops i₁ u₁) (hM' : M'.upper = dyingLoops i₂ u₂)
    (hR : R.upper = dyingLoops i u) (g₁ : IsUpperExchange P M) (g₂ : IsUpperExchange M R)
    (g₁' : IsUpperExchange P M') (g₂' : IsUpperExchange M' R) :
    (IsFreeExchange P M ∧ IsNullExchange M R) ∧ IsNullExchange P M' ∧ IsFreeExchange M' R := by
  obtain ⟨g, μ, ν, b, -, s₀, s₁, s₂, s₃, hμ, hν⟩ :=
    Q.exists_systems D hD hfT hfS hT hS hi hr hp h₁ h₂ h₃ u u₁ u₂ u₃
  obtain ⟨θ₁, hθ₁⟩ := hE₁
  obtain ⟨θ₃, hθ₃⟩ := hE₄
  obtain ⟨c, hc, θ, hθ⟩ := hC.exists_degree_ne_zero S
  -- the side and its closure are off the tubes
  have hTU : Disjoint T.closedTube (closure D.side.carrier) ∧
      Disjoint S.closedTube (closure D.side.carrier) := by
    obtain ⟨-, -, -, -, h⟩ := hD
    exact ⟨disjoint_left.2 fun x hx => h x (.inl hx) fun h => hT (h ▸ hx),
      disjoint_left.2 fun x hx => h x (.inr hx) fun h => hS (h ▸ hx)⟩
  have hS₁ : Disjoint S₁.closedTube (closure (E₁.toBase ⁻¹' D.side.carrier)) := by
    rw [DualTube.closure_preimage E₁ hTU.1]
    refine disjoint_left.2 fun y hy => disjoint_left.1 hTU.2 ?_
    rwa [mem_closedTube_iff_levelFn, levelFn_toBase E₁ Q.toBase_second,
      ← mem_closedTube_iff_levelFn]
  have c₃ : ContinuousOn E₃.toBase (closure (E₃.toBase ⁻¹' (E₁.toBase ⁻¹' D.side.carrier))) :=
    fun y hy => (E₃.contMDiffAt_toBase y (DualTube.notMem_core E₃ fun h => disjoint_left.1 hS₁ h
      ((DualTube.closure_preimage E₃ hS₁).le hy))).continuousAt.continuousWithinAt
  have c₁ : ContinuousOn E₁.toBase (closure (E₁.toBase ⁻¹' D.side.carrier)) :=
    fun y hy => (E₁.contMDiffAt_toBase y (DualTube.notMem_core E₁ fun h => disjoint_left.1 hTU.1 h
      ((DualTube.closure_preimage E₁ hTU.1).le hy))).continuousAt.continuousWithinAt
  have h₄ : ∀ x, E₄.toBase (i₃ x) = i₂ x := fun x => E₂.toBase.injective <| by
    have hx : E₁.toBase (E₃.toBase (i₃ x)) = i x := by rw [h₃, h₁]
    have hx' : i x ∈ closure D.side.carrier := frontier_subset_closure (hr ▸ mem_range_self x)
    rw [Q.toBase_eq _ fun h => h.elim (fun h => disjoint_left.1 hTU.1
      (DualTube.range_subset_closedTube T h) (hx ▸ hx')) fun h => disjoint_left.1 hTU.2
        (DualTube.range_subset_closedTube S h) (hx ▸ hx'), hx, h₂]
  -- degrees of the classes
  have hdeg : ∀ {φ : C(F, Circle)}, (∀ r, φ (μ 0 r) = Circle.exp (2 * π * r)) →
      IsUnit (degree (curveMap (μ 0)) (cls φ)) := fun {φ} hφ => by
    have e : φ.comp (curveMap (μ 0)) = ContinuousMap.id Circle := ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      refine (congrArg φ (curveMap_exp _ t)).trans ((hφ _).trans ?_)
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      rfl
    rw [degree_cls, e, Circle.degree_id]
    exact isUnit_one
  have hw : 1 < √(1 + D.level) := Real.lt_sqrt_of_sq_lt (by linarith [D.level_pos])
  have hz : ∀ z : Circle, 1 < ‖√(1 + D.level) • (z : ℂ)‖ ∧
      √(1 + D.level) • (z : ℂ) / ‖√(1 + D.level) • (z : ℂ)‖ = z := fun z => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact ⟨hw, by
      rw [Complex.real_smul, mul_div_cancel_left₀ _ (by exact_mod_cast (by positivity))]⟩
  have d₁ := hdeg (φ := θ₁.comp i₁) fun r => Circle.ext
    ((hθ₁ _ _ _ ((h₁ _).trans (hμ r)) (hz _).1).trans (hz _).2)
  have d₃ := hdeg (φ := θ₃.comp i₃) fun r => Circle.ext ((hθ₃ _ _ _ ((h₄ _).trans
    (E₂.toBase.injective ((h₂ _).trans ((hμ r).trans (Q.toBase_first _).symm)))) (hz _).1).trans
      (hz _).2)
  have d₀ : degree (curveMap (ν 1)) (cls (θ.comp i)) ≠ 0 := by
    rw [degree_cls]
    have h := homotopic_of_apply_exp S (.id _) (fun _ => rfl) hc (γ := i.comp (curveMap (ν 1)))
      (y := -D.parallel 1) (w := √(1 + D.level) • (Circle.exp (D.parallel 1) : ℂ)) fun t => by
        refine (congrArg i (curveMap_exp _ t)).trans ((hν _).trans ?_)
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
        rfl
    exact Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl θ).comp h) ▸ hθ
  -- the classes die in the handlebodies
  have l₀ : ∀ L ∈ P.lower.windings, L (cls (θ.comp i)) = 0 := fun L hL =>
    apply_cls_eq_zero v (θ := fun y => θ (E₁.toBase (E₃.toBase y)))
      (θ.continuous.comp_continuousOn (c₁.comp c₃ fun y hy =>
        (DualTube.closure_preimage E₃ hS₁).le hy)) (fun x => congrArg θ (by rw [h₃, h₁])) (hPl ▸ hL)
  have r₀ : ∀ L ∈ R.upper.windings, L (cls (θ.comp i)) = 0 := fun L hL =>
    apply_cls_eq_zero u θ.continuous.continuousOn (fun _ => rfl) (hR ▸ hL)
  have n₂ : IsNullExchange M R := ⟨g₂, by
    rw [g₁.lower_eq, hM, hR]
    exact windings_le_sup_of_dual P.exists_lower s₁ s₀ (j := 0) (Fin.cases (absurd rfl)
      fun _ _ => rfl) (fun L hL => apply_cls_eq_zero v (θ := fun y => θ₁ (E₃.toBase y))
        (θ₁.continuous.comp_continuousOn c₃) (fun x => congrArg θ₁ (h₃ x).symm) (hPl ▸ hL))
      (fun L hL => apply_cls_eq_zero u₁ θ₁.continuous.continuousOn (fun _ => rfl) hL) d₁⟩
  have m₀ : ∀ L ∈ M.upper.windings, L (cls (θ.comp i)) = 0 := fun L hL => by
    obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 (n₂.windings_le hL)
    rw [LinearMap.add_apply, l₀ A (g₁.lower_eq ▸ hA), r₀ B hB.2, add_zero]
  have hj : ∀ {a : SimpleClosedCurve (𝓡 2) F} (k : Fin (g + 2)), k ≠ 1 →
      ((Fin.cons a (Fin.cons (ν 1) b) : Fin (g + 2) → SimpleClosedCurve (𝓡 2) F) k).range =
        ((Fin.cons a (Fin.cons (μ 1) b) : Fin (g + 2) → SimpleClosedCurve (𝓡 2) F) k).range :=
    Fin.cases (fun _ => rfl) (Fin.cases (absurd rfl) fun _ _ => rfl)
  refine ⟨⟨⟨g₁, ?_⟩, n₂⟩, ⟨g₁', ?_⟩, g₂', ?_⟩
  · rw [hP, hM]
    exact inf_windings_le_of_degree_ne_zero s₃ s₁ (j := 1) hj l₀ (hM ▸ m₀) d₀
  · rw [hP, hM']
    exact windings_le_sup_of_dual P.exists_lower s₃ s₂ (j := 0) (Fin.cases (absurd rfl)
      fun _ _ => rfl) (fun L hL => apply_cls_eq_zero v θ₃.continuous.continuousOn (fun _ => rfl)
        (hPl ▸ hL)) (fun L hL => apply_cls_eq_zero u₃ θ₃.continuous.continuousOn (fun _ => rfl) hL)
      d₃
  · rw [g₁'.lower_eq, hM', hR]
    exact inf_windings_le_of_degree_ne_zero s₂ s₀ (j := 1) hj l₀ (hR ▸ r₀) d₀

end RefinedNotions

end
