/-
Stokes' theorem for forms on pairs of points with one point on a seam.
-/
import Canon.Lemmas.Supplements.BVBFV.SeamExtension
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.Manifold.Integral.BoundaryParts
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# The seam as a boundary term

For a smooth form `κ` on pairs of points with the boundary conditions of a propagator the integral
of its extension over the seam is the integral over pairs of points of its differential.

## Main results

* `Supplements.extensionIntegralA_eq_pairing`, `Supplements.extensionIntegralB_eq_pairing`
-/

open scoped Manifold ContDiff Topology
open BVBFV Manifold Manifold.LocalCohomology Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

/-- The integral of a product after exchanging the first two of three factors. -/
theorem integral_wedgeForms_left_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] [CompactSpace X] (o : Orientation I X) {i j k : ℕ}
    (h : i + (j + k) = finrank ℝ E) (a : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ)
    (b : (x : X) → TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ)
    (c : (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    integral I o (wedgeForms a (wedgeForms b c)) =
      (-1 : ℝ) ^ (i * j) * integral I o (wedgeForms b (wedgeForms a c)) := by
  rw [← integral_castForm o (Nat.add_assoc i j k).symm, ← wedgeForms_assoc, wedgeForms_comm a b,
    wedgeForms_smul_left, integral_smul_form _ _ _ (by omega), wedgeForms_castForm_left,
    integral_castForm, wedgeForms_assoc, integral_castForm]

/-- The pull-back by a composition is zero where that by the second map is. -/
theorem pullback_comp_eq_zero {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace H X] [ChartedSpace H' Y] [ChartedSpace H'' Z] {f : X → Y} {g : Y → Z} {x : X}
    (hg : MDifferentiableAt I' I'' g (f x)) (hf : MDifferentiableAt I I' f x) {k : ℕ}
    {θ : (z : Z) → TangentSpace I'' z [⋀^Fin k]→L[ℝ] ℝ} (h : pullback I' I'' g θ (f x) = 0) :
    pullback I I'' (g ∘ f) θ x = 0 := by
  rw [BoundaryKernel.pullback_comp_apply hg hf]
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [pullback_apply, h]
  rfl

variable {n : ℕ}

section Stokes

variable {P : PolarisedManifold n} {q p : ℕ} {κ : P.PairForm n}
  {u : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
  {v : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}

/-- The differential of a form against a product of closed forms. -/
theorem pairing_extDeriv_externalWedge
    (hκ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) κ) (hu : IsSmoothForm (𝓡∂ (n + 1)) u)
    (hud : extDeriv (𝓡∂ (n + 1)) u = 0) (hv : IsSmoothForm (𝓡∂ (n + 1)) v)
    (hvd : extDeriv (𝓡∂ (n + 1)) v = 0) (hqp : q + p = n + 1) :
    pairing (P.orientation.prod P.orientation)
        (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) κ) (externalWedge u v) =
      integral ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.orientation.prod P.orientation)
        (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (wedgeForms κ (externalWedge u v))) := by
  have h0 : ∀ x, externalWedge (extDeriv (𝓡∂ (n + 1)) u) v x = 0 := fun x => by
    rw [hud, externalWedge]
    exact BoundaryKernel.wedgeForms_eq_zero_left (congrFun (pullback_zero _) x)
  have h1 : ∀ x, externalWedge u (extDeriv (𝓡∂ (n + 1)) v) x = 0 := fun x => by
    rw [hvd, externalWedge]
    exact BoundaryKernel.wedgeForms_eq_zero_right (congrFun (pullback_zero _) x)
  have h2 : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (externalWedge u v) = 0 := by
    rw [extDeriv_externalWedge hu hv]
    funext x
    refine ContinuousAlternatingMap.ext fun w => ?_
    show castForm (Nat.add_right_comm q 1 p) _ x w + (-1 : ℝ) ^ q •
      externalWedge u (extDeriv (𝓡∂ (n + 1)) v) x w = 0
    rw [castForm_apply, h0, h1]
    simp
  rw [integral_extDeriv_wedgeForms _ (by simp; omega) hκ (isSmoothForm_externalWedge hu hv), h2,
    BoundaryKernel.integral_eq_zero _ (fun x =>
      BoundaryKernel.wedgeForms_eq_zero_right (β := 0) rfl), mul_zero, add_zero, pairing]

/-- A slice of a form in the second point restricts to a map into the second factor as the form
restricts to the product map. -/
theorem pullback_sliceRight {m a l : ℕ} (h : a + l = m) {Θ : P.PairForm m} {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] {f : S → P.M}
    (hf : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ f) (x : P.M)
    (w : Fin a → TangentSpace (𝓡∂ (n + 1)) x) {y : S}
    (h0 : pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id f) Θ
      (x, y) = 0) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) f (sliceRight Θ h x w) y = 0 := by
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [pullback_apply, sliceRight_apply]
  refine Eq.trans ?_ (DFunLike.congr_fun h0 (elimVectors h w u))
  rw [pullback_apply]
  refine congrArg (Θ (x, f y)) (funext fun i => ?_)
  rw [mfderiv_prodMap mdifferentiableAt_id (hf.mdifferentiable (by simp) y), mfderiv_id]
  simp only [elimVectors]
  rcases (ContinuousAlternatingMap.appendSlots h).symm i with b | b
  · exact Prod.ext rfl ((mfderiv (𝓡 n) (𝓡∂ (n + 1)) f y).map_zero).symm
  · exact Prod.ext rfl rfl

/-- A slice of a form in the first point restricts to a map into the first factor as the form
restricts to the product map. -/
theorem pullback_sliceLeft {m a l : ℕ} (h : a + l = m) {Θ : P.PairForm m} {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] {f : S → P.M}
    (hf : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ f) (x : P.M)
    (w : Fin l → TangentSpace (𝓡∂ (n + 1)) x) {y : S}
    (h0 : pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map f id) Θ
      (y, x) = 0) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) f (sliceLeft Θ h x w) y = 0 := by
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [pullback_apply, sliceLeft_apply]
  refine Eq.trans ?_ (DFunLike.congr_fun h0 (elimVectors h u w))
  rw [pullback_apply]
  refine congrArg (Θ (f y, x)) (funext fun i => ?_)
  rw [mfderiv_prodMap (hf.mdifferentiable (by simp) y) mdifferentiableAt_id, mfderiv_id]
  simp only [elimVectors]
  rcases (ContinuousAlternatingMap.appendSlots h).symm i with b | b
  · exact Prod.ext rfl rfl
  · exact Prod.ext ((mfderiv (𝓡 n) (𝓡∂ (n + 1)) f y).map_zero).symm rfl

/-- The product of a form on pairs of points with forms at each of them is zero on a map whose
pull-backs of one of the three are zero. -/
theorem pullback_wedge_externalWedge_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f : X → P.M × P.M} {x : X}
    (h : pullback I ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f κ x = 0 ∨
      pullback I (𝓡∂ (n + 1)) (fun x => (f x).1) u x = 0 ∨
      pullback I (𝓡∂ (n + 1)) (fun x => (f x).2) v x = 0)
    (hf : MDifferentiableAt I ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f x) :
    pullback I ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f (wedgeForms κ (externalWedge u v)) x = 0 := by
  rw [WedgeAlgebra.pullback_wedgeForms, externalWedge, WedgeAlgebra.pullback_wedgeForms]
  rcases h with h | h | h
  · exact BoundaryKernel.wedgeForms_eq_zero_left h
  · refine BoundaryKernel.wedgeForms_eq_zero_right (BoundaryKernel.wedgeForms_eq_zero_left ?_)
    rw [← BoundaryKernel.pullback_comp_apply mdifferentiableAt_fst hf]
    exact h
  · refine BoundaryKernel.wedgeForms_eq_zero_right (BoundaryKernel.wedgeForms_eq_zero_right ?_)
    rw [← BoundaryKernel.pullback_comp_apply mdifferentiableAt_snd hf]
    exact h

end Stokes

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- **The extension over the seam from the first piece** for a smooth form with the boundary
conditions of a propagator: it is the integral of the differential. -/
theorem extensionIntegralA_eq_pairing {κ : P₂.PairForm n}
    (hκ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) κ)
    (h₁ : ∀ z ∈ P₂.aPart, ∀ x, pullback ((𝓡 n).prod (𝓡∂ (n + 1)))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P₂.incl id) κ (z, x) = 0)
    (h₂ : ∀ x, ∀ z ∈ P₂.bPart, pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id P₂.incl) κ (x, z) = 0)
    (u : P₂.closedB q) {a : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    {v : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hv : IsSmoothForm (𝓡∂ (n + 1)) v) (hvd : extDeriv (𝓡∂ (n + 1)) v = 0)
    (hv0 : ∀ z ∈ P₂.aPart, z ∉ range G.seam₂ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl v z = 0)
    (hs : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) v =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) a) (hqp : q + p = n + 1) :
    extensionIntegralA G κ u.1.1 a = pairing (P₂.orientation.prod P₂.orientation)
      (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) κ) (externalWedge u.1.1 v) := by
  have hj := P₂.smooth_incl.comp G.seam₂_spec.1
  have hjd := hj.mdifferentiable (by simp)
  have hi := P₂.smooth_incl.mdifferentiable (by simp)
  have hΘ := WedgeAlgebra.isSmoothForm_wedgeForms hκ (isSmoothForm_externalWedge u.1.2.1 hv)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  have hfin' : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [pairing_extDeriv_externalWedge hκ u.1.2.1 u.2 hv hvd hqp,
    integral_extDeriv_prod_eq_of_slices (i := P₂.incl) (j := P₂.incl ∘ G.seam₂)
      (oP := P₂.boundaryOrientation) (oQ := -G.seamOrientation) (k := n) (l := n)
      P₂.smooth_incl hj hfin.symm hfin.symm hfin'.symm hfin'.symm (by omega) (by omega) hΘ
      (fun y w => P₂.isBoundary.integral_extDeriv_eq P₂.smooth_incl
        (isSmoothForm_sliceLeft hΘ _ y w)) fun x w => ?_]
  · rw [BoundaryKernel.integral_eq_zero _ fun x => pullback_wedge_externalWedge_eq_zero ?_
        ((hi.prodMap mdifferentiable_id) x), Orientation.prod_neg, integral_orientation_neg,
      zero_add, WedgeAlgebra.pullback_wedgeForms, externalWedge, WedgeAlgebra.pullback_wedgeForms,
      ← pullback_comp mdifferentiable_fst (mdifferentiable_id.prodMap hjd),
      ← pullback_comp mdifferentiable_snd (mdifferentiable_id.prodMap hjd),
      integral_wedgeForms_left_comm _ (by simp; omega)]
    · have h : pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) (𝓡∂ (n + 1))
          ((P₂.incl ∘ G.seam₂) ∘ (Prod.snd : P₂.M × G.S → G.S)) v =
          pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) (𝓡∂ (n + 1))
            ((P₁.incl ∘ G.seam₁) ∘ (Prod.snd : P₂.M × G.S → G.S)) a := by
        rw [pullback_comp hjd mdifferentiable_snd, hs, ← pullback_comp
          ((P₁.smooth_incl.comp G.seam₁_spec.1).mdifferentiable (by simp)) mdifferentiable_snd]
      rw [show Prod.snd ∘ Prod.map id (P₂.incl ∘ G.seam₂) = (P₂.incl ∘ G.seam₂) ∘ Prod.snd from rfl,
        h, smul_eq_mul, extensionIntegralA, mul_add, mul_one, pow_add, pow_succ]
      simp only [mul_neg, mul_one, neg_mul, neg_neg, ← mul_assoc]
      rfl
    · by_cases hx : x.1 ∈ P₂.aPart
      · exact Or.inl (h₁ x.1 hx x.2)
      · exact Or.inr (Or.inl (pullback_comp_eq_zero (hi _) mdifferentiableAt_fst (u.1.2.2 _ hx)))
  · rw [P₂.isBoundary.integral_extDeriv_eq P₂.smooth_incl (isSmoothForm_sliceRight hΘ _ x w),
      integral_orientation_neg, pullback_comp hi (G.seam₂_spec.1.mdifferentiable (by simp))]
    refine integral_eq_neg_of_reverses_range G.seam₂_spec.1 G.seam₂_spec.2.1.injective
      G.seam₂_spec.2.2.1 ((isSmoothForm_sliceRight hΘ _ x w).pullback P₂.smooth_incl) fun y hy => ?_
    refine pullback_sliceRight _ P₂.smooth_incl x w (pullback_wedge_externalWedge_eq_zero ?_
      ((mdifferentiable_id.prodMap hi) _))
    by_cases hya : y ∈ P₂.aPart
    · exact Or.inr (Or.inr (pullback_comp_eq_zero (hi _) mdifferentiableAt_snd (hv0 y hya hy)))
    · exact Or.inl (h₂ x y hya)

/-- **The extension over the seam from the second piece** for a smooth form with the boundary
conditions of a propagator: it is the integral of the differential. -/
theorem extensionIntegralB_eq_pairing {κ : P₁.PairForm n}
    (hκ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) κ)
    (h₁ : ∀ z ∈ P₁.aPart, ∀ x, pullback ((𝓡 n).prod (𝓡∂ (n + 1)))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P₁.incl id) κ (z, x) = 0)
    (h₂ : ∀ x, ∀ z ∈ P₁.bPart, pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id P₁.incl) κ (x, z) = 0)
    (v : P₁.closedA p) {b : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {u : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hu : IsSmoothForm (𝓡∂ (n + 1)) u) (hud : extDeriv (𝓡∂ (n + 1)) u = 0)
    (hu0 : ∀ z ∈ P₁.bPart, z ∉ range G.seam₁ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl u z = 0)
    (hs : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) u =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) b) (hqp : q + p = n + 1) :
    extensionIntegralB G κ b v.1.1 = pairing (P₁.orientation.prod P₁.orientation)
      (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) κ) (externalWedge u v.1.1) := by
  have hj := P₁.smooth_incl.comp G.seam₁_spec.1
  have hjd := hj.mdifferentiable (by simp)
  have hi := P₁.smooth_incl.mdifferentiable (by simp)
  have hΘ := WedgeAlgebra.isSmoothForm_wedgeForms hκ (isSmoothForm_externalWedge hu v.1.2.1)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  have hfin' : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [pairing_extDeriv_externalWedge hκ hu hud v.1.2.1 v.2 hqp,
    integral_extDeriv_prod_eq_of_slices (i := P₁.incl ∘ G.seam₁) (j := P₁.incl)
      (oP := G.seamOrientation) (oQ := P₁.boundaryOrientation) (k := n) (l := n)
      hj P₁.smooth_incl hfin.symm hfin.symm hfin'.symm hfin'.symm (by omega) (by omega) hΘ
      (fun x w => ?_) fun y w => P₁.isBoundary.integral_extDeriv_eq P₁.smooth_incl
        (isSmoothForm_sliceRight hΘ _ y w)]
  · rw [BoundaryKernel.integral_eq_zero (P₁.orientation.prod P₁.boundaryOrientation)
        fun x => pullback_wedge_externalWedge_eq_zero ?_ ((mdifferentiable_id.prodMap hi) x),
      smul_zero, add_zero, WedgeAlgebra.pullback_wedgeForms, externalWedge,
      WedgeAlgebra.pullback_wedgeForms,
      ← pullback_comp mdifferentiable_fst (hjd.prodMap mdifferentiable_id),
      ← pullback_comp mdifferentiable_snd (hjd.prodMap mdifferentiable_id),
      integral_wedgeForms_left_comm _ (by simp; omega)]
    · have h : pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1))
          ((P₁.incl ∘ G.seam₁) ∘ (Prod.fst : G.S × P₁.M → G.S)) u =
          pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1))
            ((P₂.incl ∘ G.seam₂) ∘ (Prod.fst : G.S × P₁.M → G.S)) b := by
        rw [pullback_comp hjd mdifferentiable_fst, hs, ← pullback_comp
          ((P₂.smooth_incl.comp G.seam₂_spec.1).mdifferentiable (by simp)) mdifferentiable_fst]
      rw [show Prod.fst ∘ Prod.map (P₁.incl ∘ G.seam₁) id = (P₁.incl ∘ G.seam₁) ∘ Prod.fst from rfl,
        h, extensionIntegralB]
      rfl
    · by_cases hx : x.2 ∈ P₁.aPart
      · exact Or.inr (Or.inr (pullback_comp_eq_zero (hi _) mdifferentiableAt_snd (v.1.2.2 _ hx)))
      · exact Or.inl (h₂ x.1 x.2 hx)
  · rw [P₁.isBoundary.integral_extDeriv_eq P₁.smooth_incl (isSmoothForm_sliceLeft hΘ _ x w),
      pullback_comp hi (G.seam₁_spec.1.mdifferentiable (by simp))]
    refine integral_eq_of_preserves_range G.seam₁_spec.1 G.seam₁_spec.2.1.injective
      G.seam₁_spec.2.2.1 ((isSmoothForm_sliceLeft hΘ _ x w).pullback P₁.smooth_incl) fun y hy => ?_
    refine pullback_sliceLeft _ P₁.smooth_incl x w (pullback_wedge_externalWedge_eq_zero ?_
      ((hi.prodMap mdifferentiable_id) _))
    by_cases hya : y ∈ P₁.aPart
    · exact Or.inl (h₁ y hya x)
    · exact Or.inr (Or.inl (pullback_comp_eq_zero (hi _) mdifferentiableAt_fst (hu0 y hya hy)))

end Supplements
