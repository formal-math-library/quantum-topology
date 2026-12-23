/-
The sum of gauge-fixing data on a disjoint union exists.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnionSpace

/-!
# A union space exists

The propagator given by those of the pieces, zero between them, contracts onto the sum of the
residual fields, so a space of residual fields on a disjoint union exists.

## Main definitions

* `QuantisationTheory.BVBFV.Union.unionSpace`: the space.

## Main results

* `QuantisationTheory.BVBFV.Union.exists_isUnionSpace`: the existence.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open _root_.BVBFV
open FieldTheoryResults.BVBFV
open Manifold.LocalCohomology (castForm externalWedge isSmoothForm_externalWedge)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) [IsEmpty G.S]
  (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂)

/-- The propagator. -/
abbrev unionPropagator : P.PairForm n := unionPairForm G W₁.propagator W₂.propagator

/-- The kernel of the projection onto the sum. -/
def unionKernel : P.PairForm (n + 1) :=
  ∑ r : W₁.Res ⊕ W₂.Res, (-1 : ℝ) ^ (n + (n + 1) * Sum.elim W₁.deg W₂.deg r) •
    castForm (show Sum.elim W₁.deg W₂.deg r + (n + 1 - Sum.elim W₁.deg W₂.deg r) = n + 1 by
        rcases r with r | r
        · have := W₁.deg_le r; simp only [Sum.elim_inl]; omega
        · have := W₂.deg_le r; simp only [Sum.elim_inr]; omega)
      (externalWedge (unionChi G W₁ W₂ r).1 (unionChiDual G W₁ W₂ r).1)

/-- It is smooth. -/
theorem isSmoothForm_unionKernel :
    Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (unionKernel G W₁ W₂) := by
  refine (Manifold.smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) (n + 1)).sum_mem
    fun r _ => ?_
  exact Manifold.IsSmoothForm.const_smul (isSmoothForm_castForm _
    (isSmoothForm_externalWedge (unionChi G W₁ W₂ r).2.1 (unionChiDual G W₁ W₂ r).2.1)) _

/-- Its values. -/
theorem unionKernel_apply (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    unionKernel G W₁ W₂ x w = ∑ r, (-1) ^ (n + (n + 1) * Sum.elim W₁.deg W₂.deg r) *
      crossValue ((unionChi G W₁ W₂ r).1 x.1) ((unionChiDual G W₁ W₂ r).1 x.2) w := by
  let ev : P.PairForm (n + 1) →+ ℝ :=
    { toFun := fun η => η x w, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact (map_sum ev _ Finset.univ).trans (Finset.sum_congr rfl fun r _ =>
    congrArg ((-1 : ℝ) ^ (n + (n + 1) * Sum.elim W₁.deg W₂.deg r) * ·)
      (crossValue_eq_externalWedge _ _ _ x w).symm)

omit [IsEmpty G.S] in
/-- The kernel of two forms at the images of two points. -/
theorem crossValue_pullback {A B : PolarisedManifold n} {f : A.M → P.M} {g : B.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (hg : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g)
    {p q N : ℕ} {α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    {α' : (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    {β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {β' : (x : B.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f α = α')
    (hβ : Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g β = β') (z : A.M × B.M)
    (v : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue (α (f z.1)) (β (g z.2))
        (fun i => mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map f g) z (v i)) =
      crossValue (α' z.1) (β' z.2) v := by
  subst hα hβ
  rw [mfderiv_prodMap (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)]
  exact crossValue_map _ _ (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f z.1)
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g z.2) v

omit [IsEmpty G.S] in
/-- The kernel of two forms one of which is zero. -/
theorem crossValue_zero_left {p q N : ℕ} (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue (0 : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ) b v = 0 := by
  by_cases h : p + q = N
  · rw [crossValue, wedgeValue_pair _ _ h]
    exact (congrArg (fun T : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin (p + q)]→L[ℝ] ℝ => T _) (wedgeAt_zero_fst _))
  · rw [crossValue, wedgeValue, dif_neg]
    simpa [degreeSum] using h

omit [IsEmpty G.S] in
/-- The kernel of two forms the second of which is zero. -/
theorem crossValue_zero_right {p q N : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a (0 : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) v = 0 := by
  by_cases h : p + q = N
  · rw [crossValue, wedgeValue_pair _ _ h]
    exact (congrArg (fun T : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin (p + q)]→L[ℝ] ℝ => T _) (wedgeAt_zero_snd _))
  · rw [crossValue, wedgeValue, dif_neg]
    simpa [degreeSum] using h

/-- **The differential of the propagator** off the diagonal. -/
theorem extDeriv_unionPropagator (x : P.M × P.M) (hx : x.1 ≠ x.2)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (unionPropagator G W₁ W₂) x w =
      ∑ r, (-1) ^ (n + (n + 1) * Sum.elim W₁.deg W₂.deg r) *
        crossValue ((unionChi G W₁ W₂ r).1 x.1) ((unionChiDual G W₁ W₂ r).1 x.2) w := by
  have hs := isSmoothOnTwoPoints_unionPairForm G W₁.smooth_propagator W₂.smooth_propagator
  have hl := G.contMDiff_fold_inl
  have hr := G.contMDiff_fold_inr
  have key : ∀ {A B : PolarisedManifold n} {f : A.M → P.M} {g : B.M → P.M}
      (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (hg : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g),
      ∀ (z : A.M × B.M), f z.1 ≠ g z.2 →
      ∀ v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (unionPropagator G W₁ W₂) (f z.1, g z.2)
          (fun i => mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map f g) z (v i)) =
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map f g) (unionPropagator G W₁ W₂)) z v := by
    intro A B f g hf hg z hz v
    rw [Manifold.extDeriv_pullback_apply (Eventually.of_forall fun z' => hf.prodMap hg z')
      ((hs.contDiffWithinAt (f z.1, g z.2) hz).differentiableWithinAt (by simp))]
    rfl
  revert x hx w
  refine (forall_pairs G).2 ⟨fun z hz w => ?_, fun z hz w => ?_, fun z hz w => ?_, fun z hz w => ?_⟩
  all_goals rw [Fintype.sum_sum_type]
  · choose v hv using fun i => surjective_mfderiv_prodMap hl hl (bijective_mfderiv_left G z.1).2
      (bijective_mfderiv_left G z.2).2 (w i)
    obtain rfl := funext hv
    refine (key hl hl z hz v).trans ?_
    rw [unionPropagator, pullback_left_left]
    refine (W₁.extDeriv_propagator z (fun e => hz (congrArg (G.fold ∘ Sum.inl) e)) v).trans
      ((add_zero _).symm.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => congrArg _ ?_)
        (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_).symm))
    · exact (crossValue_pullback hl hl (pullback_left_unionChi_inl G W₁ W₂ r)
        (pullback_left_unionChiDual_inl G W₁ W₂ r) z v).symm
    · exact (crossValue_pullback hl hl (pullback_left_unionChi_inr G W₁ W₂ r)
        (pullback_left_unionChiDual_inr G W₁ W₂ r) z v).trans (crossValue_zero_left _ _)
  · choose v hv using fun i => surjective_mfderiv_prodMap hl hr (bijective_mfderiv_left G z.1).2
      (bijective_mfderiv_right G z.2).2 (w i)
    obtain rfl := funext hv
    refine (key hl hr z hz v).trans ?_
    rw [unionPropagator, pullback_left_right]
    refine (congrArg (fun T : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin (n + 1)]→L[ℝ] ℝ => T v) (congrFun (Manifold.extDerivLinear
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P₁.M × P₂.M) n).map_zero z)).trans
      ((add_zero (0 : ℝ)).symm.trans (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_).symm
        (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_).symm))
    · exact (crossValue_pullback hl hr (pullback_left_unionChi_inl G W₁ W₂ r)
        (pullback_right_unionChiDual_inl G W₁ W₂ r) z v).trans (crossValue_zero_right _ _)
    · exact (crossValue_pullback hl hr (pullback_left_unionChi_inr G W₁ W₂ r)
        (pullback_right_unionChiDual_inr G W₁ W₂ r) z v).trans (crossValue_zero_left _ _)
  · choose v hv using fun i => surjective_mfderiv_prodMap hr hl (bijective_mfderiv_right G z.1).2
      (bijective_mfderiv_left G z.2).2 (w i)
    obtain rfl := funext hv
    refine (key hr hl z hz v).trans ?_
    rw [unionPropagator, pullback_right_left]
    refine (congrArg (fun T : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin (n + 1)]→L[ℝ] ℝ => T v) (congrFun (Manifold.extDerivLinear
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P₂.M × P₁.M) n).map_zero z)).trans
      ((add_zero (0 : ℝ)).symm.trans (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_).symm
        (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_).symm))
    · exact (crossValue_pullback hr hl (pullback_right_unionChi_inl G W₁ W₂ r)
        (pullback_left_unionChiDual_inl G W₁ W₂ r) z v).trans (crossValue_zero_left _ _)
    · exact (crossValue_pullback hr hl (pullback_right_unionChi_inr G W₁ W₂ r)
        (pullback_left_unionChiDual_inr G W₁ W₂ r) z v).trans (crossValue_zero_right _ _)
  · choose v hv using fun i => surjective_mfderiv_prodMap hr hr (bijective_mfderiv_right G z.1).2
      (bijective_mfderiv_right G z.2).2 (w i)
    obtain rfl := funext hv
    refine (key hr hr z hz v).trans ?_
    rw [unionPropagator, pullback_right_right]
    refine (W₂.extDeriv_propagator z (fun e => hz (congrArg (G.fold ∘ Sum.inr) e)) v).trans
      ((zero_add _).symm.trans (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_).symm
        (Finset.sum_congr rfl fun r _ => congrArg _ ?_)))
    · exact (crossValue_pullback hr hr (pullback_right_unionChi_inl G W₁ W₂ r)
        (pullback_right_unionChiDual_inl G W₁ W₂ r) z v).trans (crossValue_zero_left _ _)
    · exact (crossValue_pullback hr hr (pullback_right_unionChi_inr G W₁ W₂ r)
        (pullback_right_unionChiDual_inr G W₁ W₂ r) z v).symm

/-- The boundary condition at the first point. -/
theorem unionPropagator_aPart (z : P.N) (hz : z ∈ P.aPart) (y : P.M) (hy : P.incl z ≠ y)
    (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y) :
    unionPropagator G W₁ W₂ (P.incl z, y)
      (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0 := by
  revert y
  rcases boundaryLeft_or_boundaryRight G z with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha : a ∈ P₁.aPart := by rw [aPart_left G]; exact hz
    refine (forall_pieces G).2 ⟨fun b hb w => ?_, fun b hb w => ?_⟩
    · refine apply_boundary_fst G.contMDiff_fold_inl G.contMDiff_fold_inl
        (contMDiff_boundaryLeft G) (surjective_mfderiv_boundaryLeft G a)
        (funext (incl_boundaryLeft G)) (bijective_mfderiv_left G b).2 (fun u w => ?_) u w
      rw [unionPropagator, pullback_left_left]
      refine W₁.propagator_aPart a ha b (fun e => hb ?_) u w
      rw [incl_boundaryLeft, e]
      rfl
    · refine apply_boundary_fst G.contMDiff_fold_inl G.contMDiff_fold_inr
        (contMDiff_boundaryLeft G) (surjective_mfderiv_boundaryLeft G a)
        (funext (incl_boundaryLeft G)) (bijective_mfderiv_right G b).2 (fun u w => ?_) u w
      rw [unionPropagator, pullback_left_right]
      rfl
  · have ha : a ∈ P₂.aPart := by rw [aPart_right G]; exact hz
    refine (forall_pieces G).2 ⟨fun b hb w => ?_, fun b hb w => ?_⟩
    · refine apply_boundary_fst G.contMDiff_fold_inr G.contMDiff_fold_inl
        (contMDiff_boundaryRight G) (surjective_mfderiv_boundaryRight G a)
        (funext (incl_boundaryRight G)) (bijective_mfderiv_left G b).2 (fun u w => ?_) u w
      rw [unionPropagator, pullback_right_left]
      rfl
    · refine apply_boundary_fst G.contMDiff_fold_inr G.contMDiff_fold_inr
        (contMDiff_boundaryRight G) (surjective_mfderiv_boundaryRight G a)
        (funext (incl_boundaryRight G)) (bijective_mfderiv_right G b).2 (fun u w => ?_) u w
      rw [unionPropagator, pullback_right_right]
      refine W₂.propagator_aPart a ha b (fun e => hb ?_) u w
      rw [incl_boundaryRight, e]
      rfl

/-- The boundary condition at the second point. -/
theorem unionPropagator_bPart (z : P.N) (hz : z ∈ P.bPart) (x : P.M) (hx : x ≠ P.incl z)
    (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x) :
    unionPropagator G W₁ W₂ (x, P.incl z)
      (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 := by
  revert x
  rcases boundaryLeft_or_boundaryRight G z with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha : a ∈ P₁.bPart := fun h => hz (by rw [aPart_left G] at h; exact h)
    refine (forall_pieces G).2 ⟨fun b hb w => ?_, fun b hb w => ?_⟩
    · refine apply_boundary_snd G.contMDiff_fold_inl G.contMDiff_fold_inl
        (contMDiff_boundaryLeft G) (surjective_mfderiv_boundaryLeft G a)
        (funext (incl_boundaryLeft G)) (bijective_mfderiv_left G b).2 (fun u w => ?_) u w
      rw [unionPropagator, pullback_left_left]
      refine W₁.propagator_bPart a ha b (fun e => hb ?_) u w
      rw [incl_boundaryLeft, e]
      rfl
    · refine apply_boundary_snd G.contMDiff_fold_inr G.contMDiff_fold_inl
        (contMDiff_boundaryLeft G) (surjective_mfderiv_boundaryLeft G a)
        (funext (incl_boundaryLeft G)) (bijective_mfderiv_right G b).2 (fun u w => ?_) u w
      rw [unionPropagator, pullback_right_left]
      rfl
  · have ha : a ∈ P₂.bPart := fun h => hz (by rw [aPart_right G] at h; exact h)
    refine (forall_pieces G).2 ⟨fun b hb w => ?_, fun b hb w => ?_⟩
    · refine apply_boundary_snd G.contMDiff_fold_inl G.contMDiff_fold_inr
        (contMDiff_boundaryRight G) (surjective_mfderiv_boundaryRight G a)
        (funext (incl_boundaryRight G)) (bijective_mfderiv_left G b).2 (fun u w => ?_) u w
      rw [unionPropagator, pullback_left_right]
      rfl
    · refine apply_boundary_snd G.contMDiff_fold_inr G.contMDiff_fold_inr
        (contMDiff_boundaryRight G) (surjective_mfderiv_boundaryRight G a)
        (funext (incl_boundaryRight G)) (bijective_mfderiv_right G b).2 (fun u w => ?_) u w
      rw [unionPropagator, pullback_right_right]
      refine W₂.propagator_bPart a ha b (fun e => hb ?_) u w
      rw [incl_boundaryRight, e]
      rfl

/-- The normalisation on small spheres. -/
theorem unionPropagator_sphere : ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y →
    Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r)
          (unionPropagator G W₁ W₂)))
      (𝓝[>] 0) (𝓝 1) := by
  have hs := isSmoothOnTwoPoints_unionPairForm G W₁.smooth_propagator W₂.smooth_propagator
  have hdη : ∀ z : P.M × P.M, z.1 ≠ z.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (unionPropagator G W₁ W₂) z = unionKernel G W₁ W₂ z := fun z hz =>
    ContinuousAlternatingMap.ext fun w =>
      (extDeriv_unionPropagator G W₁ W₂ z hz w).trans (unionKernel_apply G W₁ W₂ z w).symm
  have hint : ∀ {A : PolarisedManifold n} {f : A.M → P.M} {a : A.M},
      IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f → (𝓡∂ (n + 1)).IsInteriorPoint (f a) →
      (𝓡∂ (n + 1)).IsInteriorPoint a := fun {A f a} hf h => by
    rwa [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      ← isBoundaryPoint_apply_iff hf, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  refine (forall_pieces G).2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have ha' := hint (isLocalDiffeomorph_left G) ha
    refine tendsto_integral_spherePair_of_pieces (isLocalDiffeomorph_left G) (injective_left G)
      G.contMDiff_fold_inr (fun a b => (left_ne_right G a b).symm) (contMDiff_boundaryLeft G)
      (contMDiff_boundaryRight G) (incl_boundaryLeft G) (incl_boundaryRight G)
      (fun χ hχ => integral_eq_add G hχ) (fun β hβ => integral_boundary_eq_add G hβ) hs
      (isSmoothForm_unionKernel G W₁ W₂) hdη (pullback_right_left G _ _) ha' ?_
    rw [pullback_left_left]
    exact W₁.propagator_sphere a ha'
  · have ha' := hint (isLocalDiffeomorph_right G) ha
    refine tendsto_integral_spherePair_of_pieces (isLocalDiffeomorph_right G) (injective_right G)
      G.contMDiff_fold_inl (fun a b => left_ne_right G b a) (contMDiff_boundaryRight G)
      (contMDiff_boundaryLeft G) (incl_boundaryRight G) (incl_boundaryLeft G)
      (fun χ hχ => (integral_eq_add G hχ).trans (add_comm _ _))
      (fun β hβ => (integral_boundary_eq_add G hβ).trans (add_comm _ _)) hs
      (isSmoothForm_unionKernel G W₁ W₂) hdη (pullback_left_right G _ _) ha' ?_
    rw [pullback_right_right]
    exact W₂.propagator_sphere a ha'

/-- **The sum of residual fields and gauge-fixing data.** -/
def unionSpace : ResidualSpace P where
  Res := W₁.Res ⊕ W₂.Res
  deg := Sum.elim W₁.deg W₂.deg
  deg_le r := by rcases r with r | r; exacts [W₁.deg_le r, W₂.deg_le r]
  chi := unionChi G W₁ W₂
  chiDual := unionChiDual G W₁ W₂
  duality := unionDuality G W₁ W₂
  differential := unionDifferential W₁ W₂
  differential_eq_zero r s h := by
    rcases r with r | r <;> rcases s with s | s
    exacts [W₁.differential_eq_zero r s h, rfl, rfl, W₂.differential_eq_zero r s h]
  extDeriv_chi := extDeriv_unionChi G W₁ W₂
  extDeriv_chiDual := extDeriv_unionChiDual G W₁ W₂
  exists_cycle := exists_unionCycle G W₁ W₂
  exists_primitive := exists_unionPrimitive G W₁ W₂
  propagator := unionPropagator G W₁ W₂
  smooth_propagator := isSmoothOnTwoPoints_unionPairForm G W₁.smooth_propagator W₂.smooth_propagator
  propagator_aPart := unionPropagator_aPart G W₁ W₂
  propagator_bPart := unionPropagator_bPart G W₁ W₂
  extDeriv_propagator := extDeriv_unionPropagator G W₁ W₂
  propagator_sphere := unionPropagator_sphere G W₁ W₂

/-- It is the sum of the two spaces. -/
theorem isUnionSpace_unionSpace :
    IsUnionSpace G W₁ W₂ (unionSpace G W₁ W₂) (Equiv.refl (W₁.Res ⊕ W₂.Res)) := by
  have key : ∀ {q : ℕ} {A : PolarisedManifold n}
      {η η' : (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}, η = η' → ∀ x,
      (⟨q, η x⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) = ⟨q, η' x⟩ := by
    rintro q A η _ rfl x
    rfl
  refine ⟨inferInstance, fun r => rfl, fun r => ?_, fun r => ?_, fun r s => ?_,
    fun x _ => congrFun (pullback_left_left G _ _) x, fun x _ => congrFun (pullback_right_right G _ _) x,
    pullback_left_right G _ _, pullback_right_left G _ _⟩
  · rcases r with r | r
    · exact ⟨key (pullback_left_unionChi_inl G W₁ W₂ r), key (pullback_right_unionChi_inl G W₁ W₂ r)⟩
    · exact ⟨key (pullback_left_unionChi_inr G W₁ W₂ r), key (pullback_right_unionChi_inr G W₁ W₂ r)⟩
  · rcases r with r | r
    · exact ⟨key (pullback_left_unionChiDual_inl G W₁ W₂ r),
        key (pullback_right_unionChiDual_inl G W₁ W₂ r)⟩
    · exact ⟨key (pullback_left_unionChiDual_inr G W₁ W₂ r),
        key (pullback_right_unionChiDual_inr G W₁ W₂ r)⟩
  · rcases r with r | r <;> rcases s with s | s <;> rfl

/-- **A union space exists.** -/
theorem exists_isUnionSpace : ∃ W r, IsUnionSpace G W₁ W₂ W r :=
  ⟨_, _, isUnionSpace_unionSpace G W₁ W₂⟩

end QuantisationTheory.BVBFV.Union
