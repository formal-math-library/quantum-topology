/-
The residual fields of a disjoint union of two polarised manifolds.
-/
import Canon.FieldTheory.BVBFV.DisjointUnion
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.SumBoundary
import Canon.Lemmas.Manifold.RelativeDeRhamSum
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# The residual fields of a disjoint union

A residual field on the disjoint union of two polarised manifolds is a pair of residual fields, its
restrictions to the two manifolds.

## Main definitions

* `QuantisationTheory.BVBFV.DisjointUnion.left`, `QuantisationTheory.BVBFV.DisjointUnion.right`: the
  inclusions of the two manifolds.

## Main result

* `QuantisationTheory.BVBFV.DisjointUnion.exists_residualFields_union`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Manifold
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.DisjointUnion

variable {n : ℕ} (P₁ P₂ : PolarisedManifold n)

/-- The first manifold in the disjoint union. -/
def left : P₁.M → (P₁.disjointUnion P₂).M := Sum.inl

/-- The second manifold in the disjoint union. -/
def right : P₂.M → (P₁.disjointUnion P₂).M := Sum.inr

/-- The part of the first boundary in the `A`-representation. -/
theorem preimage_inl_aPart : Sum.inl ⁻¹' (P₁.disjointUnion P₂).aPart = P₁.aPart := by
  ext y
  simp [PolarisedManifold.disjointUnion]

/-- The part of the second boundary in the `A`-representation. -/
theorem preimage_inr_aPart : Sum.inr ⁻¹' (P₁.disjointUnion P₂).aPart = P₂.aPart := by
  ext y
  simp [PolarisedManifold.disjointUnion]

/-- The classes of the disjoint union relative to a part of the boundary. -/
theorem exists_classes_union {s : Set (P₁.disjointUnion P₂).N} {s₁ : Set P₁.N} {s₂ : Set P₂.N}
    {hs : IsOpen s} {hs₁ : IsOpen s₁} {hs₂ : IsOpen s₂}
    (h₁ : Sum.inl ⁻¹' (show Set (P₁.N ⊕ P₂.N) from s) = s₁)
    (h₂ : Sum.inr ⁻¹' (show Set (P₁.N ⊕ P₂.N) from s) = s₂) (q : ℕ) :
    ∃ e : (P₁.disjointUnion P₂).dirichletCohomology ⟨s, hs⟩ q ≃ₗ[ℝ]
        P₁.dirichletCohomology ⟨s₁, hs₁⟩ q × P₂.dirichletCohomology ⟨s₂, hs₂⟩ q,
      ∀ α, ∃ α₁ α₂, α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (left P₁ P₂) α.1.1 ∧
        α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (right P₁ P₂) α.1.1 ∧
        e ((P₁.disjointUnion P₂).dirichletClass ⟨s, hs⟩ q α) =
          (P₁.dirichletClass ⟨s₁, hs₁⟩ q α₁, P₂.dirichletClass ⟨s₂, hs₂⟩ q α₂) := by
  subst h₁ h₂
  exact exists_sum_relativeClass s P₁.smooth_incl P₂.smooth_incl hs

/-- The component of a residual field given by a class relative to the `A`-part. -/
theorem residualA_fst (P : PolarisedManifold n) (p : ℕ) (x : P.cohomologyA p)
    (hp : (p : ℤ) = 1 - (1 - p)) : (residualA P p x).1 ⟨p, hp⟩ = x :=
  Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - (p : ℤ))} => P.cohomologyA k.1)
    ⟨p, hp⟩ x

/-- The component of a residual field given by a class relative to the `B`-part. -/
theorem residualB_snd (P : PolarisedManifold n) (q : ℕ) (y : P.cohomologyB q)
    (hq : (q : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q)) : (residualB P q y).2 ⟨q, hq⟩ = y :=
  Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - (q : ℤ))} =>
    P.cohomologyB k.1) ⟨q, hq⟩ y

section Pairs

variable {P₁ P₂} {P : PolarisedManifold n}
  (eA : ∀ p, P.cohomologyA p ≃ₗ[ℝ] P₁.cohomologyA p × P₂.cohomologyA p)
  (eB : ∀ q, P.cohomologyB q ≃ₗ[ℝ] P₁.cohomologyB q × P₂.cohomologyB q)

/-- Residual fields as pairs, from their classes as pairs. -/
def residualPairs (g : ℤ) :
    ResidualFields P g ≃ₗ[ℝ] ResidualFields P₁ g × ResidualFields P₂ g where
  toFun v := ((fun k => (eA k.1 (v.1 k)).1, fun k => (eB k.1 (v.2 k)).1),
    (fun k => (eA k.1 (v.1 k)).2, fun k => (eB k.1 (v.2 k)).2))
  map_add' v w := Prod.ext
    (Prod.ext (funext fun k => congrArg Prod.fst (map_add (eA k.1) (v.1 k) (w.1 k)))
      (funext fun k => congrArg Prod.fst (map_add (eB k.1) (v.2 k) (w.2 k))))
    (Prod.ext (funext fun k => congrArg Prod.snd (map_add (eA k.1) (v.1 k) (w.1 k)))
      (funext fun k => congrArg Prod.snd (map_add (eB k.1) (v.2 k) (w.2 k))))
  map_smul' c v := Prod.ext
    (Prod.ext (funext fun k => congrArg Prod.fst (map_smul (eA k.1) c (v.1 k)))
      (funext fun k => congrArg Prod.fst (map_smul (eB k.1) c (v.2 k))))
    (Prod.ext (funext fun k => congrArg Prod.snd (map_smul (eA k.1) c (v.1 k)))
      (funext fun k => congrArg Prod.snd (map_smul (eB k.1) c (v.2 k))))
  invFun w := (fun k => (eA k.1).symm (w.1.1 k, w.2.1 k), fun k => (eB k.1).symm (w.1.2 k, w.2.2 k))
  left_inv v := Prod.ext (funext fun k => (eA k.1).symm_apply_apply (v.1 k))
    (funext fun k => (eB k.1).symm_apply_apply (v.2 k))
  right_inv w := Prod.ext
    (Prod.ext (funext fun k => congrArg Prod.fst ((eA k.1).apply_symm_apply (w.1.1 k, w.2.1 k)))
      (funext fun k => congrArg Prod.fst ((eB k.1).apply_symm_apply (w.1.2 k, w.2.2 k))))
    (Prod.ext (funext fun k => congrArg Prod.snd ((eA k.1).apply_symm_apply (w.1.1 k, w.2.1 k)))
      (funext fun k => congrArg Prod.snd ((eB k.1).apply_symm_apply (w.1.2 k, w.2.2 k))))

/-- The pair of a class relative to the `A`-part. -/
theorem residualPairs_residualA (p : ℕ) (x : P.cohomologyA p) :
    residualPairs eA eB _ (residualA P p x) =
      (residualA P₁ p (eA p x).1, residualA P₂ p (eA p x).2) := by
  have hk (k : {k : ℕ // (k : ℤ) = 1 - (1 - (p : ℤ))}) : k = ⟨p, by ring⟩ :=
    Subtype.ext (show k.1 = p by have := k.2; omega)
  refine Prod.ext (Prod.ext (funext fun k => ?_) (funext fun k => congrArg Prod.fst
    (map_zero (eB k.1)))) (Prod.ext (funext fun k => ?_) (funext fun k => congrArg Prod.snd
      (map_zero (eB k.1))))
  · obtain rfl := hk k
    exact (congrArg (fun x => (eA p x).1) (residualA_fst P p x _)).trans
      (residualA_fst P₁ p _ _).symm
  · obtain rfl := hk k
    exact (congrArg (fun x => (eA p x).2) (residualA_fst P p x _)).trans
      (residualA_fst P₂ p _ _).symm

/-- The pair of a class relative to the `B`-part. -/
theorem residualPairs_residualB (q : ℕ) (y : P.cohomologyB q) :
    residualPairs eA eB _ (residualB P q y) =
      (residualB P₁ q (eB q y).1, residualB P₂ q (eB q y).2) := by
  have hk (k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - (q : ℤ))}) : k = ⟨q, by ring⟩ :=
    Subtype.ext (show k.1 = q by have := k.2; omega)
  refine Prod.ext (Prod.ext (funext fun k => congrArg Prod.fst (map_zero (eA k.1)))
    (funext fun k => ?_)) (Prod.ext (funext fun k => congrArg Prod.snd (map_zero (eA k.1)))
      (funext fun k => ?_))
  · obtain rfl := hk k
    exact (congrArg (fun x => (eB q x).1) (residualB_snd P q y _)).trans
      (residualB_snd P₁ q _ _).symm
  · obtain rfl := hk k
    exact (congrArg (fun x => (eB q x).2) (residualB_snd P q y _)).trans
      (residualB_snd P₂ q _ _).symm

end Pairs

/-- If residual fields are pairs and the integrals of products of classes add up, so do the
pairings. -/
theorem residualPairing_eq_add {P₁ P₂ P : PolarisedManifold n}
    (e : ∀ g, ResidualFields P g ≃ₗ[ℝ] ResidualFields P₁ g × ResidualFields P₂ g)
    {rA₁ : ∀ p, P.closedA p → P₁.closedA p} {rA₂ : ∀ p, P.closedA p → P₂.closedA p}
    {rB₁ : ∀ q, P.closedB q → P₁.closedB q} {rB₂ : ∀ q, P.closedB q → P₂.closedB q}
    (hA : ∀ p α, e _ (residualA P p (P.classA p α)) =
      (residualA P₁ p (P₁.classA p (rA₁ p α)), residualA P₂ p (P₂.classA p (rA₂ p α))))
    (hB : ∀ q β, e _ (residualB P q (P.classB q β)) =
      (residualB P₁ q (P₁.classB q (rB₁ q β)), residualB P₂ q (P₂.classB q (rB₂ q β))))
    (hi : ∀ p q (α : P.closedA p) (β : P.closedB q), P.wedgeIntegral β.1.1 α.1.1 =
      P₁.wedgeIntegral (rB₁ q β).1.1 (rA₁ p α).1.1 + P₂.wedgeIntegral (rB₂ q β).1.1 (rA₂ p α).1.1)
    (g h : ℤ) (v : ResidualFields P g) (w : ResidualFields P h) :
    residualPairing P g h v w =
      residualPairing P₁ g h (e g v).1 (e h w).1 + residualPairing P₂ g h (e g v).2 (e h w).2 := by
  obtain ⟨b, hb⟩ : ∃ b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ,
      ∀ g h v w x y, e g v = x → e h w = y →
        b g h v w = residualPairing P₁ g h x.1 y.1 + residualPairing P₂ g h x.2 y.2 := by
    refine ⟨fun g h => (residualPairing P₁ g h).compl₁₂ (LinearMap.fst ℝ _ _ ∘ₗ (e g).toLinearMap)
        (LinearMap.fst ℝ _ _ ∘ₗ (e h).toLinearMap) +
      (residualPairing P₂ g h).compl₁₂ (LinearMap.snd ℝ _ _ ∘ₗ (e g).toLinearMap)
        (LinearMap.snd ℝ _ _ ∘ₗ (e h).toLinearMap), ?_⟩
    rintro g h v w _ _ rfl rfl
    rfl
  obtain ⟨s₁, z₁, a₁, b₁, c₁⟩ := isResidualPairing_residualPairing P₁
  obtain ⟨s₂, z₂, a₂, b₂, c₂⟩ := isResidualPairing_residualPairing P₂
  have hp : IsResidualPairing P b := by
    refine ⟨fun g h v w => ?_, fun g h hgh => LinearMap.ext fun v => LinearMap.ext fun w => ?_,
      fun p p' x y => ?_, fun q q' x y => ?_, fun p q α β => ?_⟩
    · exact (hb _ _ _ _ _ _ rfl rfl).trans ((congrArg₂ (· + ·) (s₁ _ _ _ _) (s₂ _ _ _ _)).trans
        (hb _ _ _ _ _ _ rfl rfl).symm)
    · refine (hb _ _ _ _ _ _ rfl rfl).trans ?_
      rw [z₁ g h hgh, z₂ g h hgh]
      exact add_zero _
    · obtain ⟨α, rfl⟩ := classA_surjective P p x
      obtain ⟨α', rfl⟩ := classA_surjective P p' y
      exact (hb _ _ _ _ _ _ (hA p α) (hA p' α')).trans
        ((congrArg₂ (· + ·) (a₁ p p' _ _) (a₂ p p' _ _)).trans (add_zero 0))
    · obtain ⟨β, rfl⟩ := classB_surjective P q x
      obtain ⟨β', rfl⟩ := classB_surjective P q' y
      exact (hb _ _ _ _ _ _ (hB q β) (hB q' β')).trans
        ((congrArg₂ (· + ·) (b₁ q q' _ _) (b₂ q q' _ _)).trans (add_zero 0))
    · exact (hb _ _ _ _ _ _ (hB q β) (hA p α)).trans
        ((congrArg₂ (· + ·) (c₁ p q _ _) (c₂ p q _ _)).trans
          ((mul_add _ _ _).symm.trans (congrArg _ (hi p q α β).symm)))
  rw [← hp.eq_residualPairing]
  exact hb _ _ _ _ _ _ rfl rfl

/-- The product of two forms on the disjoint union integrates to the sum of the integrals. -/
theorem wedgeIntegral_union {p q : ℕ} (β : (P₁.disjointUnion P₂).closedB q)
    (α : (P₁.disjointUnion P₂).closedA p) :
    (P₁.disjointUnion P₂).wedgeIntegral β.1.1 α.1.1 =
      P₁.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (left P₁ P₂) β.1.1)
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (left P₁ P₂) α.1.1) +
        P₂.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (right P₁ P₂) β.1.1)
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (right P₁ P₂) α.1.1) := by
  rw [PolarisedManifold.wedgeIntegral, PolarisedManifold.wedgeIntegral,
    PolarisedManifold.wedgeIntegral, ← WedgeAlgebra.pullback_wedgeForms,
    ← WedgeAlgebra.pullback_wedgeForms]
  exact integral_sum_pullback P₁.orientation P₂.orientation
    (WedgeAlgebra.isSmoothForm_wedgeForms β.1.2.1 α.1.2.1).continuousInCharts

/-- **The residual fields of a disjoint union** are the pairs of residual fields, by restriction,
and the pairings add up. -/
theorem exists_residualFields_union :
    ∃ e : ∀ g, ResidualFields (P₁.disjointUnion P₂) g ≃ₗ[ℝ]
        ResidualFields P₁ g × ResidualFields P₂ g,
      (∀ (p : ℕ) (α : (P₁.disjointUnion P₂).closedA p), ∃ (α₁ : P₁.closedA p) (α₂ : P₂.closedA p),
        α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (left P₁ P₂) α.1.1 ∧
        α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (right P₁ P₂) α.1.1 ∧
        e _ (residualA _ p ((P₁.disjointUnion P₂).classA p α)) =
          (residualA P₁ p (P₁.classA p α₁), residualA P₂ p (P₂.classA p α₂))) ∧
      (∀ (q : ℕ) (β : (P₁.disjointUnion P₂).closedB q), ∃ (β₁ : P₁.closedB q) (β₂ : P₂.closedB q),
        β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (left P₁ P₂) β.1.1 ∧
        β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (right P₁ P₂) β.1.1 ∧
        e _ (residualB _ q ((P₁.disjointUnion P₂).classB q β)) =
          (residualB P₁ q (P₁.classB q β₁), residualB P₂ q (P₂.classB q β₂))) ∧
      ∀ g h v w, residualPairing (P₁.disjointUnion P₂) g h v w =
        residualPairing P₁ g h (e g v).1 (e h w).1 +
          residualPairing P₂ g h (e g v).2 (e h w).2 := by
  choose eA rA₁ rA₂ hA₁ hA₂ hA using exists_classes_union P₁ P₂
    (hs := (P₁.disjointUnion P₂).isClopen_aPart.isOpen) (hs₁ := P₁.isClopen_aPart.isOpen)
    (hs₂ := P₂.isClopen_aPart.isOpen) (preimage_inl_aPart P₁ P₂) (preimage_inr_aPart P₁ P₂)
  choose eB rB₁ rB₂ hB₁ hB₂ hB using exists_classes_union P₁ P₂
    (hs := (P₁.disjointUnion P₂).isClopen_aPart.compl.isOpen)
    (hs₁ := P₁.isClopen_aPart.compl.isOpen) (hs₂ := P₂.isClopen_aPart.compl.isOpen)
    (congrArg compl (preimage_inl_aPart P₁ P₂))
    (congrArg compl (preimage_inr_aPart P₁ P₂))
  have kA (p : ℕ) (α : (P₁.disjointUnion P₂).closedA p) :
      residualPairs eA eB _ (residualA _ p ((P₁.disjointUnion P₂).classA p α)) =
        (residualA P₁ p (P₁.classA p (rA₁ p α)), residualA P₂ p (P₂.classA p (rA₂ p α))) := by
    exact (residualPairs_residualA eA eB p _).trans
      (congrArg (fun x : P₁.cohomologyA p × P₂.cohomologyA p =>
        (residualA P₁ p x.1, residualA P₂ p x.2)) (hA p α))
  have kB (q : ℕ) (β : (P₁.disjointUnion P₂).closedB q) :
      residualPairs eA eB _ (residualB _ q ((P₁.disjointUnion P₂).classB q β)) =
        (residualB P₁ q (P₁.classB q (rB₁ q β)), residualB P₂ q (P₂.classB q (rB₂ q β))) := by
    exact (residualPairs_residualB eA eB q _).trans
      (congrArg (fun x : P₁.cohomologyB q × P₂.cohomologyB q =>
        (residualB P₁ q x.1, residualB P₂ q x.2)) (hB q β))
  exact ⟨residualPairs eA eB, fun p α => ⟨rA₁ p α, rA₂ p α, hA₁ p α, hA₂ p α, kA p α⟩,
    fun q β => ⟨rB₁ q β, rB₂ q β, hB₁ q β, hB₂ q β, kB q β⟩,
    residualPairing_eq_add _ kA kB fun p q α β => (wedgeIntegral_union P₁ P₂ _ _).trans
      (congrArg₂ (· + ·) (congrArg₂ P₁.wedgeIntegral (hB₁ q β).symm (hA₁ p α).symm)
        (congrArg₂ P₂.wedgeIntegral (hB₂ q β).symm (hA₂ p α).symm))⟩

end QuantisationTheory.BVBFV.DisjointUnion

end
