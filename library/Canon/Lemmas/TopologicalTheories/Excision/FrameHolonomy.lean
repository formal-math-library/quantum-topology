/-
Cylinder functions of frame holonomies are the same on isomorphic connections.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Canon.InstantonFloer.Webs.HolonomyPerturbation

/-!
# Frame holonomy under isomorphisms of connections

An isomorphism of bifold bundles that carries one connection to another conjugates the holonomy of
the frames by its value at the base point.  So a cylinder function of the frame holonomies alone
does not see the lifts and is the same on the two connections.

## Main results

* `FarTopology.Excision.FrameHolonomy.eval_eq_of_carries`: isomorphic connections give equal
  values to a cylinder function without marked loops.
-/

noncomputable section

namespace FarTopology.Excision.FrameHolonomy

open scoped ContDiff Topology
open Set Filter
open InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- The inverse of a rotation is its adjoint. -/
theorem mul_star_of_isRotation {h : End3} (hh : IsRotation h) : h * star h = 1 := by
  refine ContinuousLinearMap.coe_injective ?_
  exact mul_eq_one_comm.1 (congrArg ContinuousLinearMap.toLinearMap hh.1)

/-- The adjoint of a rotation is a rotation. -/
theorem isRotation_star {h : End3} (hh : IsRotation h) : IsRotation (star h) := by
  have es : star (star h) = h := ContinuousLinearMap.adjoint_adjoint h
  refine ⟨(congrArg (· * star h) es).trans (mul_star_of_isRotation hh), ?_⟩
  have e : LinearMap.det ((star h * h : End3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1 := by
    rw [hh.1]
    exact LinearMap.det_id
  rw [ContinuousLinearMap.toLinearMap_mul, map_mul] at e
  simpa [ContinuousLinearMap.det, hh.2] using e

/-- The adjoint is a bounded linear map. -/
theorem isBoundedLinearMap_star : IsBoundedLinearMap ℝ fun h : End3 => (star h : End3) where
  map_add := ContinuousLinearMap.adjoint.map_add
  map_smul := ContinuousLinearMap.adjoint.map_smulₛₗ
  bound := ⟨1, one_pos, fun h => (ContinuousLinearMap.adjoint.norm_map h).le.trans (one_mul _).ge⟩

/-- The algebra of the change of a connection under the inverse of a change of frames. -/
theorem carries_inverse {R : Type*} [Ring R] {σ t b b' d : R} (h : σ * (t * b - b' * t) + d * t = 0)
    (hts : t * σ = 1) (hst : σ * t = 1) : b * σ = σ * b' - d := by
  have hd : d = -(σ * (t * b - b' * t)) * σ := by
    rw [← eq_neg_of_add_eq_zero_right h, mul_assoc, hts, mul_one]
  rw [hd, mul_sub, ← mul_assoc σ t b, hst, one_mul, neg_mul, sub_mul, mul_assoc σ, mul_assoc b',
    hts, mul_one]
  abel

/-- The algebra of parallel transport under a change of frames. -/
theorem transport_algebra {R : Type*} [Ring R] (t a a' u σ : R) :
    ((t * a - a' * t) * u + t * (-a * u)) * σ = -a' * (t * u * σ) := by
  simp only [sub_mul, add_mul, mul_neg, neg_mul, mul_assoc]
  abel

variable {P Q : BifoldBundle A} {τ : FrameZeroForm A} {B B' : FrameOneForm A}

/-- The inverse of an isomorphism of bundles. -/
theorem isBundleIso_star (hi : P.IsBundleIso Q τ) :
    Q.IsBundleIso P fun i x => star (τ i x) := by
  refine ⟨fun i => isBoundedLinearMap_star.contDiff.comp_contDiffOn (hi.1 i),
    fun i x hx => isRotation_star (hi.2.1 i x hx), fun i j x y hx hy h => ?_⟩
  have e := hi.2.2 i j x y hx hy h
  calc P.transition i j x y * star (τ i x)
      = star (τ j y) * τ j y * P.transition i j x y * star (τ i x) := by
        rw [(hi.2.1 j y hy.1).1, one_mul]
    _ = star (τ j y) * (Q.transition i j x y * τ i x) * star (τ i x) := by
        rw [e]; simp only [mul_assoc]
    _ = star (τ j y) * Q.transition i j x y := by
        rw [mul_assoc, mul_assoc, mul_star_of_isRotation (hi.2.1 i x hx.1), mul_one]

/-- It carries the second connection back to the first. -/
theorem carries_star (hi : P.IsBundleIso Q τ) (hB : Carries τ B B') :
    Carries (fun i x => star (τ i x)) B' B := by
  intro i x hx μ
  have hn : A.domain i ∈ 𝓝 x := (A.isOpen_domain i).mem_nhds hx
  have hd : DifferentiableAt ℝ (τ i) x :=
    ((hi.1 i).contDiffAt hn).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun y => (star (τ i y) : End3)) x :=
    isBoundedLinearMap_star.differentiableAt.comp x hd
  have h1 : star (τ i x) * pderiv μ (τ i) x + pderiv μ (fun y => star (τ i y)) x * τ i x = 0 := by
    have e : (fun y => (star (τ i y)).comp (τ i y)) =ᶠ[𝓝 x] fun _ => (1 : End3) :=
      eventually_of_mem hn fun y hy => (hi.2.1 i y hy).1
    have h := (fderiv_clm_comp hs hd).symm.trans (e.fderiv_eq.trans (fderiv_const_apply _))
    exact congrArg (fun l => l (EuclideanSpace.single μ 1)) h
  have hr := hi.2.1 i x hx
  rw [show pderiv μ (τ i) x = τ i x * B i x μ - B' i x μ * τ i x by rw [hB i x hx μ]; abel] at h1
  exact carries_inverse h1 (mul_star_of_isRotation hr) hr.1

/-- An isomorphism conjugates the holonomy of the frames by its value at the base point. -/
theorem isHolonomy_conj (hi : P.IsBundleIso Q τ) (hB : Carries τ B B') {c : ℝ → M} {i : A.Index}
    {x : Coord n} (hx : x ∈ A.domain i) {v : End3} (h : IsHolonomy P B c i x v) :
    IsHolonomy Q B' c i x (τ i x * v * star (τ i x)) := by
  obtain ⟨u, h0, h1, h2, h3⟩ := h
  refine ⟨fun t j y => τ j y * u t j y * star (τ i x), ?_, by simp only [h1], ?_, ?_⟩
  · show τ i x * u 0 i x * star (τ i x) = 1
    rw [h0, mul_one, mul_star_of_isRotation (hi.2.1 i x hx)]
  · intro t ht j k y z hy hz ey ez
    have e : Q.transition j k y z * τ j y = τ k z * P.transition j k y z :=
      hi.2.2 j k y z hy hz (ey.trans ez.symm)
    show τ k z * u t k z * _ = _ * (τ j y * u t j y * _)
    rw [h2 t ht j k y z hy hz ey ez]
    simp only [← mul_assoc, e]
  · intro a b j γ ha hb hγ hm
    obtain ⟨hc, hd⟩ := h3 a b j γ ha hb hγ hm
    have hdom : ∀ t ∈ Icc a b, γ t ∈ A.domain j := fun t ht => (hm t ht).1.1
    refine ⟨(((hi.1 j).continuousOn.comp hγ.continuousOn hdom).clm_comp hc).clm_comp
      continuousOn_const, fun t ht => ?_⟩
    have hn : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hx' := hdom t (Ioo_subset_Icc_self ht)
    have hτ : HasDerivAt (fun s => τ j (γ s)) (fderiv ℝ (τ j) (γ t) (deriv γ t)) t :=
      (((hi.1 j).contDiffAt ((A.isOpen_domain j).mem_nhds hx')).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((hγ.contDiffAt hn).differentiableAt one_ne_zero).hasDerivAt
    refine ((hτ.clm_comp (hd t ht)).clm_comp (hasDerivAt_const t (star (τ i x)))).congr_deriv ?_
    rw [ContinuousLinearMap.comp_zero, add_zero]
    have he : fderiv ℝ (τ j) (γ t) (deriv γ t) =
        ∑ μ, deriv γ t μ • pderiv μ (τ j) (γ t) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (deriv γ t)]
      simp [map_sum, pderiv]
    have hk : ∀ μ, pderiv μ (τ j) (γ t) =
        τ j (γ t) * B j (γ t) μ - B' j (γ t) μ * τ j (γ t) := fun μ => by
      rw [hB j (γ t) hx' μ]; abel
    have hs : ∑ μ, deriv γ t μ • pderiv μ (τ j) (γ t) =
        τ j (γ t) * (∑ μ, deriv γ t μ • B j (γ t) μ) -
          (∑ μ, deriv γ t μ • B' j (γ t) μ) * τ j (γ t) := by
      refine ContinuousLinearMap.ext fun z => ?_
      simp [hk, mul_apply_eq_comp, smul_sub, Finset.sum_sub_distrib, map_sum]
    rw [he, hs]
    exact transport_algebra (τ j (γ t)) (∑ μ, deriv γ t μ • B j (γ t) μ)
      (∑ μ, deriv γ t μ • B' j (γ t) μ) (u t j (γ t)) (star (τ i x))

/-- A cylinder datum without marked loops takes equal values on isomorphic connections. -/
theorem isValue_of_carries (D : CylinderDatum A U w) (hm : ∀ k, D.marked k = false)
    (hh : ∀ T, IsRotation T → ∀ v : Fin D.l → End3,
      D.h (fun _ => 1, fun k => T * v k * star T) = D.h (fun _ => 1, v))
    (L : SpinLift P (U \ (S ∪ w))) (L' : SpinLift Q (U \ (S ∪ w))) (hi : P.IsBundleIso Q τ)
    (hB : Carries τ B B') {y : EuclideanSpace ℝ (Fin 2)} {v : ℝ} (h : D.IsValue L B y v) :
    D.IsValue L' B' y v := by
  obtain ⟨p, x, g, R, hx, -, hk, rfl⟩ := h
  refine ⟨p, x, g, fun k => τ p.1 x * R k * star (τ p.1 x), hx,
    fun ⟨k, hk⟩ => absurd hk (by simp [hm k]), fun k => ⟨(hk k).1,
      isHolonomy_conj hi hB hx.1 (hk k).2.1, fun h => absurd h (by simp [hm k]),
      (hk k).2.2.2⟩, ?_⟩
  obtain rfl : g = fun _ => 1 := funext fun k => (hk k).2.2.2 (hm k)
  exact (hh _ (hi.2.1 _ _ hx.1) R).symm

/-- Isomorphic connections give equal values to a cylinder function without marked loops. -/
theorem eval_eq_of_carries (D : CylinderDatum A U w) (hm : ∀ k, D.marked k = false)
    (hh : ∀ T, IsRotation T → ∀ v : Fin D.l → End3,
      D.h (fun _ => 1, fun k => T * v k * star T) = D.h (fun _ => 1, v))
    (L : SpinLift P (U \ (S ∪ w))) (L' : SpinLift Q (U \ (S ∪ w))) (hi : P.IsBundleIso Q τ)
    (hB : Carries τ B B') : D.eval L B = D.eval L' B' := by
  have e : ∀ y, D.IsValue L B y = D.IsValue L' B' y := fun y => funext fun v => propext
    ⟨isValue_of_carries D hm hh L L' hi hB,
      isValue_of_carries D hm hh L' L (isBundleIso_star hi) (carries_star hi hB)⟩
  have ev : ∀ (p q : ℝ → Prop) (hd : Decidable (∃! v, p v)) (hd' : Decidable (∃! v, q v)), p = q →
      (if h : ∃! v, p v then h.choose else 0) = if h : ∃! v, q v then h.choose else 0 := by
    rintro p q hd hd' rfl
    congr
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun y =>
    congrArg (· * D.μ y) (ev _ _ _ _ (e y)))

end FarTopology.Excision.FrameHolonomy

end
