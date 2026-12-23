/-
Fillings of the solid torus along the curves `u ↦ (u ^ a, u ^ b)` of its boundary torus.
-/
import Canon.Manifold3.LensSpace
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.LensSpace.Filling
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Topology.SphereDouble

/-!
# Fillings of the solid torus

The curve `u ↦ (u ^ a, u ^ b)` on the boundary torus `∂D² × S¹` of the solid torus `D² × S¹`
runs `a` times around the disc factor and `b` times along the circle factor. This file
determines the Dehn fillings of the solid torus along these curves.

* `Surgery.Unknot.isDehnFilling_solidTorus_lensSpace`: the lens space `L(p, q)` is the filling
  along `u ↦ (u ^ (-q), u ^ p)`.
* `Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff`: for `p ≥ 1` and `a` coprime to `p`,
  the fillings along `u ↦ (u ^ a, u ^ p)` are the spaces homeomorphic to `L(p, a)`.
* `Surgery.Unknot.isCoprime_of_isDehnFilling_solidTorus`: a filling along `u ↦ (u ^ a, u ^ b)`
  exists only for coprime `a` and `b`.
* `Surgery.Unknot.pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling`: the
  fundamental group of a filling along `u ↦ (u ^ a, u ^ b)` is cyclic of order `|b|`, infinite
  cyclic for `b = 0`.
* `Surgery.Unknot.isDehnFilling_solidTorus_sphere_iff`: the filling is the 3-sphere exactly when
  `b = ± 1`.

None of this uses tubes of knots: the statements are about `Manifold3.IsDehnFilling` only.
-/

open Metric Real

namespace Surgery.Unknot

/-- The lens space `L(p, q)` is the solid torus `D² × S¹` filled along the curve
`u ↦ (u ^ (-q), u ^ p)` of its boundary torus, for `p ≥ 1` and `q` coprime to `p`. -/
theorem isDehnFilling_solidTorus_lensSpace (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) :
    Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ (-q) : Circle) : ℂ),
        mem_closedBall_zero_iff.2 (u ^ (-q)).norm_coe.le⟩, u ^ p))
      (Manifold3.LensSpace p q) := by
  obtain ⟨j, g, hj, hg, hU, hI, hB, hM, -, -⟩ :=
    Manifold3.ComplexSphere.exists_filling_of_cyclic
      (f := Manifold3.LensSpace.mk p q) isQuotientMap_quotient_mk'
      (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp.ne' hpq
      (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p q))
  refine Manifold3.IsDehnFillingGluing.isDehnFilling_solidTorus (j := j) (g := fun _ => g)
    ⟨hj, fun _ => hg, fun i k hik => absurd (Subsingleton.elim i k) hik, ?_,
      fun _ => hI, fun _ => hB, fun _ u => hM u⟩
  rw [Set.iUnion_const]
  exact hU

/-- The solid torus `D² × S¹` filled along its meridian `u ↦ (u, 1)` is `S² × S¹`: the two solid
tori are the parts of `S² × S¹` over the two hemispheres. -/
theorem isDehnFilling_solidTorus_sphere_prod_circle :
    Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1}) (fun _ => Manifold3.solidTorusMeridian)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  refine Manifold3.IsDehnFillingGluing.isDehnFilling_solidTorus
    (j := Complex.hemisphereProd (-1)) (g := fun _ => Complex.hemisphereProd 1)
    ⟨Complex.isClosedEmbedding_hemisphereProd _, fun _ => Complex.isClosedEmbedding_hemisphereProd _,
      fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
      fun _ u => ?_⟩
  · rw [Set.iUnion_const, Set.union_comm]
    exact Complex.range_hemisphereProd_union
  · rw [Set.inter_comm]
    exact Complex.range_hemisphereProd_inter (-1)
  · rw [← Complex.range_hemisphereProd_inter 1, ← Complex.range_hemisphereProd_inter (-1)]
  · exact Complex.hemisphereProd_eq_iff.mpr ⟨rfl, Or.inr (Circle.norm_coe u)⟩

/-- If the map `u ↦ (u ^ a, u ^ b)` of the circle into the torus is injective, then `a` and `b`
are coprime. -/
theorem isCoprime_of_injective_zpow {a b : ℤ}
    (h : Function.Injective fun u : Circle => (u ^ a, u ^ b)) : IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hd
  obtain ⟨n, hn, hna, hnb⟩ : ∃ n : ℕ, 1 < n ∧ (n : ℤ) ∣ a ∧ (n : ℤ) ∣ b := by
    rcases Nat.eq_zero_or_pos (Int.gcd a b) with h0 | h0
    · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h0
      exact ⟨2, one_lt_two, dvd_zero _, dvd_zero _⟩
    · exact ⟨Int.gcd a b, by omega, Int.gcd_dvd_left a b, Int.gcd_dvd_right a b⟩
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div n (by omega)
  have h1 : Circle.exp (2 * π / n) = 1 := by
    apply h
    simp only [one_zpow]
    rw [(hζ.zpow_eq_one_iff_dvd a).2 hna, (hζ.zpow_eq_one_iff_dvd b).2 hnb]
  exact hζ.ne_one hn h1

variable {W : Type*} [TopologicalSpace W]

/-- The solid torus can be filled along the curve `u ↦ (u ^ a, u ^ b)` only if `a` and `b` are
coprime: otherwise the curve is not simple. -/
theorem isCoprime_of_isDehnFilling_solidTorus {a b : ℤ}
    (h : Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b))
      W) : IsCoprime a b := by
  obtain ⟨-, -, j, g, hj, hg, -, -, -, -, hm⟩ := h
  refine isCoprime_of_injective_zpow fun u v huv => ?_
  have h1 : u ^ a = v ^ a := congrArg Prod.fst huv
  have h2 : u ^ b = v ^ b := congrArg Prod.snd huv
  have h3 : g 0 (Manifold3.solidTorusMeridian u) = g 0 (Manifold3.solidTorusMeridian v) := by
    rw [hm, hm]
    simp only [h1, h2]
  have h4 := (hg 0).injective h3
  exact Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h4)

/-- Reversing the direction of the curve `u ↦ (u ^ a, u ^ b)` does not change the fillings of the
solid torus along it. -/
theorem isDehnFilling_solidTorus_neg {a b : ℤ}
    (h : Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b))
      W) :
    Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ (-a) : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ (-a)).norm_coe.le⟩,
        u ^ (-b))) W := by
  refine h.of_inv_curve fun _ => Or.inr ?_
  funext u
  refine Prod.ext (Subtype.ext ?_) ?_
  · show ((u ^ (-a) : Circle) : ℂ) = ((u⁻¹ ^ a : Circle) : ℂ)
    rw [inv_zpow, zpow_neg]
  · show u ^ (-b) = u⁻¹ ^ b
    rw [inv_zpow, zpow_neg]

/-- A filling of the solid torus along the curve `u ↦ (u ^ a, u ^ p)`, `p ≥ 1`, is homeomorphic
to the lens space `L(p, -a)`. -/
theorem nonempty_homeomorph_lensSpace_of_isDehnFilling (p : ℕ) (hp : 0 < p) {a : ℤ}
    (h : Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩,
        u ^ (p : ℤ))) W) :
    Nonempty (W ≃ₜ Manifold3.LensSpace p (-a)) := by
  have hc : IsCoprime (p : ℤ) (-a) := (isCoprime_of_isDehnFilling_solidTorus h).symm.neg_right
  have h' := isDehnFilling_solidTorus_lensSpace p hp (-a) hc
  simp only [neg_neg] at h'
  simp only [zpow_natCast] at h
  exact h.nonempty_homeomorph h'

/-- A filling of the solid torus along the curve `u ↦ (u ^ a, 1)`, which is the meridian or its
inverse, is homeomorphic to `S² × S¹`. -/
theorem nonempty_homeomorph_sphere_prod_circle_of_isDehnFilling {a : ℤ}
    (h : Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩,
        u ^ (0 : ℤ))) W) :
    Nonempty (W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  have key : ∀ {a : ℤ}, a = 1 →
      Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩,
          u ^ (0 : ℤ))) W →
      Nonempty (W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
    rintro a rfl h
    have hc : (fun (_ : Fin 1) (u : Circle) => ((⟨((u ^ (1 : ℤ) : Circle) : ℂ),
        mem_closedBall_zero_iff.2 (u ^ (1 : ℤ)).norm_coe.le⟩, u ^ (0 : ℤ)) :
          closedBall (0 : ℂ) 1 × Circle)) = fun _ => Manifold3.solidTorusMeridian := by
      funext _ u
      refine Prod.ext (Subtype.ext ?_) ?_
      · show ((u ^ (1 : ℤ) : Circle) : ℂ) = (u : ℂ)
        rw [zpow_one]
      · show u ^ (0 : ℤ) = 1
        rw [zpow_zero]
    rw [hc] at h
    exact h.nonempty_homeomorph isDehnFilling_solidTorus_sphere_prod_circle
  rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 (isCoprime_of_isDehnFilling_solidTorus h))
    with ha | ha
  · exact key ha h
  · have h' := isDehnFilling_solidTorus_neg h
    rw [neg_zero] at h'
    exact key (by omega) h'

/-- A filling of the solid torus along the curve `u ↦ (u ^ a, u ^ b)` is path connected, and its
fundamental group is cyclic of order `|b|`, infinite cyclic for `b = 0`, at every base point. -/
theorem pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling {a b : ℤ}
    (h : Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b))
      W) :
    PathConnectedSpace W ∧
      ∀ x : W, Nonempty (FundamentalGroup W x ≃* Multiplicative (ZMod b.natAbs)) := by
  -- the case of a non-negative exponent `b = n`
  have key : ∀ (n : ℕ) (a : ℤ),
      Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩,
          u ^ (n : ℤ))) W →
      PathConnectedSpace W ∧
        ∀ x : W, Nonempty (FundamentalGroup W x ≃* Multiplicative (ZMod n)) := by
    intro n a h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨e₀⟩ := nonempty_homeomorph_sphere_prod_circle_of_isDehnFilling h
      let e : W ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        e₀.trans (Homeomorph.prodComm _ _)
      have h2 := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
      refine ⟨e.symm.surjective.pathConnectedSpace e.symm.continuous, fun x => ?_⟩
      exact ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)).trans
        ((FundamentalGroup.fstMulEquiv (e x).1 (e x).2).trans
          (Circle.fundamentalGroupEquiv (e x).1))⟩
    · obtain ⟨e⟩ := nonempty_homeomorph_lensSpace_of_isDehnFilling n hn h
      have hq : Topology.IsQuotientMap (Manifold3.LensSpace.mk n (-a)) :=
        isQuotientMap_quotient_mk'
      have := Manifold3.ComplexSphere.simplyConnectedSpace
      have hL : PathConnectedSpace (Manifold3.LensSpace n (-a)) :=
        hq.surjective.pathConnectedSpace hq.continuous
      refine ⟨e.symm.surjective.pathConnectedSpace e.symm.continuous, fun x => ?_⟩
      obtain ⟨e'⟩ := Manifold3.ComplexSphere.nonempty_fundamentalGroup_mulEquiv_of_cyclic hq
        (Circle.isPrimitiveRoot_exp_two_pi_div n hn.ne') hn
        (isCoprime_of_isDehnFilling_solidTorus h).symm.neg_right
        (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid n (-a))) (e x)
      exact ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)).trans e'⟩
  rcases le_total 0 b with hb | hb
  · have hb' : b = (b.natAbs : ℤ) := by omega
    rw [hb'] at h
    exact key b.natAbs a h
  · have h' := isDehnFilling_solidTorus_neg h
    have hb' : -b = (b.natAbs : ℤ) := by omega
    rw [hb'] at h'
    exact key b.natAbs (-a) h'

/-- The solid torus filled along the curve `u ↦ (u ^ a, u ^ b)` is the 3-sphere exactly when
`b = ± 1`. -/
theorem isDehnFilling_solidTorus_sphere_iff (a b : ℤ) :
    Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ b = 1 ∨ b = -1 := by
  constructor
  · intro h
    have h3 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance
    obtain ⟨e⟩ := (pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling h).2 x
    have h1 : b.natAbs = 1 := by
      rw [← Nat.card_zmod b.natAbs, ← Nat.card_congr (Multiplicative.toAdd (α := ZMod b.natAbs)),
        ← Nat.card_congr e.toEquiv]
      exact Nat.card_unique
    omega
  · -- the lens space `L(1, q)` is the 3-sphere
    have key : ∀ a : ℤ, Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩,
          u ^ (1 : ℤ))) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
      intro a
      have h' := isDehnFilling_solidTorus_lensSpace 1 one_pos (-a) isCoprime_one_left
      simp only [neg_neg, pow_one] at h'
      have hq : IsHomeomorph (Manifold3.LensSpace.mk 1 (-a)) := by
        rw [isHomeomorph_iff_isQuotientMap_injective]
        refine ⟨isQuotientMap_quotient_mk', fun x y hxy => ?_⟩
        obtain ⟨k, h₀, h₁⟩ := (Quotient.eq (r := Manifold3.lensSetoid 1 (-a))).1 hxy
        have hζ : Circle.exp (2 * π / (1 : ℕ)) = 1 := by simp
        rw [hζ] at h₀ h₁
        apply Manifold3.ComplexSphere.ext <;> simp_all
      obtain ⟨e⟩ := Manifold3.ComplexSphere.nonempty_homeomorph_real_sphere
      have h'' := h'.of_homeomorph_right ((hq.homeomorph _).symm.trans e)
      simp only [zpow_one]
      exact h''
    rintro (rfl | rfl)
    · exact key a
    · have h := isDehnFilling_solidTorus_neg (key (-a))
      rw [neg_neg] at h
      exact h

/-- The solid torus filled along the curve `u ↦ (u ^ a, u ^ b)` is not the 3-sphere if
`|b| ≥ 2` or `b = 0`. -/
theorem not_isDehnFilling_solidTorus_sphere {a b : ℤ} (hb : 2 ≤ b.natAbs ∨ b = 0) :
    ¬ Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isDehnFilling_solidTorus_sphere_iff]
  omega

/-- For `p ≥ 1` and `a` coprime to `p`, the fillings of the solid torus along the curve
`u ↦ (u ^ a, u ^ p)` are the spaces homeomorphic to the lens space `L(p, a)`. -/
theorem isDehnFilling_solidTorus_lensSpace_iff (p : ℕ) (hp : 0 < p) (a : ℤ)
    (hpa : IsCoprime (p : ℤ) a) :
    Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩,
        u ^ (p : ℤ))) W ↔ Nonempty (Manifold3.LensSpace p a ≃ₜ W) := by
  obtain ⟨e, -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_modEq_neg
    (f := Manifold3.LensSpace.mk p (-a)) (g := Manifold3.LensSpace.mk p a)
    isQuotientMap_quotient_mk' isQuotientMap_quotient_mk' (Circle.exp_two_pi_div_pow_self p)
    (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p (-a)))
    (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p a)) (by rw [neg_neg])
  have h₀ := (isDehnFilling_solidTorus_lensSpace p hp (-a) hpa.neg_right).of_homeomorph_right e
  simp only [neg_neg] at h₀
  constructor
  · intro h
    simp only [zpow_natCast] at h
    exact h₀.nonempty_homeomorph h
  · rintro ⟨e'⟩
    simp only [zpow_natCast]
    exact h₀.of_homeomorph_right e'

end Surgery.Unknot
