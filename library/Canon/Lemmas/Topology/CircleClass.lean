import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Topology.CircleMonodromy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The class of a map to the circle

A continuous map `f : N → S¹` induces a homomorphism `π₁(N, x₀) → π₁(S¹, f x₀) ≅ ℤ`, its
class in `H¹(N; ℤ)`.  This file shows, in terms of the isomorphism `Circle.fundamentalGroupEquiv`
of the lemma library, that the class

* can be computed from the monodromy of the covering `Circle.exp : ℝ → Circle`
  (`Circle.monodromy_exp_eq_fundamentalGroupEquiv`, `Circle.ofAdd_round_monodromy_exp`);
* is multiplicative in `f` for the pointwise product of maps to the circle
  (`Circle.fundamentalGroupEquiv_map_mul`, `Circle.fundamentalGroupEquiv_map_inv'`);
* depends only on the homotopy class of `f` (`Circle.fundamentalGroupEquiv_map_eq_of_homotopic`);
* determines the homotopy class of `f` when `N` is path-connected and locally path-connected
  (`Circle.homotopic_of_fundamentalGroupEquiv_map_eq`).

The last two say that `[N, S¹] → Hom(π₁(N), ℤ)` is well defined and injective.  The file
begins with a remark on homomorphisms to the integers: they are all multiples of any
isomorphism (`MonoidHom.exists_eq_zpow_of_bijective`), and a homomorphism from the
fundamental group of a product splits into its restrictions to the factors
(`FundamentalGroup.exists_eq_mul_of_prod`).
-/

/-- If `ψ : G → ℤ` is an isomorphism of groups, every homomorphism `G → ℤ` is a multiple of
`ψ`. -/
theorem MonoidHom.exists_eq_zpow_of_bijective {G : Type*} [Group G] (ψ : G →* Multiplicative ℤ)
    (hψ : Function.Bijective ψ) (φ : G →* Multiplicative ℤ) : ∃ n : ℤ, φ = ψ ^ n := by
  obtain ⟨g, hg⟩ := hψ.2 (Multiplicative.ofAdd 1)
  refine ⟨Multiplicative.toAdd (φ g), MonoidHom.ext fun γ => ?_⟩
  have hγ : γ = g ^ Multiplicative.toAdd (ψ γ) := by
    apply hψ.1
    apply Multiplicative.toAdd.injective
    rw [map_zpow, hg, toAdd_zpow]
    simp
  show φ γ = ψ γ ^ Multiplicative.toAdd (φ g)
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow]
  conv_lhs => rw [hγ, map_zpow, toAdd_zpow]
  simp [mul_comm]

namespace FundamentalGroup

open CategoryTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps induce the same map on fundamental groups, up to the change of base point
along the track of the base point under the homotopy. -/
theorem map_eq_mulEquivOfPath_of_homotopy {f g : C(X, Y)} (F : f.Homotopy g) (x₀ : X)
    (γ : FundamentalGroup X x₀) :
    map g x₀ γ = fundamentalGroupMulEquivOfPath (F.evalAt x₀) (map f x₀ γ) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath γ)
  have h1 : Path.Homotopic.Quotient.mk ((p.map f.continuous).trans (F.evalAt x₀)) =
      Path.Homotopic.Quotient.mk ((F.evalAt x₀).trans (p.map g.continuous)) :=
    Quotient.sound (Path.Homotopic.map_trans_evalAt F p)
  have h2 : (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.map f.continuous)) :
        FundamentalGroupoid.mk (f x₀) ⟶ FundamentalGroupoid.mk (f x₀)) ≫
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.evalAt x₀)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.evalAt x₀)) ≫
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.map g.continuous)) :
        FundamentalGroupoid.mk (g x₀) ⟶ FundamentalGroupoid.mk (g x₀)) := h1
  show (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.map g.continuous)) :
        FundamentalGroupoid.mk (g x₀) ⟶ FundamentalGroupoid.mk (g x₀)) =
    Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.evalAt x₀))) ≫
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.map f.continuous)) :
        FundamentalGroupoid.mk (f x₀) ⟶ FundamentalGroupoid.mk (f x₀)) ≫
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.evalAt x₀))
  rw [h2]
  simp

/-- A homomorphism from the fundamental group of a product to a monoid is the product of its
restrictions to the two factors, applied to the two coordinate loops. -/
theorem exists_eq_mul_of_prod {M : Type*} [Monoid M] (x : X) (y : Y)
    (φ : FundamentalGroup (X × Y) (x, y) →* M) :
    ∃ (φ₁ : FundamentalGroup X x →* M) (φ₂ : FundamentalGroup Y y →* M),
      ∀ γ : FundamentalGroup (X × Y) (x, y),
        φ γ = φ₁ (map ContinuousMap.fst (x, y) γ) * φ₂ (map ContinuousMap.snd (x, y) γ) := by
  refine ⟨(φ.comp (prodMulEquiv x y).symm.toMonoidHom).comp (MonoidHom.inl _ _),
    (φ.comp (prodMulEquiv x y).symm.toMonoidHom).comp (MonoidHom.inr _ _), fun γ => ?_⟩
  obtain ⟨α, hα⟩ : ∃ α : FundamentalGroup X x, α = map ContinuousMap.fst (x, y) γ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : FundamentalGroup Y y, β = map ContinuousMap.snd (x, y) γ := ⟨_, rfl⟩
  have h : γ = (prodMulEquiv x y).symm (α, 1) * (prodMulEquiv x y).symm (1, β) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, MulEquiv.eq_symm_apply, hα, hβ]
    exact Prod.ext (prodMulEquiv_fst x y γ) (prodMulEquiv_snd x y γ)
  have key : φ γ = φ ((prodMulEquiv x y).symm (α, 1)) * φ ((prodMulEquiv x y).symm (1, β)) := by
    rw [← map_mul, ← h]
  subst hα hβ
  exact key

end FundamentalGroup

namespace Circle

open unitInterval Real

variable {N : Type*} [TopologicalSpace N]

/-- The monodromy of the covering `Circle.exp` along a loop class at `z`, started at `arg z`,
ends at `arg z + k * 2π`, where `k` is the integer that `fundamentalGroupEquiv` assigns to the
class. -/
theorem monodromy_exp_eq_fundamentalGroupEquiv (z : Circle) (γ : FundamentalGroup Circle z) :
    (Circle.isCoveringMap_exp.monodromy γ
      (⟨Complex.arg z, Circle.exp_arg z⟩ : Circle.exp ⁻¹' {z}) : ℝ) =
      Complex.arg z + (Multiplicative.toAdd (fundamentalGroupEquiv z γ) : ℤ) * (2 * π) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  obtain ⟨Γ, hΓ⟩ := exists_lift_exp p
  have h1 : Γ 1 = Γ 0 + (Multiplicative.toAdd (fundamentalGroupEquiv z
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) : ℤ) * (2 * π) :=
    (fundamentalGroupEquiv_apply_eq_iff p Γ hΓ _).1 rfl
  have h2 := monodromy_exp_mk_eq p Γ hΓ
  rw [h1] at h2
  rw [h2]
  ring

/-- The integer `fundamentalGroupEquiv z γ` is recovered from the monodromy of `Circle.exp`
along `γ` by dividing the displacement of the point `arg z` by `2π` and rounding. -/
theorem ofAdd_round_monodromy_exp (z : Circle) (γ : FundamentalGroup Circle z) :
    Multiplicative.ofAdd (round (((Circle.isCoveringMap_exp.monodromy γ
      (⟨Complex.arg z, Circle.exp_arg z⟩ : Circle.exp ⁻¹' {z}) : ℝ) - Complex.arg z) /
        (2 * π))) = fundamentalGroupEquiv z γ := by
  rw [monodromy_exp_eq_fundamentalGroupEquiv, add_sub_cancel_left, round_int_mul_two_pi_div]
  rfl

/-- The class of a map to the circle depends only on its homotopy class. -/
theorem fundamentalGroupEquiv_map_eq_of_homotopic {f g : C(N, Circle)} (h : f.Homotopic g)
    (x₀ : N) (γ : FundamentalGroup N x₀) :
    fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) =
      fundamentalGroupEquiv (g x₀) (FundamentalGroup.map g x₀ γ) := by
  obtain ⟨F⟩ := h
  rw [FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy F x₀ γ,
    fundamentalGroupEquiv_mulEquivOfPath]

/-- The class of a pointwise product of two maps to the circle is the product (in additive
terms, the sum) of their classes. -/
theorem fundamentalGroupEquiv_map_mul (f g : C(N, Circle)) (x₀ : N)
    (γ : FundamentalGroup N x₀) :
    fundamentalGroupEquiv ((f * g) x₀) (FundamentalGroup.map (f * g) x₀ γ) =
      fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) *
        fundamentalGroupEquiv (g x₀) (FundamentalGroup.map g x₀ γ) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  obtain ⟨Γ, hΓ⟩ := exists_lift_exp (p.map f.continuous)
  obtain ⟨Δ, hΔ⟩ := exists_lift_exp (p.map g.continuous)
  set k : ℤ := Multiplicative.toAdd (fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))) with hk
  set m : ℤ := Multiplicative.toAdd (fundamentalGroupEquiv (g x₀) (FundamentalGroup.map g x₀
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))) with hm
  have h1 : Γ 1 = Γ 0 + k * (2 * π) :=
    (fundamentalGroupEquiv_apply_eq_iff (p.map f.continuous) Γ hΓ k).1 rfl
  have h2 : Δ 1 = Δ 0 + m * (2 * π) :=
    (fundamentalGroupEquiv_apply_eq_iff (p.map g.continuous) Δ hΔ m).1 rfl
  have h3 : fundamentalGroupEquiv ((f * g) x₀) (FundamentalGroup.map (f * g) x₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
      Multiplicative.ofAdd (k + m) := by
    refine (fundamentalGroupEquiv_apply_eq_iff (p.map (f * g).continuous) (Γ + Δ)
      (fun t => ?_) (k + m)).2 ?_
    · show Circle.exp (Γ t + Δ t) = f (p t) * g (p t)
      rw [Circle.exp_add, hΓ t, hΔ t]
      rfl
    · show Γ 1 + Δ 1 = Γ 0 + Δ 0 + ((k + m : ℤ) : ℝ) * (2 * π)
      rw [h1, h2]
      push_cast
      ring
  rw [h3]
  rfl

/-- The class of the pointwise inverse of a map to the circle is the inverse (in additive
terms, the negative) of its class. -/
theorem fundamentalGroupEquiv_map_inv' (f : C(N, Circle)) (x₀ : N) (γ : FundamentalGroup N x₀) :
    fundamentalGroupEquiv (f⁻¹ x₀) (FundamentalGroup.map f⁻¹ x₀ γ) =
      (fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ))⁻¹ := by
  have h := fundamentalGroupEquiv_map_mul f f⁻¹ x₀ γ
  have h1 : f * f⁻¹ = ContinuousMap.const N (1 : Circle) := by
    ext x
    simp
  have h2 : fundamentalGroupEquiv ((f * f⁻¹) x₀) (FundamentalGroup.map (f * f⁻¹) x₀ γ) = 1 := by
    rw [h1]
    have : FundamentalGroup.map (ContinuousMap.const N (1 : Circle)) x₀ γ = 1 :=
      map_eq_one_of_lift _ (ContinuousMap.const N (0 : ℝ)) (fun a => by simp) x₀ γ
    rw [this, map_one]
  rw [h2] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

/-- Two maps from a path-connected, locally path-connected space to the circle with the same
class are homotopic: their quotient kills the fundamental group, so it lifts to the real line,
and the straight-line contraction of the lift gives the homotopy. -/
theorem homotopic_of_fundamentalGroupEquiv_map_eq [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] (f g : C(N, Circle)) (x₀ : N)
    (h : ∀ γ : FundamentalGroup N x₀, fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) =
      fundamentalGroupEquiv (g x₀) (FundamentalGroup.map g x₀ γ)) : f.Homotopic g := by
  have hq : ∀ γ : FundamentalGroup N x₀, FundamentalGroup.map (f * g⁻¹) x₀ γ = 1 := fun γ => by
    apply (fundamentalGroupEquiv ((f * g⁻¹) x₀)).injective
    rw [fundamentalGroupEquiv_map_mul, fundamentalGroupEquiv_map_inv', h γ, mul_inv_cancel,
      map_one]
  obtain ⟨Q, hQ⟩ := exists_lift_of_forall_map_eq_one (f * g⁻¹) x₀ hq
  refine ⟨{ toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * Q p.2) * g p.2
            continuous_toFun := by
              refine (Circle.exp.continuous.comp ?_).mul (g.continuous.comp continuous_snd)
              fun_prop
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_ }⟩
  · show Circle.exp ((1 - ((0 : I) : ℝ)) * Q x) * g x = f x
    rw [Set.Icc.coe_zero, sub_zero, one_mul, hQ x]
    show f x * (g x)⁻¹ * g x = f x
    rw [inv_mul_cancel_right]
  · show Circle.exp ((1 - ((1 : I) : ℝ)) * Q x) * g x = g x
    rw [Set.Icc.coe_one, sub_self, zero_mul, Circle.exp_zero, one_mul]

end Circle
