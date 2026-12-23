import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# Linking with a closed curve as a homomorphism on first homology

A map of a space into the complement of a closed curve in `ℝ³` gives a homomorphism on the first
homology of the space: the turns of the solid angle of the curve along the image. On a class with
a continuously differentiable image it is the linking number, and it does not see the base point.
-/

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Canon

namespace GaussIntegral

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ)
  (hγp : Function.Periodic γ 1) {X : Type*} [TopologicalSpace X]
  (f : C(X, EuclideanSpace ℝ (Fin 3))) (hf : ∀ y s, γ s ≠ f y)

/-- The solid angle of a curve along a map into its complement. -/
def angleAlong : C(X, AddCircle (1 : ℝ)) where
  toFun y := solidAngle γ (f y)
  continuous_toFun := continuous_iff_continuousAt.2 fun y =>
    (continuousAt_solidAngle hγ hγp (hf y)).comp f.continuous.continuousAt

/-- The linking with a curve, along a map into its complement. -/
def linkingWith (x : X) : AbelianizedFundamentalGroup X x →+ ℤ :=
  (Abelianization.lift ((turns (c := angleAlong hγ hγp f hf x)
    ⟨_, (QuotientAddGroup.mk_surjective _).choose_spec⟩).comp
      (FundamentalGroup.map (angleAlong hγ hγp f hf) x))).toAdditiveLeft

/-- On a loop with continuously differentiable image it is the linking number. -/
theorem linkingWith_eq_linkingNumber {x : X} (p : Path x x)
    {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hp : ∀ t : unitInterval, f (p t) = δ t)
    (h : AreDisjointLoops γ δ) :
    linkingWith hγ hγp f hf x
        (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
      linkingNumber h := by
  set e : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {angleAlong hγ hγp f hf x} :=
    ⟨_, (QuotientAddGroup.mk_surjective _).choose_spec⟩
  set θ : C(unitInterval, ℝ) := ⟨fun t => (e : ℝ) +
    (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, density γ δ s u) / (4 * Real.pi), by
      have hJ := continuous_inner_integral h.contDiff_left h.contDiff_right h.apply_ne
      have := intervalIntegral.continuous_primitive (fun a b => hJ.intervalIntegrable a b) 0
        (μ := volume)
      fun_prop⟩
  let q := p.map (angleAlong hγ hγp f hf).continuous
  have h0 : θ 0 = e := by simp [θ]
  have hθ : ∀ t, ((θ t : ℝ) : AddCircle (1 : ℝ)) = q t := fun t => by
    change _ = solidAngle γ (f (p t))
    rw [hp, solidAngle_comp_loop h]
    change ((((e : ℝ) + _ : ℝ)) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_add, e.2]
    change solidAngle γ (f x) + _ = _
    rw [← congrArg (fun y => f y) p.source, hp]
    rfl
  have hturn := turns_eq e q θ hθ h0
  have hk : ((turns e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))).toAdd : ℝ) =
      (linkingNumber h : ℝ) := by
    rw [hturn, h0, linkingNumber_cast h, gaussLinkingIntegral_eq_density]
    simp [θ, div_eq_mul_inv, mul_comm]
  exact_mod_cast hk

/-- It does not depend on the base point. -/
theorem linkingWith_conj {x y : X} (a : Path x y) (g : FundamentalGroup X x) :
    linkingWith hγ hγp f hf y
        (abelianizedClass (FundamentalGroup.fundamentalGroupMulEquivOfPath a g)) =
      linkingWith hγ hγp f hf x (abelianizedClass g) :=
  congrArg Multiplicative.toAdd (turns_map_conj (angleAlong hγ hγp f hf) a _ _ g)

end GaussIntegral

end Canon
