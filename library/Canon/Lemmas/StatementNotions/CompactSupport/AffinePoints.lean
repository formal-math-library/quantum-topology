/-
The points of an affine open are the points of its algebra of functions.
-/
import Canon.Lemmas.AlgebraicGeometry.HolomorphicExtension.NaturalTopology
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints

/-!
# Points of affine opens

For a scheme over `ℂ` the complex points in an affine open, with the analytic topology, are the
algebra maps from its functions to `ℂ`, with the topology of pointwise convergence.

## Main definitions

* `StatementNotions.SchemePoints.pointsInHomeo`: this homeomorphism.
-/

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace StatementNotions.SchemePoints

attribute [local instance] Algebra.pointTopology

variable {X : Over (Spec (CommRingCat.of ℂ))} {U : X.left.Opens}

/-- The points of an affine open are the points of its algebra of functions. -/
def pointsInHomeo [Algebra ℂ Γ(X.left, U)] (hA : algebraMap ℂ Γ(X.left, U) = constHom U)
    (hU : IsAffineOpen U) : pointsIn U ≃ₜ (Γ(X.left, U) →ₐ[ℂ] ℂ) where
  toFun p :=
    { evalHom p.1 p.2 with
      commutes' := fun c => by rw [hA]; exact DFunLike.congr_fun (evalHom_comp_constHom p.1 p.2) c }
  invFun χ := ⟨pointOfHom hU χ.toRingHom (hA ▸ χ.comp_algebraMap), pointOfHom_mem hU _ _⟩
  left_inv p := Subtype.ext (toHom_injective (eq_specMap_evalHom hU p.1 p.2))
  right_inv χ := AlgHom.ext fun f => DFunLike.congr_fun (evalHom_pointOfHom hU χ.toRingHom
    (hA ▸ χ.comp_algebraMap) (pointOfHom_mem hU _ _)) f
  continuous_toFun := continuous_induced_rng.2 (continuous_pi continuous_evalHom)
  continuous_invFun := by
    let π := (MvPolynomial.aeval (R := ℂ) (id : Γ(X.left, U) → Γ(X.left, U))).toRingHom
    have hX : ∀ f, π (.X f) = f := MvPolynomial.aeval_X id
    have hC : π.comp MvPolynomial.C = constHom U :=
      RingHom.ext fun c => (MvPolynomial.aeval_C _ c).trans (DFunLike.congr_fun hA c)
    have hev (χ : Γ(X.left, U) →ₐ[ℂ] ℂ) (P) : MvPolynomial.eval χ P = χ (π P) := by
      have : MvPolynomial.aeval χ = χ.comp (MvPolynomial.aeval id) :=
        MvPolynomial.algHom_ext fun f => by simp
      exact (congrFun (MvPolynomial.aeval_eq_eval _) P).symm.trans
        (DFunLike.congr_fun this P)
    have hπ : Function.Surjective π := fun f => ⟨_, hX f⟩
    have hz (χ : Γ(X.left, U) →ₐ[ℂ] ℂ) : ∀ q ∈ RingHom.ker π, MvPolynomial.eval χ q = 0 :=
      fun q hq => by rw [hev, (RingHom.mem_ker).1 hq, map_zero]
    refine ((continuous_chartEquiv_symm hU hπ hC).comp
      (continuous_induced_dom.subtype_mk hz)).congr fun χ => Subtype.ext ?_
    have : evalOfZero hπ ⟨χ, hz χ⟩ = χ.toRingHom := RingHom.ext fun f => by
      obtain ⟨P, rfl⟩ := hπ f
      rw [evalOfZero_apply]
      exact hev χ P
    simp only [← this]
    rfl

/-- A function takes its value at the point. -/
theorem pointsInHomeo_apply [Algebra ℂ Γ(X.left, U)] (hA : algebraMap ℂ Γ(X.left, U) = constHom U)
    (hU : IsAffineOpen U) (p : pointsIn U) (f : Γ(X.left, U)) :
    pointsInHomeo hA hU p f = evalHom p.1 p.2 f := rfl

end StatementNotions.SchemePoints
