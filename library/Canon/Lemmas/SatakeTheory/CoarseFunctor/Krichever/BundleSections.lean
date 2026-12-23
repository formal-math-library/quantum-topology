import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.CurveTorsor

/-!
# Sections of the bundles of a torsor

A representation of a group and a torsor give a bundle on the base of the torsor.  Its sections are
the invariants of the tensor product of the representation with the functions on the torsor.  A
torsor that is given by expansions at a point is trivial near the point, so the sections are vectors
of series with values in the representation.

## Main definitions

## Main results

-/

noncomputable section

universe u

open HopfAlgebra LaurentSeries Matrix RightComodule TensorProduct

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

section Invariants

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A : Type*} [AddCommGroup A]
  [Module k A]

variable {V : FDComod.{u, u} k H} {P : RightComodule k H A} {n : ℕ}
  (b : Module.Basis (Fin n) k V)

variable {K : Type*} [CommRing K] [Algebra k K] {ε : A →ₗ[k] K ⊗[k] H}

omit [Module k A] [AddCommGroup A] in
/-- A function on the trivial torsor is determined by its translates at the unit. -/
theorem rTensor_legContract_coact (y : K ⊗[k] H) :
    (legContract (Coalgebra.counit (R := k))).rTensor H ((cofree k H K).coact y) = y := by
  induction y with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x h =>
    have key (z : H ⊗[k] H) : (legContract (Coalgebra.counit (R := k))).rTensor H
        (((x ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) * Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H) (AlgHom.id k H) z) =
            x ⊗ₜ TensorProduct.lid k H (Coalgebra.counit.rTensor H z) := by
      induction z with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, tmul_add, hx, hy]
      | tmul u v => simp [smul_tmul]
    have h₁ : x ⊗ₜ[k] h = (x ⊗ₜ 1) * (1 ⊗ₜ h) := by simp
    conv_lhs => rw [h₁, (isAlgebraCoaction_cofree k H K).coact_mul, cofree_coact_tmul_one,
      cofree_coact_one_tmul, key, Coalgebra.rTensor_counit_comul]
    simp

end Invariants

section Expansion

variable {k H R A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] {e : A →ₐ[k] k⸨X⸩} {h : k⸨X⸩} {P : AffineTorsor k H (R ⊗[k] A)}
  {δ : Derivation k P.A P.A} {ε : P.A →ₐ[k] R⸨X⸩ ⊗[k] H}

/-- Functions on the base multiply sections by their expansions. -/
theorem IsTorsorExpansion.legContract_algebraMap_mul (hP : IsTorsorExpansion e h δ ε)
    (μ : H →ₗ[k] k) (s : R ⊗[k] A) (a : P.A) :
    legContract μ (ε (algebraMap (R ⊗[k] A) P.A s * a)) =
      expandOver R e s * legContract μ (ε a) := by
  rw [map_mul, hP.map_algebraMap, legContract_tmul_one_mul]

end Expansion

end SatakeTheory.CoarseFunctor
