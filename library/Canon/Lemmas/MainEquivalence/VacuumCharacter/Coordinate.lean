import Canon.LanglandsStatement.ExtensionCharacter
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints

/-!
# The coordinate of a simple root at products of points

The character of a simple root on a Borel subgroup `B = N T` is trivial on `N`, as the functions of
`N` are polynomials and have no units but the scalars. So at a product `n t` of points of `N` and of
`T` the coordinate of the root has the value that it has at `n`.

## Main results

* `LanglandsStatement.IsSimpleRootCoordinate.radicalRestriction_eq_one`: the character on `N`.
* `LanglandsStatement.IsSimpleRootCoordinate.exists_radicalPoint_mul_charPoint`: products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open scoped TensorProduct MonObj

namespace PositiveGradedBialgebra

/-- A unit with value `1` at the unit point is `1`: there are no other characters. -/
theorem IsPositiveGrading.eq_one_of_isUnit {k : Type*} [Field k] [CharZero k] {H : Type*}
    [CommRing H] [Bialgebra k H] {X : Type*} [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ}
    {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜] (hA : IsPositiveGrading deg 𝒜) {h : H}
    (hu : IsUnit h) (hc : Coalgebra.counit (R := k) h = 1) : h = 1 := by
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k) 𝒜
  obtain ⟨c, -, h'⟩ :=
    (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 (hu.map (G.aevalEquiv hA).symm)
  have e : h = algebraMap k H c := by
    rw [← (G.aevalEquiv hA).apply_symm_apply h, h']
    exact (G.aevalEquiv hA).commutes c
  rw [e, Bialgebra.counit_algebraMap] at hc
  rw [e, hc, map_one]

end PositiveGradedBialgebra

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  {α : X} {ξ a : H ⧸ P.borel} (h : IsSimpleRootCoordinate P α ξ a)

include h

/-- The character of a simple root is trivial on the radical. -/
theorem IsSimpleRootCoordinate.radicalRestriction_eq_one (hH : IsReductive k H) :
    P.radicalRestriction ξ = 1 := by
  classical
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hH
  have hc : Coalgebra.counit (R := k) ξ = 1 := by
    refine (CoalgHomClass.counit_comp_apply P.torusRestriction ξ).symm.trans ?_
    exact (congrArg _ h.character_torus).trans (by simp)
  have hg := IsGroupLikeElem.map P.radicalRestriction ⟨hc, h.comul_character⟩
  exact hA.eq_one_of_isUnit hg.isUnit hg.counit_eq_one

/-- The values at a product of points of the radical and of the torus. -/
theorem IsSimpleRootCoordinate.exists_radicalPoint_mul_charPoint (hH : IsReductive k H)
    {A : CommAlgCat.{u} k} (g : Points k (H ⧸ P.radical) A) (t : Multiplicative X →* A) :
    ∃ b : H ⧸ P.borel →ₐ[k] A,
      (BorelTorus.radicalPoint A g ≫ P.radicalInclusion) * (charPoint t ≫ P.torusInclusion) =
          algHomEquivSpec b ∧
        b ξ = t (Multiplicative.ofAdd α) ∧ b a = pointHom g (P.radicalRestriction a) := by
  let g' : WithConv (H ⧸ P.borel →ₐ[k] A) := WithConv.toConv
    ((pointHom g).comp (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical))
  let t' : WithConv (H ⧸ P.borel →ₐ[k] A) := WithConv.toConv
    ((AddMonoidAlgebra.lift k A X t).comp
      (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X))
  have hξ := h.radicalRestriction_eq_one hH
  have hg : g'.ofConv ξ = 1 := (congrArg (pointHom g) hξ).trans (map_one _)
  have ht : t'.ofConv ξ = t (Multiplicative.ofAdd α) :=
    (congrArg (AddMonoidAlgebra.lift k A X t) h.character_torus).trans (by simp)
  have ha : t'.ofConv a = 0 :=
    (congrArg (AddMonoidAlgebra.lift k A X t) h.coordinate_torus).trans (map_zero _)
  refine ⟨(g' * t').ofConv, ?_, ?_, ?_⟩
  · rw [algHomEquivSpec_mul]
    exact congrArg₂ (· * ·) (algHomEquivSpec_comp _ _).symm (algHomEquivSpec_comp _ _).symm
  · have e : (g' * t').ofConv ξ = g'.ofConv ξ * t'.ofConv ξ := by
      rw [AlgHom.convMul_apply, h.comul_character, Algebra.TensorProduct.lift_tmul]
    rw [e, hg, ht, one_mul]
  · have e : (g' * t').ofConv a = g'.ofConv ξ * t'.ofConv a + g'.ofConv a * t'.ofConv 1 := by
      rw [AlgHom.convMul_apply, h.comul_coordinate, map_add, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.lift_tmul]
    rw [e, ha, mul_zero, zero_add, map_one, mul_one]
    rfl

end LanglandsStatement
