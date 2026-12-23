import Canon.Lemmas.MainEquivalence.DeepBundles.RadicalPoints
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalModification
import Canon.Lemmas.MainEquivalence.Parabolic.LeviMatrix

/-!
# The matrix of a representation on a parabolic subgroup

Let `V` be an irreducible representation of a reductive group whose highest part for a dominant
one-parameter group `l` is a line. The parabolic subgroup of `l` keeps this line; its matrix on `V`
may be divided by the character of the line. At the points where the quotient is integral the factor
in the unipotent group of `l` is integral.

## Main definitions and results

* `MainEquivalence.parabolicMatrix`: the quotient.
* `MainEquivalence.isComatrix_parabolicMatrix`: it is the matrix of a representation.
* `MainEquivalence.boundsKernelPart_parabolicMatrix`: the integral points.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

section Characters

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {V : FDComod k H} {χ : X}
  {v : V} {ξ : V →ₗ[k] k} {n : ℕ} (e : Module.Basis (Fin n) k V)

variable (φ l) in
/-- The matrix of a representation on a parabolic subgroup, divided by the character of the highest
line. -/
def parabolicMatrix (e : Module.Basis (Fin n) k V) (ξ : V →ₗ[k] k) (v : V) (a b : Fin n) :
    H ⧸ attractorIdeal (innerAction φ) l :=
  Ideal.Quotient.mk _ (FDComod.coeff V e a b) * leviHom (innerAction φ) l
    (antipode k (Ideal.Quotient.mk (fixedIdeal (innerAction φ) l) (FDComod.coeffMap V ξ v)))

/-- The matrix on the Levi subgroup. -/
theorem inclusionHom_parabolicMatrix (a b : Fin n) :
    inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l)
        (parabolicMatrix φ l e ξ v a b) =
      leviMatrix φ l e ξ v a b := by
  rw [parabolicMatrix, map_mul, inclusionHom_leviHom]
  rfl

variable (hv : FDComod.weightSpace φ V χ = k ∙ v)
  (hξv : ξ v = 1) (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace φ V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace φ V ν ≠ ⊥ → l ν < l χ)

include hv hξv hξ hlt in
/-- The matrix is that of a representation. -/
theorem isComatrix_parabolicMatrix :
    FDComod.IsComatrix (k := k) (parabolicMatrix φ l e ξ v) :=
  ((FDComod.isComatrix_coeff V e).map
    (i := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l))).mul_right
      ((isGroupLikeElem_highestCoefficient hv hξv hξ hlt).antipode.map (leviHom (innerAction φ) l))

include hv hξ in
/-- The highest coefficient on the parabolic subgroup comes from the Levi subgroup. -/
theorem leviHom_highestCoefficient : leviHom (innerAction φ) l
    (Ideal.Quotient.mk _ (FDComod.coeffMap V ξ v)) = Ideal.Quotient.mk _ (FDComod.coeffMap V ξ v) :=
  leviHom_of_mem _ _ (FDComod.coeffMap_mem_grading V (fun ν hν w hw ↦ hξ ν hν w hw)
    (hv ▸ Submodule.mem_span_singleton_self v)) (by simp)

end Characters

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {l : X →+ ℤ} {V : FDComod k H} {χ : X}
  {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (B : BorelTorus k H X) (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)

include hH hl hχ hv hξv hξ hlt in
/-- **The points of the parabolic subgroup that are bounded by the matrix have an integral factor in
the unipotent group.** -/
theorem boundsKernelPart_parabolicMatrix {n : ℕ} (e : Module.Basis (Fin n) k V) :
    BoundsKernelPart (inclusionHom (attractorIdeal_le_fixedIdeal (innerAction B.torus) l))
      (leviHom (innerAction B.torus) l) (parabolicMatrix B.torus l e ξ v) := by
  intro A K _ _ _ _ j hj p hp
  let T := innerAction B.torus
  let x := Ideal.Quotient.mk (fixedIdeal T l) (FDComod.coeffMap V ξ v)
  let t := pointHom p (leviHom T l (antipode k x))
  have ht : t * pointHom (subgroupPoints _ p) (FDComod.coeffMap V ξ v) = 1 := by
    change t * pointHom p (Ideal.Quotient.mk _ (FDComod.coeffMap V ξ v)) = 1
    rw [← leviHom_highestCoefficient hv hξ, ← map_mul, ← map_mul,
      (isGroupLikeElem_highestCoefficient hv hξv hξ hlt).antipode_mul_cancel, map_one, map_one]
  obtain ⟨m, g, hm, hg, h⟩ := exists_levi_mul_integral hH B hl hχ hv hξv hξ hlt hj
    (p := subgroupPoints _ p) (fun a ha ↦ subgroupPoints_vanish _ p ha) fun w ↦ by
      obtain ⟨a, ha⟩ := exists_mul_pointHom_coeffMap_eq (j := j) (t := t)
        (g := subgroupPoints _ p) e (fun a b ↦ by
          obtain ⟨s, hs⟩ := hp a b
          refine ⟨s, ?_⟩
          rw [mul_comm]
          exact ((map_mul _ _ _).symm.trans hs.symm)) ξ w
      refine ⟨a, ?_⟩
      rw [← ha, mul_left_comm, ← mul_assoc, ht, one_mul]
  obtain ⟨m, rfl⟩ := exists_subgroupPoints_eq _ hm
  obtain ⟨u, rfl⟩ := exists_subgroupPoints_eq _ hg
  let g := Points.comap (inclusionHom (k := k) (attractorIdeal_le_unipotentIdeal T l)) u
  have hg : Points.comap (leviHom T l) g = 1 := (Points.comap_leviHom_eq_one_iff T l).2 ⟨u, rfl⟩
  have h' : Points.comap (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l)) m *
      pointsMap k _ j g = p := by
    refine subgroupPoints_injective _ (Eq.trans ?_ h)
    rw [map_mul, ← pointsMap_subgroupPoints, subgroupPoints_comap_inclusionHom,
      subgroupPoints_comap_inclusionHom]
  refine ⟨g, Eq.trans ?_ h'⟩
  have h1 : Points.comap (leviHom T l) p = m := by
    rw [← h', map_mul, ← Points.pointsMap_comap, hg, map_one, mul_one]
    exact Units.ext (WithConv.ext (AlgHom.ext fun a ↦
      congrArg (pointHom m) (inclusionHom_leviHom T l a)))
  rw [h1]

end MainEquivalence
