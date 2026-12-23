import Canon.Lemmas.MainEquivalence.DeepBundles.RadicalPoints
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalLoops
import Canon.Lemmas.MainEquivalence.Parabolic.RegularTwist

/-!
# The bound given by a representation with a highest line

Let `V` be an irreducible representation of a reductive group whose highest part for a dominant
one-parameter group `l` is a line. On the Levi subgroup of `l` its matrix may be divided by the
character of this line. The points of the Levi subgroup at which the quotient is integral conjugate
integral points of the unipotent group of `l` to integral ones.

## Main definitions and results

* `MainEquivalence.leviMatrix`: the quotient.
* `MainEquivalence.isComatrix_leviMatrix`: it is the matrix of a representation.
* `MainEquivalence.keepsIntegralPoints_leviMatrix`: the integral points.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

/-- Multiples of all matrix coefficients are integral as soon as they are so in one basis. -/
theorem exists_mul_pointHom_coeffMap_eq {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {V : FDComod k H} {A K : Type u} [CommRing A] [Algebra k A] [CommRing K]
    [Algebra k K] {j : A →ₐ[k] K} {g : Points k H K} {t : K} {n : ℕ} (e : Module.Basis (Fin n) k V)
    (h : ∀ a b, ∃ s, t * pointHom g (FDComod.coeff V e a b) = j s) (η : V →ₗ[k] k) (w : V) :
    ∃ s, t * pointHom g (FDComod.coeffMap V η w) = j s := by
  choose s hs using h
  have hw : FDComod.coeffMap V η w =
      ∑ b, ∑ i, (e.repr w b * η (e i)) • FDComod.coeff V e i b := by
    conv_lhs => rw [← e.sum_repr w, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, FDComod.coeffMap_apply, FDComod.coact_basis, map_sum, map_sum, Finset.smul_sum]
    simp [mul_smul]
  refine ⟨∑ b, ∑ i, (e.repr w b * η (e i)) • s i b, ?_⟩
  rw [hw, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, mul_smul_comm, hs]

section Characters

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {V : FDComod k H} {χ : X}
  {v : V} {ξ : V →ₗ[k] k}

variable (φ l) in
/-- The matrix of a representation on the Levi subgroup, divided by its highest coefficient. -/
def leviMatrix {n : ℕ} (e : Module.Basis (Fin n) k V) (ξ : V →ₗ[k] k) (v : V) (a b : Fin n) :
    H ⧸ fixedIdeal (innerAction φ) l :=
  Ideal.Quotient.mk _ (FDComod.coeff V e a b) *
    antipode k (Ideal.Quotient.mk (fixedIdeal (innerAction φ) l) (FDComod.coeffMap V ξ v))

variable (hv : FDComod.weightSpace φ V χ = k ∙ v)
  (hξv : ξ v = 1) (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace φ V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace φ V ν ≠ ⊥ → l ν < l χ)

include hv hξv hξ hlt

/-- The highest coefficient of a representation whose highest part is a line is a character of the
Levi subgroup. -/
theorem isGroupLikeElem_highestCoefficient : IsGroupLikeElem k
      (Ideal.Quotient.mk (fixedIdeal (innerAction φ) l) (FDComod.coeffMap V ξ v)) where
  counit_eq_one := by
    change Coalgebra.counit (R := k) (FDComod.coeffMap V ξ v) = 1
    rw [FDComod.counit_coeffMap, hξv]
  comul_eq_tmul_self := by
    let L := H ⧸ fixedIdeal (innerAction φ) l
    let p : Points k L (L ⊗[k] L) := Points.ofAlgHom k L Algebra.TensorProduct.includeLeft
    let q : Points k L (L ⊗[k] L) := Points.ofAlgHom k L Algebra.TensorProduct.includeRight
    have h := pointHom_levi_mul_coeffMap hv hξv hξ hlt (m := subgroupPoints _ p)
      (fun a ha ↦ subgroupPoints_vanish _ p ha) (subgroupPoints _ q) v
    rw [← map_mul] at h
    have h₁ : pointHom (p * q) (Ideal.Quotient.mk _ (FDComod.coeffMap V ξ v)) = _ := h
    rw [pointHom_mul] at h₁
    refine (DFunLike.congr_fun
      (Algebra.TensorProduct.lift_includeLeft_includeRight (R := k) (S := k) (A := L) (B := L))
      _).symm.trans (h₁.trans ?_)
    refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
    rw [mul_one, one_mul]
    rfl

/-- The matrix is that of a representation. -/
theorem isComatrix_leviMatrix {n : ℕ} (e : Module.Basis (Fin n) k V) :
    FDComod.IsComatrix (k := k) (leviMatrix φ l e ξ v) :=
  ((FDComod.isComatrix_coeff V e).map
    (i := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction φ) l))).mul_right
      (isGroupLikeElem_highestCoefficient hv hξv hξ hlt).antipode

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
/-- **The points of the Levi subgroup that are bounded by the matrix keep the integral points of the
unipotent group.** -/
theorem keepsIntegralPoints_leviMatrix {n : ℕ} (e : Module.Basis (Fin n) k V) :
    KeepsIntegralPoints (inclusionHom (attractorIdeal_le_fixedIdeal (innerAction B.torus) l))
      (leviHom (innerAction B.torus) l) (leviMatrix B.torus l e ξ v) := by
  intro A K _ _ _ _ j hj m hm g hg
  let T := innerAction B.torus
  have hx := isGroupLikeElem_highestCoefficient (φ := B.torus) hv hξv hξ hlt
  let x := Ideal.Quotient.mk (fixedIdeal T l) (FDComod.coeffMap V ξ v)
  obtain ⟨u, rfl⟩ := (Points.comap_leviHom_eq_one_iff T l).1 hg
  have h₁ := exists_mul_pointHom_coeffMap_eq (j := j) (t := pointHom m (antipode k x))
    (g := subgroupPoints _ m) e fun a b ↦ by
      obtain ⟨s, hs⟩ := hm a b
      refine ⟨s, ?_⟩
      rw [mul_comm]
      exact (map_mul _ _ _).symm.trans hs.symm
  have h₂ : pointHom m (antipode k x) *
      pointHom (subgroupPoints _ m) (FDComod.coeffMap V ξ v) = j 1 := by
    refine (map_mul (pointHom m) _ _).symm.trans ?_
    rw [map_one]
    exact (congrArg (pointHom m) hx.antipode_mul_cancel).trans (map_one _)
  obtain ⟨n', hn', h⟩ := exists_mul_levi_eq_levi_mul hH B hl hχ hv hξv hξ hlt hj
    (m := subgroupPoints _ m) (fun a ha ↦ subgroupPoints_vanish _ m ha) h₁ ⟨1, isUnit_one, h₂⟩
    (n := subgroupPoints _ u) (fun a ha ↦ subgroupPoints_vanish _ u ha)
  obtain ⟨g', rfl⟩ := exists_subgroupPoints_eq (attractorIdeal T l) fun a ha ↦
    hn' a (attractorIdeal_le_unipotentIdeal T l ha)
  refine ⟨g', subgroupPoints_injective _ ?_⟩
  rw [map_mul, map_mul, ← pointsMap_subgroupPoints, ← pointsMap_subgroupPoints,
    subgroupPoints_comap_inclusionHom, subgroupPoints_comap_inclusionHom]
  exact h

end MainEquivalence
