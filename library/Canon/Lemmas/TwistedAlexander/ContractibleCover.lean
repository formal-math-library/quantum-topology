/-
Spaces covered by a contractible space: the circle, the torus, the 3-torus, the solid torus.
-/
import Canon.Lemmas.TwistedAlexander.LiftedAspherical
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.FundamentalGroup.Torus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Twisted homology of the circle, the tori and the solid torus

The circle, the torus `S¹ × S¹`, the 3-torus `S¹ × S¹ × S¹` and the products `S¹ × D` with `D`
contractible (the solid torus for `D` a closed disc) are covered by a contractible space, a
product of real lines and `D`, through the exponential map of the circle.  So for these spaces
the homology twisted by a representation `A` of the fundamental group is the group homology of
the fundamental group with coefficients in `A`, in every degree
(`AlgebraicTopology.groupHomologyIsoUniversalCoverHomologyOfContractible`).

* `ContractibleSpace.prod`: a product of two contractible spaces is contractible.
* `AlgebraicTopology.circleGroupHomologyIso`, `torusGroupHomologyIso`,
  `torusThreeGroupHomologyIso`, `circleProdGroupHomologyIso`: the isomorphisms for the circle,
  the torus, the 3-torus and `S¹ × D`.
* `FundamentalGroup.torusThreeEquiv`: the fundamental group of the 3-torus is `ℤ³`, through
  the winding numbers of the three coordinate loops.
-/

open CategoryTheory

/-- A product of two contractible spaces is contractible. -/
theorem ContractibleSpace.prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] [ContractibleSpace Y] : ContractibleSpace (X × Y) := by
  obtain ⟨x, ⟨F⟩⟩ := id_nullhomotopic X
  obtain ⟨y, ⟨G⟩⟩ := id_nullhomotopic Y
  refine (contractible_iff_id_nullhomotopic _).2 ⟨(x, y), ⟨?_⟩⟩
  exact ((F.compContinuousMap ContinuousMap.fst).prod
    (G.compContinuousMap ContinuousMap.snd)).cast
      (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl)

namespace FundamentalGroup

/-- The fundamental group of the 3-torus `Circle × Circle × Circle` is `ℤ³`: the three
components are the winding numbers of the three coordinate loops. -/
noncomputable def torusThreeEquiv (z w u : Circle) :
    FundamentalGroup (Circle × Circle × Circle) (z, w, u) ≃*
      Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ :=
  (prodMulEquiv z (w, u)).trans
    (MulEquiv.prodCongr (Circle.fundamentalGroupEquiv z) (torusEquiv w u))

/-- The first component of `torusThreeEquiv` is the winding number of the first coordinate
loop. -/
theorem torusThreeEquiv_fst (z w u : Circle)
    (α : FundamentalGroup (Circle × Circle × Circle) (z, w, u)) :
    (torusThreeEquiv z w u α).1 =
      Circle.fundamentalGroupEquiv z (map ContinuousMap.fst (z, w, u) α) :=
  rfl

/-- The second and third components of `torusThreeEquiv` are the winding numbers of the image
in the torus of the last two coordinates. -/
theorem torusThreeEquiv_snd (z w u : Circle)
    (α : FundamentalGroup (Circle × Circle × Circle) (z, w, u)) :
    (torusThreeEquiv z w u α).2 = torusEquiv w u (map ContinuousMap.snd (z, w, u) α) :=
  rfl

end FundamentalGroup

namespace AlgebraicTopology

variable (k : Type) [CommRing k]

/-- **Twisted homology of the circle.**  For every representation `A` of the fundamental group
of the circle at `1` and every `i`, the `i`-th homology of the circle twisted by `A` is the
`i`-th group homology of the fundamental group with coefficients in `A`: the circle is covered
by the real line. -/
noncomputable def circleGroupHomologyIso (A : Rep.{0} k (FundamentalGroup Circle 1)) (i : ℕ) :
    groupHomology A i ≅ ((universalCoverChains k Circle 1).coinvariantsTensorObj A).homology i :=
  groupHomologyIsoUniversalCoverHomologyOfContractible Circle.isCoveringMap_exp (0 : ℝ)
    Circle.exp_zero k A i

/-- **Twisted homology of the torus.**  For every representation `A` of the fundamental group
of the torus `Circle × Circle` at `(1, 1)` and every `i`, the `i`-th homology of the torus
twisted by `A` is the `i`-th group homology of the fundamental group with coefficients in `A`:
the torus is covered by the plane. -/
noncomputable def torusGroupHomologyIso
    (A : Rep.{0} k (FundamentalGroup (Circle × Circle) (1, 1))) (i : ℕ) :
    groupHomology A i ≅
      ((universalCoverChains k (Circle × Circle) (1, 1)).coinvariantsTensorObj A).homology i :=
  groupHomologyIsoUniversalCoverHomologyOfContractible
    (Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp) ((0, 0) : ℝ × ℝ)
    (show Prod.map Circle.exp Circle.exp ((0, 0) : ℝ × ℝ) = ((1, 1) : Circle × Circle) from
      Prod.ext Circle.exp_zero Circle.exp_zero) k A i

/-- **Twisted homology of the 3-torus.**  For every representation `A` of the fundamental group
of the 3-torus `Circle × Circle × Circle` at `(1, 1, 1)` and every `i`, the `i`-th homology of
the 3-torus twisted by `A` is the `i`-th group homology of the fundamental group with
coefficients in `A`: the 3-torus is covered by the 3-space. -/
noncomputable def torusThreeGroupHomologyIso
    (A : Rep.{0} k (FundamentalGroup (Circle × Circle × Circle) (1, 1, 1))) (i : ℕ) :
    groupHomology A i ≅
      ((universalCoverChains k (Circle × Circle × Circle) (1, 1, 1)).coinvariantsTensorObj
        A).homology i :=
  groupHomologyIsoUniversalCoverHomologyOfContractible
    (Circle.isCoveringMap_exp.prodMap
      (Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp)) ((0, 0, 0) : ℝ × ℝ × ℝ)
    (show Prod.map Circle.exp (Prod.map Circle.exp Circle.exp) ((0, 0, 0) : ℝ × ℝ × ℝ) =
        ((1, 1, 1) : Circle × Circle × Circle) from
      Prod.ext Circle.exp_zero (Prod.ext Circle.exp_zero Circle.exp_zero)) k A i

/-- **Twisted homology of `S¹ × D` for a contractible `D`**, for instance of the solid torus
`S¹ × D²`.  For every representation `A` of the fundamental group of `Circle × D` at `(1, v)`
and every `i`, the `i`-th homology of `Circle × D` twisted by `A` is the `i`-th group homology
of the fundamental group with coefficients in `A`: the space is covered by `ℝ × D`. -/
noncomputable def circleProdGroupHomologyIso {D : Type} [TopologicalSpace D]
    [ContractibleSpace D] (v : D) (A : Rep.{0} k (FundamentalGroup (Circle × D) (1, v)))
    (i : ℕ) :
    groupHomology A i ≅
      ((universalCoverChains k (Circle × D) (1, v)).coinvariantsTensorObj A).homology i :=
  haveI := ContractibleSpace.prod ℝ D
  groupHomologyIsoUniversalCoverHomologyOfContractible
    (Circle.isCoveringMap_exp.prodMap (IsCoveringMap.id (X := D))) ((0, v) : ℝ × D)
    (show Prod.map Circle.exp id ((0, v) : ℝ × D) = ((1, v) : Circle × D) from
      Prod.ext Circle.exp_zero rfl) k A i

end AlgebraicTopology
