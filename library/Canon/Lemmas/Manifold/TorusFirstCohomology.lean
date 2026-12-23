/-
The first singular cohomology of the flat torus of dimension two.
-/
import Canon.Lemmas.Manifold.TorusPeriods
import Canon.Lemmas.SingularCohomology.One

/-!
# The first cohomology of the flat torus

The first cohomology of the torus `ℝ² / ℤ²`, with coefficients in a commutative ring `R`, is
spanned by the classes of the two winding cocycles: a class `v` is
`p₁(v) • x + p₂(v) • y`, where `x` and `y` are the winding classes and `p₁(v)`, `p₂(v)` are the
periods of `v`, the values of a representing cocycle on the lower side and on the left side of
the unit square (`Manifold.FlatTorus.eq_periodOne_smul_add_periodTwo_smul`).

The proof goes through the product of two circles: its first cohomology is the module of
homomorphisms on the fundamental group, and a class of loops of the product of two circles is
determined by its two winding numbers.
-/

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology.TorusCup

open SingularSimplex SingularCochain

/-- The class of the loop of the torus along the first side of the unit square. -/
noncomputable def loopOne : Additive (FundamentalGroup Torus base) :=
  Additive.ofMul (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (segLoop (0, 0) (1, 0) cover_zero cover_one_zero)))

/-- The class of the loop of the torus along the second side of the unit square. -/
noncomputable def loopTwo : Additive (FundamentalGroup Torus base) :=
  Additive.ofMul (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (segLoop (0, 0) (0, 1) cover_zero cover_zero_one)))

/-- The first winding number of the first side is `1`. -/
theorem windOne_loopOne : windOne loopOne = 1 :=
  windOne_segLoop (0, 0) (1, 0) cover_zero cover_one_zero 1 (by simp)

/-- The second winding number of the first side is `0`. -/
theorem windTwo_loopOne : windTwo loopOne = 0 :=
  windTwo_segLoop (0, 0) (1, 0) cover_zero cover_one_zero 0 (by simp)

/-- The first winding number of the second side is `0`. -/
theorem windOne_loopTwo : windOne loopTwo = 0 :=
  windOne_segLoop (0, 0) (0, 1) cover_zero cover_zero_one 0 (by simp)

/-- The second winding number of the second side is `1`. -/
theorem windTwo_loopTwo : windTwo loopTwo = 1 :=
  windTwo_segLoop (0, 0) (0, 1) cover_zero cover_zero_one 1 (by simp)

/-- A class of loops of the torus is determined by its two winding numbers. -/
theorem eq_of_windOne_eq_of_windTwo_eq {p q : Additive (FundamentalGroup Torus base)}
    (h1 : windOne p = windOne q) (h2 : windTwo p = windTwo q) : p = q := by
  have e1 : (FundamentalGroup.prodMulEquiv (0 : UnitAddCircle) (0 : UnitAddCircle) p.toMul).1 =
      (FundamentalGroup.prodMulEquiv (0 : UnitAddCircle) (0 : UnitAddCircle) q.toMul).1 :=
    (AddCircle.fundamentalGroupEquiv 1 (0 : UnitAddCircle)).injective
      (Multiplicative.toAdd.injective h1)
  have e2 : (FundamentalGroup.prodMulEquiv (0 : UnitAddCircle) (0 : UnitAddCircle) p.toMul).2 =
      (FundamentalGroup.prodMulEquiv (0 : UnitAddCircle) (0 : UnitAddCircle) q.toMul).2 :=
    (AddCircle.fundamentalGroupEquiv 1 (0 : UnitAddCircle)).injective
      (Multiplicative.toAdd.injective h2)
  exact Additive.toMul.injective
    ((FundamentalGroup.prodMulEquiv (0 : UnitAddCircle) (0 : UnitAddCircle)).injective
      (Prod.ext e1 e2))

/-- Every class of loops of the torus is a combination of the classes of the two sides of the
unit square, with its winding numbers as coefficients. -/
theorem eq_zsmul_loopOne_add_zsmul_loopTwo (p : Additive (FundamentalGroup Torus base)) :
    p = windOne p • loopOne + windTwo p • loopTwo := by
  apply eq_of_windOne_eq_of_windTwo_eq
  · rw [map_add, map_zsmul, map_zsmul, windOne_loopOne, windOne_loopTwo]
    simp
  · rw [map_add, map_zsmul, map_zsmul, windTwo_loopOne, windTwo_loopTwo]
    simp

end AlgebraicTopology.TorusCup

namespace AlgebraicTopology.TorusCup

open SingularSimplex SingularCochain

variable (R : Type*) [CommRing R]

/-- The class of the first winding cocycle of the torus. -/
noncomputable def windClassOne : singularCohomologyB R Torus R 1 :=
  Submodule.Quotient.mk (windCocycleOne R)

/-- The class of the second winding cocycle of the torus. -/
noncomputable def windClassTwo : singularCohomologyB R Torus R 1 :=
  Submodule.Quotient.mk (windCocycleTwo R)

/-- The homomorphism on the fundamental group given by the first winding class is the first
winding number. -/
theorem singularCohomologyOneEquivHom_windClassOne
    (p : Additive (FundamentalGroup Torus base)) :
    singularCohomologyOneEquivHom R Torus R base (windClassOne R) p = ((windOne p : ℤ) : R) := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p.toMul)
  have hp : p = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
    rw [hγ]
    rfl
  rw [hp, windClassOne, singularCohomologyOneEquivHom_mk]
  change ((windCochainOne (ofPath γ) : ℤ) : R) = _
  rw [windCochainOne, homCochain_ofPath, conjValue_loop]

/-- The homomorphism on the fundamental group given by the second winding class is the second
winding number. -/
theorem singularCohomologyOneEquivHom_windClassTwo
    (p : Additive (FundamentalGroup Torus base)) :
    singularCohomologyOneEquivHom R Torus R base (windClassTwo R) p = ((windTwo p : ℤ) : R) := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p.toMul)
  have hp : p = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
    rw [hγ]
    rfl
  rw [hp, windClassTwo, singularCohomologyOneEquivHom_mk]
  change ((windCochainTwo (ofPath γ) : ℤ) : R) = _
  rw [windCochainTwo, homCochain_ofPath, conjValue_loop]

/-- **The first cohomology of the torus is spanned by the two winding classes**: every class is
the combination of the winding classes whose coefficients are its values on the two sides of
the unit square. -/
theorem eq_smul_windClassOne_add_smul_windClassTwo (c : singularCohomologyB R Torus R 1) :
    c = singularCohomologyOneEquivHom R Torus R base c loopOne • windClassOne R +
        singularCohomologyOneEquivHom R Torus R base c loopTwo • windClassTwo R := by
  apply (singularCohomologyOneEquivHom R Torus R base).injective
  refine AddMonoidHom.ext fun p => ?_
  rw [map_add, map_smul, map_smul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.smul_apply, singularCohomologyOneEquivHom_windClassOne,
    singularCohomologyOneEquivHom_windClassTwo]
  conv_lhs => rw [eq_zsmul_loopOne_add_zsmul_loopTwo p, map_add, map_zsmul, map_zsmul]
  simp only [zsmul_eq_mul, smul_eq_mul]
  ring

end AlgebraicTopology.TorusCup

namespace Manifold.FlatTorus

open AlgebraicTopology

variable (R : Type*) [CommRing R]

/-- The product of two circles as the torus of dimension two. -/
def ofProd : C(TorusCup.Torus, FlatTorus 2) where
  toFun p := (![p.1, p.2] : Fin 2 → UnitAddCircle)
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

/-- The torus read in the product of two circles and back is itself. -/
theorem ofProd_comp_toProd : ofProd.comp toProd = ContinuousMap.id (FlatTorus 2) := by
  ext t
  refine funext fun i => ?_
  fin_cases i <;> rfl

/-- A singular simplex of the torus read in the product of two circles and back is itself. -/
theorem map_ofProd_map_toProd {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of (FlatTorus 2))) _⦋n⦌) :
    (TopCat.toSSet.map (TopCat.ofHom ofProd)).app (op ⦋n⦌)
      ((TopCat.toSSet.map (TopCat.ofHom toProd)).app (op ⦋n⦌) s) = s := by
  refine SingularSimplex.ext_toMap fun z => ?_
  change ofProd (toProd (SingularSimplex.toMap s z)) = _
  exact congrArg (fun f : C(FlatTorus 2, FlatTorus 2) => f (SingularSimplex.toMap s z))
    ofProd_comp_toProd

/-- The class of the first winding cocycle of the torus of dimension two. -/
noncomputable def windingClassOne : singularCohomologyB R (FlatTorus 2) R 1 :=
  Submodule.Quotient.mk (windingCocycleOne R)

/-- The class of the second winding cocycle of the torus of dimension two. -/
noncomputable def windingClassTwo : singularCohomologyB R (FlatTorus 2) R 1 :=
  Submodule.Quotient.mk (windingCocycleTwo R)

/-- The value on the class of a side of the unit square of the homomorphism of a class of the
product of two circles pulled back from the torus. -/
theorem singularCohomologyOneEquivHom_map_ofProd_segLoop
    (φ : singularCocyclesB R (FlatTorus 2) R 1) (P Q : EuclideanSpace ℝ (Fin 2))
    (hP : TorusCup.cover (P 0, P 1) = TorusCup.base)
    (hQ : TorusCup.cover (Q 0, Q 1) = TorusCup.base) :
    singularCohomologyOneEquivHom R TorusCup.Torus R TorusCup.base
        (singularCohomologyB.map R R 1 ofProd (Submodule.Quotient.mk φ))
        (Additive.ofMul (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (TorusCup.segLoop (P 0, P 1) (Q 0, Q 1) hP hQ)))) =
      φ.1 (SingularSimplex.seg (projMap 2) P Q) := by
  rw [singularCohomologyB.map_mk, singularCohomologyOneEquivHom_mk, coe_singularCocycleMap,
    singularCochainMap_apply, ← TorusCup.seg_cover_eq, ← map_toProd_seg, map_ofProd_map_toProd]

/-- The period of a cohomology class of degree one of the torus along the lower side of the unit
square, as a linear form: the class of a cocycle `φ` goes to the value of `φ` on that side. -/
noncomputable def periodOne : singularCohomologyB R (FlatTorus 2) R 1 →ₗ[R] R where
  toFun v := singularCohomologyOneEquivHom R TorusCup.Torus R TorusCup.base
    (singularCohomologyB.map R R 1 ofProd v) TorusCup.loopOne
  map_add' v w := by rw [map_add, map_add, AddMonoidHom.add_apply]
  map_smul' r v := by
    rw [map_smul, map_smul, AddMonoidHom.smul_apply]
    rfl

/-- The period of a cohomology class of degree one of the torus along the left side of the unit
square, as a linear form: the class of a cocycle `φ` goes to the value of `φ` on that side. -/
noncomputable def periodTwo : singularCohomologyB R (FlatTorus 2) R 1 →ₗ[R] R where
  toFun v := singularCohomologyOneEquivHom R TorusCup.Torus R TorusCup.base
    (singularCohomologyB.map R R 1 ofProd v) TorusCup.loopTwo
  map_add' v w := by rw [map_add, map_add, AddMonoidHom.add_apply]
  map_smul' r v := by
    rw [map_smul, map_smul, AddMonoidHom.smul_apply]
    rfl

/-- The first period of the class of a cocycle is its value on the lower side of the unit
square. -/
theorem periodOne_mk (φ : singularCocyclesB R (FlatTorus 2) R 1) :
    periodOne R (Submodule.Quotient.mk φ) =
      φ.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) :=
  singularCohomologyOneEquivHom_map_ofProd_segLoop R φ (pt 0 0) (pt 1 0)
    TorusCup.cover_zero TorusCup.cover_one_zero

/-- The second period of the class of a cocycle is its value on the left side of the unit
square. -/
theorem periodTwo_mk (φ : singularCocyclesB R (FlatTorus 2) R 1) :
    periodTwo R (Submodule.Quotient.mk φ) =
      φ.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) :=
  singularCohomologyOneEquivHom_map_ofProd_segLoop R φ (pt 0 0) (pt 0 1)
    TorusCup.cover_zero TorusCup.cover_zero_one

/-- The first period of the first winding class is `1`. -/
theorem periodOne_windingClassOne : periodOne R (windingClassOne R) = 1 :=
  (periodOne_mk R _).trans (windingCocycleOne_lower R)

/-- The second period of the first winding class is `0`. -/
theorem periodTwo_windingClassOne : periodTwo R (windingClassOne R) = 0 :=
  (periodTwo_mk R _).trans (windingCocycleOne_left R)

/-- The first period of the second winding class is `0`. -/
theorem periodOne_windingClassTwo : periodOne R (windingClassTwo R) = 0 :=
  (periodOne_mk R _).trans (windingCocycleTwo_lower R)

/-- The second period of the second winding class is `1`. -/
theorem periodTwo_windingClassTwo : periodTwo R (windingClassTwo R) = 1 :=
  (periodTwo_mk R _).trans (windingCocycleTwo_left R)

/-- The first winding class is not zero. -/
theorem windingClassOne_ne_zero [Nontrivial R] : windingClassOne R ≠ 0 := fun h => by
  have h1 := periodOne_windingClassOne R
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The second winding class is not zero. -/
theorem windingClassTwo_ne_zero [Nontrivial R] : windingClassTwo R ≠ 0 := fun h => by
  have h1 := periodTwo_windingClassTwo R
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **The first cohomology of the torus of dimension two is spanned by the two winding
classes**: every class is the combination of the two winding classes whose coefficients are its
periods along the lower side and along the left side of the unit square. -/
theorem eq_periodOne_smul_add_periodTwo_smul (v : singularCohomologyB R (FlatTorus 2) R 1) :
    v = periodOne R v • windingClassOne R + periodTwo R v • windingClassTwo R := by
  have hid : singularCohomologyB.map R R 1 toProd (singularCohomologyB.map R R 1 ofProd v) = v := by
    have h0 := LinearMap.congr_fun (singularCohomologyB.map_comp R R 1 ofProd toProd) v
    rw [ofProd_comp_toProd, singularCohomologyB.map_id] at h0
    exact h0.symm
  have h := congrArg (singularCohomologyB.map R R 1 toProd)
    (TorusCup.eq_smul_windClassOne_add_smul_windClassTwo R
      (singularCohomologyB.map R R 1 ofProd v))
  rw [map_add, map_smul, map_smul] at h
  exact hid.symm.trans h

/-- A class of degree one of the torus is determined by its two periods. -/
theorem eq_of_periodOne_eq_of_periodTwo_eq {v w : singularCohomologyB R (FlatTorus 2) R 1}
    (h1 : periodOne R v = periodOne R w) (h2 : periodTwo R v = periodTwo R w) : v = w := by
  rw [eq_periodOne_smul_add_periodTwo_smul R v, eq_periodOne_smul_add_periodTwo_smul R w, h1, h2]

end Manifold.FlatTorus
