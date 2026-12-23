import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FrameGraft
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightChart

/-!
# The frames of a chart with the line of roots

Over the chart at `t ^ l` times the line of roots the weight frames are frames with a root, and
their rows with the root are the chart times the line, an open immersion.

## Main definitions

* `LanglandsSatake.chartRows`: the frames.
* `LanglandsSatake.chartHom`: the chart over the base.

## Main results

* `LanglandsSatake.isPointOf_frameChart`: the universal subspaces of a chart.
* `LanglandsSatake.chartRows_baseLattice`: the rows with the root are the chart times the line.
* `LanglandsSatake.isOpenImmersion_chartRows_baseLattice`,
  `LanglandsSatake.range_chartRows_baseLattice`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian HopfAlgebra

open scoped Matrix TensorProduct

open LanglandsStatement.MatrixRealisation (cellColumns cellFrame cellDim cellOpen
  cellColumns_injective)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Line

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- The coordinates of a line over an algebra. -/
def lineProduct :
    baseOver k (Polynomial A) ⟶ baseOver k A ⨯ baseOver k (Polynomial k) :=
  prod.lift (baseMap k (Polynomial.CAlgHom (R := k) (A := A)))
    (baseMap k (Polynomial.aeval (R := k) (Polynomial.X : Polynomial A)))

/-- The line over an algebra is the product with the line. -/
theorem isIso_lineProduct : IsIso (lineProduct k A) := by
  set φ : Polynomial k →ₐ[k] Polynomial A := Polynomial.aeval Polynomial.X
  set Φ := Algebra.TensorProduct.productMap (Polynomial.CAlgHom (R := k) (A := A)) φ
  have hΦ : Φ = (polyEquivTensor k A).symm.toAlgHom := by
    refine Algebra.TensorProduct.ext' fun a p => ?_
    rw [Algebra.TensorProduct.productMap_apply_tmul, AlgEquiv.coe_toAlgHom,
      polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.smul_eq_C_mul]
    simp [φ, Polynomial.aeval_X_left_eq_map]
  have hiso : IsIso (CommRingCat.ofHom Φ.toRingHom) := by
    rw [hΦ]
    exact (ConcreteCategory.isIso_iff_bijective _).2 (polyEquivTensor k A).symm.bijective
  suffices IsIso (lineProduct k A).left from
    @isIso_of_reflects_iso _ _ _ _ _ _ (lineProduct k A) (Over.forget _) this _
  have e : (lineProduct k A).left ≫
      (Over.prodLeftIsoPullback (baseOver k A) (baseOver k (Polynomial k))).hom ≫
        (pullbackSpecIso k A (Polynomial k)).hom = Spec.map (CommRingCat.ofHom Φ.toRingHom) := by
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    refine pullback.hom_ext ?_ ?_
    · erw [Category.assoc, Over.prodLeftIsoPullback_hom_fst, Category.assoc,
        pullbackSpecIso_inv_fst]
      rw [← Over.comp_left, lineProduct, prod.lift_fst, ← Spec.map_comp]
      refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun r => ?_)
      exact (Algebra.TensorProduct.productMap_left_apply _ φ r).symm
    · erw [Category.assoc, Over.prodLeftIsoPullback_hom_snd, Category.assoc,
        pullbackSpecIso_inv_snd]
      rw [← Over.comp_left, lineProduct, prod.lift_snd, ← Spec.map_comp]
      refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun r => ?_)
      exact (Algebra.TensorProduct.productMap_right_apply
        (Polynomial.CAlgHom (R := k) (A := A)) φ r).symm
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ inferInstance (inferInstanceAs
    (IsIso (Spec.map (CommRingCat.ofHom Φ.toRingHom)))) e

end Line

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N : ℕ} {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
  (hJ : ∀ j, Function.Injective (J j)) (G : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) k)

/-- **The universal subspaces of a chart** are the spans of its universal matrices. -/
theorem isPointOf_frameChart (j : Fin ρ.count) :
    IsPointOf (ρ.frameChart N k hJ G ≫ ρ.ambientFactor N k j)
      (LinearMap.ker (chartFrame ρ J G j).mulVecLin) := by
  rw [MatrixRealisation.frameChart, MatrixRealisation.frameMap, Category.assoc,
    MatrixRealisation.ambientMap_factor, MatrixRealisation.standardChart,
    ← Category.assoc, MatrixRealisation.ambientPoint_factor]
  have h := isPointOf_latticeFactorMap (φ := RingHom.id k)
    (A := ChartRing ρ J) (K := k) (RingHom.comp_id _)
    ((G j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).map (algebraMap k k))
    (ρ.map_frame_rightInverse N k G (algebraMap k k) j)
    (isPointOf_chartPoint (k := k) (d j) (Grassmannian.productNormal J k j) (J j)
      (ρ.isUnit_det_productNormal N k hJ j))
  rw [← ker_mul_mulVecLin] at h
  refine (congrArg (fun M => IsPointOf _ (LinearMap.ker (Matrix.mulVecLin M))) ?_).mp h
  rw [chartFrame, Matrix.map_map]
  rfl

/-- The chart over the base. -/
def chartHom : baseOver k (ChartRing ρ J) ⟶ ρ.latticeAmbient N k :=
  Over.homMk (ρ.frameChart N k hJ G) (ρ.frameChart_hom N k hJ G)

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {l : X →+ ℤ}
  (hl : ρ.IsBounded N (P.loopPoint l)) (a : ℕ)

/-- **The frames of the chart at `t ^ l` over the line of roots.** -/
def chartRows : FrameRows ρ N a (Polynomial (ChartRing ρ (cellColumns F l N))) where
  rank j := cellDim F l N j
  frame j := (weightPolynomial ρ F hl j).map (Polynomial.map Polynomial.C)
  lattice j := ((chartFrame ρ (cellColumns F l N) (cellFrame F N) j).submatrix id ULift.up).map
    Polynomial.C
  coords j := weightColumns (((F j).inv.map MvPolynomial.C).map Polynomial.C)
    (fun i => (cellColumns F l N j i).down)
  lattice_mul_coords j := by
    rw [← map_weightColumns, ← Matrix.map_mul, chartFrame_mul_weightColumns ρ F,
      Matrix.map_one _ (map_zero _) (map_one _)]
  root := Polynomial.X
  independent j := exists_rightInverse_weightSliceRows ρ F hl Polynomial.C
    (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N)
    (monic_rootPolynomial _ a) (natDegree_rootPolynomial _ a)

/-- **The rows with the root are the chart times the line.** -/
theorem chartRows_baseLattice :
    (chartRows ρ F hl a).baseLattice = lineProduct k (ChartRing ρ (cellColumns F l N)) ≫
      prod.map (chartHom ρ (cellColumns_injective F l N) (cellFrame F N)) (𝟙 _) := by
  rw [FrameRows.baseLattice, lineProduct, prod.lift_map, Category.comp_id]
  congr 1
  refine latticeAmbient_hom_ext ρ fun j => ?_
  rw [Category.assoc]
  set A := Polynomial (ChartRing ρ (cellColumns F l N))
  have h₁ := (chartRows ρ F hl a).isPointOf_latticePoint (k := k) (A := A)
    (g := 𝟙 (baseOver k A)) (y := 𝟙 _) (ψ := AlgHom.id k A)
    ((Category.comp_id _).trans (Spec.map_id _).symm) j
  rw [Category.id_comp (FrameRows.latticePoint _ ≫ _)] at h₁
  have h₁' := (congrArg (fun f => IsPointOf f _) (Category.id_comp _)).mp h₁
  let _ : Algebra (ChartRing ρ (cellColumns F l N)) A := Polynomial.C.toAlgebra
  have : IsScalarTower k (ChartRing ρ (cellColumns F l N)) A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h₂ := (isPointOf_frameChart ρ (cellColumns_injective F l N) (cellFrame F N) j).map
    (B := A)
  obtain ⟨D, hD⟩ : ∃ D : Matrix (ρ.Slots j N) (Fin (cellDim F l N j))
      (ChartRing ρ (cellColumns F l N)),
      chartFrame ρ (cellColumns F l N) (cellFrame F N) j * D = 1 :=
    ⟨(weightColumns ((F j).inv.map MvPolynomial.C)
      (fun i => (cellColumns F l N j i).down)).submatrix Equiv.ulift id,
      (Matrix.submatrix_mul_equiv ((chartFrame ρ (cellColumns F l N) (cellFrame F N) j).submatrix id
        ULift.up) _ id (Equiv.ulift : ρ.Slots j N ≃ _) id).trans
          (by rw [chartFrame_mul_weightColumns ρ F, Matrix.submatrix_id_id])⟩
  rw [extendSubmodule_ker_of_mul_eq_one A hD] at h₂
  refine Over.OverMorphism.ext (h₁'.unique ?_)
  refine (congrArg (IsPointOf _) ?_).mp h₂
  ext v
  rfl

/-- The rows with the root are an open immersion. -/
theorem isOpenImmersion_chartRows_baseLattice :
    IsOpenImmersion (chartRows ρ F hl a).baseLattice.left := by
  have := isIso_lineProduct k (ChartRing ρ (cellColumns F l N))
  have : IsIso (lineProduct k (ChartRing ρ (cellColumns F l N))).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (lineProduct k (ChartRing ρ (cellColumns F l N)))))
  have : IsOpenImmersion (prod.map (chartHom ρ (cellColumns_injective F l N) (cellFrame F N))
      (𝟙 (baseOver k (Polynomial k)))).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      ((IsPullback.of_prod_fst_with_id
        (chartHom ρ (cellColumns_injective F l N) (cellFrame F N))
        (baseOver k (Polynomial k))).map (Over.forget _))
      (ρ.isOpenImmersion_frameChart N k (cellColumns_injective F l N) (cellFrame F N))
  rw [chartRows_baseLattice, Over.comp_left]
  infer_instance

/-- Its range is the cell open times the line. -/
theorem range_chartRows_baseLattice :
    Set.range (chartRows ρ F hl a).baseLattice.left =
      (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k (Polynomial k) ⟶ _).left ⁻¹'
        (cellOpen F l N : Set (ρ.latticeAmbient N k).left) := by
  have := isIso_lineProduct k (ChartRing ρ (cellColumns F l N))
  have : IsIso (lineProduct k (ChartRing ρ (cellColumns F l N))).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (lineProduct k (ChartRing ρ (cellColumns F l N)))))
  have hs : Function.Surjective (lineProduct k (ChartRing ρ (cellColumns F l N))).left :=
    (lineProduct k (ChartRing ρ (cellColumns F l N))).left.homeomorph.surjective
  rw [chartRows_baseLattice, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp,
    hs.range_comp]
  set c := chartHom ρ (cellColumns_injective F l N) (cellFrame F N)
  refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, rfl⟩
    refine ⟨(prod.fst : _ ⟶ baseOver k (ChartRing ρ (cellColumns F l N))).left z, ?_⟩
    exact (congr($(congrArg Over.Hom.left (prod.map_fst c (𝟙 (baseOver k (Polynomial k))))) z)).symm
  · obtain ⟨w, hw⟩ := hy
    obtain ⟨o, -, ho⟩ := Scheme.exists_preimage_of_isPullback
      ((IsPullback.of_prod_fst_with_id c (baseOver k (Polynomial k))).map (Over.forget _)) w y hw
    exact ⟨o, ho⟩

end SatakePackage.LanglandsSatake

end
