import Canon.Lemmas.AlgebraicGeometry.Grassmannian.PolynomialCoefficients
import Canon.Lemmas.AlgebraicGeometry.InvariantSetFields
import Canon.Lemmas.ClassicalLanglands.JetScheme.Derivation
import Canon.Lemmas.LanglandsStatement.Satake.AmbientActionCharts
import Canon.Lemmas.LanglandsStatement.Satake.CellChart
import Canon.Lemmas.LanglandsStatement.Satake.CellCurves
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.NilpotentField
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.InvariantAlong.ChartFields
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.VectorField.Frame
import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.SmoothCrystals.GlobalTransport.VectorFields

/-!
# The fields of the cell group act nilpotently

The curve of jets `exp (T tˢ ξ)` of a root vector keeps the big-cell chart of `t^ν` and moves it
by the field of `tˢ ξ`. So on the sections over the chart of a D-module equivariant for the jets
each of the `⟨2ρ, ν⟩` fields of the cell group acts nilpotently on every section.

## Main results

* `AlgebraicGeometry.JetAlgebra.derivation_comp_eq`: derivations of jets are known on coordinates.
* `LanglandsStatement.MatrixRealisation.vectorField_cellColumns`: the field in the slots.
* `LanglandsStatement.MatrixRealisation.exists_nilpotent_cellFields`: the nilpotent fields, tangent
  to the invariant sets.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry SatakePackage.DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands HopfAlgebra WithConv

namespace SatakePackage.AlgebraicGeometry.JetAlgebra

open _root_.AlgebraicGeometry.JetAlgebra

variable {k H : Type u} [CommRing k] [CommRing H] [Algebra k H] {m : ℕ}

/-- Derivations intertwined on the coordinates are intertwined on the jets. -/
theorem derivation_comp_eq {R : Type u} [CommRing R] [Algebra k R]
    (γ : JetAlgebra k H m →ₐ[k] R) (D : Derivation k R R)
    (δ : Derivation k (JetAlgebra k H m) (JetAlgebra k H m))
    (h : ∀ a n, n < m → D (γ (coordinate a n)) = γ (δ (coordinate a n))) (c : JetAlgebra k H m) :
    D (γ c) = γ (δ c) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction p using MvPolynomial.induction_on with
  | C x =>
    rw [show (Ideal.Quotient.mk _ (MvPolynomial.C x) : JetAlgebra k H m) = algebraMap k _ x from
        rfl,
      AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := h i.1 i.2 i.2.2
    rw [coordinate, jetSymbol, dif_pos i.2.2] at hX
    simp only [map_mul, Derivation.leibniz, hp, smul_eq_mul, map_add]
    exact congrArg₂ _ (congrArg _ hX) rfl

end SatakePackage.AlgebraicGeometry.JetAlgebra

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

open SatakePackage

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (ν : X →+ ℤ) (N : ℕ)

/-- The generic matrix of the chart in the slots of the lattice is the identity. -/
theorem productNormal_cellColumns (j : Fin ρ.count) (i : Fin (cellDim F ν N j))
    (p : LatticeSlot F ν N j) :
    Grassmannian.productNormal (cellColumns F ν N) k j i p.1 =
      if (Fintype.equivFin (LatticeSlot F ν N j)).symm i = p then 1 else 0 := by
  classical
  have h := congrFun (congrFun (Grassmannian.productNormal_submatrix (K := k)
    (cellColumns_injective F ν N) j) i) ((Fintype.equivFin (LatticeSlot F ν N j)) p)
  have hp : cellColumns F ν N j ((Fintype.equivFin (LatticeSlot F ν N j)) p) = p.1 :=
    congrArg Subtype.val ((Fintype.equivFin (LatticeSlot F ν N j)).symm_apply_apply p)
  refine (Eq.trans ?_ h).trans (Matrix.one_apply.trans ?_)
  · exact (congrArg (Grassmannian.productNormal (cellColumns F ν N) k j i) hp).symm
  · by_cases hi : i = (Fintype.equivFin (LatticeSlot F ν N j)) p
    · rw [if_pos hi]; exact (if_pos ((Equiv.symm_apply_eq _).2 hi)).symm
    · rw [if_neg hi]; exact (if_neg fun h' => hi ((Equiv.symm_apply_eq _).1 h')).symm

/-- The generic matrix of the chart in another slot is a variable. -/
theorem rename_productNormal_cellColumns (j : Fin ρ.count) (i : Fin (cellDim F ν N j))
    (q : OtherSlot F ν N j) :
    MvPolynomial.rename (cellVariables F ν N)
        (Grassmannian.productNormal (cellColumns F ν N) k j i q.1) =
      MvPolynomial.X ⟨j, (Fintype.equivFin (LatticeSlot F ν N j)).symm i, q⟩ := by
  have h : q.1 ∉ Set.range (cellColumns F ν N j) := (not_mem_range_cellColumns_iff F ν N).2 q.2
  rw [Grassmannian.productNormal_apply (cellColumns F ν N) j i h]
  exact MvPolynomial.rename_X _ _

/-- The entries of a product of the generic matrix of the chart with a matrix of constants. -/
theorem rename_productNormal_mul (j : Fin ρ.count) (A : Matrix (ρ.Slots j N) (ρ.Slots j N) k)
    (i : Fin (cellDim F ν N j)) (c : ρ.Slots j N) :
    MvPolynomial.rename (cellVariables F ν N)
        ((Grassmannian.productNormal (cellColumns F ν N) k j * A.map MvPolynomial.C :
          Matrix (Fin (cellDim F ν N j)) (ρ.Slots j N)
            (MvPolynomial (Grassmannian.ProductVariables (cellColumns F ν N)) k)) i c) =
      MvPolynomial.C (A ((Fintype.equivFin (LatticeSlot F ν N j)).symm i).1 c) +
        ∑ q : OtherSlot F ν N j,
          MvPolynomial.X ⟨j, (Fintype.equivFin (LatticeSlot F ν N j)).symm i, q⟩ *
            MvPolynomial.C (A q.1 c) := by
  classical
  rw [Matrix.mul_apply, map_sum,
    ← (Equiv.sumCompl (InLatticeSlot ν (F j).weight N)).sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, map_mul, Matrix.map_apply,
    MvPolynomial.rename_C, rename_productNormal_cellColumns, productNormal_cellColumns]
  congr 1
  simp [apply_ite (MvPolynomial.rename (R := k) (cellVariables F ν N))]

/-- The field of matrices with no entries from the other slots to those of the lattice, in the
variables of the chart. -/
theorem vectorField_cellColumns (Ξ : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) k)
    (hΞ : ∀ j, ∀ q : OtherSlot F ν N j, ∀ p : LatticeSlot F ν N j, Ξ j q.1 p.1 = 0)
    (r : MvPolynomial (Grassmannian.ProductVariables (cellColumns F ν N)) k) :
    MvPolynomial.rename (cellVariables F ν N)
        (Grassmannian.vectorField (cellColumns F ν N) Ξ r) =
      GrassmannianChart.blockField
        (fun j => (Ξ j).submatrix (Equiv.sumCompl (InLatticeSlot ν (F j).weight N))
          (Equiv.sumCompl (InLatticeSlot ν (F j).weight N)))
        (MvPolynomial.rename (cellVariables F ν N) r) := by
  classical
  induction r using MvPolynomial.induction_on with
  | C c => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    suffices h : MvPolynomial.rename (cellVariables F ν N)
        (Grassmannian.vectorField (cellColumns F ν N) Ξ (MvPolynomial.X x)) =
          GrassmannianChart.blockField
            (fun j => (Ξ j).submatrix (Equiv.sumCompl (InLatticeSlot ν (F j).weight N))
              (Equiv.sumCompl (InLatticeSlot ν (F j).weight N)))
            (MvPolynomial.rename (cellVariables F ν N) (MvPolynomial.X x)) by
      simp only [map_mul, Derivation.leibniz, hp, h, smul_eq_mul, map_add]
    obtain ⟨j, i, l⟩ := x
    let e := (Fintype.equivFin (LatticeSlot F ν N j)).symm
    have hl : ¬InLatticeSlot ν (F j).weight N l.1 :=
      (not_mem_range_cellColumns_iff F ν N).1 l.2
    let q : OtherSlot F ν N j := ⟨l.1, hl⟩
    have hcol : ∀ b : Fin (cellDim F ν N j), MvPolynomial.rename (cellVariables F ν N)
        (Grassmannian.productNormal (cellColumns F ν N) k j b q.1) =
        MvPolynomial.X (R := k) (σ := Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) ⟨j, e b, q⟩ :=
      fun b => rename_productNormal_cellColumns F ν N j b q
    rw [MvPolynomial.rename_X, Grassmannian.vectorField_X, Matrix.sub_apply, map_sub,
      rename_productNormal_mul, Matrix.mul_apply, map_sum]
    refine Eq.trans ?_ (GrassmannianChart.blockField_X _ j (e i) q).symm
    simp only [map_mul, Matrix.submatrix_apply, id, rename_productNormal_mul]
    have hz : ∀ (b : Fin (cellDim F ν N j)) (q : OtherSlot F ν N j),
        Ξ j q.1 (cellColumns F ν N j b) = 0 := fun b q => hΞ j q (e b)
    simp only [hz, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    let G : LatticeSlot F ν N j → MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k :=
      fun p => MvPolynomial.C (Ξ j (e i).1 p.1) * MvPolynomial.X ⟨j, p, q⟩
    refine (congrArg (_ - ·) ((Finset.sum_congr rfl fun b _ => congrArg _ (hcol b)).trans
      (e.sum_comp G))).trans ?_
    simp [G, q, GrassmannianChart.velocity, GrassmannianChart.genericBlock, Matrix.mul_apply,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, hΞ, e]

variable [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
/-- A derivation `tˢ D` of the jets differentiates their matrices on the slots by the matrix of
`tˢ ξ`, `D` the translate of `ξ`. -/
theorem map_derivation_jetMatrix (ρ : MatrixRealisation k H) (N : ℕ) {ξ : PointDerivation k H}
    {D : Derivation k H H} (hD : ∀ f, D f = TensorProduct.lid k H
      ((PointDerivation.toForm k H ξ).rTensor H (Coalgebra.comul f))) {s : ℕ}
    {δ : Derivation k (JetAlgebra k H (2 * N)) (JetAlgebra k H (2 * N))}
    (hδ : ∀ h, ∀ n < 2 * N, δ (JetAlgebra.coordinate h n) =
      if s ≤ n then JetAlgebra.coordinate (D h) (n - s) else 0) (j : Fin ρ.count) :
    (ρ.jetMatrix j N).map δ = ρ.jetMatrix j N *
      (slotShift N (FDComod.formMatrix (ρ.coeff j)
        (toConv (PointDerivation.toForm k H ξ))) s).map (algebraMap k _) := by
  classical
  ext ⟨b, i⟩ ⟨c, i'⟩ : 1
  rw [Matrix.map_apply, Matrix.mul_apply, ← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.ulift_symm_apply, jetMatrix, Matrix.of_apply, Matrix.map_apply, slotShift]
  have hDc : D (ρ.coeff j c b) = ∑ l, FDComod.formMatrix (ρ.coeff j)
      (toConv (PointDerivation.toForm k H ξ)) c l • ρ.coeff j l b := by
    rw [hD, (ρ.isComatrix j).1, map_sum, map_sum]
    simp [FDComod.formMatrix_apply]
  by_cases h : i.1 + s ≤ i'.1
  · rw [if_pos (Fin.le_def.2 (by omega)), hδ _ _ (by omega), if_pos (by omega), hDc]
    rw [show JetAlgebra.coordinate (k := k) (m := 2 * N) (∑ l, FDComod.formMatrix (ρ.coeff j)
        (toConv (PointDerivation.toForm k H ξ)) c l • ρ.coeff j l b) (i'.1 - i.1 - s) =
        ∑ l, FDComod.formMatrix (ρ.coeff j)
          (toConv (PointDerivation.toForm k H ξ)) c l •
            JetAlgebra.coordinate (ρ.coeff j l b) (i'.1 - i.1 - s) from ?_]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single ⟨i' - s, by omega⟩
        (fun q _ hq => by
          have e : ¬(i'.1 = q.1 + s) := fun e => hq (Fin.ext (by simp only; omega))
          rw [if_neg e, map_zero, mul_zero])
        (fun hq => absurd (Finset.mem_univ _) hq)]
      rw [if_pos (Fin.le_def.2 (by simp only; omega)), if_pos (by simp only; omega),
        show i'.1 - i.1 - s = i'.1 - s - i.1 by omega]
      exact (Algebra.smul_def (R := k) (A := JetAlgebra k H (2 * N)) _ _).trans
          (Algebra.commutes _ _)
    · generalize i'.1 - i.1 - s = n
      let Cn : H →+ JetAlgebra k H (2 * N) := AddMonoidHom.mk'
        (fun h => JetAlgebra.coordinate h n) fun _ _ => JetAlgebra.coordinate_add _ _ _
      exact (map_sum Cn _ _).trans
        (Finset.sum_congr rfl fun l _ => JetAlgebra.coordinate_smul _ _ _)
  · rw [show δ (if i ≤ i' then JetAlgebra.coordinate (ρ.coeff j c b) (i'.1 - i.1) else 0) = 0
      from ?_]
    · refine (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun q _ => ?_).symm
      by_cases hq : i'.1 = q.1 + s
      · rw [if_neg fun e => h (by have := Fin.le_def.1 e; omega), zero_mul]
      · rw [if_neg hq, map_zero, mul_zero]
    · split_ifs with h'
      · have := Fin.le_def.1 h'
        rw [hδ _ _ (by omega), if_neg (by omega)]
      · exact map_zero _

omit [CharZero k] in
/-- The blocks of a curve of jets that keeps the other slots of the big-cell chart make it a curve
that keeps the chart. -/
theorem frameJetMatrix_curve (γ : JetAlgebra k H (2 * N) →ₐ[k] Polynomial k)
    (h₁ : ∀ j, (blockJetMatrix F ν N γ j).map (Polynomial.eval 0) = 1)
    (h₂₁ : ∀ j, (blockJetMatrix F ν N γ j).toBlocks₂₁ = 0)
    (h₁₁ : ∀ j, ∃ G' : Matrix (LatticeSlot F ν N j) (LatticeSlot F ν N j) (Polynomial k),
        G' * (blockJetMatrix F ν N γ j).toBlocks₁₁ = 1) :
    (∀ j, (ρ.frameJetMatrix N (cellFrame F N) j).map ((Polynomial.aeval (0 : k)).comp γ) = 1) ∧
    (∀ j, ∀ i ∉ Set.range (cellColumns F ν N j), ∀ b,
      γ (ρ.frameJetMatrix N (cellFrame F N) j i (cellColumns F ν N j b)) = 0) ∧
    ∀ j, IsUnit (((ρ.frameJetMatrix N (cellFrame F N) j).map γ).submatrix (cellColumns F ν N j)
      (cellColumns F ν N j)).det := by
  classical
  let C' := ρ.frameJetMatrix N (cellFrame F N)
  let Jc := cellColumns F ν N
  have hCγ : ∀ j, (C' j).map γ = (blockJetMatrix F ν N γ j).submatrix
      (Equiv.sumCompl (InLatticeSlot ν (F j).weight N)).symm
      (Equiv.sumCompl (InLatticeSlot ν (F j).weight N)).symm := fun j => by
    simp only [C', blockJetMatrix, conjugate, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id, Matrix.map_mul, Matrix.map_map]
    rw [show ⇑γ ∘ ⇑(algebraMap k (JetAlgebra k H (2 * N))) = ⇑(algebraMap k (Polynomial k)) from
      funext γ.commutes]
    rfl
  have h₀ : ∀ j, (C' j).map ((Polynomial.aeval (0 : k)).comp γ) = 1 := fun j => by
    rw [AlgHom.coe_comp, ← Matrix.map_map, hCγ, ← Matrix.submatrix_map]
    rw [show ⇑(Polynomial.aeval (R := k) (0 : k)) = Polynomial.eval 0 from
      funext fun p => congrFun (Polynomial.coe_aeval_eq_eval 0) p, (h₁ j),
      Matrix.submatrix_one_equiv]
  have htri : ∀ j, ∀ i ∉ Set.range (Jc j), ∀ b, γ (C' j i (Jc j b)) = 0 := fun j i hi b => by
    rw [← Matrix.map_apply (f := γ), hCγ, Matrix.submatrix_apply,
      Equiv.sumCompl_symm_apply_of_neg ((not_mem_range_cellColumns_iff F ν N).1 hi),
      Equiv.sumCompl_symm_apply_of_pos (show InLatticeSlot ν (F j).weight N (Jc j b) from
        ((Fintype.equivFin (LatticeSlot F ν N j)).symm b).2)]
    exact congrFun (congrFun (h₂₁ j) _) _
  have hinv : ∀ j, IsUnit (((C' j).map γ).submatrix (Jc j) (Jc j)).det := fun j => by
    obtain ⟨G', hG'⟩ := (h₁₁ j)
    let σ : Fin (cellDim F ν N j) ≃ LatticeSlot F ν N j :=
      (Fintype.equivFin (LatticeSlot F ν N j)).symm
    have h : ((C' j).map γ).submatrix (Jc j) (Jc j) =
        (blockJetMatrix F ν N γ j).toBlocks₁₁.submatrix σ σ := by
      ext x y : 2
      rw [hCγ, Matrix.submatrix_apply, Matrix.submatrix_apply,
        Equiv.sumCompl_symm_apply_of_pos (show InLatticeSlot ν (F j).weight N (Jc j x) from
          (σ x).2),
        Equiv.sumCompl_symm_apply_of_pos (show InLatticeSlot ν (F j).weight N (Jc j y) from
          (σ y).2)]
      rfl
    rw [h, Matrix.det_submatrix_equiv_self]
    exact Matrix.isUnit_det_of_left_inverse hG'
  exact ⟨h₀, htri, hinv⟩

variable [Algebra.Smooth k H]

omit [IsAlgClosed k] [Algebra.Smooth k H] in
/-- A field of a chart that is the velocity of a curve keeping it acts nilpotently. -/
theorem exists_pow_smul_eq_zero_of_familyAction (ρ : MatrixRealisation k H) (N : ℕ)
    {d : ρ.AmbientDim N} {Jc : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (Jc j))
    (g : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) k)
    {K' : Type u} [CommRing K'] [Algebra k K'] [Algebra.Smooth k K']
    (C : ∀ j : Fin ρ.count, Matrix (ρ.Slots j N) (ρ.Slots j N) K') (hC : ∀ j, ∃ D, C j * D = 1)
    (γ : K' →ₐ[k] Polynomial k) (δ : Derivation k K' K')
    (hγ : ∀ c, Polynomial.derivative (γ c) = γ (δ c))
    (h₀ : ∀ j, (ρ.conjugate N k g C j).map ((Polynomial.aeval (0 : k)).comp γ) = 1)
    (htri : ∀ j, ∀ i ∉ Set.range (Jc j), ∀ b, γ (ρ.conjugate N k g C j i (Jc j b)) = 0)
    (hinv : ∀ j, IsUnit (((ρ.conjugate N k g C j).map γ).submatrix (Jc j) (Jc j)).det)
    {Ξ : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) k}
    (hC' : ∀ j, (ρ.conjugate N k g C j).map δ =
      ρ.conjugate N k g C j * (Ξ j).map (algebraMap k _))
    (E : vectorFields (ρ.latticeAmbient N k) (ρ.frameChart N k hJ g).opensRange)
    (hE : ∀ f, vectorFieldApply E (ρ.frameChartEquiv N k hJ g f) =
      ρ.frameChartEquiv N k hJ g (Grassmannian.vectorField Jc Ξ f))
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hinvM : IsInvariantAlong (ρ.familyAction N C hC) (ρ.ambientProjection N K') M) :
    IsNilpotentOn E M := by
  classical
  intro m
  have := ρ.smooth_latticeAmbient N k
  let φ := ρ.frameChartEquiv N k hJ g
  let C' := ρ.conjugate N k g C
  let ψ := ρ.sourceChartEquiv N hJ g C
  let Z := (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K')))).obj
    (ρ.latticeAmbient N K')
  have := ρ.smooth_latticeAmbient_of_smooth N K'
  let V : Z.left.Opens := (ρ.sourceChart N k hJ g C).opensRange
  have hV : IsAffineOpen V := ρ.isAffineOpen_sourceChart N hJ g _
  obtain ⟨θ, hθ, hθ0, hθδ⟩ := Grassmannian.exists_polynomialCoefficients C' δ hJ γ hγ h₀ htri hinv
  let σ := Grassmannian.sourceSection C' hJ _ h₀
  let δV : Derivation k Γ(Z.left, V) Γ(Z.left, V) := Derivation.mk'
    (ψ.toLinearMap ∘ₗ (Grassmannian.sourceDerivation Jc C' δ).toLinearMap ∘ₗ
      ψ.symm.toLinearMap) fun x y => by simp [map_mul, smul_eq_mul]
  obtain ⟨w, hw, hwV⟩ : ∃ w : differentialOperatorsOn Z V, IsVectorField w ∧
      ∀ b, w.1 ⟨V, le_rfl⟩ b = δV b :=
    ⟨_, SmoothCrystals.isVectorField_sheafOperator hV δV, fun b =>
      LinearMap.congr_fun (SmoothCrystals.sheafOperator_eval hV _) b⟩
  let e := Fintype.equivFin (Grassmannian.ProductVariables Jc)
  let coeffs := AddMonoidHom.mk' (fun b => Finsupp.mapRange φ (map_zero _) (θ (ψ.symm b)))
    fun x y => by ext i; simp
  refine hinvM.exists_pow_smul_eq_zero hM (ρ.isAffineOpen_frameChart N k hJ g)
    (ρ.frameCoordinates N k hJ g e) hV
        (opensRange_le_preimage _ (ρ.sourceChart_ambientMap N hJ g C hC))
    (opensRange_le_preimage _ (ρ.sourceChart_projection N hJ g C))
    ((φ : _ →+* _).comp ((σ : _ →+* MvPolynomial (Grassmannian.ProductVariables Jc) k).comp
      (ψ.symm : _ →+* Grassmannian.SourceRing Jc C'))) (fun r => ?_) (fun r => ?_) hw
    (fun r => ?_) E.2 (fun r => ?_) coeffs (fun r b i => ?_) (fun b => ?_) (fun b i => ?_) m
  · obtain ⟨f, rfl⟩ := φ.surjective r
    refine (congrArg _ (ρ.appLE_ambientMap_frameChartEquiv N hJ g C hC f)).trans ?_
    change φ (σ (ψ.symm (ψ (Grassmannian.actionHom Jc k C' f)))) = φ f
    rw [ψ.symm_apply_apply]
    exact congrArg φ (DFunLike.congr_fun (Grassmannian.sourceSection_comp_actionHom C' hJ _ h₀) f)
  · obtain ⟨f, rfl⟩ := φ.surjective r
    refine (congrArg _ (ρ.appLE_projection_frameChartEquiv N hJ g C f)).trans ?_
    change φ (σ (ψ.symm (ψ (Grassmannian.projectionHom Jc k C' f)))) = φ f
    rw [ψ.symm_apply_apply]
    exact congrArg φ
      (DFunLike.congr_fun (Grassmannian.sourceSection_comp_projectionHom C' hJ _ h₀) f)
  · obtain ⟨f, rfl⟩ := φ.surjective r
    refine (congrArg _ (ρ.appLE_projection_frameChartEquiv N hJ g C f)).trans ((hwV _).trans ?_)
    change ψ (Grassmannian.sourceDerivation Jc C' δ
      (ψ.symm (ψ (Grassmannian.projectionHom Jc k C' f)))) = 0
    rw [ψ.symm_apply_apply, Grassmannian.sourceDerivation_projectionHom, map_zero]
  · obtain ⟨f, rfl⟩ := φ.surjective r
    refine (congrArg _ (ρ.appLE_ambientMap_frameChartEquiv N hJ g C hC f)).trans ((hwV _).trans ?_)
    refine Eq.trans ?_ (congrArg _ (hE f)).symm
    refine Eq.trans ?_ (ρ.appLE_ambientMap_frameChartEquiv N hJ g C hC _).symm
    change ψ (Grassmannian.sourceDerivation Jc C' δ
      (ψ.symm (ψ (Grassmannian.actionHom Jc k C' f)))) = _
    rw [ψ.symm_apply_apply, Grassmannian.sourceDerivation_actionHom C' δ hJ hC']
  · obtain ⟨f, rfl⟩ := φ.surjective r
    refine (congrArg (fun t => coeffs (t * b) i)
        (ρ.appLE_projection_frameChartEquiv N hJ g C f)).trans ?_
    change φ (θ (ψ.symm (ψ (Grassmannian.projectionHom Jc k C' f) * b)) i) =
      φ f * φ (θ (ψ.symm b) i)
    rw [map_mul, ψ.symm_apply_apply, hθ, map_mul]
  · change φ (θ (ψ.symm b) 0) = φ (σ (ψ.symm b))
    rw [hθ0]
  · change φ (θ (ψ.symm (w.1 ⟨V, le_rfl⟩ b)) i) = _ * φ (θ (ψ.symm b) (i + 1))
    rw [hwV, show ψ.symm (δV b) = Grassmannian.sourceDerivation Jc C' δ (ψ.symm b) from
      ψ.symm_apply_apply _, hθδ, map_mul, map_add, map_natCast, map_one]

omit [IsAlgClosed k] [Algebra.Smooth k H] [CharZero k] in
/-- A field of a chart that is the velocity of a curve keeping it keeps the functions vanishing on
an invariant set. -/
theorem mem_primeIdealOf_of_familyAction (ρ : MatrixRealisation k H) (N : ℕ)
    {d : ρ.AmbientDim N} {Jc : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (Jc j))
    (g : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) k)
    {K' : Type u} [CommRing K'] [Algebra k K']
    (C : ∀ j : Fin ρ.count, Matrix (ρ.Slots j N) (ρ.Slots j N) K') (hC : ∀ j, ∃ D, C j * D = 1)
    (γ : K' →ₐ[k] Polynomial k) (δ : Derivation k K' K')
    (hγ : ∀ c, Polynomial.derivative (γ c) = γ (δ c))
    (h₀ : ∀ j, (ρ.conjugate N k g C j).map ((Polynomial.aeval (0 : k)).comp γ) = 1)
    (htri : ∀ j, ∀ i ∉ Set.range (Jc j), ∀ b, γ (ρ.conjugate N k g C j i (Jc j b)) = 0)
    (hinv : ∀ j, IsUnit (((ρ.conjugate N k g C j).map γ).submatrix (Jc j) (Jc j)).det)
    {Ξ : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) k}
    (hC' : ∀ j, (ρ.conjugate N k g C j).map δ =
      ρ.conjugate N k g C j * (Ξ j).map (algebraMap k _))
    (E : vectorFields (ρ.latticeAmbient N k) (ρ.frameChart N k hJ g).opensRange)
    (hE : ∀ f, vectorFieldApply E (ρ.frameChartEquiv N k hJ g f) =
      ρ.frameChartEquiv N k hJ g (Grassmannian.vectorField Jc Ξ f))
    {Y : Set (ρ.latticeAmbient N k).left}
    (hY : (ρ.familyAction N C hC).left ⁻¹' Y = (ρ.ambientProjection N K').left ⁻¹' Y)
    {f : Γ((ρ.latticeAmbient N k).left, (ρ.frameChart N k hJ g).opensRange)}
    (hf : ∀ (x) (hx : x ∈ (ρ.frameChart N k hJ g).opensRange), x ∈ Y →
      f ∈ ((ρ.isAffineOpen_frameChart N k hJ g).primeIdealOf ⟨x, hx⟩).asIdeal)
    {x : (ρ.latticeAmbient N k).left} (hx : x ∈ (ρ.frameChart N k hJ g).opensRange) (hxY : x ∈ Y) :
    vectorFieldApply E f ∈
      ((ρ.isAffineOpen_frameChart N k hJ g).primeIdealOf ⟨x, hx⟩).asIdeal := by
  classical
  let φ := ρ.frameChartEquiv N k hJ g
  let C' := ρ.conjugate N k g C
  let ψ := ρ.sourceChartEquiv N hJ g C
  obtain ⟨L, hL, hL₀, hLδ⟩ := Grassmannian.exists_polynomialLift C' δ hJ γ hγ h₀ htri hinv
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, ∀ z, Φ (ψ z) = Polynomial.map φ.toRingEquiv.toRingHom (L z) :=
    ⟨(Polynomial.mapRingHom φ.toRingEquiv.toRingHom).comp (L.comp ψ.symm.toRingEquiv.toRingHom),
      fun z => congrArg (fun t => Polynomial.map φ.toRingEquiv.toRingHom (L t))
        (ψ.symm_apply_apply z)⟩
  have ha := ρ.appLE_ambientMap_frameChartEquiv N hJ g C hC
  have hp := ρ.appLE_projection_frameChartEquiv N hJ g C
  refine (ρ.isAffineOpen_frameChart N k hJ g).mem_primeIdealOf_of_lift _ _
    (ρ.isAffineOpen_sourceChart N hJ g _)
    (opensRange_le_preimage _ (ρ.sourceChart_ambientMap N hJ g C hC))
    (opensRange_le_preimage _ (ρ.sourceChart_projection N hJ g C))
    Φ (vectorFieldApply E)
    (fun r => ?_) (fun r => ?_) (fun r => ?_) hY hf hx hxY
  · obtain ⟨r, rfl⟩ := φ.surjective r
    refine ((congrArg Φ (hp r)).trans (hΦ _)).trans ?_
    rw [hL, Polynomial.map_C]
    rfl
  · obtain ⟨r, rfl⟩ := φ.surjective r
    refine (congrArg (Polynomial.coeff · 0) ((congrArg Φ (ha r)).trans (hΦ _))).trans ?_
    rw [Polynomial.coeff_map, hL₀]
    exact congrArg φ (DFunLike.congr_fun (Grassmannian.sourceSection_comp_actionHom C' hJ _ h₀) r)
  · obtain ⟨r, rfl⟩ := φ.surjective r
    refine ((congrArg Φ ((congrArg _ (hE r)).trans (ha _))).trans (hΦ _)).trans ?_
    refine Eq.trans ?_ (congrArg Polynomial.derivative ((congrArg Φ (ha r)).trans (hΦ _))).symm
    rw [Polynomial.derivative_map, ← hLδ, Grassmannian.sourceDerivation_actionHom C' δ hJ hC']

omit [Algebra.Smooth k H] in
/-- The field of `tˢ ξ` in the coordinates of the chart. -/
theorem cellEquiv_vectorField [Algebra.FiniteType k H] {α : X} {ξ : PointDerivation k H}
    (hξ : ξ ∈ P.weightSpace α) {s : ℕ} (hs : (s : ℤ) ≤ ν α)
    (f : MvPolynomial (Grassmannian.ProductVariables (cellColumns F ν N)) k) :
    cellEquiv F ν N (GrassmannianChart.blockField (cellBlock F ν N ξ s)
        (MvPolynomial.rename (cellVariables F ν N) f)) =
      ρ.frameChartEquiv N k (cellColumns_injective F ν N) (cellFrame F N)
        (Grassmannian.vectorField (cellColumns F ν N)
          (fun j => slotShift N ((F j).lieMatrix ξ) s) f) := by
  have h := vectorField_cellColumns F ν N (fun j => slotShift N ((F j).lieMatrix ξ) s)
    (fun j q p => congrFun (congrFun (cellBlock_toBlocks₂₁ F ν N hξ hs j) q) p) f
  refine (congrArg (cellEquiv F ν N) h.symm).trans ?_
  change ρ.frameChartEquiv N k (cellColumns_injective F ν N) (cellFrame F N)
    ((MvPolynomial.renameEquiv k (cellVariables F ν N)).symm
      ((MvPolynomial.renameEquiv k (cellVariables F ν N)) _)) = _
  rw [AlgEquiv.symm_apply_apply]

omit [CharZero k] [Algebra.Smooth k H] in
/-- The functions of the chart in its two coordinate systems. -/
theorem cellEquiv_rename (f : MvPolynomial (Grassmannian.ProductVariables (cellColumns F ν N)) k) :
    cellEquiv F ν N (MvPolynomial.rename (cellVariables F ν N) f) =
      ρ.frameChartEquiv N k (cellColumns_injective F ν N) (cellFrame F N) f := by
  change ρ.frameChartEquiv N k (cellColumns_injective F ν N) (cellFrame F N)
    ((MvPolynomial.renameEquiv k (cellVariables F ν N)).symm
      ((MvPolynomial.renameEquiv k (cellVariables F ν N)) f)) = _
  rw [AlgEquiv.symm_apply_apply]

/-- The field of `tˢ ξ`, `ξ` a vector of weight `α` and `s < ν α`, acts nilpotently on the
equivariant modules and keeps the functions vanishing on an invariant set. -/
theorem cellField_nilpotent_tangent {α : X} {ξ : PointDerivation k H}
    (hξ : ξ ∈ P.weightSpace α) {s : ℕ} (hs : (s : ℤ) < ν α)
    (E : vectorFields (ρ.latticeAmbient N k) (cellOpen F ν N))
    (hv : ∀ r, vectorFieldApply E (cellEquiv F ν N r) =
      cellEquiv F ν N (GrassmannianChart.blockField (cellBlock F ν N ξ s) r)) :
    (∀ (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
      isQuasicoherentDModule (ρ.latticeAmbient N k) M →
      IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M →
      IsNilpotentOn E M) ∧
    ∀ Y : Set (ρ.latticeAmbient N k).left,
      (ρ.ambientAction N).left ⁻¹' Y =
        (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹' Y →
      ∀ f, (∀ (x) (hx : x ∈ cellOpen F ν N), x ∈ Y →
          f ∈ ((isAffineOpen_cellOpen F ν N).primeIdealOf ⟨x, hx⟩).asIdeal) →
        ∀ (x) (hx : x ∈ cellOpen F ν N), x ∈ Y →
          vectorFieldApply E f ∈
            ((isAffineOpen_cellOpen F ν N).primeIdealOf ⟨x, hx⟩).asIdeal := by
  have : Algebra.Smooth k (JetAlgebra k H (2 * N)) := JetAlgebra.smooth k H (2 * N)
  have hα0 : α ≠ 0 := fun h => by rw [h, map_zero] at hs; omega
  obtain ⟨γ, hγ', hblock⟩ := exists_cellCurve F ν N hα0 hξ hs.le
  obtain ⟨D, hD⟩ := exists_rightInvariantDerivation ξ
  obtain ⟨δ, hδ⟩ := JetAlgebra.exists_derivation (m := 2 * N) D s
  have hγ : ∀ c, Polynomial.derivative (γ c) = γ (δ c) :=
    AlgebraicGeometry.JetAlgebra.derivation_comp_eq γ Polynomial.derivative' δ fun h n hn => by
      rw [hδ h n hn]
      refine (hγ' D hD h n hn).trans ?_
      split_ifs <;> simp
  obtain ⟨h₀, htri, hinv'⟩ := frameJetMatrix_curve F ν N γ (fun j => (hblock j).2.1)
    (fun j => (hblock j).2.2.1) fun j => (hblock j).2.2.2
  have hC' : ∀ j, (ρ.conjugate N k (cellFrame F N) (fun j => ρ.jetMatrix j N) j).map δ =
      ρ.conjugate N k (cellFrame F N) (fun j => ρ.jetMatrix j N) j *
        (slotShift N ((F j).lieMatrix ξ) s).map (algebraMap k _) := fun j => by
    rw [ρ.map_derivation_conjugate N k (cellFrame F N) (fun j => ρ.jetMatrix j N) δ
      (map_derivation_jetMatrix ρ N hD hδ j), slotShift_lieMatrix]
    rfl
  have hE : ∀ f, vectorFieldApply E
      (ρ.frameChartEquiv N k (cellColumns_injective F ν N) (cellFrame F N) f) =
      ρ.frameChartEquiv N k (cellColumns_injective F ν N) (cellFrame F N)
        (Grassmannian.vectorField (cellColumns F ν N)
          (fun j => slotShift N ((F j).lieMatrix ξ) s) f) := fun f => by
    rw [← cellEquiv_rename F ν N f]
    exact (hv _).trans (cellEquiv_vectorField F ν N hξ hs.le f)
  exact ⟨fun M hM hinv => ρ.exists_pow_smul_eq_zero_of_familyAction N
      (cellColumns_injective F ν N) (cellFrame F N) (fun j => ρ.jetMatrix j N)
      (fun j => ρ.jetMatrix_rightInverse j N) γ δ hγ h₀ htri hinv' hC' E hE hM hinv,
    fun Y hY f hf x hx hxY => ρ.mem_primeIdealOf_of_familyAction N
      (cellColumns_injective F ν N) (cellFrame F N) (fun j => ρ.jetMatrix j N)
      (fun j => ρ.jetMatrix_rightInverse j N) γ δ hγ h₀ htri hinv' hC' E hE hY hf hx hxY⟩

/-- **The fields of the cell group are tangent to the invariant sets and act nilpotently on the
equivariant modules.** -/
theorem exists_nilpotent_cellFields [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    (hν : P.IsDominant ν) (hb : ρ.IsBounded N (P.loopPoint ν)) :
    ∃ (d : ℕ) (v : Fin d → vectorFields (ρ.latticeAmbient N k) (cellOpen F ν N)),
      (d : ℤ) = ν P.twoRho ∧
      (∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
        Submodule.span k ((fun l => (v l).1) '' Set.Ioi a)) ∧
      (∃ f : Fin d → Γ((ρ.latticeAmbient N k).left, cellOpen F ν N),
        ρ.loopClosedPoint N (P.loopPoint ν) ∈ (ρ.latticeAmbient N k).left.basicOpen
          (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det) ∧
      (∀ Y : Set (ρ.latticeAmbient N k).left,
        (ρ.ambientAction N).left ⁻¹' Y =
          (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹' Y →
        ∀ a f, (∀ (x) (hx : x ∈ cellOpen F ν N), x ∈ Y →
            f ∈ ((isAffineOpen_cellOpen F ν N).primeIdealOf ⟨x, hx⟩).asIdeal) →
          ∀ (x) (hx : x ∈ cellOpen F ν N), x ∈ Y →
            vectorFieldApply (v a) f ∈
              ((isAffineOpen_cellOpen F ν N).primeIdealOf ⟨x, hx⟩).asIdeal) ∧
      ∀ M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        isQuasicoherentDModule (ρ.latticeAmbient N k) M →
        IsInvariantAlong (ρ.ambientAction N)
          (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M →
        ∀ a, IsNilpotentOn (v a) M := by
  classical
  obtain ⟨d, v, ξ, s, hd, hprop, hv, hbr, hf⟩ := exists_cellFields F ν hG hν hb
    (isAffineOpen_cellOpen F ν N) (cellEquiv F ν N) (loopClosedPoint_mem_cellOpen F ν hb)
    (loopClosedPoint_not_mem_basicOpen F ν hb)
  refine ⟨d, v, hd, hbr, hf, fun Y hY a => ?_, fun M hM hinv a => ?_⟩ <;>
    obtain ⟨-, α, hα, hξ, hs⟩ := hprop a
  · exact (cellField_nilpotent_tangent F ν N hξ hs (v a) (hv a)).2 Y hY
  · exact (cellField_nilpotent_tangent F ν N hξ hs (v a) (hv a)).1 M hM hinv

end SatakePackage.LanglandsStatement.MatrixRealisation

end
