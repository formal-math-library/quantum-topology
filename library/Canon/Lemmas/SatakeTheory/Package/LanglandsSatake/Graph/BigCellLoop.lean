import Canon.Lemmas.LanglandsSatake.Graph.BigCellFrame
import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow
import Canon.Lemmas.LanglandsStatement.Satake.WindowModel
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.InvariantCriterion

/-!
# Loops in the opposite big cell

For a linearly reductive group with a matrix realisation, let the lattices of a loop meet
`t⁻¹ k[t⁻¹]ⁿ` only in zero and have frames in `1 + t⁻¹ Mₙ(k[t⁻¹])`. These frames are the
matrices of one loop of the group, which has the class of the given one: an invariant function at
the inverse frame lies both in `k[t⁻¹]` and in `k⟦t⟧`, so is its value at the identity.

## Main results

* `LanglandsSatake.exists_loop_of_bigCell`: the loop.
-/

noncomputable section

open Matrix LaurentSeries LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup)

open SatakePackage.HopfAlgebra.GeneralLinearQuotient SatakePackage.Module.GeneralLinearBasis

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The indices of the sum of the representations of a realisation. -/
abbrev BlockIndex : Type := Σ j : Fin ρ.count, Fin (ρ.size j)

/-- The sum of the representations of a realisation. -/
def blockCoeff : Fin (Fintype.card (BlockIndex ρ)) → Fin (Fintype.card (BlockIndex ρ)) → H :=
  fun p q => blockDiagonal' (fun j => Matrix.of (ρ.coeff j))
    ((Fintype.equivFin _).symm p) ((Fintype.equivFin _).symm q)

/-- The sum of the representations is a matrix of coefficients. -/
theorem isComatrix_blockCoeff : FDComod.IsComatrix (k := k) (blockCoeff ρ) := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · simp only [blockCoeff]
    rw [← (Fintype.equivFin (BlockIndex ρ)).sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma]
    generalize (Fintype.equivFin (BlockIndex ρ)).symm p = p'
    generalize (Fintype.equivFin (BlockIndex ρ)).symm q = q'
    obtain ⟨j, a⟩ := p'
    obtain ⟨j', b⟩ := q'
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [blockDiagonal'_apply_ne _ _ _ hi.symm])
      (by simp)]
    rcases eq_or_ne j j' with rfl | hj
    · simp [(ρ.isComatrix j).1]
    · simp [blockDiagonal'_apply_ne _ _ _ hj]
  · have h : p = q ↔ (Fintype.equivFin (BlockIndex ρ)).symm p =
        (Fintype.equivFin (BlockIndex ρ)).symm q := (Equiv.injective _).eq_iff.symm
    simp only [h, blockCoeff]
    generalize (Fintype.equivFin (BlockIndex ρ)).symm p = p'
    generalize (Fintype.equivFin (BlockIndex ρ)).symm q = q'
    obtain ⟨j, a⟩ := p'
    obtain ⟨j', b⟩ := q'
    rcases eq_or_ne j j' with rfl | hj
    · simp [(ρ.isComatrix j).2]
    · simp [blockDiagonal'_apply_ne _ _ _ hj, hj]

/-- The sum of the representations generates. -/
theorem adjoin_blockCoeff :
    Algebra.adjoin k (⋃ p, ⋃ q,
      ({blockCoeff ρ p q, HopfAlgebra.antipode k (blockCoeff ρ p q)} : Set H)) = ⊤ := by
  refine eq_top_iff.2 (ρ.generates.ge.trans (Algebra.adjoin_mono ?_))
  simp only [Set.iUnion_subset_iff]
  intro j a b x hx
  simp only [Set.mem_iUnion]
  exact ⟨Fintype.equivFin _ ⟨j, a⟩, Fintype.equivFin _ ⟨j, b⟩, by simpa [blockCoeff] using hx⟩

variable {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']

/-- Values of functions on invertible matrices are natural. -/
theorem map_points_symm {n : ℕ} (f : S →ₐ[k] S') (U : (Matrix (Fin n) (Fin n) S)ˣ)
    (U' : (Matrix (Fin n) (Fin n) S')ˣ) (hU : U.val.map f = U'.val)
    (b : Module.GeneralLinearBasis.CoordRing k n) :
    f ((points k n S).symm U b) = (points k n S').symm U' b := by
  refine DFunLike.congr_fun (algHom_ext (f := f.comp ((points k n S).symm U))
    (g := (points k n S').symm U') fun i j => ?_) b
  exact (congrArg f (points_symm_apply (k := k) _ U false i j)).trans
    ((congrFun (congrFun hU i) j).trans (points_symm_apply (k := k) _ U' false i j).symm)

/-- An invertible block matrix with entries in a subalgebra, its inverse too, is invertible
over the subalgebra. -/
theorem exists_block_unit (B : Subalgebra k S)
    (x x' : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) S)
    (h : ∀ j, x j * x' j = 1) (hx : ∀ j a b, x j a b ∈ B) (hx' : ∀ j a b, x' j a b ∈ B) :
    ∃ U : (Matrix (Fin (Fintype.card (BlockIndex ρ))) (Fin (Fintype.card (BlockIndex ρ))) B)ˣ,
      U.val.map B.val = (blockDiagonal' x).submatrix (Fintype.equivFin _).symm
        (Fintype.equivFin _).symm := by
  let z : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) B :=
    fun j => Matrix.of fun a b => ⟨x j a b, hx j a b⟩
  let z' : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) B :=
    fun j => Matrix.of fun a b => ⟨x' j a b, hx' j a b⟩
  have hz : ∀ j, z j * z' j = 1 := fun j => by
    refine Matrix.map_injective (f := B.val) Subtype.val_injective ?_
    dsimp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact h j
  have h1 : blockDiagonal' z * blockDiagonal' z' = 1 := by
    rw [← blockDiagonal'_mul, show (fun j => z j * z' j) = 1 from funext hz, blockDiagonal'_one]
  have h2 : (blockDiagonal' z).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm *
      (blockDiagonal' z').submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm = 1 := by
    rw [submatrix_mul_equiv, h1, submatrix_one_equiv]
  refine ⟨⟨_, _, h2, mul_eq_one_comm.1 h2⟩, Matrix.ext fun p q => ?_⟩
  obtain ⟨p, rfl⟩ := (Fintype.equivFin (BlockIndex ρ)).surjective p
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (BlockIndex ρ)).surjective q
  simp only [Matrix.map_apply, submatrix_apply, Equiv.symm_apply_apply]
  obtain ⟨j, a⟩ := p
  obtain ⟨j', b⟩ := q
  rcases eq_or_ne j j' with rfl | hj
  · simp [z]
  · simp [blockDiagonal'_apply_ne _ _ _ hj]

variable {ρ}

/-- Frames of the opposite big cell are the matrices of a loop of a linearly reductive group. -/
theorem exists_loop_of_bigCell {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (γ : LoopGroup k H k) (h : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k))
    (hh : ∀ j a b (m : ℤ), 0 ≤ m →
      (h j a b).coeff m =
        ((1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k)) a b).coeff m)
    (hint : ∀ j a b, (ρ.matrix γ⁻¹ j * h j) a b ∈ LaurentSeries.degreeGE 0)
    (htr : ∀ j (v : Fin (ρ.size j) → LaurentSeries k),
      (∀ a (m : ℤ), 0 ≤ m → (v a).coeff m = 0) →
      (∀ a, (ρ.matrix γ⁻¹ j *ᵥ v) a ∈ LaurentSeries.degreeGE 0) → v = 0) :
    ∃ y : LoopGroup k H k, (∀ j, ρ.matrix y j = h j) ∧
      (∀ j a b, ρ.matrix y⁻¹ j a b ∈ polarSubalgebra k) ∧
      γ⁻¹ * y ∈ (ArcGroup.toLoopGroup k H k).range := by
  classical
  choose h' hhh' hh'h hpol D hD hD' using fun j =>
    exists_polar_inverse (ρ.matrix_inv_mul_matrix γ j).2 (hh j) (hint j) (htr j)
  have hpolh : ∀ j a b, h j a b ∈ polarSubalgebra k := fun j a b m hm => by
    rw [hh j a b m hm.le, Matrix.one_apply]
    split_ifs
    · rw [HahnSeries.coeff_one, if_neg hm.ne']
    · simp
  let O : Subalgebra k (LaurentSeries k) := (LaurentSeries.ofPowerSeriesAlgHom k k).range
  have hO : ∀ x, x ∈ O ↔ x ∈ LaurentSeries.degreeGE 0 := fun x =>
    ⟨fun ⟨f, hf⟩ => LaurentSeries.mem_degreeGE_zero_iff.2 ⟨f, hf⟩,
      fun hx => (LaurentSeries.mem_degreeGE_zero_iff.1 hx).imp fun f hf => hf⟩
  -- the inverse frame and the frame of the lattice against each other
  obtain ⟨U, hU⟩ := exists_block_unit ρ (polarSubalgebra k) h' h hh'h hpol hpolh
  obtain ⟨V, hV⟩ := exists_block_unit ρ O (fun j => h' j * ρ.matrix γ j)
    (fun j => ρ.matrix γ⁻¹ j * h j)
    (fun j => by rw [← Matrix.mul_assoc, Matrix.mul_assoc (h' j),
      (ρ.matrix_inv_mul_matrix γ j).2, Matrix.mul_one, hh'h])
    (fun j a b => by rw [← hD j]; exact ⟨D j a b, rfl⟩)
    (fun j a b => (hO _).2 (hint j a b))
  let U₁ := Units.map (polarSubalgebra k).val.toRingHom.mapMatrix.toMonoidHom U
  have hc := isComatrix_blockCoeff ρ
  have hγ : (pointUnit hc γ.val.ofConv).val =
      (blockDiagonal' fun j => ρ.matrix γ j).submatrix (Fintype.equivFin _).symm
        (Fintype.equivFin _).symm := Matrix.ext fun p q => by
    obtain ⟨⟨j, a⟩, rfl⟩ := (Fintype.equivFin (BlockIndex ρ)).surjective p
    obtain ⟨⟨j', b⟩, rfl⟩ := (Fintype.equivFin (BlockIndex ρ)).surjective q
    change γ.val.ofConv (blockCoeff ρ _ _) = _
    simp only [submatrix_apply, blockCoeff, Equiv.symm_apply_apply]
    rcases eq_or_ne j j' with rfl | hj
    · simp [MatrixRealisation.matrix]
    · simp [blockDiagonal'_apply_ne _ _ _ hj]
  let e0 : polarSubalgebra k →ₐ[k] k :=
    { toFun := fun r => r.1.coeff 0
      map_one' := by simp
      map_mul' := fun r s => coeff_zero_mul r.2 s.2
      map_zero' := rfl
      map_add' := fun r s => rfl
      commutes' := fun r => by
        change (algebraMap k (LaurentSeries k) r).coeff 0 = r
        simp [HahnSeries.algebraMap_apply'] }
  have h'0 : ∀ j a b, (h' j a b).coeff 0 = if a = b then 1 else 0 := fun j a b => by
    have h1 := congrArg (fun r : LaurentSeries k => r.coeff 0)
      (congrFun (congrFun (hhh' j) a) b)
    simp only [Matrix.mul_apply, HahnSeries.coeff_sum] at h1
    rw [Finset.sum_congr rfl fun c _ => coeff_zero_mul (hpolh j a c) (hpol j c b)] at h1
    simpa [hh j a _ 0 le_rfl, Matrix.one_apply,
      apply_ite (fun r : LaurentSeries k => r.coeff 0)] using h1
  have hU0 : U.val.map e0 = (1 : (Matrix _ _ k)ˣ).val := Matrix.ext fun p q => by
    have h1 := congrArg (fun r : LaurentSeries k => r.coeff 0) (congrFun (congrFun hU p) q)
    have h : p = q ↔ (Fintype.equivFin (BlockIndex ρ)).symm p =
        (Fintype.equivFin (BlockIndex ρ)).symm q := (Equiv.injective _).eq_iff.symm
    refine h1.trans ?_
    simp only [submatrix_apply, Units.val_one, Matrix.one_apply, h]
    generalize (Fintype.equivFin (BlockIndex ρ)).symm p = p'
    generalize (Fintype.equivFin (BlockIndex ρ)).symm q = q'
    obtain ⟨j, a⟩ := p'
    obtain ⟨j', b⟩ := q'
    rcases eq_or_ne j j' with rfl | hj
    · simp [h'0]
    · simp [blockDiagonal'_apply_ne _ _ _ hj, hj]
  obtain ⟨g, hg⟩ := exists_pointMatrix_of_invariant hc hμ (adjoin_blockCoeff ρ) U₁ fun b hb
      hb0 => by
    set x := (points k _ _).symm U₁ b
    have hx1 : x ∈ polarSubalgebra k := by
      rw [show x = (polarSubalgebra k).val ((points k _ _).symm U b) from
        (map_points_symm _ U U₁ rfl b).symm]
      exact ((points k _ _).symm U b).2
    have hx2 : x ∈ O := by
      let V₁ := Units.map O.val.toRingHom.mapMatrix.toMonoidHom V
      have : U₁ * pointUnit hc γ.val.ofConv = V₁ := Units.ext <| by
        change U.val.map (polarSubalgebra k).val * (pointUnit hc γ.val.ofConv).val = V.val.map O.val
        rw [hU, hγ, submatrix_mul_equiv, ← blockDiagonal'_mul, hV]
      rw [show x = (points k _ _).symm V₁ b by
        rw [← this, apply_eq_of_mul_pointMatrix hc hb], ← map_points_symm O.val V V₁ rfl b]
      exact ((points k _ _).symm V b).2
    have hx0 : x.coeff 0 = 0 := by
      have h1 := map_points_symm e0 U 1 hU0 b
      have h2 : x = (polarSubalgebra k).val ((points k _ _).symm U b) :=
        (map_points_symm _ U U₁ rfl b).symm
      rw [h2]
      refine h1.trans ?_
      have h3 : (Bialgebra.counitAlgHom k H).comp (restriction hc) = (points k _ k).symm 1 := by
        refine algHom_ext fun i j => ?_
        refine (congrArg (Bialgebra.counitAlgHom k H)
          (points_symm_apply (k := k) H (comatrixUnit hc) false i j)).trans ?_
        refine (hc.2 i j).trans ?_
        refine Eq.trans ?_ (points_symm_apply (k := k) k 1 false i j).symm
        simp [Matrix.one_apply]
      rw [← h3, AlgHom.comp_apply, hb0, map_zero]
    rw [eq_C_coeff_zero hx1 ((hO x).1 hx2), hx0, map_zero]
  let z : LoopGroup k H k := HopfAlgebra.Points.ofAlgHom k H g
  have hz : z.val.ofConv = g := AlgHom.ext fun _ => rfl
  have hzj : ∀ j, ρ.matrix z j = h' j := fun j => Matrix.ext fun a b => by
    have h1 := (congrFun (congrFun hg (Fintype.equivFin _ ⟨j, a⟩))
        (Fintype.equivFin _ ⟨j, b⟩)).trans
      (congrFun (congrFun hU (Fintype.equivFin _ ⟨j, a⟩)) (Fintype.equivFin _ ⟨j, b⟩))
    simpa [HopfAlgebra.pointMatrix, blockCoeff, MatrixRealisation.matrix, hz] using h1
  have hyj : ∀ j, ρ.matrix z⁻¹ j = h j := fun j => by
    calc ρ.matrix z⁻¹ j = ρ.matrix z⁻¹ j * (h' j * h j) := by rw [hh'h, Matrix.mul_one]
      _ = h j := by
        rw [← hzj, ← Matrix.mul_assoc, (ρ.matrix_inv_mul_matrix z j).1, Matrix.one_mul]
  refine ⟨z⁻¹, hyj, fun j a b => ?_, ?_⟩
  · rw [inv_inv, hzj]
    exact hpol j a b
  · set w := γ⁻¹ * z⁻¹
    have hw : ∀ x : H, w.val.ofConv x ∈ O := by
      suffices (⊤ : Subalgebra k H) ≤ O.comap w.val.ofConv from fun x => this (Algebra.mem_top)
      rw [← ρ.generates, Algebra.adjoin_le_iff]
      simp only [Set.iUnion_subset_iff]
      rintro j a b x (rfl | hx)
      · change ρ.matrix w j a b ∈ O
        rw [ρ.matrix_mul, hyj]
        exact (hO _).2 (hint j a b)
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        change w.val.ofConv (HopfAlgebra.antipode k (ρ.coeff j a b)) ∈ O
        rw [← MatrixRealisation.inv_apply]
        change ρ.matrix w⁻¹ j a b ∈ O
        rw [_root_.mul_inv_rev, inv_inv, inv_inv, ρ.matrix_mul, hzj, ← hD j]
        exact ⟨D j a b, rfl⟩
    let f : H →ₐ[k] PowerSeries k :=
      (AlgEquiv.ofInjective (LaurentSeries.ofPowerSeriesAlgHom k k)
        HahnSeries.ofPowerSeries_injective).symm.toAlgHom.comp (w.val.ofConv.codRestrict O hw)
    refine ⟨HopfAlgebra.Points.ofAlgHom k H f, Units.ext (WithConv.ofConv_injective
      (AlgHom.ext fun x => ?_))⟩
    exact congrArg Subtype.val ((AlgEquiv.ofInjective (LaurentSeries.ofPowerSeriesAlgHom k k)
      HahnSeries.ofPowerSeries_injective).apply_symm_apply (w.val.ofConv.codRestrict O hw x))

end SatakePackage.LanglandsSatake
