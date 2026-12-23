/-
Representations as parts of faithful ones.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.BigCellOpen
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Relations

/-!
# The highest vector of a part of a faithful representation

Every representation with a weight basis is a part of a faithful one, so that the results about
faithful representations apply to its highest vector.

## Main results

* `HopfAlgebra.WeightRep.exists_append`: the sum of a faithful representation and another one.
* `HopfAlgebra.CellDatum.exists_weight_eq_reflection`: the reflections of weights are weights.
* `HopfAlgebra.CellDatum.coroot'_nonneg`: the highest weight of a representation is dominant.
* `HopfAlgebra.CellDatum.rootMat_eq_zero`: positive root vectors kill the highest vector.
-/

noncomputable section

open HopfAlgebra
open Multiplicative (ofAdd)

universe u

/-- A representation with a weight basis is a part of a faithful one. -/
theorem HopfAlgebra.WeightRep.exists_append {k X : Type*} {H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n d : ℕ}
    (W : WeightRep T n) {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin d → X}
    (hχ : ∀ i j, T (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) :
    ∃ V : WeightRep T (n + d), (∀ i j, V.c (Fin.natAdd n i) (Fin.natAdd n j) = c i j) ∧
      (∀ i j, V.c (Fin.castAdd d i) (Fin.natAdd n j) = 0) ∧
      (∀ i, V.χ (Fin.castAdd d i) = W.χ i) ∧ ∀ i, V.χ (Fin.natAdd n i) = χ i := by
  let C : Fin (n + d) → Fin (n + d) → H := fun i => Fin.addCases
    (fun i j => Fin.addCases (fun j => W.c i j) (fun _ => 0) j)
    (fun i j => Fin.addCases (fun _ => 0) (fun j => c i j) j) i
  have h11 (i j) : C (Fin.castAdd d i) (Fin.castAdd d j) = W.c i j := by simp [C]
  have h12 (i j) : C (Fin.castAdd d i) (Fin.natAdd n j) = 0 := by simp [C]
  have h21 (i j) : C (Fin.natAdd n i) (Fin.castAdd d j) = 0 := by simp [C]
  have h22 (i j) : C (Fin.natAdd n i) (Fin.natAdd n j) = c i j := by simp [C]
  have hne (i : Fin n) (j : Fin d) : Fin.castAdd d i ≠ Fin.natAdd n j := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  refine ⟨⟨C, Fin.addCases W.χ χ, ⟨fun i j => ?_, fun i j => ?_⟩, ?_, fun i j => ?_⟩, h22, h12,
    fun i => by simp, fun i => by simp⟩
  · rw [Fin.sum_univ_add]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [h11, h12, h21, W.isComatrix.1, TensorProduct.zero_tmul, Finset.sum_const_zero,
        add_zero]
    · simp only [h11, h12, h22, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        Finset.sum_const_zero, add_zero, map_zero]
    · simp only [h11, h21, h22, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        Finset.sum_const_zero, add_zero, map_zero]
    · simp only [h12, h21, h22, hc.1, TensorProduct.zero_tmul, Finset.sum_const_zero, zero_add]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [h11, W.isComatrix.2, Fin.castAdd_inj]
    · rw [h12, map_zero, if_neg (hne _ _)]
    · rw [h21, map_zero, if_neg (hne _ _).symm]
    · simp only [h22, hc.2, Fin.natAdd_inj]
  · refine top_le_iff.1 (W.adjoin_eq_top.ge.trans (Algebra.adjoin_mono
      (Set.union_subset_union ?_ ?_)))
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      exact ⟨(Fin.castAdd d i, Fin.castAdd d j), h11 i j⟩
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      exact ⟨(Fin.castAdd d i, Fin.castAdd d j), congrArg _ (h11 i j)⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [h11, W.torus_c, Fin.castAdd_inj, Fin.addCases_left]
    · rw [h12, map_zero, if_neg (hne _ _)]
    · rw [h21, map_zero, if_neg (hne _ _).symm]
    · simp only [h22, hχ, Fin.natAdd_inj, Fin.addCases_right]

namespace HopfAlgebra.CellDatum

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type u} [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {n d : ℕ}

/-- The reflections of the weights of a representation are weights. -/
theorem exists_weight_eq_reflection {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c)
    {χ : Fin d → X}
    (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
    (i : ι) (m : Fin d) : ∃ l, χ l = D.P.reflection i (χ m) := by
  let M (g : Points k H (AddMonoidAlgebra k X)) : Matrix (Fin d) (Fin d) (AddMonoidAlgebra k X) :=
    (Matrix.of c).map g.toAlgHom
  have hM (g h : Points k H (AddMonoidAlgebra k X)) : M (g * h) = M g * M h :=
    map_comatrix_convMul hc g.val h.val
  have hM1 : M 1 = 1 := map_comatrix_convOne hc
  have htor (t : Multiplicative X →* AddMonoidAlgebra k X) :
      M (D.tor t) = Matrix.diagonal fun j => t (ofAdd (χ j)) := by
    refine Matrix.ext fun a b => ?_
    change AddMonoidAlgebra.lift k _ X t (D.torus (c a b)) = _
    rw [hχ, Matrix.diagonal_apply]
    split_ifs
    · rw [AddMonoidAlgebra.lift_single, one_smul]
    · rw [map_zero]
  obtain ⟨l, hl⟩ : ∃ l, M (D.w i) l m ≠ 0 := by
    by_contra! h
    have h1 := congrFun (congrFun (hM (D.w i)⁻¹ (D.w i)) m) m
    rw [inv_mul_cancel, hM1, Matrix.one_apply_eq, Matrix.mul_apply,
      Finset.sum_eq_zero fun l _ => by rw [h, mul_zero]] at h1
    exact one_ne_zero h1
  obtain ⟨a, ha⟩ : ∃ a : k, M (D.w i) l m = AddMonoidAlgebra.single 0 a :=
    ⟨(D.w i : Points k H k).toAlgHom (c l m), congrArg
      (fun g : Points k H (AddMonoidAlgebra k X) => g.toAlgHom (c l m))
      (D.map_w (Algebra.ofId k (AddMonoidAlgebra k X)) i).symm⟩
  have h := congrFun (congrFun (congrArg M (D.w_tor i (AddMonoidAlgebra.of k X))) l) m
  rw [hM, hM, htor, htor, Matrix.mul_diagonal, Matrix.diagonal_mul, ha] at h
  have h1 := congrArg (fun f => f.coeff) h
  simp only [reflect, MonoidHom.comp_apply, AddMonoidAlgebra.of_apply,
    AddMonoidAlgebra.single_mul_single, zero_add, add_zero, mul_one, one_mul,
    AddMonoidAlgebra.coeff_single] at h1
  have ha0 : a ≠ 0 := fun h0 => hl (by rw [ha, h0, AddMonoidAlgebra.single_zero])
  have h2 := ((Finsupp.single_eq_single_iff _ _ _ _).1 h1).resolve_right fun h' => ha0 h'.1
  exact ⟨l, ((D.P.reflection_same i (χ l)).symm.trans (congrArg (D.P.reflection i) h2.1.symm))⟩

/-- The highest weight of a representation is dominant. -/
theorem coroot'_nonneg {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c)
    {χ : Fin d → X}
    (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {r : Y}
    {i₀ : Fin d} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r) {i : ι}
    (hi : 0 < D.P.root' i r) : 0 ≤ D.P.coroot' i (χ i₀) := by
  obtain ⟨l, hl⟩ := exists_weight_eq_reflection hc hχ i i₀
  have h1 : D.P.toLinearMap (χ l) r =
      D.P.toLinearMap (χ i₀) r - D.P.coroot' i (χ i₀) * D.P.root' i r := by
    simp [hl, RootPairing.reflection_apply, RootPairing.root', RootPairing.coroot']
  have h2 : D.P.toLinearMap (χ l) r ≤ D.P.toLinearMap (χ i₀) r := by
    obtain rfl | hl := eq_or_ne l i₀
    · exact le_rfl
    · exact (hi₀ l hl).le
  rw [h1, sub_le_self_iff] at h2
  exact nonneg_of_mul_nonneg_left h2 hi

/-- Positive root vectors kill the highest vector. -/
theorem rootMat_eq_zero [CharZero k] [Module.Free ℤ X] {F : RootDecomposition D.torus D.P}
    (V : WeightRep D.torus (n + d)) {χ : Fin d → X} {i₀ : Fin d}
    (h12 : ∀ i, V.c (Fin.castAdd d i) (Fin.natAdd n i₀) = 0)
    (hχ : ∀ i, V.χ (Fin.natAdd n i) = χ i) {r : Y}
    (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r) {i : ι}
    (hi : 0 < D.P.root' i r) (p : Fin (n + d)) : F.rootMat V i p (Fin.natAdd n i₀) = 0 := by
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  · rw [RootDecomposition.rootMat, WeightRep.formMat_apply, h12, map_zero]
  · by_contra h
    have h1 := (F.rootMat_pow_eq_zero_or V i 1 (Fin.natAdd n p) (Fin.natAdd n i₀)).resolve_left
      (by rwa [pow_one])
    rw [hχ, hχ, one_smul] at h1
    have h2 : D.P.toLinearMap (χ p) r = D.P.toLinearMap (χ i₀) r + D.P.root' i r := by
      rw [h1, map_add]
      rfl
    obtain rfl | hp := eq_or_ne p i₀
    · omega
    · have := hi₀ p hp
      omega

end HopfAlgebra.CellDatum
