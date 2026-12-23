import Canon.Lemmas.MainEquivalence.DeepBundles.HighestWeightBlocks
import Canon.Lemmas.MainEquivalence.OpenCell.ColumnMinors
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellCharacters
import Canon.Lemmas.MainEquivalence.PrincipalSteps.AttractorCoefficients
import Canon.Lemmas.MainEquivalence.Transversality.OpenCell

/-!
# Points that keep the highest lines

Let `l` be a cocharacter of a maximal torus of a reductive group that is negative on the simple
roots in `J` and zero on the others. The points that keep the lines of the highest weights of `J`
are those of the attractor of `-l`, because the first columns of the representations generate the
functions on the opposite unipotent group.

## Main results

* `HopfAlgebra.CellDatum.adjoin_column_eq_top`
* `HopfAlgebra.CellDatum.pointHom_eq_zero_of_column`
-/

noncomputable section

universe u

open PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct

/-- A weight that is orthogonal to all simple coroots but one is not orthogonal to the coroots of
the roots in which this simple root occurs. -/
theorem RootPairing.Base.coroot'_ne_zero_of_sum {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootPairing ι ℤ X Y} (b : P.Base) {i j : ι} {ω : X}
    (h : P.coroot' j ω ≠ 0) (h' : ∀ m ∈ b.support, m ≠ j → P.coroot' m ω = 0) (hj : j ∈ b.support)
    {z : ι → ℤ} (hz : P.root i = ∑ m ∈ b.support, z m • P.root m) (hzj : z j ≠ 0) :
    P.coroot' i ω ≠ 0 := fun h0 => by
  have := Fintype.ofFinite ι
  have hB (m : ι) : P.RootForm (P.root m) (P.root m) * P.coroot' m ω =
      2 * P.RootForm (P.root m) ω := by
    have h := congrArg (P.toLinearMap ω) (P.rootForm_self_smul_coroot m)
    rw [map_smul, map_nsmul, P.toLinearMap_apply_apply_Polarization] at h
    simpa using h
  have h1 := hB i
  rw [h0, mul_zero, hz, map_sum, LinearMap.sum_apply, Finset.mul_sum,
    Finset.sum_eq_single j (fun m hm hmj => by
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, ← hB, h' m hm hmj, mul_zero,
        mul_zero]) fun h => absurd hj h, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
    mul_left_comm, ← hB] at h1
  refine mul_ne_zero hzj (mul_ne_zero (fun h2 => P.ne_zero j ?_) h) h1.symm
  exact P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero (Submodule.subset_span ⟨j, rfl⟩) h2

namespace HopfAlgebra.CellDatum

section Field

variable {k H X : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base} {i : ι} {n : ℕ}
  (V : D.FundamentalRep b i n)

/-- A tangent vector that kills the first column kills the first vector. -/
theorem FundamentalRep.lieAction_eq_zero {ξ : PointDerivation k H}
    (h : ∀ p, PointDerivation.toForm k H ξ (V.c p 0) = 0) :
    (FDComod.ofMatrix V.c V.isComatrix).lieAction ξ (Pi.single 0 1) = 0 := by
  refine funext fun p => ?_
  have h1 := (FDComod.ofMatrix V.c V.isComatrix).apply_act (LinearMap.proj p)
    (PointDerivation.toForm k H ξ) (Pi.single 0 1)
  rw [FDComod.lieAction_apply]
  refine h1.trans (Eq.trans ?_ (h p))
  refine congrArg _ ?_
  rw [FDComod.coeffMap]
  simp [FDComod.matrixCoact_single, Pi.single_apply]

/-- The first vector has the highest weight. -/
theorem FundamentalRep.single_mem_weightSpace : Pi.single 0 1 ∈
    FDComod.weightSpace D.torus (FDComod.ofMatrix V.c V.isComatrix) (V.weight 0) := by
  have h (p) : (D.torus : H →ₗ[k] AddMonoidAlgebra k X) (V.c p 0) =
      if p = 0 then AddMonoidAlgebra.single (V.weight 0) 1 else 0 :=
    (V.torus_c p 0).trans (by split_ifs with h <;> simp [h])
  rw [FDComod.mem_weightSpace]
  refine (congrArg _ (FDComod.matrixCoact_single V.c 0)).trans ?_
  rw [map_sum, Finset.sum_eq_single 0 (fun p _ hp => ?_) fun h => absurd (Finset.mem_univ 0) h]
  · exact congrArg (Pi.single 0 1 ⊗ₜ[k] ·) ((h 0).trans (if_pos rfl))
  · exact (congrArg _ ((h p).trans (if_neg hp))).trans (TensorProduct.tmul_zero _ _)

variable [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X]
  (R : RootDecomposition D.torus D.P)

/-- Root vectors and coefficients of other weights. -/
theorem FundamentalRep.toForm_rootVec_eq_zero {j : ι} {p q : Fin (n + 1)}
    (h : V.weight p - V.weight q ≠ D.P.root j) :
    PointDerivation.toForm k H (R.rootVec j) (V.c p q) = 0 :=
  toForm_eq_zero_of_weight (fun m => R.lie_torus m j) h (V.mem_grading p q)

end Field

variable {k H X ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [AddCommGroup Y] [Finite ι] [Module.Finite ℤ X] [Module.Free ℤ X] {D : CellDatum k H ι X Y}
  [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {J : Set b.support} {l : X →+ ℤ}
  (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)

include hJ hJ'

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Finite ι] [Module.Finite ℤ X] [Module.Free ℤ X] [D.P.IsReduced] in
private theorem root_nonpos {j : ι} (hj : j ∈ b.support) : l (D.P.root j) ≤ 0 := by
  by_cases h : (⟨j, hj⟩ : b.support) ∈ J
  · exact (hJ _ h).le
  · exact (hJ' _ h).le

include R

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ X] [D.P.IsReduced] in
/-- **The highest columns generate the functions** on the unipotent group of `l`. -/
theorem adjoin_column_eq_top : Algebra.adjoin k
    {f : H ⧸ unipotentIdeal (innerAction D.torus) l |
      ∃ j ∈ J, ∃ p, f = Ideal.Quotient.mk _ ((V j).c p 0)} = ⊤ := by
  classical
  let I := unipotentIdeal (innerAction D.torus) l
  rw [← Algebra.adjoin_span]
  refine adjoin_eq_top_of_forall_derivation (isPositiveGrading_unipotent (innerAction D.torus) l)
    (fun x a ha => ?_) fun ζ hζ => ?_
  · induction ha using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add a a' _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul r a _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
    | mem a h =>
      obtain ⟨j, hj, p, rfl⟩ := h
      rw [proj_of_mem (mk_mem_grading _ ((V j).mem_grading p 0))]
      split_ifs
      · exact Submodule.subset_span ⟨j, hj, p, rfl⟩
      · exact zero_mem _
  have h1 : PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) I) ζ ∈
      R.rootSpan {i | 0 < l (D.P.root i)} := by
    rw [← toSubmodule_idealLie_unipotent R]
    exact map_mkBialgHom_mem I ζ
  obtain ⟨c, hc, hsum⟩ := Finsupp.mem_span_image_iff_linearCombination k |>.1 h1
  suffices h : c = 0 by
    refine map_mkBialgHom_injective I ?_
    rw [← hsum, h, map_zero, map_zero]
  ext i
  by_contra hi
  have hil : 0 < l (D.P.root i) := by
    by_contra h
    exact hi (Finsupp.notMem_support_iff.1 fun h' => h (hc h'))
  have hb (j) (hj : j ∈ b.support) : l (D.P.root j) ≤ 0 := root_nonpos hJ hJ' hj
  obtain ⟨z, -, -, hz⟩ := b.exists_root_eq_sum_int i
  obtain ⟨j, hjs, hj⟩ : ∃ j ∈ b.support, z j * l (D.P.root j) ≠ 0 := by
    by_contra! h
    rw [hz, map_sum, Finset.sum_eq_zero fun j hj => (map_zsmul l _ _).trans (h j hj)] at hil
    exact hil.false
  have hjJ : (⟨j, hjs⟩ : b.support) ∈ J := by
    by_contra h
    exact hj (by rw [hJ' _ h, mul_zero])
  let W := V ⟨j, hjs⟩
  refine b.coroot'_ne_zero_of_sum W.coroot'_pos.ne' W.coroot'_eq_zero hjs hz
    (left_ne_zero_of_mul hj) ((MainEquivalence.lieAction_rootVec_neg_eq_zero_iff R
      W.single_mem_weightSpace ?_ ?_).1 ?_)
  · exact fun h => one_ne_zero ((Pi.single_eq_same 0 1).symm.trans (congrFun h 0))
  · refine W.lieAction_eq_zero fun p => ?_
    by_cases hp : W.weight p - W.weight 0 = D.P.root i
    · have h2 := hζ _ (Submodule.subset_span ⟨_, hjJ, p, rfl⟩)
      have h3 : PointDerivation.toForm k H (PointDerivation.map
          (Bialgebra.Quotient.mkBialgHom (R := k) I) ζ) (W.c p 0) = 0 := h2
      rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
        Finset.sum_eq_single i (fun m _ hm => ?_)
          fun h => absurd (Finsupp.notMem_support_iff.1 h) hi,
        map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
      · exact (mul_eq_zero.1 h3).resolve_left hi
      · rw [map_smul, LinearMap.smul_apply, W.toForm_rootVec_eq_zero R (fun h => hm
          (D.P.root.injective (h.symm.trans hp))), smul_zero]
    · exact W.toForm_rootVec_eq_zero R hp
  · refine W.lieAction_eq_zero fun p => W.toForm_rootVec_eq_zero R fun h => ?_
    have h2 := congrArg l h
    rw [D.P.root_reflectionPerm, D.P.reflection_apply_self, map_sub, map_neg] at h2
    cases p using Fin.cases with
    | zero => omega
    | succ p =>
      have := W.lt_weight_succ hb hjs (hJ _ hjJ) p
      omega

/-- **The points that keep the highest lines** lie in the attractor of `-l`. -/
theorem pointHom_eq_zero_of_column {A : Type u} [CommRing A] [Algebra k A]
    {g : Points k H A} (hg : ∀ j ∈ J, ∀ p, p ≠ 0 → pointHom g ((V j).c p 0) = 0) {a : H}
    (ha : a ∈ attractorIdeal (innerAction D.torus) (-l)) : pointHom g a = 0 := by
  have hb (j) (hj : j ∈ b.support) : l (D.P.root j) ≤ 0 := root_nonpos hJ hJ' hj
  obtain ⟨q, u, hq, hu, rfl⟩ := exists_attractor_mul_unipotent R V hJ hJ' (g := g) fun j hj => by
    have h := congrFun₂ (pointMatrix_mul (V j).isComatrix g⁻¹ g) 0 0
    rw [inv_mul_cancel, pointMatrix_one (V j).isComatrix, Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_eq_single 0 (fun p _ hp => by
        rw [show pointMatrix (V j).c g p 0 = 0 from hg j hj p hp, mul_zero])
      fun h => absurd (Finset.mem_univ 0) h] at h
    exact .of_mul_eq_one_right _ h.symm
  obtain ⟨m, v, hm, hv, rfl⟩ := exists_levi_mul_unipotent _ l hq
  have hu' (j : b.support) (hj : j ∈ J) (p) : pointMatrix (V j).c u p 0 = if p = 0 then 1 else 0 :=
    (MainEquivalence.pointHom_of_attractor (V j).isComatrix (V j).torus_c (ν := l)).2 hu (by
      cases p using Fin.cases with
      | zero => exact le_rfl
      | succ p => exact ((V j).lt_weight_succ hb j.2 (hJ j hj) p).le)
  have hv' (j : b.support) (hj : j ∈ J) (p) :
      pointMatrix (V j).c v p 0 = if p = 0 then 1 else 0 := by
    split_ifs with hp
    · subst hp
      exact ((MainEquivalence.pointHom_of_attractor (V j).isComatrix (V j).torus_c (ν := -l)).2
        (by rwa [neg_neg]) le_rfl).trans (if_pos rfl)
    · have h1 : pointMatrix (V j).c (v * u) p 0 = pointMatrix (V j).c v p 0 := by
        rw [pointMatrix_mul (V j).isComatrix, Matrix.mul_apply, Finset.sum_eq_single 0
          (fun q _ hq => by rw [hu' j hj, if_neg hq, mul_zero])
          fun h => absurd (Finset.mem_univ 0) h, hu' j hj, if_pos rfl, mul_one]
      rw [← h1, show v * u = m⁻¹ * (m * v * u) by group, pointMatrix_mul (V j).isComatrix,
        Matrix.mul_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases eq_or_ne q 0 with rfl | hq
      · obtain ⟨p, rfl⟩ := Fin.exists_succ_eq.2 hp
        refine mul_eq_zero_of_left ((MainEquivalence.pointHom_of_attractor (V j).isComatrix
          (V j).torus_c (ν := -l)).1 (fun a ha => WeightRep.forall_pointHom_inv hm a
            (attractorIdeal_neg_le_fixedIdeal _ l ha)) ?_) _
        exact neg_lt_neg ((V j).lt_weight_succ hb j.2 (hJ j hj) p)
      · exact mul_eq_zero_of_right _ (hg j hj q hq)
  obtain ⟨v, rfl⟩ := exists_subgroupPoints_eq (unipotentIdeal (innerAction D.torus) l) hv
  obtain rfl : v = 1 := by
    refine Units.ext (WithConv.ext
      (AlgHom.ext_of_adjoin_eq_top (adjoin_column_eq_top R V hJ hJ') ?_))
    rintro _ ⟨j, hj, p, rfl⟩
    exact (hv' j hj p).trans
      (congrFun₂ (pointMatrix_one (R := A) (V j).isComatrix) p 0).symm
  obtain ⟨m, rfl⟩ := exists_subgroupPoints_eq (attractorIdeal (innerAction D.torus) (-l))
    fun a ha => hm a (attractorIdeal_neg_le_fixedIdeal _ l ha)
  obtain ⟨u, rfl⟩ := exists_subgroupPoints_eq (attractorIdeal (innerAction D.torus) (-l))
    fun a ha => hu a (attractorIdeal_le_unipotentIdeal _ _ ha)
  rw [map_one, mul_one, ← map_mul]
  exact subgroupPoints_vanish _ _ ha

end HopfAlgebra.CellDatum

end
