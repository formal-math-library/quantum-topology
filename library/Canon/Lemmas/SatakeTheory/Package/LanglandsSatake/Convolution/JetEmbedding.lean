import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.LanglandsSatake.Graph.JetSlice
import Canon.Lemmas.LanglandsSatake.Graph.SliceClosed
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.InclusionGraph
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.RightAction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SectionMatrices

/-!
# The graphs of the jets between two windows

The graphs of arcs on the windows of levels `a`, `a + N` are the slice of the unit loop: the slots
of the inclusion of windows composed with the jets of order `2a`. They form a closed subvariety
of the graph ambient, isomorphic to the jets.

## Main definitions

* `LanglandsSatake.jetEmbedding`: the closed immersion of the jets.

## Main results

* `LanglandsSatake.arcJetPoint_jetEmbedding`: at an arc it is the graph of the arc.
* `LanglandsSatake.isClosedImmersion_jetEmbedding`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

open LaurentSeries (bound)

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a N : ℕ)

/-- The slots of the inclusion of windows, the rows of the image of zero last. -/
theorem slotInsertion_injective (j : Fin ρ.count) :
    Function.Injective (slotInsertion ρ j a N) := by
  rintro (x | ⟨p, l⟩) (y | ⟨q, m⟩) h <;>
    simp only [slotInsertion, Sum.elim_inl, Sum.elim_inr, ULift.up_inj, Prod.mk.injEq,
      Fin.mk.injEq] at h
  · exact congrArg Sum.inl (ULift.down_injective (Prod.ext h.1 (Fin.ext (by omega))))
  · exact absurd h.2 (by omega)
  · exact absurd h.2 (by omega)
  · have h2 : 2 * a + N + (l : ℕ) = 2 * a + N + m := h.2
    exact congrArg Sum.inr (Prod.ext h.1 (Fin.ext (show (l : ℕ) = m by omega)))

/-- The slice of the unit loop between the windows of levels `a` and `a + N`. -/
def unitSlice : SliceData ρ a (a + N) k where
  rank j := ρ.size j * N
  image j := (1 : Matrix (ρ.Slots j (a + N)) (ρ.Slots j (a + N)) k).submatrix
      (slotInsertion ρ j a N ∘ Sum.inl) id
  upper j := (1 : Matrix (ρ.Slots j (a + N)) (ρ.Slots j (a + N)) k).submatrix
    (slotInsertion ρ j a N ∘ Sum.inr ∘ finProdFinEquiv.symm) id
  upperColumns j := slotInsertion ρ j a N ∘ Sum.inr ∘ finProdFinEquiv.symm
  upperColumns_injective j := (slotInsertion_injective ρ a N j).comp
    (Sum.inr_injective.comp finProdFinEquiv.symm.injective)
  isUnit_upper j := by
    rw [Matrix.submatrix_submatrix]
    simp only [Function.comp_id, Function.id_comp]
    rw [Matrix.submatrix_one _ ((slotInsertion_injective ρ a N j).comp
      (Sum.inr_injective.comp finProdFinEquiv.symm.injective)), Matrix.det_one]
    exact isUnit_one
  columns j := slotInsertion ρ j a N ∘ Sum.map id finProdFinEquiv.symm
  columns_injective j := (slotInsertion_injective ρ a N j).comp
    (Sum.map_injective.2 ⟨Function.injective_id, finProdFinEquiv.symm.injective⟩)
  isUnit_columns j := by
    have e : Matrix.fromRows
        ((1 : Matrix (ρ.Slots j (a + N)) (ρ.Slots j (a + N)) k).submatrix
            (slotInsertion ρ j a N ∘ Sum.inl) id)
        ((1 : Matrix (ρ.Slots j (a + N)) (ρ.Slots j (a + N)) k).submatrix
          (slotInsertion ρ j a N ∘ Sum.inr ∘ finProdFinEquiv.symm) id) =
        (1 : Matrix (ρ.Slots j (a + N)) (ρ.Slots j (a + N)) k).submatrix
          (slotInsertion ρ j a N ∘ Sum.map id finProdFinEquiv.symm) id := by
      ext (x | x) y <;> rfl
    rw [e, Matrix.submatrix_submatrix]
    simp only [Function.comp_id, Function.id_comp]
    rw [Matrix.submatrix_one _ ((slotInsertion_injective ρ a N j).comp
      (Sum.map_injective.2 ⟨Function.injective_id, finProdFinEquiv.symm.injective⟩)),
      Matrix.det_one]
    exact isUnit_one

/-- **The graphs of the jets of order `2a`** on the windows of levels `a` and `a + N`. -/
def jetEmbedding : affineJetScheme k H (2 * a) ⟶ graphAmbient ρ a (a + N) :=
  Over.homMk ((unitSlice ρ a N).point (fun j => ρ.jetMatrix j a) (isUnit_det_jetMatrix ρ a))
    (SliceData.point_hom _ _ _)

/-- **The graphs of the jets are a closed subvariety.** -/
theorem isClosedImmersion_jetEmbedding : IsClosedImmersion (jetEmbedding ρ a N).left := by
  set D := unitSlice ρ a N
  let C := fun j => ρ.jetMatrix j a
  have hC : ∀ j, IsUnit (C j).det := fun j => isUnit_det_jetMatrix ρ a j
  have hgen : Algebra.adjoin k (⋃ j, Set.range
      (fun p : ρ.Slots j a × ρ.Slots j a => C j p.1 p.2) ∪ {Ring.inverse (C j).det}) = ⊤ :=
    jetEntries_eq_top ρ a
  let q : graphAmbient ρ a (a + N) ⟶ baseOver k k :=
    Over.homMk (graphAmbient ρ a (a + N)).hom (by simp)
  have hu : 𝟙 (baseOver k k).left ≫ (baseOver k k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := Category.id_comp _
  have hpq : D.point C hC ≫ q.left = Spec.map (CommRingCat.ofHom
      (algebraMap k (JetAlgebra k H (2 * a)))) ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact D.point_hom C hC
  have hκ := D.isClosedImmersion_point_preimage C hC hgen q (𝟙 _) hu hpq
  change IsClosedImmersion (D.point C hC)
  rw [← IsOpenImmersion.lift_fac
    (q.left ⁻¹ᵁ (𝟙 (baseOver k k).left : _ ⟶ _).opensRange).ι
    (D.point C hC) (D.range_point_subset_preimage C hC q (𝟙 _) hpq)]
  have : IsIso (q.left ⁻¹ᵁ (𝟙 (baseOver k k).left : _ ⟶ _).opensRange).ι := by
    rw [Scheme.Hom.opensRange_of_isIso, Scheme.Hom.preimage_top, ← Scheme.topIso_hom]
    infer_instance
  exact @IsClosedImmersion.comp _ _ _ _ _ hκ inferInstance

variable {ρ} in
/-- The class of a unit vector at the unit loop. -/
theorem translateClass_one_single (j : Fin ρ.count) (b : ℕ) (c : Fin (ρ.size j)) (i : ℤ)
    (q : ρ.Slots j b) :
    translateClass ρ (1 : LoopGroup k H k) j b (Pi.single c (HahnSeries.single i 1)) q =
      if q.down.1 = c ∧ (q.down.2.1 : ℤ) = i + b then 1 else 0 := by
  classical
  rw [translateClass_single, show ρ.matrix (1 : LoopGroup k H k) j = 1 from
    HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j), Matrix.one_apply]
  by_cases h : q.down.1 = c
  · rw [if_pos h, HahnSeries.coeff_one]
    simp only [h, true_and]
    split_ifs <;> first | rfl | omega
  · simp [h]

variable {ρ} in
/-- The classes of `tᵃ Λ₀` are spanned by the last slots. -/
theorem upperImage_one (j : Fin ρ.count) :
    upperImage ρ (1 : LoopGroup k H k) j a (a + N) = Submodule.span k (Set.range
      ((1 : Matrix (ρ.Slots j (a + N)) (ρ.Slots j (a + N)) k).submatrix
        (slotInsertion ρ j a N ∘ Sum.inr ∘ finProdFinEquiv.symm) id).row) := by
  classical
  have hone : ρ.matrix (1 : LoopGroup k H k) j = 1 :=
    HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
  have hrow : ∀ p : Fin (ρ.size j) × Fin N, translateClass ρ (1 : LoopGroup k H k) j (a + N)
      (Pi.single p.1 (HahnSeries.single ((a + p.2 : ℕ) : ℤ) 1)) =
      (1 : Matrix (ρ.Slots j (a + N)) (ρ.Slots j (a + N)) k) (slotInsertion ρ j a N (Sum.inr p)) :=
          fun p => by
    funext q
    rw [translateClass_one_single, Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    rw [slotInsertion, Sum.elim_inr, ULift.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff,
      Fin.ext_iff]
    dsimp only
    omega
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, hv, rfl⟩
    have hval : ∀ q : ρ.Slots j (a + N), translateClass ρ (1 : LoopGroup k H k) j (a + N) v q =
        (v q.down.1).coeff ((q.down.2.1 : ℤ) - (a + N : ℕ)) := fun q => by
      rw [translateClass, LinearMap.comp_apply, windowClass_apply, hone]
      simp [LaurentSeries.mulVecLinear_apply]
    rw [pi_eq_sum_univ (translateClass ρ (1 : LoopGroup k H k) j (a + N) v)]
    refine Submodule.sum_mem _ fun q _ => ?_
    by_cases hq : 2 * a + N ≤ q.down.2.1
    · refine Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨finProdFinEquiv (q.down.1, ⟨q.down.2.1 - (2 * a + N), by omega⟩), ?_⟩)
      funext r
      simp only [Matrix.row, Matrix.submatrix_apply, Function.comp_apply, id,
        Equiv.symm_apply_apply, slotInsertion, Sum.elim_inr, Matrix.one_apply]
      refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
      · rw [← e]
        exact ULift.down_injective (Prod.ext rfl (Fin.ext (by simp; omega)))
      · rw [← e]
        exact ULift.down_injective (Prod.ext rfl (Fin.ext (by simp; omega)))
    · rw [hval, hv q.down.1 _ (by omega), zero_smul]
      exact zero_mem _
  · rintro _ ⟨x, rfl⟩
    change (1 : Matrix (ρ.Slots j (a + N)) (ρ.Slots j (a + N)) k)
      (slotInsertion ρ j a N (Sum.inr (finProdFinEquiv.symm x))) ∈ _
    rw [← hrow]
    exact translateClass_mem_upperImage _ _ (by omega)

/-- **At an arc the embedding is the graph of the arc.** -/
theorem arcJetPoint_jetEmbedding (η : ArcGroup k H k)
    (hη : ρ.IsBounded N (ArcGroup.toLoopGroup k H k η)) :
    arcJetPoint η (2 * a) ≫ jetEmbedding ρ a N =
      graphPoint ρ a N (ArcGroup.toLoopGroup k H k η) hη := by
  classical
  have hone : ∀ j, ρ.matrix (1 : LoopGroup k H k) j = 1 := fun j =>
    HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
  have h := (unitSlice ρ a N).point_eq_graphPoint ρ (fun j => ρ.jetMatrix j a)
    (isUnit_det_jetMatrix ρ a) (ArcGroup.jetPoint η (2 * a)) (y := 1) η
    (hz := (one_mul (ArcGroup.toLoopGroup k H k η)).symm ▸ hη) ?_ ?_ fun j => rfl
  · ext1
    refine h.trans ?_
    simp only [one_mul]
  · intro j p
    funext q
    rw [translateClass_one_single]
    simp only [unitSlice, Matrix.submatrix_apply, id, Function.comp_apply, Matrix.one_apply,
      apply_ite (algebraMap k _), map_one, map_zero, apply_ite (ArcGroup.jetPoint η (2 * a))]
    refine if_congr ?_ rfl rfl
    rw [slotInsertion, Sum.elim_inl, ULift.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff,
      Fin.ext_iff]
    dsimp only
    omega
  · intro j
    rw [upperImage_one a N j]
    refine congrArg (fun M : Matrix _ _ k => Submodule.span k (Set.range M.row)) ?_
    ext x y
    exact (ArcGroup.jetPoint η (2 * a)).commutes _

end SatakePackage.LanglandsSatake

end
