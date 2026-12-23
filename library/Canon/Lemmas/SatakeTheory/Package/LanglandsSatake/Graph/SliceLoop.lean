import Canon.Lemmas.LanglandsSatake.Graph.LocalProduct
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.WindowRows
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Slices at loops

Let the rows of `X` be the classes of `y tⁱ e_c`, `i` in the window of radius `M`, and let those
of `Y` span the classes of `y tᴹ Λ₀`. Then the rows of `[1 C X; 0 Y]`, `C` the matrix of the jet of
an arc `η`, span the graph of `y η`: on the loops of a chart a slice is the torsor of the jets.

## Main results

* `LanglandsSatake.graphWindow_mul_arc_eq_span`: the graph.
* `LanglandsSatake.SliceData.point_eq_graphPoint`: the value of a slice.
-/

noncomputable section

universe u

open Matrix LaurentSeries LanglandsStatement CategoryTheory

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra Spec)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {M N : ℕ}

/-- The jet matrix of an arc reads the window of the translates of the unit vectors. -/
theorem truncate_matrix_arc_mulVec_single (η : ArcGroup k H k) (j : Fin ρ.count)
    (p q : ρ.Slots j M) :
    truncate M (ρ.matrix (ArcGroup.toLoopGroup k H k η) j *ᵥ
        Pi.single p.down.1 (HahnSeries.single ((p.down.2.1 : ℤ) - M) (1 : k))) q.down =
      ((ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M))) p q := by
  obtain ⟨⟨c, s⟩⟩ := p
  obtain ⟨⟨a, s'⟩⟩ := q
  change ((ρ.matrix (ArcGroup.toLoopGroup k H k η) j *ᵥ _) a).coeff ((s'.1 : ℤ) - M) = _
  rw [Matrix.mulVec_single]
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.col_apply,
    Matrix.map_apply, MatrixRealisation.jetMatrix, Matrix.of_apply]
  rw [show (s'.1 : ℤ) - M = ((s'.1 : ℤ) - s.1) + ((s.1 : ℤ) - M) by ring,
    HahnSeries.coeff_mul_single_add, mul_one, ρ.matrix_arc]
  split_ifs with h
  · rw [ArcGroup.jetPoint_coordinate η (by omega),
      show (s'.1 : ℤ) - s.1 = ((s'.1 - s.1 : ℕ) : ℤ) by have : s.1 ≤ s'.1 := h; omega]
    exact HahnSeries.ofPowerSeries_apply_coeff _ _
  · rw [map_zero]
    change (HahnSeries.ofPowerSeries ℤ k _).coeff _ = 0
    rw [PowerSeries.coeff_coe, if_pos (by have : ¬ s.1 ≤ s'.1 := h; omega)]

/-- **The graph of the translate by an arc.** -/
theorem graphWindow_mul_arc_eq_span {y : LoopGroup k H k} (η : ArcGroup k H k) (j : Fin ρ.count)
    {r : ℕ}
    (X : Matrix (ρ.Slots j M) (ρ.Slots j (M + N)) k)
    (Y : Matrix (Fin r) (ρ.Slots j (M + N)) k)
    (hX : ∀ p, X p = translateClass ρ y j (M + N)
      (Pi.single p.down.1 (HahnSeries.single ((p.down.2.1 : ℤ) - M) 1)))
    (hY : Submodule.span k (Set.range Y.row) = upperImage ρ y j M (M + N)) :
    graphWindow ρ M (M + N) (y * ArcGroup.toLoopGroup k H k η) j = Submodule.span k
      (Set.range (Matrix.fromBlocks 1 ((ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M)) * X)
        (0 : Matrix (Fin r) (ρ.Slots j M) k) Y).row) := by
  classical
  set z := y * ArcGroup.toLoopGroup k H k η
  set C := (ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M))
  set A := ρ.matrix (ArcGroup.toLoopGroup k H k η) j
  set A' := ρ.matrix (ArcGroup.toLoopGroup k H k η⁻¹) j
  set S := Submodule.span k (Set.range (Matrix.fromBlocks 1 (C * X)
    (0 : Matrix (Fin r) (ρ.Slots j M) k) Y).row)
  have hA : ∀ (η : ArcGroup k H k) a c,
      ρ.matrix (ArcGroup.toLoopGroup k H k η) j a c ∈ degreeGE (-(0 : ℕ) : ℤ) :=
          fun η a c m hm => by
    rw [ρ.matrix_arc]
    change (HahnSeries.ofPowerSeries ℤ k _).coeff m = 0
    rw [PowerSeries.coeff_coe, if_pos (by simpa using hm)]
  have hAu : ∀ {u : Fin (ρ.size j) → LaurentSeries k} {q : ℤ}, u ∈ bound q →
      A *ᵥ u ∈ bound q ∧ A' *ᵥ u ∈ bound q := fun hu =>
    ⟨LaurentSeries.mulVec_mem_bound (hA η) (by simp) hu,
      LaurentSeries.mulVec_mem_bound (hA η⁻¹) (by simp) hu⟩
  have hgraph : ∀ P, graphMap ρ M (M + N) z j P = Sum.elim
      (fun p => truncate M P p.down) (translateClass ρ y j (M + N) (A *ᵥ P)) := fun P => by
    funext p
    rcases p with p | p
    · exact (Sum.elim_inl (fun p : ρ.Slots j M => truncate M P p.down) _ p).symm
    · change (LaurentSeries.mulVecLinear (ρ.matrix z j) P p.down.1).coeff _ = _
      rw [ρ.matrix_mul, mulVecLinear_apply, ← Matrix.mulVec_mulVec]
      rfl
  -- the pairs with zero first entry
  have hup : ∀ w, w ∈ upperImage ρ y j M (M + N) → Sum.elim (0 : ρ.Slots j M → k) w ∈ S :=
      fun w hw => by
    rw [← hY] at hw
    let e : (ρ.Slots j (M + N) → k) →ₗ[k] (ρ.Slots j M ⊕ ρ.Slots j (M + N) → k) :=
      { toFun := fun w => Sum.elim (0 : ρ.Slots j M → k) w
        map_add' := fun v w => funext fun p => by rcases p with p | p <;> simp
        map_smul' := fun c v => funext fun p => by rcases p with p | p <;> simp }
    refine (Submodule.span_le.2 ?_ : Submodule.span k (Set.range Y.row) ≤ S.comap e) hw
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_comap (f := e).2 (Submodule.subset_span ⟨.inr i, ?_⟩)
    funext p
    rcases p with p | p <;> rfl
  -- the row of a slot
  let e : ρ.Slots j M → Fin (ρ.size j) → LaurentSeries k :=
    fun p => Pi.single p.down.1 (HahnSeries.single ((p.down.2.1 : ℤ) - M) 1)
  have he : ∀ p, e p ∈ bound (-M : ℤ) := fun p a => by
    rcases eq_or_ne a p.down.1 with rfl | h
    · simp only [e, Pi.single_eq_same]
      exact degreeGE_anti (n := (p.down.2.1 : ℤ) - M) (by omega) (single_mem_degreeGE _ _)
    · simp only [e, Pi.single_eq_of_ne h]
      exact zero_mem _
  have hrow : ∀ p, graphMap ρ M (M + N) z j (e p) - (Matrix.fromBlocks 1 (C * X)
      (0 : Matrix (Fin r) (ρ.Slots j M) k) Y).row (.inl p) =
        Sum.elim (0 : ρ.Slots j M → k)
            (translateClass ρ y j (M + N) (A *ᵥ e p - windowVec M (truncate M (A *ᵥ e p))))
      := fun p => by
    rw [hgraph, map_sub]
    funext q
    rcases q with q | q
    · simp only [Pi.sub_apply, Sum.elim_inl, Matrix.row, Matrix.fromBlocks_apply₁₁, Pi.zero_apply]
      rw [sub_eq_zero, Matrix.one_apply]
      change ((e p) q.down.1).coeff ((q.down.2.1 : ℤ) - M) = _
      simp only [e]
      rcases eq_or_ne q.down.1 p.down.1 with h | h
      · rw [h, Pi.single_eq_same, HahnSeries.coeff_single]
        convert if_congr ⟨fun h' => ULift.ext _ _ (Prod.ext h.symm (Fin.ext (by omega))),
          fun h' => by rw [h']⟩ rfl rfl using 2
        refine ⟨fun h' => by omega, fun h' => ?_⟩
        rw [h']
      · rw [Pi.single_eq_of_ne h, HahnSeries.coeff_zero, if_neg]
        rintro rfl
        exact h rfl
    · simp only [Pi.sub_apply, Sum.elim_inr, Matrix.row, Matrix.fromBlocks_apply₁₂]
      congr 1
      rw [windowVec_eq_sum, map_sum, Finset.sum_apply, Matrix.mul_apply,
        ← Equiv.ulift.symm.sum_comp]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hX]
      exact congrArg (· * _) (truncate_matrix_arc_mulVec_single ρ η j p ⟨w⟩).symm
  have hrem : ∀ P ∈ bound (-M : ℤ), translateClass ρ y j (M + N)
      (A *ᵥ P - windowVec M (truncate M (A *ᵥ P))) ∈ upperImage ρ y j M (M + N) := fun P hP =>
    Submodule.mem_map_of_mem (sub_windowVec_truncate_mem (hAu hP).1)
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨P, hP, rfl⟩
    rw [← sub_add_cancel P (windowVec M (truncate M P)), map_add, windowVec_eq_sum, map_sum]
    refine add_mem ?_ (sum_mem fun q _ => ?_)
    · have hu := sub_windowVec_truncate_mem hP
      rw [windowVec_eq_sum] at hu
      rw [hgraph]
      convert hup _ (Submodule.mem_map_of_mem (p := bound (M : ℤ)) (hAu hu).1) using 2
      funext p
      exact hu p.down.1 ((p.down.2.1 : ℤ) - M) (by have := p.down.2.2; omega)
    · rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [← sub_add_cancel (graphMap ρ M (M + N) z j _)
        ((Matrix.fromBlocks 1 (C * X) (0 : Matrix (Fin r) (ρ.Slots j M) k) Y).row (.inl ⟨q⟩))]
      refine add_mem ?_ (Submodule.subset_span ⟨_, rfl⟩)
      rw [hrow ⟨q⟩]
      exact hup _ (hrem _ (he ⟨q⟩))
  · have hdown : ∀ w, w ∈ upperImage ρ y j M (M + N) →
        Sum.elim (0 : ρ.Slots j M → k) w ∈ graphWindow ρ M (M + N) z j := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨A' *ᵥ u, bound_anti (m := (-M : ℤ)) (m' := (M : ℤ)) (by omega) (hAu hu).2, ?_⟩
      have h1 : A * A' = 1 := by
        rw [← ρ.matrix_mul, ← map_mul, mul_inv_cancel, map_one]
        exact HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
      rw [hgraph, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      congr 1
      exact funext fun p => (hAu hu).2 p.down.1 _ (by have := p.down.2.2; omega)
    rintro _ ⟨(p | i), rfl⟩
    · rw [← sub_sub_cancel (graphMap ρ M (M + N) z j (e p))
        ((Matrix.fromBlocks 1 (C * X) (0 : Matrix (Fin r) (ρ.Slots j M) k) Y).row (.inl p)), hrow p]
      exact sub_mem ⟨_, he p, rfl⟩ (hdown _ (hrem _ (he p)))
    · rw [show (Matrix.fromBlocks 1 (C * X) (0 : Matrix (Fin r) (ρ.Slots j M) k) Y).row (.inr i) =
          Sum.elim (0 : ρ.Slots j M → k) (Y.row i) from funext fun p => by
        rcases p with p | p <;> rfl]
      exact hdown (Y.row i) (hY ▸ Submodule.subset_span ⟨i, rfl⟩)

namespace SliceData

open _root_.LanglandsSatake.SliceData

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra k S]
  (D : SliceData ρ M (M + N) R) (C : ∀ j, Matrix (ρ.Slots j M) (ρ.Slots j M) S)
  (hC : ∀ j, IsUnit (C j).det) (ψ : S →ₐ[k] k) {y : LoopGroup k H k} (η : ArcGroup k H k)

/-- **The value of a slice at a loop and a jet is a graph.** -/
theorem point_eq_graphPoint (hz : ρ.IsBounded N (y * ArcGroup.toLoopGroup k H k η))
    (hX : ∀ j p, (fun q => ψ (algebraMap R S (D.image j p q))) = translateClass ρ y j (M + N)
      (Pi.single p.down.1 (HahnSeries.single ((p.down.2.1 : ℤ) - M) 1)))
    (hY : ∀ j, Submodule.span k (Set.range ((D.upper j).map (ψ ∘ algebraMap R S)).row) =
      upperImage ρ y j M (M + N))
    (hCη : ∀ j, (C j).map ψ = (ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M))) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ D.point C hC =
      (graphPoint ρ M N (y * ArcGroup.toLoopGroup k H k η) hz).left := by
  classical
  have h1 : ∀ j, IsUnit (((D.rows C j).map ψ).submatrix id (D.firstColumns j)).det := fun j => by
    rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact (D.isUnit_det_firstMinor C j).map ψ
  have h2 : ∀ j, IsUnit (((D.rows C j).map ψ).submatrix id (Sum.inr ∘ D.secondColumns j)).det :=
    fun j => by
      rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
      exact (D.isUnit_det_secondMinor C hC j).map ψ
  refine (map_graphMatrixPoint ρ M (M + N) (D.rows C) _ _ D.inl_mem_range_firstColumns
    (D.isUnit_det_firstMinor C) (D.isUnit_det_secondMinor C hC) ψ h1 h2).trans ?_
  refine graphAmbient_left_hom_ext ρ M (M + N) ?_ fun j => ?_
  · rw [graphMatrixPoint_hom]
    exact (Over.w (graphPoint ρ M N _ hz)).symm
  rw [graphMatrixPoint_factor]
  refine Eq.trans ?_ (congrArg Over.Hom.left (graphPoint_factor ρ _ hz j)).symm
  have hspan : Submodule.span k (Set.range ((D.rows C j).map ψ).row) =
      graphWindow ρ M (M + N) (y * ArcGroup.toLoopGroup k H k η) j := by
    rw [graphWindow_mul_arc_eq_span ρ η j ((D.image j).map (ψ ∘ algebraMap R S))
      ((D.upper j).map (ψ ∘ algebraMap R S)) (hX j) (hY j)]
    have e : ((D.rows C j).map ψ) = (Matrix.fromBlocks 1
        ((ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M)) *
          (D.image j).map (ψ ∘ algebraMap R S)) 0
        ((D.upper j).map (ψ ∘ algebraMap R S))).submatrix (D.rowEquiv j) id := by
      rw [rows, blocks, ← Matrix.submatrix_map, Matrix.fromBlocks_map, ← hCη j, Matrix.map_mul,
        Matrix.map_one _ (map_zero ψ) (map_one ψ), Matrix.map_zero _ (map_zero ψ), Matrix.map_map,
        Matrix.map_map]
    rw [e]
    exact congrArg _ ((D.rowEquiv j).surjective.range_comp fun i q => Matrix.fromBlocks 1
        ((ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M)) *
          (D.image j).map (ψ ∘ algebraMap R S)) 0 ((D.upper j).map (ψ ∘ algebraMap R S)) i q)
  have hli := Matrix.linearIndependent_rows_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (h1 j))
  refine (subspacePoint_left_eq _ _ (d := D.dim j) ?_ _ _ (h1 j) hspan).symm
  rw [← hspan, finrank_span_eq_card, Fintype.card_fin]
  exact LinearIndependent.of_comp (LinearMap.funLeft k k (D.firstColumns j)) hli

end SliceData

end SatakePackage.LanglandsSatake

end
