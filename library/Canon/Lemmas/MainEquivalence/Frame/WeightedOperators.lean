import Canon.Lemmas.MainEquivalence.Frame.WeightedKoszul
import Canon.Lemmas.MainEquivalence.Koszul.SymbolCalculus

/-!
# Symbols of derivations and of weighted coordinates

For the filtration by sums of orders and weights the derivations of a frame and the operators of
weighted coordinates have symbols, which act on the graded module of a good filtration.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A}
  {M : Type*} [AddCommGroup M] [Module D M] {G : Φ.Filtration M} {π : Set ℤ → M →+ M}

namespace IsWeightProjection

variable (h : W.IsWeightProjection G π)
include h

theorem op_smul_mem {m : ℤ} {i : Fin n} {v : M}
    (hv : v ∈ degreeLE G π (m + (W.weight i - 1))) : Φ.op i • v ∈ degreeLE G π m := by
  rw [mem_degreeLE] at hv ⊢
  intro p
  have h2 : {j | j - W.weight i ∈ Set.Ioi (m - p : ℤ)} = Set.Ioi (m - p + W.weight i) := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    omega
  rw [h.op, h2]
  rcases p with _ | p
  · have h3 := hv 0
    rw [G.level_zero, AddSubgroup.mem_bot] at h3 ⊢
    have h4 : Set.Ioi (m - (0 : ℕ) + W.weight i) = Set.Ioi (m - (0 : ℕ) + W.weight i) ∩
        Set.Ioi (m + (W.weight i - 1) - (0 : ℕ)) :=
      (Set.inter_eq_left.2 (Set.Ioi_subset_Ioi (by omega))).symm
    rw [h4, ← h.inter, h3, map_zero, smul_zero]
  · have h3 := hv p
    refine G.op_smul_mem i ?_
    rwa [show m - (p + 1 : ℕ) + W.weight i = m + (W.weight i - 1) - p by push_cast; omega]

variable {σ : ℤ → M → G.Gr}
  (hσ : ∀ m, ∀ v ∈ degreeLE G π m, ∀ p : ℕ,
    ∃ hv : π {m - p} v ∈ G.level (p + 1), G.part p (σ m v) = G.cls p ⟨_, hv⟩)
include hσ

theorem symbol_op_smul {m : ℤ} {i : Fin n} {v : M}
    (hv : v ∈ degreeLE G π (m + (W.weight i - 1))) :
    σ m (Φ.op i • v) = (X i : MvPolynomial (Fin n) R) • σ (m + (W.weight i - 1)) v := by
  refine G.part_ext fun p => ?_
  obtain ⟨h1, h2⟩ := hσ m _ (h.op_smul_mem hv) p
  rw [h2]
  rcases p with _ | p
  · rw [G.part_X_smul_zero, G.cls_eq_zero_iff]
    change π _ (Φ.op i • v) ∈ _
    have h6 : {j | j - W.weight i ∈ ({m - (0 : ℕ)} : Set ℤ)} =
        {m + W.weight i} ∩ Set.Ioi (m + (W.weight i - 1) - (0 : ℕ)) := by
      ext j
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Ioi]
      omega
    have h7 := mem_degreeLE.1 hv 0
    rw [G.level_zero, AddSubgroup.mem_bot] at h7
    rw [h.op, h6, ← h.inter, h7, map_zero, smul_zero]
    exact zero_mem _
  · obtain ⟨h6, h7⟩ := hσ _ v hv p
    rw [G.part_X_smul_succ, h7, G.X_smul_cls]
    refine G.cls_congr rfl ((h.op _ _ _).trans (congrArg (Φ.op i • π · v) ?_))
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    push_cast
    omega

end IsWeightProjection

variable [Module A M] [IsScalarTower A D M] [Algebra ℚ A] [Module ℚ M] [IsNoetherianRing R]
  [Module.Finite D M]

/-- **Symbols for derivations and for weighted coordinates.** In low degrees the cocycles of the
operators of the coordinates are coboundaries. -/
theorem exists_isGraded (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) :
    ∃ G : Φ.Filtration M, G.IsGood ∧
      ∀ [Module A G.Gr] [IsScalarTower A (MvPolynomial (Fin n) R) G.Gr],
        ∃ (F : ℤ → Submodule A M) (p : ℤ → Module.End A G.Gr) (σ : ∀ m, F m →ₗ[A] G.Gr),
          Koszul.IsGraded F p σ ∧
          (∀ i, Koszul.IsSymbolOf F p σ (W.drop i) (W.toEnd M i)
            (Algebra.lsmul A A G.Gr (W.symbol i))) ∧
          (∀ i, Koszul.IsSymbolOf F p σ (W.weight i - 1) (Algebra.lsmul A A M (Φ.op i))
            (Algebra.lsmul A A G.Gr (X i : MvPolynomial (Fin n) R))) ∧
          Koszul.IsLowAcyclic F (fun i => W.drop i) (W.toEnd M) := by
  obtain ⟨G, π, hG, h⟩ := W.exists_isWeightProjection hE
  obtain ⟨σ, hσ⟩ := h.exists_symbolMap
  obtain ⟨q, hq⟩ := h.exists_lower_mem_range hG
  refine ⟨G, hG, fun {_ _} => ?_⟩
  let F (m : ℤ) : Submodule A M :=
    { toAddSubmonoid := (degreeLE G π m).toAddSubmonoid
      smul_mem' := fun a v hv => by
        rw [← algebraMap_smul D a v]
        exact h.algebraMap_smul_mem a hv }
  let p (m : ℤ) : Module.End A G.Gr :=
    { toFun := h.gr {m}
      map_add' := map_add _
      map_smul' := fun a y => by
        rw [← algebraMap_smul (MvPolynomial (Fin n) R) a y]
        exact (h.gr_algebraMap a _ y).trans (algebraMap_smul (MvPolynomial (Fin n) R) a _) }
  let τ (m : ℤ) : F m →ₗ[A] G.Gr :=
    { toFun := fun v => σ m v
      map_add' := fun v w => IsWeightProjection.symbol_add hσ v.2 w.2
      map_smul' := fun a v => by
        refine (congrArg (σ m) (algebraMap_smul D a (v : M)).symm).trans ?_
        exact (h.symbol_algebraMap_smul hσ a v.2).trans
          (algebraMap_smul (MvPolynomial (Fin n) R) a _) }
  have hS := h.isSymbol hσ
  refine ⟨F, p, τ, ⟨hS.monotone, hS.exists_mem, fun i j y => ?_, fun y => ?_, fun m => ?_,
    fun m v => hS.symbol_eq_zero_iff v.2⟩, fun i => ⟨fun m v hv => hS.apply_mem hv, fun m y => ?_,
      fun m v => hS.symbol_apply v.2⟩, fun i => ⟨fun m v hv => h.op_smul_mem hv, fun m y => ?_,
        fun m v => h.symbol_op_smul hσ v.2⟩, q, fun m hm a ha h0 => ?_⟩
  · refine (h.gr_inter {i} {j} y).trans ?_
    split_ifs with hij
    · rw [hij, Set.inter_self]
      rfl
    · rw [Set.singleton_inter_eq_empty.2 (by simpa using hij), h.gr_empty]
  · obtain ⟨b, hb⟩ := h.exists_gr_eq y
    refine ⟨Finset.Icc (-b) b, (h.gr_finset _ y).symm.trans (hb _ ?_)⟩
    rw [Finset.coe_Icc]
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨σ m v, h.mem_piece.1 (h.symbol_mem_piece hσ v.2)⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨v, hv, hvy⟩ := h.exists_symbol_eq hσ m y
      exact ⟨⟨v, hv⟩, hvy⟩
  · refine (h.gr_symbol i {m} y).trans (congrArg (W.symbol i • h.gr · y) ?_)
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  · refine (h.gr_X i {m} y).trans (congrArg ((X i : MvPolynomial (Fin n) R) • h.gr · y) ?_)
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  · obtain ⟨c, hc, hca⟩ := h.exists_deriv_eq_of_shift (hq m hm) a (Koszul.mem_level.1 ha) h0
    exact ⟨c, Koszul.mem_level.2 hc, hca⟩

end DifferentialFrame.WeightedCoordinates

end
