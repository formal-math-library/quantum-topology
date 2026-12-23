/-
The path idempotents of the Hecke algebra, indexed by standard sequences of cells.
-/
import Canon.Lemmas.Hecke.Seminormal.Bridge
import Canon.Lemmas.Hecke.Seminormal.MatUnitTower
import Canon.Lemmas.Hecke.Seminormal.SignSpecht
import Canon.Lemmas.Hecke.Seminormal.SkewSymmetric
import Canon.Lemmas.Published5.MatrixUnit
import Canon.Published5.SeminormalRep

/-!
# Path idempotents of the Hecke algebra

A standard tableau with `m` cells is the sequence of its cells in the order of their numbers
(`YoungDiagram.Std m`). This file writes the path idempotents `Published5.matrixUnit T T` of the
Hecke algebra `H_m(q)` in terms of these sequences and collects their properties, among them the
branching rule for one more strand.

* `Published5.Tableau.cellSeq hμ T`: the sequence of the cells of a standard tableau.
* `Published5.matrixUnit_self_eq`: the path idempotent of a standard tableau is the one of its
  sequence of cells, `HeckeAlgebraB.ContentRep.matUnit`.
* `Published5.pathIdempotent hq U`: the path idempotent of a sequence `U`.
* `Published5.incl_pathIdempotent`: on one more strand it is the sum of the idempotents of the
  sequences that prolong `U`.
-/

namespace Published5

open HeckeAlgebraB HeckeAlgebraB.Seminormal

variable {k : Type*} [Field k] {m : ℕ} {μ : YoungDiagram}

namespace Tableau

/-- The standard tableau with a given standard sequence of cells. -/
noncomputable def ofCellSeq (U : YoungDiagram.Std m) : StandardYoungTableau U.shape :=
  (exists_cellSeq_eq U).choose

/-- The sequence of the cells of the standard tableau of a sequence. -/
theorem cellSeq_ofCellSeq (U : YoungDiagram.Std m) : cellSeq U.card_shape (ofCellSeq U) = U :=
  (exists_cellSeq_eq U).choose_spec

end Tableau

/-- The diagonal matrix unit of a sequence of cells in the seminormal representations. -/
theorem seminormalRep_matUnit_single {t : kˣ} (ht : ContentRep.Admissible t)
    (hq : IsGeneric (t : k)) (U : YoungDiagram.Std m) (hμ : μ.card = m)
    (S : StandardYoungTableau μ) :
    seminormalRep hq hμ (ContentRep.matUnit ht U U) (Finsupp.single S 1) =
      if Tableau.cellSeq hμ S = U then Finsupp.single S 1 else 0 := by
  have hL : ∀ (e : (StandardYoungTableau μ →₀ k) ≃ₗ[k] (Std μ.cells m →₀ k)) f v,
      e.symm.conjAlgEquiv k f v = e.symm (f (e v)) := fun e f v => rfl
  rw [seminormalRep_eq_conj hq hμ (ContentRep.matUnit _ _ _), hL, Finsupp.domLCongr_single]
  split_ifs with h
  · rw [yrep_matUnit_single_of_eq ht hq _ ⟨μ, hμ⟩ _ (congrArg YoungDiagram.Std.box h)]
    simp
  · rw [yrep_matUnit_single_of_ne ht hq _ ⟨μ, hμ⟩ _
      fun h' => h (YoungDiagram.Std.ext fun j => congrFun h' j), map_zero]

variable {q : k} (hq : IsGeneric q)

/-- A path idempotent acts on the space of its shape as the projection onto the line of its
tableau. -/
theorem seminormalRep_matrixUnit_self (hμ : μ.card = m) (T : StandardYoungTableau μ) :
    seminormalRep hq hμ (matrixUnit hq.isUnit hμ T T) = Finsupp.lsingle T ∘ₗ Finsupp.lapply T := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
  have h := seminormalRep_matUnit_single ((isGeneric_iff_admissible t).1 hq) hq
    (Tableau.cellSeq hμ T) hμ S
  rw [matrixUnit_self_eq ((isGeneric_iff_admissible t).1 hq), LinearMap.comp_apply,
    Finsupp.lsingle_apply, h]
  by_cases hS : S = T
  · subst hS
    simp
  · rw [if_neg fun e => hS (Tableau.cellSeq_injective hμ e)]
    simp [hS]

/-- A matrix unit acts by zero on the spaces of the other shapes. -/
theorem seminormalRep_matrixUnit_of_ne (hμ : μ.card = m) (S T : StandardYoungTableau μ)
    {ν : YoungDiagram} (hν : ν.card = m) (h : ν ≠ μ) :
    seminormalRep hq hν (matrixUnit hq.isUnit hμ S T) = 0 := by
  have h1 : seminormalRep hq hν (matrixUnit hq.isUnit hμ S S) = 0 := by
    obtain ⟨t, rfl⟩ := exists_unit_eq hq
    refine Finsupp.lhom_ext' fun U => LinearMap.ext_ring ?_
    have h := seminormalRep_matUnit_single ((isGeneric_iff_admissible t).1 hq) hq
      (Tableau.cellSeq hμ S) hν U
    rw [matrixUnit_self_eq ((isGeneric_iff_admissible t).1 hq), LinearMap.comp_apply,
      Finsupp.lsingle_apply, h, if_neg fun e => ?_]
    · rfl
    · exact ‹ν ≠ μ› ((Tableau.shape_cellSeq hν U).symm.trans
        ((congrArg _ e).trans (Tableau.shape_cellSeq hμ S)))
  rw [← matrixUnit_mul_matrixUnit hq hμ S S T, map_mul, h1, zero_mul]

/-- **A matrix unit acts as a multiple of an elementary matrix** in the seminormal representation
of its shape, and the factor is not zero. -/
theorem exists_seminormalRep_matrixUnit (hμ : μ.card = m) (S T : StandardYoungTableau μ) :
    ∃ c : k, c ≠ 0 ∧ seminormalRep hq hμ (matrixUnit hq.isUnit hμ S T) =
      c • (Finsupp.lsingle S ∘ₗ Finsupp.lapply T) := by
  obtain ⟨f, hf⟩ : ∃ f, f = seminormalRep hq hμ (matrixUnit hq.isUnit hμ S T) := ⟨_, rfl⟩
  have h1 : f = f (Finsupp.single T 1) S • (Finsupp.lsingle S ∘ₗ Finsupp.lapply T) := by
    have h2 : f = (Finsupp.lsingle S ∘ₗ Finsupp.lapply S) ∘ₗ f ∘ₗ
        (Finsupp.lsingle T ∘ₗ Finsupp.lapply T) := by
      have h3 := congrArg (seminormalRep hq hμ) (matrixUnit_mul_matrixUnit hq hμ S S T)
      have h4 := congrArg (seminormalRep hq hμ) (matrixUnit_mul_matrixUnit hq hμ S T T)
      rw [map_mul, seminormalRep_matrixUnit_self, ← hf] at h3 h4
      conv_lhs => rw [← h3]
      conv_lhs => rw [← h4]
      rfl
    refine Finsupp.lhom_ext' fun U => LinearMap.ext_ring ?_
    conv_lhs => rw [h2]
    by_cases hU : U = T
    · subst hU
      simp
    · simp [hU]
  refine ⟨_, fun h0 => ?_, hf.symm.trans h1⟩
  rw [h0, zero_smul] at h1
  have h5 := congrArg (seminormalRep hq hμ) (matrixUnit_mul_matrixUnit hq hμ S T S)
  rw [map_mul, ← hf, h1, zero_mul, seminormalRep_matrixUnit_self] at h5
  have h6 := DFunLike.congr_fun (DFunLike.congr_fun h5 (Finsupp.single S 1)) S
  simp at h6

/-- The path idempotent of a standard sequence `U` of `m` cells in the Hecke algebra `H_m(q)`: the
one of the standard tableau with this sequence of cells. -/
noncomputable def pathIdempotent (U : YoungDiagram.Std m) : HeckeAlgebraB k (q - 1) q m :=
  matrixUnit hq.isUnit U.card_shape (Tableau.ofCellSeq U) (Tableau.ofCellSeq U)

/-- The path idempotent of the sequence of cells of a standard tableau. -/
theorem pathIdempotent_cellSeq (hμ : μ.card = m) (T : StandardYoungTableau μ) :
    pathIdempotent hq (Tableau.cellSeq hμ T) = matrixUnit hq.isUnit hμ T T := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  have ht := (isGeneric_iff_admissible t).1 hq
  rw [pathIdempotent, matrixUnit_self_eq ht, matrixUnit_self_eq ht, Tableau.cellSeq_ofCellSeq]

/-- The path idempotents are the diagonal matrix units of the seminormal form over rings. -/
theorem pathIdempotent_eq_matUnit {t : kˣ} (ht : ContentRep.Admissible t) (hq : IsGeneric (t : k))
    (U : YoungDiagram.Std m) : pathIdempotent hq U = ContentRep.matUnit ht U U := by
  rw [pathIdempotent, matrixUnit_self_eq ht, Tableau.cellSeq_ofCellSeq]

/-- Path idempotents are idempotent. -/
theorem pathIdempotent_mul_self (U : YoungDiagram.Std m) :
    pathIdempotent hq U * pathIdempotent hq U = pathIdempotent hq U :=
  matrixUnit_mul_matrixUnit hq _ _ _ _

/-- Path idempotents are not zero. -/
theorem pathIdempotent_ne_zero (U : YoungDiagram.Std m) : pathIdempotent hq U ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => seminormalRep hq U.card_shape x
    (Finsupp.single (Tableau.ofCellSeq U) 1)) h
  simp [pathIdempotent, seminormalRep_matrixUnit_self] at h1

/-- Different path idempotents are orthogonal. -/
theorem pathIdempotent_mul_of_ne {U V : YoungDiagram.Std m} (h : U ≠ V) :
    pathIdempotent hq U * pathIdempotent hq V = 0 := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  have ht := (isGeneric_iff_admissible t).1 hq
  rw [pathIdempotent_eq_matUnit ht, pathIdempotent_eq_matUnit ht,
    ContentRep.matUnit_mul_matUnit ht rfl rfl, if_neg h]

/-- Path idempotents are minimal. -/
theorem exists_pathIdempotent_mul_mul_eq_smul (U : YoungDiagram.Std m)
    (x : HeckeAlgebraB k (q - 1) q m) :
    ∃ c : k, pathIdempotent hq U * x * pathIdempotent hq U = c • pathIdempotent hq U := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  have ht := (isGeneric_iff_admissible t).1 hq
  refine ⟨ContentRep.seminormalRep ht m x U U, ?_⟩
  rw [pathIdempotent_eq_matUnit ht, ContentRep.matUnit_mul_mul_matUnit ht rfl rfl]

/-- Between path idempotents of different shapes there is nothing. -/
theorem pathIdempotent_mul_mul_of_shape_ne {U V : YoungDiagram.Std m} (h : U.shape ≠ V.shape)
    (x : HeckeAlgebraB k (q - 1) q m) : pathIdempotent hq U * x * pathIdempotent hq V = 0 := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  have ht := (isGeneric_iff_admissible t).1 hq
  rw [pathIdempotent_eq_matUnit ht, pathIdempotent_eq_matUnit ht,
    ContentRep.matUnit_mul_mul_matUnit ht rfl rfl,
    ContentRep.seminormalRep_apply_of_shape_ne ht x _ _ h, zero_smul]

/-- Path idempotents of the same shape are equivalent. -/
theorem exists_mul_eq_pathIdempotent {U V : YoungDiagram.Std m} (h : U.shape = V.shape) :
    ∃ a b : HeckeAlgebraB k (q - 1) q m,
      a * b = pathIdempotent hq U ∧ b * a = pathIdempotent hq V := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  have ht := (isGeneric_iff_admissible t).1 hq
  refine ⟨ContentRep.matUnit ht U V, ContentRep.matUnit ht V U, ?_, ?_⟩
  · rw [pathIdempotent_eq_matUnit ht, ContentRep.matUnit_mul_matUnit ht h h.symm, if_pos rfl]
  · rw [pathIdempotent_eq_matUnit ht, ContentRep.matUnit_mul_matUnit ht h.symm h, if_pos rfl]

/-- The path idempotents of all standard tableaux with `m` cells add up to `1`. -/
theorem sum_pathIdempotent : ∑ U : YoungDiagram.Std m, pathIdempotent hq U = 1 := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  have ht := (isGeneric_iff_admissible t).1 hq
  rw [← ContentRep.sum_matUnit_self ht m]
  exact Finset.sum_congr rfl fun U _ => pathIdempotent_eq_matUnit ht hq U

/-- A standard sequence of cells in one row is the one of the row. -/
theorem eq_row_of_colLen_le (U : YoungDiagram.Std m) (h : U.shape.colLen 0 ≤ 1) :
    U = YoungDiagram.Std.row m := by
  have h1 : ∀ j, (U.box j).1 = 0 := by
    intro j
    have h2 : ((U.box j).1, 0) ∈ U.shape :=
      U.shape.up_left_mem le_rfl (Nat.zero_le _) (YoungDiagram.Std.mem_shape.2 ⟨j, rfl⟩)
    have h3 := YoungDiagram.mem_iff_lt_colLen.1 h2
    omega
  have h2 : U.swapAxes = YoungDiagram.Std.column m :=
    YoungDiagram.Std.eq_column_of_forall_snd_eq_zero _ h1
  exact YoungDiagram.Std.ext fun j =>
    Prod.swap_injective (congrArg (fun V : YoungDiagram.Std m => V.box j) h2)

/-- The first column of a Young diagram has at most as many cells as the diagram. -/
theorem colLen_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- On at most one strand the path idempotents are `1`. -/
theorem pathIdempotent_eq_one (hm : m ≤ 1) (U : YoungDiagram.Std m) : pathIdempotent hq U = 1 := by
  have h : ∀ V : YoungDiagram.Std m, V = U := fun V =>
    (eq_row_of_colLen_le V ((colLen_le_card _).trans (V.card_shape.trans_le hm))).trans
      (eq_row_of_colLen_le U ((colLen_le_card _).trans (U.card_shape.trans_le hm))).symm
  rw [← sum_pathIdempotent hq, Finset.sum_eq_single U (fun V _ hV => absurd (h V) hV)
    fun hU => absurd (Finset.mem_univ U) hU]

/-- A standard sequence of cells in one column is the one of the column. -/
theorem eq_column_of_rowLen_le (U : YoungDiagram.Std m) (h : U.shape.rowLen 0 ≤ 1) :
    U = YoungDiagram.Std.column m := by
  refine YoungDiagram.Std.eq_column_of_forall_snd_eq_zero _ fun j => ?_
  have h2 : (0, (U.box j).2) ∈ U.shape :=
    U.shape.up_left_mem (Nat.zero_le _) le_rfl (YoungDiagram.Std.mem_shape.2 ⟨j, rfl⟩)
  have h3 := YoungDiagram.mem_iff_lt_rowLen.1 h2
  omega

/-- A generator of the Hecke algebra acts on the path idempotent of a row as `q`. -/
theorem T_mul_matrixUnit_of_row (hμ : μ.card = m) (h : μ.colLen 0 ≤ 1) (T : StandardYoungTableau μ)
    (i : Fin (m - 1)) :
    HeckeAlgebraB.T (q - 1) q i * matrixUnit hq.isUnit hμ T T =
      q • matrixUnit hq.isUnit hμ T T := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  rw [matrixUnit_self_eq ((isGeneric_iff_admissible t).1 hq),
    eq_row_of_colLen_le (Tableau.cellSeq hμ T) (by rwa [Tableau.shape_cellSeq])]
  exact ContentRep.T_mul_matUnit_row _ i

/-- A generator of the Hecke algebra acts on the path idempotent of a column as `-1`. -/
theorem T_mul_matrixUnit_of_column (hμ : μ.card = m) (h : μ.rowLen 0 ≤ 1)
    (T : StandardYoungTableau μ) (i : Fin (m - 1)) :
    HeckeAlgebraB.T (q - 1) q i * matrixUnit hq.isUnit hμ T T = -matrixUnit hq.isUnit hμ T T := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  rw [matrixUnit_self_eq ((isGeneric_iff_admissible t).1 hq),
    eq_column_of_rowLen_le (Tableau.cellSeq hμ T) (by rwa [Tableau.shape_cellSeq])]
  exact ContentRep.T_mul_signIdem _ i

/-- **The branching rule for path idempotents.** On one more strand, the path idempotent of a
sequence of cells is the sum of the path idempotents of the sequences that prolong it. -/
theorem incl_pathIdempotent (U : YoungDiagram.Std m) :
    incl (q - 1) q (Nat.le_succ m) (pathIdempotent hq U) =
      ∑ V ∈ (Finset.univ : Finset (YoungDiagram.Std (m + 1))).filter (fun V => V.trunc = U),
        pathIdempotent hq V := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  have ht := (isGeneric_iff_admissible t).1 hq
  rw [pathIdempotent_eq_matUnit ht, ContentRep.incl_matUnit_self]
  exact Finset.sum_congr rfl fun V _ => (pathIdempotent_eq_matUnit ht hq V).symm

end Published5
