import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Dihedral
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Minors
import Canon.Other.Proofs.Lemmas.KnotPolynomial.FoxMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Planar

/-!
# The Alexander module of the Wirtinger group of a knot diagram

The Wirtinger group of a knot diagram with a crossing has a generator for each visit, that of the
edge which ends there, and a relator for each visit, whose Fox derivatives are the row of the
colouring matrix. Hence the Fitting ideal of the Alexander module is generated, for a planar
diagram, by the determinant of the cut matrix.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Canon

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The degree: every generator goes to one. -/
def wirtingerDegree : D.WirtingerGroup →* Multiplicative ℤ :=
  (show D.IsWirtingerLabelling fun _ => Multiplicative.ofAdd (1 : ℤ) from
    ⟨fun _ => rfl, fun _ => rfl, fun c => by cases D.isPositive c <;> simp⟩).hom
    fun _ => Multiplicative.ofAdd 1

@[simp] lemma wirtingerDegree_arcGen (x : Fin D.numCrossings × Fin 4) :
    D.wirtingerDegree (D.arcGen x) = Multiplicative.ofAdd 1 :=
  IsWirtingerLabelling.hom_arcGen _ _ _

variable {D}

/-- On a knot diagram with a crossing the degree is the abelianisation. -/
lemma ker_wirtingerDegree_le (hD : D.IsKnotDiagram) (x : Fin D.numCrossings × Fin 4) :
    D.wirtingerDegree.ker ≤ commutator D.WirtingerGroup := by
  have h : (Abelianization.of : D.WirtingerGroup →* _) =
      (zpowersHom _ (Abelianization.of (D.arcGen x))).comp D.wirtingerDegree := by
    refine WirtingerGroup.hom_ext (fun y => ?_) fun k => ?_
    · simp only [MonoidHom.comp_apply, wirtingerDegree_arcGen, zpowersHom_apply, toAdd_ofAdd,
        zpow_one]
      exact isConj_iff_eq.1
        (Abelianization.of.map_isConj (D.isWirtingerLabelling_arcGen.isConj hD y x))
    · exact Fin.elim0 (Fin.cast (rel_of_isKnotDiagram hD x x).1 k)
  intro g hg
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, h, MonoidHom.comp_apply,
    MonoidHom.mem_ker.1 hg, map_one]

variable (D)

/-- The visit at which the edge through a slot ends. -/
def edgeVisit (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Bool :=
  if D.isOutgoing x then D.visitPerm (D.slotVisit x) else D.slotVisit x

lemma edgeVisit_edge (x : Fin D.numCrossings × Fin 4) :
    D.edgeVisit (D.edge x) = D.edgeVisit x := by
  cases hx : D.isOutgoing x
  · have he : D.isOutgoing (D.edge x) = true := by rw [isOutgoing_edge, hx]; rfl
    simp [edgeVisit, hx, he, D.visitPerm_slotVisit he, D.edge_edge]
  · have he : D.isOutgoing (D.edge x) = false := by rw [isOutgoing_edge, hx]; rfl
    simp [edgeVisit, hx, he, D.visitPerm_slotVisit hx]

lemma edgeVisit_visitIn (v : Fin D.numCrossings × Bool) : D.edgeVisit (D.visitIn v) = v := by
  simp [edgeVisit, isOutgoing_visitIn]

lemma edgeVisit_visitOut (v : Fin D.numCrossings × Bool) :
    D.edgeVisit (D.visitOut v) = D.visitPerm v := by
  simp [edgeVisit, isOutgoing_visitOut]

/-- The generator of a visit. -/
def visitGen : FreeGroup (Fin D.numCrossings × Bool) →* D.WirtingerGroup :=
  FreeGroup.lift fun v => D.arcGen (D.visitIn v)

@[simp] lemma visitGen_of (v : Fin D.numCrossings × Bool) :
    D.visitGen (FreeGroup.of v) = D.arcGen (D.visitIn v) := FreeGroup.lift_apply_of

lemma arcGen_eq_visitGen (x : Fin D.numCrossings × Fin 4) :
    D.arcGen x = D.visitGen (FreeGroup.of (D.edgeVisit x)) := by
  cases hx : D.isOutgoing x
  · rw [edgeVisit, hx, if_neg Bool.false_ne_true, visitGen_of, D.visitIn_slotVisit hx]
  · rw [edgeVisit, hx, if_pos rfl, visitGen_of, visitIn_visitPerm, D.visitOut_slotVisit hx,
      D.isWirtingerLabelling_arcGen.edge]

/-- What the edge ending at a visit is, in the edges that leave the crossing. -/
def visitWord (v : Fin D.numCrossings × Bool) : FreeGroup (Fin D.numCrossings × Bool) :=
  if v.2 = D.upperVisit v.1 then FreeGroup.of (D.visitPerm v)
  else if D.isPositive v.1 then
    (FreeGroup.of (D.visitPerm (v.1, !v.2)))⁻¹ * FreeGroup.of (D.visitPerm v) *
      FreeGroup.of (D.visitPerm (v.1, !v.2))
  else FreeGroup.of (D.visitPerm (v.1, !v.2)) * FreeGroup.of (D.visitPerm v) *
      (FreeGroup.of (D.visitPerm (v.1, !v.2)))⁻¹

/-- The relator of a visit. -/
def visitRel (v : Fin D.numCrossings × Bool) : FreeGroup (Fin D.numCrossings × Bool) :=
  FreeGroup.of v * (D.visitWord v)⁻¹

lemma visitGen_surjective (hD : D.IsKnotDiagram) (x : Fin D.numCrossings × Fin 4) :
    Function.Surjective D.visitGen := by
  intro g
  rw [← MonoidHom.mem_range]
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective D.wirtingerRels g
  induction w using FreeGroup.induction_on with
  | C1 => exact one_mem _
  | of i =>
    rcases i with y | k
    · exact ⟨_, (D.arcGen_eq_visitGen y).symm⟩
    · exact Fin.elim0 (Fin.cast (rel_of_isKnotDiagram hD x x).1 k)
  | inv_of i ih => exact map_inv (PresentedGroup.mk D.wirtingerRels) _ ▸ inv_mem ih
  | mul u v hu hv => exact map_mul (PresentedGroup.mk D.wirtingerRels) u v ▸ mul_mem hu hv

/-- The visits present the Wirtinger group. -/
lemma ker_visitGen : D.visitGen.ker = Subgroup.normalClosure (Set.range D.visitRel) := by
  have hin : ∀ c, D.visitIn (c, D.isPositive c) = (c, 0) := fun c => by
    simp [visitIn, inSlot]
  have hout : ∀ c, D.visitOut (c, D.isPositive c) = (c, 2) := fun c => by
    simp [visitOut, outSlot]
  have hup : ∀ c, (D.visitIn (c, D.upperVisit c) = (c, 1) ∧ D.visitOut (c, D.upperVisit c) = (c, 3))
      ∨ (D.visitIn (c, D.upperVisit c) = (c, 3) ∧ D.visitOut (c, D.upperVisit c) = (c, 1)) :=
    fun c => by
      cases h : D.isPositive c <;> simp [visitIn, visitOut, inSlot, outSlot, upperVisit, h]
  refine le_antisymm (fun w hw => ?_) (Subgroup.normalClosure_le_normal ?_)
  · let mk := PresentedGroup.mk (Set.range D.visitRel)
    let g : Fin D.numCrossings × Fin 4 → PresentedGroup (Set.range D.visitRel) :=
      fun x => mk (FreeGroup.of (D.edgeVisit x))
    have hrel : ∀ v, mk (FreeGroup.of v) = mk (D.visitWord v) := fun v => by
      have h := PresentedGroup.one_of_mem (rels := Set.range D.visitRel) ⟨v, rfl⟩
      rwa [visitRel, map_mul, map_inv, mul_inv_eq_one] at h
    have hgin : ∀ v, g (D.visitIn v) = mk (FreeGroup.of v) := fun v => by
      simp only [g, edgeVisit_visitIn]
    have hgout : ∀ v, g (D.visitOut v) = mk (FreeGroup.of (D.visitPerm v)) := fun v => by
      simp only [g, edgeVisit_visitOut]
    have hupper : ∀ c, g (c, 1) = mk (FreeGroup.of (D.visitPerm (c, D.upperVisit c))) ∧
        g (c, 3) = mk (FreeGroup.of (D.visitPerm (c, D.upperVisit c))) := fun c => by
      have h := hrel (c, D.upperVisit c)
      rw [visitWord, if_pos rfl] at h
      rcases hup c with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨by rw [← h₁, hgin, h], by rw [← h₂, hgout]⟩
      · exact ⟨by rw [← h₂, hgout], by rw [← h₁, hgin, h]⟩
    have hg : D.IsWirtingerLabelling g := by
      refine ⟨fun x => by simp only [g, edgeVisit_edge], fun c => ?_, fun c => ?_⟩
      · rw [(hupper c).1, (hupper c).2]
      · have h := hrel (c, D.isPositive c)
        rw [visitWord, if_neg (by simp [upperVisit])] at h
        rw [← hout c, hgout, (hupper c).1, ← hin c, hgin, h]
        cases hc : D.isPositive c <;> simp [upperVisit, hc, mul_assoc]
    have hcomp : (hg.hom fun _ => 1).comp D.visitGen = mk := by
      refine FreeGroup.ext_hom _ _ fun v => ?_
      simp [hgin]
    rw [← QuotientGroup.eq_one_iff]
    exact (DFunLike.congr_fun hcomp w).symm.trans (by
      rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hw, map_one]; rfl)
  · rintro _ ⟨⟨c, b⟩, rfl⟩
    have he : ∀ y, D.arcGen (D.edge y) = D.arcGen y := D.isWirtingerLabelling_arcGen.edge
    have hu13 : D.arcGen (D.visitIn (c, D.upperVisit c)) = D.arcGen (c, 1) ∧
        D.arcGen (D.visitOut (c, D.upperVisit c)) = D.arcGen (c, 1) := by
      rcases hup c with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        simp [h₁, h₂, D.isWirtingerLabelling_arcGen.upper c]
    rw [SetLike.mem_coe, MonoidHom.mem_ker, visitRel, map_mul, map_inv, mul_inv_eq_one]
    by_cases hb : b = D.upperVisit c
    · subst hb
      rw [visitWord, if_pos rfl, visitGen_of, visitGen_of, visitIn_visitPerm, he, hu13.1, hu13.2]
    · have hb' : b = D.isPositive c := by
        unfold upperVisit at hb; cases b <;> cases hc : D.isPositive c <;> simp_all
      subst hb'
      have hl := D.isWirtingerLabelling_arcGen.lower c
      have hu : (c, !D.isPositive c) = (c, D.upperVisit c) := rfl
      rw [visitWord, if_neg hb]
      cases hc : D.isPositive c <;> simp only [hc, if_true, if_false, Bool.false_eq_true]
          at hl ⊢ <;>
        simp only [map_mul, map_inv, visitGen_of, visitIn_visitPerm, he] <;>
        rw [← hc, hu, hu13.2, hin, hout, hl] <;> group

variable {D}

/-- The row of a relator is the row of the colouring matrix. -/
lemma foxRow_visitRel (v : Fin D.numCrossings × Bool) :
    foxRow D.wirtingerDegree D.visitGen (D.visitRel v) =
      SkeinState.colourMatrix (isUnit_T 1).unit D.visitPerm Finset.univ D.upperVisit v := by
  have hw : ∀ i, wordWeight D.wirtingerDegree D.visitGen (FreeGroup.of i) = T 1 := fun i => by
    simp [wordWeight_apply]
  have hw' : ∀ i, wordWeight D.wirtingerDegree D.visitGen (FreeGroup.of i)⁻¹ = T (-1) :=
    fun i => by simp [wordWeight_apply]
  have hrinv : ∀ i, foxRow D.wirtingerDegree D.visitGen (FreeGroup.of i)⁻¹ =
      -((T (-1) : ℤ[T;T⁻¹]) • Pi.single i 1) := fun i => by
    have h := foxRow_mul (φ := D.wirtingerDegree) (π := D.visitGen) (FreeGroup.of i)⁻¹
      (FreeGroup.of i)
    rw [inv_mul_cancel, foxRow_one, hw', foxRow_of] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hword : wordWeight D.wirtingerDegree D.visitGen (D.visitWord v) = T 1 := by
    unfold visitWord
    split_ifs <;> simp only [map_mul, hw, hw', ← T_add] <;> norm_num
  have hrel : foxRow D.wirtingerDegree D.visitGen (D.visitRel v) =
      Pi.single v 1 - foxRow D.wirtingerDegree D.visitGen (D.visitWord v) := by
    have h := foxRow_mul (φ := D.wirtingerDegree) (π := D.visitGen) (D.visitRel v) (D.visitWord v)
    have hone : wordWeight D.wirtingerDegree D.visitGen (D.visitRel v) = 1 := by
      rw [visitRel, map_mul, hw]
      refine (mul_left_inj' (isUnit_T 1).ne_zero).1 ?_
      rw [mul_assoc, one_mul, ← hword, ← map_mul, inv_mul_cancel, map_one, mul_one, hword]
    rw [visitRel, inv_mul_cancel_right, foxRow_of, ← visitRel, hone, one_smul] at h
    exact eq_sub_of_add_eq h.symm
  rw [hrel]
  simp only [SkeinState.colourMatrix]
  congr 1
  obtain ⟨c, b⟩ := v
  have hunit : ∀ k : ℤ, (((isUnit_T (R := ℤ) 1).unit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T k := by
    intro k
    induction k with
    | zero => simp
    | succ i hi => rw [zpow_add_one, Units.val_mul, hi, IsUnit.unit_spec, ← T_add]
    | pred i hi =>
      rw [zpow_sub_one, Units.val_mul, hi, sub_eq_add_neg, T_add]
      congr 1
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]
  unfold SkeinState.colourMix SkeinState.crossingSign visitWord
  by_cases hb : b = D.upperVisit c
  · simp [hb, foxRow_of]
  · simp only [hb, if_false, Finset.mem_univ, ne_eq, not_false_eq_true, and_self, if_true]
    cases hc : D.isPositive c <;>
      simp only [upperVisit, hc, Bool.not_false, Bool.not_true, if_true, if_false,
        Bool.false_eq_true, foxRow_mul, foxRow_of, hrinv, map_mul, hw, hw', hunit, neg_neg,
        smul_neg, smul_smul, ← T_add, sub_smul, one_smul, neg_add_cancel, T_zero] <;>
      abel

/-- For a planar knot diagram with a crossing the Fitting ideal of the Alexander module is
generated by the determinant of the cut matrix. -/
theorem fittingIdeal_alexanderModule_arcGen (hD : D.IsKnotDiagram) (hP : D.IsPlanar)
    (v₀ : Fin D.numCrossings × Bool) :
    fittingIdeal ℤ[T;T⁻¹] (AlexanderModule (D.arcGen (D.visitIn v₀))) =
      Ideal.span {(SkeinState.cutMatrix (R := ℤ[T;T⁻¹]) (isUnit_T 1).unit v₀ D.visitPerm
        Finset.univ D.upperVisit).det} := by
  set x := D.visitIn v₀
  set M := SkeinState.colourMatrix (R := ℤ[T;T⁻¹]) (isUnit_T 1).unit D.visitPerm Finset.univ
    D.upperVisit with hM
  set N := M.updateRow v₀ (Pi.single v₀ 1) with hN
  have hrows : relationRows D.wirtingerDegree D.visitGen D.visitRel (FreeGroup.of v₀) =
      insert (Pi.single v₀ 1) (Set.range M) := by
    rw [relationRows, foxRow_of]
    congr 2
    funext v
    exact foxRow_visitRel v
  have hcycles : SkeinState.numCycles D.visitPerm = 1 := by
    have h := D.numComponents_eq_numCycles
    rw [hD, (rel_of_isKnotDiagram hD x x).1, add_zero] at h
    exact h.symm
  obtain ⟨L, hL₀, hL⟩ := (D.isFlat_visitPerm hP).exists_winding hcycles
  have hMv : M v₀ ∈ Submodule.span ℤ[T;T⁻¹] (Set.range N) := by
    have h := SkeinState.sum_winding_smul_colourMatrix (R := ℤ[T;T⁻¹]) (o := D.upperVisit)
      (isUnit_T 1).unit hL₀ hL
    rw [← hM, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at h
    rw [← Submodule.smul_mem_iff_of_isUnit _ (Units.isUnit _), eq_neg_of_add_eq_zero_left h]
    refine neg_mem (sum_mem fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, ?_⟩))
    rw [hN, Matrix.updateRow_ne (Finset.ne_of_mem_erase hv)]
  have hN' : ∀ k, N k ∈ insert (Pi.single v₀ 1) (Set.range M) := fun k => by
    rcases eq_or_ne k v₀ with rfl | hk
    · rw [hN, Matrix.updateRow_self]; exact Set.mem_insert _ _
    · rw [hN, Matrix.updateRow_ne hk]; exact Or.inr ⟨k, rfl⟩
  have hdet : (SkeinState.cutMatrix (R := ℤ[T;T⁻¹]) (isUnit_T 1).unit v₀ D.visitPerm
      Finset.univ D.upperVisit).det = N.det := by
    rw [SkeinState.cutMatrix_eq_updateCol, ← hM, ← Matrix.det_transpose,
      ← Matrix.updateRow_transpose,
      ← Matrix.adjugate_apply, ← Matrix.adjugate_transpose, Matrix.transpose_apply,
      Matrix.adjugate_apply]
  rw [hdet, fittingIdeal_eq_span_det_rows (Equiv.refl _) (D.wirtingerDegree_arcGen x)
    (ker_wirtingerDegree_le hD x) (D.visitGen_surjective hD x) D.ker_visitGen (D.visitGen_of v₀),
    hrows]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono ?_)
  · rintro _ ⟨B, hB, rfl⟩
    have hspan : ∀ k, B k ∈ Submodule.span ℤ[T;T⁻¹] (Set.range N) := fun k => by
      rcases hB k with h | ⟨v, h⟩
      · exact Submodule.subset_span ⟨v₀, by rw [hN, Matrix.updateRow_self]; exact h.symm⟩
      · rcases eq_or_ne v v₀ with rfl | hv
        · have h' : M v = B k := h
          exact h' ▸ hMv
        · exact Submodule.subset_span ⟨v, by rw [hN, Matrix.updateRow_ne hv]; exact h⟩
    choose C hC using fun k => (Submodule.mem_span_range_iff_exists_fun ℤ[T;T⁻¹]).1 (hspan k)
    have hBC : B = Matrix.of C * N := by
      refine Matrix.ext fun a b => ?_
      simp [← hC a, Matrix.mul_apply, Finset.sum_apply]
    rw [hBC, Matrix.det_mul, SetLike.mem_coe]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rintro _ rfl
    exact ⟨N, fun k => hN' k, rfl⟩

end LinkDiagram

end Canon
