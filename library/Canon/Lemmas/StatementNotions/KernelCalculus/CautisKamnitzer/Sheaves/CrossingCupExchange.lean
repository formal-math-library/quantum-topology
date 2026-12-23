/-
The kernel of a crossing moved past that of a distant cup.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingCapExchange

/-!
# The kernel of a crossing moved past that of a distant cup

The transpose of the exchange of a crossing with a cap: the sheaf of a cup and `O_Z` at a distant
place have the same convolution in either order, the dual line bundle of the cup lying on the
longer chain.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_cupObject_exchange_crossingObject`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n + 2 ≤ N) (hN : n + 2 + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
  (a : Fin (n + 1)) (a' b : Fin (n + 2 + 1)) (hab : IsShiftedPlace a a' b)

/-- The dual line bundle of the cup on the first factor. -/
@[reducible] def cupLine {m : ℕ} (hm : m ≤ N) :
    ((chartDiagram hN d w).prod (chartDiagram hm d w)).Subquotient (Fin 2 × Fin N) :=
  (dualLineData hN d w b.succ).pullbackSpan (Map.fst _ _)

include hab in
/-- **The crossing after the cup**, with the shorter chains in the middle. -/
theorem nonempty_crossingObject_conv_cupObject :
    Nonempty (kernelComp (crossingObject hn d w a) (cupObject hN hn d w b) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (restrictToLocus d w hN hn (cupCrossRelation N (n + 2) a b)
          ((cupLine hN d w b hn).tensorSpan (Subquotient.unit _))).toModule) := by
  refine nonempty_iso_of_twist_zero (nonempty_twist_kernelComp_congr hN hn hn d w
    ((crossingObject_eq hn d w a).trans ?_) ((cupObject_eq hN hn d w b).trans ?_) rfl
    (nonempty_twist_kernelComp_iso hN hn hn d w
    (cupLine hN d w b hn) (Subquotient.unit _) (cupLine hN d w b hn) (Subquotient.unit _) 0 0
    (isClosedRelation_cup b hN) (isClosedRelation_cross a)
    (isClosedRelation_cupCrossRelation (by omega) (by omega) hab hN)
    (fun _ _ _ _ f _ _ h => CapRel.map h hN f) (fun _ _ _ _ f _ _ h => CrossRel.map h f)
    (fun R _ M K L h h' => ⟨K, h'.symm, h⟩) (fun R _ M K K' L h _ h' _ => h.left_unique h' hN)
    (fun R _ M L v v' hM _ h => ?_) (hasComponents_cupIdeal hn hN d w b)
    (hasComponents_crossIdeal d w hn a) (hasComponents_cupCrossIdeal hN d w hn)
    (fun U => ?_) (fun _ _ => LinearMap.id) (fun _ _ => LinearMap.id)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun U x k hx j => by rw [add_zero]; exact hx j)
    (fun U x k hx j => by rw [add_zero]; exact hx j)
    (fun U => ?_) fun U => Subquotient.transfer_unit _ _))
  · exact congr rfl rfl
  · exact congr rfl rfl
  · obtain ⟨K, h₁, h₂⟩ := h
    exact ⟨K, h₂, h₁.symm, h₂.exists_frame_left hN hM⟩
  · obtain ⟨v, hv⟩ := U.1.2
    obtain ⟨v', hv'⟩ := U.2.1.2
    exact exists_resolution_exactAt_tensorRight_of_flat_or
      (R := chartOverlap hN U.2.1) (P := chartOverlap hn U.1) (Q := chartOverlap hn U.2.2)
      (locusIdeal hN hn (fun _ _ L M => InCapCorrespondence b M L) (U.2.1, U.1))
      (locusIdeal hn hn (fun _ _ L L' => InCrossingLocus a L L') (U.1, U.2.2))
      (Or.inl (flat_quotient_cupRel (j := (b : ℕ)) (by omega) hN
        ⟨_, Finset.mem_image_of_mem _ hv⟩
        (fun s hs => by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
          exact ⟨_, rfl⟩)
        ⟨_, Finset.mem_image_of_mem _ hv'⟩ (isUniversalFor_chartChain hn U.1)
        (isUniversalFor_chartChain hN U.2.1)
        fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hN) (hb := hn)
          (Rel := fun _ _ L M => InCapCorrespondence b M L) (isClosedRelation_cup b hN)
          (U.2.1, U.1) φ))
  · intro C θ χ₁ χ₃ V
    refine transfer_dualLineData_of_member_eq (Map.fst _ _) (Map.fst _ _) χ₁ χ₃ _ fun r _ => ?_
    refine congrArg (fun f => ((chartChain hN U.2.1).map f).member ((b.succ : ℕ) + r))
      (RingHom.ext fun x => ?_)
    exact (congrArg θ (DFunLike.congr_fun (Map.proj₁₂_app_comp_fst (X := chartDiagram hN d w)
      (Y := chartDiagram hn d w) (Z := chartDiagram hn d w) U) x)).symm

include hab in
/-- **The cup after the crossing**, with the longer chains in the middle. -/
theorem nonempty_cupObject_conv_crossingObject :
    Nonempty (kernelComp (cupObject hN hn d w b) (crossingObject hN d w a') ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (restrictToLocus d w hN hn (cupCrossRelation N (n + 2) a b)
          ((Subquotient.unit _).tensorSpan (cupLine hN d w b hn))).toModule) := by
  have hba : (b : ℕ) ≠ a' ∧ (b : ℕ) + 1 ≠ a' := by
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := hab <;> omega
  refine nonempty_iso_of_twist_zero (nonempty_twist_kernelComp_congr hN hN hn d w
    ((cupObject_eq hN hn d w b).trans ?_) ((crossingObject_eq hN d w a').trans ?_) rfl
    (nonempty_twist_kernelComp_iso hN hN hn d w
    (Subquotient.unit _) (cupLine hN d w b hn) (Subquotient.unit _) (cupLine hN d w b hn) 0 0
    (isClosedRelation_cross a') (isClosedRelation_cup b hN)
    (isClosedRelation_cupCrossRelation (by omega) (by omega) hab hN)
    (fun _ _ _ _ f _ _ h => CrossRel.map h f) (fun _ _ _ _ f _ _ h => CapRel.map h hN f)
    (fun R _ M K L h h' =>
      (crossCapRelation_iff (by omega) (by omega) hab hN).2 ⟨K, h', h.symm⟩)
    (fun R _ M K K' L h h₂ h' h₂' => h₂.right_unique h₂' <| by
      rw [← h (b + 1) (by omega) (by omega), ← h' (b + 1) (by omega) (by omega)])
    (fun R _ M L v v' hM hL h => ?_) (hasComponents_crossIdeal d w hN a')
    (hasComponents_cupIdeal hn hN d w b) (hasComponents_cupCrossIdeal hN d w hn)
    (fun U => ?_) (fun _ _ => LinearMap.id) (fun _ _ => LinearMap.id)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun U x k hx j => by rw [add_zero]; exact hx j)
    (fun U x k hx j => by rw [add_zero]; exact hx j)
    (fun U => Subquotient.transfer_unit _ _) fun U => ?_))
  · exact congr rfl rfl
  · exact congr rfl rfl
  · obtain ⟨K, h₁, h₂⟩ := (crossCapRelation_iff (by omega) (by omega) hab hN).1 h
    exact ⟨K, h₂.symm, h₁, h₁.exists_frame_right (by omega) hN hL
      ⟨_, (h₂ (b + 1) (by omega) (by omega)).symm ▸ hM.isFramed_member (by omega)⟩⟩
  · obtain ⟨v, hv⟩ := U.1.2
    obtain ⟨v', hv'⟩ := U.2.1.2
    exact exists_resolution_crossCup (R := chartOverlap hN U.2.1) (P := chartOverlap hN U.1)
      (Q := chartOverlap hn U.2.2) (j := (b : ℕ)) (c := (a' : ℕ)) (by omega) (by omega) hba.1 hN
      (isUniversalFor_chartChain hn U.2.2) (isUniversalFor_chartChain hN U.1)
      (isUniversalFor_chartChain hN U.2.1) (Finset.mem_image_of_mem (wordFrame hN) hv)
      ⟨_, Finset.mem_image_of_mem _ hv'⟩
      (I₁ := locusIdeal hN hN (fun _ _ L L' => InCrossingLocus a' L L') (U.2.1, U.1))
      (fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hN) (hb := hN)
        (Rel := fun _ _ L L' => InCrossingLocus a' L L') (isClosedRelation_cross a')
        (U.2.1, U.1) φ)
      (I₂ := locusIdeal hN hn (fun _ _ L M => InCapCorrespondence b M L) (U.1, U.2.2))
      fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hN) (hb := hn)
        (Rel := fun _ _ L M => InCapCorrespondence b M L) (isClosedRelation_cup b hN)
        (U.1, U.2.2) φ
  · intro C θ χ₂ χ₃ V
    refine transfer_dualLineData_of_member_eq (Map.fst _ _) (Map.fst _ _) χ₂ χ₃ _ fun r hr => ?_
    have hs : ((b.succ : Fin (n + 2 + 2)) : ℕ) = b + 1 := Fin.val_succ b
    have h := (rel_compositeLocusIdeal_mk (d := d) (w := w) hN hN hn (isClosedRelation_cross a')
      (isClosedRelation_cup b hN) U).1 ((b.succ : ℕ) + r) (by omega) (by omega)
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · refine congrArg (fun f => ((chartChain hN U.1).map f).member ((b.succ : ℕ) + r))
        (RingHom.ext fun x => ?_)
      exact (congrArg θ (DFunLike.congr_fun (Map.proj₂₃_app_comp_fst (X := chartDiagram hN d w)
        (Y := chartDiagram hN d w) (Z := chartDiagram hn d w) U) x)).symm

include hab in
/-- **A cup moved past a distant crossing**, for `O_Z`. -/
theorem nonempty_cupObject_exchange_crossingObject :
    Nonempty (kernelComp (cupObject hN hn d w b) (crossingObject hN d w a') ≅
      kernelComp (crossingObject hn d w a) (cupObject hN hn d w b)) := by
  obtain ⟨e₁⟩ := nonempty_crossingObject_conv_cupObject hn hN d w a a' b hab
  obtain ⟨e₂⟩ := nonempty_cupObject_conv_crossingObject hn hN d w a a' b hab
  exact nonempty_iso_of_single e₂ e₁ (Subquotient.nonempty_tensor_swap_iso _ _ _ _ fun _ => rfl)

end KernelCalculus.CautisKamnitzer

end
