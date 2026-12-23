/-
The recursion of the symmetric functions of pairs on cells.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CellSubspaces
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CellSums

/-!
# The recursion of pairs on cells

With one variable more the symmetric function of a pair on cells is a sum over sets of free lower
ends, and the function itself is a sum over sets of upper ends, of the same functions on fewer
cells.  Taking both steps in the two orders gives the recursion.

## Main definitions

* `SkeinStructure.PlaneCurve.psiOmega`: the function with one variable more in the quotient only.

## Main results

* `SkeinStructure.PlaneCurve.shiftHom_omega_cells`, `SkeinStructure.PlaneCurve.C_omega_cells`.
* `SkeinStructure.PlaneCurve.sum_shiftHom_omega_cells`: the recursion.
-/

open Set Module
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {β : Type} [DecidableEq β] (K : Finset (β × ℤ))

/-- The function with one variable more in the quotient only. -/
def psiOmega : Polynomial (MvPolynomial ℕ ℤ) :=
  subspaceSum (gradedCuts K) (psiTerm (shiftOp K))

/-- The terms are simple on the graded cuts. -/
theorem isSimpleOn_omegaTerm : IsSimpleOn (gradedCuts K) (omegaTerm (shiftOp K)) := by
  classical
  refine (isSimpleOn_types K fun d x y => (-1) ^ d * elementaryHom x * y).congr fun U hU => ?_
  rw [omegaTerm, dif_pos hU.1, blockProd_elementary]
  simp only [dif_pos hU.1]

/-- The terms with one variable more in the quotient only are simple on the graded cuts. -/
theorem isSimpleOn_psiTerm : IsSimpleOn (gradedCuts K) (psiTerm (shiftOp K)) := by
  classical
  refine (isSimpleOn_types K fun d x y =>
    (-1) ^ d * Polynomial.C (elementaryHom x) * shiftHom y).congr fun U hU => ?_
  rw [psiTerm, dif_pos hU.1, blockProd_elementary]
  simp only [dif_pos hU.1]

variable {K}

/-- **With one variable more the function is a sum over sets of free lower ends.** -/
theorem shiftHom_omega_cells (hbot : Set.InjOn Prod.snd (bottomCells K : Set (β × ℤ))) :
    shiftHom (omega (shiftOp K) (markDual K)) =
      ∑ S ∈ (freeBottoms K).powerset, (-Polynomial.X) ^ S.card * psiOmega (K \ S) := by
  classical
  obtain ⟨hsim, hmap⟩ := subspaceSum_map shiftHom.toAddMonoidHom (isSimpleOn_omegaTerm K)
  rw [omega_shiftOp]
  refine hmap.symm.trans ?_
  rw [subspaceSum_congr (ψ := fun U => ∑ S ∈ (freeBottoms K).powerset,
      if ∀ q : K, q.1 ∈ S → Pi.single q 1 ∈ U then (-Polynomial.X) ^ S.card *
        psiTerm (shiftOp (K \ S)) (U.map (restrictCells (Finset.sdiff_subset (t := S))))
      else 0) hsim (fun U hU => (shiftHom_omegaTerm hbot hU).symm) |>.symm]
  have h : ∀ S ∈ (freeBottoms K).powerset,
      IsSimpleOn {U ∈ gradedCuts K | ∀ q : K, q.1 ∈ S → Pi.single q 1 ∈ U}
          (fun U => (-Polynomial.X) ^ S.card *
            psiTerm (shiftOp (K \ S)) (U.map (restrictCells (Finset.sdiff_subset (t := S))))) ∧
        subspaceSum {U ∈ gradedCuts K | ∀ q : K, q.1 ∈ S → Pi.single q 1 ∈ U}
            (fun U => (-Polynomial.X) ^ S.card *
              psiTerm (shiftOp (K \ S)) (U.map (restrictCells (Finset.sdiff_subset (t := S))))) =
          (-Polynomial.X) ^ S.card * psiOmega (K \ S) := fun S hS => by
    have hsub : S ⊆ freeBottoms K := Finset.mem_powerset.1 hS
    have hSK : S ⊆ K := fun p hp => (Finset.mem_filter.1 (Finset.mem_filter.1 (hsub hp)).1).1
    have hdd : K \ (K \ S) = S := Finset.sdiff_sdiff_eq_self hSK
    obtain ⟨h1, h2⟩ := subspaceSum_map (AddMonoidHom.mulLeft ((-Polynomial.X) ^ S.card))
      (isSimpleOn_psiTerm (K \ S))
    have himg := setOf_single_mem_eq_image (hK := Finset.sdiff_subset (s := K) (t := S))
      (hdd.symm ▸ hsub)
    rw [hdd] at himg
    rw [himg]
    obtain ⟨h3, h4⟩ := subspaceSum_comap_restrictCells Finset.sdiff_subset h1
      (ψ := fun U => (-Polynomial.X) ^ S.card *
        psiTerm (shiftOp (K \ S)) (U.map (restrictCells (Finset.sdiff_subset (t := S)))))
      fun W _ => by
        rw [Submodule.map_comap_eq_of_surjective (restrictCells_surjective _)]
        rfl
    exact ⟨h3, h4.trans h2⟩
  refine Eq.trans ?_ ((IsSimpleOn.sum_ite _ _ _ (fun S hS => (h S hS).1)
    (isSimpleOn_psiTerm K).isConstructible).trans (Finset.sum_congr rfl fun S hS => (h S hS).2))
  congr! 4

/-- **The function is a sum over sets of upper ends, with one variable more.** -/
theorem C_omega_cells (htop : Set.InjOn Prod.snd (topCells K : Set (β × ℤ))) :
    Polynomial.C (omega (shiftOp K) (markDual K)) =
      ∑ T ∈ (topCells K).powerset, (-Polynomial.X) ^ T.card * psiOmega (K \ T) := by
  classical
  obtain ⟨hsim, hmap⟩ :=
    subspaceSum_map (Polynomial.C (R := MvPolynomial ℕ ℤ)).toAddMonoidHom (isSimpleOn_omegaTerm K)
  rw [omega_shiftOp]
  refine hmap.symm.trans ?_
  rw [subspaceSum_congr (ψ := fun U => ∑ T ∈ (topCells K).powerset,
      if ∀ q : K, q.1 ∈ T → ∀ v ∈ U, v q = 0 then (-Polynomial.X) ^ T.card *
        psiTerm (shiftOp (K \ T)) (U.map (restrictCells (Finset.sdiff_subset (t := T))))
      else 0) hsim (fun U hU => (C_omegaTerm htop hU).symm) |>.symm]
  have h : ∀ T ∈ (topCells K).powerset,
      IsSimpleOn {U ∈ gradedCuts K | ∀ q : K, q.1 ∈ T → ∀ v ∈ U, v q = 0}
          (fun U => (-Polynomial.X) ^ T.card *
            psiTerm (shiftOp (K \ T)) (U.map (restrictCells (Finset.sdiff_subset (t := T))))) ∧
        subspaceSum {U ∈ gradedCuts K | ∀ q : K, q.1 ∈ T → ∀ v ∈ U, v q = 0}
            (fun U => (-Polynomial.X) ^ T.card *
              psiTerm (shiftOp (K \ T)) (U.map (restrictCells (Finset.sdiff_subset (t := T))))) =
          (-Polynomial.X) ^ T.card * psiOmega (K \ T) := fun T hT => by
    have hsub : T ⊆ topCells K := Finset.mem_powerset.1 hT
    have hdd : K \ (K \ T) = T :=
      Finset.sdiff_sdiff_eq_self (hsub.trans (Finset.filter_subset _ _))
    obtain ⟨h1, h2⟩ := subspaceSum_map (AddMonoidHom.mulLeft ((-Polynomial.X) ^ T.card))
      (isSimpleOn_psiTerm (K \ T))
    have himg := setOf_le_ker_eq_image (Finset.sdiff_subset (s := K) (t := T)) (hdd.symm ▸ hsub)
    rw [hdd] at himg
    rw [himg]
    obtain ⟨h3, h4⟩ := subspaceSum_map_extendCells Finset.sdiff_subset h1
      (ψ := fun U => (-Polynomial.X) ^ T.card *
        psiTerm (shiftOp (K \ T)) (U.map (restrictCells (Finset.sdiff_subset (t := T)))))
      fun W _ => by
        rw [← Submodule.map_comp, show restrictCells (Finset.sdiff_subset (s := K) (t := T)) ∘ₗ
          extendCells (K := K) (K' := K \ T) = LinearMap.id from
            LinearMap.ext (restrictCells_extendCells Finset.sdiff_subset), Submodule.map_id]
        rfl
    exact ⟨h3, h4.trans h2⟩
  refine Eq.trans ?_ ((IsSimpleOn.sum_ite _ _ _ (fun T hT => (h T hT).1)
    (isSimpleOn_psiTerm K).isConstructible).trans (Finset.sum_congr rfl fun T hT => (h T hT).2))
  congr! 4

/-- Without some upper ends there are no new lower ends. -/
theorem bottomCells_sdiff_subset {T : Finset (β × ℤ)} (hT : T ⊆ topCells K) :
    bottomCells (K \ T) ⊆ bottomCells K := by
  intro q hq
  simp only [bottomCells, Finset.mem_filter, Finset.mem_sdiff, not_and, not_not] at hq ⊢
  refine ⟨hq.1.1, fun h => ?_⟩
  have := (Finset.mem_filter.1 (hT (hq.2 h))).2
  simp only [sub_add_cancel, Prod.mk.eta] at this
  exact this hq.1.1

/-- Without some free lower ends there are no new upper ends. -/
theorem topCells_sdiff_subset {S : Finset (β × ℤ)} (hS : S ⊆ bottomCells K) :
    topCells (K \ S) ⊆ topCells K := by
  intro q hq
  simp only [topCells, Finset.mem_filter, Finset.mem_sdiff, not_and, not_not] at hq ⊢
  refine ⟨hq.1.1, fun h => ?_⟩
  have := (Finset.mem_filter.1 (hS (hq.2 h))).2
  simp only [add_sub_cancel_right, Prod.mk.eta] at this
  exact this hq.1.1

/-- **The recursion of pairs on cells.** -/
theorem sum_shiftHom_omega_cells (K : Finset (β × ℤ))
    (htop : Set.InjOn Prod.snd (topCells K : Set (β × ℤ)))
    (hbot : Set.InjOn Prod.snd (bottomCells K : Set (β × ℤ)))
    (hdisj : Disjoint (topCells K) (freeBottoms K)) :
    ∑ T ∈ (topCells K).powerset,
        (-Polynomial.X) ^ T.card * shiftHom (omega (shiftOp (K \ T)) (markDual (K \ T))) =
      ∑ S ∈ (freeBottoms K).powerset,
        (-Polynomial.X) ^ S.card * Polynomial.C (omega (shiftOp (K \ S)) (markDual (K \ S))) := by
  have hfree : ∀ T ⊆ topCells K, freeBottoms (K \ T) = freeBottoms K := fun T hT => by
    refine Finset.Subset.antisymm
      (Finset.filter_subset_filter _ (bottomCells_sdiff_subset hT)) fun q hq => ?_
    have hqT : q ∉ T := fun h => Finset.disjoint_left.1 hdisj (hT h) hq
    simp only [freeBottoms, bottomCells, Finset.mem_filter, Finset.mem_sdiff] at hq ⊢
    exact ⟨⟨⟨hq.1.1, hqT⟩, fun h => hq.1.2 h.1⟩, hq.2⟩
  have htops : ∀ S ⊆ freeBottoms K, topCells (K \ S) = topCells K := fun S hS => by
    refine Finset.Subset.antisymm
      (topCells_sdiff_subset (hS.trans (Finset.filter_subset _ _))) fun q hq => ?_
    have hqS : q ∉ S := fun h => Finset.disjoint_left.1 hdisj hq (hS h)
    simp only [topCells, Finset.mem_filter, Finset.mem_sdiff] at hq ⊢
    exact ⟨⟨hq.1, hqS⟩, fun h => hq.2 h.1⟩
  rw [Finset.sum_congr rfl fun T hT => by
    rw [shiftHom_omega_cells (hbot.mono (Finset.coe_subset.2
      (bottomCells_sdiff_subset (Finset.mem_powerset.1 hT)))), hfree T (Finset.mem_powerset.1 hT),
      Finset.mul_sum]]
  rw [Finset.sum_congr rfl (g := fun S => ∑ T ∈ (topCells K).powerset,
      (-Polynomial.X) ^ S.card * ((-Polynomial.X) ^ T.card * psiOmega ((K \ S) \ T)))
    (s₁ := (freeBottoms K).powerset) fun S hS => by
    rw [C_omega_cells (htop.mono (Finset.coe_subset.2 (htops S (Finset.mem_powerset.1 hS)).le)),
      htops S (Finset.mem_powerset.1 hS), Finset.mul_sum]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  rw [mul_left_comm, show (K \ T) \ S = (K \ S) \ T by ext; simp; tauto]

end SkeinStructure.PlaneCurve

end
