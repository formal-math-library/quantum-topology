import Canon.Lemmas.Soergel.Yified.Lefschetz.CrossingCone
import Canon.Lemmas.Soergel.Yified.Lefschetz.ResolutionLefschetz
import Canon.Lemmas.Soergel.Yified.Structure

/-!
# The Lefschetz property along a skein triangle

The positive and the negative crossing in front of a word are joined by the crossing map, whose
cone has the homology of the resolution of the crossing. The resolution being Lefschetz when the
word is, so is either crossing as soon as the other is.

## Main results

* `Soergel.TwistedAction.isLefschetz_crossing_iff`.
* `Soergel.isLefschetz_rouquierAction_skein`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [Field k] [CharZero k]

open BimoduleComplex TwistedAction CrossingMaps

namespace TwistedAction

variable {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- When the action on `M` is Lefschetz, so is that on either crossing in front of it as soon as
that on the other is. -/
theorem isLefschetz_crossing_iff (i : Fin (n - 1)) (T : TwistedAction M σ) (hT : T.IsLefschetz) :
    (posAction i T).IsLefschetz ↔ (negAction i T).IsLefschetz := by
  refine forall_congr' fun ι => forall_congr' fun _ => forall_congr' fun lab =>
    forall_congr' fun hsur => forall_congr' fun hlab => forall_congr' fun G => forall_congr' fun A =>
      forall_congr' fun hA => ?_
  classical
  have h' := T.isTwistedAction_hochschild Finset.univ (r := lo n i) (Finset.erase_subset _ _)
  have hξ : ∀ l a j b v, v ∈ M.hochschildPiece Finset.univ a j b →
      T.hochschildXi Finset.univ l v ∈ M.hochschildPiece Finset.univ (a + 2) j (b - 1) :=
    fun l _ _ _ _ hv => hochschildEnd_mem_hochschildPiece Finset.univ (T.hasBidegree_ξ l) hv
  have hu : ∀ a j b v, v ∈ M.hochschildPiece Finset.univ a j b →
      T.hochschildU Finset.univ 2 v ∈ M.hochschildPiece Finset.univ (a + 4) j (b - 2) :=
    fun _ _ _ _ hv => hochschildEnd_mem_hochschildPiece Finset.univ
      ((T.hasBidegree_u 2).of_eq (by norm_num) rfl) hv
  have hdu : M.hochschildDifferential Finset.univ * T.hochschildU Finset.univ 2 -
      T.hochschildU Finset.univ 2 * M.hochschildDifferential Finset.univ =
        ∑ j, (hochschildX M Finset.univ j + hochschildX M Finset.univ (σ j)) *
          T.hochschildXi Finset.univ j := by
    rw [h'.d_u 2 le_top]
    exact Finset.sum_congr rfl fun j _ => by rw [hTwo_two, add_comm]
  obtain ⟨hc, hres⟩ := isLefschetz_resolution (σ := σ) (M.isInternal_hochschildPiece Finset.univ)
    (fun l _ _ _ _ hv => M.hochschildX_mem_hochschildPiece _ l hv) hξ
    (fun _ _ _ _ hv => M.hochschildDifferential_mem_hochschildPiece _ hv) hu h'.x_x h'.x_d h'.x_ξ
    (fun l => h'.x_u l 2) (h'.u_ξ 2) h'.ξ_ξ h'.ξ_sq h'.d_d h'.d_ξ hdu
    (fun ι _ lab hs hl G A hd hc => by
      rw [Fintype.card_fin]
      exact hT ι lab hs hl G A hd)
    (Crossing.lo_ne_hi n i) lab hsur hlab hA
  obtain ⟨e, he, hep⟩ := exists_resolutionEquiv i T lab G A hA hc
  rw [Fintype.card_fin] at hres
  have hC : Soergel.IsLefschetz (OperatorHomology.act _ (commute_cone i T lab G A hA))
      (OperatorHomology.piece (coneD i T lab) (conePiece i)) ((Fintype.card ι : ℤ) - n) := by
    refine IsLefschetz.congr e.symm ?_ (fun a j b => ?_) hres
    · refine LinearMap.ext fun z => e.injective ?_
      have h := LinearMap.congr_fun he (e.symm z)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] at h
      simpa using h.symm
    · rw [← hep, ← Submodule.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, Submodule.map_id]
  let P := fun a j b => extensionPiece (ι := ι)
    (fun a b => ((positiveEH k n i).tensor M).hochschildPiece Finset.univ a j b) a b
  let Q := fun a j b => extensionPiece (ι := ι)
    (fun a b => ((negativeEH k n i).tensor M).hochschildPiece Finset.univ a j b) a b
  have hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2 :=
    isInternal_extensionPiece
      (fun p : ℤ × ℤ × ℤ =>
        ((positiveEH k n i).tensor M).hochschildPiece Finset.univ p.1 p.2.1 p.2.2)
      (((positiveEH k n i).tensor M).isInternal_hochschildPiece Finset.univ)
  have hQ : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => Q p.1 p.2.1 p.2.2 :=
    isInternal_extensionPiece
      (fun p : ℤ × ℤ × ℤ =>
        ((negativeEH k n i).tensor M).hochschildPiece Finset.univ p.1 p.2.1 p.2.2)
      (((negativeEH k n i).tensor M).isInternal_hochschildPiece Finset.univ)
  obtain ⟨-, hPQ, hQP⟩ := isLefschetz_cone (P := P) (Q := Q)
    (D := (posAction i T).labelledD lab) (E := (negAction i T).labelledD lab)
    (φ := coneMap i lab) (F := (posAction i T).labelledClass G A)
    (G := (negAction i T).labelledClass G A) (H := coneClass i T A) hP hQ
    (fun _ _ _ _ hv => (posAction i T).labelledD_mem lab hv)
    (fun _ _ _ _ hv => (negAction i T).labelledD_mem lab hv)
    (fun _ _ _ _ hv => coneMap_mem i lab hv)
    (fun _ _ _ _ hv => (posAction i T).labelledClass_mem G A hv)
    (fun _ _ _ _ hv => (negAction i T).labelledClass_mem G A hv)
    (fun _ _ _ _ hv => coneClass_mem i T A hv)
    (commute_coneMap i T lab)
    ((posAction i T).commute_labelledD_labelledClass hA)
    ((negAction i T).commute_labelledD_labelledClass hA)
    (commute_cone i T lab G A hA) ((Fintype.card ι : ℤ) - n)
  exact ⟨fun h => hPQ h hC, fun h => hQP h hC⟩

end TwistedAction

/-- Changing the sign of the first letter keeps the Lefschetz property, given that of the rest of
the word. -/
theorem isLefschetz_rouquierAction_skein {n : ℕ} (i : Fin (n - 1)) (e : Bool)
    (w : List (Fin (n - 1) × Bool)) (h : (rouquierAction k n w).IsLefschetz)
    (h' : (rouquierAction k n ((i, e) :: w)).IsLefschetz) :
    (rouquierAction k n ((i, !e) :: w)).IsLefschetz := by
  rw [rouquierAction, TwistedAction.isLefschetz_cast_iff] at h h' ⊢
  cases e
  · exact (TwistedAction.isLefschetz_crossing_iff i _ h).mpr h'
  · exact (TwistedAction.isLefschetz_crossing_iff i _ h).mp h'

end Soergel
