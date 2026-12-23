/-
Two versions of the objects with a frame in a tower.
-/
import Canon.Lemmas.Links5.Proofs.TowerRealisation.Limit
import Canon.Lemmas.TensorCat.FusionTower.FrameExists
import Canon.Lemmas.TensorCat.FusionTower.SectorLevel

/-!
# Frames and adjoint frames

A frame of an object `c` in the tower `W_n` of `A` consists of morphisms `v i` from `W_n` to
`W_n ⊗ c` and `w i` in the other direction, such that the sum of all `w i ≫ v i` is the identity. In
the proofs `w i` is the adjoint of `v i`. In a C*-fusion category the same objects have a frame.

## Main results

* `Links5.hasTowerFrame_iff`: the two properties of an object agree.
-/

namespace Links5

open CategoryTheory MonoidalCategory Published5
open TensorCat (TowerLimit TowerFrame IsFusion DaggerCategory IsUnitaryFusion IsCStarFusion)
open TensorCat.DaggerCategory (dagger)

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C] {A c : C}

/-- An object with a frame in the sense of the proofs has a frame. -/
theorem hasTowerFrame [IsUnitaryFusion C] (F : TowerFrame A c) : HasTowerFrame (fun _ => A) c := by
  obtain ⟨n, hn⟩ := F.exists_forall_isOfLevel
  choose g hg using hn n le_rfl
  have h := F.sum_dagger_comp
  simp only [← hg, TowerLimit.dagger_homMk, TowerLimit.homMk_comp_homMk] at h
  rw [← TowerLimit.homMk_finset_sum, ← TowerLimit.homMk_id _ n, TowerLimit.homMk_eq_homMk_iff] at h
  obtain ⟨k, hk, _, h⟩ := h
  simp only [map_sum, TensorCat.towerAmpLE_comp, TensorCat.towerAmpLE_id] at h
  refine ⟨k, F.J, inferInstance,
    fun a => (towerIso A k).hom ≫ (ρ_ _).inv ≫ TensorCat.towerAmpLE A _ _ hk (g a) ≫
      (towerIso A k).inv ▷ c,
    fun a => (towerIso A k).hom ▷ c ≫ TensorCat.towerAmpLE A _ _ hk (dagger (g a)) ≫ (ρ_ _).hom ≫
      (towerIso A k).inv, ?_⟩
  have := congrArg (fun f => (towerIso A k).hom ▷ c ≫ f ≫ (towerIso A k).inv ▷ c) h
  simpa [Preadditive.sum_comp, Preadditive.comp_sum] using this

/-- **The same objects have a frame** in both versions. -/
theorem hasTowerFrame_iff [IsCStarFusion C] :
    HasTowerFrame (fun _ => A) c ↔ Nonempty (TowerFrame A c) := by
  refine ⟨fun ⟨n, ι, _, v, w, h⟩ => ?_, fun ⟨F⟩ => hasTowerFrame F⟩
  obtain ⟨m, f, hf⟩ := TensorCat.exists_frame_of_simple (W := TensorCat.towerObj A n)
    (Y := TensorCat.towerObj A n ⊗ c) fun S _ s => by
      by_contra! hs
      have h0 : s.i ≫ (towerIso A n).inv ▷ c = 0 := by
        rw [← Category.comp_id (s.i ≫ _), ← h, Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        have := hs (s.i ≫ (towerIso A n).inv ▷ c ≫ w i ≫ (towerIso A n).hom)
        rw [← cancel_mono (towerIso A n).inv] at this
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Limits.zero_comp] at this
        simp [reassoc_of% this]
      refine id_nonzero S ?_
      rw [← s.retract, (cancel_mono _).1 (h0.trans Limits.zero_comp.symm), Limits.zero_comp]
  exact TowerFrame.nonempty_of_level hf

end Links5
