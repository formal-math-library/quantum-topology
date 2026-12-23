/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FibreRestriction

/-!
# Shifted maps through functors that agree

Let `F` and `J` be functors that agree through `ι` and `ι₀`. A shifted map to a value of `F` gives
one to a value of `J`, and compositions are respected.

## Main definitions

* `SatakeTheory.LoopCoproduct.mapSlice`

## Main results

* `SatakeTheory.LoopCoproduct.bijective_mapSlice`
* `SatakeTheory.LoopCoproduct.mapSlice_comp`, `SatakeTheory.LoopCoproduct.mapSlice_comp_map`
* `SatakeTheory.LoopCoproduct.restrictsBijectively_mapSlice`
-/

open CategoryTheory

noncomputable section

namespace SatakeTheory.LoopCoproduct

variable {D D₀ H H₀ : Type*} [Category* D] [Category* D₀] [Category* H] [Category* H₀]
  [HasShift D ℤ] [HasShift H ℤ] {ι : H ⥤ D} [ι.CommShift ℤ]

/-- Fully faithful functors are bijective on shifted maps. -/
theorem bijective_shiftedHom_map (ι : H ⥤ D) [ι.CommShift ℤ] [ι.Full] [ι.Faithful] (X Y : H)
    (a : ℤ) : Function.Bijective fun y : ShiftedHom X Y a => y.map ι :=
  ((ι.commShiftIso a).app Y).homToEquiv.bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful ι).homEquiv.bijective

variable {ι₀ : H₀ ⥤ D₀} {F : H₀ ⥤ H} {J : D₀ ⥤ D} (α : F ⋙ ι ≅ ι₀ ⋙ J)

/-- A shifted map to a value of `F`, as one to the value of `J`. -/
def mapSlice {M : H} {M₀ : H₀} {e : ℤ} (g : ShiftedHom M (F.obj M₀) e) :
    ShiftedHom (ι.obj M) (J.obj (ι₀.obj M₀)) e :=
  (g.map ι).comp (.mk₀ 0 rfl (α.hom.app M₀)) (zero_add e)

theorem bijective_mapSlice [ι.Full] [ι.Faithful] (M : H) (M₀ : H₀) (e : ℤ) :
    Function.Bijective fun g : ShiftedHom M (F.obj M₀) e => mapSlice α g := by
  refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
    (((shiftFunctor D e).mapIso (α.app M₀)).homToEquiv.bijective.comp
      (bijective_shiftedHom_map ι M (F.obj M₀) e))
  exact (ShiftedHom.comp_mk₀ (g.map ι) 0 rfl (α.hom.app M₀)).symm

theorem mapSlice_comp {M K : H} {M₀ : H₀} {a e n : ℤ} (y : ShiftedHom M K a)
    (r : ShiftedHom K (F.obj M₀) e) (h : e + a = n) :
    mapSlice α (y.comp r h) = (y.map ι).comp (mapSlice α r) h := by
  rw [mapSlice, ShiftedHom.map_comp, mapSlice]
  exact ShiftedHom.comp_assoc _ _ _ _ _ (by omega)

variable [HasShift D₀ ℤ] [HasShift H₀ ℤ] [ι₀.CommShift ℤ] [F.CommShift ℤ] [J.CommShift ℤ]
  [NatTrans.CommShift α.hom ℤ]

theorem mapSlice_comp_map {M : H} {M₀ K₀ : H₀} {a e n : ℤ} (g : ShiftedHom M (F.obj M₀) e)
    (y : ShiftedHom M₀ K₀ a) (h : a + e = n) :
    mapSlice α (g.comp (y.map F) h) = (mapSlice α g).comp ((y.map ι₀).map J) h := by
  rw [mapSlice, ShiftedHom.map_comp, mapSlice,
    ShiftedHom.comp_assoc _ _ _ h (zero_add a) (by omega), ← ShiftedHom.comp_map,
    ShiftedHom.map_naturality, ShiftedHom.comp_map]
  exact (ShiftedHom.comp_assoc _ _ _ _ _ (by omega)).symm

theorem mapSlice_comp_map_shift {M : H} {M₀ K₀ : H₀} {e : ℤ} (g : ShiftedHom M (F.obj M₀) e)
    (y : M₀ ⟶ K₀) : mapSlice α (g ≫ (F.map y)⟦e⟧' ) = mapSlice α g ≫ (J.map (ι₀.map y))⟦e⟧' := by
  have h := mapSlice_comp_map α g (.mk₀ 0 rfl y) (zero_add e)
  rwa [ShiftedHom.map_mk₀, ShiftedHom.map_mk₀, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀,
    ShiftedHom.comp_mk₀] at h

/-- **Restriction to a fibre through fully faithful functors.** -/
theorem restrictsBijectively_mapSlice [ι.Full] [ι.Faithful] [ι₀.Full] [ι₀.Faithful] {M K : H}
    {M₀ K₀ : H₀} {e : ℤ} {g : ShiftedHom M (F.obj M₀) e} {t : M ⟶ K} {t₀ : M₀ ⟶ K₀}
    (h : RestrictsBijectively F g t t₀) :
    RestrictsBijectively J (mapSlice α g) (ι.map t) (ι₀.map t₀) := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨mapSlice α r, ?_, fun a => ⟨?_, ?_⟩⟩
  · have h₁ := mapSlice_comp α (.mk₀ 0 rfl t) r (add_zero e)
    rw [ShiftedHom.mk₀_comp, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp] at h₁
    rw [← h₁, hr, mapSlice_comp_map_shift]
  · refine (Function.Bijective.of_comp_iff _ (bijective_shiftedHom_map ι M K a)).1 ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun y => mapSlice_comp α y r rfl))
      ((bijective_mapSlice α M K₀ _).comp (h a).1)
  · refine (Function.Bijective.of_comp_iff _ (bijective_shiftedHom_map ι₀ M₀ K₀ a)).1 ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun y =>
      mapSlice_comp_map α g y (add_comm a e))) ((bijective_mapSlice α M K₀ _).comp (h a).2)

end SatakeTheory.LoopCoproduct

end
