import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Left adjoints and functors that are left exact up to a kernel

Let a functor `R` with a left adjoint `L` carry a functor `Φ` to a functor `W'` with a left adjoint
`W`, and let it kill the part of negative degrees of `Φ F` for all `F` of degrees at least zero.
Then `L (W K)` has degrees at most `b` if `L K` has.

## Main results

* `CategoryTheory.Triangulated.TStructure.le_leftAdjoint_of_truncLT`
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C D : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C) [Category* D]
  [HasShift D ℤ]

/-- **Left adjoints and functors that are left exact up to a kernel.** -/
theorem le_leftAdjoint_of_truncLT {L : D ⥤ C} [L.CommShift ℤ] {R : C ⥤ D} (adj : L ⊣ R)
    {Φ : C ⥤ C} [Φ.CommShift ℤ] {W W' : D ⥤ D} (a : W ⊣ W')
    (hΦ : ∀ F, t.ge 0 F → IsZero (R.obj ((t.truncLT 0).obj (Φ.obj F))))
    (h : ∀ F, Nonempty (R.obj (Φ.obj F) ≅ W'.obj (R.obj F))) {K : D} {b : ℤ}
    (hK : t.le b (L.obj K)) : t.le b (L.obj (W.obj K)) := by
  refine (t.le_iff_isLE _ _).2 ((t.isLE_iff_orthogonal b (b + 1) rfl _).2 fun Z f hZ => ?_)
  have hz (g : L.obj K ⟶ Φ.obj Z) : g = 0 := by
    let n := b + 1
    have := t.isGE_shift Z (b + 1) n 0
    have : t.IsLE (L.obj K) b := ⟨hK⟩
    have : t.IsLE ((L.obj K)⟦n⟧) (-1) := t.isLE_shift _ b n (-1)
    let g' : (L.obj K)⟦n⟧ ⟶ Φ.obj (Z⟦n⟧) := g⟦n⟧' ≫ (Φ.commShiftIso n).inv.app Z
    have : Subsingleton ((L.obj K)⟦n⟧ ⟶ (t.truncLT 0).obj (Φ.obj (Z⟦n⟧))) :=
      ((((L.commShiftIso n).app K).homFromEquiv.symm.trans (adj.homEquiv _ _)).subsingleton_congr).2
        ⟨(hΦ _ (t.ge_of_isGE _ _)).eq_of_tgt⟩
    have h' : g' = 0 := by
      rw [← t.liftTruncLT_ι g' (-1) 0 rfl, Subsingleton.elim (t.liftTruncLT g' (-1) 0 rfl) 0,
        zero_comp]
    have h'' : g⟦n⟧' = 0 := (cancel_mono ((Φ.commShiftIso n).inv.app Z)).1 (h'.trans zero_comp.symm)
    exact (shiftFunctor C n).map_injective (h''.trans (Functor.map_zero _ _ _).symm)
  obtain ⟨i⟩ := h Z
  have : Subsingleton (L.obj (W.obj K) ⟶ Z) :=
    (((adj.homEquiv _ _).trans ((a.homEquiv _ _).trans (i.symm.homToEquiv.trans
      (adj.homEquiv _ _).symm))).subsingleton_congr).2 ⟨fun p q => (hz p).trans (hz q).symm⟩
  exact Subsingleton.elim _ _

end CategoryTheory.Triangulated.TStructure
