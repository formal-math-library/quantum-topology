import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# Bounds of crystals seen through windows

Seen through a window, a complex without cohomology above a degree has no maps to the crystals that
are bounded at smooth charts accordingly.

## Main results

* `SatakeTheory.IsCrystalWindow.mem_leftOrthogonal_hasChartBound`: maps to bounded crystals.
-/

universe u w

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsTheory DerivedCategory SSet Simplicial

noncomputable section

namespace SatakeTheory

attribute [local instance] preadditiveCrystals

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {P : ClassicalPrestack k}
  {F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {A : Type*} [Category* A] [Abelian A]
  [HasDerivedCategory.{w} A] {Q : Type*} [Category* Q] {c : CatCenter (HoCrystals P)}
  (hc : c * c = 1) {S : ObjectProperty (HoCrystals P)} {U : HoCrystals P ⥤ Q} {T : ObjectProperty A}
  {V : DerivedCategory A ⥤ Q} {d : ℤ} (h : IsCrystalWindow c S U T V d)

include hc h in
/-- **Complexes without cohomology above a degree** have no maps to loops of bounded crystals. -/
theorem IsCrystalWindow.mem_leftOrthogonal_hasChartBound (hF : S (hoObj F)) {K : DerivedCategory A}
    (hK : withCohomology T K) {b : ℤ} [K.IsLE (d - b)] (e : U.obj (hoObj F) ≅ V.obj K) :
    F ∈ leftOrthogonal _ {N | HasChartBound P b N} := by
  intro y hy y' hyy
  have hst := isStableCategory_qcoh P.deRham
  have : IsIdempotentComplete (HoCrystals P) :=
    isIdempotentComplete_of_stable.{u, u + 1} hst (isCocomplete_qcoh P.deRham)
  refine subsingleton_hom_of_negatedParts (t := fun X => c.app X) (fun f => c.naturality f)
    (fun X => (CatCenter.mul_app _ _ X).symm.trans (congrArg (fun z : CatCenter _ => z.app X) hc))
    (isIso_id_add_id P.deRham) (h.le_negated _ hF) fun G i r hir hG => ?_
  obtain ⟨g, rfl⟩ := Truncated.HomotopyCategory.mk_surjective G
  obtain ⟨L, hL, ⟨eL⟩⟩ := h.exists_window hG
  have hg : HasChartBound P (b - 1) g := HasChartBound.of_retract
    ((hasChartBound_iff_of_isSuspension hyy).1 ((sub_add_cancel b 1).symm ▸ hy)) ⟨i, r, hir⟩
  have : L.IsGE (d - b + 1) := by
    simpa only [sub_sub_eq_add_sub, sub_add_eq_add_sub] using h.isGE hG hL eL hg
  exact subsingleton_hom_of_counterparts U V (d - b) e eL (h.bijective_source hF hG).1
    (h.bijective_window hK).2

end SatakeTheory

end
