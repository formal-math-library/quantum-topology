import Canon.InfinityCat.LeftOrthogonal
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.SatakeTheory.CrystalMaps.FieldSums

/-!
# Left orthogonals and sums of desuspensions

Let a class of objects of a stable infinity-category be closed under sums and loops.  Then its left
orthogonal has no maps to sums of desuspensions of a member, as such a sum is a loop of a member.

## Main results

* `SatakeTheory.subsingleton_hom_of_isColimit_desuspensions`.
-/

universe w u

open CategoryTheory Limits SSet Simplicial InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory

variable {C : SSet.{u}} {𝒩 : Set (C _⦋0⦌)}
  (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension C N' N → N' ∈ 𝒩) {M N : C _⦋0⦌} (hN : N ∈ 𝒩)
  [HasShift (hoFunctor.obj C) ℤ]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (hC : IsStableCategory C)

include hloop hN φ hC

/-- The desuspensions of a member are members. -/
theorem exists_mem_iso_shift_neg (m : ℕ) :
    ∃ N' ∈ 𝒩, Nonempty ((hoObj N)⟦-(m : ℤ)⟧ ≅ hoObj N') := by
  induction m with
  | zero => exact ⟨N, hN, ⟨(shiftFunctorZero' _ _ (by simp)).app _⟩⟩
  | succ m ih =>
    obtain ⟨N', hN', ⟨e⟩⟩ := ih
    obtain ⟨w, hw⟩ := exists_isSuspension_to hC N'
    obtain ⟨a⟩ := nonempty_shift_iso_of_isSuspension φ hw
    exact ⟨w, hloop _ _ hN' hw,
      ⟨(shiftFunctorAdd' _ (-(m : ℤ)) (-1) _ (by push_cast; ring)).app _ ≪≫
        (shiftFunctor _ (-1 : ℤ)).mapIso (e ≪≫ a.symm) ≪≫
          (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (add_neg_cancel 1)).app _⟩⟩

/-- **The left orthogonal has no maps to sums of desuspensions.** -/
theorem subsingleton_hom_of_isColimit_desuspensions {J : Type w}
    (hsum : ∀ (N : J → C _⦋0⦌) (N' : C _⦋0⦌), (∀ j, N j ∈ 𝒩) →
      (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N', Nonempty (IsColimit (Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    (hM : M ∈ leftOrthogonal C 𝒩) {n : J → ℤ} (hn : ∀ j, n j < 0) {T : hoFunctor.obj C}
    {i : ∀ j, (hoObj N)⟦n j⟧ ⟶ T} (hi : IsColimit (Cofan.mk T i)) :
    Subsingleton (hoObj M ⟶ T) := by
  have key : ∀ j, ∃ N' ∈ 𝒩, Nonempty (hoObj N' ≅ (hoObj N)⟦n j⟧⟦(1 : ℤ)⟧) := fun j => by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n j + 1 = -(m : ℤ) := ⟨(-(n j + 1)).toNat, by have := hn j; lia⟩
    obtain ⟨N', hN', ⟨e⟩⟩ := exists_mem_iso_shift_neg hloop hN φ hC m
    exact ⟨N', hN', ⟨e.symm ≪≫ (shiftFunctorAdd' _ (n j) 1 _ hm).app _⟩⟩
  choose N' hN' e using key
  obtain ⟨T', hT'⟩ : ∃ T' : C _⦋0⦌, hoObj T' = T⟦(1 : ℤ)⟧ := ⟨(T⟦(1 : ℤ)⟧).as.as, rfl⟩
  obtain ⟨w, hw⟩ := exists_isSuspension_to hC T'
  obtain ⟨a⟩ := nonempty_shift_iso_of_isSuspension φ hw
  have h : ∃ c : ∀ j, hoObj (N' j) ⟶ T⟦(1 : ℤ)⟧, Nonempty (IsColimit (Cofan.mk (T⟦(1 : ℤ)⟧) c)) :=
    ⟨_, nonempty_isColimit_cofan_of_iso (fun j => (e j).some)
      (isColimitCofanMkObjOfIsColimit (shiftFunctor _ (1 : ℤ)) _ i hi)⟩
  rw [← hT'] at h
  have := hM T' (hsum N' T' hN' h) w hw
  exact (Iso.homCongr (Iso.refl _) ((shiftFunctor _ (1 : ℤ)).preimageIso
    (eqToIso hT'.symm ≪≫ a.symm))).subsingleton

/-- The same through an equivalence that commutes with shifts. -/
theorem subsingleton_hom_of_isColimit_desuspensions_of_isEquivalence {D : Type*} [Category* D]
    [HasShift D ℤ] (E : hoFunctor.obj C ⥤ D) [E.IsEquivalence] [E.CommShift ℤ] {J : Type w}
    (hsum : ∀ (N : J → C _⦋0⦌) (N' : C _⦋0⦌), (∀ j, N j ∈ 𝒩) →
      (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N', Nonempty (IsColimit (Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    (hM : M ∈ leftOrthogonal C 𝒩) {X : D} (e : E.obj (hoObj N) ≅ X) {n : J → ℤ}
    (hn : ∀ j, n j < 0) {T : D} {i : ∀ j, X⟦n j⟧ ⟶ T} (hi : IsColimit (Cofan.mk T i)) :
    Subsingleton (E.obj (hoObj M) ⟶ T) := by
  obtain ⟨h⟩ := nonempty_isColimit_cofan_of_iso (fun j => E.preimageIso
    ((E.commShiftIso (n j)).app (hoObj N) ≪≫ (shiftFunctor D (n j)).mapIso e ≪≫
      (E.asEquivalence.counitIso.app _).symm)) (isColimitCofanMkObjOfIsColimit E.inv _ i hi)
  have : Subsingleton (hoObj M ⟶ E.asEquivalence.inverse.obj T) :=
    subsingleton_hom_of_isColimit_desuspensions hloop hN φ hC hsum hM hn h
  exact (E.asEquivalence.toAdjunction.homEquiv _ _).subsingleton

end SatakeTheory

end
