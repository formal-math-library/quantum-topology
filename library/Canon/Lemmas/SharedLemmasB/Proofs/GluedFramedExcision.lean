import Canon.FactorizationHomology.FramedExcision
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Comparison

/-!
# Excision on manifolds glued from disks and on manifolds with framings

`FurtherTheory.IsGluedExcisive` is excision on all manifolds glued from disks,
`FactorizationHomology.IsFramedExcisive` excision on manifolds that have a finite good cover and a
framing of some kind. Where no framing is asked they agree in the dimensions in which the two
kinds of manifolds are the same, and there a theory of the first kind gives one for every kind of
framing.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat FactorizationHomology
  FurtherTheory

namespace SharedLemmasB.GluedExcision

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- Excision restricts to manifolds with framings of any kind. -/
theorem isFramedExcisive_comp {F : MfldOp.{u} n ⟶ V} (h : IsExcisive n q F) {D : SSet.{u + 1}}
    {p : D ⟶ NFin.{u + 1}} {π : D ⟶ MfldOp.{u} n} (hπ : IsFramingTheory n p π) :
    IsFramedExcisive n p π q hπ (π ≫ F) := by
  refine ⟨⟨by rw [Category.assoc, h.1.1, hπ.2.choose.1], fun e he =>
    h.1.2 _ (hπ.2.choose.2 e he)⟩, fun M Mf _ f hf h₁ h₂ h₀ L hL => ?_⟩
  obtain ⟨k, x, hk, hx⟩ := h.2 M f hf h₁ h₂ h₀
  exact ⟨k, x, hk.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ F) hL.1.symm).trans (Category.assoc _ _ _))), hx⟩

/-- Without framings excision on framed manifolds is excision. -/
theorem isFramedExcisive_id_iff (hπ : IsFramingTheory n (MfldOp.proj.{u} n) (𝟙 _))
    {F : MfldOp.{u} n ⟶ V} :
    IsFramedExcisive n (MfldOp.proj n) (𝟙 _) q hπ F ↔ IsExcisive n q F := by
  refine ⟨fun h => ⟨h.1, fun M f hf h₁ h₂ h₀ => ?_⟩, fun h => ?_⟩
  · obtain ⟨k, x, hk, hx⟩ := h.2 M (MfldOp.pt M) rfl f hf h₁ h₂ h₀
      (nerveCocone (IsExcisive.preimageCocone n f) ≫ MfldOp.ofNerve n)
      ⟨Category.comp_id _, by rw [ι₁_nerveCocone_assoc]; exact const_comp _ _⟩
    exact ⟨k, x, hk.trans (Category.assoc _ _ _), hx⟩
  · simpa only [Category.id_comp] using isFramedExcisive_comp h hπ

/-- In the dimensions zero and one a functor on the manifolds glued from disks satisfies excision
exactly when it satisfies excision on manifolds with the framings that are no datum, and then it
does so on manifolds with framings of any kind. -/
theorem exists_iso_isFramedExcisive_iff (hn : n ≤ 1) :
    ∃ φ : MfldOp.{u} n ≅ (GluedMfldOp.{u} n).1, φ.hom ≫ (GluedMfldOp n).2 = MfldOp.proj n ∧
      ∀ F : (GluedMfldOp.{u} n).1 ⟶ V,
        (∀ hπ, IsFramedExcisive n (MfldOp.proj n) (𝟙 _) q hπ (φ.hom ≫ F) ↔
          IsGluedExcisive n q F) ∧
        (IsGluedExcisive n q F → ∀ {D : SSet.{u + 1}} {p : D ⟶ NFin.{u + 1}}
          {π : D ⟶ MfldOp.{u} n} (hπ : IsFramingTheory n p π),
          IsFramedExcisive n p π q hπ (π ≫ φ.hom ≫ F)) :=
  ⟨gluedMfldIso hn, gluedMfldIso_hom_comp hn, fun _ =>
    ⟨fun hπ => (isFramedExcisive_id_iff hπ).trans (isExcisive_comp_iff_isGluedExcisive hn),
      fun h _ _ _ hπ => isFramedExcisive_comp
        ((isExcisive_comp_iff_isGluedExcisive hn).2 h) hπ⟩⟩

end SharedLemmasB.GluedExcision
