import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence

/-!
# Families of maps on slices

Let `p : A ⥤ S` restrict sheaves to a slice.  If maps out of `R N` are families of maps between
restrictions to points of the slice, and these points are translates of one chart, then maps out of
the value of `T N` at the chart are families of maps out of the values of the translates.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_map_of_slice`: maps at the chart are families.
-/

open CategoryTheory Category

namespace SatakeTheory.MainEquivalence

variable {A B C S V Ξ : Type*} {D : Ξ → Type*} [Category* A] [Category* B] [Category* C]
  [Category* S] [Category* V] [∀ ξ, Category* (D ξ)] {T : B ⥤ A} {t : Ξ → A ⥤ A} {U : A ⥤ C}
  {R : B ⥤ V} {p : A ⥤ S} {m : V ⥤ S} {q : ∀ ξ, S ⥤ D ξ} {r : ∀ ξ, D ξ ⥤ C} {s : S ⥤ C}
  [(m ⋙ s).IsEquivalence] [∀ ξ, (r ξ).Full] [∀ ξ, (r ξ).Faithful] {T' : Ξ → B ⥤ A}
  {m' : V ⥤ C} {r' : Ξ → V ⥤ C}

/-- **Maps at a chart are families of maps at its translates**, when this is so on the slice. -/
theorem existsUnique_map_of_slice (h₁ : T ⋙ p = R ⋙ m) (h₂ : p ⋙ s = U)
    (h₃ : ∀ ξ, (p ⋙ q ξ) ⋙ r ξ = t ξ ⋙ U) (h₄ : m ⋙ s = m')
    (h₅ : ∀ ξ, (m ⋙ q ξ) ⋙ r ξ = r' ξ) (κ : ∀ ξ, m' ⟶ r' ξ) [∀ ξ, IsIso (κ ξ)]
    (h₆ : ∀ ξ, T ⋙ t ξ = T' ξ) (ν : ∀ ξ, T ⟶ T' ξ) [∀ ξ, IsIso (ν ξ)] {M : A} {N : B}
    (hν : ∀ ξ, (κ ξ).app (R.obj N) ≍ U.map ((ν ξ).app N)) {v : M ⟶ T.obj N} {Γ : Type*}
    {ρ : Γ → (M ⟶ M)} (H : ∀ (L : V) (h : ∀ ξ, (q ξ).obj (p.obj M) ⟶ (q ξ).obj (m.obj L)),
      (∀ ξ z, (q ξ).map (p.map (ρ z)) ≫ h ξ = h ξ) → ∃! α : R.obj N ⟶ L, ∀ ξ,
        (q ξ).map (p.map v ≫ eqToHom (Functor.congr_obj h₁ N) ≫ m.map α) = h ξ)
    (L : C) (h : ∀ ξ, U.obj ((t ξ).obj M) ⟶ L)
    (hh : ∀ ξ z, U.map ((t ξ).map (ρ z)) ≫ h ξ = h ξ) :
    ∃! α : U.obj (T.obj N) ⟶ L, ∀ ξ, U.map ((t ξ).map v ≫
      (eqToIso (h₆ ξ) ≪≫ (asIso (ν ξ)).symm).hom.app N) ≫ α = h ξ := by
  subst h₂ h₄
  obtain rfl := funext h₅
  obtain rfl := funext h₆
  let E := m ⋙ s
  let L' := E.objPreimage L
  let e : E.obj L' ≅ L := E.objObjPreimageIso L
  let w : s.obj (p.obj (T.obj N)) ≅ E.obj (R.obj N) := s.mapIso (eqToIso (Functor.congr_obj h₁ N))
  let u (ξ : Ξ) : (p ⋙ q ξ) ⋙ r ξ ≅ t ξ ⋙ p ⋙ s := eqToIso (h₃ ξ)
  let h' (ξ : Ξ) : (q ξ).obj (p.obj M) ⟶ (q ξ).obj (m.obj L') :=
    (r ξ).preimage ((u ξ).hom.app M ≫ h ξ ≫ e.inv ≫ (κ ξ).app L')
  have hr (ξ : Ξ) : (r ξ).map (h' ξ) = (u ξ).hom.app M ≫ h ξ ≫ e.inv ≫ (κ ξ).app L' :=
    (r ξ).map_preimage _
  have hw (ξ : Ξ) : (r ξ).map ((q ξ).map (eqToHom (Functor.congr_obj h₁ N))) =
      (u ξ).hom.app (T.obj N) ≫ s.map (p.map (inv ((ν ξ).app N))) ≫ w.hom ≫
        (κ ξ).app (R.obj N) := by
    have e := (Functor.congr_obj h₁ N).symm
    rw [(conj_eqToHom_iff_heq _ _ (congrArg s.obj e) ((congrArg (fun x => (r ξ).obj ((q ξ).obj x))
      e).trans (Functor.congr_obj (h₃ ξ) (T.obj N)))).2 (hν ξ)]
    simp [u, w, eqToHom_map]
  have key (α : R.obj N ⟶ L') (ξ : Ξ) :
      (q ξ).map (p.map v ≫ eqToHom (Functor.congr_obj h₁ N) ≫ m.map α) = h' ξ ↔
        s.map (p.map ((t ξ).map v ≫ inv ((ν ξ).app N))) ≫ w.hom ≫ E.map α ≫ e.hom = h ξ := by
    have hκ : (κ ξ).app (R.obj N) ≫ (r ξ).map ((q ξ).map (m.map α)) =
      E.map α ≫ (κ ξ).app L' := ((κ ξ).naturality α).symm
    have hv {Z : C} (f : s.obj (p.obj ((t ξ).obj (T.obj N))) ⟶ Z) :
        (r ξ).map ((q ξ).map (p.map v)) ≫ (u ξ).hom.app (T.obj N) ≫ f =
          (u ξ).hom.app M ≫ s.map (p.map ((t ξ).map v)) ≫ f := (u ξ).hom.naturality_assoc v f
    rw [← (r ξ).map_injective.eq_iff, hr]
    simp only [Functor.map_comp, hw, assoc, hκ, hv]
    rw [cancel_epi, ← cancel_mono (inv ((κ ξ).app L') ≫ e.hom)]
    simp only [assoc, IsIso.hom_inv_id_assoc, Iso.inv_hom_id, comp_id]
  obtain ⟨α, hα, hu⟩ := H L' h' fun ξ z => (r ξ).map_injective (by
    rw [Functor.map_comp, hr]
    exact ((u ξ).hom.naturality_assoc (ρ z) _).trans
      (congrArg ((u ξ).hom.app M ≫ ·) (by
        have := hh ξ z
        dsimp at this ⊢
        rw [reassoc_of% this])))
  simp only [eqToIso_refl, Iso.refl_trans, Iso.symm_hom, asIso_inv, NatIso.isIso_inv_app]
  refine ⟨w.hom ≫ E.map α ≫ e.hom, fun ξ => (key α ξ).1 (hα ξ), fun β hβ => ?_⟩
  obtain ⟨β, rfl⟩ : ∃ β' : R.obj N ⟶ L', w.hom ≫ E.map β' ≫ e.hom = β :=
    ⟨E.preimage (w.inv ≫ β ≫ e.inv), by simp⟩
  rw [hu β fun ξ => (key β ξ).2 (hβ ξ)]

end SatakeTheory.MainEquivalence
