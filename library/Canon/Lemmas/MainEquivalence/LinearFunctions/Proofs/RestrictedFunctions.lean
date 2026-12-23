import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.CoveredFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.MarkedColours

/-!
# Restriction of functions in steps

Functions on a prestack, linear in a sheaf on its base, restrict to prestacks over the base and to
base changes.  Restrictions in two steps are restrictions in one step.

## Implementation notes

The kernel is slow to compare identifications of inverse images of sheaves, so they are variables in
some of the statements.

## Main definition

* `MainEquivalence.restrictFunctionsOver`: restriction to a prestack over the same base.

## Main results

* `MainEquivalence.IsSymmetricAlgebra.restrictFunctionsOver`: symmetric algebras restrict.
* `MainEquivalence.restrictFunctions_restrictFunctionsOver`,
  `MainEquivalence.restrictFunctions_restrictFunctions`: restriction in two steps.
* `MainEquivalence.eq_of_map_comp_restrictFunctions`: functions linear in a homology.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

/-- Maps to the unit, under two monoidal functors. -/
theorem eqToHom_comp_map_η {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] {F : C ⥤ D} [F.Monoidal]
    {G : D ⥤ E} [G.Monoidal] {H : C ⥤ E} [H.Monoidal] (d : F ⋙ G ≅ H) [NatTrans.IsMonoidal d.hom]
    (hd : ∀ A, ∃ h, d.hom.app A = eqToHom h) {A : C} {α : A ⟶ 𝟙_ C} {B : E} {B' : D}
    {hB' : B' = F.obj A} {x : B' ⟶ 𝟙_ D} (hx : x = eqToHom hB' ≫ F.map α ≫ η F)
    (h : B = G.obj B') (hB : B = H.obj A) :
    eqToHom h ≫ G.map x ≫ η G = eqToHom hB ≫ H.map α ≫ η H :=
  hx ▸ (map_comp_η_of_comp d hd α hB hB' h).symm

variable {k : Type u} [Field k] [CharZero k]

section Over

variable {W V Y : Prestack k} {c : W ⟶ V} {v : V ⟶ Y} {l : W ⟶ Y} (hc : c ≫ v = l)
  {M b : sheafColours Y} {α : (colourPullback v).obj M ⟶ 𝟙_ _}
  {β : (colourPullback v).obj b ⟶ 𝟙_ _}

/-- **Restriction of functions** to a prestack over the same base. -/
def restrictFunctionsOver (α : (colourPullback v).obj M ⟶ 𝟙_ _) : (colourPullback l).obj M ⟶ 𝟙_ _ :=
  eqToHom (colourPullback_obj_of_comp hc M) ≫ (colourPullback c).map α ≫ η (colourPullback c)

theorem restrictFunctionsOver_eq (α : (colourPullback v).obj M ⟶ 𝟙_ _)
    (h : (colourPullback l).obj M = (colourPullback c).obj ((colourPullback v).obj M)) :
    restrictFunctionsOver hc α = eqToHom h ≫ (colourPullback c).map α ≫ η (colourPullback c) :=
  rfl

/-- **Symmetric algebras restrict** to prestacks over the same base. -/
theorem IsSymmetricAlgebra.restrictFunctionsOver (h : IsSymmetricAlgebra (colourPullback v) α β) :
    IsSymmetricAlgebra (colourPullback l) (restrictFunctionsOver hc α)
      (restrictFunctionsOver hc β) := by
  subst hc
  obtain ⟨e, he, he'⟩ := exists_colourPullback_comp c v
  have h₁ {M} (α : (colourPullback v).obj M ⟶ 𝟙_ _) :
      MainEquivalence.restrictFunctionsOver rfl α =
        e.inv.app M ≫ (colourPullback c).map α ≫ η (colourPullback c) := by
    have h : e.inv.app M = eqToHom (colourPullback_obj_of_comp rfl M) := by
      obtain ⟨p, hp⟩ := he' M
      rw [← cancel_epi (e.hom.app M), Iso.hom_inv_id_app, hp]
      simp
    rw [h]
    rfl
  obtain ⟨w, hw, hw'⟩ := h
  refine ⟨w, fun m => ?_, hw'⟩
  rw [h₁, h₁, app_comp_functionPower e.inv, functionPower_comp, ← hw, Functor.map_comp,
    Category.assoc]
  exact e.inv.naturality_assoc (w m) _

variable {P T : Prestack k} {q : P ⟶ Y} {p : T ⟶ P} {a : T ⟶ W} (w : a ≫ l = p ≫ q)

/-- Maps to the unit, restricted in two steps. -/
theorem eqToHom_comp_map_of_eq {A : sheafColours V} {α : A ⟶ 𝟙_ _} {B' : sheafColours W}
    {B : sheafColours T} {h' : B' = (colourPullback c).obj A} {x : B' ⟶ 𝟙_ _}
    (hx : x = eqToHom h' ≫ (colourPullback c).map α ≫ η (colourPullback c))
    (h : B = (colourPullback a).obj B') (h₁ : B = (colourPullback (a ≫ c)).obj A) :
    eqToHom h ≫ (colourPullback a).map x ≫ η (colourPullback a) =
      eqToHom h₁ ≫ (colourPullback (a ≫ c)).map α ≫ η (colourPullback (a ≫ c)) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_comp a c
  exact eqToHom_comp_map_η e he hx h h₁

/-- Restriction to a prestack over the base, and then along a square. -/
theorem restrictFunctions_restrictFunctionsOver {d : T ⟶ V} (hd : a ≫ c = d) (w' : d ≫ v = p ≫ q)
    (α : (colourPullback v).obj M ⟶ 𝟙_ _) :
    restrictFunctions w (restrictFunctionsOver hc α) = restrictFunctions w' α := by
  subst hd
  have h : (colourPullback p).obj ((colourPullback q).obj M) =
      (colourPullback a).obj ((colourPullback l).obj M) := (colourPullback_obj_eq w M).symm
  have h₁ : (colourPullback p).obj ((colourPullback q).obj M) =
      (colourPullback (a ≫ c)).obj ((colourPullback v).obj M) := (colourPullback_obj_eq w' M).symm
  exact (restrictFunctions_eq w _ h).trans ((eqToHom_comp_map_of_eq
    (restrictFunctionsOver_eq hc α (colourPullback_obj_of_comp hc M)) h h₁).trans
      (restrictFunctions_eq w' _ h₁).symm)

end Over

section Squares

variable {P C S S' : Prestack k} {q : P ⟶ C} {r : S ⟶ C} {p : S' ⟶ P} {a : S' ⟶ S}
  (w : a ≫ r = p ≫ q)

/-- Restriction of functions is natural in the sheaf. -/
theorem restrictFunctions_map_comp {M M' : sheafColours C} (u : M ⟶ M')
    (y : (colourPullback r).obj M' ⟶ 𝟙_ _) :
    restrictFunctions w ((colourPullback r).map u ≫ y) =
      (colourPullback p).map ((colourPullback q).map u) ≫ restrictFunctions w y := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  refine (inv_app_comp_eq_restrictFunctions w he _).symm.trans (Eq.trans ?_
    (congrArg ((colourPullback p).map ((colourPullback q).map u) ≫ ·)
      (inv_app_comp_eq_restrictFunctions w he y)))
  rw [Functor.map_comp, Category.assoc]
  exact (e.inv.naturality_assoc u _).symm

/-- **Functions linear in a homology** are determined on the fibre product. -/
theorem eq_of_map_comp_restrictFunctions {L : sheafColours P} {M : sheafColours C}
    (hq : IsUniversallyLeftAdjointable q) (hq' : SSet.leftFibrations (Hom.points q))
    (sq : IsPullback (Hom.points p) (Hom.points a) (Hom.points q) (Hom.points r))
    {m : L ⟶ (colourPullback q).obj M} (hm : (colourPullback q).IsUniversalArrowTo m)
    {x y : (colourPullback r).obj M ⟶ 𝟙_ _}
    (h : (colourPullback p).map m ≫ restrictFunctions w x =
      (colourPullback p).map m ≫ restrictFunctions w y) : x = y := by
  refine (isUniversalArrowTo_restrictArrow_colourPullback hq hq' sq w.symm hm _).1
    ((cancel_mono (η (colourPullback a))).1 ?_)
  have h₁ : (colourPullback p).obj ((colourPullback q).obj M) =
      (colourPullback a).obj ((colourPullback r).obj M) := (colourPullback_obj_eq w M).symm
  have h₂ (x : (colourPullback r).obj M ⟶ 𝟙_ _) :
      (SatakeTheory.MainEquivalence.restrictArrow (colourPullback p) (colourPullback_square w.symm)
        m ≫ (colourPullback a).map x) ≫ η (colourPullback a) =
          (colourPullback p).map m ≫ restrictFunctions w x := by
    refine Eq.trans ?_ (congrArg ((colourPullback p).map m ≫ ·) (restrictFunctions_eq w x h₁).symm)
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  exact (h₂ x).trans (h.trans (h₂ y).symm)

variable {S₀ T₀ : Prestack k} {s : C ⟶ S₀} {s' : P ⟶ S₀} {l : T₀ ⟶ S₀} {t : S ⟶ T₀}
  (w₀ : t ≫ l = r ≫ s) (w₁ : (a ≫ t) ≫ l = p ≫ s') {E : sheafColours S₀}
  (γ : (colourPullback l).obj E ⟶ 𝟙_ _)

/-- Restriction along a square, for an identification of the sheaf. -/
theorem eqToHom_comp_map_eq_restrictFunctions {M : sheafColours P}
    (h : (colourPullback p).obj M = (colourPullback (a ≫ t)).obj ((colourPullback l).obj E))
    (h' : M = (colourPullback s').obj E) :
    eqToHom h ≫ (colourPullback (a ≫ t)).map γ ≫ η (colourPullback (a ≫ t)) =
      (colourPullback p).map (eqToHom h') ≫ restrictFunctions w₁ γ := by
  subst h'
  exact (restrictFunctions_eq w₁ γ h).symm.trans (by simp)

/-- **Restriction along two squares.** -/
theorem restrictFunctions_restrictFunctions
    (h : (colourPullback q).obj ((colourPullback s).obj E) = (colourPullback s').obj E) :
    restrictFunctions w (restrictFunctions w₀ γ) =
      (colourPullback p).map (eqToHom h) ≫ restrictFunctions w₁ γ := by
  have h₁ : (colourPullback p).obj ((colourPullback q).obj ((colourPullback s).obj E)) =
      (colourPullback a).obj ((colourPullback r).obj ((colourPullback s).obj E)) :=
    (colourPullback_obj_eq w _).symm
  have h₂ : (colourPullback r).obj ((colourPullback s).obj E) =
      (colourPullback t).obj ((colourPullback l).obj E) := (colourPullback_obj_eq w₀ E).symm
  have h₃ : (colourPullback p).obj ((colourPullback q).obj ((colourPullback s).obj E)) =
      (colourPullback (a ≫ t)).obj ((colourPullback l).obj E) :=
    (congrArg (colourPullback p).obj h).trans (colourPullback_obj_eq w₁ E).symm
  exact ((restrictFunctions_eq w _ h₁).trans (eqToHom_comp_map_of_eq (restrictFunctions_eq w₀ γ h₂)
    h₁ h₃)).trans (eqToHom_comp_map_eq_restrictFunctions w₁ γ h₃ h)

end Squares

end MainEquivalence

end
