import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointClasses
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointUnit
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantPullback
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ShiftFillers

/-!
# Prestacks with constant functions

A prestack has constant functions if pullback from the point is bijective on the maps from
connective sheaves to the structure sheaf.  Then the mapping spaces between copies of the structure
sheaf are discrete, and maps between them are seen on every prestack with constant functions over
it.  The property passes along fully faithful pullbacks and along homotopies over a prestack from
which pullback is full, as a line of crystals.

## Main definitions and results

* `SatakeTheory.HasConstantFunctions Y`.
* `SatakeTheory.HasConstantFunctions.of_homotopy`: contractions.
* `SatakeTheory.HasConstantFunctions.exists_filler_mapSpace`: discrete mapping spaces.
* `SatakeTheory.HasConstantFunctions.injective_map`: restriction of maps.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Y Y' Z : Prestack k}

/-- Pullback from the point is bijective on the maps from connective sheaves to the structure
sheaf. -/
def HasConstantFunctions (Y : Prestack k) : Prop :=
  ∀ A, connectiveHo (point k) A →
    Function.Bijective ((sheafPullback (toPoint Y)).map : (A ⟶ Tori.unitSheaf (point k)) → _)

/-- Pullbacks from the point are compatible. -/
theorem sheafPullback_toPoint_comp (f : Y ⟶ Z) :
    sheafPullback (toPoint Z) ⋙ sheafPullback f = sheafPullback (toPoint Y) := by
  rw [← sheafPullback_comp, toPoint_ext (f ≫ toPoint Z) (toPoint Y)]

namespace HasConstantFunctions

/-- Prestacks determined at a point have constant functions. -/
theorem of_isDeterminedAt {x : point k ⟶ Y} (h : Tori.IsDeterminedAt Y fun _ : Unit => x) :
    HasConstantFunctions Y := fun _ hA =>
  bijective_sheafPullback_toPoint_of_isDeterminedAt h hA

/-- Constant functions pass along fully faithful pullbacks. -/
theorem of_fullyFaithful (hZ : HasConstantFunctions Z) (f : Y ⟶ Z) [(sheafPullback f).Full]
    [(sheafPullback f).Faithful] : HasConstantFunctions Y := fun A hA => by
  rw [← sheafPullback_toPoint_comp f]
  exact Function.Bijective.comp (g := (sheafPullback f).map)
    ⟨(sheafPullback f).map_injective, (sheafPullback f).map_surjective⟩ (hZ A hA)

/-- **Constant functions pass along homotopies**: let `h` be a homotopy over `q` from a map through
`Y'` to the identity. -/
theorem of_homotopy (hY' : HasConstantFunctions Y') {q h : Z ⟶ Y} [(sheafPullback q).Full]
    {e₀ e₁ : Y ⟶ Z} {r : Y ⟶ Y'} {j : Y' ⟶ Y} (hq₀ : e₀ ≫ q = 𝟙 Y) (hq₁ : e₁ ≫ q = 𝟙 Y)
    (h₀ : e₀ ≫ h = r ≫ j) (h₁ : e₁ ≫ h = 𝟙 Y) : HasConstantFunctions Y := fun A hA => by
  have hobj {X Y Z : Prestack k} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z} (e : a ≫ b = c) :
      sheafPullback b ⋙ sheafPullback a = sheafPullback c := by rw [← e, sheafPullback_comp]
  have hh := (sheafPullback_toPoint_comp h).trans (sheafPullback_toPoint_comp q).symm
  have hends (f : (sheafPullback (toPoint Y)).obj A ⟶
      (sheafPullback (toPoint Y)).obj (Tori.unitSheaf (point k))) :
      Arrow.mk ((sheafPullback (r ≫ j)).map f) = Arrow.mk f :=
    (arrowMk_map_of_eq (hobj h₀).symm f).trans (arrowMk_map_eq_of_homotopy
      (R := sheafPullback q) (H := sheafPullback h) ((hobj hq₀).trans (sheafPullback_id Y))
      ((hobj hq₁).trans (sheafPullback_id Y)) ((hobj h₁).trans (sheafPullback_id Y))
      (CategoryTheory.Functor.congr_obj hh _) (CategoryTheory.Functor.congr_obj hh _) f)
  have hj := sheafPullback_toPoint_comp j
  refine ⟨fun a b hab => (hY' A hA).1 (Arrow.mk_injective _ _ ?_), fun f => ?_⟩
  · exact (arrowMk_map_of_eq hj.symm a).trans ((congrArg (fun f => Arrow.mk
      ((sheafPullback j).map f)) hab).trans (arrowMk_map_of_eq hj b))
  · obtain ⟨g, hg⟩ := exists_arrowMk_map_eq (sheafPullback (toPoint Y')) (hY' A hA).2
      (CategoryTheory.Functor.congr_obj hj _) (CategoryTheory.Functor.congr_obj hj _)
      ((sheafPullback j).map f)
    exact ⟨g, Arrow.mk_injective _ _
      ((arrowMk_map_of_eq (sheafPullback_toPoint_comp r).symm g).trans
        ((arrowMk_map_congr (sheafPullback r) hg).trans ((arrowMk_map_of_eq (hobj rfl) f).trans
          (hends f))))⟩

/-- **Maps between copies of the structure sheaf are seen on every prestack with constant
functions.** -/
theorem injective_map (hY : HasConstantFunctions Y) (hZ : HasConstantFunctions Z) (f : Z ⟶ Y)
    {A B : qcohHo.obj (op Y)} (a : A ≅ Tori.unitSheaf Y) (b : B ≅ Tori.unitSheaf Y) :
    Function.Injective ((sheafPullback f).map : (A ⟶ B) → _) := fun φ ψ h => by
  have hu : connectiveHo (point k) (Tori.unitSheaf (point k)) := fun y i _ hm =>
    homologyVanishes_structureSheaf_of_neg (point k) y (by lia) i
  have e := (Tori.sheafPullback_unitSheaf (toPoint Y)).symm
  have hex := exists_arrowMk_map_eq (sheafPullback (toPoint Y)) (hY _ hu).2 e e
  have key {c : Tori.unitSheaf (point k) ⟶ Tori.unitSheaf (point k)}
      {φ : Tori.unitSheaf Y ⟶ Tori.unitSheaf Y}
      (hc : Arrow.mk ((sheafPullback (toPoint Y)).map c) = Arrow.mk φ) :
      Arrow.mk ((sheafPullback (toPoint Z)).map c) = Arrow.mk ((sheafPullback f).map φ) :=
    (arrowMk_map_of_eq (sheafPullback_toPoint_comp f).symm c).trans
      (arrowMk_map_congr (sheafPullback f) hc)
  obtain ⟨c, hc⟩ := hex (a.inv ≫ φ ≫ b.hom)
  obtain ⟨d, hd⟩ := hex (a.inv ≫ ψ ≫ b.hom)
  obtain rfl : c = d := (hZ _ hu).1 (Arrow.mk_injective _ _ ((key hc).trans (Eq.trans
    (by simp only [Functor.map_comp, h]) (key hd).symm)))
  exact (cancel_mono b.hom).1 ((cancel_epi a.inv).1 (Arrow.mk_injective _ _ (hc.symm.trans hd)))

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves
  RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves

/-- The structure sheaf has no maps to its negative shifts. -/
theorem eq_zero_of_shift (h : HasConstantFunctions Y) {m : ℤ} (hm : m < 0)
    (e : unitSheaf Y ⟶ (unitSheaf Y)⟦m⟧) : e = 0 := by
  have := RK1.additive_hoPullback (toPoint Y)
  obtain ⟨i⟩ := RK1.nonempty_iso_hoPullback_shift (toPoint Y) (-m)
  let c := (shiftFunctorCompIsoId (hoFunctor.obj (QCoh Y : SSet.{u + 1})) m (-m)
    (add_neg_cancel m)).app (unitSheaf Y)
  let j := eqToIso (hoPullback_obj_unitSheaf (toPoint Y))
  obtain ⟨a, ha⟩ : ∃ a : (unitSheaf (point k))⟦-m⟧ ⟶ unitSheaf (point k),
      (hoPullback (toPoint Y)).map a = i.hom ≫ e⟦-m⟧' ≫ c.hom ≫ j.inv :=
    (h _ (connectiveHo_shift_structureSheaf
      (suspensionShiftIso (isStableCategory_qcoh _)) (by omega))).2 _
  have ha₀ : a = 0 := (shiftFunctor _ m).map_injective ((cancel_epi ((shiftFunctorCompIsoId _ (-m) m
    (neg_add_cancel m)).inv.app _)).1 ((RK1.eq_zero_of_hom_unit_shift_point k m hm.ne _).trans (by
      rw [Functor.map_zero, Limits.comp_zero])))
  rw [ha₀, Functor.map_zero] at ha
  refine (shiftFunctor _ (-m)).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi i.hom, ← cancel_mono (c.hom ≫ j.inv), Category.assoc, ← ha,
    Limits.comp_zero, Limits.zero_comp]

/-- **Mapping spaces between copies of the structure sheaf are discrete.** -/
theorem exists_filler_mapSpace (h : HasConstantFunctions Y)
    {A B : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hA : Nonempty (hoObj A ≅ unitSheaf Y))
    (hB : Nonempty (hoObj B ≅ unitSheaf Y)) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u + 1}) ⟶ SSet.mapSpace _ A B) :
    ∃ σ : Δ[n + 2] ⟶ _, ∂Δ[n + 2].ι ≫ σ = β :=
  exists_filler_mapSpace_of_shift (isStableCategory_qcoh Y) (isEquivalence_of_isIso (𝟙 _))
    (suspensionShiftIso (isStableCategory_qcoh Y)) (K := unitSheaf Y) (L := unitSheaf Y)
    (fun _ hm => ⟨fun a b => (h.eq_zero_of_shift hm a).trans (h.eq_zero_of_shift hm b).symm⟩)
    hA hB n β

end HasConstantFunctions

end SatakeTheory

end
