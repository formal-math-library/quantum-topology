import Canon.Lemmas.SatakeTheory.Existence.Duals.JoinedValues
import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidJoins
import Canon.Lemmas.SatakeTheory.Existence.Strata.DiagonalSupport
import Canon.Lemmas.SatakeTheory.Existence.Strata.RestrictedArrows

/-!
# Rigidity of joins of values from the strata

Let a functor of one label have values in a category whose fibres are triangulated categories with
strata.  Joins of pairs of its values over two labels are rigid, when no maps go from joins of units
to the objects that are supported on the diagonal and have a value there, nor to their shifts.

## Main results

* `SatakeTheory.OneLabelFunctor.IsValueJoin.transport`: transports of joins of values.
* `SatakeTheory.OneLabelFunctor.isRigid_of_supported`: rigidity over two labels.
-/

universe w v₁ u₁ v₂ u₂ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- Disjoint labels. -/
theorem restrictsTo_separateLabels (n : ℕ) :
    RestrictsTo (separateLabels.{w} n) (0 : Fin 1) ⊥ ⊥ where
  existsUnique b := ⟨b, rfl, fun _ h => Option.some_injective _ h⟩
  surjective _ _ _ i := ⟨i, rfl⟩
  isHecke_eq _ _ _ := rfl
  exists_label := ⟨(0 : Fin 1), rfl, fun _ => Subsingleton.elim (α := Fin 1) _ _,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- One label. -/
theorem restrictsTo_mergeLabels (n : ℕ) :
    RestrictsTo (mergeLabels.{w} n) (0 : Fin 1) ⊤ ⊤ where
  existsUnique b := ⟨b, rfl, fun _ h => Option.some_injective _ h⟩
  surjective _ _ _ _ := ⟨(0 : Fin (n + 1)), Subsingleton.elim (α := Fin 1) _ _⟩
  isHecke_eq _ _ _ := rfl
  exists_label := ⟨(0 : Fin 1), rfl, fun _ => Subsingleton.elim (α := Fin 1) _ _,
    fun _ _ => iff_of_true rfl trivial, fun _ _ => iff_of_true trivial trivial⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {hP : HasTuples P}
  {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}
  (M : h.stratification.Realisation P)

namespace OneLabelFunctor

/-- Isomorphic objects are joins of the same values. -/
theorem IsValueJoin.of_iso {p : ℕ} {V : Fin p → C} {X : FactorisationOperad.{w}} {f : steps p ⟶ X}
    {J J' : 𝒳} (hJ : F.IsValueJoin V f J) {i : J ≅ J'} (hi : P.IsHomLift (𝟙 X) i.hom) :
    F.IsValueJoin V f J' := by
  obtain ⟨U, a, hU, ha⟩ := hJ
  exact ⟨U, a ≫ i.hom, hU, isStronglyCocartesian_comp ha (.of_isIso P (𝟙 X) i.hom)
    (Category.comp_id f).symm⟩

/-- Transports of joins of values. -/
theorem IsValueJoin.transport {p : ℕ} {V : Fin p → C} {X Y : FactorisationOperad.{w}}
    {f : steps p ⟶ X} {N : 𝒯 X} (hN : F.IsValueJoin V f ((M.incl X).obj N)) (g : X ⟶ Y) :
    F.IsValueJoin V (f ≫ g) ((M.incl Y).obj ((T g).obj N)) := by
  obtain ⟨U, a, hU, ha⟩ := hN
  exact ⟨U, a ≫ (M.push g).app N, hU,
    isStronglyCocartesian_comp ha (M.isStronglyCocartesian g N) rfl⟩

/-- **Joins of pairs of values are rigid** when there are no maps from joins of units to objects
supported on the diagonal, with a value there, nor to their shifts. -/
theorem isRigid_of_supported [RightRigidCategory C] (hF : F.KeepsUnits hP)
    (hF' : F.KeepsUnitsFirst hP) (H : ∀ {m : ℕ} {f : steps m ⟶ single twoLabels}
      {J G : 𝒯 (single twoLabels)}, F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) →
        ∀ {i j : twoLabels.{w}.Label}, i ≠ j →
          IsSupportedOnDiagonal T (X := single twoLabels) (a := (0 : Fin 1)) i j G → ∀ {W : C}
            (i : F.toFunctor.obj W ≅ (M.incl _).obj ((T (mergeLabels 1)).obj G)),
              P.IsHomLift (𝟙 (steps 1)) i.hom →
                (∀ φ : J ⟶ G, φ = 0) ∧ ∀ φ : J ⟶ G⟦(1 : ℤ)⟧, φ = 0) : F.IsRigid := by
  refine isRigid_of_units hF hF' fun {m f J} hJ {p V g N N' ρ} hN hρ => ?_
  obtain ⟨J₀, α, hα⟩ := M.exists_iso J hJ.obj_eq
  obtain ⟨N₀, β, hβ⟩ := M.exists_iso N hN.obj_eq
  refine M.bijOn_comp hα hβ hρ (h.bijective_map_of_supported (a := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) (restrictsTo_separateLabels 1)
      fun {i j} hij hne {G} hG hG' => ?_)
  rcases hG (mergeLabels 1) (restrictsTo_mergeLabels 1).toIsUnaryMap
    (restrictsTo_mergeLabels 1).exists_isSeparateAt with ⟨⟨θ⟩⟩ | hz
  · obtain ⟨W, i, hi⟩ := ((hN.of_iso hβ).transport M (mergeLabels 1)).exists_iso hP
    have : P.IsHomLift (𝟙 (single oneLabel)) ((M.incl (steps 1)).map θ.inv) := M.isHomLift θ.inv
    exact H (hJ.of_iso hα) hne hG' (i.symm ≪≫ (M.incl _).mapIso θ.symm)
      (isHomLift_comp (inferInstance : P.IsHomLift (𝟙 (single oneLabel)) i.inv) this
        (Category.comp_id _).symm)
  · have : IsZero G := by
      refine h.isZero (a := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
        fun {U r R} hr => ?_
      by_cases hR : R i j
      · have key : ∀ i j x : Fin 2, i ≠ j → x = i ∨ x = j := by decide
        obtain ⟨r', hr', rfl⟩ := (restrictsTo_mergeLabels 1).exists_factor hr (fun {x y} _ => by
          rcases key i j x hne with rfl | rfl <;> rcases key _ _ y hne with rfl | rfl
          exacts [R.refl _, hR, R.symm hR, R.refl _]) le_top
        obtain ⟨ι⟩ := h.nonempty_comp (mergeLabels 1) r'
        exact ((h.isExact hr').isZero hz).of_iso (ι.app G).symm
      · exact hG' hr hR
    exact ⟨fun φ => this.eq_of_tgt _ _, fun φ =>
      ((shiftFunctor _ (1 : ℤ)).map_isZero this).eq_of_tgt _ _⟩

end SatakeTheory.OneLabelFunctor
