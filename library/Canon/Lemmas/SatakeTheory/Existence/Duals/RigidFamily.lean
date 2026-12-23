import Canon.Lemmas.SatakeTheory.Existence.Duals.StrataClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.SplitRigidity

/-!
# Rigidity over all tuples

Let a functor of one label have values in a category whose fibres are triangulated categories with
strata.  Two classes of objects over tuples are rigid: the objects from which maps are determined on
joins of values, and those whose strata belong to a class as in
`SatakeTheory.OneLabelFunctor.IsStratumClass`.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsCoveredByJoins`: maps are determined on joins of values.
* `SatakeTheory.OneLabelFunctor.isRigid_stratification`: rigidity.
* `SatakeTheory.OneLabelFunctor.isClosedOnStrata_hasStrataIn`: the second class is known on strata.
-/

universe w v₁ u₁ v₂ u₂ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {hP : HasTuples P}
  {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}
  {M : h.stratification.Realisation P}

variable (F M) in
/-- Maps out of an object over a tuple, at its colours, are determined on joins of values. -/
def IsCoveredByJoins {X : FactorisationOperad.{w}} (J : 𝒯 X) : Prop :=
  ∀ ⦃d : FactorisationColour.{w}⦄ ⦃g : X ⟶ single d⦄, IsUnaryMap g → ∀ ⦃N : 𝒯 (single d)⦄
    (φ : (T g).obj J ⟶ N), (∀ ⦃p : ℕ⦄ ⦃V : Fin p → C⦄ ⦃f : steps p ⟶ X⦄ ⦃J' : 𝒯 X⦄ (k : J' ⟶ J),
      F.IsValueJoin V f ((M.incl X).obj J') → (T g).map k ≫ φ = 0) → φ = 0

/-- Isomorphic objects are covered alike. -/
theorem IsCoveredByJoins.of_iso {X : FactorisationOperad.{w}} {J J' : 𝒯 X} (i : J ≅ J')
    (hJ : F.IsCoveredByJoins M J) : F.IsCoveredByJoins M J' := fun d g hg N φ hφ => by
  refine (cancel_epi ((T g).map i.hom)).1 ((hJ hg _ fun p V f K k hK => ?_).trans comp_zero.symm)
  rw [← Functor.map_comp_assoc]
  exact hφ _ hK

/-- Transports of covered objects are covered. -/
theorem IsCoveredByJoins.transport {X Y : FactorisationOperad.{w}} {J : 𝒯 X}
    (hJ : F.IsCoveredByJoins M J) {f : X ⟶ Y} (hf : IsUnaryMap f) :
    F.IsCoveredByJoins M ((T f).obj J) := fun d g hg N φ hφ => by
  obtain ⟨i⟩ := h.nonempty_comp f g
  refine (cancel_epi (i.inv.app J)).1 ((hJ (hf.comp hg) _ fun p V f' J' k hJ' => ?_).trans
    comp_zero.symm)
  have := hφ ((T f).map k) (hJ'.transport M f)
  have hn := i.inv.naturality_assoc k φ
  rw [hn]
  exact (congrArg (i.inv.app J' ≫ ·) this).trans comp_zero

variable {𝒮 : ObjectProperty 𝒳} (h𝒮 : F.IsStratumClass hP M 𝒮)

include h𝒮

/-- The class of objects with strata in a class is known on strata. -/
theorem isClosedOnStrata_hasStrataIn :
    h.stratification.IsClosedOnStrata fun _ N => HasStrataIn M 𝒮 N := fun hN hN' U r hr hU => by
  rcases hN' r hr hU with ⟨⟨i⟩⟩ | hz
  · exact h𝒮.of_iso ((M.incl U).mapIso i.symm) (M.isHomLift _) (hN hr hU)
  · exact h𝒮.of_isZero hz

/-- **Joins of values are rigid**: maps from them to objects with strata in a class are known where
all labels are disjoint, and there are none to negative shifts over disjoint labels, as soon as this
is so for joins of units. -/
theorem isRigid_stratification {𝒞 : ∀ X, ObjectProperty (𝒯 X)} (h𝒞 : IsCoaisle T 𝒞)
    (h𝒮𝒞 : ∀ {d : FactorisationColour.{w}}, d.cluster = ⊥ → ∀ {N : 𝒯 (single d)},
      𝒮 ((M.incl _).obj N) → 𝒞 _ N) [RightRigidCategory C] (hF : F.KeepsUnits hP)
    (hF' : F.KeepsUnitsFirst hP) (hs : F.KeepsTriangles hP M)
    (H₀ : ∀ {d : FactorisationColour.{w}}, d.cluster = ⊥ → ∀ {m : ℕ} {f : steps m ⟶ single d}
      {J : 𝒯 (single d)}, F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) →
        ∀ {N : 𝒯 (single d)}, 𝒞 _ N → ∀ φ : J ⟶ N⟦(-1 : ℤ)⟧, φ = 0)
    (H₁ : ∀ {c : FactorisationColour.{w}} {m : ℕ} {f : steps m ⟶ single c} {J : 𝒯 (single c)},
      F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) → ∀ {i j : c.Label}, c.cluster i j →
        i ≠ j → ∀ {G : 𝒯 (single c)}, 𝒞 _ G →
          IsSupportedOnDiagonal T (X := single c) (a := (0 : Fin 1)) i j G → ∀ φ : J ⟶ G, φ = 0) :
    h.stratification.IsRigid (fun _ J => F.IsCoveredByJoins M J) fun _ N => HasStrataIn M 𝒮 N where
  source f hf J hJ := hJ.transport hf
  target f hf N hN := hN.transport h𝒮 hf
  shift N hN := hN.shift h𝒮
  eq_zero_of_isStratum {U} hU {J N} hJ hN φ := by
    obtain ⟨b, hb, hcl⟩ := hU
    obtain ⟨d, rfl⟩ := exists_eq_single hb
    have := M.isStronglyCocartesian (𝟙 (single d)) N
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (single d))
      ((M.push (𝟙 (single d))).app N)
    have hN' : 𝒮 ((M.incl _).obj N) := h𝒮.of_iso (asIso ((M.push (𝟙 (single d))).app N)).symm
      (inferInstance : P.IsHomLift (𝟙 (single d)) (inv ((M.push (𝟙 (single d))).app N)))
      (hN (isUnaryMap_id _) ⟨b, hb, hcl⟩)
    have hT := h.isExact (isUnaryMap_id (single d))
    refine M.map_id_injective ((hJ (isUnaryMap_id _) _ fun p V f J' k hJ' => ?_).trans
      (hT.map_zero _ _).symm)
    exact ((T (𝟙 _)).map_comp k φ).symm.trans ((congrArg (T (𝟙 _)).map
      (hJ'.eq_zero h𝒮 h𝒮𝒞 hF hF' hs hcl (H₀ hcl) hN' (k ≫ φ))).trans (hT.map_zero _ _))
  eq_zero_of_toOpen {X J N} hJ hN φ hφ := by
    have key (a : Fin X.index.card) : ∃ (Y : FactorisationOperad.{w}) (g : X ⟶ Y),
        RestrictsTo g a ⊥ (X.colour a).cluster ∧ (T g).map φ = 0 := by
      obtain ⟨Y, g, s, hs, hg, hsu, hinj, hC⟩ := HasColourStrata.exists_position X a
      obtain ⟨d, rfl⟩ := exists_eq_single hsu
      obtain rfl := Subsingleton.elim (α := Fin 1) 0 s
      refine ⟨_, g, hg, hJ hg.toIsUnaryMap _ fun p V f J' k hJ' => ?_⟩
      have ho : RestrictsTo (h.stratification.toOpen a) a ⊥ ⊥ :=
        (exists_restrictsTo X a le_rfl bot_le).choose_spec.choose_spec
      obtain ⟨o, ho', hgo⟩ := hg.exists_factor ho le_rfl bot_le
      have ho'' : RestrictsTo o (0 : Fin 1) ⊥ ⊥ := hg.of_comp ho' (hgo ▸ ho) hs
        (fun i j => hinj.eq_iff) fun i j => hinj.eq_iff
      refine ((hJ'.transport M g).bijective_map h𝒮 h𝒞 h𝒮𝒞 hF hF' H₁ ho''
        (hN.transport h𝒮 hg.toIsUnaryMap)).1 ?_
      have hφo : (T o).map ((T g).map φ) = 0 :=
        (Stratification.map_comp_eq_zero_iff (S := h.stratification) g o φ).1 (by
          rw [hgo]
          exact hφ a)
      exact ((T o).map_comp _ _).trans ((congrArg (_ ≫ ·) hφo).trans (comp_zero.trans
        ((h.isExact ho').map_zero _ _).symm))
    choose Y g hg hφg using key
    have := h.isEquivalence_pi' hg
    refine (Functor.pi' fun a => T (g a)).map_injective (funext fun a => ?_)
    exact (hφg a).trans ((h.isExact (hg a).toIsUnaryMap).map_zero _ _).symm

end SatakeTheory.OneLabelFunctor
