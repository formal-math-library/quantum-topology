import Canon.Lemmas.SatakeTheory.Existence.Duals.FullFunctor
import Canon.Lemmas.SatakeTheory.Existence.Duals.FullyFaithful
import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidFamily
import Canon.Lemmas.SatakeTheory.Existence.Strata.FullStrata

/-!
# Rigidity of joins of values in a class of objects

Let the values of a functor of one label belong to a class of objects as in
`SatakeTheory.IsTupleClass` and `SatakeTheory.IsStrataClass`.  Joins of values are rigid as soon as
units can be dropped from the objects of this class.

## Main results

* `SatakeTheory.OneLabelFunctor.isFullyFaithful_of_mem`: full faithfulness.
* `SatakeTheory.OneLabelFunctor.isRigid_pair_of_mem`: rigidity over two labels.
* `SatakeTheory.OneLabelFunctor.isRigid_of_mem`: rigidity over all tuples.
-/

universe w v₁ u₁ v₂ u₂ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}

section

variable {𝒬 : ∀ X, ObjectProperty (𝒯 X)} [∀ X, (𝒬 X).IsTriangulated] (h𝒬 : IsStrataClass T 𝒬)

/-- Objects of the subcategories that are supported on a diagonal. -/
theorem isSupportedOnDiagonal_restrict_iff {X : FactorisationOperad.{w}} {a : Fin X.index.card}
    {i j : (X.colour a).Label} {G : (𝒬 X).FullSubcategory} :
    IsSupportedOnDiagonal (fun {X Y} => h𝒬.restrict (X := X) (Y := Y)) i j G ↔
      IsSupportedOnDiagonal T i j G.obj :=
  ⟨fun h _ _ _ _ hr hC => isZero_full_iff.1 (h hr hC),
    fun h _ _ _ _ hr hC => isZero_full_iff.2 (h hr hC)⟩

/-- A class of objects determined by the strata, in the subcategories. -/
theorem IsCoaisle.restrict {𝒞 : ∀ X, ObjectProperty (𝒯 X)} (h𝒞 : IsCoaisle T 𝒞) :
    IsCoaisle (fun {X Y} => h𝒬.restrict (X := X) (Y := Y))
      fun X => (𝒞 X).inverseImage (𝒬 X).ι where
  of_isZero hA := h𝒞.of_isZero (isZero_full_iff.1 hA)
  of_triangle {X A B D f g δ} hT hA hD := by
    obtain ⟨δ', h'⟩ := isExactFunctor_ι (𝒬 X) _ hT
    exact h𝒞.of_triangle h' hA hD
  shift {X A} hA := h𝒞.of_iso (((𝒬 X).ι.commShiftIso (-1 : ℤ)).app A).symm (h𝒞.shift hA)
  of_diagonal {X Y a} ha {i j} hij hne {e} he {G} hG hG' :=
    h𝒞.of_iso (((𝒬 X).ι.commShiftIso (1 : ℤ)).app G).symm (h𝒞.of_diagonal ha hij hne he
      ((isSupportedOnDiagonal_restrict_iff h𝒬).1 hG) hG')
  of_open {X U a} ha {o} ho {G} hG hG' := h𝒞.of_open ha ho (fun hij hne hf => isZero_full_iff.1
    (hG hij hne hf)) hG'

end

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {hP : HasTuples P}
  {M : h.stratification.Realisation P} {𝒬 : ObjectProperty 𝒳}
  [∀ X, (𝒬.inverseImage (M.incl X)).IsTriangulated] (h𝒬 : IsTupleClass P 𝒬)
  (hF𝒬 : ∀ V, 𝒬 (F.toFunctor.obj V))
  (h𝒬' : IsStrataClass T fun X => 𝒬.inverseImage (M.incl X))

/-- A class of strata, in the full subcategory. -/
theorem IsStratumClass.full {𝒮 : ObjectProperty 𝒳} (h𝒮 : F.IsStratumClass hP M 𝒮) :
    (F.full h𝒬 hF𝒬).IsStratumClass (h𝒬.hasTuples hP) (h𝒬'.realisation M h𝒬)
      (𝒮.inverseImage 𝒬.ι) where
  of_iso i hi := h𝒮.of_iso (𝒬.ι.mapIso i) (isHomLift_ι_comp_iff.1 hi)
  of_isZero {X A} hA := h𝒮.of_isZero ((𝒬.inverseImage (M.incl X)).ι.map_isZero hA)
  shift {X A} hA := h𝒮.of_iso ((M.incl X).mapIso
    (((𝒬.inverseImage (M.incl X)).ι.commShiftIso (-1 : ℤ)).app A).symm) (M.isHomLift _)
      (h𝒮.shift hA)
  attach {d} hd hdc {x y V l m} hx hm := by
    have hm' := (h𝒬.isStronglyCocartesian_iff hP.hasImages).1 hm
    obtain ⟨θ, hθ, -⟩ := exists_fullAdd hP (h𝒬 := h𝒬) (hF := hF𝒬) (h𝒬.hasTuples hP) (N := x) rfl V
    have hX : addStep (P.obj x.obj) = addStep (single d) :=
      (IsHomLift.domain_eq P (𝟙 _) θ).symm.trans
        (IsHomLift.domain_eq P (attachStep hd l (Equiv.swap 0 1)) m.hom)
    rw [hX] at hθ
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (addStep (single d))) θ
    exact h𝒮.attach hd hdc hx (isStronglyCocartesian_comp
      (.of_isIso P (𝟙 (addStep (single d))) (inv θ)) hm' (Category.id_comp _).symm)

/-- Joining a value is an exact functor of objects of the full subcategory. -/
theorem KeepsTriangles.full (hs : F.KeepsTriangles hP M) :
    (F.full h𝒬 hF𝒬).KeepsTriangles (h𝒬.hasTuples hP) (h𝒬'.realisation M h𝒬) := fun d hd V l => by
  obtain ⟨G, hG, hm⟩ := hs hd V l
  choose m hm using hm
  let Q := 𝒬.inverseImage (M.incl (single d))
  refine ⟨Q.lift (Q.ι ⋙ G) fun A => h𝒬.image (hm A.obj) (F.add_mem h𝒬 hF𝒬 hP A.property V),
    isExactFunctor_lift ((isExactFunctor_ι Q).comp hG) _, fun A => ?_⟩
  obtain ⟨θ, hθ, -⟩ := exists_fullAdd hP (h𝒬 := h𝒬) (hF := hF𝒬) (h𝒬.hasTuples hP)
    (N := ((h𝒬'.realisation M h𝒬).incl (single d)).obj A) (M.obj_incl A.obj) V
  exact ⟨𝒬.homMk (θ ≫ m A.obj), isStronglyCocartesian_ι_comp
    (isStronglyCocartesian_comp hθ (hm A.obj) (Category.id_comp _).symm)⟩

/-- Objects of the class that are covered by joins of values are so in the full subcategory. -/
theorem IsCoveredByJoins.full (hP : HasImages P) {X : FactorisationOperad.{w}}
    {J : (𝒬.inverseImage (M.incl X)).FullSubcategory} (hJ : F.IsCoveredByJoins M J.obj) :
    (F.full h𝒬 hF𝒬).IsCoveredByJoins (h𝒬'.realisation M h𝒬) J := fun d g hg N φ hφ =>
  (𝒬.inverseImage (M.incl (single d))).hom_ext (hJ hg φ.hom fun p V f J' k hJ' => by
    let J₁ : (𝒬.inverseImage (M.incl X)).FullSubcategory := ⟨J', hJ'.mem h𝒬 hF𝒬⟩
    exact congrArg (·.hom) (hφ (J' := J₁) ((𝒬.inverseImage (M.incl X)).homMk k)
      ((isValueJoin_full_iff hP).2 hJ')))

variable [RightRigidCategory C]

omit [∀ X, (𝒬.inverseImage (M.incl X)).IsTriangulated] in
include h𝒬 hF𝒬 in
/-- **Values are fully faithful** when maps from the value at the unit are values of maps. -/
theorem isFullyFaithful_of_mem (hF : F.KeepsUnitsIn 𝒬 hP)
    (H : ∀ {W : C} (g : F.toFunctor.obj (𝟙_ C) ⟶ F.toFunctor.obj W), P.IsHomLift (𝟙 (steps 1)) g →
      ∃! f : 𝟙_ C ⟶ W, F.toFunctor.map f = g) : F.IsFullyFaithful :=
  isFullyFaithful_of_full (h𝒬 := h𝒬) (hF := hF𝒬) ((F.full h𝒬 hF𝒬).isFullyFaithful_of_unit
    (h𝒬.hasTuples hP) (KeepsUnitsIn.full _ hF) fun g hg => by
      obtain ⟨f, hf, hu⟩ := H g.hom (isHomLift_ι_comp_iff.1 hg)
      exact ⟨f, 𝒬.hom_ext hf, fun f' hf' => hu f' (congrArg (·.hom) hf')⟩)

include h𝒬 hF𝒬 h𝒬' in
/-- **Joins of pairs of values are rigid** when units can be dropped from the objects of a class. -/
theorem isRigid_pair_of_mem {𝒞 : ∀ X, ObjectProperty (𝒯 X)} (h𝒞 : IsCoaisle T 𝒞)
    (hF : F.KeepsUnitsIn 𝒬 hP) (hF' : F.KeepsUnitsFirst hP)
    (h𝒞F : ∀ {W : C} {N : 𝒯 (steps 1)} (i : F.toFunctor.obj W ≅ (M.incl _).obj N),
      P.IsHomLift (𝟙 (steps 1)) i.hom → 𝒞 _ N)
    (H : ∀ {m : ℕ} {f : steps m ⟶ single twoLabels} {J : 𝒯 (single twoLabels)},
      F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) → ∀ {i j : twoLabels.{w}.Label}, i ≠ j →
        ∀ {G : 𝒯 (single twoLabels)}, 𝒬 ((M.incl _).obj G) → 𝒞 _ G → IsSupportedOnDiagonal T
          (X := single twoLabels) (a := (0 : Fin 1)) i j G → ∀ φ : J ⟶ G, φ = 0) : F.IsRigid :=
  isRigid_of_full (h𝒬 := h𝒬) (hF := hF𝒬) (isRigid_of_isCoaisle (M := h𝒬'.realisation M h𝒬)
    (h𝒞.restrict h𝒬') (KeepsUnitsIn.full _ hF) (KeepsUnitsFirst.full (h𝒬.hasTuples hP) hF')
    (fun i hi => h𝒞F (𝒬.ι.mapIso i) (isHomLift_ι_comp_iff.1 hi))
    fun {_ _ _} hJ {_ _} hne {G} hG hG' φ => (𝒬.inverseImage (M.incl (single twoLabels))).hom_ext
      (H ((isValueJoin_full_iff hP.hasImages).1 hJ) hne G.property hG
        ((isSupportedOnDiagonal_restrict_iff h𝒬').1 hG') φ.hom))

variable {𝒮 : ObjectProperty 𝒳} (h𝒮 : F.IsStratumClass hP M 𝒮)

omit [RightRigidCategory C] in
include h𝒬' h𝒮 in
/-- Objects of the class with strata in a class are known on strata. -/
theorem isClosedOnStrata_of_mem : h.stratification.IsClosedOnStrata fun X N =>
    𝒬 ((M.incl X).obj N) ∧ HasStrataIn M 𝒮 N := fun hN hp =>
  ⟨h𝒬'.isClosedOnStrata h hN.1 hp, isClosedOnStrata_hasStrataIn h𝒮 hN.2 hp⟩

include h𝒬 hF𝒬 h𝒬' h𝒮

/-- **Joins of values are rigid** among the objects of a class in which units can be dropped. -/
theorem isRigid_of_mem {𝒞 : ∀ X, ObjectProperty (𝒯 X)} (h𝒞 : IsCoaisle T 𝒞)
    (h𝒮𝒞 : ∀ {d : FactorisationColour.{w}}, d.cluster = ⊥ → ∀ {N : 𝒯 (single d)},
      𝒮 ((M.incl _).obj N) → 𝒞 _ N) (hF : F.KeepsUnitsIn 𝒬 hP)
    (hF' : F.KeepsUnitsFirst hP) (hs : F.KeepsTriangles hP M)
    (H₀ : ∀ {d : FactorisationColour.{w}}, d.cluster = ⊥ → ∀ {m : ℕ} {f : steps m ⟶ single d}
      {J : 𝒯 (single d)}, F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) →
        ∀ {N : 𝒯 (single d)}, 𝒬 ((M.incl _).obj N) → 𝒞 _ N → ∀ φ : J ⟶ N⟦(-1 : ℤ)⟧, φ = 0)
    (H₁ : ∀ {c : FactorisationColour.{w}} {m : ℕ} {f : steps m ⟶ single c} {J : 𝒯 (single c)},
      F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) → ∀ {i j : c.Label}, c.cluster i j →
        i ≠ j → ∀ {G : 𝒯 (single c)}, 𝒬 ((M.incl _).obj G) → 𝒞 _ G →
          IsSupportedOnDiagonal T (X := single c) (a := (0 : Fin 1)) i j G → ∀ φ : J ⟶ G, φ = 0) :
    h.stratification.IsRigid (fun X J => 𝒬 ((M.incl X).obj J) ∧ F.IsCoveredByJoins M J)
      fun X N => 𝒬 ((M.incl X).obj N) ∧ HasStrataIn M 𝒮 N := by
  have key := isRigid_stratification (h𝒮.full h𝒬 hF𝒬 h𝒬') (h𝒞.restrict h𝒬')
    (fun {d} hd {N} hN => h𝒮𝒞 hd hN) (KeepsUnitsIn.full _ hF) (KeepsUnitsFirst.full _ hF')
    (hs.full h𝒬 hF𝒬 h𝒬')
    (fun {d} hd {m f J} hJ {N} hN φ => by
      let i := ((𝒬.inverseImage (M.incl (single d))).ι.commShiftIso (-1 : ℤ)).app N
      have := H₀ hd ((isValueJoin_full_iff hP.hasImages).1 hJ) N.property hN (φ.hom ≫ i.hom)
      exact (𝒬.inverseImage (M.incl (single d))).hom_ext
        ((cancel_mono i.hom).1 (this.trans zero_comp.symm)))
    fun {c m f J} hJ {i j} hij hne {G} hG hG' φ => (𝒬.inverseImage (M.incl (single c))).hom_ext
      (H₁ ((isValueJoin_full_iff hP.hasImages).1 hJ) hij hne G.property hG
        ((isSupportedOnDiagonal_restrict_iff h𝒬').1 hG') φ.hom)
  refine ⟨fun f hf J hJ => ⟨h𝒬'.transport f J hJ.1, hJ.2.transport hf⟩,
    fun f hf N ⟨hN, hN'⟩ => ⟨h𝒬'.transport f N hN, HasStrataIn.transport h𝒮 hN' hf⟩,
    fun {X} N ⟨hN, hN'⟩ => ⟨(𝒬.inverseImage (M.incl X)).le_shift (-1) N hN, hN'.shift h𝒮⟩,
    fun {U} hU {J N} hJ hN φ => ?_, fun {X J N} hJ hN φ hφ => ?_⟩
  · let Q := 𝒬.inverseImage (M.incl U)
    let i := (Q.ι.commShiftIso (-1 : ℤ)).app ⟨N, hN.1⟩
    exact (cancel_mono i.inv).1 ((congrArg (·.hom) (key.eq_zero_of_isStratum hU
      (J := ⟨J, hJ.1⟩) (hJ.2.full h𝒬 hF𝒬 h𝒬' hP.hasImages) (N := ⟨N, hN.1⟩) hN.2
        (Q.homMk (φ ≫ i.inv)))).trans zero_comp.symm)
  · let Q := 𝒬.inverseImage (M.incl X)
    exact congrArg (·.hom) (key.eq_zero_of_toOpen (J := ⟨J, hJ.1⟩)
      (hJ.2.full h𝒬 hF𝒬 h𝒬' hP.hasImages) (N := ⟨N, hN.1⟩) hN.2 (Q.homMk φ) fun a =>
        (𝒬.inverseImage (M.incl _)).hom_ext (hφ a))

end OneLabelFunctor

end SatakeTheory
