import Canon.Lemmas.Supplements.TheorySpaces.VertexDetection

/-!
# Families of theories over the classifying space of `ℤ/2`

Families over the classifying space of `ℤ/2` of maps from a sphere spectrum to `Σ²Iℤ(1)` have two
homotopy classes over each class of maps, as the second integral cohomology of `ℤ/2` has two
elements.

## Main definitions

* `Supplements.TheorySpaces.signPoint`: the vertex of the classifying space.

## Main results

* `Supplements.TheorySpaces.card_restriction_eq`: the maps from the suspension spectrum of the
  classifying space to `Σ²Iℤ(1)` with a given restriction to the vertex.
* `Supplements.TheorySpaces.card_families_eq`: families of maps from a sphere spectrum are maps
  from the suspension spectrum of the classifying space.
* `Supplements.TheorySpaces.card_families_sphere`: the count of the families.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat SSet
open CobordismProgram FurtherNotions.TheorySpaces FurtherNotions.CharacterDual
open SequentialSpectrum FurtherTheory.FreeSuspension

noncomputable section

namespace Supplements.TheorySpaces

/-- The inclusion of the vertex of the classifying space of `ℤ/2`. -/
def signPoint : Δ[0] ⟶ signSpace :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (SingleObj.star ℤˣ))

/-- The classifying space has one vertex. -/
theorem eq_signPoint (v : Δ[0] ⟶ signSpace) : v = signPoint :=
  SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)

/-- The suspension spectrum of a simplicial set with a base point added. -/
abbrev plusSpectrum (K : SSet.{0}) : SequentialSpectrum.{0} :=
  suspensionSpectrum (Plus K) (.inr .unit)

/-- The classes of maps from the suspension spectrum of the point are the elements of the homotopy
group in degree zero. -/
theorem subsingleton_classes_point {Y : SequentialSpectrum.{0}}
    (hY : Subsingleton (Y.homotopyGroup 0)) :
    Subsingleton (HomotopyClasses (plusSpectrum Δ[0]) Y) := by
  have := (sphereHomotopyClassesEquiv Y).subsingleton
  exact ((toHomotopyCategory.mapIso plusPointIso).homFromEquiv (Z := _)).subsingleton

/-- Two classes of maps from the suspension spectrum of the classifying space to `Σ²Iℤ(1)` are zero
on the vertex. -/
theorem card_kernel : Nat.card {u : HomotopyClasses (plusSpectrum signSpace)
    andersonDual.suspension.suspension //
      toHomotopyCategory.map (plusMap signPoint) ≫ u = 0} = 2 := by
  let X := spectrumRealisation.obj (cocyclesFrom ℤ 0)
  have hX : IsConcentrated ℤ 2 X := isConcentrated_cocyclesFrom ℤ 0
  have hC : IsConcentrated ℤ 0 X.loop.loop :=
    IsConcentrated.loop (a := 0) (IsConcentrated.loop (a := 1) hX)
  obtain ⟨B, b, t, hb, ht⟩ := exists_periodsMap hC
  let s := suspensionMap (suspensionMap t)
  let Z := plusSpectrum signSpace
  let g : B.suspension.suspension ⟶ X :=
    suspensionMap (suspensionMap b ≫ X.loop.loopCounit) ≫ X.loopCounit
  have hg : weakEquivalences g := weakEquivalences.comp_mem _ _ (weakEquivalences_suspensionMap _
    (weakEquivalences.comp_mem _ _ (weakEquivalences_suspensionMap b hb)
      X.loop.weakEquivalences_loopCounit)) X.weakEquivalences_loopCounit
  have : IsIso (toHomotopyCategory.map g) := (weakEquivalences_iff_isIso g).1 hg
  obtain ⟨e⟩ :=
    nonempty_equiv_homotopyClass (isOmegaSpectrum_cocyclesFrom (A := ℤ) (m := 0)) signSpace
  have hcard : Nat.card (HomotopyClasses Z B.suspension.suspension) = 2 :=
    (Nat.card_congr ((asIso (toHomotopyCategory.map g)).homToEquiv.trans e)).trans
      card_homotopyClass_cocycleSpace_two
  have hB : Subsingleton (HomotopyClasses (plusSpectrum Δ[0]) B.suspension.suspension) :=
    subsingleton_classes_point (ht.suspension.suspension.source 0 (by norm_num))
  have h₀ (v : HomotopyClasses Z B.suspension.suspension) :
      toHomotopyCategory.map (plusMap signPoint) ≫ v ≫ toHomotopyCategory.map s = 0 :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ toHomotopyCategory.map s) (hB.elim _ 0))).trans Limits.zero_comp
  let φ (v : HomotopyClasses Z B.suspension.suspension) : {u : HomotopyClasses Z
      andersonDual.suspension.suspension // toHomotopyCategory.map (plusMap signPoint) ≫ u = 0} :=
    ⟨v ≫ toHomotopyCategory.map s, h₀ v⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro v w h
      have h₁ : (v - w) ≫ toHomotopyCategory.map s = 0 := by
        rw [Preadditive.sub_comp, sub_eq_zero]
        exact congrArg Subtype.val h
      obtain ⟨u, hu⟩ := exists_comp_map_fiberProj_eq s (v - w) h₁
      have := subsingleton_classes_of_coconnective signSpace (W := fiber s)
        fun k => ht.suspension.suspension.subsingleton_fiber k.cast_nonneg
      have hu' : u = 0 := Subsingleton.elim _ _
      rw [hu'] at hu
      exact sub_eq_zero.1 (hu.symm.trans Limits.zero_comp)
    · rintro ⟨u, hu⟩
      let A := andersonDual.suspension.suspension
      have h₁ := eq_zero_of_vertices (W := fiber (suspensionMap s))
        (fun k hk => ht.suspension.suspension.suspension.subsingleton_fiber (by omega))
        (u ≫ toHomotopyCategory.map A.loopUnit ≫
          toHomotopyCategory.map (fiberIncl (suspensionMap s))) fun v => by
          rw [eq_signPoint v]
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu).trans Limits.zero_comp)
      obtain ⟨v, hv⟩ := exists_comp_map_loopMap_eq (f := suspensionMap s)
        (u ≫ toHomotopyCategory.map A.loopUnit) ((Category.assoc _ _ _).trans h₁)
      refine ⟨v ≫ inv (toHomotopyCategory.map B.suspension.suspension.loopUnit), Subtype.ext ?_⟩
      refine (cancel_mono (toHomotopyCategory.map A.loopUnit)).1 ?_
      refine Eq.trans ?_ hv
      change ((v ≫ _) ≫ toHomotopyCategory.map s) ≫ toHomotopyCategory.map A.loopUnit = _
      rw [Category.assoc, ← Functor.map_comp, loopUnit_naturality, Functor.map_comp, Category.assoc,
        IsIso.inv_hom_id_assoc]
  exact (Nat.card_congr (Equiv.ofBijective φ hφ)).symm.trans hcard

/-- **Restriction to the vertex**: two classes of maps from the suspension spectrum of the
classifying space to `Σ²Iℤ(1)` have any given restriction to the vertex. -/
theorem card_restriction_eq
    (w : HomotopyClasses (plusSpectrum Δ[0]) andersonDual.suspension.suspension) :
    Nat.card {u : HomotopyClasses (plusSpectrum signSpace) andersonDual.suspension.suspension //
      toHomotopyCategory.map (plusMap signPoint) ≫ u = w} = 2 := by
  let r : signSpace ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have hr : toHomotopyCategory.map (plusMap signPoint) ≫
      toHomotopyCategory.map (plusMap r) ≫ w = w := by
    obtain ⟨c, rfl⟩ := (classesEquiv Δ[0] _).surjective w
    obtain ⟨F, rfl⟩ := HomotopyClass.mk_surjective c
    rw [← classesEquiv_precomp, ← classesEquiv_precomp]
    refine congrArg (fun k => classesEquiv Δ[0] _ (HomotopyClass.mk k)) ?_
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (signPoint ≫ r) (𝟙 _),
      Category.id_comp]
  refine Eq.trans (Nat.card_congr ((Equiv.subRight
    (toHomotopyCategory.map (plusMap r) ≫ w)).subtypeEquiv fun u => ?_)) card_kernel
  change _ ↔ _ ≫ (u - _) = 0
  rw [Preadditive.comp_sub, sub_eq_zero]
  exact ⟨fun h => h.trans hr.symm, fun h => h.trans hr⟩

/-- **Families of maps from a sphere spectrum**: the components of the space of families over the
classifying space with a given value at the vertex are as many as the classes of maps from its
suspension spectrum with some restriction to the vertex. -/
theorem card_families_eq {P A : SequentialSpectrum.{0}}
    (hP : Nonempty (toHomotopyCategory.obj P ≅ toHomotopyCategory.obj sphereSpectrum))
    (v : signSpace _⦋0⦌) (z : SSet.π₀ (spectrumMaps P A)) :
    ∃ w : HomotopyClasses (plusSpectrum Δ[0]) A,
      Nat.card {x : SSet.π₀ ((ihom signSpace).obj (spectrumMaps P A)) //
        SSet.mapπ₀ (ihomEvalAt signSpace _ v) x = z} =
      Nat.card {u : HomotopyClasses (plusSpectrum signSpace) A //
        toHomotopyCategory.map (plusMap signPoint) ≫ u = w} := by
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_infiniteLoop hP A
  have hL := coherentMapsSpace.kanComplex_simplicialStabilisation A
  have : SSet.KanComplex (infiniteLoop A) := coherentMapsSpace.kanComplex hL _
  have : SSet.KanComplex (spectrumMaps P A) := coherentMapsSpace.kanComplex hL _
  have hf' (K : SSet.{0}) := bijective_postcomp_of_isWeakEquivalence (K := K) hf
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective z
  let Θ : HomotopyClass signSpace (spectrumMaps P A) ≃ HomotopyClasses (plusSpectrum signSpace) A :=
    (Equiv.ofBijective _ (hf' signSpace)).trans (classesEquiv signSpace A)
  refine ⟨classesEquiv Δ[0] A (HomotopyClass.mk (SSet.const y ≫ f)), (Nat.card_congr
    ((Θ.symm.trans (Equiv.ofBijective _ bijective_toComponent)).subtypeEquiv fun u => ?_)).symm⟩
  obtain ⟨c, rfl⟩ := Θ.surjective u
  obtain ⟨F, rfl⟩ := HomotopyClass.mk_surjective c
  have h₁ : signPoint.app _ (SSet.yonedaEquiv (𝟙 _)) = v := by
    rw [← eq_signPoint (SSet.yonedaEquiv.symm v)]
    exact SSet.yonedaEquiv.apply_symm_apply v
  have h₂ : SSet.mapπ₀ (ihomEvalAt signSpace _ v)
      ((Θ.symm.trans (Equiv.ofBijective _ bijective_toComponent)) (Θ (HomotopyClass.mk F))) =
        SSet.π₀.mk (F.app _ v) := by
    rw [Equiv.trans_apply, Θ.symm_apply_apply]
    exact mapπ₀_ihomEvalAt F v
  have h₃ : toHomotopyCategory.map (plusMap signPoint) ≫ Θ (HomotopyClass.mk F) =
      classesEquiv Δ[0] A (HomotopyClass.postcomp _ f (HomotopyClass.mk (signPoint ≫ F))) :=
    (classesEquiv_precomp A signPoint (HomotopyClass.mk (F ≫ f))).symm
  rw [h₂, h₃]
  refine (classesEquiv Δ[0] A).injective.eq_iff.trans
    (((hf' Δ[0]).1.eq_iff (b := HomotopyClass.mk (SSet.const y))).trans
      ((mk_eq_mk_iff_of_point (SSet.yonedaEquiv (𝟙 _))).trans ?_))
  have h₄ : (SSet.const y : Δ[0] ⟶ _).app _ (SSet.yonedaEquiv (𝟙 _)) = y := SSet.yonedaEquiv_const y
  rw [← h₁, h₄]
  rfl

/-- **Families over the classifying space of `ℤ/2`**: the families of maps from a sphere spectrum to
`Σ²Iℤ(1)` with a given value at the vertex, up to homotopy, are two in number. -/
theorem card_families_sphere {P : SequentialSpectrum.{0}}
    (hP : Nonempty (toHomotopyCategory.obj P ≅ toHomotopyCategory.obj sphereSpectrum))
    (v : signSpace _⦋0⦌) (z : SSet.π₀ (spectrumMaps P (suspension^[2] andersonDual))) :
    Nat.card {x : SSet.π₀ ((ihom signSpace).obj (spectrumMaps P (suspension^[2] andersonDual))) //
      SSet.mapπ₀ (ihomEvalAt signSpace _ v) x = z} = 2 := by
  obtain ⟨w, hw⟩ := card_families_eq hP v z
  exact hw.trans (card_restriction_eq w)

end Supplements.TheorySpaces
