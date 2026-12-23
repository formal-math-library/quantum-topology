import Canon.Lemmas.AlgebraicGeometry.OverProductChart
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Irreducible products over a field

A finite product over a field of geometrically irreducible schemes is irreducible, and so are the
points of a product whose components lie in geometrically irreducible opens of the factors. An
irreducible scheme over a field is geometrically irreducible as soon as some open of it is.

## Main results

* `AlgebraicGeometry.isIrreducible_iInter_preimage`
* `AlgebraicGeometry.geometricallyIrreducible_of_isOpenImmersion`
-/

universe u

open CategoryTheory Limits LanglandsStatement

noncomputable section

namespace AlgebraicGeometry

/-- The universally open, geometrically irreducible maps contain the identities and are stable
under composition. -/
theorem isMultiplicative_geometricallyIrreducible :
    (@GeometricallyIrreducible.{u} ⊓ @UniversallyOpen.{u} :
      MorphismProperty Scheme.{u}).IsMultiplicative where
  id_mem X := by
    refine ⟨⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x => ?_⟩, inferInstance⟩
    exact (asIso (pullback.snd (𝟙 X) x)).hom.homeomorph.irreducibleSpace_iff.2 inferInstance
  comp_mem f g hf hg := by
    obtain ⟨_, _⟩ := hf
    obtain ⟨_, _⟩ := hg
    exact ⟨GeometricallyIrreducible.comp f g, inferInstance⟩

variable {k : Type u} [Field k]

section Product

variable {J : Type} [Finite J] {Y : J → Over (Spec (CommRingCat.of k))}

/-- A finite product of geometrically irreducible schemes over a field is irreducible. -/
theorem irreducibleSpace_pi [∀ j, GeometricallyIrreducible (Y j).hom] :
    IrreducibleSpace (∏ᶜ Y).left := by
  let P : MorphismProperty Scheme.{u} := @GeometricallyIrreducible.{u} ⊓ @UniversallyOpen.{u}
  have : P.IsMultiplicative := isMultiplicative_geometricallyIrreducible
  have : P.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) P
  have h : P (∏ᶜ Y).hom := ObjectProperty.prop_product P.overObj fun j =>
    ⟨inferInstanceAs (GeometricallyIrreducible (Y j).hom), inferInstance⟩
  have := h.1
  exact GeometricallyIrreducible.irreducibleSpace_of_subsingleton (∏ᶜ Y).hom

/-- **Irreducible opens of a product**: the points of a finite product over a field whose
components lie in geometrically irreducible opens of the factors. -/
theorem isIrreducible_iInter_preimage (U : ∀ j, (Y j).left.Opens)
    [∀ j, GeometricallyIrreducible ((U j).ι ≫ (Y j).hom)] :
    IsIrreducible (⋂ j, (Pi.π Y j).left ⁻¹' (U j : Set (Y j).left)) := by
  let Z (j : J) : Over (Spec (CommRingCat.of k)) := Over.mk ((U j).ι ≫ (Y j).hom)
  have (j : J) : GeometricallyIrreducible (Z j).hom :=
    inferInstanceAs (GeometricallyIrreducible ((U j).ι ≫ (Y j).hom))
  have := irreducibleSpace_pi (Y := Z)
  let i (j : J) : Z j ⟶ Y j := Over.homMk (U j).ι rfl
  let m : ∏ᶜ Z ⟶ ∏ᶜ Y := Limits.Pi.map i
  have hm (j : J) : m.left ≫ (Pi.π Y j).left = (Pi.π Z j).left ≫ (U j).ι :=
    congrArg CommaMorphism.left (Limits.Pi.map_π i j)
  suffices h : Set.range m.left = ⋂ j, (Pi.π Y j).left ⁻¹' (U j : Set (Y j).left) by
    rw [← h, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ m.left.continuous.continuousOn
  refine Set.Subset.antisymm (Set.subset_iInter fun j => ?_) fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hm, Scheme.Hom.comp_apply]
    exact ((Pi.π Z j).left x).2
  · let V : (∏ᶜ Y).left.Opens := ⟨_, isOpen_iInter_of_finite fun j =>
      (U j).isOpen.preimage (Pi.π Y j).left.continuous⟩
    have hV (j : J) : Set.range (V.ι ≫ (Pi.π Y j).left) ⊆ Set.range (U j).ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Hom.comp_apply, Scheme.Opens.range_ι]
      exact Set.mem_iInter.1 y.2 j
    let p (j : J) : Over.mk (V.ι ≫ (∏ᶜ Y).hom) ⟶ Z j :=
      Over.homMk (IsOpenImmersion.lift (U j).ι (V.ι ≫ (Pi.π Y j).left) (hV j)) (by
        dsimp only [Z, Over.mk_hom]
        rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w])
    have h : (Pi.lift p ≫ m).left = V.ι := over_pi_hom_ext (Over.w (Pi.lift p ≫ m)) fun j => by
      rw [← Over.comp_left, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc]
      exact IsOpenImmersion.lift_fac _ _ _
    exact ⟨(Pi.lift p).left ⟨x, hx⟩, congrArg (fun f : V.toScheme ⟶ _ => f ⟨x, hx⟩) h⟩

end Product

/-- Over a field, an irreducible scheme with a geometrically irreducible open is geometrically
irreducible. -/
theorem geometricallyIrreducible_of_isOpenImmersion {U X : Scheme.{u}} [IrreducibleSpace X]
    (i : U ⟶ X) [IsOpenImmersion i] (f : X ⟶ Spec (CommRingCat.of k))
    [GeometricallyIrreducible (i ≫ f)] : GeometricallyIrreducible f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x => ?_⟩
  have : IrreducibleSpace ↥(pullback i (pullback.fst f x)) :=
    (pullbackRightPullbackFstIso f x i).hom.homeomorph.irreducibleSpace_iff.2
      (geometrically_iff_of_isClosedUnderIsomorphisms.mp
        GeometricallyIrreducible.geometrically_irreducibleSpace K x)
  have hU : (Set.range i).Nonempty := by
    obtain ⟨y, -⟩ := (i ≫ f).surjective (IsLocalRing.closedPoint k)
    exact ⟨_, y, rfl⟩
  have hd : Dense (Set.range (pullback.snd i (pullback.fst f x))) :=
    IsOpenImmersion.range_pullbackSnd i (pullback.fst f x) ▸
      (i.isOpenEmbedding.isOpen_range.dense hU).preimage (pullback.fst f x).isOpenMap
  rw [irreducibleSpace_def, Set.top_eq_univ, ← hd.closure_eq, ← Set.image_univ]
  exact ((IrreducibleSpace.isIrreducible_univ _).image _
    (pullback.snd i (pullback.fst f x)).continuous.continuousOn).closure

end AlgebraicGeometry

end
