import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SpreadParts

/-!
# Parts of functions over products

Let `f : W' ⟶ V × T` be an affine map of prestacks, `T` a perfect stack. The part of some degree of
the functions on `W'`, over `V`, is kept by products with any prestack.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `MainEquivalence.hasPerfectFibres_prodFst`: projections along perfect stacks.
* `MainEquivalence.IsDegreePart.times`: parts over products.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor InfinityCat SSet

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W' V T : Prestack k}

/-- The projection of a product with a perfect Artin stack to the first factor has perfect fibres.
-/
theorem hasPerfectFibres_prodFst (hT : IsPerfectArtinStack T) (V : Prestack k) :
    HasPerfectFibres (prod.fst V T) := by
  refine qcoh_perfect_fibres_of_affine (prod.snd V T) _ hT fun U u _ => ?_
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := pointSlice.quasicategory_base (prod T U)
  have := pointSlice.quasicategory_base (fibreProduct u (prod.fst V T))
  have w : prod.fst U T ≫ u = prod.map u (𝟙 T) ≫ prod.fst V T := (prod.map_fst _ _).symm
  let i : prod U T ⟶ fibreProduct u (prod.fst V T) := fibreProduct.lift _ _ w
  have hi : InfinityCat.IsEquivalence (Hom.points i) :=
    isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_lift_right
      (leftFibrations_points_prodFst V T) (isPullback_prodMap_fst u T).flip w)
  have e : i ≫ fibreToProd (prod.snd V T) u (prod.fst V T) = (prodSwap U T).hom := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, fibreProduct.lift_snd_assoc, prod.map_snd,
        Category.comp_id, prodSwap, prod.lift_fst]
    · rw [Category.assoc, prod.lift_snd, fibreProduct.lift_fst, prodSwap, prod.lift_snd]
  refine IsAffineMorphism.of_isEquivalence_comp (i := Hom.points i) ?_ hi
  rw [show Hom.points i ≫ Hom.points (fibreToProd (prod.snd V T) u (prod.fst V T)) =
    Hom.points (prodSwap U T).hom from congrArg (fun m : prod U T ⟶ prod T U => Hom.points m) e]
  have : IsIso (Hom.points (prodSwap U T).hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (prodSwap U T).hom))
  exact isAffineMorphism_of_isEquivalence (isEquivalence_of_isIso _)

/-- **Parts of the functions stay such over products** with any prestack. -/
theorem IsDegreePart.times {f : W' ⟶ prod V T} (hf : IsAffineMorphism (Hom.points f))
    (hT : IsPerfectArtinStack T) (ℓ : (SheafClasses (prod V T))ˣ) {c : qcohHo.obj (op (prod V T))}
    {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf W'} (hw : IsDegreePart f (prod.fst V T) ℓ w)
    (Z : Prestack k) :
    IsDegreePart (prod.map (𝟙 Z) f) (prod.map (𝟙 Z) (prod.fst V T))
      (pullbackClass (prod.snd Z (prod V T)) ℓ) (pullFunctions (prod.map_snd (𝟙 Z) f).symm w) := by
  have hs (D : Prestack k) : leftFibrations (Hom.points (prod.snd Z D)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback Z.proj D.proj) Z.property
  have hp := hasPerfectFibres_of_isAffineMorphism hf
  have := isLeftAdjoint_of_hasPerfectFibres hp
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback f)
  exact hw.pull (prod.map_snd (𝟙 Z) f).symm (prod.map_snd (𝟙 Z) (prod.fst V T)).symm
    (unit_mem_dualisableClasses ℓ) (b := (sheafPullback f).rightAdjoint.obj (Tori.unitSheaf W'))
    (β := adj.counit.app _) (fun N => (adj.homEquiv N _).symm.bijective)
    (keepsCouniversal_eqToIso _ fun M η hη => couniversal_of_isPullback hp (hs _)
      (isPullback_prodMap_id Z f) (prod.map_snd (𝟙 Z) f) rfl rfl
        (sheafPullback_square (prod.map_snd (𝟙 Z) f).symm) η hη)
    fun V' => keepsCouniversal_eqToIso _ fun M η hη => couniversal_of_isPullback
      (hasPerfectFibres_prodFst hT V) (hs _) (isPullback_prodMap_id Z (prod.fst V T))
        (prod.map_snd (𝟙 Z) (prod.fst V T)) rfl rfl
          (sheafPullback_square (prod.map_snd (𝟙 Z) (prod.fst V T)).symm) η hη

end MainEquivalence
