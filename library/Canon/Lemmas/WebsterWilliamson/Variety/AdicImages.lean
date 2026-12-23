import Canon.Lemmas.WebsterWilliamson.AdicComplexes
import Canon.Lemmas.WebsterWilliamson.GeneratedComplexes

/-!
# Adic complexes and fully faithful functors

Let `L` be an exact fully faithful functor of abelian categories with an exact right adjoint `R`.
If the objects of a class `P` are the images of those of a class `Q`, then `R` is an equivalence
between the adic complexes of objects in `P` and those of objects in `Q`.

## Main results

* `WebsterWilliamson.Adic.map_adicComplex`
* `WebsterWilliamson.Adic.isEquivalence_adicComplex_lift`
-/

open CategoryTheory DerivedCategory Limits Opposite

noncomputable section

namespace WebsterWilliamson.Adic

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {c : ℕ}

instance (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] :
    (adicComplex c P).IsClosedUnderIsomorphisms where
  of_iso e h :=
    ⟨h.1.imp fun b (_ : Plus.TStructure.t.IsLE _ b) ↦ Plus.TStructure.t.isLE_of_iso e b,
      fun j m ↦ P.prop_of_iso ((Plus.homologyFunctor _ j ⋙ ObjectProperty.ι _ ⋙
        (evaluation _ _).obj m).mapIso e) (h.2.1 j m),
      HasUniversalTransitions.prop_of_iso (Plus.ι.mapIso e) h.2.2⟩

variable {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [PreservesFiniteLimits R] [PreservesFiniteColimits R] (adj : L ⊣ R)
  [L.Full] [L.Faithful]

/-- On derived categories, `R` is a left inverse of `L`. -/
def mapPowerSystemCompIso :
    (mapPowerSystem c L).mapDerivedPlus ⋙ (mapPowerSystem c R).mapDerivedPlus ≅ 𝟭 _ :=
  have := comp_preservesFiniteLimits (mapPowerSystem c L) (mapPowerSystem c R)
  have := comp_preservesFiniteColimits (mapPowerSystem c L) (mapPowerSystem c R)
  ((mapPowerSystem c L).mapDerivedPlusComp (mapPowerSystem c R)).symm ≪≫ NatIso.mapDerivedPlus
    (asIso (powerSystemAdjunction c adj).unit).symm ≪≫ Functor.mapDerivedPlusId _

variable [EnoughInjectives (PowerSystem B c)]

include adj

/-- The functor on derived categories is fully faithful. -/
theorem full_and_faithful_mapPowerSystem : (mapPowerSystem c L).mapDerivedPlus.Full ∧
    (mapPowerSystem c L).mapDerivedPlus.Faithful :=
  (powerSystemAdjunction c adj).full_and_faithful_mapDerivedPlus ⊤ (fun _ _ ↦ trivial)
    (fun _ ↦ trivial) fun S hS _ ↦ by
      have := hS.epi_g
      infer_instance

/-- The transition maps of a complex are universal if and only if those of its image are. -/
theorem hasUniversalTransitions_mapDerivedPlus_iff {K : Plus (PowerSystem A c)} :
    HasUniversalTransitions ((mapPowerSystem c L).mapDerivedPlus.obj K).obj ↔
      HasUniversalTransitions K.obj := by
  obtain ⟨_, _⟩ := full_and_faithful_mapPowerSystem (c := c) adj
  have i : 𝟭 _ ≅ (mapPowerSystem c (𝟭 B)).mapDerivedPlus := (Functor.mapDerivedPlusId _).symm
  have : (mapPowerSystem c (𝟭 B)).mapDerivedPlus.Faithful := .of_iso i
  exact ⟨fun h ↦ h.of_iso (Adjunction.id (C := B)) (i.app _), fun h ↦ h.of_iso adj (i.app _).symm⟩

variable {P : ObjectProperty B} [P.IsClosedUnderIsomorphisms] {Q : ObjectProperty A}
  [Q.IsClosedUnderIsomorphisms]
  (h : ∀ (m : ℕ) (V : B), c ^ m • 𝟙 V = 0 → (P V ↔ ∃ W, Q W ∧ Nonempty (L.obj W ≅ V)))

include h

/-- A complex is an adic complex of objects in `Q` if and only if its image is an adic complex of
objects in `P`. -/
theorem adicComplex_mapDerivedPlus_iff {K : Plus (PowerSystem A c)} :
    adicComplex c P ((mapPowerSystem c L).mapDerivedPlus.obj K) ↔ adicComplex c Q K := by
  refine and_congr (exists_congr fun b ↦ isLE_mapDerivedPlus_iff _) (and_congr
    (forall₂_congr fun j m ↦ ?_) (hasUniversalTransitions_mapDerivedPlus_iff adj))
  let N := (Plus.homologyFunctor _ j).obj K
  let i := (ObjectProperty.ι _ ⋙ (evaluation _ _).obj m).mapIso
    (((mapPowerSystem c L).mapDerivedPlusHomologyIso j).app K)
  refine (P.prop_iff_of_iso i).trans
    ((h m.unop _ (((mapPowerSystem c L).obj N).property m.unop)).trans ?_)
  exact ⟨fun ⟨W, hW, ⟨e⟩⟩ ↦ Q.prop_of_iso (L.preimageIso e) hW, fun hN ↦ ⟨_, hN, ⟨.refl _⟩⟩⟩

/-- If the objects of `P` are the images of those of `Q`, then the adic complexes of objects in `P`
are the images of the adic complexes of objects in `Q`. -/
theorem map_adicComplex :
    (adicComplex c Q).map (mapPowerSystem c L).mapDerivedPlus = adicComplex c P := by
  obtain ⟨_, _⟩ := full_and_faithful_mapPowerSystem (c := c) adj
  refine funext fun K ↦ propext ⟨fun ⟨N, hN, ⟨e⟩⟩ ↦ (adicComplex c P).prop_of_iso e
    ((adicComplex_mapDerivedPlus_iff adj h).2 hN), fun hK ↦ ?_⟩
  obtain ⟨b, hb⟩ := hK.1
  obtain ⟨N, ⟨e⟩⟩ : (mapPowerSystem c L).mapDerivedPlus.essImage K :=
    essImage_mapDerivedPlus hb fun j ↦ essImage_mapPowerSystem fun m ↦
      ((h m.unop _ (((Plus.homologyFunctor _ j).obj K).property m.unop)).1 (hK.2.1 j m)).imp
        fun _ ↦ And.right
  exact ⟨N, (adicComplex_mapDerivedPlus_iff adj h).1 ((adicComplex c P).prop_of_iso e.symm hK), ⟨e⟩⟩

/-- The functor `R` takes adic complexes of objects in `P` to adic complexes of objects in `Q`. -/
theorem adicComplex_obj {K : Plus (PowerSystem B c)} (hK : adicComplex c P K) :
    adicComplex c Q ((mapPowerSystem c R).mapDerivedPlus.obj K) :=
  have ⟨N, hN, ⟨e⟩⟩ := (map_adicComplex adj h).ge _ hK
  (adicComplex c Q).prop_of_iso (((mapPowerSystemCompIso adj).app N).symm ≪≫
    (mapPowerSystem c R).mapDerivedPlus.mapIso e) hN

/-- The functor `R` is an equivalence between the adic complexes of objects in `P` and those of
objects in `Q`. -/
theorem isEquivalence_adicComplex_lift
    (h' : ∀ K : (adicComplex c P).FullSubcategory,
      adicComplex c Q (((adicComplex c P).ι ⋙ (mapPowerSystem c R).mapDerivedPlus).obj K)) :
    ((adicComplex c Q).lift
      ((adicComplex c P).ι ⋙ (mapPowerSystem c R).mapDerivedPlus) h').IsEquivalence := by
  obtain ⟨_, _⟩ := full_and_faithful_mapPowerSystem (c := c) adj
  refine ObjectProperty.isEquivalence_lift_of_map_eq_map (G := 𝟭 _) (mapPowerSystemCompIso adj)
    (Functor.leftUnitor _) ?_ h'
  rw [map_adicComplex adj h]
  exact funext fun K ↦ propext ⟨fun ⟨_, hN, ⟨e⟩⟩ ↦ (adicComplex c P).prop_of_iso e hN,
    fun hK ↦ (adicComplex c P).prop_map_obj (𝟭 _) hK⟩

end WebsterWilliamson.Adic
