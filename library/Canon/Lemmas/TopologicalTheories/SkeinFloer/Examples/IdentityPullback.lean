/-
Pull-back of twisted vanishing cycles along the identity.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.LocalConePullback

/-!
# Pull-back along the identity

Pull-back of twisted vanishing cycles along the identity of the base is the identity on germs, in
every degree and whatever the function, the twist and the shift.

## Main results

* `FarTopology.SkeinFloer.exists_localConeGerm_eq`: germs of local cones exhaust the stalk.
* `FarTopology.SkeinFloer.stalk_twistedVanishingCyclesPullback_id`.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal CochainComplex

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [Field k] {U P : TopCat.{0}} (f φ : U → ℂ)

/-- Pull-back of local cones along the identity is the identity. -/
theorem localConePullback_id (W : Opens U) :
    localConePullback k (f := f) (φ := φ) (f' := f) (φ' := φ) (W := W) (W' := W) (𝟙 U)
      (fun _ hu => hu) (fun _ => rfl) (fun _ => rfl) = 𝟙 _ := by
  have h₁ : sqrtOddPullback k (𝟙 U) (W := W) (W' := W) (φ := φ) (φ' := φ) (fun _ hu => hu)
      (fun _ => rfl) = 𝟙 _ :=
    (cancel_mono (kernel.ι _)).1 (((sqrtOddPullback_comp_oddInclusion k (𝟙 U) _ _).trans
      ((congrArg (_ ≫ ·) ((cochainFunctor k).map_id _)).trans (Category.comp_id _))).trans
        (Category.id_comp _).symm)
  have h₂ : logOddPullback k (𝟙 U) (W := W) (W' := W) (f := f) (φ := φ) (f' := f) (φ' := φ)
      (fun _ hu => hu) (fun _ => rfl) (fun _ => rfl) = 𝟙 _ :=
    (cancel_mono (kernel.ι _)).1 (((logOddPullback_comp_oddInclusion k (𝟙 U) _ _ _).trans
      ((congrArg (_ ≫ ·) ((cochainFunctor k).map_id _)).trans (Category.comp_id _))).trans
        (Category.id_comp _).symm)
  simp only [localConePullback, h₁, h₂]
  exact mappingCone.map_id _

variable (i : P ⟶ U)

/-- Every germ of the cone of the comparison is the germ of a local cone. -/
theorem exists_localConeGerm_eq (m : ℤ) (x : P)
    (b : (moduleStalk k x).obj ((mappingCone (twistedNearbyComparison k f φ i)).X m)) :
    ∃ (W : Opens U) (hx : i x ∈ W) (c : (localCone k f φ W).X m),
      (localConeGerm k f φ i W hx).f m c = b := by
  let E := (moduleStalk k x).mapIso
    ((HomologicalComplex.eval _ _ m).mapIso (restrictedConeIso k f φ i))
  obtain ⟨W, hx, c, hc⟩ :=
    exists_germ_sheafifiedSection_eq (k := k) (i := i) ((presheafCone k f φ).X m) x (E.inv b)
  refine ⟨W, hx, (valueConeIso k f φ W).hom.f m c, ?_⟩
  refine (ConcreteCategory.congr_hom (congrArg (HomologicalComplex.Hom.f · m)
    (valueConeIso_localConeGerm k f φ i W hx)) c).trans ?_
  exact (congrArg E.hom hc).trans (E.inv_hom_id_apply b)

/-- **Pull-back along the identity is the identity on germs.** -/
theorem stalk_twistedVanishingCyclesPullback_id (n p : ℤ) (x : P)
    (a : (moduleStalk k x).obj ((twistedVanishingCycles k f φ i n).X p)) :
    (moduleStalk k x).map ((twistedVanishingCyclesPullback k (i := i) (i' := i) (j := 𝟙 P)
        (G := 𝟙 U) ((Category.id_comp i).trans (Category.comp_id i).symm) (f := f) (φ := φ)
        (f' := f) (φ' := φ) (fun _ => rfl) (fun _ => rfl) n).f p)
      (pullbackStalkHom (𝟙 P) _ x a) = a := by
  obtain ⟨W, hx, c, rfl⟩ := exists_localConeGerm_eq k f φ i (p + (n - 1)) x a
  have hG : localConeGerm k f φ i W hx ≫ stalkComplexMap k (𝟙 P) (coneBaseChange k (i := i)
      (i' := i) (j := 𝟙 P) (G := 𝟙 U) ((Category.id_comp i).trans (Category.comp_id i).symm)
      (f := f) (φ := φ) (f' := f) (φ' := φ) (fun _ => rfl) (fun _ => rfl)) x =
        localConeGerm k f φ i W hx :=
    (localConeGerm_pullback k ((Category.id_comp i).trans (Category.comp_id i).symm)
      (W := W) (W' := W) (fun _ hu => hu) hx hx (fun _ => rfl) (fun _ => rfl)).trans
        ((congrArg (· ≫ localConeGerm k f φ i W hx) (localConePullback_id k f φ W)).trans
          (Category.id_comp _))
  have e := ConcreteCategory.congr_hom
    (congrArg (HomologicalComplex.Hom.f · (p + (n - 1))) hG) c
  refine Eq.trans ?_ e
  refine (congrArg (fun g => (moduleStalk k x).map g (pullbackStalkHom (𝟙 P) _ x _)) ?_)
  exact Category.id_comp _

end FarTopology.SkeinFloer

end
