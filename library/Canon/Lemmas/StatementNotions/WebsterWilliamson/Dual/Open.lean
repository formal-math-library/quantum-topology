import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RestrictedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Target
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SeveralFunctions

/-!
# Sheaves of maps on open substacks

On an open substack the sheaf of the maps from a complex `K` to a complex `L` only depends on the
restrictions of `K` and `L`. If `K` vanishes on the open substack, then the sheaf of maps does not
change if `L` is replaced by its derived sections with support in the complement.

## Main results

* `WebsterWilliamson.bijective_sheafMaps_map_open`,
  `WebsterWilliamson.bijective_sheafMaps_target_open`: the sheaf of maps on an open substack.
* `WebsterWilliamson.isIso_sheafMaps_target`: sections with support.
-/

open CategoryTheory DerivedCategory Limits MonoidalCategory Opposite Pretriangulated
  StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson.IsLocalisation

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A C : D ⥤ D} {τ : A ⟶ 𝟭 D}
  {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η)

include h

/-- The maps from an object that the second functor of a localisation kills do not change along a
map that the first functor inverts. -/
theorem bijective_comp {M U K : D} (hM : IsZero (C.obj M)) {e : U ⟶ K} (he : IsIso (A.map e)) :
    Function.Bijective fun g : M ⟶ U ↦ g ≫ e := by
  have := h.isIso_of_isZero_right hM
  refine ⟨fun g g' hg ↦ ?_, fun g ↦ ?_⟩
  · rw [← cancel_epi (τ.app M)]
    exact h.lift_unique e ((Category.assoc _ _ _).trans ((congrArg (τ.app M ≫ ·) hg).trans
      (Category.assoc _ _ _).symm))
  · obtain ⟨b, hb⟩ := h.exists_lift e (τ.app M ≫ g)
    exact ⟨inv (τ.app M) ≫ b, by simp [hb]⟩

end StatementNotions.WebsterWilliamson.IsLocalisation

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U : OpenPart S} {X : Chart S F}

/-- Over a chart of an open substack, the restriction of a complex is zero if that to the open
substack is. -/
theorem isZero_derivedRestriction (hX : openSubstack F U X) {K : Plus (WeilSheaf S F R)}
    (hK : IsZero ((extension F R U true).obj K)) :
    IsZero (((derivedRestriction (S.etaleTopology F) R).obj X).obj K) :=
  isZero_derivedRestriction_obj fun n Y f ↦ (isZero_restriction_iff_subsingleton _).1
    ((isZero_extension_true_iff K).1 hK n) Y (openSubstack_of_hom F U f hX)

/-- The restriction of a complex to a chart of an open substack, extended by zero, vanishes outside
the open substack. -/
theorem isZero_closedPart_derivedRestriction (hX : openSubstack F U X)
    (K : Plus (WeilSheaf S F R)) : IsZero ((closedPart F R U false).obj
      (((derivedRestriction (S.etaleTopology F) R).obj X).obj K)) := by
  let adj := extensionByZeroAdjunction F R U
  let adj' := restrictionAdjunction F R U
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  refine (isZero_rightDerived_iff (cokernel adj.counit) _).2 fun n ↦ ?_
  have e := (((extendedRestriction (S.etaleTopology F) R).obj X).mapDerivedPlusHomologyIso n).app K
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ((closedHomEquiv adj adj' _ _).injective ?_))
    ((cokernel adj.counit).mapIso e)
  have := adj.rightAdjoint_preservesLimits
  have h (G : WeilSheaf S F R) ⦃Y : Chart S F⦄ (f : Y ⟶ X)
      (s : ((kernel adj'.unit).obj G).obj.obj (op Y)) : s = 0 :=
    have h := ((restriction F R U).map_isZero (isZero_obj_kernel_unit adj' G)).of_iso
      (asIso (adj'.counit.app ((restriction F R U).obj ((kernel adj'.unit).obj G)))).symm
    ((isZero_restriction_iff_subsingleton _).1 h Y (openSubstack_of_hom F U f hX)).elim _ _
  exact (extendedRestriction_hom_eq_zero (h _) _).trans
    (extendedRestriction_hom_eq_zero (h _) _).symm

/-- A complex that vanishes on an open substack does so after a restriction to a chart and extension
by zero. -/
theorem isZero_extension_derivedRestriction {K : Plus (WeilSheaf S F R)}
    (hK : IsZero ((extension F R U true).obj K)) : IsZero ((extension F R U true).obj
      (((derivedRestriction (S.etaleTopology F) R).obj X).obj K)) := by
  refine (isZero_extension_true_iff _).2 fun n ↦ ?_
  have e := (((extendedRestriction (S.etaleTopology F) R).obj X).mapDerivedPlusHomologyIso n).app K
  refine IsZero.of_iso ((isZero_restriction_iff_subsingleton _).2 fun p hp ↦ ?_)
    ((restriction F R U).mapIso e)
  have h (q : Chart S F) (f : q ⟶ p) := (isZero_restriction_iff_subsingleton _).1
    ((isZero_extension_true_iff K).1 hK n) q (openSubstack_of_hom F U f hp)
  have h' (s : (((extendedRestriction (S.etaleTopology F) R).obj X).obj
      ((Plus.homologyFunctor _ n).obj K)).obj.obj (op p)) : s = 0 :=
    sheafify_eq_zero (P := (yoneda.obj X ⋙ ModuleCat.free R) ⊗
      ((Plus.homologyFunctor _ n).obj K).obj) ((S.etaleTopology F).top_mem p) (fun q f _ t ↦
        have := h q f
        (TensorProduct.uniqueRight (M := (q ⟶ X) →₀ R)).uniq t) s
  exact ⟨fun s t ↦ (h' s).trans (h' t).symm⟩

theorem isIso_extension_map_iff {K K' : Plus (WeilSheaf S F R)} (f : K ⟶ K') :
    IsIso ((extension F R U false).map f) ↔ IsIso ((extension F R U true).map f) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R U true
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R U false
  refine (Triangle.isZero₃_iff_isIso₁ _ ((extension F R U false).map_distinguished _ hT)).symm.trans
    (Iff.trans ?_ (Triangle.isZero₃_iff_isIso₁ _ ((extension F R U true).map_distinguished _ hT)))
  exact (isZero_extension_iff (extensionByZeroAdjunction F R U) (restrictionAdjunction F R U)
    Z).trans (isZero_extension_true_iff Z).symm

/-- On an open substack, the sheaf of the maps from a complex `K` only depends on the restriction of
`K`. -/
theorem bijective_sheafMaps_map_open (hX : openSubstack F U X) (L : Plus (WeilSheaf S F R))
    {K K' : Plus (WeilSheaf S F R)} (f : K ⟶ K') (hf : IsIso ((extension F R U true).map f)) :
    Function.Bijective ((((sheafMaps (S.etaleTopology F) R).obj L).map f.op).hom.app (op X)) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R U true
  have hZ := (Triangle.isZero₃_iff_isIso₁ _ ((extension F R U true).map_distinguished _ hT)).2 hf
  exact bijective_mapsSheaf_map (derivedRestriction _ R) L ((S.etaleTopology F).top_mem X)
    fun Y f _ ↦ (Triangle.isZero₃_iff_isIso₁ _
      (((derivedRestriction (S.etaleTopology F) R).obj Y).map_distinguished _ hT)).1
        (isZero_derivedRestriction (openSubstack_of_hom F U f hX) hZ)

/-- On an open substack, the sheaf of the maps to a complex `L` only depends on the restriction of
`L`. -/
theorem bijective_sheafMaps_target_open (hX : openSubstack F U X) {L L' : Plus (WeilSheaf S F R)}
    (e : L ⟶ L') (he : IsIso ((extension F R U false).map e)) (K : Plus (WeilSheaf S F R)) :
    Function.Bijective ((((sheafMaps (S.etaleTopology F) R).map e).app (op K)).hom.app (op X)) :=
  bijective_map_mapsSheaf R (derivedRestriction _ R) _ e ((S.etaleTopology F).top_mem X)
    fun _ f _ ↦ (isLocalisation_extension (extensionByZeroAdjunction F R U)
      (restrictionAdjunction F R U)).bijective_comp
        (isZero_closedPart_derivedRestriction (openSubstack_of_hom F U f hX) K) he

/-- The sheaf of the maps from a complex that vanishes on an open substack only depends on the
sections with support in the complement. -/
theorem isIso_sheafMaps_target {K : Plus (WeilSheaf S F R)}
    (hK : IsZero ((extension F R U true).obj K)) {L L' : Plus (WeilSheaf S F R)} (e : L ⟶ L')
    (he : IsIso ((closedPart F R U true).map e)) :
    IsIso (((sheafMaps (S.etaleTopology F) R).map e).app (op K)) :=
  isIso_of_bijective_app fun X ↦
    bijective_map_mapsSheaf R (derivedRestriction _ R) _ e ((S.etaleTopology F).top_mem X)
      fun _ _ _ ↦ (isLocalisation_directImage (extensionByZeroAdjunction F R U)
        (restrictionAdjunction F R U)).bijective_comp (isZero_extension_derivedRestriction hK) he

end WebsterWilliamson
