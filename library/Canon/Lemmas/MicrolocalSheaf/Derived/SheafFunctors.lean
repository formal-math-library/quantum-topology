import Canon.Topology.Sheaves.Constructible
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# Pullback, extension by zero and closed push-forward of sheaves of modules

For sheaves of `R`-modules on topological spaces: the pullback along any continuous map, the
extension by zero along an open embedding and the push-forward along a closed embedding are exact,
with the expected stalks. The stalks of the two left adjoints are found by comparing their right
adjoints on skyscraper sheaves.
-/

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable (R : Type u) [Ring R] {X Y : TopCat.{u}}

/-- The stalk at `x` of a sheaf of `R`-modules, as a functor. -/
abbrev moduleStalk (x : X) : TopCat.Sheaf (ModuleCat.{u} R) X ⥤ ModuleCat.{u} R :=
  TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙ Presheaf.stalkFunctor (ModuleCat.{u} R) x

variable {R}

/-- If `Φ U` contains `x` exactly when `U` contains `y`, then precomposition with `Φ` turns the
skyscraper presheaf at `x` into the one at `y`. -/
def skyscraperReindexIso (Φ : Opens Y ⥤ Opens X) {x : X} {y : Y}
    [∀ U : Opens X, Decidable (x ∈ U)] [∀ U : Opens Y, Decidable (y ∈ U)]
    (h : ∀ U, x ∈ Φ.obj U ↔ y ∈ U) :
    skyscraperPresheafFunctor (C := ModuleCat.{u} R) x ⋙
        (Functor.whiskeringLeft _ _ _).obj Φ.op ≅ skyscraperPresheafFunctor y :=
  NatIso.ofComponents (fun M ↦ NatIso.ofComponents (fun U ↦ eqToIso (if_congr (h U.unop) rfl rfl))
    (fun {U V} i ↦ by
      by_cases hV : y ∈ V.unop
      · change (skyscraperPresheaf x M).map (Φ.map i.unop).op ≫
            eqToHom (if_congr (h V.unop) rfl rfl) =
          eqToHom (if_congr (h U.unop) rfl rfl) ≫ (skyscraperPresheaf y M).map i
        rw [skyscraperPresheaf_map, skyscraperPresheaf_map, dif_pos hV,
          dif_pos ((h V.unop).2 hV)]
        exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
      · exact ((if_neg hV).symm.ndrec terminalIsTerminal).hom_ext _ _))
    (fun {M N} g ↦ by
      ext U : 2
      by_cases hU : y ∈ U.unop
      · change (SkyscraperPresheafFunctor.map' x g).app (op (Φ.obj U.unop)) ≫
            eqToHom (if_congr (h U.unop) rfl rfl) =
          eqToHom (if_congr (h U.unop) rfl rfl) ≫ (SkyscraperPresheafFunctor.map' y g).app U
        rw [SkyscraperPresheafFunctor.map'_app, SkyscraperPresheafFunctor.map'_app]
        erw [dif_pos ((h U.unop).2 hU), dif_pos hU]
        erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        rfl
      · exact ((if_neg hU).symm.ndrec terminalIsTerminal).hom_ext _ _)

open scoped Classical in
/-- The push-forward of the skyscraper sheaf at `x` is the skyscraper sheaf at `f x`. -/
def skyscraperPushforwardIso (f : X ⟶ Y) (x : X) :
    skyscraperSheafFunctor (C := ModuleCat.{u} R) x ⋙ pushforward (ModuleCat.{u} R) f ≅
      skyscraperSheafFunctor (f x) :=
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _ ((skyscraperReindexIso (Opens.map f) fun _ ↦ Iff.rfl).app M))
    (fun g ↦ ObjectProperty.hom_ext _
      ((skyscraperReindexIso (Opens.map f) fun _ ↦ Iff.rfl).hom.naturality g))

open scoped Classical in
/-- The stalk at `x` of a pullback along `f` is the stalk at `f x`. -/
def pullbackStalkIso (f : X ⟶ Y) (x : X) :
    pullback (ModuleCat.{u} R) f ⋙ moduleStalk R x ≅ moduleStalk R (f x) :=
  Adjunction.leftAdjointUniq
    (((pullbackPushforwardAdjunction (ModuleCat.{u} R) f).comp
      (stalkSkyscraperSheafAdjunction x)).ofNatIsoRight (skyscraperPushforwardIso f x))
    (stalkSkyscraperSheafAdjunction (f x))

instance pullback_additive (f : X ⟶ Y) : (pullback (ModuleCat.{u} R) f).Additive :=
  (pullbackPushforwardAdjunction (ModuleCat.{u} R) f).left_adjoint_additive

/-- A left adjoint functor between categories of sheaves of modules whose composites with the
stalks preserve monomorphisms is exact. -/
theorem preservesFiniteLimits_of_stalk (G : TopCat.Sheaf (ModuleCat.{u} R) X ⥤
    TopCat.Sheaf (ModuleCat.{u} R) Y) [G.Additive] [PreservesFiniteColimits G]
    (h : ∀ y, (G ⋙ moduleStalk R y).PreservesMonomorphisms) : PreservesFiniteLimits G :=
  have : G.PreservesMonomorphisms := ⟨fun f _ ↦
    (Presheaf.mono_iff_stalk_mono (G.map f)).2 fun y ↦ (h y).preserves f⟩
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels G
  Functor.preservesFiniteLimits_of_preservesHomology G

instance pullback_preservesFiniteLimits (f : X ⟶ Y) :
    PreservesFiniteLimits (pullback (ModuleCat.{u} R) f) :=
  preservesFiniteLimits_of_stalk _ fun x ↦
    Functor.PreservesMonomorphisms.of_iso (pullbackStalkIso f x).symm

/-- The restriction to an open subspace, along an open embedding, as composition with the image
functor on open sets. -/
abbrev openRestrict {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    TopCat.Sheaf (ModuleCat.{u} R) Y ⥤ TopCat.Sheaf (ModuleCat.{u} R) X :=
  hj.sheafPullback (ModuleCat.{u} R)

instance openRestrict_additive {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    (openRestrict (R := R) hj).Additive where
  map_add := by intros; exact ObjectProperty.hom_ext _ (by ext; rfl)

/-- The extension by zero along an open embedding. -/
def extendByZero {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf (ModuleCat.{u} R) Y :=
  haveI := hj.functor_isContinuous
  hj.functor.sheafPullback (ModuleCat.{u} R) _ _

/-- Extension by zero is left adjoint to restriction along an open embedding. -/
def extendByZeroRestrictAdjunction {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    extendByZero (R := R) hj ⊣ openRestrict hj :=
  haveI := hj.functor_isContinuous
  hj.functor.sheafAdjunctionContinuous (ModuleCat.{u} R) _ _

/-- Extension by zero is left adjoint to the pullback along an open embedding. -/
def extendByZeroAdjunction {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    extendByZero (R := R) hj ⊣ pullback (ModuleCat.{u} R) j :=
  (extendByZeroRestrictAdjunction hj).ofNatIsoRight (hj.sheafPullbackIso (ModuleCat.{u} R)).symm

open scoped Classical in
/-- Restricting the skyscraper sheaf at a point of an open subspace gives the skyscraper sheaf
there. -/
def skyscraperRestrictIso {j : X ⟶ Y} (hj : IsOpenEmbedding j) (x : X) :
    skyscraperSheafFunctor (C := ModuleCat.{u} R) (j x) ⋙ openRestrict hj ≅
      skyscraperSheafFunctor x :=
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _
      ((skyscraperReindexIso hj.functor fun _ ↦ hj.injective.mem_set_image).app M))
    (fun g ↦ ObjectProperty.hom_ext _
      ((skyscraperReindexIso hj.functor fun _ ↦ hj.injective.mem_set_image).hom.naturality g))

open scoped Classical in
/-- The stalk of an extension by zero at a point of the open subspace. -/
def extendByZeroStalkIso {j : X ⟶ Y} (hj : IsOpenEmbedding j) (x : X) :
    extendByZero (R := R) hj ⋙ moduleStalk R (j x) ≅ moduleStalk R x :=
  Adjunction.leftAdjointUniq
    (((extendByZeroRestrictAdjunction hj).comp
      (stalkSkyscraperSheafAdjunction (j x))).ofNatIsoRight (skyscraperRestrictIso hj x))
    (stalkSkyscraperSheafAdjunction x)

open scoped Classical in
/-- The stalk of an extension by zero outside the open subspace vanishes. -/
theorem isZero_extendByZero_stalk {j : X ⟶ Y} (hj : IsOpenEmbedding j) {y : Y}
    (hy : y ∉ Set.range j) (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    IsZero ((moduleStalk R y).obj ((extendByZero hj).obj F)) := by
  let adj := (extendByZeroRestrictAdjunction (R := R) hj).comp (stalkSkyscraperSheafAdjunction y)
  set M := (moduleStalk R y).obj ((extendByZero hj).obj F)
  have hz : IsZero ((skyscraperSheafFunctor y ⋙ openRestrict hj).obj M) := by
    refine IsZero.of_full_of_faithful_of_isZero (forget (ModuleCat.{u} R) X) _
      (Functor.isZero _ fun U ↦ ?_)
    have h : y ∉ hj.functor.obj U.unop := fun ⟨x, _, hx⟩ ↦ hy ⟨x, hx⟩
    change IsZero (if y ∈ hj.functor.obj U.unop then M else terminal _)
    rw [if_neg h]
    exact terminalIsTerminal.isZero
  rw [IsZero.iff_id_eq_zero]
  exact (adj.homEquiv F M).injective (hz.eq_of_tgt _ _)

instance extendByZero_isLeftAdjoint {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    (extendByZero (R := R) hj).IsLeftAdjoint :=
  (extendByZeroRestrictAdjunction hj).isLeftAdjoint

instance extendByZero_additive {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    (extendByZero (R := R) hj).Additive :=
  (extendByZeroRestrictAdjunction hj).left_adjoint_additive

instance extendByZero_preservesFiniteColimits {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    PreservesFiniteColimits (extendByZero (R := R) hj) :=
  have := (extendByZeroRestrictAdjunction (R := R) hj).leftAdjoint_preservesColimits.{0, 0}
  inferInstance

instance extendByZero_preservesFiniteLimits {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    PreservesFiniteLimits (extendByZero (R := R) hj) :=
  preservesFiniteLimits_of_stalk _ fun y ↦ by
    by_cases hy : y ∈ Set.range j
    · obtain ⟨x, rfl⟩ := hy
      exact Functor.PreservesMonomorphisms.of_iso (extendByZeroStalkIso hj x).symm
    · exact ⟨fun f _ ↦
        (isZero_extendByZero_stalk hj hy _).mono _⟩

/-- The push-forward along a closed embedding has the old stalks on the closed subspace. -/
def pushforwardStalkIso {i : X ⟶ Y} (hi : IsEmbedding i) (x : X) :
    pushforward (ModuleCat.{u} R) i ⋙ moduleStalk R (i x) ≅ moduleStalk R x :=
  NatIso.ofComponents (fun F ↦
    @asIso (ModuleCat.{u} R) _ _ _ (TopCat.Presheaf.stalkPushforward (ModuleCat.{u} R) i F.obj x)
      (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (ModuleCat.{u} R)
        hi.toIsInducing F.obj x))
    (fun {F G} g ↦ Presheaf.stalk_hom_ext _ fun U hU ↦ by
      dsimp
      erw [Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.stalkPushforward_germ,
        TopCat.Presheaf.stalkPushforward_germ_assoc, Presheaf.stalkFunctor_map_germ]
      rfl)

/-- The push-forward along a closed embedding has vanishing stalks off the closed subspace. -/
theorem isZero_pushforward_stalk {i : X ⟶ Y} (hi : IsClosedEmbedding i) {y : Y}
    (hy : y ∉ Set.range i) (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    IsZero ((moduleStalk R y).obj ((pushforward (ModuleCat.{u} R) i).obj F)) := by
  rw [IsZero.iff_id_eq_zero]
  refine Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  let V : Opens Y := U ⊓ ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩
  have hV : y ∈ V := ⟨hU, hy⟩
  have h₀ : IsZero (((pushforward (ModuleCat.{u} R) i).obj F).obj.obj (op V)) := by
    have e : (Opens.map i).obj V = ⊥ := by
      ext z
      simp [V]
    change IsZero (F.obj.obj (op ((Opens.map i).obj V)))
    rw [e]
    exact (F.isTerminalOfEmpty).isZero
  rw [← Presheaf.germ_res _ (homOfLE inf_le_left : V ⟶ U) y hV]
  have hg : Presheaf.germ ((pushforward (ModuleCat.{u} R) i).obj F).obj V y hV = 0 :=
    h₀.eq_of_src _ _
  erw [hg, comp_zero, zero_comp]
  rfl

/-- A morphism of sheaves of modules that is an epimorphism on all stalks is an epimorphism. -/
theorem epi_of_stalk_epi {F G : TopCat.Sheaf (ModuleCat.{u} R) X} (f : F ⟶ G)
    [∀ x, Epi ((moduleStalk R x).map f)] : Epi f := by
  refine ((ShortComplex.mk f (0 : G ⟶ G) comp_zero).exact_iff_epi rfl).1 ?_
  exact (exact_iff_stalkFunctor_map_exact _).2 fun x ↦
    ((ShortComplex.mk f (0 : G ⟶ G) comp_zero).map (moduleStalk R x)).exact_iff_epi
      ((moduleStalk R x).map_zero G G) |>.2 (inferInstanceAs (Epi ((moduleStalk R x).map f)))

/-- The push-forward along a closed embedding is exact. -/
theorem pushforward_preservesFiniteColimits {i : X ⟶ Y} (hi : IsClosedEmbedding i) :
    PreservesFiniteColimits (pushforward (ModuleCat.{u} R) i) :=
  have : (pushforward (ModuleCat.{u} R) i).PreservesEpimorphisms := ⟨fun f hf ↦ by
    suffices ∀ y, Epi ((moduleStalk R y).map ((pushforward (ModuleCat.{u} R) i).map f)) from
      epi_of_stalk_epi _
    intro y
    by_cases hy : y ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hy
      have : (pushforward (ModuleCat.{u} R) i ⋙ moduleStalk R (i x)).PreservesEpimorphisms :=
        Functor.PreservesEpimorphisms.of_iso (pushforwardStalkIso hi.toIsEmbedding x).symm
      exact this.preserves f
    · exact (isZero_pushforward_stalk hi hy _).epi _⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (pushforward (ModuleCat.{u} R) i)
  Functor.preservesFiniteColimits_of_preservesHomology _

end TopCat.Sheaf.Microlocal
