import Canon.Lemmas.CategoryTheory.Triangulated.UnitPairing
import Canon.Lemmas.ClassicalLanglands.DModule.StructureSimple
import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.Detection
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageIdentity
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImagePreservation
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekComposition
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift
import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.Comparison
import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.DirectImageComposition
import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.HolonomicPreservation
import Canon.Lemmas.SatakeTheory.IndProper.Light.AffineLineShift
import Canon.Lemmas.SatakeTheory.IndProper.Light.DirectImagePreservesHolonomic
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Operations

/-!
# Trace operations on holonomic complexes

Over an algebraically closed field of characteristic zero `f^!` and `f_*` restrict to the bounded
complexes with holonomic cohomology and have there the properties from which the trace of a proper
smooth variety is built. Neither duality nor proper direct images are used.

## Main definitions

* `SatakeTheory.traceOperations`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory

open ClosedImmersion

attribute [local instance] sectionsAlgebra operatorsRing

section Generic

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  {T : ObjectProperty C} {F : D ⥤ C} [F.Full] [F.Faithful] [F.Additive] {S : D}
  {A : T.FullSubcategory}

omit [F.Faithful] in
/-- If non-zero endomorphisms of `S` are invertible, so are those of an object of a full
subcategory lying over the image of `S`. -/
theorem isIso_of_ne_zero_of_iso (e : A.obj ≅ F.obj S) (hS : ∀ g : S ⟶ S, g ≠ 0 → IsIso g)
    (h : A ⟶ A) (hh : h ≠ 0) : IsIso h := by
  obtain ⟨g, hg⟩ := F.map_surjective (e.inv ≫ h.hom ≫ e.hom)
  have : IsIso g := hS g fun hg0 => hh (T.ι.map_injective (by
    rw [Functor.map_zero, ← cancel_epi e.inv, ← cancel_mono e.hom]
    simpa [hg0] using hg.symm))
  have h' : T.ι.map h = e.hom ≫ F.map g ≫ e.inv := by simp [hg]
  have : IsIso (T.ι.map h) := h' ▸ inferInstance
  exact isIso_of_reflects_iso h T.ι

variable [HasShift C ℤ] [HasShift D ℤ] [T.IsStableUnderShift ℤ] [F.CommShift ℤ]

omit [F.Additive] [F.Faithful] [Preadditive C] [Preadditive D] in
/-- If `S` has no maps to a shift of itself, neither has an object of a full subcategory lying over
the image of `S`. -/
theorem subsingleton_hom_shift_of_iso (e : A.obj ≅ F.obj S) {b : ℤ}
    (hS : Subsingleton (S ⟶ S⟦b⟧)) : Subsingleton (A ⟶ A⟦b⟧) := by
  have : Subsingleton (F.obj S ⟶ (shiftFunctor D b ⋙ F).obj S) := F.map_surjective.subsingleton
  have : Subsingleton (T.ι.obj A ⟶ T.ι.obj (A⟦b⟧)) :=
    (e.homCongr ((T.ι.commShiftIso b).app A ≪≫ (shiftFunctor C b).mapIso e ≪≫
      ((F.commShiftIso b).app S).symm)).injective.subsingleton
  exact T.ι.map_injective.subsingleton

/-- An adjunction restricts to full subcategories, with invertible unit if its left adjoint is
fully faithful there. -/
theorem exists_lift_adjunction_isIso_unit {A B : Type*} [Category A] [Category B]
    {PA : ObjectProperty A} {PB : ObjectProperty B} {L F : A ⥤ B} {R G : B ⥤ A} (adj : L ⊣ R)
    (hF : ∀ M : PA.FullSubcategory, PB (F.obj M.obj))
    (hG : ∀ N : PB.FullSubcategory, PA (G.obj N.obj))
    (e : PA.ι ⋙ L ≅ PA.ι ⋙ F) (c : PB.ι ⋙ R ≅ PB.ι ⋙ G)
    (hb : ∀ M N : PA.FullSubcategory, Function.Bijective fun φ : M.obj ⟶ N.obj => L.map φ) :
    ∃ adj' : PB.lift (PA.ι ⋙ F) hF ⊣ PA.lift (PB.ι ⋙ G) hG, IsIso adj'.unit := by
  have hb' : ∀ M N : PA.FullSubcategory,
      Function.Bijective fun φ : M ⟶ N => (PA.ι ⋙ L).map φ := fun M N =>
    (hb M N).comp (PA.fullyFaithfulι.map_bijective M N)
  have : (PA.ι ⋙ L).Full := ⟨fun φ => (hb' _ _).2 φ⟩
  have : (PA.ι ⋙ L).Faithful := ⟨fun h => (hb' _ _).1 h⟩
  have : (PB.lift (PA.ι ⋙ F) hF ⋙ PB.ι).Full := Functor.Full.of_iso e
  have : (PB.lift (PA.ι ⋙ F) hF ⋙ PB.ι).Faithful := Functor.Faithful.of_iso e
  have : (PB.lift (PA.ι ⋙ F) hF).Full := Functor.Full.of_comp_faithful _ PB.ι
  have : (PB.lift (PA.ι ⋙ F) hF).Faithful := Functor.Faithful.of_comp _ PB.ι
  exact ⟨adj.restrictFullyFaithful PA.fullyFaithfulι PB.fullyFaithfulι e c, inferInstance⟩

end Generic

section Scheme

variable {k : Type u} [Field k] [CharZero k]

/-- On an irreducible smooth scheme a non-zero endomorphism of the functions is invertible. -/
theorem isIso_of_ne_zero_structureModule (Z : Over (Spec (CommRingCat.of k))) [Smooth Z.hom]
    [IrreducibleSpace Z.left] (f : structureModule Z ⟶ structureModule Z) (hf : f ≠ 0) :
    IsIso f := by
  obtain ⟨hq, hs⟩ := isSimpleDModule_structureModule Z
  let ι := (isQuasicoherentDModule Z).ι
  let g : (⟨_, hq⟩ : DModule Z) ⟶ ⟨_, hq⟩ := ObjectProperty.homMk f
  let i : (⟨_, isQuasicoherentDModule_kernel f hq hq⟩ : DModule Z) ⟶ ⟨_, hq⟩ :=
    ObjectProperty.homMk (kernel.ι f)
  have : Mono (ι.map i) := inferInstanceAs (Mono (kernel.ι f))
  have : Mono i := ι.mono_of_mono_map ‹_›
  by_cases hi : i = 0
  · have : Mono (ι.map g) := Preadditive.mono_of_kernel_zero (congrArg (·.hom) hi)
    have : Mono g := ι.mono_of_mono_map ‹_›
    have : IsIso g := isIso_of_mono_of_nonzero fun h => hf (congrArg (·.hom) h)
    exact inferInstanceAs (IsIso (ι.map g))
  · have : IsIso i := isIso_of_mono_of_nonzero hi
    have : IsIso (kernel.ι f) := inferInstanceAs (IsIso (ι.map i))
    exact absurd ((cancel_epi (kernel.ι f)).1 ((kernel.condition f).trans comp_zero.symm)) hf

omit [CharZero k] in
/-- On the degree zero copy of the functions, likewise. -/
theorem isIso_of_ne_zero_single {X : Over (Spec (CommRingCat.of k))}
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (hX : ∀ f : structureModule X ⟶ structureModule X, f ≠ 0 → IsIso f)
    (h : (singleFunctor _ 0).obj (structureModule X) ⟶
      (singleFunctor _ 0).obj (structureModule X)) (hh : h ≠ 0) : IsIso h := by
  obtain ⟨g, rfl⟩ := (singleFunctor _ 0).map_surjective h
  have := hX g fun hg => hh (by rw [hg, Functor.map_zero])
  infer_instance

omit [CharZero k] in
/-- A componentwise shift is full and faithful. -/
theorem full_faithful_componentShift {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X] {ι : Type*}
    {W : ι → Opens X} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] (d : ι → ℤ) :
    (componentShift R hdisj hcov d).Full ∧ (componentShift R hdisj hcov d).Faithful := by
  let := fun i => HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing (W i) R))
  let e : ∀ a b : ι → ℤ, (∀ i, a i + b i = 0) →
      (componentShift R hdisj hcov a ⋙ componentShift R hdisj hcov b ≅ 𝟭 _) :=
    fun a b h => componentShiftAddIso hdisj hcov a b ≪≫
      componentShiftCongr hdisj hcov (fun i _ => h i) ≪≫ componentShiftZeroIso hdisj hcov
  let E := CategoryTheory.Equivalence.mk (componentShift R hdisj hcov d)
    (componentShift R hdisj hcov fun i => -d i) (e _ _ fun i => add_neg_cancel (d i)).symm
    (e _ _ fun i => neg_add_cancel (d i))
  exact ⟨inferInstanceAs E.functor.Full, inferInstanceAs E.functor.Faithful⟩

end Scheme

namespace HolonomicTrace

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {X Y Z : SmoothVariety k}

local instance (priority := high) holHomSMul (V : SmoothVariety k) (A B : Hol.{w} V) :
    SMul k (A ⟶ B) :=
  (Linear.homModule A B).toSMul

omit [IsAlgClosed k] in
theorem holonomicComplexes_push (f : X ⟶ Y)
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj)))
    (hM : holonomicComplexes X.obj M) : holonomicComplexes Y.obj ((directImage f.hom).obj M) :=
  haveI : Y.obj.left.IsSeparated :=
    ⟨terminal.comp_from Y.obj.hom ▸ inferInstanceAs (IsSeparated (Y.obj.hom ≫ terminal.from _))⟩
  SatakeTheory.holonomicComplexes_directImage f.hom M hM

theorem holonomicComplexes_pull (f : X ⟶ Y)
    (N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y.obj)))
    (hN : holonomicComplexes Y.obj N) :
    holonomicComplexes X.obj ((shriekPullback f.hom).obj N) := by
  refine holonomicComplexes_shriekPullback_of_closed (fun {S T} _ _ _ _ _ _ g hg _ hL => ?_) f.hom
    hN
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf T)
  exact holonomicComplexes_derivedInverseImage_of_rightComparison g
    (nonempty_rightComparison (X := ⟨S, ‹_›, ‹_›, ‹_›⟩) (Y := ⟨T, ‹_›, ‹_›, ‹_›⟩)
      (ObjectProperty.homMk g) hg) hL

/-- The direct image on holonomic complexes. -/
abbrev push (f : X ⟶ Y) : Hol.{w} X ⥤ Hol.{w} Y :=
  (holonomicComplexes Y.obj).lift ((holonomicComplexes X.obj).ι ⋙ directImage f.hom)
    fun M => holonomicComplexes_push f _ M.property

/-- The extraordinary inverse image on holonomic complexes. -/
abbrev pull (f : X ⟶ Y) : Hol.{w} Y ⥤ Hol.{w} X :=
  (holonomicComplexes X.obj).lift ((holonomicComplexes Y.obj).ι ⋙ shriekPullback f.hom)
    fun N => holonomicComplexes_pull f _ N.property

theorem nonempty_pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (pull.{w} g ⋙ pull f ≅ pull (f ≫ g)) :=
  ClosedImmersion.nonempty_lift_comp_lift_iso
    (inf_le_left : holonomicComplexes Z.obj ≤ TStructure.t.bounded)
    (shriekPullbackCompIso f.hom g.hom)

theorem nonempty_pull_id (X : SmoothVariety k) : Nonempty (pull.{w} (𝟙 X) ≅ 𝟭 (Hol.{w} X)) :=
  ⟨((holonomicComplexes X.obj).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE (inf_le_left :
      holonomicComplexes X.obj ≤ TStructure.t.bounded)) (shriekPullbackIdIso X.obj))⟩

omit [IsAlgClosed k] in
theorem nonempty_push_comp (g : X ⟶ Y) (p : Y ⟶ Z) (hg : IsClosedImmersion (toSchemeHom g)) :
    Nonempty (push.{w} g ⋙ push p ≅ push (g ≫ p)) := by
  have : IsClosedImmersion g.hom.left := hg
  obtain ⟨e⟩ := ClosedImmersion.nonempty_directImage_comp_iso g.hom p.hom
  exact ClosedImmersion.nonempty_lift_comp_lift_iso (fun _ h => h.1.2) e

theorem exists_closedAdj (g : X ⟶ Y) (hg : IsClosedImmersion (toSchemeHom g)) :
    ∃ adj : push.{w} g ⊣ pull g, IsIso adj.unit := by
  have : IsClosedImmersion g.hom.left := hg
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y.obj)
  have hf : Topology.IsClosedEmbedding g.hom.left.base := g.hom.left.isClosedEmbedding
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g.hom
  have hdata := isKashiwaraNear_transferBimoduleLeft g.hom
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  obtain ⟨c⟩ := nonempty_rightComparison g hg
  exact exists_lift_adjunction_isIso_unit ((transferBimoduleLeft g.hom).derivedEmbeddingAdjunction
      hf (isAnnihilated_sheafTensor_transferBimoduleLeft g.hom)) _ _
    (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE
      (show holonomicComplexes X.obj ≤ TStructure.t.minus from fun _ h => h.1.2))
      (directImageIsoEmbeddingImage g.hom hf hflat)).symm c
    fun M N => bijective_map_embeddingImage hf hflat hdata M.obj N.obj N.property.1

theorem isZero_pull_push (g : X ⟶ Y) (U : Y.obj.left.Opens)
    (hU : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ) (M : Hol.{w} X) :
    IsZero ((pull (openInclusion Y U)).obj ((push g).obj M)) := by
  refine (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ?_)
  exact (IsZero.iff_id_eq_zero _).1 (isZero_shriekPullback_directImage (openInclusion Y U).hom g.hom
    (V := U) (fun x => x.2) (fun z hz => hU.le hz ⟨z, rfl⟩) M.obj)

theorem essImage_push (g : X ⟶ Y) (hg : IsClosedImmersion (toSchemeHom g))
    (U : Y.obj.left.Opens) (hU : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ)
    (M : Hol.{w} Y) (hM : IsZero ((pull (openInclusion Y U)).obj M)) :
    (push g).essImage M := by
  obtain ⟨adj, hadj⟩ := exists_closedAdj g hg
  have : IsClosedImmersion g.hom.left := hg
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle (adj.counit.app M)
  suffices hC : IsZero C from
    haveI : IsIso (adj.counit.app M) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC
    ⟨_, ⟨asIso (adj.counit.app M)⟩⟩
  have h1 : IsIso ((pull (openInclusion Y U)).map (adj.counit.app M)) :=
    ⟨⟨0, (isZero_pull_push g U hU ((pull g).obj M)).eq_of_src _ _, hM.eq_of_src _ _⟩⟩
  have h2 : IsIso ((pull g).map (adj.counit.app M)) :=
    IsIso.of_isIso_fac_left (adj.right_triangle_components M)
  have hjC := Triangle.isZero₃_of_isIso₁ _ ((pull (openInclusion Y U)).map_distinguished _ hT) h1
  have hgC := Triangle.isZero₃_of_isIso₁ _ ((pull g).map_distinguished _ hT) h2
  let V : Opens Y.obj.left.toTopCat := (openInclusion Y U).hom.left.opensRange
  have hV : ∀ y, y ∉ V → y ∈ Set.range g.hom.left := fun y hy => by
    by_contra h
    refine hy ?_
    show y ∈ U.ι.opensRange
    rw [Scheme.Opens.opensRange_ι]
    exact hU.ge h
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf Y.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing (openInclusion Y U).hom.left.opensRange
        (differentialOperatorSheaf Y.obj))) := HasDerivedCategory.standard _
  obtain ⟨⟨⟨-, -⟩, n, hn⟩, -⟩ := C.property
  refine IsZero.of_full_of_faithful_of_isZero (holonomicComplexes Y.obj).ι _
    (isZero_of_isZero_derivedInverseImage g.hom (V := V) hV C.property
      (isZero_restrict_of_isZero_shriekPullback (openInclusion Y U).hom n hn
        ((holonomicComplexes (restrictOpen Y U).obj).ι.map_isZero hjC)) ?_)
  exact (isZero_shriekPullback_iff g.hom C.obj).1
    ((holonomicComplexes X.obj).ι.map_isZero hgC)

theorem nonempty_smoothAdj (f : X ⟶ Y) (n : ℕ)
    (hf : SmoothOfRelativeDimension n (toSchemeHom f)) :
    Nonempty (pull.{w} f ⋙ shiftFunctor (Hol.{w} X) (-(2 * n : ℤ)) ⊣ push f) := by
  have : SmoothOfRelativeDimension n f.hom.left := hf
  let e : (pull.{w} f ⋙ shiftFunctor (Hol.{w} X) (-(2 * n : ℤ))) ⋙ (holonomicComplexes X.obj).ι ≅
      (holonomicComplexes Y.obj).ι ⋙ derivedInverseImage f.hom ⋙ shiftFunctor _ (-(n : ℤ)) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (pull f) ((holonomicComplexes X.obj).ι.commShiftIso _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ObjectProperty.liftCompιIso _ _ _) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (shriekPullbackSmoothIso f.hom n) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
          (shiftFunctorAdd' _ (n : ℤ) (-(2 * n : ℤ)) (-(n : ℤ)) (by ring)).symm)
  have hL : ∀ N : Hol.{w} Y, holonomicComplexes X.obj (((holonomicComplexes Y.obj).ι ⋙
      derivedInverseImage f.hom ⋙ shiftFunctor _ (-(n : ℤ))).obj N) := fun N =>
    (holonomicComplexes X.obj).prop_of_iso (e.app N)
      (((pull f).obj N)⟦-(2 * n : ℤ)⟧).property
  obtain ⟨adj⟩ := SixOperations.nonempty_inverseImage_adjunction_directImage f.hom n
    (P := holonomicComplexes Y.obj) (Q := holonomicComplexes X.obj) (fun _ h => h.1.2)
    (fun _ h => h.1.2) hL fun M => holonomicComplexes_push f _ M.property
  exact ⟨adj.ofNatIsoLeft (((holonomicComplexes X.obj).fullyFaithfulι.whiskeringRight _).preimageIso
    (ObjectProperty.liftCompιIso _ _ _ ≪≫ e.symm))⟩

omit [IsAlgClosed k] in
theorem id_holUnit_ne_zero : 𝟙 (holUnit.{w} (k := k)) ≠ 0 := fun h => by
  have h0 := id_single_ne_zero (k := k) obj_point
  exact h0 (congrArg (·.hom) h)

omit [IsAlgClosed k] in
/-- The endomorphisms of the unit object are the scalars. -/
theorem exists_eq_smul_id_holUnit (f : holUnit.{w} (k := k) ⟶ holUnit) :
    ∃ c : k, f = c • 𝟙 holUnit := by
  have key : ∀ X : Over (Spec (CommRingCat.of k)), X = Point.point k →
      ∀ g : (singleFunctor _ 0).obj (structureModule X) ⟶
        (singleFunctor _ 0).obj (structureModule X), ∃ c : k, g = c • 𝟙 _ := by
    rintro _ rfl g
    exact Point.exists_eq_smul_id_single g
  obtain ⟨c, hc⟩ := key _ obj_point f.hom
  exact ⟨c, ObjectProperty.hom_ext _ hc⟩

omit [IsAlgClosed k] in
/-- A non-zero map to the unit object is non-zero on some map from it. -/
theorem exists_comp_ne_zero {V : Hol.{w} (point (k := k))} (ψ : V ⟶ holUnit) (hψ : ψ ≠ 0) :
    ∃ ξ : holUnit ⟶ V, ξ ≫ ψ ≠ 0 := by
  let U : Hol.{w} (point (k := k)) := holUnit
  have hend : ∀ f : U ⟶ U, ∃ c : k, f = c • 𝟙 U := exists_eq_smul_id_holUnit
  have hzero : ∀ m : ℤ, m ≠ 0 → Subsingleton (U ⟶ U⟦m⟧) := fun m hm => by
    let j := (holonomicComplexes (point (k := k)).obj).ι
    have := subsingleton_hom_shift_single (k := k) obj_point hm
    have : Subsingleton (j.obj U ⟶ (j ⋙ shiftFunctor _ m).obj U) := this
    have : Subsingleton (j.obj U ⟶ j.obj (U⟦m⟧)) :=
      ((Iso.refl _).homCongr ((j.commShiftIso m).app U)).injective.subsingleton
    exact j.map_injective.subsingleton
  let s : k →ₗ[k] (U ⟶ U) := LinearMap.toSpanSingleton k _ (𝟙 U)
  let ρ := LinearEquiv.ofBijective s
    ⟨fun a b h => smul_left_injective k id_holUnit_ne_zero h,
      fun f => ⟨(hend f).choose, (hend f).choose_spec.symm⟩⟩
  have hperf := bijective_homPairing_of_generated (ρ.symm : Module.Dual k (U ⟶ U))
    (fun Q _ _ hQ N => prop_holUnit_generates Q hQ N)
    (bijective_homPairing_shift _ (ρ.symm_apply_eq.2 (one_smul k _).symm) hend hzero) V
  by_contra hne
  push Not at hne
  refine hψ ((Module.forall_dual_apply_eq_zero_iff k ψ).1 fun φ => ?_)
  obtain ⟨x, rfl⟩ := hperf.2 φ
  exact (congrArg (ρ.symm : Module.Dual k (U ⟶ U)) (hne x)).trans (map_zero _)

/-- The inverse image of the unit along the map to the point is the functions shifted
componentwise. -/
def pullUnitIso (X : SmoothVariety k) :
    haveI : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
    ((pull (toPoint X)).obj holUnit.{w}).obj ≅
      (componentShift (differentialOperatorSheaf X.obj)
        (pairwise_disjoint_dimensionPairLocus (toPoint X).hom)
        (iSup_dimensionPairLocus (toPoint X).hom) fun p => (p.1 : ℤ) - p.2).obj
        ((singleFunctor _ 0).obj (structureModule X.obj)) :=
  haveI : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
  (componentShift (differentialOperatorSheaf X.obj)
    (pairwise_disjoint_dimensionPairLocus (toPoint X).hom)
    (iSup_dimensionPairLocus (toPoint X).hom) fun p => (p.1 : ℤ) - p.2).mapIso
    (AffineLine.derivedInverseImageUnitIso obj_point (toPoint X).hom)

theorem subsingleton_hom_shift_of_neg (X : SmoothVariety k) (b : ℤ) (hb : b < 0) :
    Subsingleton ((pull (toPoint X)).obj holUnit.{w} ⟶
      ((pull (toPoint X)).obj holUnit.{w})⟦b⟧) := by
  have : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
  obtain ⟨_, _⟩ := full_faithful_componentShift.{w} (R := differentialOperatorSheaf X.obj)
    (pairwise_disjoint_dimensionPairLocus (toPoint X).hom)
    (iSup_dimensionPairLocus (toPoint X).hom) fun p => (p.1 : ℤ) - p.2
  refine subsingleton_hom_shift_of_iso (pullUnitIso X) ?_
  have := (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf X.obj))).isGE_shift
    ((singleFunctor _ 0).obj (structureModule X.obj)) 0 b (-b) (by omega)
  exact subsingleton_of_forall_eq 0 fun f =>
    TStructure.t.zero_of_isLE_of_isGE f 0 (-b) (by omega) inferInstance this

theorem isIso_of_isIntegral (X : SmoothVariety k) (hX : IsIntegral X.obj.left)
    (h : (pull (toPoint X)).obj holUnit.{w} ⟶ (pull (toPoint X)).obj holUnit.{w}) (hh : h ≠ 0) :
    IsIso h := by
  have : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
  obtain ⟨_, _⟩ := full_faithful_componentShift.{w} (R := differentialOperatorSheaf X.obj)
    (pairwise_disjoint_dimensionPairLocus (toPoint X).hom)
    (iSup_dimensionPairLocus (toPoint X).hom) fun p => (p.1 : ℤ) - p.2
  have : Smooth X.obj.hom := X.property.1
  exact isIso_of_ne_zero_of_iso (pullUnitIso X)
    (fun g hg => isIso_of_ne_zero_single (isIso_of_ne_zero_structureModule X.obj) g hg) h hh

end HolonomicTrace

open HolonomicTrace in
/-- **The trace operations on holonomic complexes** over an algebraically closed field of
characteristic zero. -/
def traceOperations {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    TraceOperations (fun X : SmoothVariety k => Hol.{w} X) where
  pull f := pull f
  push f := push f
  pullCommShift _ := inferInstance
  pushCommShift _ := inferInstance
  isTriangulated_pull _ := inferInstance
  isTriangulated_push _ := inferInstance
  pullComp := nonempty_pull_comp
  pull_id := nonempty_pull_id
  closedAdj g hg := (exists_closedAdj g hg).choose
  isIso_closedAdj_unit g hg := (exists_closedAdj g hg).choose_spec
  pushComp := nonempty_push_comp
  isZero_pull_push g _ U hU M := isZero_pull_push g U hU M
  essImage_push g hg U hU M hM := essImage_push g hg U hU M hM
  smoothAdj f n hf := (nonempty_smoothAdj f n hf).some
  isZero_of_point M h := IsZero.of_full_of_faithful_of_isZero _ _
    (isZero_of_shriekPullback_at_points M.property fun x =>
      (holonomicComplexes (point (k := k)).obj).ι.map_isZero (h x))
  unitObject := holUnit
  id_unitObject_ne_zero := id_holUnit_ne_zero
  isIso_of_ne_zero := isIso_of_ne_zero_holUnit
  prop_point Q := fun hQ N => prop_holUnit_generates Q hQ N
  exists_comp_ne_zero := exists_comp_ne_zero
  subsingleton_hom_shift_of_neg := subsingleton_hom_shift_of_neg
  isIso_of_isIntegral := isIso_of_isIntegral
  subsingleton_hom_shift_affineLine := AffineLine.subsingleton_hom_shift_hol _ (Iso.refl _)

end SatakeTheory
