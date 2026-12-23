/-
Morphisms of stable affine covers give morphisms of schemes.
-/
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoverScheme.Structure
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ChartCover.Instances

/-!
# Morphisms of stable affine covers give morphisms of schemes

A morphism of covers gives a morphism of the glued schemes, and the scheme of a product is the
product of the schemes over the complex numbers.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.schemeMap`: the morphism, with `schemeMap_id`, `schemeMap_comp`.
* `FurtherTheory.EquivariantSheaf.isPullback_schemeMap_prod`: products.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct

noncomputable section

namespace FurtherTheory.EquivariantSheaf

open GradedRingDiagram

variable {P Q S : Type} [Preorder P] [Preorder Q] [Preorder S] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram S} [hX : IsSmoothVariety X]
  [hY : IsSmoothVariety Y] [hZ : IsSmoothVariety Z]

omit hX in
theorem specMap_app_memberHom (φ : Map X Y) {U V : P} (h : U ≤ V) :
    Spec.map (CommRingCat.ofHom (X.res h).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (φ.app U).toRingHom) ≫ memberHom Y (φ.base U) =
      Spec.map (CommRingCat.ofHom (φ.app V).toRingHom) ≫ memberHom Y (φ.base V) := by
  rw [← specMap_memberHom Y (φ.base_monotone h), ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map f ≫ memberHom Y (φ.base U))
    (CommRingCat.hom_ext (RingHom.ext fun x => φ.natural h x))

/-- The morphism of the glued schemes. -/
def schemeMap (φ : Map X Y) : coverScheme X ⟶ coverScheme Y :=
  colimit.desc (specDiagram X)
    { pt := coverScheme Y
      ι :=
        { app := fun U => Spec.map (CommRingCat.ofHom (φ.app U.unop).toRingHom) ≫
            memberHom Y (φ.base U.unop)
          naturality := fun _ _ f =>
            (specMap_app_memberHom φ (leOfHom f.unop)).trans (Category.comp_id _).symm } }

/-- On a member it is given by the pullback of functions. -/
theorem memberHom_schemeMap (φ : Map X Y) (U : P) : memberHom X U ≫ schemeMap φ =
    Spec.map (CommRingCat.ofHom (φ.app U).toRingHom) ≫ memberHom Y (φ.base U) :=
  colimit.ι_desc _ _

theorem hom_ext_member {T : Scheme.{0}} {f g : coverScheme X ⟶ T}
    (h : ∀ U, memberHom X U ≫ f = memberHom X U ≫ g) : f = g :=
  colimit.hom_ext fun U => h U.unop

theorem schemeMap_id : schemeMap (Map.id X) = 𝟙 _ :=
  hom_ext_member fun U => by
    rw [memberHom_schemeMap, Category.comp_id]
    refine Eq.trans ?_ (Category.id_comp _)
    rw [← Spec.map_id]
    rfl

theorem schemeMap_comp (φ : Map X Y) (ψ : Map Y Z) :
    schemeMap (φ.comp ψ) = schemeMap φ ≫ schemeMap ψ :=
  hom_ext_member fun U => by
    rw [← Category.assoc, memberHom_schemeMap, memberHom_schemeMap, Category.assoc,
      memberHom_schemeMap, ← Category.assoc, ← Spec.map_comp]
    rfl

theorem schemeMap_toSpecComplex (φ : Map X Y) : schemeMap φ ≫ toSpecComplex Y = toSpecComplex X :=
  hom_ext_member fun U => by
    rw [← Category.assoc, memberHom_schemeMap, Category.assoc, memberHom_toSpecComplex,
      memberHom_toSpecComplex, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => (φ.app U).commutes x))

/-- The open of a product over a smaller open of the first factor. -/
theorem mem_member_prod_of_fst {U W : P} {V : Q} (h : U ≤ W) {x : coverScheme (X.prod Y)}
    (hx : x ∈ member (X.prod Y) (U, V)) (hx' : schemeMap (Map.fst X Y) x ∈ member X W) :
    x ∈ member (X.prod Y) (W, V) := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, hw⟩ := hx'
  obtain ⟨g, hg⟩ := exists_isLocalizationAway X h
  have h1 : letI := (Algebra.TensorProduct.map (X.res h) (Y.res (le_refl V))).toRingHom.toAlgebra
      IsLocalization.Away (g ⊗ₜ[ℂ] (1 : Y.ring V)) (X.ring W ⊗[ℂ] Y.ring V) := by
    refine Algebra.TensorProduct.isLocalizationAway_map _ _ _ _ hg ?_
    let := (Y.res (le_refl V)).toRingHom.toAlgebra
    exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      ⟨fun a b hab => (Y.res_self V a).symm.trans (hab.trans (Y.res_self V b)),
        fun a => ⟨a, Y.res_self V a⟩⟩
  have h2 : Spec.map (CommRingCat.ofHom (X.res h).toRingHom) w =
      Spec.map (CommRingCat.ofHom ((Map.fst X Y).app (U, V)).toRingHom) z := by
    refine (memberHom X U).isOpenEmbedding.injective ?_
    rw [← Scheme.Hom.comp_apply, specMap_memberHom, hw, ← Scheme.Hom.comp_apply,
      memberHom_schemeMap]
    rfl
  have h3 : (z : PrimeSpectrum (X.ring U ⊗[ℂ] Y.ring V)) ∈
      PrimeSpectrum.basicOpen (g ⊗ₜ[ℂ] (1 : Y.ring V)) := by
    let := (X.res h).toRingHom.toAlgebra
    have h4 : (Spec.map (CommRingCat.ofHom (X.res h).toRingHom) w : PrimeSpectrum (X.ring U)) ∈
        PrimeSpectrum.basicOpen g :=
      (PrimeSpectrum.localization_away_comap_range (X.ring W) g).le ⟨w, rfl⟩
    rw [h2] at h4
    exact h4
  let := (Algebra.TensorProduct.map (X.res h) (Y.res (le_refl V))).toRingHom.toAlgebra
  obtain ⟨y, hy⟩ := (PrimeSpectrum.localization_away_comap_range (X.ring W ⊗[ℂ] Y.ring V)
    (g ⊗ₜ[ℂ] (1 : Y.ring V))).ge h3
  refine ⟨y, ?_⟩
  rw [← specMap_memberHom (X.prod Y) (show (U, V) ≤ (W, V) from ⟨h, le_rfl⟩)]
  exact congrArg (memberHom (X.prod Y) (U, V)) hy

/-- The open of a product over a smaller open of the second factor. -/
theorem mem_member_prod_of_snd {U : P} {V W : Q} (h : V ≤ W) {x : coverScheme (X.prod Y)}
    (hx : x ∈ member (X.prod Y) (U, V)) (hx' : schemeMap (Map.snd X Y) x ∈ member Y W) :
    x ∈ member (X.prod Y) (U, W) := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, hw⟩ := hx'
  obtain ⟨g, hg⟩ := exists_isLocalizationAway Y h
  have h1 : letI := (Algebra.TensorProduct.map (X.res (le_refl U)) (Y.res h)).toRingHom.toAlgebra
      IsLocalization.Away ((1 : X.ring U) ⊗ₜ[ℂ] g) (X.ring U ⊗[ℂ] Y.ring W) := by
    refine Algebra.TensorProduct.isLocalizationAway_map _ _ _ _ ?_ hg
    let := (X.res (le_refl U)).toRingHom.toAlgebra
    exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      ⟨fun a b hab => (X.res_self U a).symm.trans (hab.trans (X.res_self U b)),
        fun a => ⟨a, X.res_self U a⟩⟩
  have h2 : Spec.map (CommRingCat.ofHom (Y.res h).toRingHom) w =
      Spec.map (CommRingCat.ofHom ((Map.snd X Y).app (U, V)).toRingHom) z := by
    refine (memberHom Y V).isOpenEmbedding.injective ?_
    rw [← Scheme.Hom.comp_apply, specMap_memberHom, hw, ← Scheme.Hom.comp_apply,
      memberHom_schemeMap]
    rfl
  have h3 : (z : PrimeSpectrum (X.ring U ⊗[ℂ] Y.ring V)) ∈
      PrimeSpectrum.basicOpen ((1 : X.ring U) ⊗ₜ[ℂ] g) := by
    let := (Y.res h).toRingHom.toAlgebra
    have h4 : (Spec.map (CommRingCat.ofHom (Y.res h).toRingHom) w : PrimeSpectrum (Y.ring V)) ∈
        PrimeSpectrum.basicOpen g :=
      (PrimeSpectrum.localization_away_comap_range (Y.ring W) g).le ⟨w, rfl⟩
    rw [h2] at h4
    exact h4
  let := (Algebra.TensorProduct.map (X.res (le_refl U)) (Y.res h)).toRingHom.toAlgebra
  obtain ⟨y, hy⟩ := (PrimeSpectrum.localization_away_comap_range (X.ring U ⊗[ℂ] Y.ring W)
    ((1 : X.ring U) ⊗ₜ[ℂ] g)).ge h3
  refine ⟨y, ?_⟩
  rw [← specMap_memberHom (X.prod Y) (show (U, V) ≤ (U, W) from ⟨le_rfl, h⟩)]
  exact congrArg (memberHom (X.prod Y) (U, V)) hy

/-- A member of a product is the locus over two members. -/
theorem mem_member_prod {U : P} {V : Q} {x : coverScheme (X.prod Y)} :
    x ∈ member (X.prod Y) (U, V) ↔
      schemeMap (Map.fst X Y) x ∈ member X U ∧ schemeMap (Map.snd X Y) x ∈ member Y V := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, memberHom_schemeMap,
      memberHom_schemeMap]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨U', V'⟩, hx⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((iSup_member (X.prod Y)).ge (show x ∈ (⊤ : (coverScheme (X.prod Y)).Opens) from trivial))
    obtain ⟨W, hW⟩ := hX.exists_isLUB U U'
    obtain ⟨W', hW'⟩ := hY.exists_isLUB V V'
    have h3 : schemeMap (Map.fst X Y) x ∈ member X U' := by
      obtain ⟨z, rfl⟩ := hx
      rw [← Scheme.Hom.comp_apply, memberHom_schemeMap]
      exact ⟨_, rfl⟩
    have h4 : schemeMap (Map.snd X Y) x ∈ member Y V' := by
      obtain ⟨z, rfl⟩ := hx
      rw [← Scheme.Hom.comp_apply, memberHom_schemeMap]
      exact ⟨_, rfl⟩
    have h5 := mem_member_prod_of_snd (hW'.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (mem_member_prod_of_fst (hW.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hx
        ((member_inf_member X hW).le ⟨h1, h3⟩)) ((member_inf_member Y hW').le ⟨h2, h4⟩)
    exact member_anti (X.prod Y)
      (show (U, V) ≤ (W, W') from ⟨hW.1 (Set.mem_insert _ _), hW'.1 (Set.mem_insert _ _)⟩) h5

/-- A morphism is an isomorphism if it is one over the members of an open cover. -/
theorem isIso_of_openCover {S T : Scheme.{0}} (f : S ⟶ T) (𝒱 : T.OpenCover)
    (h : ∀ i, ∃ (Z : Scheme.{0}) (a : Z ⟶ S) (e : Z ≅ 𝒱.X i), IsPullback a e.hom f (𝒱.f i)) :
    IsIso f := by
  refine (MorphismProperty.isomorphisms.iff f).1
    (IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme.{0}) 𝒱
      fun i => ?_)
  obtain ⟨Z, a, e, h1⟩ := h i
  have h2 : 𝒱.pullbackHom f i = (h1.isoPullback.symm ≪≫ e).hom := h1.isoPullback_inv_snd.symm
  rw [h2]
  exact (MorphismProperty.isomorphisms.iff _).2 (Iso.isIso_hom _)

/-- The product of a member of each of two covers. -/
theorem isPullback_tensorProduct (U : P) (V : Q) :
    IsPullback (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : X.ring U →+* X.ring U ⊗[ℂ] Y.ring V)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Y.ring V →ₐ[ℂ] X.ring U ⊗[ℂ] Y.ring V).toRingHom))
      (memberHom X U ≫ toSpecComplex X) (memberHom Y V ≫ toSpecComplex Y) := by
  rw [memberHom_toSpecComplex, memberHom_toSpecComplex]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct ℂ (X.ring U) (Y.ring V))

/-- A member of a product is the product of the members. -/
def memberProdIso (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) [IsSmoothVariety X]
    [IsSmoothVariety Y] (U : P) (V : Q) : Spec (.of ((X.prod Y).ring (U, V))) ≅
      pullback (memberHom X U ≫ toSpecComplex X) (memberHom Y V ≫ toSpecComplex Y) :=
  (isPullback_tensorProduct U V).isoPullback

theorem memberProdIso_hom_fst (U : P) (V : Q) :
    (memberProdIso X Y U V).hom ≫ pullback.fst _ _ ≫ memberHom X U =
      memberHom (X.prod Y) (U, V) ≫ schemeMap (Map.fst X Y) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ memberHom X U)
    (isPullback_tensorProduct U V).isoPullback_hom_fst).trans
      (memberHom_schemeMap (Map.fst X Y) (U, V)).symm)

theorem memberProdIso_hom_snd (U : P) (V : Q) :
    (memberProdIso X Y U V).hom ≫ pullback.snd _ _ ≫ memberHom Y V =
      memberHom (X.prod Y) (U, V) ≫ schemeMap (Map.snd X Y) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ memberHom Y V)
    (isPullback_tensorProduct U V).isoPullback_hom_snd).trans
      (memberHom_schemeMap (Map.snd X Y) (U, V)).symm)

/-- The canonical morphism from the scheme of a product to the product of the schemes. -/
def prodHom (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) [IsSmoothVariety X]
    [IsSmoothVariety Y] : coverScheme (X.prod Y) ⟶ pullback (toSpecComplex X) (toSpecComplex Y) :=
  pullback.lift (schemeMap (Map.fst X Y)) (schemeMap (Map.snd X Y))
    (by rw [schemeMap_toSpecComplex, schemeMap_toSpecComplex])

/-- The product of a member of each of two covers, as an open of the product. -/
def memberProdHom (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) [IsSmoothVariety X]
    [IsSmoothVariety Y] (U : P) (V : Q) :
    pullback (memberHom X U ≫ toSpecComplex X) (memberHom Y V ≫ toSpecComplex Y) ⟶
      pullback (toSpecComplex X) (toSpecComplex Y) :=
  pullback.map _ _ _ _ (memberHom X U) (memberHom Y V) (𝟙 _) (Category.comp_id _)
    (Category.comp_id _)

instance (U : P) (V : Q) : IsOpenImmersion (memberProdHom X Y U V) :=
  Scheme.Cover.map_prop (Scheme.Pullback.openCoverOfLeftRight
    (Scheme.IsLocallyDirected.openCover (specDiagram X))
    (Scheme.IsLocallyDirected.openCover (specDiagram Y)) (toSpecComplex X)
    (toSpecComplex Y)) (op U, op V)

theorem isPullback_memberHom_prodHom (U : P) (V : Q) :
    IsPullback (memberHom (X.prod Y) (U, V)) (memberProdIso X Y U V).hom (prodHom X Y)
      (memberProdHom X Y U V) := by
  refine (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_).flip
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prodHom, memberProdHom, pullback.lift_fst,
        pullback.map, pullback.lift_fst, memberProdIso_hom_fst]
    · rw [Category.assoc, Category.assoc, prodHom, memberProdHom, pullback.lift_snd,
        pullback.map, pullback.lift_snd, memberProdIso_hom_snd]
  · refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
    refine Iff.trans ?_ (mem_member_prod (x := x) (U := U) (V := V)).symm
    show prodHom X Y x ∈ Set.range (memberProdHom X Y U V) ↔ _
    rw [memberProdHom, Scheme.Pullback.range_map]
    show ((pullback.fst (toSpecComplex X) (toSpecComplex Y)) (prodHom X Y x) ∈
        Set.range (memberHom X U) ∧
      (pullback.snd (toSpecComplex X) (toSpecComplex Y)) (prodHom X Y x) ∈
        Set.range (memberHom Y V)) ↔ _
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, prodHom, pullback.lift_fst,
      pullback.lift_snd]
    rfl

instance : IsIso (prodHom X Y) :=
  isIso_of_openCover _ (Scheme.Pullback.openCoverOfLeftRight
    (Scheme.IsLocallyDirected.openCover (specDiagram X))
    (Scheme.IsLocallyDirected.openCover (specDiagram Y)) _ _) fun W =>
      ⟨_, memberHom (X.prod Y) (W.1.unop, W.2.unop), memberProdIso X Y _ _,
        isPullback_memberHom_prodHom W.1.unop W.2.unop⟩

/-- **The scheme of a product is the product of the schemes.** -/
theorem isPullback_schemeMap_prod : IsPullback (schemeMap (Map.fst X Y)) (schemeMap (Map.snd X Y))
    (toSpecComplex X) (toSpecComplex Y) :=
  IsPullback.of_iso_pullback
    ⟨(schemeMap_toSpecComplex _).trans (schemeMap_toSpecComplex _).symm⟩ (asIso (prodHom X Y))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end FurtherTheory.EquivariantSheaf

end
