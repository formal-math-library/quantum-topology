import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.FrobeniusPairs

/-!
# Constructible `ℓ`-adic sheaves of modules on a variety

Let `X` be a separated scheme of finite type over a field, regarded as the quotient of `X` by the
trivial group, and `R` a ring whose quotients by the powers of `ℓ` are finite, such as the ring of
integers of a finite extension of the `ℓ`-adic numbers. The constructible `ℓ`-adic sheaves of
`R`-modules on this quotient stack are the `ℓ`-adic sheaves of `R`-modules on the étale site of the
base change of `X`.

## Main definitions

* `WebsterWilliamson.SmallSite.restrictEtale X F R ℓ`: the restriction to the étale site of the base
  change of `X`.
* `WebsterWilliamson.SmallSite.restrictVarietySystem X R ℓ`: the restriction to the étale site of
  `X` itself.

## Main results

* `WebsterWilliamson.SmallSite.ellAdicSheaf_iff`: the `ℓ`-adic sheaves of modules are those whose
  abelian sheaves are `ℓ`-adic sheaves.
* `WebsterWilliamson.SmallSite.isEquivalence_restrictEtale`,
  `WebsterWilliamson.SmallSite.isEquivalence_restrictVarietySystem`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

/-- Constructible sheaves are closed under isomorphisms. -/
theorem isStratifiedConstructibleEtale_of_iso {Y : Scheme.{0}}
    {M N : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0}} (e : M ≅ N)
    (h : Y.IsStratifiedConstructibleEtale M) : Y.IsStratifiedConstructibleEtale N := by
  obtain ⟨⟨ι, hι, Z, i, hi, hi', h₁, h₂, h₃⟩, h₄⟩ := h
  refine ⟨⟨ι, hι, Z, i, hi, hi', h₁, h₂, fun t ↦ ?_⟩, fun x ↦ ?_⟩
  · obtain ⟨R, hR, h⟩ := h₃ t
    refine ⟨R, hR, fun W f hf ↦ ?_⟩
    obtain ⟨A, ⟨j⟩⟩ := h f hf
    exact ⟨A, ⟨Functor.isoWhiskerLeft _ ((sheafToPresheaf _ _).mapIso
      (((i t).etaleInverseImage AddCommGrpCat.{0}).mapIso e.symm)) ≪≫ j⟩⟩
  · have := h₄ x
    exact .of_equiv _ (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{0})).mapIso
      e).addCommGroupIsoToAddEquiv.toEquiv

/-- The `ℓ`-adic sheaves of `R`-modules on a scheme are the projective systems of sheaves of
`R`-modules whose abelian sheaves form an `ℓ`-adic sheaf. -/
theorem ellAdicSheaf_iff {ℓ : ℕ} {R : Type} [CommRing R] {Y : Scheme.{0}}
    {M : ℕᵒᵖ ⥤ EtaleDuality.EtaleSheaf R Y} : ellAdicSheaf ℓ R Y M ↔
      ∃ N : Y.EllAdicSheaf ℓ, Nonempty (Functor.ofOpSequence N.transition ≅
        M ⋙ sheafCompose _ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})) := by
  let T : EtaleDuality.EtaleSheaf R Y ⥤ Sheaf Y.smallEtaleTopology AddCommGrpCat.{0} :=
    sheafCompose _ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
  have : PreservesFiniteLimits T := inferInstance
  have : PreservesFiniteColimits T := inferInstance
  have : T.Additive := Functor.additive_of_preserves_binary_products T
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨(h.comp T).toAdicSystem, fun m ↦ h' (op m)⟩, ⟨ofOpSequenceIso (M ⋙ T)⟩⟩
  · rintro ⟨N, ⟨e⟩⟩
    exact ⟨.of_comp T ((IsAdic ℓ).prop_of_iso e (isAdic_ofOpSequence N.toAdicSystem)),
      fun m ↦ isStratifiedConstructibleEtale_of_iso (e.app m) (N.constructible m.unop)⟩

instance (ℓ : ℕ) (R : Type) [CommRing R] (Y : Scheme.{0}) :
    (ellAdicSheaf ℓ R Y).IsClosedUnderIsomorphisms where
  of_iso e h :=
    have ⟨N, ⟨i⟩⟩ := ellAdicSheaf_iff.1 h
    ellAdicSheaf_iff.2 ⟨N, ⟨i ≪≫ Functor.isoWhiskerRight e _⟩⟩

variable {k : Type} [Field k] {X : Over (Spec (.of k))} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {R : Type} [CommRing R]
  {ℓ : ℕ}

section

variable {Y : Scheme.{0}} (E : Sheaf (Scheme.AffineEtale.topology (baseChange X F))
  (ModuleCat.{0} R) ≌ EtaleDuality.EtaleSheaf R Y)

/-- The maps from a sheaf that is compatible with inverse images are the maps from its restriction
to the étale site. -/
theorem bijective_map_toEtaleSite_comp
    {K L : Sheaf (lisseEtaleTopology (schemeStack X) F) (ModuleCat.{0} R)}
    (hK : IsCartesian _ F R K) :
    Function.Bijective ((toEtaleSite X F R ⋙ E.functor).map : (K ⟶ L) → _) :=
  (E.fullyFaithfulFunctor.map_bijective _ _).comp
    (bijective_map_toEtaleSite ((isSchemeSite _ F).isCartesian_iff.2 fun f ↦ hK f))

/-- If the constructible `ℓ`-adic sheaves on `X` are the systems that are compatible with inverse
images and whose restrictions are `ℓ`-adic sheaves, then the restriction is an equivalence. -/
theorem isEquivalence_lift (h : ∀ K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology (schemeStack X) F)
      (ModuleCat.{0} R), Weil.IsConstructible ℓ K ↔ (∀ m, IsCartesian _ F R (K.obj (op m))) ∧
        ellAdicSheaf ℓ R Y (K ⋙ toEtaleSite X F R ⋙ E.functor)) :
    ((ellAdicSheaf ℓ R Y).lift ((Weil.IsConstructible (S := schemeStack X) (F := F) (R := R) ℓ).ι ⋙
      (Functor.whiskeringRight _ _ _).obj (toEtaleSite X F R ⋙ E.functor))
        fun K ↦ ((h _).1 K.property).2).IsEquivalence := by
  have h' (K L : (Weil.IsConstructible (S := schemeStack X) (F := F) (R := R) ℓ).FullSubcategory) :
      Function.Bijective fun α : K.obj ⟶ L.obj ↦
        Functor.whiskerRight α (toEtaleSite X F R ⋙ E.functor) :=
    have h' (m n : ℕᵒᵖ) : Function.Bijective
        ((toEtaleSite X F R ⋙ E.functor).map : (K.obj.obj m ⟶ L.obj.obj n) → _) :=
      bijective_map_toEtaleSite_comp E fun _ _ f ↦ (K.property m.unop).2.1 f
    bijective_whiskerRight (fun m n ↦ (h' m n).injective) fun m ↦ (h' m m).surjective
  refine { faithful := ⟨fun {K L f g} e ↦ ?_⟩, full := ⟨fun {K L} g ↦ ?_⟩, essSurj := ⟨fun H ↦ ?_⟩ }
  · exact ObjectProperty.hom_ext _ ((h' K L).injective congr(($e).hom))
  · obtain ⟨α, hα⟩ := (h' K L).surjective g.hom
    exact ⟨ObjectProperty.homMk α, ObjectProperty.hom_ext _ hα⟩
  · let K := H.obj ⋙ E.inverse ⋙ ofEtaleSite X F R
    let e : K ⋙ toEtaleSite X F R ⋙ E.functor ≅ H.obj :=
      Functor.isoWhiskerLeft (H.obj ⋙ E.inverse) (Functor.isoWhiskerRight
        (asIso (etaleSiteAdjunction X F R).unit).symm E.functor) ≪≫
          Functor.isoWhiskerLeft H.obj E.counitIso
    exact ⟨⟨K, (h K).2 ⟨fun _ _ _ f ↦ (isSchemeSite _ F).isCartesian_iff.1
      (isCartesian_ofEtaleSite _) f, (ellAdicSheaf ℓ R Y).prop_of_iso e.symm H.property⟩⟩,
        ⟨(ellAdicSheaf ℓ R Y).isoMk e⟩⟩

end

variable (X F R) in
/-- The restriction of sheaves of modules on the lisse-étale site of `X` to the étale site of the
base change of `X`. -/
abbrev etaleModules : Sheaf (lisseEtaleTopology (schemeStack X) F) (ModuleCat.{0} R) ⥤
    EtaleDuality.EtaleSheaf R (baseChange X F) :=
  toEtaleSite X F R ⋙ (Scheme.AffineEtale.sheafEquiv (baseChange X F) (ModuleCat.{0} R)).functor

variable [QuasiCompact X.hom]

/-- The restriction of a constructible `ℓ`-adic sheaf to the étale site of the base change of `X` is
an `ℓ`-adic sheaf. -/
theorem ellAdicSheaf_etaleModules
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology (schemeStack X) F) (ModuleCat.{0} R)}
    (h : Weil.IsConstructible ℓ K) : ellAdicSheaf ℓ R _ (K ⋙ etaleModules X F R) :=
  ellAdicSheaf_iff.2 (exists_ellAdicSheaf h)

variable (X F R ℓ)

/-- The restriction of the constructible `ℓ`-adic sheaves on `X` to the étale site of the base
change of `X`. -/
def restrictEtale :
    (Weil.IsConstructible (S := schemeStack X) (F := F) (R := R) ℓ).FullSubcategory ⥤
      (ellAdicSheaf ℓ R (baseChange X F)).FullSubcategory :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj (etaleModules X F R))
      fun K ↦ ellAdicSheaf_etaleModules K.property

/-- The constructible `ℓ`-adic sheaves on `X` are the `ℓ`-adic sheaves on the étale site of the base
change of `X`. -/
instance isEquivalence_restrictEtale [∀ m : ℕ, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ m)] :
    (restrictEtale X F R ℓ).IsEquivalence :=
  isEquivalence_lift _ fun _ ↦ ⟨fun h ↦ ⟨fun m _ _ f ↦ (h m).2.1 f, ellAdicSheaf_etaleModules h⟩,
    fun ⟨hK, h⟩ ↦ have ⟨_, ⟨i⟩⟩ := ellAdicSheaf_iff.1 h; isConstructible_of_ellAdicSheaf hK i⟩

variable {X R ℓ} {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology (schemeStack X) k) (ModuleCat.{0} R)}

/-- The restriction of a constructible `ℓ`-adic sheaf over `k` to the étale site of `X` is an
`ℓ`-adic sheaf. -/
theorem ellAdicSheaf_toVariety (h : Weil.IsConstructible ℓ K) :
    ellAdicSheaf ℓ R _ (K ⋙ toVariety X R) :=
  ⟨IsAdic.comp (fun m ↦ (h m).2.2) _, fun m ↦
    constructibleEtaleSheaf_toVariety ⟨(h m.unop).1, (h m.unop).2.1⟩⟩

/-- A system over `k` that is compatible with inverse images is a constructible `ℓ`-adic sheaf, if
its restriction to the étale site of `X` is an `ℓ`-adic sheaf. -/
theorem isConstructible_of_toVariety [∀ m : ℕ, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ m)]
    (hK : ∀ m, IsCartesian _ k R (K.obj (op m))) (h : ellAdicSheaf ℓ R _ (K ⋙ toVariety X R)) :
    Weil.IsConstructible ℓ K := fun m ↦ by
  have : (etaleSheafEquivalence X R).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  have h₁ : IsAdic ℓ (K ⋙ toEtaleSite X k R) := .of_comp (etaleSheafEquivalence X R).functor h.1
  have h₂ : IsAdic ℓ K := isAdic_of_etaleRestriction hK (h₁.comp (abelianSheaf R (baseChange X k)))
  have : Finite (R ⧸ Ideal.span {(ℓ : R) ^ m}) := by
    rw [← Ideal.span_singleton_pow]
    infer_instance
  have h₃ := isConstructibleSheaf_of_toVariety (V := K.obj (op m)) (a := (ℓ : R) ^ m) (fun p s ↦ by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact congr(($(h₂.pow_smul_id m)).hom.app p s)) (fun f ↦ hK m f) (h.2 (op m))
  exact ⟨h₃.1, h₃.2, h₂ m⟩

variable (X R ℓ)

/-- The restriction of the constructible `ℓ`-adic sheaves over `k` to the étale site of `X`. -/
def restrictVarietySystem :
    (Weil.IsConstructible (S := schemeStack X) (F := k) (R := R) ℓ).FullSubcategory ⥤
      (ellAdicSheaf ℓ R X.left).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj (toVariety X R))
    fun K ↦ ellAdicSheaf_toVariety K.property

/-- The constructible `ℓ`-adic sheaves over `k` are the `ℓ`-adic sheaves on the étale site of `X`.
-/
instance isEquivalence_restrictVarietySystem [∀ m : ℕ, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ m)] :
    (restrictVarietySystem X R ℓ).IsEquivalence :=
  isEquivalence_lift _ fun _ ↦ ⟨fun h ↦ ⟨fun m _ _ f ↦ (h m).2.1 f, ellAdicSheaf_toVariety h⟩,
    fun ⟨hK, h⟩ ↦ isConstructible_of_toVariety hK h⟩

end WebsterWilliamson.SmallSite
