import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.SchemeSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.Systems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.TorsionModules

/-!
# Constructible `ℓ`-adic sheaves on a variety

Let `X` be a separated scheme of finite type over a field, regarded as the quotient of `X` by the
trivial group. The constructible `ℓ`-adic sheaves on this quotient stack are the `ℓ`-adic sheaves on
the étale site of the base change of `X`.

## Main results

* `WebsterWilliamson.SmallSite.exists_ellAdicSheaf`
* `WebsterWilliamson.SmallSite.exists_isConstructible`
* `WebsterWilliamson.SmallSite.constructibleRestriction_full_faithful_essImage`: the restriction is
  an equivalence of categories.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

variable {k : Type} [Field k] (X : Over (Spec (.of k))) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [LocallyOfFiniteType X.hom] [IsSeparated X.hom] (R : Type) [CommRing R]

/-- The restriction of sheaves of modules on the lisse-étale site of `X` to the étale site of the
base change of `X`, as abelian sheaves. -/
abbrev etaleRestriction : Sheaf (lisseEtaleTopology (schemeStack X) F) (ModuleCat.{0} R) ⥤
    Sheaf (baseChange X F).smallEtaleTopology AddCommGrpCat.{0} :=
  toEtaleSite X F R ⋙ abelianSheaf R (baseChange X F)

instance : (toEtaleSite X F R).Additive where

instance : (etaleRestriction X F R).Additive :=
  Functor.additive_of_preserves_binary_products _

instance noetherianSpace_baseChange [QuasiCompact X.hom] :
    TopologicalSpace.NoetherianSpace (baseChange X F) := by
  let f : baseChange X F ⟶ Spec (.of F) := pullback.snd _ _
  have : IsLocallyNoetherian (baseChange X F) := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace (baseChange X F) := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian (baseChange X F) := {}
  infer_instance

variable {X F R} {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology (schemeStack X) F) (ModuleCat.{0} R)} {ℓ : ℕ}

/-- The restriction of a constructible `ℓ`-adic sheaf to the étale site of the base change of `X` is
an `ℓ`-adic sheaf. -/
theorem exists_ellAdicSheaf [QuasiCompact X.hom] (h : Weil.IsConstructible ℓ K) :
    ∃ M : (baseChange X F).EllAdicSheaf ℓ,
      Nonempty (Functor.ofOpSequence M.transition ≅ K ⋙ etaleRestriction X F R) := by
  have h' : IsAdic ℓ (K ⋙ etaleRestriction X F R) := IsAdic.comp (fun m ↦ (h m).2.2) _
  refine ⟨⟨h'.toAdicSystem, fun m ↦ isStratifiedConstructibleEtale_iff.2 fun Z hZ hZ' ↦ ?_⟩,
    ⟨ofOpSequenceIso (K ⋙ etaleRestriction X F R)⟩⟩
  obtain ⟨x, hx⟩ := hZ'.1
  obtain ⟨A, j, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := baseChange X F) (x := x) (U := ⊤) trivial
  let c : (baseChange X F).AffineEtale := .mk j
  obtain ⟨U, hU, ⟨z, hz, hz'⟩, h₁⟩ := (h m).1 ((etaleToLisse X F).obj c) (j ⁻¹' Z)
    (hZ.preimage j.continuous) ⟨⟨y, hx⟩, hZ'.2.preimage j.isOpenEmbedding⟩
  refine ⟨j '' U, j.isOpenEmbedding.isOpenMap _ hU, ⟨j z, hz, z, hz', rfl⟩, ?_⟩
  have h₂ := ((isEtaleFibration_etaleToLisse X F).isLocallyConstantOn_iff (isSchemeSite _ F)
    (p := c)).2 h₁
  have h₃ : j ⁻¹' (Z ∩ j '' U) ⊆ j ⁻¹' Z ∩ U := fun y hy ↦
    ⟨hy.1, j.isOpenEmbedding.injective.mem_set_image.1 hy.2⟩
  exact (isLocallyConstantOn_abelianSheaf (K := (toEtaleSite X F R).obj (K.obj (op m))) (c := c)
    (h₂.mono h₃)).mono fun x hx ↦ ⟨hx, hx.2.imp fun _ ↦ And.right⟩

instance : (abelianSheaf R (baseChange X F)).Faithful :=
  inferInstance

instance : (abelianSheaf R (baseChange X F)).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- If a system of sheaves on the lisse-étale site is compatible with inverse images, then its
members are the quotients by powers of `ℓ` of the next ones, if this holds on the étale site of the
base change of `X`. -/
theorem isAdic_of_etaleRestriction (hK : ∀ m, IsCartesian _ F R (K.obj (op m)))
    (h : IsAdic ℓ (K ⋙ etaleRestriction X F R)) : IsAdic ℓ K := by
  have h₁ : IsAdic ℓ (K ⋙ toEtaleSite X F R) := .of_comp (abelianSheaf R (baseChange X F)) h
  have : (ofEtaleSite X F R).Additive := (etaleSiteAdjunction X F R).left_adjoint_additive
  have := (etaleSiteAdjunction X F R).leftAdjoint_preservesColimits
  have h₂ : IsAdic ℓ ((K ⋙ toEtaleSite X F R) ⋙ ofEtaleSite X F R) := h₁.comp _
  let c : (K ⋙ toEtaleSite X F R) ⋙ ofEtaleSite X F R ⟶ K :=
    Functor.whiskerLeft K (etaleSiteAdjunction X F R).counit
  have (m : ℕᵒᵖ) : IsIso (c.app m) :=
    isIso_counit_app ((isSchemeSite _ F).isCartesian_iff.2 fun f ↦ hK m.unop f)
  have : IsIso c := NatIso.isIso_of_isIso_app c
  exact (IsAdic ℓ).prop_of_iso (asIso c) h₂

/-- A system of sheaves on the lisse-étale site is a constructible `ℓ`-adic sheaf, if it is
compatible with inverse images and its restriction to the étale site of the base change of `X` is an
`ℓ`-adic sheaf. -/
theorem isConstructible_of_ellAdicSheaf [QuasiCompact X.hom]
    [∀ m : ℕ, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ m)] (hK : ∀ m, IsCartesian _ F R (K.obj (op m)))
    {M : (baseChange X F).EllAdicSheaf ℓ}
    (e : Functor.ofOpSequence M.transition ≅ K ⋙ etaleRestriction X F R) :
    Weil.IsConstructible ℓ K := fun m ↦ by
  have h := isAdic_of_etaleRestriction hK
    ((IsAdic ℓ).prop_of_iso e (isAdic_ofOpSequence M.toAdicSystem))
  refine ⟨fun p Z _ hZ ↦ ?_, fun f ↦ hK m f, h m⟩
  have : Finite (R ⧸ Ideal.span {(ℓ : R) ^ m}) := by
    rw [← Ideal.span_singleton_pow]
    infer_instance
  refine (isEtaleFibration_etaleToLisse X F).exists_isLocallyConstantOn (isSchemeSite _ F)
    (fun f ↦ hK m f) (fun p P ↦ ?_) (fun c Z hZ hZ' ↦ ?_) p Z hZ
  · obtain ⟨q, a, c, h⟩ := exists_isOpenEmbedding P
    exact ⟨q, a, c, h⟩
  · obtain ⟨U, hU, h₁, h₂⟩ := isStratifiedConstructibleEtale_iff.1 (M.constructible m)
      (closure (c.hom '' Z)) isClosed_closure
        (hZ'.image c.hom c.hom.continuous.continuousOn).closure
    refine ⟨c.hom ⁻¹' U, hU.preimage c.hom.continuous, ?_, ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := (closure_inter_open_nonempty_iff hU).1 h₁
      exact ⟨y, hy, hy'⟩
    · refine (isLocallyConstantOn_of_abelianSheaf (a := (ℓ : R) ^ m) (c := c)
        (K := (toEtaleSite X F R).obj (K.obj (op m))) (fun d s ↦ ?_)
          (h₂.of_iso (e.app (op m)))).mono fun y hy ↦ ⟨subset_closure ⟨y, hy.1, rfl⟩, hy.2⟩
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      exact congr(($(h.pow_smul_id m)).hom.app _ s)

/-- Let `T` be a functor that is faithful on maps between members of two systems, and full on maps
between members with the same index. Then the maps of systems are those of their images. -/
theorem bijective_whiskerRight {A B C : Type*} [Category* A] [Category* B] [Category* C] {T : A ⥤ B}
    {H H' : C ⥤ A} (h : ∀ c d, Function.Injective (T.map : (H.obj c ⟶ H'.obj d) → _))
    (h' : ∀ c, Function.Surjective (T.map : (H.obj c ⟶ H'.obj c) → _)) :
    Function.Bijective (fun α : H ⟶ H' ↦ Functor.whiskerRight α T) := by
  refine ⟨fun α β e ↦ NatTrans.ext (funext fun c ↦ h c c congr(($e).app c)), fun β ↦ ?_⟩
  choose α hα using fun c ↦ h' c (β.app c)
  refine ⟨⟨α, fun c d f ↦ h c d ?_⟩, NatTrans.ext (funext hα)⟩
  rw [T.map_comp, T.map_comp, hα, hα]
  exact β.naturality f

theorem injective_map_etaleRestriction
    {K L : Sheaf (lisseEtaleTopology (schemeStack X) F) (ModuleCat.{0} R)}
    (hK : IsCartesian _ F R K) : Function.Injective ((etaleRestriction X F R).map : (K ⟶ L) → _) :=
  (abelianSheaf R (baseChange X F)).map_injective.comp
    (bijective_map_toEtaleSite ((isSchemeSite _ F).isCartesian_iff.2 fun f ↦ hK f)).injective

section Padic

variable [Fact ℓ.Prime] {m : ℕ}

theorem surjective_map_etaleRestriction
    {K L : Sheaf (lisseEtaleTopology (schemeStack X) F) (ModuleCat.{0} ℤ_[ℓ])}
    (hK : IsCartesian _ F ℤ_[ℓ] K) (hL : ℓ ^ m • 𝟙 L = 0) :
    Function.Surjective ((etaleRestriction X F ℤ_[ℓ]).map : (K ⟶ L) → _) := by
  let E := Scheme.AffineEtale.sheafEquiv (baseChange X F) (ModuleCat.{0} ℤ_[ℓ])
  have : (toEtaleSite X F ℤ_[ℓ] ⋙ E.functor).Additive :=
    Functor.additive_of_preserves_binary_products _
  have h : ℓ ^ m • 𝟙 ((toEtaleSite X F ℤ_[ℓ] ⋙ E.functor).obj L) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hL, Functor.map_zero]
  exact (PadicSheaf.map_surjective h).comp (E.functor.map_surjective.comp
    (bijective_map_toEtaleSite ((isSchemeSite _ F).isCartesian_iff.2 fun f ↦ hK f)).surjective)

/-- Every abelian sheaf on the étale site of the base change of `X` that a power of `ℓ` kills is the
restriction of a sheaf of modules that is compatible with inverse images. -/
theorem exists_etaleRestriction_iso
    {M : Sheaf (baseChange X F).smallEtaleTopology AddCommGrpCat.{0}} (hM : ℓ ^ m • 𝟙 M = 0) :
    ∃ K, IsCartesian _ F ℤ_[ℓ] K ∧ Nonempty ((etaleRestriction X F ℤ_[ℓ]).obj K ≅ M) := by
  let E := Scheme.AffineEtale.sheafEquiv (baseChange X F) (ModuleCat.{0} ℤ_[ℓ])
  obtain ⟨N, ⟨e⟩⟩ := PadicSheaf.exists_nonempty_iso hM
  refine ⟨(ofEtaleSite X F ℤ_[ℓ]).obj (E.inverse.obj N), fun _ _ f ↦
    (isSchemeSite _ F).isCartesian_iff.1 (isCartesian_ofEtaleSite _) f, ⟨?_⟩⟩
  let i := (abelianSheaf ℤ_[ℓ] (baseChange X F)).mapIso
    (asIso ((etaleSiteAdjunction X F ℤ_[ℓ]).unit.app (E.inverse.obj N))).symm
  exact i ≪≫ (sheafCompose (baseChange X F).smallEtaleTopology
    (forget₂ (ModuleCat.{0} ℤ_[ℓ]) AddCommGrpCat.{0})).mapIso (E.counitIso.app N) ≪≫ e

variable (ℓ m) in
instance finite_padicInt_quotient : Finite (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ m) := by
  rw [Ideal.span_singleton_pow, ← PadicInt.ker_toZModPow]
  exact .of_injective _ (RingHom.kerLift_injective (PadicInt.toZModPow (p := ℓ) m))

/-- Every `ℓ`-adic sheaf on the étale site of the base change of `X` is the restriction of a
constructible `ℓ`-adic sheaf. -/
theorem exists_isConstructible [QuasiCompact X.hom] (M : (baseChange X F).EllAdicSheaf ℓ) :
    ∃ K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology (schemeStack X) F) (ModuleCat.{0} ℤ_[ℓ]),
      Weil.IsConstructible ℓ K ∧
        Nonempty (Functor.ofOpSequence M.transition ≅ K ⋙ etaleRestriction X F ℤ_[ℓ]) := by
  let T := etaleRestriction X F ℤ_[ℓ]
  have hM (m : ℕ) : ℓ ^ m • 𝟙 (M.obj m) = 0 := (isAdic_ofOpSequence M.toAdicSystem).pow_smul_id m
  choose N hN i using fun m ↦ exists_etaleRestriction_iso (X := X) (F := F) (hM m)
  have hN' (m : ℕ) : ℓ ^ m • 𝟙 (N m) = 0 := injective_map_etaleRestriction (hN m) <| by
    rw [T.map_nsmul, T.map_id, T.map_zero, ← cancel_mono (i m).some.hom, Preadditive.nsmul_comp,
      Category.id_comp, zero_comp, ← Category.comp_id (i m).some.hom, ← Preadditive.comp_nsmul, hM,
      comp_zero]
  choose t ht using fun m ↦ surjective_map_etaleRestriction (hN (m + 1)) (hN' m)
    ((i (m + 1)).some.hom ≫ M.transition m ≫ (i m).some.inv)
  let K := Functor.ofOpSequence t
  let φ : K ⋙ T ⟶ Functor.ofOpSequence M.transition :=
    NatTrans.ofOpSequence (fun m ↦ (i m).some.hom) fun m ↦ by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      refine (congrArg (fun f ↦ T.map f ≫ (i m).some.hom)
        (Functor.ofOpSequence_map_homOfLE_succ t m)).trans ?_
      refine (congrArg (· ≫ (i m).some.hom) (ht m)).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg ((i (m + 1)).some.hom ≫ ·) ((Iso.comp_inv_eq (i m).some).1 rfl).symm
  have (m : ℕᵒᵖ) : IsIso (φ.app m) := inferInstanceAs (IsIso (i m.unop).some.hom)
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  exact ⟨K, isConstructible_of_ellAdicSheaf hN (asIso φ).symm, ⟨(asIso φ).symm⟩⟩

variable (X F ℓ)

/-- The constructible `ℓ`-adic sheaves on `X`, regarded as its quotient by the trivial group. -/
abbrev ConstructibleSystem :=
  (Weil.IsConstructible (S := schemeStack X) (F := F) (R := ℤ_[ℓ]) ℓ).FullSubcategory

/-- The restriction of constructible `ℓ`-adic sheaves on `X` to the étale site of the base change of
`X`. -/
abbrev constructibleRestriction :
    ConstructibleSystem X F ℓ ⥤ ℕᵒᵖ ⥤ Sheaf (baseChange X F).smallEtaleTopology AddCommGrpCat.{0} :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj (etaleRestriction X F ℤ_[ℓ])

/-- Let `X` be a separated scheme of finite type over a field. The constructible `ℓ`-adic sheaves on
the quotient of `X` by the trivial group are the `ℓ`-adic sheaves on the étale site of the base
change of `X`: the restriction is fully faithful, and these are its essential image. -/
theorem constructibleRestriction_full_faithful_essImage [QuasiCompact X.hom] :
    (constructibleRestriction X F ℓ).Full ∧ (constructibleRestriction X F ℓ).Faithful ∧
      ∀ H, (constructibleRestriction X F ℓ).essImage H ↔ ∃ M : (baseChange X F).EllAdicSheaf ℓ,
        Nonempty (Functor.ofOpSequence M.transition ≅ H) := by
  have h (K L : ConstructibleSystem X F ℓ) : Function.Bijective fun α : K.obj ⟶ L.obj ↦
      Functor.whiskerRight α (etaleRestriction X F ℤ_[ℓ]) :=
    bijective_whiskerRight (fun m _ ↦ injective_map_etaleRestriction fun _ _ f ↦
      (K.property m.unop).2.1 f) fun m ↦ surjective_map_etaleRestriction (m := m.unop) (fun _ _ f ↦
        (K.property m.unop).2.1 f) (IsAdic.pow_smul_id (fun m ↦ (L.property m).2.2) m.unop)
  refine ⟨⟨fun {K L} g ↦ ?_⟩, ⟨fun {K L f g} e ↦ ObjectProperty.hom_ext _ ((h K L).injective e)⟩,
    fun H ↦ ⟨fun ⟨K, ⟨e⟩⟩ ↦ ?_, fun ⟨M, ⟨e⟩⟩ ↦ ?_⟩⟩
  · obtain ⟨α, hα⟩ := (h K L).surjective g
    exact ⟨ObjectProperty.homMk α, hα⟩
  · obtain ⟨M, ⟨i⟩⟩ := exists_ellAdicSheaf K.property
    exact ⟨M, ⟨i ≪≫ e⟩⟩
  · obtain ⟨K, hK, ⟨i⟩⟩ := exists_isConstructible M
    exact ⟨⟨K, hK⟩, ⟨i.symm ≪≫ e⟩⟩

end Padic

end WebsterWilliamson.SmallSite
