import Canon.AlgebraicGeometry.EtaleCohomology.LAdic
import Canon.Lemmas.CategoryTheory.Functor.OpSequences
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantPresheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.SchemeSystems
import Canon.Lemmas.WeightDuality.ConstantRestriction

/-!
# Constant sheaves on the étale site of a variety

Let `X` be a separated scheme of finite type over a field, regarded as the quotient of `X` by the
trivial group. The restrictions of the constant sheaves to the étale site are constant sheaves. For
the quotients of the `ℓ`-adic integers by the powers of `ℓ` this gives the system of the constant
sheaves with values in `ℤ / ℓ ^ n`.

## Main results

* `WebsterWilliamson.SmallSite.nonempty_constantSheaf_etaleRestriction_iso`
* `WebsterWilliamson.SmallSite.nonempty_constantEllAdicSystem_iso`
-/

open CategoryTheory Opposite AlgebraicGeometry StatementNotions.WebsterWilliamson

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

/-- Sheaves with natural locally bijective maps from the constant presheaves are the constant
sheaves. -/
theorem CategoryTheory.nonempty_iso_constantSheaf {C A : Type*} [Category* C] [Category* A]
    {J : GrothendieckTopology C} [HasWeakSheafify J A] {Φ : A ⥤ Sheaf J A}
    (c : Functor.const Cᵒᵖ ⟶ Φ ⋙ sheafToPresheaf J A) (hc : ∀ M, J.W (c.app M)) :
    Nonempty (Φ ≅ constantSheaf J A) := by
  let φ := Functor.whiskerRight c (presheafToSheaf J A)
  have (M : A) : IsIso (φ.app M) := (J.W_iff _).1 (hc M)
  have : IsIso φ := NatIso.isIso_of_isIso_app _
  exact ⟨(Functor.isoWhiskerLeft Φ (asIso (sheafificationAdjunction J A).counit)).symm ≪≫
    (asIso φ).symm⟩

namespace WebsterWilliamson.SmallSite

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] (φ : O ≃+* ℤ_[ℓ])

theorem ker_toZModPow_comp (n : ℕ) :
    RingHom.ker ((PadicInt.toZModPow (p := ℓ) n).comp φ.toRingHom) = Ideal.span {(ℓ : O)} ^ n := by
  rw [← RingHom.comap_ker, PadicInt.ker_toZModPow, Ideal.span_singleton_pow]
  ext x
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨φ.symm y, φ.injective (by simpa using hy)⟩, fun ⟨y, hy⟩ ↦
    ⟨φ y, by simp [hy]⟩⟩

/-- The quotient of the `ℓ`-adic integers by a power of `ℓ`. -/
def quotientEquivZMod (n : ℕ) : O ⧸ Ideal.span {(ℓ : O)} ^ n ≃+* ZMod (ℓ ^ n) :=
  (Ideal.quotEquivOfEq (ker_toZModPow_comp φ n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _))

/-- The maps between the groups `ℤ / ℓ ^ n`. -/
def zmodMap (ℓ n : ℕ) : AddCommGrpCat.of (ULift.{0} (ZMod (ℓ ^ (n + 1)))) ⟶
    AddCommGrpCat.of (ULift.{0} (ZMod (ℓ ^ n))) :=
  AddCommGrpCat.ofHom <| (AddEquiv.ulift.symm : ZMod (ℓ ^ n) ≃+ _).toAddMonoidHom.comp <|
    (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))).toAddMonoidHom.comp
      AddEquiv.ulift.toAddMonoidHom

/-- The projective system of the quotients of the `ℓ`-adic integers by the powers of `ℓ`. -/
def adicQuotientsIso : adicQuotients ℓ O ⋙ forget₂ (ModuleCat.{0} O) AddCommGrpCat.{0} ≅
    Functor.ofOpSequence (X := fun n ↦ AddCommGrpCat.of (ULift.{0} (ZMod (ℓ ^ n)))) (zmodMap ℓ) :=
  NatIso.ofOpSequence (fun n ↦ ((quotientEquivZMod φ n).toAddEquiv.trans
    AddEquiv.ulift.symm).toAddCommGrpIso) fun n ↦ by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      refine AddCommGrpCat.ext fun x ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(ℓ : O)} ^ (n + 1)) x
      exact congrArg ULift.up (PadicInt.cast_toZModPow n (n + 1) n.le_succ (φ x)).symm

end

open QuotientStack LisseEtale

theorem nonempty_constantSheaf_inverse_iso (R : Type) [CommRing R] (Y : Scheme.{0}) :
    Nonempty (constantSheaf Y.smallEtaleTopology (ModuleCat.{0} R) ⋙
        (Scheme.AffineEtale.sheafEquiv Y (ModuleCat.{0} R)).inverse ≅
      constantSheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{0} R)) := by
  let c : Functor.const Y.Etaleᵒᵖ ⟶
      constantSheaf Y.smallEtaleTopology (ModuleCat.{0} R) ⋙ sheafToPresheaf _ _ :=
    Functor.whiskerLeft (Functor.const Y.Etaleᵒᵖ)
      (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{0} R)).unit
  exact nonempty_iso_constantSheaf (Functor.whiskerRight c
    ((Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y).op)) fun M ↦
      WeightDuality.W_whiskerLeft (K := Y.smallEtaleTopology) (Scheme.AffineEtale.Spec Y)
        (f := c.app M) (Y.smallEtaleTopology.W_toSheafify ((Functor.const Y.Etaleᵒᵖ).obj M))

variable {k : Type} [Field k] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
  [IsSeparated X.hom] (F : Type) [Field F] [Algebra k F] [Algebra.IsSeparable k F]

section

variable (R : Type) [CommRing R]

theorem nonempty_constantSheaf_toEtaleSite_iso :
    Nonempty (Weil.constantSheaf (schemeStack X) F R ⋙ toEtaleSite X F R ≅
      constantSheaf (Scheme.AffineEtale.topology (baseChange X F)) (ModuleCat.{0} R)) := by
  let K := lisseEtaleTopology (schemeStack X) F
  have : K.WEqualsLocallyBijective (ModuleCat.{0} R) := .ofEssentiallySmall _
  exact nonempty_iso_constantSheaf (Functor.whiskerRight
    (Weil.constantFunctions (schemeStack X) F R) ((Functor.whiskeringLeft _ _ _).obj
      (etaleToLisse X F).op)) fun M ↦ WeightDuality.W_whiskerLeft (etaleToLisse X F)
        (K.W_of_isLocallyBijective ((Weil.constantFunctions (schemeStack X) F R).app M))

/-- The restriction of a constant sheaf of modules to the étale site is the constant sheaf with
values in the underlying abelian group. -/
theorem nonempty_constantSheaf_etaleRestriction_iso :
    Nonempty (Weil.constantSheaf (schemeStack X) F R ⋙ etaleRestriction X F R ≅
      forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0} ⋙
        constantSheaf (baseChange X F).smallEtaleTopology AddCommGrpCat.{0}) := by
  obtain ⟨i⟩ := nonempty_constantSheaf_toEtaleSite_iso X F R
  obtain ⟨j⟩ := nonempty_constantSheaf_inverse_iso R (baseChange X F)
  let J := (baseChange X F).smallEtaleTopology
  let E := Scheme.AffineEtale.sheafEquiv (baseChange X F) (ModuleCat.{0} R)
  let U := forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}
  let adj : U ⊣ (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence.inverse ⋙
      ModuleCat.coextendScalars.{0, 0, 0} (algebraMap ℤ R) :=
    (ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap ℤ R)).comp
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence.toAdjunction
  have := Sheaf.preservesSheafification_of_adjunction J adj
  exact ⟨Functor.isoWhiskerRight (i ≪≫ j.symm) (E.functor ⋙ sheafCompose _ U) ≪≫
    Functor.isoWhiskerLeft (constantSheaf J (ModuleCat.{0} R))
      (Functor.isoWhiskerRight E.counitIso (sheafCompose _ U)) ≪≫ constantCommuteCompose J U⟩

end

/-- The restriction to the étale site of the constant sheaves with values in the quotients of the
`ℓ`-adic integers. -/
theorem nonempty_constantEllAdicSystem_iso {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O]
    (φ : O ≃+* ℤ_[ℓ]) :
    Nonempty (Functor.ofOpSequence ((baseChange X F).constantEllAdicSystem ℓ).π ≅
      (adicQuotients ℓ O ⋙ Weil.constantSheaf (schemeStack X) F O) ⋙ etaleRestriction X F O) := by
  obtain ⟨i⟩ := nonempty_constantSheaf_etaleRestriction_iso X F O
  let T := constantSheaf (baseChange X F).smallEtaleTopology AddCommGrpCat.{0}
  exact ⟨(Functor.ofOpSequenceCompIso (X := fun n ↦ AddCommGrpCat.of (ULift.{0} (ZMod (ℓ ^ n))))
    (zmodMap ℓ) T).symm ≪≫ Functor.isoWhiskerRight (adicQuotientsIso φ).symm T ≪≫
      Functor.isoWhiskerLeft (adicQuotients ℓ O) i.symm⟩

end WebsterWilliamson.SmallSite
