import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ScalarExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.AdicSystems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.LisseEtale

/-!
# Constructible `ℓ`-adic sheaves on a quotient stack and on schemes

A projective system of sheaves on a quotient stack is a constructible `ℓ`-adic sheaf if and only if
it is compatible with inverse images and its restrictions to the étale sites of the schemes over the
stack are `ℓ`-adic sheaves.

## Main results

* `WebsterWilliamson.SmallSite.isConstructible_iff`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme WeightDuality EtaleDuality
open StatementNotions.WebsterWilliamson

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

section

variable {R : Type} [CommRing R] (X : Scheme.{0})

instance : (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).IsRightAdjoint :=
  ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (algebraMap ℤ R))).isRightAdjoint

instance : PreservesFiniteLimits
    (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})) :=
  have := (Adjunction.ofIsRightAdjoint (sheafCompose X.smallEtaleTopology
    (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}))).rightAdjoint_preservesLimits
  inferInstance

instance : PreservesFiniteColimits
    (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})) :=
  let G := (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence
  let adj : forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0} ⊣ _ :=
    (ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap ℤ R)).comp G.toAdjunction
  have := adj.rightAdjoint_preservesLimits
  have := hasSheafCompose_of_preservesLimitsOfSize (F := G.inverse ⋙
    ModuleCat.coextendScalars.{0, 0, 0} (algebraMap ℤ R)) X.smallEtaleTopology
  have := (sheafComposeAdjunction X.smallEtaleTopology adj).leftAdjoint_preservesColimits
  inferInstance

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p : LisseEtale S F} {R : Type} [CommRing R]

instance : (toEtale p R).Additive :=
  Functor.additive_of_preserves_binary_products _

variable {K L : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- A map of sheaves on the lisse-étale site is zero, if its restrictions to the étale sites of all
schemes are zero. -/
theorem eq_zero_of_toEtale_map {f : K ⟶ L} (h : ∀ p, (toEtale p R).map f = 0) : f = 0 := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨p⟩ ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ Weil.eq_zero_of_vanishesAt fun T ↦ ?_)))
  let x := ((ofSmall p).obj (smallSelf p)).hom
  have h₁ : L.obj.map x.op (f.hom.app (op p) s) = f.hom.app _ (K.obj.map x.op s) :=
    congr($(f.hom.naturality x.op) s).symm
  have h₂ := map_abelianSheaf_app ((siteRestriction _ _ (smallToLisse p) R).map f)
    (c := smallSelf p) (K.obj.map x.op s)
  have h₃ : L.obj.map x.op (f.hom.app (op p) s) = 0 :=
    h₁.trans ((sectionEquiv (smallSheaf p L) (smallSelf p)).injective
      (h₂.symm.trans (congr(($(h p)).hom.app _ _).trans (map_zero _).symm)))
  exact ⟨_, x, isEtale_ofSmall_hom _, ⟨T, comap_smallSelf T⟩, h₃⟩

/-- A sequence of sheaves on the lisse-étale site is exact, if its restrictions to the étale sites
of all schemes are exact. -/
theorem exact_of_toEtale {T : ShortComplex (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))}
    (h : ∀ p, (T.map (toEtale p R)).Exact) : T.Exact := by
  rw [T.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine eq_zero_of_toEtale_map fun p ↦ ?_
  rw [(toEtale p R).map_id, ← IsZero.iff_id_eq_zero]
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h p)).of_iso
    (T.mapHomologyIso (toEtale p R)).symm

instance (p : LisseEtale S F) : TopologicalSpace.NoetherianSpace p.spectrum := by
  let := p.structureMap.toRingHom.toAlgebra
  have : Algebra.FiniteType F p.ring := p.finiteType
  have : IsNoetherianRing p.ring := Algebra.FiniteType.isNoetherianRing F p.ring
  exact inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum p.ring))

variable {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {ℓ : ℕ}

/-- The members of a projective system on the lisse-étale site are the quotients by powers of `ℓ` of
the next ones, if this holds on the étale sites of all schemes. -/
theorem isAdic_of_toEtale (h : ∀ p, IsAdic ℓ (K ⋙ toEtale p R)) : IsAdic ℓ K :=
  isAdic_iff.2 fun m ↦ by
    have w : (ℓ ^ m • 𝟙 (K.obj (op (m + 1)))) ≫ K.map (homOfLE m.le_succ).op = 0 :=
      eq_zero_of_toEtale_map fun p ↦ by
        rw [Functor.map_comp, Functor.map_nsmul, CategoryTheory.Functor.map_id]
        exact (h p m).choose
    have h₁ : (ShortComplex.mk (K.map (homOfLE m.le_succ).op) (0 : _ ⟶ K.obj (op m))
        comp_zero).Exact := exact_of_toEtale fun p ↦ by
      have : Epi ((toEtale p R).map (K.map (homOfLE m.le_succ).op)) := (isAdic_iff.1 (h p) m).1
      exact (ShortComplex.exact_iff_epi _ ((toEtale p R).map_zero _ _)).2 this
    refine ⟨(ShortComplex.exact_iff_epi _ rfl).1 h₁, w, exact_of_toEtale fun p ↦ ?_⟩
    obtain ⟨-, w', h⟩ := isAdic_iff.1 (h p) m
    refine ShortComplex.exact_of_iso (S₁ := .mk _ _ w') (ShortComplex.isoMk (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ?_ ?_) h
    · refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      exact ((toEtale p R).map_nsmul ..).trans (congrArg _ ((toEtale p R).map_id _))
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- A projective system of sheaves on a quotient stack is a constructible `ℓ`-adic sheaf if and only
if it is compatible with inverse images and its restrictions to the étale sites of the schemes over
the stack are `ℓ`-adic sheaves. -/
theorem isConstructible_iff [∀ m : ℕ, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ m)] :
    Weil.IsConstructible ℓ K ↔ (∀ m, IsCartesian S F R (K.obj (op m))) ∧
      ∀ p : LisseEtale S F, ∃ M : p.spectrum.EllAdicSheaf ℓ,
        Nonempty (Functor.ofOpSequence M.transition ≅ K ⋙ toEtale p R) := by
  constructor
  · intro h
    have h' (p : LisseEtale S F) : IsAdic ℓ (K ⋙ toEtale p R) :=
      IsAdic.comp (fun m ↦ (h m).2.2) (toEtale p R)
    refine ⟨fun m p q f ↦ (h m).2.1 f, fun p ↦ ⟨⟨(h' p).toAdicSystem, fun m ↦
      isStratifiedConstructibleEtale_iff.2 fun Z hZ hZ' ↦ ?_⟩, ?_⟩⟩
    · obtain ⟨U, hU, h₁, h₂⟩ := (h m).1 p Z hZ hZ'
      exact ⟨U, hU, h₁, isLocallyConstantOn_toEtale (fun _ _ f ↦ (h m).2.1 f) h₂⟩
    · exact ⟨ofOpSequenceIso (K ⋙ toEtale p R)⟩
  · rintro ⟨h₁, h₂⟩ m
    choose M e using h₂
    have h (p) : IsAdic ℓ (K ⋙ toEtale p R) :=
      (IsAdic ℓ).prop_of_iso (e p).some (isAdic_ofOpSequence (M p).toAdicSystem)
    have h' := isAdic_of_toEtale h
    refine ⟨fun p Z hZ hZ' ↦ ?_, fun f ↦ h₁ m f, h' m⟩
    obtain ⟨U, hU, h₁, h₂⟩ := isStratifiedConstructibleEtale_iff.1 ((M p).constructible m) Z hZ hZ'
    have : Finite (R ⧸ Ideal.span {(ℓ : R) ^ m}) := by
      rw [← Ideal.span_singleton_pow]
      infer_instance
    refine ⟨U, hU, h₁, isLocallyConstantOn_of_toEtale (a := (ℓ : R) ^ m) (fun q s ↦ ?_)
      (h₂.of_iso ((e p).some.app (op m)))⟩
    have := congr(($(h'.pow_smul_id m)).hom.app (op q) s)
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact this

end WebsterWilliamson.SmallSite
