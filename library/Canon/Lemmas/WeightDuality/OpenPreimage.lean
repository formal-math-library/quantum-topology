import Canon.Lemmas.EtaleDuality.Engine.AffineSite
import Canon.Lemmas.EtaleDuality.Recollement
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.OpenSupport
import Canon.Lemmas.WeightDuality.Localisation
import Canon.Lemmas.WeightDuality.SmallAdjunction

/-!
# Direct images from open substacks on small étale sites

Let `j` be the inclusion of an open substack `U` of a quotient stack. The restriction of the complex
`j_* j^* M` to the small étale site of a scheme `p` over the stack is the complex of this kind for
the preimage of `U` in `p`.

## Main definitions

* `WeightDuality.openPreimage U p`: the preimage of `U` in `p`.

## Main results

* `WeightDuality.nonempty_toSmall_extension_iso`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory EtaleDuality WebsterWilliamson
  QuotientStack Charts

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory QuotientStack.smallAlgebra

namespace EtaleDuality.EtaleSheaf

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {O : X.Opens} {M : EtaleSheaf R X}

/-- An étale sheaf vanishes on an open subscheme if and only if it has no sections over the affine
étale schemes that map to it. -/
theorem isZero_pull_ι_iff :
    IsZero ((pull R O.ι).obj M) ↔ ∀ W : X.AffineEtale, Set.range W.hom ⊆ (O : Set X) →
      IsZero (M.obj.obj (op ((Scheme.AffineEtale.Spec X).obj W))) := by
  refine (((restrictIso R O.ι).app M).isZero_iff).symm.trans ⟨fun h W hW ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨V, ⟨e⟩⟩ := ComplementaryLemmas.exists_iso_etaleCompose O.ι
      (V := (Scheme.AffineEtale.Spec X).obj W) (hW.trans (Scheme.Opens.range_ι O).ge)
    exact IsZero.of_iso ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)).map_isZero h)
      (M.obj.mapIso e.op)
  · let E := Scheme.AffineEtale.sheafEquiv (O : Scheme.{u}) (ModuleCat.{u} R)
    refine IsZero.of_full_of_faithful_of_isZero (E.inverse ⋙ sheafToPresheaf _ _) _
      (Functor.isZero _ fun W ↦ ?_)
    let W' : X.AffineEtale := .mk (W.unop.hom ≫ O.ι)
    exact h W' (Set.range_subset_iff.2 fun x ↦ (W.unop.hom x).2)

end EtaleDuality.EtaleSheaf

namespace WeightDuality

/-- The open subset of a scheme over a quotient stack that maps to an open substack. -/
def openPreimage {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
    [Algebra.IsSeparable k F] (U : OpenPart S) (p : LisseEtale S F) : p.spectrum.Opens :=
  ⟨(PrimeSpectrum.zeroLocus ((U.2 _ p.point).choose : Set p.ring))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p : LisseEtale S F} {m : ℕ} {R : Type} [CommRing R] {U : OpenPart S}

/-- A chart over a scheme lies in an open substack if and only if it maps to the preimage of the
substack. -/
theorem openSubstack_iff {q : Chart S F} (a : q ⟶ p.toChart m) : openSubstack F U q ↔
    ∀ P : PrimeSpectrum q.ring, P.comap a.algHom.toRingHom ∈ openPreimage U p := by
  let I := (U.2 _ p.point).choose
  have h₁ : q.point ∈ U.1 q.ring ↔ I.map a.algHom = ⊤ := by
    refine Iff.trans ?_ ((U.2 _ p.point).choose_spec _ a.algHom)
    refine ((U.1 _).smul_mem_iff' a.translation).symm.trans ?_
    rw [a.translation_smul]
    rfl
  refine h₁.trans ⟨fun h P hP ↦ P.isPrime.ne_top
    (top_le_iff.1 (h ▸ Ideal.map_le_iff_le_comap.2 hP)), fun h ↦ ?_⟩
  by_contra h'
  obtain ⟨P, hP, h'⟩ := Ideal.exists_le_maximal _ h'
  exact h ⟨P, hP.isPrime⟩ (Ideal.map_le_iff_le_comap.1 h')

variable (p m) in
/-- The map to the scheme from a chart that is étale over it. -/
abbrev smallMap (W : p.spectrum.AffineEtale) : (smallCharts p m).obj W ⟶ p.toChart m :=
  (LisseEtale.charts S F m).map ((ofSmall p).obj W).hom

/-- An étale scheme over `p` lies in an open substack if and only if it maps to the preimage of the
substack in `p`. -/
theorem openSubstack_smallCharts_iff (W : p.spectrum.AffineEtale) :
    openSubstack F U ((smallCharts p m).obj W) ↔
      Set.range W.hom ⊆ (openPreimage U p : Set p.spectrum) := by
  refine (openSubstack_iff (smallMap p m W)).trans (Set.range_subset_iff.trans ?_).symm
  rw [← specMap_algebraMap W]
  rfl

/-- The restriction of a Weil sheaf vanishes on the preimage of an open substack, if the sheaf
vanishes on the substack. -/
theorem isZero_pull_toSmall {K : WeilSheaf S F R} (hK : IsZero ((restriction F R U).obj K)) :
    IsZero ((EtaleSheaf.pull R (openPreimage U p).ι).obj ((toSmall p m R).obj K)) :=
  EtaleSheaf.isZero_pull_ι_iff.2 fun W hW ↦
    (isZero_sections hK ((openSubstack_smallCharts_iff W).2 hW)).of_iso <|
      (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)).mapIso <|
        (Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).unitIso.symm.app
          ((siteRestriction _ _ (smallCharts p m) R).obj K)

/-- The étale schemes over the preimage of an open substack cover the charts in the substack. -/
theorem exists_openCover {V : p.spectrum.AffineEtale} {q : Chart S F}
    (a : q ⟶ (smallCharts p m).obj V) (hq : openSubstack F U q) (P : PrimeSpectrum q.ring) :
    ∃ (W : p.spectrum.AffineEtale) (c : W ⟶ V) (r : Chart S F) (b : r ⟶ q)
      (d : r ⟶ (smallCharts p m).obj W), openSubstack F U ((smallCharts p m).obj W) ∧
        Chart.IsEtale b ∧ b ≫ a = d ≫ (smallCharts p m).map c ∧
          P ∈ Set.range (PrimeSpectrum.comap b.algHom.toRingHom) := by
  have h := (openSubstack_iff (a ≫ smallMap p m V)).1 hq P
  obtain ⟨_, ⟨i, rfl⟩, hi, hU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h (openPreimage U p).2
  let c : AffineEtale.ring V := algebraMap p.ring (AffineEtale.ring V) i
  let W := AffineEtale.ofEtale V (Localization.Away c)
  let w : W ⟶ V := AffineEtale.ofEtaleMap V (Localization.Away c)
  obtain ⟨Q, hQ⟩ : P.comap a.algHom.toRingHom ∈
      Set.range (PrimeSpectrum.comap (algebraMap (AffineEtale.ring V) (Localization.Away c))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ c]
    exact hi
  have hw : Chart.IsEtale ((smallCharts p m).map w) :=
    LisseEtale.isEtale_chartMap (isEtale_ofSmall_map w)
  obtain ⟨r, b, d, T, hb, e, hT, -⟩ := hw.exists_pullback (f := a) P Q hQ.symm
  have hc : IsUnit (algebraMap p.ring (AffineEtale.ring W) i) :=
    (congrArg IsUnit (ringMap_algebraMap w i)).mp
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c)
  exact ⟨W, w, r, b, d, (openSubstack_iff (smallMap p m W)).2 fun T ↦ hU fun hT ↦
    T.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hT hc), hb, e, T, hT⟩

/-- A sheaf on the small étale site that vanishes on the preimage of an open substack has no maps to
the restriction of a direct image from the substack. -/
theorem eq_zero_of_isZero_pull {Y : EtaleSheaf R p.spectrum}
    (hY : IsZero ((EtaleSheaf.pull R (openPreimage U p).ι).obj Y))
    {M : Sheaf (openTopology F U) (ModuleCat.{0} R)}
    (f : Y ⟶ (toSmall p m R).obj ((directImage F R U).obj M)) : f = 0 := by
  let E := Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)
  let N := (directImage F R U).obj M
  have key (g : E.inverse.obj Y ⟶ (siteRestriction _ _ (smallCharts p m) R).obj N) : g = 0 := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun V ↦ ?_))
    let g' : (E.inverse.obj Y).obj.obj V ⟶ N.obj.obj (op ((smallCharts p m).obj V.unop)) :=
      g.hom.app V
    suffices h : g' = 0 from h
    refine directImage_hom_ext fun q a hq ↦ ?_
    let T : Sieve q :=
      { arrows r b := ∃ (W : p.spectrum.AffineEtale) (c : W ⟶ V.unop)
          (d : r ⟶ (smallCharts p m).obj W), openSubstack F U ((smallCharts p m).obj W) ∧
            b ≫ a = d ≫ (smallCharts p m).map c
        downward_closed := fun {r r' b} ⟨W, c, d, hW, e⟩ b' ↦
          ⟨W, c, b' ≫ d, hW, by rw [Category.assoc, e, Category.assoc]⟩ }
    have hT : T ∈ etaleTopology S F q := fun P ↦
      let ⟨W, c, r, b, d, hW, hb, e, hP⟩ := exists_openCover a hq P
      ⟨r, b, ⟨W, c, d, hW, e⟩, hb, hP⟩
    refine Presheaf.IsSheaf.hom_ext N.property ⟨T, hT⟩ _ _ fun I ↦ ?_
    obtain ⟨W, c, d, hW, e⟩ := I.hf
    have hW' : IsZero ((E.inverse.obj Y).obj.obj (op W)) :=
      EtaleSheaf.isZero_pull_ι_iff.1 hY W ((openSubstack_smallCharts_iff W).1 hW)
    have h : g' ≫ N.obj.map ((smallCharts p m).map c).op = 0 :=
      (g.hom.naturality c.op).symm.trans
        ((congrArg (· ≫ _) (hW'.eq_of_tgt _ 0)).trans zero_comp)
    rw [zero_comp, zero_comp, Category.assoc, ← N.obj.map_comp, ← op_comp, e, op_comp,
      N.obj.map_comp, ← Category.assoc, h, zero_comp]
  exact (E.symm.toAdjunction.homEquiv _ _).symm.injective ((key _).trans (key _).symm)

variable (U) in
/-- The restriction of Weil sheaves to the small étale site of a scheme respects the sheaves that
vanish on an open substack. -/
theorem kernel_restriction_le :
    (restriction F R U).kernel ≤ (toSmall p m R ⋙ EtaleSheaf.pull R (openPreimage U p).ι).kernel :=
  fun _ ↦ isZero_pull_toSmall

variable [IsAlgClosure k F]

variable (p m R U) in
/-- The complex `j_* j^* M` on the small étale site of a scheme. -/
theorem nonempty_toSmall_extension_iso (M : Plus (WeilSheaf S F R)) :
    Nonempty ((toSmall p m R).mapDerivedPlus.obj ((Charts.extension F R U true).obj M) ≅
      (EtaleComplex.push R (openPreimage U p).ι).obj ((EtaleComplex.pull R (openPreimage U p).ι).obj
        ((toSmall p m R).mapDerivedPlus.obj M))) := by
  let L := EtaleSheaf.pull R (openPreimage U p).ι
  let G := EtaleSheaf.push R (openPreimage U p).ι
  have : PreservesFiniteLimits (restriction F R U) :=
    have := (extensionByZeroAdjunction F R U).rightAdjoint_preservesLimits
    inferInstance
  have : PreservesFiniteColimits (restriction F R U) :=
    have := (restrictionAdjunction F R U).leftAdjoint_preservesColimits
    inferInstance
  have h := (restrictionAdjunction F R U).fullyFaithfulROfIsIsoCounit
  have := h.full
  have := h.faithful
  have : PreservesFiniteLimits (L ⋙ G) := comp_preservesFiniteLimits L G
  obtain ⟨e⟩ := nonempty_localisation_comp_iso (restrictionAdjunction F R U)
    (EtaleSheaf.pullPushAdj R _) (fromSmallAdjunction p m R) (kernel_restriction_le U)
    fun Y hY M ↦ eq_zero_of_isZero_pull hY
  obtain ⟨e₁⟩ := StatementNotions.WebsterWilliamson.nonempty_rightDerived_mapDerivedPlus_iso e
    fun X _ ↦ Injective.injective_of_adjoint (fromSmallAdjunction p m R) X
  obtain ⟨e₂⟩ := StatementNotions.WebsterWilliamson.nonempty_rightDerived_mapDerivedPlus_iso
    (T := L) (T' := 𝟭 _) (G := L ⋙ G) (G' := G) (Functor.rightUnitor _)
    fun X _ ↦ L.injective_obj X
  let e₃ : (L ⋙ G).rightDerivedFunctorPlus ≅ EtaleComplex.pull R _ ⋙ EtaleComplex.push R _ :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (Functor.mapDerivedPlusId _).symm ≪≫ e₂
  exact ⟨e₁.app M ≪≫ e₃.app _⟩

end WeightDuality
