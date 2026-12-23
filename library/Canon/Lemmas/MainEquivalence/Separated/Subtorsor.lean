/-
Subschemes of a torsor that are torsors of a subgroup.
-/
import Canon.Lemmas.LanglandsSpectral.LS.SolutionScheme
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.ChartDerivation

/-!
# Subschemes of a torsor that are torsors of a subgroup

Let `Z` be a subscheme of a torsor `P` of a group and `π` a closed subgroup.  Suppose that over the
charts of an affine cover of the base `Z` is given by an ideal with faithfully flat quotient of
finite presentation, the subgroup keeps `Z`, and two points of `Z` over one point differ by a point
of the subgroup.  Then `Z` is a torsor of the subgroup.

## Main definitions

* `MainEquivalence.IsReductionChart`: the conditions on a chart.
* `MainEquivalence.reductionTorsor`: the torsor of the subgroup.

## Main results

* `MainEquivalence.exists_lift_of_away`: maps to a subscheme are local.
* `MainEquivalence.reductionAction_comp`: the action is that on the torsor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra WithConv TopologicalSpace
open scoped TensorProduct

namespace MainEquivalence

section Local

variable {k : Type u} [CommRing k] {Z P : Over (Spec (CommRingCat.of k))} (j : Z ⟶ P) [Mono j]

/-- **A map factors through a monomorphism when it does locally.** -/
theorem exists_lift_of_away {W : Over (Spec (CommRingCat.of k))} (z : W ⟶ P)
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B] (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ W)
      (p : PrimeSpectrum B), ∃ r ∉ p.asIdeal, ∃ w,
        w ≫ j = algHomEquivSpec (IsScalarTower.toAlgHom k B (Localization.Away r)) ≫ x ≫ z) :
    ∃ w, w ≫ j = z := by
  have key : ∀ (B : Type u) [CommRing B] [Algebra k B]
      (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ W), ∃ m, m ≫ j = x ≫ z := fun B _ _ x => by
    choose r hr w hw using h B x
    obtain ⟨m, hm, -⟩ := existsUnique_glue_away r (by
      rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_span,
        Set.eq_empty_iff_forall_notMem]
      exact fun p hp => hr p (hp ⟨p, rfl⟩)) w fun p p' T' _ _ φ φ' hφ => by
        rw [← cancel_mono j, Category.assoc, Category.assoc, hw, hw, ← algHomEquivSpec_comp_assoc,
          ← algHomEquivSpec_comp_assoc, hφ]
    exact ⟨m, hom_ext_away fun p => ⟨r p, hr p, by rw [← Category.assoc, hm, hw]⟩⟩
  choose m hm using key
  obtain ⟨w, hw⟩ := exists_hom_affinePoints (W := W) (Z := Z) (fun B _ _ x => m B x)
    fun φ x => by rw [← cancel_mono j, Category.assoc, hm, hm, Category.assoc]
  exact ⟨w, hom_ext_affinePoints fun B _ _ x => by rw [← Category.assoc, hw, hm]⟩

end Local

section Charts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}

/-- The torsor over an affine chart is the inverse image of the chart. -/
theorem isPullback_point {S : Type u} [CommRing S] [Algebra k S]
    {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} (r : SchemeTorsor.AffineRestriction P b) :
    IsPullback r.point (algHomEquivSpec (IsScalarTower.toAlgHom k S r.torsor.A)) P.proj b := by
  refine (P.isPullback_pullbackFst b).of_iso r.iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp [SchemeTorsor.AffineRestriction.point]
  · simp [← r.isModel.inv_proj]
  · simp
  · simp

variable {Z : Over (Spec (CommRingCat.of k))} (j : Z ⟶ P.tot)
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')

/-- Over an affine chart of the base a subscheme of a torsor is given by an ideal, and it is a
reduction of the torsor to a subgroup. -/
structure IsReductionChart {S : Type u} [CommRing S] [Algebra k S]
    {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} (r : SchemeTorsor.AffineRestriction P b)
    (J : Ideal r.torsor.A) : Prop where
  /-- The ideal gives the points of the subscheme. -/
  exists_lift_iff : ∀ {B : Type u} [CommRing B] [Algebra k B] (F : r.torsor.A →ₐ[k] B),
    (∃ w, w ≫ j = algHomEquivSpec F ≫ r.point) ↔ ∀ a ∈ J, F a = 0
  /-- The subscheme is faithfully flat. -/
  faithfullyFlat : Module.FaithfullyFlat S (r.torsor.A ⧸ J)
  /-- The subscheme is of finite presentation. -/
  finitePresentation : Algebra.FinitePresentation S (r.torsor.A ⧸ J)
  /-- The subgroup keeps the subscheme. -/
  act_apply_eq_zero : ∀ {B : Type u} [CommRing B] [Algebra k B] (F : r.torsor.A →ₐ[k] B)
    (v : H' →ₐ[k] B), (∀ a ∈ J, F a = 0) → ∀ a ∈ J,
      r.torsor.isAlgebraCoaction.act F (toConv (v.comp (π : H →ₐ[k] H'))) a = 0
  /-- Translations between points of the subscheme lie in the subgroup. -/
  apply_eq_zero : ∀ {B : Type u} [CommRing B] [Algebra k B] (F G : r.torsor.A →ₐ[k] B),
    (∀ a ∈ J, F a = 0) → (∀ a ∈ J, G a = 0) →
    (∀ a, F (algebraMap S r.torsor.A a) = G (algebraMap S r.torsor.A a)) →
    ∀ g : WithConv (H →ₐ[k] B), r.torsor.isAlgebraCoaction.act F g = G →
      ∀ a, π a = 0 → g.ofConv a = 0

section Chart

variable {j π} [Mono j] {S : Type u} [CommRing S] [Algebra k S]
  {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} {r : SchemeTorsor.AffineRestriction P b}
  {J : Ideal r.torsor.A} (hr : IsReductionChart j π r J)

include hr in
/-- The spectrum of the quotient is the inverse image of the subscheme. -/
theorem IsReductionChart.isPullback_quotient
    {q : (Spec (.of (r.torsor.A ⧸ J))).asOver (Spec (.of k)) ⟶ Z}
    (hq : q ≫ j = algHomEquivSpec (Ideal.Quotient.mkₐ k J) ≫ r.point) :
    IsPullback q (algHomEquivSpec (Ideal.Quotient.mkₐ k J)) j r.point := by
  let mk := Ideal.Quotient.mkₐ k J
  have : Mono (algHomEquivSpec mk) :=
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom mk.toRingHom)) :=
      IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)
    have : Mono ((Over.forget _).map (algHomEquivSpec mk)) :=
      inferInstanceAs (Mono (Spec.map (CommRingCat.ofHom mk.toRingHom)))
    (Over.forget _).mono_of_mono_map this
  have key : ∀ c : Limits.PullbackCone j r.point,
      ∃ m, m ≫ q = c.fst ∧ m ≫ algHomEquivSpec mk = c.snd := fun c => by
    obtain ⟨m, hm⟩ := LanglandsSpectral.exists_lift_of_surjective mk
      (Ideal.Quotient.mkₐ_surjective k _) c.snd fun B _ _ x a ha =>
        (hr.exists_lift_iff _).1 ⟨x ≫ c.fst, by
          rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, c.condition]⟩ a
            (Ideal.Quotient.eq_zero_iff_mem.1 ha)
    refine ⟨m, (cancel_mono j).1 ?_, hm⟩
    rw [Category.assoc, hq, ← Category.assoc, hm, c.condition]
  choose m hm₁ hm₂ using key
  exact ⟨⟨hq⟩, ⟨Limits.PullbackCone.IsLimit.mk _ m hm₁ hm₂
    fun c n _ h₂ => (cancel_mono (algHomEquivSpec mk)).1 (h₂.trans (hm₂ c).symm)⟩⟩

include hr in
/-- **The subscheme over a chart is the spectrum of the quotient.** -/
theorem IsReductionChart.exists_isPullback :
    ∃ q, IsPullback q
      (algHomEquivSpec ((Ideal.Quotient.mkₐ k J).comp (IsScalarTower.toAlgHom k S r.torsor.A)))
      (j ≫ P.proj) b := by
  obtain ⟨q, hq⟩ := (hr.exists_lift_iff (Ideal.Quotient.mkₐ k J)).2 fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 ha
  refine ⟨q, ?_⟩
  rw [algHomEquivSpec_comp]
  exact (hr.isPullback_quotient hq).paste_vert (isPullback_point r)

end Chart

variable {j π} [Mono j] (hcharts : ∀ y : Y.left, ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
    (b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y) (r : SchemeTorsor.AffineRestriction P b)
    (J : Ideal r.torsor.A), IsOpenImmersion b.left ∧ y ∈ Set.range b.left ∧
      IsReductionChart j π r J)

include hcharts in
/-- A map to the torsor factors through the subscheme when its points in the charts do. -/
theorem exists_lift_of_charts {W : Over (Spec (CommRingCat.of k))} (z : W ⟶ P.tot)
    (h : ∀ {S : Type u} [CommRing S] [Algebra k S]
      {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} (r : SchemeTorsor.AffineRestriction P b)
      (J : Ideal r.torsor.A), IsReductionChart j π r J →
      ∀ {B : Type u} [CommRing B] [Algebra k B] (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ W)
        (F : r.torsor.A →ₐ[k] B), algHomEquivSpec F ≫ r.point = x ≫ z → ∀ a ∈ J, F a = 0) :
    ∃ w, w ≫ j = z := by
  refine exists_lift_of_away j z fun B _ _ x p => ?_
  obtain ⟨S, _, _, b, r, J, hb, hmem, hr⟩ := hcharts ((x ≫ z ≫ P.proj).left p)
  obtain ⟨t, ht, f, hf⟩ := DeRhamCrystal.exists_away b (x ≫ z ≫ P.proj) p hmem
  let l : B →ₐ[k] Localization.Away t := IsScalarTower.toAlgHom k B (Localization.Away t)
  obtain ⟨F, hF, -⟩ := r.exists_algHom (algHomEquivSpec l ≫ x ≫ z) f
    (by simpa only [Category.assoc] using hf.symm)
  obtain ⟨w, hw⟩ := (hr.exists_lift_iff F).2
    (h r J hr (algHomEquivSpec l ≫ x) F (hF.trans (Category.assoc _ _ _).symm))
  exact ⟨t, ht, w, hw.trans hF⟩

include hcharts in
/-- The subgroup preserves the subscheme. -/
theorem exists_reductionAct :
    ∃ w, w ≫ j = lift (fst _ _ ≫ j)
      (snd _ ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) ≫
        algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act := by
  refine exists_lift_of_charts hcharts _ fun {S} _ _ b r J hr B _ _ x F hF a ha => ?_
  obtain ⟨v, hv⟩ := algHomEquivSpec.surjective (x ≫ snd _ _)
  have hx : x ≫ lift (fst _ _ ≫ j) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act =
      lift ((x ≫ fst _ _) ≫ j) (algHomEquivSpec
        (toConv (v.comp (π : H →ₐ[k] H'))).ofConv) ≫ P.act := by
    rw [comp_lift_assoc, ← Category.assoc x (fst _ _), ← Category.assoc x (snd _ _), ← hv,
      WithConv.ofConv_toConv, algHomEquivSpec_comp]
  obtain ⟨F₁, hF₁, hF₁S⟩ := r.exists_algHom ((x ≫ fst _ _) ≫ j)
    (F.comp (IsScalarTower.toAlgHom k S r.torsor.A)) (by
      rw [algHomEquivSpec_comp_assoc, ← r.point_proj, ← Category.assoc (algHomEquivSpec F), hF, hx]
      simp only [Category.assoc, P.act_proj, lift_fst_assoc])
  have e : F = r.torsor.isAlgebraCoaction.act F₁ (toConv (v.comp (π : H →ₐ[k] H'))) := by
    refine r.algHom_ext ?_ (AlgHom.ext fun s => ?_)
    · rw [hF, hx, ← r.lift_act, hF₁]
    · exact (DFunLike.congr_fun hF₁S s).symm.trans
        (r.torsor.isAlgebraCoaction.act_algebraMap r.torsor.isTorsor.isInvariantOver F₁ _ s).symm
  rw [e]
  exact hr.act_apply_eq_zero F₁ v ((hr.exists_lift_iff F₁).1 ⟨_, hF₁.symm⟩) a ha

/-- The action of the subgroup on the subscheme. -/
def reductionAction :
    GrpObj.RightAction ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Z :=
  haveI : IsMonHom (algHomEquivSpec (π : H →ₐ[k] H')) :=
    ((bialgSpec (CommRingCat.of k)).map (CommBialgCat.ofHom π).op).isMonHom_hom
  .ofPoints (exists_reductionAct hcharts).choose
    (fun x => by
      rw [← cancel_mono j, Category.assoc, (exists_reductionAct hcharts).choose_spec,
        comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, MonObj.one_comp,
        P.action.act_one_point])
    (fun x g h => by
      rw [← cancel_mono j, Category.assoc, Category.assoc,
        (exists_reductionAct hcharts).choose_spec, comp_lift_assoc, comp_lift_assoc,
        lift_fst_assoc, lift_snd_assoc, lift_fst_assoc, lift_snd_assoc, MonObj.mul_comp,
        P.action.act_mul, Category.assoc, (exists_reductionAct hcharts).choose_spec,
        comp_lift_assoc, lift_fst_assoc, lift_snd_assoc])

/-- The action is the restriction of that on the torsor. -/
@[reassoc]
theorem reductionAction_comp : (reductionAction hcharts).act ≫ j =
    lift (fst _ _ ≫ j)
      (snd _ ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) ≫
        algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act :=
  (exists_reductionAct hcharts).choose_spec

omit [Mono j] in
include hcharts in
/-- Translations between points of the subscheme are points of the subgroup. -/
theorem translation_eq_zero (B : Type u) [CommRing B] [Algebra k B]
    (x y : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Z) (g : H →ₐ[k] B)
    (hg : lift (x ≫ j) (algHomEquivSpec g) ≫ P.act = y ≫ j) (a : H) (ha : π a = 0) : g a = 0 := by
  by_contra hne
  let J₀ : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B B (g a))
  obtain ⟨m, hm, hJm⟩ := J₀.exists_le_maximal fun h => hne <| by
    have h1 : (1 : B) ∈ J₀ := h ▸ trivial
    simpa [J₀] using h1
  obtain ⟨S, _, _, b, r, J, hb, hmem, hr⟩ := hcharts ((x ≫ j ≫ P.proj).left ⟨m, hm.isPrime⟩)
  obtain ⟨t, ht, f, hf⟩ := DeRhamCrystal.exists_away b (x ≫ j ≫ P.proj) ⟨m, hm.isPrime⟩ hmem
  let ψ : B →ₐ[k] Localization.Away t := IsScalarTower.toAlgHom k B (Localization.Away t)
  have hproj : y ≫ j ≫ P.proj = x ≫ j ≫ P.proj := by
    rw [← Category.assoc, ← hg, Category.assoc, P.act_proj, lift_fst_assoc, Category.assoc]
  obtain ⟨F, hF, hFS⟩ := r.exists_algHom (algHomEquivSpec ψ ≫ x ≫ j) f
    (by simpa only [Category.assoc] using hf.symm)
  obtain ⟨G, hG, hGS⟩ := r.exists_algHom (algHomEquivSpec ψ ≫ y ≫ j) f
    (by simpa only [Category.assoc, hproj] using hf.symm)
  have hact : r.torsor.isAlgebraCoaction.act F (toConv (ψ.comp g)) = G := by
    refine r.algHom_ext ?_ (AlgHom.ext fun z => ?_)
    · rw [← r.lift_act, hF, hG, WithConv.ofConv_toConv, algHomEquivSpec_comp, ← comp_lift_assoc,
        hg]
    · exact
      (r.torsor.isAlgebraCoaction.act_algebraMap r.torsor.isTorsor.isInvariantOver F _ z).trans
        ((DFunLike.congr_fun hFS z).trans (DFunLike.congr_fun hGS z).symm)
  have h0 : ψ (g a) = 0 := hr.apply_eq_zero F G
    ((hr.exists_lift_iff F).1 ⟨algHomEquivSpec ψ ≫ x, (Category.assoc _ _ _).trans hF.symm⟩)
    ((hr.exists_lift_iff G).1 ⟨algHomEquivSpec ψ ≫ y, (Category.assoc _ _ _).trans hG.symm⟩)
    (fun z => (DFunLike.congr_fun hFS z).trans (DFunLike.congr_fun hGS z).symm) _ hact a ha
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t)
    (Localization.Away t) (g a)).1 h0
  exact ht (hm.isPrime.mem_of_pow_mem n (hJm (LinearMap.mem_ker.2 (by simpa using hn))))

variable (hπ : Function.Surjective π)

include hπ in
/-- **The action is simply transitive on the fibres.** -/
theorem isPullback_reductionAction :
    IsPullback (reductionAction hcharts).act
      (fst Z ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))))
      (j ≫ P.proj) (j ≫ P.proj) := by
  let π' := algHomEquivSpec (π : H →ₐ[k] H')
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (π : H →ₐ[k] H').toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  have hmono : Mono π' :=
    have : Mono ((Over.forget _).map π') :=
      inferInstanceAs (Mono (Spec.map (CommRingCat.ofHom (π : H →ₐ[k] H').toRingHom)))
    (Over.forget _).mono_of_mono_map this
  have hw : (reductionAction hcharts).act ≫ j ≫ P.proj = fst _ _ ≫ j ≫ P.proj := by
    rw [reductionAction_comp_assoc, P.act_proj, lift_fst_assoc, Category.assoc]
  have key : ∀ (c : Limits.PullbackCone (j ≫ P.proj) (j ≫ P.proj)),
      ∃ m, m ≫ (reductionAction hcharts).act = c.fst ∧ m ≫ fst _ _ = c.snd := fun c => by
    have hc : (c.fst ≫ j) ≫ P.proj = (c.snd ≫ j) ≫ P.proj := by
      simpa only [Category.assoc] using c.condition
    let w := P.isPullback.lift (c.fst ≫ j) (c.snd ≫ j) hc
    have hw₁ : w ≫ P.act = c.fst ≫ j := IsPullback.lift_fst _ _ _ _
    have hw₂ : w ≫ fst _ _ = c.snd ≫ j := IsPullback.lift_snd _ _ _ _
    obtain ⟨g', hg'⟩ := LanglandsSpectral.exists_lift_of_surjective (π : H →ₐ[k] H') hπ
        (w ≫ snd _ _) fun B _ _ x a ha => by
      refine translation_eq_zero hcharts B (x ≫ c.snd) (x ≫ c.fst) _ ?_ a ha
      rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, ← hw₁, ← hw₂, ← comp_lift,
        ← comp_lift, Category.assoc, Category.assoc, lift_fst_snd, Category.id_comp]
    refine ⟨lift c.snd g', ?_, lift_fst _ _⟩
    rw [← cancel_mono j, Category.assoc, reductionAction_comp, comp_lift_assoc,
      lift_fst_assoc, lift_snd_assoc, hg', ← hw₂, ← hw₁, ← comp_lift, lift_fst_snd,
      Category.comp_id]
  choose m hm₁ hm₂ using key
  refine ⟨⟨hw⟩, ⟨Limits.PullbackCone.IsLimit.mk _ m hm₁ hm₂ fun c n h₁ h₂ => ?_⟩⟩
  have hP : ∀ t : c.pt ⟶ Z ⊗ (Spec (CommRingCat.of H')).asOver _,
      lift ((t ≫ fst _ _) ≫ j) ((t ≫ snd _ _) ≫ π') ≫ P.act =
        (t ≫ (reductionAction hcharts).act) ≫ j := fun t => by
    rw [Category.assoc t (reductionAction hcharts).act, reductionAction_comp, comp_lift_assoc]
    simp only [Category.assoc, π']
  refine CartesianMonoidalCategory.hom_ext _ _ (h₂.trans (hm₂ c).symm) ((cancel_mono π').1 ?_)
  have h : lift ((n ≫ fst _ _) ≫ j) ((n ≫ snd _ _) ≫ π') =
      lift ((m c ≫ fst _ _) ≫ j) ((m c ≫ snd _ _) ≫ π') := by
    refine P.isPullback.hom_ext ?_ ?_
    · rw [hP, hP, h₁, hm₁]
    · rw [lift_fst, lift_fst, h₂, hm₂]
  exact (lift_snd _ _).symm.trans ((congrArg (· ≫ snd _ _) h).trans (lift_snd _ _))

include hcharts in
/-- A property of morphisms local on the target holds of the projection of the subscheme if it does
in the charts. -/
theorem reduction_property (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget Q]
    (hQ : ∀ (S : Type u) [CommRing S] [Algebra k S]
      (b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y) (r : SchemeTorsor.AffineRestriction P b)
      (J : Ideal r.torsor.A), IsReductionChart j π r J →
        Q (Spec.map (CommRingCat.ofHom (algebraMap S (r.torsor.A ⧸ J))))) :
    Q (j ≫ P.proj).left := by
  choose S hc ha b r J hb hmem hr using hcharts
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun y => Scheme.Hom.opensRange (b y).left)
    (top_le_iff.1 fun y _ => Opens.mem_iSup.2 ⟨y, hmem y⟩) fun y => ?_
  refine (Q.arrow_mk_iso_iff (morphismRestrictOpensRange _ (b y).left)).2 ?_
  obtain ⟨q, hq⟩ := (hr y).exists_isPullback
  have h := hq.map (Over.forget _)
  refine (Q.cancel_left_of_respectsIso h.isoPullback.hom _).1 ?_
  exact cast (congrArg (fun f => Q f) h.isoPullback_hom_snd).symm (hQ _ (b y) (r y) _ (hr y))

/-- **A subscheme of a torsor that is a reduction over charts is a torsor of the subgroup.** -/
def reductionTorsor :
    SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y where
  tot := Z
  proj := j ≫ P.proj
  action := reductionAction hcharts
  act_proj := (isPullback_reductionAction hcharts hπ).w
  isPullback := isPullback_reductionAction hcharts hπ
  flat := by
    have : IsZariskiLocalAtTarget (@Flat : MorphismProperty Scheme.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat)
    refine reduction_property hcharts (@Flat : MorphismProperty Scheme.{u}) fun S _ _ b r J hr => ?_
    have := hr.faithfullyFlat
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  surjective := reduction_property hcharts (@Surjective : MorphismProperty Scheme.{u})
    fun S _ _ b r J hr =>
      have := hr.faithfullyFlat
      ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := S) (B := r.torsor.A ⧸ J)⟩
  locallyOfFinitePresentation := by
    have : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFinitePresentation)
    exact reduction_property hcharts (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
      fun S _ _ b r J hr => (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
        (RingHom.finitePresentation_algebraMap.2 hr.finitePresentation)

end Charts

end MainEquivalence
