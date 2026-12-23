import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.ProductTorsors
import Canon.Lemmas.MainEquivalence.OpenCell.TorusCharts
import Canon.Lemmas.MainEquivalence.Push.PushedPoints
import Canon.Lemmas.MainEquivalence.VacuumCharacter.PushedLines
import Canon.Lemmas.MainEquivalence.VacuumCharacter.ScaledCharts
import Canon.MainEquivalence.ConstantType

/-!
# Charts of a push

Let the torus bundle `F₁` be the push of `F` along a section of a line for a central cocharacter. If
`F` and the line have sections on two charts, then so has `F₁`, and the transitions of `F` and `F₁`
differ by a central point of the Borel subgroup. A bundle for the Borel subgroup of type `F` and its
push of type `F₁` have the same transition.

## Main results

* `MainEquivalence.exists_twoCharts_frames`: charts with sections of a torus bundle and a line.
* `MainEquivalence.TypePush.exists_twoCharts`: the charts and transitions of a push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus LanglandsTheory.BunPicard
open BunUnipotent BunUnipotent.Cospan
open AlgebraicGeometry.SchemeTorsor (MapOver IsCentralPoint)
open scoped MonObj TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace MainEquivalence

variable {k Λ : Type u} [Field k] [IsAlgClosed k] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}

/-- **A torus bundle and a line have sections on two charts** of a curve. -/
theorem exists_twoCharts_frames [IsSmoothProjectiveCurve X.hom]
    (F : SchemeTorsor (SplitTorus.scheme k Λ) X) (L : SchemeTorsor (lineUnits k) X) :
    ∃ (R₀ R₁ R : CommAlgCat.{u} k) (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (w : TwoCharts Λ X F R₀ R₁ R a₀ a₁)
      (l₀ : affineBase R₀ ⟶ L.tot) (l₁ : affineBase R₁ ⟶ L.tot),
        l₀ ≫ L.proj = w.chart₀ ∧ l₁ ≫ L.proj = w.chart₁ := by
  have := CurveBridge.isIntegral X.hom
  let e := AddMonoidAlgebra.domCongrBialgEquiv k k (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).symm
  let ε : SplitTorus.scheme k (ULift.{u} ℤ) ⟶ lineUnits k :=
    algHomEquivSpec ((e : AddMonoidAlgebra k ℤ →ₐc[k] AddMonoidAlgebra k (ULift.{u} ℤ)) : _ →ₐ[k] _)
  have : IsMonHom ε := isMonHom_algHomEquivSpec _
  have : IsIso ε := inferInstanceAs (IsIso ((algSpec (.of k)).map
    (CommAlgCat.isoMk (AlgEquivClass.toAlgEquiv e)).hom.op))
  obtain ⟨U₀, U₁, h₀, h₁, -, -, -, ⟨w, hw₀, hw₁⟩, v, hv₀, hv₁⟩ :=
    exists_commonCharts F (ofGroupIso L ε)
  exact ⟨_, _, _, _, _, w, v.sect₀, v.sect₁, v.sect₀_proj.trans (hv₀.trans hw₀.symm),
    v.sect₁_proj.trans (hv₁.trans hw₁.symm)⟩

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {P : BorelTorus k H Λ}
  {F F₁ : SchemeTorsor P.torusGroup X} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {c : Contraction P.borelGroup}
  {c' : Contraction P.torusGroup} (hc : c.IsCompatible c' (groupMap r)) (hc₀ : c.act = snd _ _)
  (t : TypePush c' (constantType F) (constantType F₁)) {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R}
  {a₁ : R₁ ⟶ R} (w : TwoCharts Λ X F R₀ R₁ R a₀ a₁) {l₀ : affineBase R₀ ⟶ t.line.tot}
  {l₁ : affineBase R₁ ⟶ t.line.tot} (hl₀ : w.chart₀ = l₀ ≫ t.line.proj ≫ fst _ _)
  (hl₁ : w.chart₁ = l₁ ≫ t.line.proj ≫ fst _ _)

include hH hr hc hc₀ hl₀ hl₁

/-- **Charts of a push**: the transitions of the torus bundles differ by a central point, and those
of a bundle for the Borel subgroup and of its push agree. -/
theorem TypePush.exists_twoCharts :
    ∃ (w₁ : TwoCharts Λ X F₁ R₀ R₁ R a₀ a₁) (τ : Multiplicative Λ →* R),
      w₁.point = w.point * τ ∧ IsCentralPoint (charPoint τ ≫ P.torusInclusion) ∧
      ∀ {E : BundlesOfType X (groupMap r) (constantType F)}
        {E₁ : BundlesOfType X (groupMap r) (constantType F₁)} (p : t.Push c E E₁)
        {e₀ : (w.frame E.right.algebra).piece₀ ⟶ E.right.torsor.tot}
        {e₁ : (w.frame E.right.algebra).piece₁ ⟶ E.right.torsor.tot}
        {g : (w.frame E.right.algebra).overlap ⟶ P.radicalGroup},
        (w.frame E.right.algebra).IsTransition (borelProjection r) P.torusInclusion
          P.radicalInclusion E.right.torsor (E.toType ≫ F.pullbackFst _) e₀ e₁ g →
        ∃ (T : SchemeTorsor P.borelGroup (X ⊗ affineBase E.right.algebra))
          (m : MapOver (X ◁ (algSpec (.of k)).map p.base.op) T E₁.right.torsor)
          (e₀' : (w₁.frame E.right.algebra).piece₀ ⟶ T.tot)
          (e₁' : (w₁.frame E.right.algebra).piece₁ ⟶ T.tot),
          (w₁.frame E.right.algebra).IsTransition (borelProjection r) P.torusInclusion
            P.radicalInclusion T (m.hom ≫ E₁.toType ≫ F₁.pullbackFst _) e₀' e₁' g := by
  have : Limits.PreservesLimitsOfSize.{0, 0} (algSpec (CommRingCat.of k)) :=
    preservesLimitsOfSize_algSpec
  have hk {V : Over (Spec (CommRingCat.of k))} {x y : V ⟶ X ⊗ affineBase (.of k k)}
      (h : x ≫ fst _ _ = y ≫ fst _ _) : x = y :=
    CartesianMonoidalCategory.hom_ext _ _ h
      ((CommAlgCat.isInitialSelf.op.isTerminalObj (algSpec (.of k))).hom_ext _ _)
  have hc' : c'.act = snd _ _ := hc.act_eq_snd (torusInclusion_borelProjection hr) hc₀
  -- sections of `F` and frames of the line, and their transitions
  let x₀ : affineBase R₀ ⟶ (constantType F).torsor.tot := (F.isPullback_pullbackFst _).lift w.sect₀
    (l₀ ≫ t.line.proj) (w.sect₀_proj.trans (hl₀.trans (Category.assoc _ _ _).symm))
  let x₁ : affineBase R₁ ⟶ (constantType F).torsor.tot := (F.isPullback_pullbackFst _).lift w.sect₁
    (l₁ ≫ t.line.proj) (w.sect₁_proj.trans (hl₁.trans (Category.assoc _ _ _).symm))
  have hx₀ : x₀ ≫ (constantType F).torsor.proj = l₀ ≫ t.line.proj := IsPullback.lift_snd _ _ _ _
  have hx₁ : x₁ ≫ (constantType F).torsor.proj = l₁ ≫ t.line.proj := IsPullback.lift_snd _ _ _ _
  have hl : (affineMap a₀ ≫ l₀) ≫ t.line.proj = (affineMap a₁ ≫ l₁) ≫ t.line.proj := hk (by
    simp only [Category.assoc]
    rw [← hl₀, ← hl₁, w.isPullback.w])
  obtain ⟨u, hu, -⟩ := t.line.existsUnique_translation _ _ hl
  let τ : Multiplicative Λ →* R := (AddMonoidAlgebra.lift k R Λ).symm
    (algHomEquivSpec.symm (u ≫ c'.cocharacter))
  have hτ : charPoint τ = u ≫ c'.cocharacter := (congrArg algHomEquivSpec
    (Equiv.apply_symm_apply _ _)).trans (algHomEquivSpec.apply_symm_apply _)
  have hx : affineMap a₁ ≫ x₁ = lift (affineMap a₀ ≫ x₀) (charPoint w.point) ≫
      (constantType F).torsor.act := by
    refine (F.isPullback_pullbackFst _).hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, Category.assoc, SchemeTorsor.act_pullbackFst,
        comp_lift_assoc, lift_fst_assoc, Category.assoc, IsPullback.lift_fst, lift_snd,
        w.transition]
    · rw [Category.assoc, Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc, Category.assoc]
      exact (congrArg (_ ≫ ·) hx₁).trans (((Category.assoc _ _ _).symm.trans (hl.symm.trans
        (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) hx₀.symm))
  -- the charts of `F₁`
  have hp {V : Over (Spec (CommRingCat.of k))} {x : V ⟶ (constantType F).torsor.tot}
      {l : V ⟶ t.line.tot} (h : x ≫ (constantType F).torsor.proj = l ≫ t.line.proj) :
      (t.point x l h ≫ F₁.pullbackFst _) ≫ F₁.proj = l ≫ t.line.proj ≫ fst _ _ := by
    rw [Category.assoc, F₁.pullbackFst_proj]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) (t.point_proj h)).trans ?_)
    rw [Category.assoc, Category.assoc, whiskerLeft_fst]
  have hq {V W : Over (Spec (CommRingCat.of k))} (f : W ⟶ V) {x : V ⟶ (constantType F).torsor.tot}
      {l : V ⟶ t.line.tot} (h : x ≫ (constantType F).torsor.proj = l ≫ t.line.proj) :
      (f ≫ x) ≫ (constantType F).torsor.proj = (f ≫ l) ≫ t.line.proj := by
    rw [Category.assoc, h, Category.assoc]
  let w₁ : TwoCharts Λ X F₁ R₀ R₁ R a₀ a₁ :=
    { chart₀ := w.chart₀
      chart₁ := w.chart₁
      isPullback := w.isPullback
      isOpenPair := w.isOpenPair
      sect₀ := t.point x₀ l₀ hx₀ ≫ F₁.pullbackFst _
      sect₁ := t.point x₁ l₁ hx₁ ≫ F₁.pullbackFst _
      point := w.point * τ
      sect₀_proj := (hp hx₀).trans hl₀.symm
      sect₁_proj := (hp hx₁).trans hl₁.symm
      transition := by
        rw [← Category.assoc, t.comp_point hx₁ _ (hq _ hx₁), ← Category.assoc,
          t.comp_point hx₀ _ (hq _ hx₀), charPoint_mul, hτ]
        refine (congrArg (· ≫ F₁.pullbackFst _) (PushMap.lift_act_hom hc' t.map hx hu.symm
          (hq _ hx₀) (hq _ hx₁))).trans ?_
        rw [Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd]
        rfl }
  have hτ' : charPoint τ ≫ P.torusInclusion = u ≫ c.cocharacter := by
    rw [hτ, Category.assoc, hc.cocharacter_comp_torusInclusion hH hr hc₀]
  refine ⟨w₁, τ, rfl, hτ' ▸ (c.isCentralPoint hc₀).comp u, fun {E E₁} p {e₀ e₁ g} ht => ?_⟩
  -- the sections of the push
  let K := E.right.algebra
  have hE {V : Over (Spec (CommRingCat.of k))} {e : V ⟶ E.right.torsor.tot} {l : V ⟶ t.line.tot}
      {s : V ⟶ F.tot} (he : e ≫ E.toType ≫ F.pullbackFst _ = s)
      (hs : s ≫ F.proj = l ≫ t.line.proj ≫ fst _ _) :
      (e ≫ E.toType) ≫ (constantType F).torsor.proj = l ≫ t.line.proj := hk <|
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (F.pullbackFst_proj _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.proj) ((Category.assoc _ _ _).trans
        he)).trans (hs.trans (Category.assoc _ _ _).symm))))
  let b₀ := affineMap (chartLeft R₀ K) ≫ l₀
  let b₁ := affineMap (chartLeft R₁ K) ≫ l₁
  have h₀ : (e₀ ≫ E.toType) ≫ (constantType F).torsor.proj = b₀ ≫ t.line.proj :=
    hE ht.lift₀_map (by simp only [b₀, Category.assoc, w.sect₀_proj, hl₀])
  have h₁ : (e₁ ≫ E.toType) ≫ (constantType F).torsor.proj = b₁ ≫ t.line.proj :=
    hE ht.lift₁_map (by simp only [b₁, Category.assoc, w.sect₁_proj, hl₁])
  let q := X ◁ (algSpec (.of k)).map p.base.op
  let f₀ := p.point e₀ b₀ h₀
  let f₁ := p.point e₁ b₁ h₁
  have hf₀ : f₀ ≫ E₁.right.torsor.proj = (w.frame K).incl₀ ≫ q :=
    (p.point_proj h₀).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) ht.lift₀_proj))
  have hf₁ : f₁ ≫ E₁.right.torsor.proj = (w.frame K).incl₁ ≫ q :=
    (p.point_proj h₁).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) ht.lift₁_proj))
  have hs {V W : Over (Spec (CommRingCat.of k))} (f : W ⟶ V) {x : V ⟶ (constantType F).torsor.tot}
      {l : V ⟶ t.line.tot} (hx : x ≫ (constantType F).torsor.proj = l ≫ t.line.proj)
      {e : W ⟶ E.right.torsor.tot}
      (he : e ≫ E.toType ≫ F.pullbackFst _ = f ≫ x ≫ F.pullbackFst _)
      (h : (e ≫ E.toType) ≫ (constantType F).torsor.proj = (f ≫ l) ≫ t.line.proj) :
      p.point e (f ≫ l) h ≫ E₁.toType ≫ F₁.pullbackFst _ =
        f ≫ t.point x l hx ≫ F₁.pullbackFst _ := by
    have h' := hq f hx
    have e₁ : e ≫ E.toType = f ≫ x := (F.isPullback_pullbackFst _).hom_ext
      ((Category.assoc _ _ _).trans (he.trans (Category.assoc _ _ _).symm)) (h.trans h'.symm)
    have e₂ : t.point (e ≫ E.toType) (f ≫ l) h = t.point (f ≫ x) (f ≫ l) h' := by
      congr 1
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F₁.pullbackFst _)
      ((p.point_toType h).trans (e₂.trans (t.comp_point hx f h').symm))).trans
        (Category.assoc _ _ _))
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨hv₁, hv₂⟩ := (inducesTorusTorsor_iff hinj hr).1 (inducesTorusTorsor_toType hinj hr F₁ E₁)
  refine ⟨E₁.right.torsor.pullback q, .ofPullback _ q,
    (E₁.right.torsor.isPullback_pullbackFst q).lift f₀ _ hf₀,
    (E₁.right.torsor.isPullback_pullbackFst q).lift f₁ _ hf₁, ?_, ?_, IsPullback.lift_snd _ _ _ _,
    IsPullback.lift_snd _ _ _ _, ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (MapOver.act_hom _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hv₂).trans ?_)))
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hv₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) (MapOver.isPullback _).w).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerLeft_fst _ _))))))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (IsPullback.lift_fst _ _ _ _)).trans
      (hs (affineMap (chartLeft R₀ K)) hx₀ (ht.lift₀_map.trans
        (congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _).symm)) h₀))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (IsPullback.lift_fst _ _ _ _)).trans
      (hs (affineMap (chartLeft R₁ K)) hx₁ (ht.lift₁_map.trans
        (congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _).symm)) h₁))
  · have hb₀ : (w.frame K).res₀ ≫ b₀ = affineMap (chartLeft R K) ≫ affineMap a₀ ≫ l₀ := by
      rw [← affineMap_comp_assoc, chartLeft_chartMap, affineMap_comp_assoc]
    have hb₁ : (w.frame K).res₁ ≫ b₁ = affineMap (chartLeft R K) ≫ affineMap a₁ ≫ l₁ := by
      rw [← affineMap_comp_assoc, chartLeft_chartMap, affineMap_comp_assoc]
    have hb : (w.frame K).res₁ ≫ b₁ = lift ((w.frame K).res₀ ≫ b₀)
        (affineMap (chartLeft R K) ≫ u) ≫ t.line.act := by
      rw [hb₀, hb₁, ← hu, comp_lift_assoc]
    have h₀' : (((w.frame K).res₀ ≫ e₀) ≫ E.toType) ≫ (constantType F).torsor.proj =
        ((w.frame K).res₀ ≫ b₀) ≫ t.line.proj :=
      (congrArg (· ≫ _) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h₀).trans (Category.assoc _ _ _).symm))
    have h₁' : (((w.frame K).res₁ ≫ e₁) ≫ E.toType) ≫ (constantType F).torsor.proj =
        ((w.frame K).res₁ ≫ b₁) ≫ t.line.proj :=
      (congrArg (· ≫ _) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm))
    have key := p.point_act h₀' hc₀ ht.transition hb h₁'
    rw [← p.comp_point h₀, ← p.comp_point h₁] at key
    have hγ : (g ≫ P.radicalInclusion) * ((w.frame K).point ≫ P.torusInclusion) *
        ((affineMap (chartLeft R K) ≫ u) ≫ c.cocharacter) =
          (g ≫ P.radicalInclusion) * ((w₁.frame K).point ≫ P.torusInclusion) := by
      have e : (w₁.frame K).point = (w.frame K).point * (affineMap (chartLeft R K) ≫ charPoint τ) :=
        (congrArg (_ ≫ ·) (charPoint_mul _ _)).trans (MonObj.comp_mul _ _ _)
      rw [e, MonObj.mul_comp, Category.assoc _ (charPoint τ), hτ', ← mul_assoc, Category.assoc _ u]
    have hw₀ : ((w.frame K).res₀ ≫ f₀) ≫ E₁.right.torsor.proj =
        ((w.frame K).res₀ ≫ (w.frame K).incl₀) ≫ q := by
      rw [Category.assoc, hf₀, Category.assoc]
    have hw₁ : ((w.frame K).res₁ ≫ f₁) ≫ E₁.right.torsor.proj =
        ((w.frame K).res₁ ≫ (w.frame K).incl₁) ≫ q := by
      rw [Category.assoc, hf₁, Category.assoc]
    refine ((E₁.right.torsor.isPullback_pullbackFst q).comp_lift hf₁ hw₁ rfl rfl).trans
      ((E₁.right.torsor.lift_act_pullback q (key.trans (congrArg (lift _ · ≫ _) hγ))
        (w.frame K).isPullback.w.symm hw₀ hw₁).trans (congrArg (lift · _ ≫ _)
          ((E₁.right.torsor.isPullback_pullbackFst q).comp_lift hf₀ hw₀ rfl rfl).symm))

end MainEquivalence
