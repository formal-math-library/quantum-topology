import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.UniversalTransformation
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.ValueComparison
import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourMates

/-!
# Transformations of universal colours and the action of words

Let two families be embedded in the sections of colours, let `Φ` be a map between them, and let `T`
be a transformation from the universal colours of modules of the first family to those of their
images, which keeps the other colours.  If both embeddings keep the action of a word, then `T` at
the value of the word on a module is the value of the word on `T` at this module.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_arrowIso_of_spans`: morphisms of spans over a word.
* `SatakeTheory.CoarseFunctor.nonempty_arrowIso_mateAt`: the transformation at values of words.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement SegalAction Functor
open InfinityCat.MapEdge (component)
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Spans

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} (hr : IsTensored q r o T)

/-- **A morphism of spans over a word** ends at the value of the word on the morphism of the objects
on which it acts. -/
theorem nonempty_arrowIso_of_spans (W : Word q o T) {x x' : 𝒳} (g : r.obj x ≅ W.obj)
    (hg : q.IsHomLift (𝟙 (q.obj W.obj)) g.hom) {m m' y y' : (r ⋙ q).Fiber o}
    {π : x ⟶ Fiber.fiberInclusion.obj m} (hπ : (r ⋙ q).IsStronglyCocartesian W.t π)
    {c : x ⟶ Fiber.fiberInclusion.obj y} (hc : (r ⋙ q).IsStronglyCocartesian W.s c)
    {π' : x' ⟶ Fiber.fiberInclusion.obj m'} (hπ' : (r ⋙ q).IsStronglyCocartesian W.t π')
    {c' : x' ⟶ Fiber.fiberInclusion.obj y'} (hc' : (r ⋙ q).IsStronglyCocartesian W.s c')
    {v : x ⟶ x'} (hv : (r ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) v) (hv' : IsIso (r.map v))
    {e : m ⟶ m'} {e' : y ⟶ y'} (he : π ≫ Fiber.fiberInclusion.map e = v ≫ π')
    (he' : c ≫ Fiber.fiberInclusion.map e' = v ≫ c') :
    Nonempty (Arrow.mk e' ≅ Arrow.mk (valueMap hr (𝟙 W) e)) := by
  have : q.IsHomLift (𝟙 (q.obj W.obj)) (r.map v) := SegalAction.isHomLift_map _ _
  have : q.IsHomLift (𝟙 (q.obj W.obj)) ((asIso (r.map v)).symm ≪≫ g).hom := by
    have h : q.IsHomLift (𝟙 (q.obj W.obj) ≫ 𝟙 _) (inv (r.map v) ≫ g.hom) := inferInstance
    rwa [Category.comp_id] at h
  obtain ⟨α, β, hα, hαA, hαm, hβ⟩ := exists_spanIso hr W g π c
  obtain ⟨α', β', hα', hαA', hαm', hβ'⟩ :=
    exists_spanIso hr W ((asIso (r.map v)).symm ≪≫ g) π' c'
  have key : α ≫ pairMap hr (𝟙 W) e = v ≫ α' := hr.pair_hom_ext W _ (by
    rw [← cancel_mono (hr.wordIso W m').hom]
    simp only [r.map_comp, Category.assoc, map_pairMap, hαA']
    exact (congrArg _ (Category.comp_id _)).trans (hαA.trans (by simp))) (by
    rw [Category.assoc, Category.assoc, pairMap_proj, reassoc_of% hαm, hαm', he])
  have h₁ : (r ⋙ q).IsHomLift (𝟙 o) (Fiber.fiberInclusion.map (β.hom ≫ valueMap hr (𝟙 W) e)) :=
    (β.hom ≫ valueMap hr (𝟙 W) e).2
  have h₂ : (r ⋙ q).IsHomLift (𝟙 o) (Fiber.fiberInclusion.map (e' ≫ β'.hom)) := (e' ≫ β'.hom).2
  refine ⟨Arrow.isoMk β β' (Fiber.hom_ext (IsStronglyCocartesian.ext (r ⋙ q) W.s c (𝟙 o)
    (ψ := Fiber.fiberInclusion.map (β.hom ≫ valueMap hr (𝟙 W) e))
    (ψ' := Fiber.fiberInclusion.map (e' ≫ β'.hom)) ?_))⟩
  rw [Functor.map_comp, Functor.map_comp, reassoc_of% hβ, toValue_valueMap, reassoc_of% key,
    reassoc_of% he', hβ']

end Spans

section Families

variable {D : Type w} [Category.{0} D] {K C : SSet.{w}} [Quasicategory C] {p : C ⟶ nerve D}
  {f g : K ⟶ C}

/-- A transformation over the base lies over identities, on homotopy categories. -/
theorem isHomLift_homotopyHo {H : K ⊗ Δ[1] ⟶ C} (H₀ : ι₀ ≫ H = f) (H₁ : ι₁ ≫ H = g)
    {t : K ⟶ nerve D} (hH : H ≫ p = fst _ _ ≫ t) (x) :
    (indexFunctor p).IsHomLift (𝟙 ((indexFunctor t).obj x)) ((homotopyHo H H₀ H₁).app x) := by
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective x
  refine isHomLift_homMk p (component H H₀ H₁ k) _ ((SSet.yonedaEquiv_comp _ _).symm.trans ?_)
  rw [Category.assoc, hH]
  exact (component_fst_comp _ _).trans (mk₁_id_eq _).symm

/-- Maps that are equivalent over the base have isomorphic values. -/
theorem exists_iso_mapHo (h : AreNaturallyEquivalentOver p f g) (x) {S : D}
    (hx : (indexFunctor p).obj ((mapHo g).obj x) = S) :
    ∃ i : (mapHo f).obj x ≅ (mapHo g).obj x, (indexFunctor p).IsHomLift (𝟙 S) i.hom := by
  obtain ⟨H, H₀, H₁, hH, hi⟩ := h.exists_invertibleTransformation
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective x
  have := (MapEdge.isInvertibleTransformation_iff H H₀ H₁).1 hi k
  have hl := isHomLift_homotopyHo H₀ H₁ hH (HomotopyCategory.mk k)
  obtain rfl := (@IsHomLift.codomain_eq _ _ _ _ (indexFunctor p) _ _ _ _ _ _ hl).symm.trans hx
  exact ⟨@asIso _ _ _ _ ((homotopyHo H H₀ H₁).app _) this, hl⟩

end Families

open LabelledOperator ColourEmbedding

attribute [local instance] quasicategory_fibre

/-- A transformation of colours keeps those beside the new one over the operators. -/
theorem isInvertibleTransformation_keptMap {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
    {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R} (Y : ColourEmbedding q r col)
    (hr : IsCoCartesianFibration r) {K : SSet.{w}} {T : K ⊗ Δ[1] ⟶ newColours r}
    {t : K ⟶ nerve LabelledOperator.{w}} (hT : T ≫ pullback.snd _ _ = fst _ _ ≫ t)
    (h : IsInvertibleTransformation (T ≫ Y.kept)) :
    IsInvertibleTransformation (T ≫ Y.keptMap) := fun k => by
  have := hr.1
  refine isInvertibleEdge_of_isPullback
    (IsPullback.of_hasPullback r (nerveMap (relabel ⋙ PlainOperator.colours))) _
      (isInvertibleEdge_of_edge_eq ?_ (h k)) (s := t.app _ k) ?_
  · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    rw [Category.assoc, Category.assoc, keptMap, pullback.lift_fst]
    rfl
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, Category.assoc, Y.keptMap_comp, hT]
    exact component_fst_comp _ k

variable {E₁ E₂ R : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R} {Y₁ : ColourEmbedding q₁ r col₁} {Y₂ : ColourEmbedding q₂ r col₂} {Φ : E₁ ⟶ E₂}
  (hΦ : Φ ≫ q₂ = q₁) {T : relabelled q₁ ⊗ Δ[1] ⟶ newColours r} (T₀ : ι₀ ≫ T = Y₁.adjoint)
  (T₁ : ι₁ ≫ T = relabelledMap Φ hΦ ≫ Y₂.adjoint)
  (hT : T ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _)
  [InnerFibration (pullback.snd r (nerveMap colours))]

/-- The transformation at a module, in all families of colours. -/
theorem fiberInclusion_map_mateAt [Quasicategory (newColours r)] {S : LabelledOperator.{w}}
    (x : (fibre (pullback.snd q₁ (nerveMap relabel)) (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌) :
    Fiber.fiberInclusion.map ((hoFibre Y₁.keptMap_comp S).map (mateAt hΦ T₀ T₁ hT x)) =
      (homotopyHo T T₀ T₁).app (HomotopyCategory.mk x.1) := by
  let c := lift (SSet.const x) (𝟙 Δ[1])
  exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext
    ((SSet.yonedaEquiv_comp (c ≫ fibreTransformation T hT _) (fibre _ _).ι).symm.trans
      ((congrArg (fun f => SSet.yonedaEquiv (c ≫ f)) (fibreTransformation_ι T hT _)).trans
        (HoCat.component_whiskerRight T _ x))))

/-- **A transformation of universal colours at the value of a word** is the value of the word on the
transformation. -/
theorem nonempty_arrowIso_mateAt (hr : IsCoCartesianFibration r) (hq₁ : IsCoCartesianFibration q₁)
    (hcol₁ : col₁ ≫ r = q₁ ≫ nerveMap PlainOperator.colours)
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (hk : IsInvertibleTransformation (T ≫ Y₂.kept)) {m : ℕ}
    (hten : IsTensored (indexFunctor (relabelledProj r)) (mapHo Y₁.keptMap)
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (hten' : IsTensored (indexFunctor (relabelledProj r)) (mapHo (moduleColours hcol₁))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    {d : LabelledOperator.{w}} {s t : d ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m}
    (ht : ForgetsColours m t) (ht₁ : Y₁.Keeps t) (hs₁ : Y₁.Keeps s) (ht₂ : Y₂.Keeps t)
    (hs₂ : Y₂.Keeps s) (V : (indexFunctor (relabelledProj r)).Fiber d)
    {x x' : (fibre (pullback.snd q₁ (nerveMap relabel)) (nerveEquiv.symm _) : SSet.{w}) _⦋0⦌}
    (i : (hoFibre (moduleColours_comp hcol₁) _).obj (HomotopyCategory.mk x') ≅
      hten'.valueFiber ((fibreWord s ht).obj V)
        ((hoFibre (moduleColours_comp hcol₁) _).obj (HomotopyCategory.mk x))) :
    Nonempty (Arrow.mk ((hoFibre Y₁.keptMap_comp _).map (mateAt hΦ T₀ T₁ hT x')) ≅
      Arrow.mk (valueMap hten (𝟙 ((fibreWord s ht).obj V))
        ((hoFibre Y₁.keptMap_comp _).map (mateAt hΦ T₀ T₁ hT x)))) := by
  have := Y₁.quasicategory_newColours
  have := Y₁.quasicategory_relabelled
  have := hr.1
  have := quasicategory_of_innerFibration r
  let o := labelled.{w} ⟨FinPtd.of 0, Fin.elim0⟩ m
  let W := (fibreWord s ht).obj V
  let n := (hoFibre (moduleColours_comp hcol₁) o).obj (HomotopyCategory.mk x)
  let Q := indexFunctor (relabelledProj r)
  let M := mapHo (moduleColours hcol₁) ⋙ Q
  have eR : mapHo Y₁.keptMap ⋙ Q = indexFunctor (pullback.snd r (nerveMap colours)) :=
    (mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor Y₁.keptMap_comp)
  have eM : M = indexFunctor (pullback.snd q₁ (nerveMap relabel)) :=
    (mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor (moduleColours_comp hcol₁))
  -- the span of the word at the module
  let c := hten'.toValue W n ≫ Fiber.fiberInclusion.map i.inv
  have hπ : M.IsStronglyCocartesian W.t (hten'.proj W n) :=
    inferInstanceAs ((mapHo (moduleColours hcol₁) ⋙ Q).IsStronglyCocartesian W.t _)
  have hc₀ : M.IsStronglyCocartesian W.s c := by
    have h : M.IsHomLift (𝟙 o) (Fiber.fiberInclusion.map i.inv) := i.inv.2
    have := IsStronglyCocartesian.of_isIso M (𝟙 o) (Fiber.fiberInclusion.map i.inv)
    have : M.IsStronglyCocartesian W.s (hten'.toValue W n) :=
      inferInstanceAs ((mapHo (moduleColours hcol₁) ⋙ Q).IsStronglyCocartesian W.s _)
    rw [← Category.comp_id W.s]
    infer_instance
  -- both families of universal colours keep it
  have keeps {ρ : relabelled q₁ ⟶ newColours r} (hρ : ρ ≫ pullback.snd _ _ = pullback.snd _ _)
      {f : d ⟶ o} (hf : KeepsTransports (pullback.snd q₁ (nerveMap relabel)) (pullback.snd r _) ρ f)
      {a b} {φ : a ⟶ b} (h : M.IsStronglyCocartesian (eqToHom V.2 ≫ f) φ) :
      (mapHo Y₁.keptMap ⋙ Q).IsStronglyCocartesian (eqToHom V.2 ≫ f) ((mapHo ρ).map φ) := by
    obtain ⟨V, rfl⟩ := V
    rw [eqToHom_refl, Category.id_comp] at h ⊢
    rw [eR]
    rw [eM] at h
    exact hf.keepsAt (.of_isPullback (IsPullback.of_hasPullback _ _) hq₁) hρ _ φ h
  have keeps₂ {f : d ⟶ o} (hf : Y₂.Keeps f) : KeepsTransports (pullback.snd q₁ (nerveMap relabel))
      (pullback.snd r _) (relabelledMap Φ hΦ ≫ Y₂.adjoint) f := fun e he hec =>
    hf _ ((congrArg (fun g => g.app _ e) (relabelledMap_snd hΦ)).trans he)
      (isCoCartesianEdge_relabelledMap hq₁ hΦ hc hec)
  have hρ₂ : (relabelledMap Φ hΦ ≫ Y₂.adjoint) ≫ pullback.snd r _ = pullback.snd _ _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (relabelledMap Φ hΦ ≫ ·) Y₂.isOver.2.1).trans (relabelledMap_snd hΦ))
  -- the colours of the span
  have hkept : AreNaturallyEquivalentOver (relabelledProj r) (Y₁.adjoint ≫ Y₁.keptMap)
      (moduleColours hcol₁) :=
    areNaturallyEquivalentOver_of_isPullback (.of_hasPullback _ _) hr
      (by
        rw [Category.assoc, Y₁.keptMap_comp, moduleColours_comp]
        exact Y₁.isOver.2.1)
      (by
        rw [Category.assoc, keptMap, pullback.lift_fst, moduleColours, pullback.lift_fst]
        exact Y₁.adjoint_kept)
  have := hkept.innerFibration
  have := quasicategory_of_innerFibration (relabelledProj r)
  obtain ⟨j, hj⟩ := exists_iso_mapHo hkept (hten'.pair W n) (hten'.obj_pair W n)
  have hw : Q.IsHomLift (𝟙 (Q.obj W.obj)) (hten'.wordIso W n).hom := inferInstance
  obtain ⟨α⟩ := (Y₁.isTransportOf_kept.equivalent hr Y₂.isTransportOf_kept
    (CatTransfer.areNaturallyEquivalentOver_rfl _)).areNaturallyEquivalent.nonempty_iso_hoFunctor
  have hT' : IsInvertibleTransformation (T ≫ Y₁.keptMap) := isInvertibleTransformation_keptMap Y₁ hr
    hT ((isInvertibleTransformation_comp_iff T₀ T₁ _).2 fun k => (NatIso.isIso_map_iff α _).2
      ((isInvertibleTransformation_comp_iff T₀ T₁ _).1 hk k))
  let F := hoFibre Y₁.keptMap_comp o
  let A := fibreMap Y₁.adjoint Y₁.isOver.2.1 (nerveEquiv.symm o)
  let B := fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) (nerveEquiv.symm o) ≫
    fibreMap Y₂.adjoint Y₂.isOver.2.1 (nerveEquiv.symm o)
  refine nonempty_arrowIso_of_spans hten W (x := (mapHo Y₁.adjoint).obj (hten'.pair W n))
    (x' := (mapHo (relabelledMap Φ hΦ ≫ Y₂.adjoint)).obj (hten'.pair W n))
    (m := F.obj (HomotopyCategory.mk (A.app _ x))) (m' := F.obj (HomotopyCategory.mk (B.app _ x)))
    (y := F.obj (HomotopyCategory.mk (A.app _ x'))) (y' := F.obj (HomotopyCategory.mk (B.app _ x')))
    (j ≪≫ hten'.wordIso W n) ?_ (keeps Y₁.isOver.2.1 ht₁ hπ) (keeps Y₁.isOver.2.1 hs₁ hc₀)
    (keeps hρ₂ (keeps₂ ht₂) hπ) (keeps hρ₂ (keeps₂ hs₂) hc₀) (v := (homotopyHo T T₀ T₁).app _)
    ?_ ?_ ?_ ?_
  · have h := @IsHomLift.comp _ _ _ _ Q _ _ _ _ _ _ _ _ _ _ hj hw
    rwa [Category.comp_id] at h
  · have h := isHomLift_homotopyHo T₀ T₁ hT (hten'.pair W n)
    rw [← eM] at h
    rw [← hten'.obj_pair W n, eR]
    exact h
  · obtain ⟨k, hk⟩ := HomotopyCategory.mk_surjective (hten'.pair W n)
    rw [← hk]
    exact (isInvertibleTransformation_comp_iff T₀ T₁ _).1 hT' k
  · exact (congrArg (_ ≫ ·) (fiberInclusion_map_mateAt hΦ T₀ T₁ hT x)).trans
      ((homotopyHo T T₀ T₁).naturality _)
  · exact (congrArg (_ ≫ ·) (fiberInclusion_map_mateAt hΦ T₀ T₁ hT x')).trans
      ((homotopyHo T T₀ T₁).naturality c)

end SatakeTheory.CoarseFunctor
