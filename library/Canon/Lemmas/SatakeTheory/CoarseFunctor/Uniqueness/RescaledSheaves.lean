import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RescaledBundles

/-!
# Sheaves for two identifications of the ratios of a line

The map of points for two identifications of the ratios of a line takes sheaves on the global
spaces for one identification to sheaves for the other, over the operators with at most one colour.
The sheaves at the colours, the crystals on bundles and the half-twisted sheaves stay.

## Main definitions

* `SatakeTheory.CoarseFunctor.RatioRoots.rescaleSimplex`: the map of sheaves.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

namespace InfinityCat

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W₁ W₂ W' : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π)} {β₂ : W₂ ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  {α₁ : Limits.pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W₁}
  {α₂ : Limits.pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W₂}
  {hω₁ : α₁ ≫ ω₁ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι)}
  {hβ₁ : α₁ ≫ β₁ = pullback.snd _ _ ≫ β'}
  {hω₂ : α₂ ≫ ω₂ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι)}
  {hβ₂ : α₂ ≫ β₂ = pullback.snd _ _ ≫ β'}

/-- Families of tuples of sections over the same operators. -/
theorem correspondenceFamily.comp_proj_eq {T : SSet.{w}} {t₁ : T ⟶ correspondenceFamily ω₁ β₁ p}
    {t₂ : T ⟶ correspondenceFamily ω₂ β₂ p} (h : ∀ d x, (t₁.app d x).1 = (t₂.app d x).1) :
    t₁ ≫ correspondenceFamily.proj ω₁ β₁ p = t₂ ≫ correspondenceFamily.proj ω₂ β₂ p :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ (h d))

/-- Tuples of sections with the same restriction to the kept parts. -/
theorem correspondenceFamily.keep_app_eq {d : SimplexCategoryᵒᵖ} {σ : ComposableArrows O d.unop.len}
    {s₁ : partPoints ω₁ σ ⟶ E} {s₂ : partPoints ω₂ σ ⟶ E}
    (h₁ : IsCorrespondenceSection ω₁ β₁ p σ s₁) (h₂ : IsCorrespondenceSection ω₂ β₂ p σ s₂)
    (h : partPoints.keep ι α₁ hω₁ σ ≫ s₁ = partPoints.keep ι α₂ hω₂ σ ≫ s₂) :
    (correspondenceFamily.keep ι p α₁ hω₁ hβ₁).app d ⟨σ, s₁, h₁⟩ =
      (correspondenceFamily.keep ι p α₂ hω₂ hβ₂).app d ⟨σ, s₂, h₂⟩ :=
  CorrespondenceSimplex.mk_congr h _ _

end InfinityCat

namespace SatakeTheory.CoarseFunctor.RatioRoots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ χ' : RatioFamily.{u, u + 1} L}
  (W : RatioRoots χ χ') {hχ : IsDetRatio χ} (hχ' : IsDetRatio χ')

theorem isCorrespondenceSection_rescale {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
    (hσ : ∀ i, (σ.obj i).points.index.card ≤ 1)
    {s : partPoints (globalOperations χ hχ) σ ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      σ s) :
    IsCorrespondenceSection (globalOperations χ' hχ')
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ' hχ') (toAnimated k)) (moduleFamilyProj k)
      σ (W.symm.rescaleParts hχ' hχ hσ ≫ s) := by
  refine ⟨by rw [Category.assoc, hs.1, rescaleParts_base], fun e he => hs.2 _ ?_⟩
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (W.symm.rescaleParts_fst hχ hσ (hχ := hχ')) (op ⦋1⦌)) e
  exact (congrArg SubOperation.IsLevelEdge h₂).mpr he

/-- A simplex of sheaves for `χ` over operators with at most one colour as one for `χ'`. -/
def rescaleSimplex {d : SimplexCategoryᵒᵖ} (x : (globalHeckeSheaves χ hχ).obj d)
    (hx : ∀ i, (x.1.obj i).points.index.card ≤ 1) : (globalHeckeSheaves χ' hχ').obj d :=
  ⟨x.1, W.symm.rescaleParts hχ' hχ hx ≫ x.2.1, W.isCorrespondenceSection_rescale hχ' hx x.2.2⟩

theorem map_rescaleSimplex {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : (globalHeckeSheaves χ hχ).obj d) (hx : ∀ i, (x.1.obj i).points.index.card ≤ 1) :
    (globalHeckeSheaves χ' hχ').map θ (W.rescaleSimplex hχ' x hx) =
      W.rescaleSimplex hχ' ((globalHeckeSheaves χ hχ).map θ x)
        (fun i => hx (θ.unop.toOrderHom i)) := by
  obtain ⟨σ, s, hs⟩ := x
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s)
    (W.symm.restrict_rescaleParts hχ hx θ.unop.toOrderHom)).trans (Category.assoc _ _ _))

theorem symm_rescaleSimplex {d : SimplexCategoryᵒᵖ} (x : (globalHeckeSheaves χ hχ).obj d)
    (hx : ∀ i, (x.1.obj i).points.index.card ≤ 1) :
    W.symm.rescaleSimplex hχ (W.rescaleSimplex hχ' x hx) hx = x := by
  obtain ⟨σ, s, hs⟩ := x
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s)
    (W.rescaleParts_symm hχ' hx)).trans (Category.id_comp _))

/-- The chains on discs of the points under operations with a colour as output. -/
def keptChains : pullback
      (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) ⟶ nerve (RootedColourChain.{u, u + 1} k H X) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm) ≫ keptColourChains k H X

variable (hχ) in
theorem keptColourDgPoints_toChains : keptColourDgPoints χ hχ ≫ pullback.fst _ _ ≫
    globalAutomorphicPoints.toChains χ hχ =
      keptChains ≫ nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm))

variable (hχ) in
theorem keptColourDgPoints_hom : keptColourDgPoints χ hχ ≫ pullback.fst _ _ ≫
    (globalAutomorphicPoints χ hχ).hom = keptColourDgPoints χ' hχ' ≫ pullback.fst _ _ ≫
      (globalAutomorphicPoints χ' hχ').hom :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))).symm))

theorem rescalePoints_keptColour {T : SSet.{u + 1}} (a : T ⟶ pullback
      (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X))
    (hz : ActsByOneColour hχ (a ≫ keptColourDgPoints χ hχ)) :
    W.rescalePoints hχ' hz = a ≫ keptColourDgPoints χ' hχ' := by
  refine points_ext ?_ ?_ ?_
  · rw [rescalePoints_hom, Category.assoc, Category.assoc, keptColourDgPoints_hom hχ hχ']
  · have e (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) :
        (a ≫ keptColourDgPoints χ hχ) ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ =
          (a ≫ keptChains) ≫ nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) := by
      rw [Category.assoc, keptColourDgPoints_toChains, Category.assoc]
    rw [rescalePoints_toChains]
    exact (liftNerve_comp_nerveMap _ (e χ hχ) _ fun b hb => rfl).trans (e χ' hχ').symm
  · rw [rescalePoints_snd, Category.assoc, Category.assoc]
    exact congrArg (a ≫ ·) ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)

theorem keep_rescaleParts {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
    (hσ : ∀ i, (σ.obj i).points.index.card ≤ 1) :
    partPoints.keep HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ) σ ≫ W.rescaleParts hχ hχ' hσ =
      partPoints.keep HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ' hχ')
        (keptColourDgPoints_operations χ' hχ') σ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (W.rescaleParts_fst hχ' hσ)).trans ?_)
    exact (partPoints.keep_fst _ _ _ σ).trans (partPoints.keep_fst _ _ _ σ).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (W.rescaleParts_snd hχ' hσ)).trans
      ((W.comp_rescalePoints hχ' _ _).trans ?_))
    have e := partPoints.keep_snd HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) σ
    refine (W.rescalePoints_congr hχ' e _ (e ▸ (actsByOneColour_parts hχ hσ).comp _)).trans ?_
    exact (W.rescalePoints_keptColour hχ' _ _).trans (partPoints.keep_snd _ _ _ σ).symm

/-- The sheaves at the colours stay. -/
theorem keepColours_rescaleSimplex [CharZero k] {d : SimplexCategoryᵒᵖ}
    (x : (globalHeckeSheaves χ hχ).obj d) (hx : ∀ i, (x.1.obj i).points.index.card ≤ 1) :
    (globalHeckeSheaves.keepColours χ' hχ').app d (W.rescaleSimplex hχ' x hx) =
      (globalHeckeSheaves.keepColours χ hχ).app d x := by
  obtain ⟨σ, s, hs⟩ := x
  exact correspondenceFamily.keep_app_eq _ _ _ _ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ s) (W.symm.keep_rescaleParts hχ hx (hχ := hχ'))))

/-- Loops that change the signs of the roots go to such loops. -/
theorem isGlobalNegationLoop_rescalePoints {T : SSet.{u + 1}}
    {z : T ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)} (hz : ActsByOneColour hχ z)
    {t : T _⦋1⦌} (h : IsGlobalNegationLoop χ hχ (z.app _ t)) :
    IsGlobalNegationLoop χ' hχ' ((W.rescalePoints hχ' hz).app _ t) := by
  obtain ⟨h₁, h₂, A, f, hf, h₃⟩ := h
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (W.rescalePoints_hom hχ' hz) (op ⦋1⦌)) t
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (W.rescalePoints_snd hχ' hz) (op ⦋1⦌)) t
  have e₃ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (W.rescalePoints_toChains hχ' hz) (op ⦋1⦌)) t
  have key : ∀ (c : ComposableArrows (HeckeChain χ hχ) 1)
      (_ : c = ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ hχ)).map f))
      (h : ∀ i, IsOneColoured hχ (c.obj i)),
      (IsOneColoured hχ).lift c h ⋙ W.rescaleFunctor hχ hχ' =
        ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ' hχ')).map f) := by
    rintro _ rfl h
    exact ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  refine ⟨?_, ?_, A, f, hf, e₃.trans (key _ h₃ _)⟩
  · exact (congrArg (fun y => y = (nerve HeckeOperation.{u} ⊗ animatedAlgebras k).σ 0
      ((nerve HeckeOperation.{u} ⊗ animatedAlgebras k).δ 1 y)) e₁).mpr h₁
  · exact (congrArg (fun y => y = (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 y)) e₂).mpr h₂

/-- Half-twisted sheaves go to half-twisted ones. -/
theorem isHalfTwistedOnCurve_rescaleSimplex (x : (globalHeckeSheaves χ hχ) _⦋0⦌)
    (hx : ∀ i, (x.1.obj i).points.index.card ≤ 1) (h : IsHalfTwistedOnCurve χ hχ x) :
    IsHalfTwistedOnCurve χ' hχ' (W.rescaleSimplex hχ' x hx) := by
  obtain ⟨σ, s, hs⟩ := x
  intro e he hloop
  let Θ := W.symm.rescaleParts hχ' hχ hx
  have h₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (W.symm.rescaleParts_fst hχ hx (hχ := hχ')) (op ⦋1⦌)) e
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (W.symm.rescaleParts_snd hχ hx (hχ := hχ')) (op ⦋1⦌)) e
  have hδ := NatTrans.naturality_apply Θ (SimplexCategory.δ 1).op e
  have hR : Θ ≫ pullback.snd _ _ ≫ pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ)
      (toAnimated k) = pullback.snd _ _ ≫ pullback.snd _ _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (W.symm.rescaleParts_snd hχ hx)).trans
      (W.symm.rescalePoints_snd hχ _))
  have key := h (Θ.app _ e) ?_ ?_
  · have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌))
      ((partPoints (globalOperations χ' hχ') σ).δ 1 e)
    have e₂ := congrArg ((pullback.snd _ _ ≫ pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ)
      (toAnimated k)).app (op ⦋0⦌)) hδ
    exact (congrArg₂ (fun a b => Prestack.IsNegationEdge a b (s.app _ (Θ.app _ e)))
      (e₁.symm.trans e₂) (congrArg (s.app (op ⦋0⦌)) hδ)).mpr key
  · exact (congrArg (fun y => y = (nerve (SubOperation HeckeActionOperad.toFinPtd σ)).σ 0
      ((nerve (SubOperation HeckeActionOperad.toFinPtd σ)).δ 1 y)) h₁).mpr he
  · refine (congrArg (IsGlobalNegationLoop χ hχ) h₂).mpr ?_
    exact W.symm.isGlobalNegationLoop_rescalePoints hχ _ hloop

/-- No colour acts on the module without labels alone. -/
theorem card_constChain_le (n : ℕ) (i : Fin (n + 1)) :
    ((constChain (HeckeActionOperad.moduleObject.{u + 1} 0) n).obj i).points.index.card ≤ 1 :=
  Nat.zero_le 1

theorem toIdentity_rescale (n : ℕ) :
    W.rescaleParts hχ hχ' (card_constChain_le n) ≫
        partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ' hχ') n ≫
          bunIdentityPoint χ' hχ' =
      partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) n ≫
        bunIdentityPoint χ hχ := by
  refine (Category.assoc _ _ _).symm.trans ?_
  have e : partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) n ≫ pullback.snd _ _ =
    pullback.snd _ _ := pullback.lift_snd _ _ _
  refine W.bunIdentityPoint_rescale hχ' (e ▸ actsByOneColour_parts hχ (card_constChain_le.{u} n)) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
  exact (W.rescaleParts_snd hχ' _).trans (W.rescalePoints_congr hχ' e.symm _ _)

theorem toSpace_rescale (n : ℕ) :
    W.rescaleParts hχ hχ' (card_constChain_le n) ≫ partPoints.toSpace eq_bunPosition.{u}
        (globalOperations χ' hχ') (bunIdentityPoint χ' hχ') n =
      partPoints.toSpace eq_bunPosition.{u} (globalOperations χ hχ) (bunIdentityPoint χ hχ) n := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift (W.toIdentity_rescale hχ' n) ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (W.rescaleParts_fst hχ' _))

theorem sectionsToSimplex_rescale [CharZero k] {d : SimplexCategoryᵒᵖ}
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}).obj d) :
    W.symm.rescaleParts hχ' hχ (card_constChain_le d.unop.len) ≫
        sectionsToSimplex eq_bunPosition.{u} (globalOperations χ hχ) (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ) F =
      sectionsToSimplex eq_bunPosition.{u} (globalOperations χ' hχ') (moduleFamilyProj k)
        (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ' hχ') F := by
  unfold sectionsToSimplex
  rw [← Category.assoc, toSpace_rescale]

/-- Crystals on bundles stay. -/
theorem rescaleSimplex_ofSections [CharZero k] {d : SimplexCategoryᵒᵖ}
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}).obj d) :
    W.rescaleSimplex hχ' ((correspondenceFamily.ofSections eq_bunPosition.{u}
        (globalOperations χ hχ) (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ)
          (toAnimated k)) (moduleFamilyProj k)
        (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ)
        (bunIdentityPoint_algebra χ hχ)).app d F) (card_constChain_le.{u} _) =
      (correspondenceFamily.ofSections eq_bunPosition.{u}
        (globalOperations χ' hχ') (pullback.snd (globalAutomorphicPoints.toAlgebras χ' hχ')
          (toAnimated k)) (moduleFamilyProj k)
        (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ' hχ')
        (bunIdentityPoint_algebra χ' hχ')).app d F :=
  CorrespondenceSimplex.mk_congr (W.sectionsToSimplex_rescale hχ' F) _ _

end SatakeTheory.CoarseFunctor.RatioRoots
