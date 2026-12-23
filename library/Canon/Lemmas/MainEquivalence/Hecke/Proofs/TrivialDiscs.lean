import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DiscLabels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PartMorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedSection
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingTransport
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdleLocus

/-!
# The discs of trivial modifications

A chain on a curve by which a Hecke colour acts has a disc at the labels of the colour.  The bundles
of the disc agree exactly when the modification of the chain is trivial, and the disc is then a
trivial chain smooth locally.

## Main results

* `SatakeTheory.MainEquivalence.labelsChainDisc_mem_agreeing_iff`: when the bundles of the disc agree.
* `SatakeTheory.MainEquivalence.exists_trivialDisc`: the disc is trivial smooth locally.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral SSet DerivedGeometry
open SatakeTheory.HeckeKernel SatakeTheory.LocalHecke SatakeTheory.CoarseFunctor
open AlgebraicGeometry.BeilinsonDrinfeld (tuple power_hom_ext)

namespace SatakeTheory.MainEquivalence

/-- A map out of the image of an object lifts, where all maps do. -/
private theorem exists_lift_of_map {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {p : A ⥤ C} {q : B ⥤ C} {F : A ⥤ B} (hF : F ⋙ q = p)
    (hp : ∀ (a : A) {S : C} (f : p.obj a ⟶ S), ∃ (b : A) (φ : a ⟶ b), p.IsHomLift f φ)
    (hq : ∀ {a b : B} (φ : a ⟶ b), q.IsStronglyCocartesian (q.map φ) φ) {Φ : C → Type*}
    {P : ∀ {S T : C}, Φ S → (S ⟶ T) → Prop} {a : A} (x : Φ (p.obj a)) {Q : B → Prop}
    (h : ∀ x : Φ (q.obj (F.obj a)), ∃ (z : B) (m : F.obj a ⟶ z), Q z ∧ P x (q.map m)) :
    ∃ (b : A) (m : a ⟶ b) (z : B), Q z ∧ Nonempty (F.obj b ≅ z) ∧ P x (p.map m) := by
  subst hF
  obtain ⟨z, m, hz, hm⟩ := h x
  obtain ⟨b, φ, hφ⟩ := hp a (q.map m)
  have hφ' := IsHomLift.fac' (F ⋙ q) (q.map m) φ
  have : q.IsHomLift (q.map m) (F.map φ) := IsHomLift.of_fac' _ _ _
    (IsHomLift.domain_eq (F ⋙ q) (q.map m) φ) (IsHomLift.codomain_eq (F ⋙ q) (q.map m) φ) hφ'
  have key {R S : C} (f : R ⟶ S) {c d : B} (ψ : c ⟶ d) [q.IsHomLift f ψ] :
      q.IsStronglyCocartesian f ψ := by
    subst_hom_lift q f ψ
    exact hq ψ
  have key' {R S T : C} {x : Φ R} {f : R ⟶ S} (hf : P x f) (h : S = T) : P x (f ≫ eqToHom h) := by
    subst h
    rwa [eqToHom_refl, Category.comp_id]
  have := key (q.map m) (F.map φ)
  have := hq m
  refine ⟨b, φ, z, hz,
    ⟨Functor.IsCocartesian.codomainUniqueUpToIso q (q.map m) (F.map φ) m⟩, ?_⟩
  rw [hφ', eqToHom_refl, Category.id_comp]
  exact key' hm _

/-- Smooth tuples of points stay smooth along smooth maps. -/
private theorem smooth_tuple_of_eq {k : CommRingCat.{u}} {X : Over (Spec k)} {I : Type u} [Finite I]
    {T T' : Over (Spec k)} {f : T' ⟶ T} (hf : Smooth f.left) {x : I → (T ⟶ X)}
    (hx : Smooth (tuple x).left) {y : I → (T' ⟶ X)} (h : ∀ i, y i = f ≫ x i) :
    Smooth (tuple y).left := by
  rw [show tuple y = f ≫ tuple x from power_hom_ext fun i => by simp [h]]
  exact MorphismProperty.comp_mem @Smooth _ _ hf hx

section Cuts

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {n s : ℕ} {e : Fin (n + 1) → Fin s}

/-- The bundles at the ends of a chain agree exactly when its modification is trivial. -/
theorem cutsAgree_iff_hasTrivialModification (a : (rootedCurveFibre L (actedModule.{u} n e)).obj)
    {c₀ c₁ c : GlobalNode a.1.chain.operation} (h₀ : c₀ ≤ c) (h₁ : c₁ ≤ c)
    (hc₁ : c₁.punctured = ∅)
    (e₀ : c₀ = (cutAt ((forgetCurveRoots L _).obj a) (GlobalCut.start _)).1)
    (e₁ : c₁ = (cutAt ((forgetCurveRoots L _).obj a) (finish _)).1)
    (ec : c = nodeAt ((forgetCurveRoots L _).obj a) ((wholeNode _).lift (toHeckeMap n e))) :
    UnitLocus.CutsAgree a.1.chain h₀ h₁ hc₁ ↔ UnitLocus.HasTrivialModification
      ((rootedCurveTransport L (toHeckeMap n e)).obj a).1.chain := by
  obtain ⟨τ, o, h, hs, hf, hw⟩ := UnitLocus.exists_colourPart.{u} n
  let b := (rootedCurveTransport L (toHeckeMap n e)).obj a
  have hb : b.1.chain.operation = UnitLocus.actingOperation.{u} n := b.2
  let g := (toTransport L (toHeckeMap n e) a).chain
  let o₁ := o.precomp (eqToHom hb)
  let o₂ := o₁.precomp (GlobalChain.Hom.operation g)
  have hl {m N} (h : o.lift m = N) : o₁.lift m = N.lift (eqToHom hb) :=
    (CrossMap.lift_precomp _ _ _).trans (congrArg _ h)
  have hl' {m N} (h : o.lift m = N) :
      o₂.lift m = (N.lift (eqToHom hb)).lift (GlobalChain.Hom.operation g) :=
    (CrossMap.lift_precomp _ _ _).trans (congrArg _ (hl h))
  have key {ρ σ : ModuleOperation.{u + 1}} (h : ρ = σ) :
      (GlobalCut.start ρ).1 = (GlobalCut.start σ).1.lift (eqToHom h) ∧
        (UnitLocus.endCut ρ).1 = (UnitLocus.endCut σ).1.lift (eqToHom h) ∧
          wholeNode ρ = (wholeNode σ).lift (eqToHom h) := by
    subst h
    exact ⟨(GlobalNode.lift_id _).symm, (GlobalNode.lift_id _).symm, (GlobalNode.lift_id _).symm⟩
  obtain ⟨k₀, k₁, k₂⟩ := key hb
  obtain ⟨T, hT⟩ := UnitLocus.exists_finset_cutsAgree a.1.chain o₂
    (m₀ := (ChainPoint.startNode h).around Set.univ) (m₁ := (ChainPoint.endNode h).around Set.univ)
    (e := (ChainPoint.startNode h).offPoints Set.univ) rfl rfl rfl rfl rfl rfl
    Set.univ_nonempty (ChainNode.around_le_offPoints _ _)
    (ChainNode.AgreesOff.around_le fun _ _ _ _ _ => trivial)
  have hb' := hT b.1.chain g o₁ rfl (le_wholeNode _) (le_wholeNode _) (UnitLocus.endCut _).2
    (k₀.trans (hl hs).symm) (k₁.trans (hl hf).symm) (k₂.trans (hl hw).symm)
  refine (hT a.1.chain (𝟙 _) o₂
    (Category.id_comp (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{u + 1}) _) h₀ h₁ hc₁
    (e₀.trans (Eq.trans ?_ (hl' hs).symm)) (e₁.trans (Eq.trans ?_ (hl' hf).symm))
    (ec.trans (Eq.trans ?_ (hl' hw).symm))).trans (Iff.trans (forall₂_congr fun r _ =>
      (map_eq_zero_iff _ (CommAlgCat.algEquivOfIso (asIso (GlobalChain.Hom.map g))).injective).symm)
        hb'.symm)
  · exact congrArg Subtype.val
      (cutAt_toTransport L (start_eq_lift (toHeckeMap n e) fun _ => rfl) a)
  · exact congrArg Subtype.val
      (cutAt_toTransport L (finish_eq_lift (toHeckeMap n e) fun _ => rfl) a)
  · exact nodeAt_toTransport L _ a

/-- Morphisms of chains keep trivial modifications. -/
theorem hasTrivialModification_of_hom
    {a b : (rootedCurveFibre L (UnitLocus.actingOperation.{u} n)).obj} (φ : a ⟶ b)
    (ha : UnitLocus.HasTrivialModification a.1.chain) :
    UnitLocus.HasTrivialModification b.1.chain := by
  obtain ⟨T, hT⟩ := UnitLocus.exists_finset_hasTrivialModification a.1.chain a.2
  have h := (hT a.1.chain (𝟙 _) a.2 (eqToHom_refl _ _).symm).1 ha
  exact (hT b.1.chain (RootedGlobalChain.Hom.chain φ.1) b.2
    (hom_operation ((forgetCurveRoots L _).map φ))).2 fun r hr =>
      (congrArg _ (h r hr)).trans (map_zero _)

/-- The chains of the section of trivial modifications have trivial modification. -/
theorem hasTrivialModification_actedSection (w : (droppedPairs L n e).obj) :
    UnitLocus.HasTrivialModification ((rootedCurveTransport L (toHeckeMap n e)).obj
      ((actedSection L n e).obj w)).1.chain :=
  hasTrivialModification_of_hom ((invTransformation (actedSectionHecke L n e)).toNatTrans.app w)
    (hasTrivialModification_changedGlobalChain w.fst.1.chain
      (ForgetChain.idle_of_eq (toForgetOperation_eq w.fst)))

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **The bundles of the disc of a chain agree** exactly when its modification is trivial. -/
theorem labelsChainDisc_mem_agreeing_iff (a : (rootedCurveFibre L (actedModule.{u} n e)).obj) :
    (labelsChainDisc hL hG e).obj ((rootedCurveTransport L (toColourAction n e)).obj a) ∈
      agreeing hL Set.univ ↔ UnitLocus.HasTrivialModification
        ((rootedCurveTransport L (toHeckeMap n e)).obj a).1.chain := by
  let c := (rootedCurveTransport L (toColourAction n e)).obj a
  let B := (labelsDiscPoint hG n s).obj ((labelsChainColour hG e).obj c)
  have hB : B.operation = labelsColour.{u} n s := labelsDiscPoint_obj_operation hG _
  have h : (FactorisationOperation.colour B.colourChain.chain.operation).isHecke = true :=
    LoopFamilies.isHecke_of_eq (labelsDiscPoint_operation hG _) rfl
  obtain ⟨f, hf, hf', hm⟩ := exists_crossChain_labelsDiscPoint hG c
  let g := (toTransport L (toColourAction n e) a).chain
  let v := CrossChain.precomp g f
  have : IsIso f.map := hm ▸ inferInstance
  have : IsIso v.map := inferInstanceAs (IsIso (GlobalChain.Hom.map g ≫ f.map))
  -- the parts of the disc
  obtain ⟨e₀, e₁, e₂⟩ := lift_labelsNodes (e := e) hB ((forgetCurveRoots L _).obj c) hf h
  have hl {m N} (h : f.operation.lift m = N) :
      v.operation.lift m = N.lift (GlobalChain.Hom.operation g) :=
    (CrossMap.lift_precomp _ _ _).trans (congrArg _ h)
  have u₀ := (hl e₀).trans (congrArg Subtype.val
    (cutAt_toTransport L (start_eq_lift (toColourAction n e) fun _ => rfl) a)).symm
  have u₁ := (hl e₁).trans (congrArg Subtype.val
    (cutAt_toTransport L (finish_eq_lift (toColourAction n e) fun _ => rfl) a)).symm
  have hw : HeckeKernel.offNode (fun i : ULift.{u} (Fin (n + 1)) => i.down) =
      wholeNode (UnitLocus.actingOperation.{u} n) :=
    GlobalNode.ext rfl ULift.down_surjective.range_eq
  have hw' : (HeckeKernel.offNode (actionLabels.{u} e)).lift (toColourAction.{u} n e) =
      (wholeNode (UnitLocus.actingOperation.{u} n)).lift (toHeckeMap.{u} n e) :=
    (offNode_eq_lift (l' := fun i : ULift.{u} (Fin (n + 1)) => e i.down)
      (start_eq_lift (toColourAction n e) fun _ => rfl) fun _ => rfl).symm.trans
        ((offNode_eq_lift (start_eq_lift (toHeckeMap n e) fun _ => rfl) fun _ => rfl).trans
          (congrArg (GlobalNode.lift _) hw))
  have u₂ := (hl e₂).trans ((nodeAt_toTransport L _ a).symm.trans (congrArg (nodeAt _) hw'))
  have hle {m m' : ChainNode B.colourChain.chain.operation} (h : m ≤ m')
      (hm : m'.support.Nonempty) := v.operation.lift_mono (B.colourChain.node_mono h)
        (B.colourChain.node_support_nonempty hm)
  have key : UnitLocus.CutsExtend B.colourChain.chain (ChainPoint.startNode h)
      (ChainPoint.endNode h) ↔ UnitLocus.HasTrivialModification
        ((rootedCurveTransport L (toHeckeMap n e)).obj a).1.chain := by
    obtain ⟨d, hd⟩ := UnitLocus.exists_discHom B.colourChain.chain.points
      (n₀ := aroundAll (ChainPoint.startNode h) ∅) (n₁ := aroundAll (ChainPoint.endNode h) ∅)
      rfl rfl
    have hd' := (UnitLocus.cutsAgree_iff_nodesAgree v rfl rfl rfl rfl Set.univ_nonempty
      (le_topNode h (ChainPoint.startNode h) ∅) (le_topNode h (ChainPoint.endNode h) ∅)
      (hle (le_topNode h _ ∅) Set.univ_nonempty) (hle (le_topNode h _ ∅) Set.univ_nonempty)
      ((congrArg GlobalNode.punctured u₁).trans (cutAt _ _).2) d hd).symm.trans
        (cutsAgree_iff_hasTrivialModification a _ _ _ u₀ u₁ u₂)
    exact ⟨fun ⟨t, ht, h'⟩ => hd'.1 (PuncturedDiscData.Hom.ext (ht.trans hd.symm) ▸ h'),
      fun h' => ⟨d, hd, hd'.2 h'⟩⟩
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hs {ρ σ : FactorisationOperation.{u + 1}} (e : ρ = σ) (m : ChainNode σ) :
        ∃ p, LoopFamilies.nodeAt e p = m := by
      subst e
      exact ⟨m, rfl⟩
    obtain ⟨p₀, h₀⟩ := hs ((labelsChainDisc hL hG e).obj c).2.symm (ChainPoint.startNode h)
    obtain ⟨p₁, h₁⟩ := hs ((labelsChainDisc hL hG e).obj c).2.symm (ChainPoint.endNode h)
    exact key.1 (((UnitLocus.CutsExtend.of_inputs_eq (congrArg ChainNode.inputs h₀)).symm.trans
      (ha (p₀, p₁) trivial)).trans (.of_inputs_eq (congrArg ChainNode.inputs h₁)))
  · have hn (m : ChainNode B.colourChain.chain.operation) :
        UnitLocus.CutsExtend B.colourChain.chain (ChainPoint.startNode h) m := by
      rcases labelsCut_eq_or_eq (B.colourChain.operation_eq.trans (congrArg _ hB)) h m with hm | hm
      · exact .of_inputs_eq (congrArg ChainNode.inputs hm).symm
      · exact (key.2 ha).trans (.of_inputs_eq (congrArg ChainNode.inputs hm).symm)
    exact fun p _ => (hn _).symm.trans (hn _)

/-- The points of a chain to which the disc of a trivial modification has a smooth map are those of
the modification along a smooth map. -/
theorem exists_labelPoint_eq (w : (droppedPairs L n e).obj) {z : (labelsDisc hL n).obj}
    (m : (labelsChainDisc hL hG e).obj ((colouredSection L n e).obj w) ⟶ z)
    (hm : ((labelsDisc hL n).p.map m).hom.toRingHom.Smooth) :
    ∃ f : testScheme ((labelsDisc hL n).p.obj z) ⟶ testScheme ((pairEnds L n e).obj w).snd.1,
      Smooth f.left ∧ ∀ i, labelPoint hL i z = f ≫ ((pairEnds L n e).obj w).snd.2 ⟨e i⟩ := by
  obtain ⟨α⟩ := nonempty_colouredSection_ends L n e (D := GlobalCut.start _)
    ((start_eq_lift (toColourAction n e) fun _ => rfl).symm.trans
      (start_eq_lift (toHeckeMap n e) fun _ => rfl))
  let t := (invTransformation α).toNatTrans.app w
  have : IsIso t := isIso_transformation_app _ w
  have : IsIso t.snd.1 := inferInstanceAs (IsIso
    (((ClassicalPrestack.fiberProductSnd _ _).toFunctor ⋙ (pointsStack X _).p).map t))
  have hs {A B : CommAlgCat.{u} k} (φ : A ⟶ B) [IsIso φ] : Smooth (testHom φ).left := by
    have : IsIso (testHom φ) := inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map φ.op))
    have : IsIso (testHom φ).left := inferInstanceAs (IsIso ((Over.forget _).map (testHom φ)))
    infer_instance
  have h := labelPoint_labelsChainDisc hL hG ((colouredSection L n e).obj w)
  refine ⟨testHom ((labelsDisc hL n).p.map m) ≫ testHom (eqToHom (h 0).choose) ≫ testHom t.snd.1,
    MorphismProperty.comp_mem @Smooth _ _ (HasRingHomProperty.Spec_iff.2 hm)
      (MorphismProperty.comp_mem @Smooth _ _ (hs (eqToHom (h 0).choose)) (hs t.snd.1)), fun i => ?_⟩
  refine (labelPoint_map hL i m).symm.trans ((congrArg (_ ≫ ·) ((h i).choose_spec.trans
    (congrArg (_ ≫ ·) (congrFun t.snd.2 ⟨e i⟩).symm))).trans ?_)
  rw [Category.assoc, Category.assoc]
  rfl

end Cuts

section Discs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {n s : ℕ} {e : Fin (n + 1) → Fin s}

/-- **The disc of a trivial modification is trivial** smooth locally, and smooth tuples of points
stay smooth. -/
theorem exists_trivialDisc (w : (droppedPairs L n e).obj)
    (p : PrimeSpectrum ((droppedPairs L n e).p.obj w)) :
    ∃ (w' : (droppedPairs L n e).obj) (m : w ⟶ w')
      (y : (ClassicalPrestack.ofFunctor (colourTuples X (heckeColour.{u} n))).obj),
      ((droppedPairs L n e).p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((droppedPairs L n e).p.map m).hom.toRingHom) ∧
      Nonempty ((labelsChainDisc hL hG e).obj ((colouredSection L n e).obj w') ≅
        (trivialFibre hL hH (FactorisationOperation.identity (heckeColour.{u} n))).obj y) ∧
      (Smooth (tuple fun i : ULift.{u} (Fin (n + 1)) =>
          ((pairEnds L n e).obj w).snd.2 ⟨e i.down⟩).left →
        Smooth (tuple fun i : ULift.{u} (Fin (n + 1)) => y.2.1 i.down).left) := by
  let F := (colouredSection L n e).comp (labelsChainDisc hL hG e)
  let G := trivialFibre hL hH (FactorisationOperation.identity (heckeColour.{u} n))
  have hF : F.obj w ∈ agreeing hL Set.univ :=
    (labelsChainDisc_mem_agreeing_iff hG hL _).2 (hasTrivialModification_actedSection w)
  obtain ⟨w', m, _, ⟨y, rfl, hy⟩, hi, hm, hp⟩ := exists_lift_of_map F.w
    (@(droppedPairs L n e).exists_lift) (@(localFibre hL _).isStronglyCocartesian)
    (Φ := fun R => PrimeSpectrum R) (P := fun p f => f.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom))
    (Q := fun z => ∃ y, G.obj y = z ∧ (Smooth (tuple fun i : ULift.{u} (Fin (n + 1)) =>
      ((pairEnds L n e).obj w).snd.2 ⟨e i.down⟩).left →
        Smooth (tuple fun i : ULift.{u} (Fin (n + 1)) => y.2.1 i.down).left)) p fun q => by
    obtain ⟨y, m, hm, hq⟩ := exists_hom_trivialIdle hL hH ⟨F.obj w, hF⟩ q
    refine ⟨_, m.hom, ⟨y, rfl, fun hw => ?_⟩, hm, hq⟩
    obtain ⟨f, hf, h⟩ := exists_labelPoint_eq hG hL w m.hom hm
    exact smooth_tuple_of_eq hf hw fun i => h i.down
  exact ⟨w', m, y, hm, hp, hi, hy⟩

end Discs

end SatakeTheory.MainEquivalence

end
