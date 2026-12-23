import Canon.Lemmas.InfinityCat.Proofs.ModulesTensorProduct
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.OneLabelValue
import Canon.Lemmas.SatakeTheory.Existence.Representations.SpectralFunctor
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# The sheaves of representations over one label

The sheaf over one label that a representation gives is, on the tuples with a point of `W`, the
sheaf on `W` of the representation.

## Main results

* `SatakeTheory.exists_spectralFunctor_obj`
* `SatakeTheory.exists_isGivenAtLabels`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
  LanglandsTheory.FamilyTransform

noncomputable section

namespace SatakeTheory

section Vertex

/-- The one-colour tuple has one part. -/
instance subsingleton_subOperation (n : ℕ) :
    Subsingleton (SubOperation FactorisationOperad.toFinPtd.{u + 1} (wholeVertex.{u} n)) where
  allEq := by
    rintro ⟨a, b, c, h₁, h₂, r⟩ ⟨a', b', c', h₁', h₂', r'⟩
    obtain rfl : a = a' := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = b' := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : c = c' := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : r = r' := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- There is one chain of parts of every length. -/
instance subsingleton_subOperation_nerve (n : ℕ) (d : SimplexCategoryᵒᵖ) : Subsingleton
    ((nerve (SubOperation FactorisationOperad.toFinPtd.{u + 1} (wholeVertex.{u} n))).obj d) where
  allEq _ _ := CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ =>
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- The part of the one-colour tuple. -/
def onlyPart (n : ℕ) :
    nerve (SubOperation FactorisationOperad.toFinPtd.{u + 1} (wholeVertex.{u} n)) _⦋0⦌ :=
  nerveEquiv.symm ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩

variable {B E W Z : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {p : E ⟶ B ⊗ NFin.{u + 1}} {b : Z ⟶ B} {V : W.Subcomplex} (ev : (V : SSet.{u + 1}) ⟶ Z)
  (r : middleObjects (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) ⟶
    (coCartesianSections p (b ▷ NFin.{u + 1}) : SSet.{u + 1}))

/-- Over a colour with one label the values are those of one object. -/
theorem evaluatedSection_wholeVertex {n : ℕ}
    (hσ : wholeVertex n ∈ (chainsInto ω V).obj (op ⦋0⦌))
    (y : Δ[0] ⟶ (coCartesianSections p (b ▷ NFin.{u + 1}) : SSet.{u + 1}))
    (hy : y ≫ coCartesianSectionsProj p (b ▷ NFin.{u + 1}) =
      SSet.yonedaEquiv.symm ((nerveMap FactorisationOperad.toFinPtd).app (op ⦋0⦌)
        (wholeVertex n))) :
    evaluatedSection ev r hσ y hy = partPoints.toPart hσ ≫ ev ≫ lift (𝟙 _)
      (SSet.const (r.app _ ((partObjects (wholeVertex n) y hy).app _ (onlyPart n)))) ≫
        familiesMap p (b ▷ NFin.{u + 1}) := by
  have h : pullback.fst (nerveMap (SubOperation.toOperation (wholeVertex n))) ω =
      SSet.const (onlyPart n) := by
    ext d x
    exact Subsingleton.elim _ _
  rw [evaluatedSection, h, SSet.const_comp, ← Category.assoc (partPoints.toPart hσ),
    ← Category.assoc (partPoints.toPart hσ ≫ ev), comp_lift, Category.comp_id, SSet.comp_const]
  rfl

/-- A map of one position that keeps it is degenerate. -/
theorem mk₁_eq_degenerate {m : ℕ} (f : FinPtd.of.{u + 1} 1 ⟶ FinPtd.of m) (hm : m = 1)
    (hf : (f : Fin 1 → Option (Fin m)) 0 ≠ none) :
    (ComposableArrows.mk₁ f : NFin.{u + 1} _⦋1⦌) = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) := by
  subst hm
  obtain rfl : f = 𝟙 _ := by
    refine funext fun a : Fin 1 => ?_
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hf
    exact hb.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The positions under the output are kept. -/
theorem keepLeaves_ne_none {x : PositionPart.{u}} {a : Fin x.mid.card} (h : a ∈ x.leaves) :
    (keepLeaves.app x : Fin x.mid.card → Option (Fin x.leaves.card)) a ≠ none := by
  change (if h : a ∈ x.leaves then some _ else none) ≠ none
  rw [dif_pos h]
  exact Option.some_ne_none _

/-- All positions of the part of the one-colour tuple are kept. -/
theorem keepNerve_onlyPart (n : ℕ) : SSet.yonedaEquiv (lift (SSet.const
      ((nerveMap (partToPositions (wholeVertex n))).app _ (onlyPart n))) (𝟙 Δ[1]) ≫ keepNerve) =
    NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) := by
  let x : SubOperation FactorisationOperad.toFinPtd.{u + 1} (wholeVertex.{u} n) :=
    ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩
  have hc : x.leaves.card = 1 := congrArg FinPtd.card (congrArg (fun F => F.obj x)
    (RepresentationFamilyFixtures.toFinPtd_vertex (π := FactorisationOperad.toFinPtd.{u + 1})
      (wholeVertex n)))
  refine Eq.trans ?_ (mk₁_eq_degenerate (m := x.leaves.card)
    (keepLeaves.app ((partToPositions (wholeVertex n)).obj x)) hc ?_)
  · exact component_nerveHomotopy keepLeaves ((partToPositions (wholeVertex n)).obj x)
  · have h0 : (0 : Fin 1) ∈ x.leaves := by
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (hc ▸ Nat.one_pos)
      exact (Subsingleton.elim (α := Fin 1) a 0) ▸ ha
    exact keepLeaves_ne_none h0

/-- Over the one-colour tuple an object is equivalent to its restriction to the positions under the
output. -/
theorem exists_edge_leafRestriction {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}}
    (hq : IsCoCartesianFibration q) {n : ℕ} {z : (middleObjects q) _⦋0⦌}
    (hz : (pullback.fst middleNerve.{u + 1} q).app _ z =
      (nerveMap (partToPositions (wholeVertex n))).app _ (onlyPart n))
    {x : (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌}
    (hx : (pullback.snd middleNerve.{u + 1} q).app _ z = x.1) :
    ∃ y : (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌, (leafRestriction hq).app _ z = y.1 ∧
      ∃ v : Edge x y, IsInvertibleEdge v := by
  obtain ⟨hH, h₀, hc, -⟩ := (exists_leafTransport hq).choose_spec
  let H := (exists_leafTransport hq).choose
  let e : Edge x.1 ((leafRestriction hq).app _ z) :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H))
      ((δ_one_component H z).trans ((congrArg (fun f => f.app (op ⦋0⦌) z) h₀).trans hx))
      (δ_zero_component H z)
  have he : q.app _ e.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) := by
    refine (SSet.yonedaEquiv_comp _ q).symm.trans (Eq.trans ?_ (keepNerve_onlyPart n))
    rw [Category.assoc, hH, ← Category.assoc, lift_whiskerRight, SSet.const_comp, hz]
  let y : (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌ := ⟨(leafRestriction hq).app _ z,
    (vertex_mem_fibre_iff q _ _).2 ((congrArg (q.app _) e.tgt_eq).symm.trans
      ((δ_naturality_apply q 0 e.edge).trans ((congrArg (NFin.{u + 1}.δ 0) he).trans
        (δ_comp_σ_self_apply 0 _))))⟩
  exact ⟨y, rfl, exists_isInvertibleEdge_fibre_of_isCoCartesianEdge hq.1 (y := y) (Edge.id x.1)
    (isCoCartesianEdge_σ hq.1 x.1) e (hc z) (((σ_naturality_apply q 0 x.1).trans
      (congrArg (NFin.{u + 1}.σ 0) ((vertex_mem_fibre_iff q _ _).1 x.2))).trans he.symm)⟩

end Vertex

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [Bialgebra k H]
  (X : Over (Spec (CommRingCat.of k))) {W : Prestack k}
  [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (hp : IsCoCartesianFibration (moduleFamilyProj k))
  (hpart : HasPartitionExtensions (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (Prestack.qcohProj W))
  {g : nerve (ComoduleTuple k H) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}

/-- The sheaf on `W` of a representation. -/
def sheafOfRep (hg : g ≫ Prestack.qcohProj W = ComoduleTuple.proj k H)
    (V : FDComod.{u, u} k H) : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌ :=
  (fibreMap g hg (NFin.pt.{u + 1} 1)).app _ (ComoduleTuple.objectVertex (degreeZero V))

variable (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W) g)

section Value

variable {T : SSet.{u + 1}} {ω : T ⟶ nerve FactorisationOperation.{u + 1}}
  {a : T ⟶ animatedAlgebras k} {P : T.Subcomplex} {v : (P : SSet.{u + 1}) ⟶ W.points}
  (hv : v ≫ W.proj = P.ι ≫ a)
  (hP : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto (pullback.fst a (toAnimated k) ≫ ω) (dgPart a P)).obj (op ⦋n⦌))
  (hW : leftFibrations (lift (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))
  (hO : LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)))
  [Quasicategory (sheafFamily ω a)] (ht : HasTuples (indexFunctor (sheafFamily.proj ω a)))

omit [Quasicategory (DGAlgebra k)] [Quasicategory (sheafFamily ω a)] in
/-- **The sheaf over one label of a sheaf on `W`** is this sheaf, at the value. -/
theorem areNaturallyEquivalentOver_valueSheaves
    {x : (chainObjects (pullback.fst a (toAnimated k) ≫ ω) (dgPart a P)
      (Prestack.qcohProj W)) _⦋0⦌} (h : ((chainObjects.toChain _).app _ x).1 = wholeVertex 0)
    {F : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌} (hx : (chainObjects.toObject _).app _ x = F.1) :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (eqToHom (congrArg (partPoints _) h.symm) ≫ ((valueSheaves hv hp hq).app _ x).2.1)
      (partPoints.toPart (hP (σ := wholeVertex 0) fun _ _ => rfl) ≫ dgValue v hv ≫
        Prestack.sectionMap W F) := by
  have hσ := hP (σ := wholeVertex 0) fun _ _ => rfl
  let y : Δ[0] ⟶ (Prestack.QCohTensor W : SSet.{u + 1}) :=
    SSet.yonedaEquiv.symm ((chainObjects.toObject _).app _ x)
  have hy : y ≫ Prestack.qcohProj W = SSet.yonedaEquiv.symm
      ((nerveMap FactorisationOperad.toFinPtd).app (op ⦋0⦌) (wholeVertex 0)) := by
    rw [← h]
    exact chainObjects.yonedaEquiv_symm_comp x
  let z := (partObjects (wholeVertex 0) y hy).app _ (onlyPart 0)
  have key : eqToHom (congrArg (partPoints _) h.symm) ≫ ((valueSheaves hv hp hq).app _ x).2.1 =
      partPoints.toPart hσ ≫ dgValue v hv ≫ lift (𝟙 _) (SSet.const
        ((leafRestriction hq).app _ z)) ≫ familiesMap _ _ :=
    (evaluatedSection_congr _ _ h.symm rfl hσ ((chainObjects.toChain _).app _ x).2 hy
      (chainObjects.yonedaEquiv_symm_comp x)).symm.trans
        (evaluatedSection_wholeVertex _ _ hσ y hy)
  have h₁ : partObjects (wholeVertex 0) y hy ≫ pullback.fst _ _ =
    nerveMap (partToPositions (wholeVertex 0)) := pullback.lift_fst _ _ _
  have h₂ : partObjects (wholeVertex 0) y hy ≫ pullback.snd _ _ =
      SSet.const ((chainObjects.toObject _).app _ x) :=
    (pullback.lift_snd _ _ _).trans ((congrArg (SubOperation.levelMap (wholeVertex 0) ≫ ·)
      (SSet.yonedaEquiv_symm_zero _)).trans (SSet.comp_const _ _))
  obtain ⟨E, hE, e, he⟩ := exists_edge_leafRestriction hq (n := 0) (z := z) (x := F)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) _)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) _).trans
      ((InfinityCat.const_app_vertex _ _).trans hx))
  have hs : lift (𝟙 _) (SSet.const ((leafRestriction hq).app _ z)) ≫ familiesMap _ _ =
      Prestack.sectionMap W E := by
    rw [hE]
    exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ E.1).symm
  refine (congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _) (key.trans
    (congrArg (fun s => partPoints.toPart hσ ≫ dgValue v hv ≫ s) hs))).mpr ?_
  refine CatTransfer.areNaturallyEquivalentOver_comp_left _
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ (areNaturallyEquivalentOver_sectionMap ?_))
  have := Prestack.quasicategory_qcoh W
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  exact (Prestack.sheafClass_eq_iff.2 ⟨@asIso _ _ _ _ _ this⟩).symm

/-- **The sheaf over one label of a representation** is its sheaf on `W`, at the value. -/
theorem exists_valueFunctor_obj (V : FDComod.{u, u} k H) : ∃ O : (sheafFamily ω a) _⦋0⦌,
    (valueFunctor hv hp hpart hq hP hg hW hO ht).toFunctor.obj V =
        Truncated.HomotopyCategory.mk O ∧
      ∃ h : O.1 = wholeVertex 0, AreNaturallyEquivalentOver (moduleFamilyProj k)
        (eqToHom (congrArg (partPoints _) h.symm) ≫ O.2.1)
        (partPoints.toPart (hP (σ := wholeVertex 0) fun _ _ => rfl) ≫ dgValue v hv ≫
          Prestack.sectionMap W (sheafOfRep hg.1 V)) := by
  let x := (StepTuple.toChainObjects hP g hg.1).app (op ⦋0⦌) (nerveEquiv.symm (StepTuple.ofRep V))
  have h : ((chainObjects.toChain _).app _ x).1 = wholeVertex 0 :=
    (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app
      (StepTuple.toChainObjects_toChain hP g hg.1) (op ⦋0⦌)) _)).trans (ComposableArrows.ext₀ rfl)
  have hx : (chainObjects.toObject _).app _ x = (sheafOfRep hg.1 V).1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (StepTuple.toChainObjects_toObject hP g hg.1) (op ⦋0⦌)) _).trans
        (congrArg (g.app _) (ComposableArrows.ext₀ rfl))
  exact ⟨(valueSheaves hv hp hq).app _ x, rfl, h,
    areNaturallyEquivalentOver_valueSheaves hp hq hv hP h hx⟩

end Value

variable (hW : leftFibrations (lift (pullback.fst _ (toAnimated k) ≫ spectralSpace.toOperation X W)
    (pullback.snd (spectralSpace.toAlgebras X W) _)))
  (hO : LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
    (pullback.fst _ (toAnimated k) ≫ spectralSpace.toOperation X W)
    (pullback.snd (spectralSpace.toAlgebras X W) _))
  [Quasicategory
    (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))]
  (ht : HasTuples (indexFunctor
    (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))))

/-- **The sheaf over one label of a representation** is its sheaf on `W`, at this label. -/
theorem exists_spectralFunctor_obj (V : FDComod.{u, u} k H) :
    ∃ O : (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) _⦋0⦌,
      (spectralFunctor X hp hpart hq hg hW hO ht).toFunctor.obj V =
          Truncated.HomotopyCategory.mk O ∧
      ∃ h : O.1 = wholeVertex 0, AreNaturallyEquivalentOver (moduleFamilyProj k)
        (eqToHom (congrArg (partPoints _) h.symm) ≫ O.2.1)
        (classEvaluation X W 0 ≫ Prestack.sectionMap _
          ((Prestack.underlyingPullback
            (ObjectProperty.homMk (LanglandsTheory.powerEval W 1 0))).app _
              (sheafOfRep hg.1 V))) := by
  obtain ⟨O, h, h', e⟩ := exists_valueFunctor_obj hp hpart hq hg (oneClassValue_proj X W)
    (fun h => mem_chainsInto_of_oneLabel h) hW hO ht V
  refine ⟨O, h, h', (congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) _) ?_).mpr e⟩
  rw [sectionMap_pullback, ← Category.assoc, classEvaluation_powerEval, Category.assoc]

/-- The sheaf of a representation is given at the label by the representation, if its sheaf on `W`
is that of the representation. -/
theorem exists_isGivenAtLabels {H : Type u} [CommRing H] [HopfAlgebra k H]
    {g : nerve (ComoduleTuple k H) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}
    (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W) g)
    {η : classifyingPoints k H ⟶ W.obj} (V : FDComod.{u, u} k H)
    (hE : IsRepresentationSheaf (powerClassifyingMap η 1) (PowerRepresentation.ofComodule V)
      ((Prestack.underlyingPullback (ObjectProperty.homMk (LanglandsTheory.powerEval W 1 0))).app _
        (sheafOfRep hg.1 V))) :
    ∃ O : (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) _⦋0⦌,
      (spectralFunctor X hp hpart hq hg hW hO ht).toFunctor.obj V =
          Truncated.HomotopyCategory.mk O ∧
        IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O := by
  obtain ⟨O, h, h', e⟩ := exists_spectralFunctor_obj X hp hpart hq hg hW hO ht V
  exact ⟨O, h, h', _, hE, e⟩

end SatakeTheory
