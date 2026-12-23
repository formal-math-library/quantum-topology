import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.Values

/-!
# Tuples of sheaves over a colour in one position

Over the constant chains at a colour in one position the tuples of sheaves pulled back from one
space are the sheaves on this space, restricted to the points over the colour.

## Main results

* `SatakeTheory.areNaturallyEquivalent_leafSelf`: restriction to the positions under the output is the
  identity.
* `SatakeTheory.wholeTuples_evaluatedFamily`: the tuples over the constant chains.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- A degenerate edge as a map out of an interval. -/
theorem snd_edgeId {C : SSet.{u}} (K : SSet.{u}) (x : C _⦋0⦌) :
    snd K Δ[1] ≫ SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
  ext m p
  exact ((Functor.map_comp_apply C _ _ x).symm).trans (congrArg (fun t => C.map t x)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

section Leaf

variable {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}} (hq : IsCoCartesianFibration q) (n : ℕ)

variable (q) in
/-- Objects over the set with one point, at the only part of the one-colour tuple. -/
def atOnlyPart : (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶ middleObjects q :=
  pullback.lift (SSet.const ((nerveMap (partToPositions (wholeVertex n))).app _ (onlyPart n)))
    (fibre q _).ι (by
      rw [SSet.const_comp, fibre_ι_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- The homotopy from an object to its restriction to the positions under the output. -/
def leafHomotopy : (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⊗ Δ[1] ⟶ Q :=
  atOnlyPart q n ▷ Δ[1] ≫ (exists_leafTransport hq).choose

/-- The homotopy is the restriction. -/
theorem isCoCartesianTransformation_leafHomotopy :
    IsCoCartesianTransformation q (Edge.id (NFin.pt.{u + 1} 1)).edge (leafHomotopy hq n) := by
  obtain ⟨hH, -, hc, -⟩ := (exists_leafTransport hq).choose_spec
  refine ⟨?_, fun k => ?_⟩
  · have h : leafHomotopy hq n ≫ q = snd _ _ ≫ lift (SSet.const ((nerveMap (partToPositions
        (wholeVertex n))).app _ (onlyPart n))) (𝟙 Δ[1]) ≫ keepNerve := by
      rw [leafHomotopy, Category.assoc, hH, ← comp_whiskerRight_assoc, atOnlyPart,
        pullback.lift_fst, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
      refine congrArg (· ≫ keepNerve) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [whiskerRight_fst, lift_fst, SSet.comp_const]
      · rw [whiskerRight_snd, lift_snd]
    rw [h]
    refine congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [Equiv.apply_symm_apply]
    exact keepNerve_onlyPart n
  · rw [leafHomotopy, lift_whiskerRight_assoc, SSet.const_comp]
    exact hc _

/-- The end of the homotopy. -/
theorem ι₁_leafHomotopy : ι₁ ≫ leafHomotopy hq n = atOnlyPart q n ≫ leafRestriction hq := by
  rw [leafHomotopy, ι₁_comp_assoc, leafRestriction]

/-- The restriction is an object over the set with one point. -/
theorem atOnlyPart_leafRestriction :
    (atOnlyPart q n ≫ leafRestriction hq) ≫ q = SSet.const (NFin.pt.{u + 1} 1) := by
  rw [← ι₁_leafHomotopy, Category.assoc, (isCoCartesianTransformation_leafHomotopy hq n).1]
  exact (congrArg (ι₁ ≫ ·) (snd_edgeId _ _)).trans (SSet.comp_const _ _)

/-- The restriction of an object over the set with one point to the positions under the output. -/
def leafSelf : (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶ fibre q (NFin.pt.{u + 1} 1) :=
  Subcomplex.lift (atOnlyPart q n ≫ leafRestriction hq)
    (range_le_fibre _ _ _ (atOnlyPart_leafRestriction hq n))

/-- The restriction among the tuples. -/
theorem leafSelf_ι : leafSelf hq n ≫ (fibre q _).ι = atOnlyPart q n ≫ leafRestriction hq :=
  Subcomplex.lift_ι _ _

/-- **This restriction is the identity** up to equivalence. -/
theorem areNaturallyEquivalent_leafSelf : AreNaturallyEquivalent (𝟙 _) (leafSelf hq n) := by
  refine hq.areNaturallyEquivalent_transport (Edge.id _) (h := fst _ _ ≫ (fibre q _).ι)
    ⟨?_, fun k => ?_⟩ (isCoCartesianTransformation_leafHomotopy hq n) ?_ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) (fibre_ι_comp _ _)).trans
      ((SSet.comp_const _ _).trans (snd_edgeId _ _).symm))
  · rw [lift_fst_assoc]
    exact (congrArg (IsCoCartesianEdge q) ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg ((fibre q _).ι.app _) (const_app_one (A := Δ[1]) k
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)))))).mpr (isCoCartesianEdge_σ hq.1 k.1)
  · rw [ι₀_fst_assoc, leafHomotopy, ι₀_comp_assoc, (exists_leafTransport hq).choose_spec.2.1,
      atOnlyPart, pullback.lift_snd]
  · exact (ι₁_fst_assoc _ _).trans (Category.id_comp _).symm
  · exact (ι₁_leafHomotopy hq n).trans (Subcomplex.lift_ι _ _).symm

end Leaf

section Family

/-- The positions of the parts of a constant chain. -/
theorem nerveMap_partToPositions_constant (n m : ℕ) :
    nerveMap (partToPositions (π := FactorisationOperad.toFinPtd.{u + 1})
        (constantChain (wholeVertex.{u} n) m)) =
      SSet.const ((nerveMap (partToPositions (wholeVertex n))).app _ (onlyPart n)) := by
  have h : nerveMap (SubOperation.restrict (π := FactorisationOperad.toFinPtd.{u + 1})
      (wholeVertex.{u} n) (OrderHom.const (Fin (m + 1)) (0 : Fin 1))) =
        SSet.const (onlyPart n) := by
    ext d x
    exact Subsingleton.elim _ _
  exact (congrArg (· ≫ nerveMap (partToPositions (wholeVertex n))) h).trans (SSet.const_comp _ _)

/-- The objects over the parts of a constant chain. -/
theorem partObjects_constant {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}} (n m : ℕ)
    (y : Δ[m] ⟶ (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}))
    (hy : (y ≫ (fibre q _).ι) ≫ q = SSet.yonedaEquiv.symm
      ((nerveMap FactorisationOperad.toFinPtd).app (op ⦋m⦌) (constantChain (wholeVertex n) m))) :
    partObjects (constantChain (wholeVertex n) m) (y ≫ (fibre q _).ι) hy =
      SubOperation.levelMap _ ≫ y ≫ atOnlyPart q n := by
  refine pullback.hom_ext ?_ ?_
  · rw [partObjects, pullback.lift_fst, nerveMap_partToPositions_constant, Category.assoc,
      Category.assoc, atOnlyPart, pullback.lift_fst, SSet.comp_const, SSet.comp_const]
  · rw [partObjects, pullback.lift_snd, Category.assoc, Category.assoc, atOnlyPart,
      pullback.lift_snd]

variable {B E W Z : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{u + 1}} {b : Z ⟶ B} {V : W.Subcomplex} (ev : (V : SSet.{u + 1}) ⟶ Z)
  (r : middleObjects (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) ⟶
    (coCartesianSections p (b ▷ NFin.{u + 1}) : SSet.{u + 1})) {n m : ℕ}

/-- **The values over a constant chain** are those of sections of the points over the colour. -/
theorem evaluatedSection_constant
    (hσ : constantChain (wholeVertex n) 0 ∈ (chainsInto ω V).obj (op ⦋0⦌))
    (hσ' : constantChain (wholeVertex n) m ∈ (chainsInto ω V).obj (op ⦋m⦌))
    {L : (fibre (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1) :
      SSet.{u + 1}) ⟶ fibre (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1)}
    (hL : L ≫ (fibre _ _).ι = atOnlyPart _ n ≫ r)
    {R : (fibre (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1) :
      SSet.{u + 1}) ⟶ vertexSections ω β p (wholeVertex n)}
    (hR : partPoints ω (constantChain (wholeVertex n) 0) ◁ R ≫ vertexFamily ω β p (wholeVertex n) =
      (partPoints.toPart hσ ≫ ev) ▷ _ ≫
        MarkedPair.sectionFamily p (b ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
    (y : Δ[m] ⟶ (fibre (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1) :
      SSet.{u + 1}))
    (hy : (y ≫ (fibre _ _).ι) ≫ coCartesianSectionsProj p (b ▷ NFin.{u + 1}) =
      SSet.yonedaEquiv.symm ((nerveMap FactorisationOperad.toFinPtd).app (op ⦋m⦌)
        (constantChain (wholeVertex n) m))) :
    evaluatedSection ev r hσ' (y ≫ (fibre _ _).ι) hy =
      toLevel ω (wholeVertex n) m ≫ _ ◁ (y ≫ L ≫ R) ≫ vertexFamily ω β p (wholeVertex n) := by
  have hs : MarkedPair.sectionFamily p (b ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      Z ◁ (fibre _ _).ι ≫ familiesMap p (b ▷ NFin.{u + 1}) :=
    MonoidalClosed.uncurry_natural_left _ _
  have e : partPoints ω (constantChain (wholeVertex n) 0) ◁ (y ≫ L ≫ R) ≫
      vertexFamily ω β p (wholeVertex n) = (partPoints.toPart hσ ≫ ev) ▷ _ ≫
        Z ◁ (y ≫ atOnlyPart _ n ≫ r) ≫ familiesMap p (b ▷ NFin.{u + 1}) := by
    rw [← Category.assoc y L R, whiskerLeft_comp_assoc, hR, whisker_exchange_assoc, hs,
      ← whiskerLeft_comp_assoc, Category.assoc, hL]
  rw [e, evaluatedSection, partObjects_constant, lift_whiskerRight_assoc, lift_whiskerLeft_assoc]
  refine congrArg (· ≫ familiesMap p (b ▷ NFin.{u + 1})) (congrArg₂ lift ?_ ?_)
  · exact (congrArg (· ≫ ev) (partPoints.restrict_toPart hσ
      (OrderHom.const (Fin (m + 1)) (0 : Fin 1)) hσ')).symm.trans (Category.assoc _ _ _)
  · simp only [Category.assoc]

variable (ω V) in
/-- The objects over the set with one point, as tuples over the constant chains at a colour in one
position. -/
def wholeTuples {Q : SSet.{u + 1}} (q : Q ⟶ NFin.{u + 1})
    (hσ : wholeVertex n ∈ (chainsInto ω V).obj (op ⦋0⦌)) :
    (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶ chainObjects ω V q :=
  pullback.lift (SSet.const ⟨wholeVertex n, hσ⟩) (fibre q _).ι ((SSet.const_comp _ _).trans
    ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (fibre_ι_comp _ _).symm))

/-- The chain of a tuple over a constant chain. -/
theorem wholeTuples_toChain {Q : SSet.{u + 1}} (q : Q ⟶ NFin.{u + 1})
    (hσ : wholeVertex n ∈ (chainsInto ω V).obj (op ⦋0⦌)) :
    wholeTuples ω V q hσ ≫ chainObjects.toChain q =
      SSet.const (⟨wholeVertex n, hσ⟩ : (chainsInto ω V : SSet.{u + 1}) _⦋0⦌) :=
  pullback.lift_fst _ _ _

/-- The object of a tuple over a constant chain. -/
theorem wholeTuples_toObject {Q : SSet.{u + 1}} (q : Q ⟶ NFin.{u + 1})
    (hσ : wholeVertex n ∈ (chainsInto ω V).obj (op ⦋0⦌)) :
    wholeTuples ω V q hσ ≫ chainObjects.toObject q = (fibre q _).ι :=
  pullback.lift_snd _ _ _

variable [Quasicategory (B ⊗ NFin.{u + 1})] (hp : IsCoCartesianFibration p)
  (hev : ev ≫ b = V.ι ≫ β)
  (hr : r ≫ coCartesianSectionsProj p (b ▷ NFin.{u + 1}) = pullback.fst _ _ ≫ leafNerve)
  (hrc : ∀ e, IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{u + 1}))
    ((pullback.snd middleNerve.{u + 1} (coCartesianSectionsProj p (b ▷ NFin.{u + 1}))).app _ e) →
      IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) (r.app _ e))

/-- **The family over the constant chains**. -/
theorem wholeTuples_evaluatedFamily
    (hσ : wholeVertex n ∈ (chainsInto ω V).obj (op ⦋0⦌))
    {L : (fibre (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1) :
      SSet.{u + 1}) ⟶ fibre (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1)}
    (hL : L ≫ (fibre _ _).ι = atOnlyPart _ n ≫ r)
    {R : (fibre (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1) :
      SSet.{u + 1}) ⟶ vertexSections ω β p (wholeVertex n)}
    (hR : partPoints ω (constantChain (wholeVertex n) 0) ◁ R ≫ vertexFamily ω β p (wholeVertex n) =
      (partPoints.toPart hσ ≫ ev) ▷ _ ≫
        MarkedPair.sectionFamily p (b ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) :
    wholeTuples ω V _ hσ ≫ evaluatedFamily ev r hp hev hr hrc =
      L ≫ R ≫ toFamily ω β p (wholeVertex n) := by
  ext d x
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (wholeTuples_toChain
    (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) hσ) d) x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (wholeTuples_toObject
    (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) hσ) d) x
  refine CorrespondenceSimplex.ext ω β p (congrArg Subtype.val h₁) ?_
  have h₃ : SSet.yonedaEquiv.symm ((chainObjects.toObject _).app d
      ((wholeTuples ω V _ hσ).app d x)) = SSet.yonedaEquiv.symm x ≫ (fibre _ _).ι :=
    (congrArg SSet.yonedaEquiv.symm h₂).trans (SSet.yonedaEquiv_symm_comp _ _).symm
  have hy := (congrArg (· ≫ coCartesianSectionsProj p (b ▷ NFin.{u + 1})) h₃).symm.trans
    ((chainObjects.yonedaEquiv_symm_comp _).trans (congrArg (fun σ => SSet.yonedaEquiv.symm
      ((nerveMap FactorisationOperad.toFinPtd).app d σ)) (congrArg Subtype.val h₁)))
  refine (evaluatedSection_congr (ω := ω) ev r (congrArg Subtype.val h₁) h₃ _
    ((chainsInto ω V).map (SimplexCategory.const d.unop ⦋0⦌ 0).op hσ)
    (chainObjects.yonedaEquiv_symm_comp _) hy).trans (congrArg (eqToHom _ ≫ ·) ?_)
  exact (evaluatedSection_constant ev r hσ _ hL hR (SSet.yonedaEquiv.symm x) hy).trans
    (congrArg (fun z => toLevel ω (wholeVertex n) d.unop.len ≫ _ ◁ z ≫
      vertexFamily ω β p (wholeVertex n)) (SSet.yonedaEquiv_symm_comp x (L ≫ R)))

end Family

end SatakeTheory
