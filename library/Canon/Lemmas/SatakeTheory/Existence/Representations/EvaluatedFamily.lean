import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.InfinityCat.FamilyTensor.Evaluation
import Canon.Lemmas.InfinityCat.MarkedFamiliesLocal
import Canon.Lemmas.SatakeTheory.Existence.Representations.LeafTransport

/-!
# Sheaves pulled back from one space

Let the points over the operations, or those in a part of their space, map to a space over the base.
A tuple of sheaves on this space then gives a tuple of sheaves on the points: at a point over a part
of a chain of operators the value is that of the tuple at its level, restricted to the positions
under the output.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 3.

## Main definitions and results

* `SatakeTheory.chainsInto`: the chains of operators all of whose points lie in the part.
* `SatakeTheory.evaluatedFamily`: the family.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsTheory.FamilyTransform

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ}

/-- The positions of a part of a chain of operators. -/
def partToPositions (σ : ComposableArrows O n) : SubOperation π σ ⥤ PositionPart.{w} where
  obj x := ⟨π.obj (σ.obj x.first), π.obj (σ.obj x.level), π.obj (σ.obj x.last),
    π.map (σ.map (homOfLE x.first_le)), π.map (σ.map (homOfLE x.le_last)), x.root⟩
  map {x y} f := ⟨π.map (σ.map (homOfLE f.first_le)), π.map (σ.map (homOfLE f.level_le)),
    π.map (σ.map (homOfLE f.last_le)), by
      rw [← π.map_comp, ← π.map_comp, SubOperation.map_map, SubOperation.map_map], by
      rw [← π.map_comp, ← π.map_comp, SubOperation.map_map, SubOperation.map_map], f.map_root⟩
  map_id x := UniversalPart.Hom.ext ((congrArg π.map (σ.map_id _)).trans (π.map_id _))
    ((congrArg π.map (σ.map_id _)).trans (π.map_id _))
    ((congrArg π.map (σ.map_id _)).trans (π.map_id _))
  map_comp f g := UniversalPart.Hom.ext
    ((congrArg π.map (SubOperation.map_map _ _).symm).trans (π.map_comp _ _))
    ((congrArg π.map (SubOperation.map_map _ _).symm).trans (π.map_comp _ _))
    ((congrArg π.map (SubOperation.map_map _ _).symm).trans (π.map_comp _ _))

section PartObjects

variable {Q : SSet.{w}} {q : Q ⟶ NFin.{w}}

/-- The objects over the positions of the parts of a chain that an object over the chain gives. -/
def partObjects (σ : ComposableArrows O n) (y : Δ[n] ⟶ Q)
    (hy : y ≫ q = SSet.yonedaEquiv.symm ((nerveMap π).app (op ⦋n⦌) σ)) :
    nerve (SubOperation π σ) ⟶ middleObjects q :=
  pullback.lift (nerveMap (partToPositions σ)) (SubOperation.levelMap σ ≫ y) (by
    rw [Category.assoc, hy]
    rfl)

/-- The objects of a restricted chain are those of the chain at its parts. -/
theorem restrict_partObjects (σ : ComposableArrows O n) (y : Δ[n] ⟶ Q)
    (hy : y ≫ q = SSet.yonedaEquiv.symm ((nerveMap π).app (op ⦋n⦌) σ)) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (SubOperation.restrict σ θ.toOrderHom) ≫ partObjects σ y hy =
      partObjects (σ.whiskerLeft θ.toOrderHom.monotone.functor) (SSet.stdSimplex.map θ ≫ y) (by
        rw [Category.assoc, hy]
        exact SSet.yonedaEquiv_symm_naturality_left θ _) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, partObjects, pullback.lift_fst, partObjects, pullback.lift_fst]
    rfl
  · rw [Category.assoc, partObjects, pullback.lift_snd, partObjects, pullback.lift_snd]
    rfl

end PartObjects

section Chains

variable {W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (V : W.Subcomplex)

/-- The points over the parts of a restricted chain are points over the parts of the chain. -/
theorem range_snd_restrict_le (σ : ComposableArrows O n) (θ : Fin (m + 1) →o Fin (n + 1)) :
    Subcomplex.range (pullback.snd
        (nerveMap (SubOperation.toOperation (σ.whiskerLeft θ.monotone.functor))) ω) ≤
      Subcomplex.range (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω) := by
  rintro d _ ⟨x, rfl⟩
  exact ⟨(partPoints.restrict ω σ θ).app d x, ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_snd _ _ _ : partPoints.restrict ω σ θ ≫ pullback.snd _ _ = _) d) x⟩

/-- The chains of operators all of whose points lie in a part of the space. -/
def chainsInto : (nerve O).Subcomplex where
  obj d := Set.ofPred fun σ : ComposableArrows O d.unop.len =>
    Subcomplex.range (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω) ≤ V
  map θ σ hσ := (range_snd_restrict_le ω σ θ.unop.toOrderHom).trans hσ

variable {ω V} in
/-- The points over the parts of such a chain. -/
def partPoints.toPart {σ : ComposableArrows O n} (hσ : σ ∈ (chainsInto ω V).obj (op ⦋n⦌)) :
    partPoints ω σ ⟶ V :=
  Subcomplex.lift (pullback.snd _ _) hσ

variable {ω V} in
@[reassoc]
theorem partPoints.toPart_ι {σ : ComposableArrows O n} (hσ : σ ∈ (chainsInto ω V).obj (op ⦋n⦌)) :
    partPoints.toPart hσ ≫ V.ι = pullback.snd _ _ :=
  Subcomplex.lift_ι _ _

variable {ω V} in
theorem partPoints.restrict_toPart {σ : ComposableArrows O n}
    (hσ : σ ∈ (chainsInto ω V).obj (op ⦋n⦌)) (θ : Fin (m + 1) →o Fin (n + 1))
    (hσ' : σ.whiskerLeft θ.monotone.functor ∈ (chainsInto ω V).obj (op ⦋m⦌)) :
    partPoints.restrict ω σ θ ≫ partPoints.toPart hσ = partPoints.toPart hσ' := by
  rw [← cancel_mono V.ι, Category.assoc, partPoints.toPart_ι, partPoints.toPart_ι]
  exact pullback.lift_snd _ _ _

end Chains

variable {B E W Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {b : Z ⟶ B} {V : W.Subcomplex} (ev : (V : SSet.{w}) ⟶ Z)
  (r : middleObjects (coCartesianSectionsProj p (b ▷ NFin.{w})) ⟶
    (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}))

/-- The values of a tuple of sheaves over a chain at the points over its parts. -/
def evaluatedSection {σ : ComposableArrows O n} (hσ : σ ∈ (chainsInto ω V).obj (op ⦋n⦌))
    (y : Δ[n] ⟶ (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}))
    (hy : y ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap π).app (op ⦋n⦌) σ)) : partPoints ω σ ⟶ E :=
  lift (partPoints.toPart hσ ≫ ev) (pullback.fst _ _ ≫ partObjects σ y hy ≫ r) ≫
    familiesMap p (b ▷ NFin.{w})

/-- The values for a restricted chain are those for the chain at its parts. -/
theorem restrict_evaluatedSection {σ : ComposableArrows O n}
    (hσ : σ ∈ (chainsInto ω V).obj (op ⦋n⦌))
    (y : Δ[n] ⟶ (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}))
    (hy : y ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap π).app (op ⦋n⦌) σ)) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    partPoints.restrict ω σ θ.toOrderHom ≫ evaluatedSection ev r hσ y hy =
      evaluatedSection ev r ((chainsInto ω V).map θ.op hσ) (SSet.stdSimplex.map θ ≫ y) (by
          rw [Category.assoc, hy]
          exact SSet.yonedaEquiv_symm_naturality_left θ _) := by
  refine (comp_lift_assoc _ _ _ _).trans
    (congrArg (· ≫ familiesMap p _) (congrArg₂ lift ?_ ?_))
  · exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ev) (partPoints.restrict_toPart hσ θ.toOrderHom _))
  · refine Eq.trans ?_ (congrArg (pullback.fst _ _ ≫ · ≫ r) (restrict_partObjects σ y hy θ))
    rw [partPoints.restrict, pullback.lift_fst_assoc, Category.assoc, Category.assoc]

/-- The values depend only on the chain and the tuple of sheaves. -/
theorem evaluatedSection_congr {σ σ' : ComposableArrows O n} (h : σ = σ')
    {y y' : Δ[n] ⟶ (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w})} (h' : y = y')
    (hσ : σ ∈ (chainsInto ω V).obj (op ⦋n⦌)) (hσ' : σ' ∈ (chainsInto ω V).obj (op ⦋n⦌))
    (hy : y ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap π).app (op ⦋n⦌) σ))
    (hy' : y' ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap π).app (op ⦋n⦌) σ')) :
    evaluatedSection ev r hσ y hy = eqToHom (by rw [h]) ≫ evaluatedSection ev r hσ' y' hy' := by
  subst h h'
  exact (Category.id_comp _).symm

/-- A family of coCartesian sections is coCartesian at every edge with a coCartesian edge of
sections. -/
theorem isCoCartesianEdge_familiesMap_of_isCoCartesianEdge [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (z : Z _⦋1⦌)
    {e : (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}) _⦋1⦌}
    (he : IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w})) e) :
    IsCoCartesianEdge p ((familiesMap p (b ▷ NFin.{w})).app _ (z, e)) := by
  let F : Z ⊗ (Δ[1] : SSet.{w}) ⟶ E :=
    Z ◁ SSet.yonedaEquiv.symm e ≫ familiesMap p (b ▷ NFin.{w})
  have hF : ∀ (z : Z _⦋1⦌) (t : (Δ[1] : SSet.{w}) _⦋0⦌),
      IsCoCartesianEdge p (F.app _ (z, (Δ[1] : SSet.{w}).σ 0 t)) := fun z t => by
    have h := isCoCartesianEdge_familiesMap z ((SSet.yonedaEquiv.symm e).app _ t)
    rwa [← σ_naturality_apply] at h
  have hF' : ∀ z : Z _⦋1⦌, F.app _ (z, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w}))) =
      (familiesMap p (b ▷ NFin.{w})).app _ (z, e) := fun z =>
    congrArg (fun e => (familiesMap p (b ▷ NFin.{w})).app _ (z, e))
      (SSet.yonedaEquiv.apply_symm_apply e)
  rw [← hF']
  refine isCoCartesianEdge_app_pair hp.1 F hF (fun z t => ?_) z _
  obtain ⟨t, rfl⟩ | rfl := interval_edge_cases t
  · exact hF _ t
  · rw [hF']
    exact (hp.isCoCartesianEdge_familiesProj_iff e).1 he z

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p) (hev : ev ≫ b = V.ι ≫ β)
  (hr : r ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) = pullback.fst _ _ ≫ leafNerve)
  (hrc : ∀ e, IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
    ((pullback.snd middleNerve.{w} (coCartesianSectionsProj p (b ▷ NFin.{w}))).app _ e) →
      IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w})) (r.app _ e))

include hp hrc in
/-- The values are coCartesian along an edge of points if the tuple of sheaves is at the levels. -/
theorem isCoCartesianEdge_evaluatedSection {σ : ComposableArrows O n}
    (hσ : σ ∈ (chainsInto ω V).obj (op ⦋n⦌))
    (y : Δ[n] ⟶ (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}))
    (hy : y ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap π).app (op ⦋n⦌) σ)) (e : (partPoints ω σ) _⦋1⦌)
    (he : IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
      ((pullback.fst _ _ ≫ SubOperation.levelMap σ ≫ y : partPoints ω σ ⟶ _).app _ e)) :
    IsCoCartesianEdge p ((evaluatedSection ev r hσ y hy).app _ e) := by
  refine isCoCartesianEdge_familiesMap_of_isCoCartesianEdge hp _ (hrc _ ?_)
  have h : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω ≫ partObjects σ y hy) ≫
      pullback.snd _ _ = pullback.fst _ _ ≫ SubOperation.levelMap σ ≫ y := by
    rw [Category.assoc, partObjects, pullback.lift_snd]
  exact (congrArg (IsCoCartesianEdge _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e)).mpr he

include hp hev hr hrc in
/-- **The values of a tuple of sheaves over a chain** are a simplex of the family. -/
theorem isCorrespondenceSection_evaluatedSection {σ : ComposableArrows O n}
    (hσ : σ ∈ (chainsInto ω V).obj (op ⦋n⦌))
    (y : Δ[n] ⟶ (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}))
    (hy : y ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap π).app (op ⦋n⦌) σ)) :
    IsCorrespondenceSection ω β p σ (evaluatedSection ev r hσ y hy) := by
  refine ⟨?_, fun e he => isCoCartesianEdge_evaluatedSection ev r hp hrc hσ y hy e ?_⟩
  · rw [evaluatedSection, Category.assoc, familiesMap_comp, lift_whiskerLeft_assoc,
      lift_whiskerRight, partPoints.base, Category.assoc, hev, partPoints.toPart_ι_assoc]
    simp only [Category.assoc, hr]
    rw [partObjects, pullback.lift_fst_assoc]
    rfl
  · let v : (Δ[n] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm
      (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e).obj 0).level
    exact (congrArg (IsCoCartesianEdge _) ((congrArg (y.app (op ⦋1⦌))
      (SubOperation.levelMap_eq_of_isLevelEdge _ he)).trans (σ_naturality_apply y 0 v))).mpr
        (isCoCartesianEdge_σ (innerFibration_familiesProj hp.1) _)

variable (ω V) in
/-- Chains of operators with all their points in the part, and a chain of objects over their
positions. -/
abbrev chainObjects {Q : SSet.{w}} (q : Q ⟶ NFin.{w}) : SSet.{w} :=
  pullback ((chainsInto ω V).ι ≫ (nerveMap π : nerve O ⟶ NFin.{w})) q

/-- The chain of operators. -/
abbrev chainObjects.toChain {Q : SSet.{w}} (q : Q ⟶ NFin.{w}) :
    chainObjects ω V q ⟶ (chainsInto ω V : SSet.{w}) :=
  pullback.fst _ _

/-- The chain of objects. -/
abbrev chainObjects.toObject {Q : SSet.{w}} (q : Q ⟶ NFin.{w}) : chainObjects ω V q ⟶ Q :=
  pullback.snd _ _

/-- The objects lie over the positions of the chain. -/
theorem chainObjects.yonedaEquiv_symm_comp {Q : SSet.{w}} {q : Q ⟶ NFin.{w}}
    {d : SimplexCategoryᵒᵖ} (x : (chainObjects ω V q).obj d) :
    SSet.yonedaEquiv.symm ((toObject q).app d x) ≫ q =
      SSet.yonedaEquiv.symm ((nerveMap π).app d ((toChain q).app d x).1) :=
  (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := (chainsInto ω V).ι ≫ (nerveMap π : nerve O ⟶ NFin.{w})) (g := q))
        d) x).symm)

/-- **Tuples of sheaves on the space over the operators** give simplices of the family. -/
def evaluatedFamily : chainObjects ω V (coCartesianSectionsProj p (b ▷ NFin.{w})) ⟶
    correspondenceFamily ω β p where
  app d := ↾fun x => ⟨((chainObjects.toChain _).app d x).1,
    evaluatedSection ev r ((chainObjects.toChain _).app d x).2 _
      (chainObjects.yonedaEquiv_symm_comp x),
    isCorrespondenceSection_evaluatedSection ev r hp hev hr hrc _ _ _⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx := NatTrans.naturality_apply (chainObjects.toChain (ω := ω) (V := V)
      (coCartesianSectionsProj p (b ▷ NFin.{w}))) θ x
    refine CorrespondenceSimplex.ext ω β p (congrArg Subtype.val hx) ?_
    have h := evaluatedSection_congr (ω := ω) ev r (congrArg Subtype.val hx)
      (y := SSet.yonedaEquiv.symm ((chainObjects.toObject _).app d'
        ((chainObjects ω V _).map θ x)))
      (y' := SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm ((chainObjects.toObject _).app d x))
      (by
        rw [NatTrans.naturality_apply]
        exact SSet.yonedaEquiv_symm_naturality_left θ.unop _)
      ((chainObjects.toChain _).app d' ((chainObjects ω V _).map θ x)).2
      ((chainsInto ω V).map θ ((chainObjects.toChain _).app d x).2)
      (chainObjects.yonedaEquiv_symm_comp _) (by
        rw [Category.assoc, chainObjects.yonedaEquiv_symm_comp]
        exact SSet.yonedaEquiv_symm_naturality_left θ.unop _)
    exact h.trans (congrArg (eqToHom _ ≫ ·) (restrict_evaluatedSection (ω := ω) ev r
      ((chainObjects.toChain _).app d x).2 _ (chainObjects.yonedaEquiv_symm_comp x) θ.unop).symm)

/-- The values lie over the chain. -/
theorem evaluatedFamily_proj : evaluatedFamily ev r hp hev hr hrc ≫
    correspondenceFamily.proj ω β p = chainObjects.toChain _ ≫ (chainsInto ω V).ι :=
  rfl

end SatakeTheory
