import Canon.Lemmas.LanglandsTheory.Family.UniversalEdge

/-!
# Sections over an operator with given arrows

A section on the parts at the start of an operator of a family on correspondences extends to a
section over the operator with any given values at its outputs and any given arrows to them from
the values at the start.

## Main results

* `SatakeTheory.exists_section_valueEdge`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ : ComposableArrows O 1}

variable (ω) in
/-- The space of a part of level `0`, among the points at the start. -/
def inStart (x : SubOperation π σ) (hx : x.level = 0) :
    partSpace ω x ⟶ (startPoints ω σ : SSet.{w}) :=
  Subcomplex.lift (toPoints ω σ x) (by
    rintro d _ ⟨v, rfl⟩
    exact Or.inr fun i => (congrArg SubOperation.level (fst_toPoints_obj _ v i)).le.trans hx.le)

/-- An edge, with equal ends. -/
theorem exists_edge_eq {X : SSet.{w}} {a b a' b' : X _⦋0⦌} (e : Edge a b) (ha : a = a')
    (hb : b = b') : ∃ e' : Edge a' b', e'.edge = e.edge := by
  subst ha hb
  exact ⟨e, rfl⟩

variable [Quasicategory B] (hp : IsCoCartesianFibration p)
  {H : (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⊗ Δ[1] ⟶ partPoints ω σ}
  (hH : IsMoveLift (partsToBase ω β σ) (isMove_raiseMap (k := 1)) H)

include hp hH in
/-- **Sections with given arrows.** -/
theorem exists_section_valueEdge {G : (startPoints ω σ : SSet.{w}) ⟶ E}
    (hGp : G ≫ p = Subfunctor.ι _ ≫ partPoints.base ω β σ)
    (hGM : ∀ e, IsCoCartesianEdge p (G.app (op ⦋1⦌) e))
    {h : ∀ c : Fin (π.obj (σ.obj 1)).card, PartTransport ω β (pushHom c)}
    (hh : ∀ c, partsPoints (partEdge (pushHom c)) (h c).path (h c).path_toOperation =
      movedSpace H (x := startPart c) le_rfl)
    (ht : ∀ c, (h c).target ≫ toPoints ω σ (endPart c) =
      ι₁ ≫ movedSpace H (x := startPart c) le_rfl)
    {x : ∀ c, (sectionsOn p (partSpace.base ω β (startPart c))) _⦋0⦌}
    (hx₁ : ∀ c, pointedSetAt p _ (x c) = positionsVertex (startPart c))
    (hx : ∀ c, familyAt (x c) = inStart ω (startPart c) rfl ≫ G)
    {y : ∀ c, (sectionsOn p (partSpace.base ω β (endPart c))) _⦋0⦌}
    (hy₁ : ∀ c, pointedSetAt p _ (y c) = positionsVertex (endPart c))
    (θ : ∀ c, (HomotopyCategory.mk (x c) : PartSections ω β p (startPart c)) ⟶
      ((h c).pullFunctor p).obj (HomotopyCategory.mk (y c)))
    (hθ : ∀ c, (PartSections.index ω β p (startPart c)).IsHomLift
      ((SubOperation.toFinPtd σ).map (pushHom c)) (θ c)) :
    ∃ (s : partPoints ω σ ⟶ E) (hs : IsCorrespondenceSection ω β p σ s),
      (∀ (d : SimplexCategoryᵒᵖ) (z : (startPoints ω σ : SSet.{w}).obj d),
        s.app d z.1 = G.app d z) ∧
      ∀ c, SSet.yonedaEquiv (partValue (startPart c) hs) = x c ∧
        SSet.yonedaEquiv (partValue (endPart c) hs) = y c ∧
        ∃ e : Edge (x c) (((h c).restrict p).app _ (y c)),
          ((h c).valueEdge hs).edge = e.edge ∧ HomotopyCategory.homMk e.toTruncated = θ c := by
  by_contra hgoal
  obtain ⟨F, hFp, hFe, hFv⟩ := exists_endValues y hy₁
  choose b T hb using fun c =>
    exists_outputEdges hp hH c (h c) (ht c) (hy₁ c) (θ c) (hθ c)
  have hTn (c) : (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _
      (T c).edge = SSet.yonedaEquiv (partsPositions (partEdge (pushHom c))) := by
    obtain ⟨-, -, -, -, h, -⟩ := hb c
    exact h
  -- the section
  have hT₁ : ∀ c, ι₁ ≫ edgeFamily (T c).edge = (h c).target ≫ familyAt (y c) := fun c => by
    refine (lift_const_edgeFamily _ 1).trans ?_
    rw [yonedaEquiv_symm_app_one, (T c).tgt_eq, familyAt_sectionsPullback]
  have hT₀ : ∀ c, ι₀ ≫ edgeFamily (T c).edge = familyAt (x c) := fun c => by
    refine (lift_const_edgeFamily _ 0).trans ?_
    rw [yonedaEquiv_symm_app_zero, (T c).src_eq]
  obtain ⟨l, hl, hlT, hlZ, hl₁, hlE⟩ := exists_raisedValues hH hp.1 F hFp hFe
    (fun c => edgeFamily (T c).edge)
    (fun c => by
      rw [← hh c, partsPoints_base _ _ (h c).path_toOperation _ (h c).path_base, edgeFamily,
        Category.assoc, familiesMap_comp, ← whiskerLeft_comp_assoc]
      refine congrArg (fun k => _ ◁ k ≫ _) ?_
      rw [SSet.yonedaEquiv_symm_comp, hTn, Equiv.symm_apply_apply])
    fun c d v hm => by
      dsimp only
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hT₁ c) d) v
      rw [e₁]
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (ht c) d) v
      exact (hFv c d ((h c).target.app d v) (e ▸ hm)).symm.trans
        (congrArg (F.app d) (Subtype.ext e))
  have hl₁e : ∀ z, IsCoCartesianEdge p
      ((lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ l).app (op ⦋1⦌) z) :=
    fun z => (congrArg (IsCoCartesianEdge p) (hl₁ _ z _ fun _ => rfl)).mpr (hFe _)
  obtain ⟨s, hs, hsG, hsl⟩ := exists_section_of_raisedValues hH hp.1 G hGp hGM l hl
    (fun c d v hm => by
      refine (hlT c d v _).trans ?_
      have e₀ := ConcreteCategory.congr_hom (NatTrans.congr_app (hT₀ c) d) v
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hx c) d) v
      exact Eq.trans e₀ e₁)
    hl₁e hlE
  refine hgoal ⟨s, hs, fun d z => hsG d z.1 z.2, fun c => ?_⟩
  have hval : SSet.yonedaEquiv (partValue (startPart c) hs) = x c := by
    refine familyAt_ext ((pointedSetAt_partValue hs _).trans (hx₁ c).symm)
      ((familyAt_partValue hs _).trans (Eq.trans ?_ (hx c).symm))
    ext d v
    exact hsG d _ ((inStart ω (startPart c) rfl).app d v).2
  have hend : SSet.yonedaEquiv (partValue (endPart c) hs) = y c := by
    refine familyAt_ext ((pointedSetAt_partValue hs _).trans (hy₁ c).symm)
      ((familyAt_partValue hs _).trans ?_)
    ext d v
    let z := (toEndingPoints ω (x := endPart (π := π) (σ := σ) c) le_rfl ≫
      toHighPoints β).app d v
    have hm : z.1 ∈ ((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)).obj d :=
      fun i => ⟨c, (fst_toPoints_obj _ v i).symm⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hsl d) z).trans ?_
    let t₀ := (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
      (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⟶ Δ[1]).app d z
    have hz : H.app d (z, t₀) = z.1 := hH.app_zero (z, t₀) fun _ => rfl
    refine (hlZ d z t₀ hm (hz.symm ▸ hm)).trans ?_
    exact (congrArg (F.app d) (Subtype.ext hz)).trans (hFv c d v hm)
  obtain ⟨J, K, hT, hKi, -, hJn, hKn, ⟨γ, hγ, hJ⟩, L, hL, hK⟩ := hb c
  obtain ⟨left, hleft⟩ : ∃ left : Edge (x c) (((h c).restrict p).app _ (y c)),
      left.edge = ((h c).valueEdge hs).edge :=
    exists_edge_eq ((h c).valueEdge hs) hval (congrArg _ hend)
  have hsq := homMk_comp_eq_of_raisedValues hH hs c l hl hsl hl₁e (T c) J left K (hTn c)
    hJn ((congrArg _ hleft).trans (proj_valueEdge hs _)) hKn (by
      ext d z
      exact (hlT c d z.1 z.2).symm)
    (by
      rw [hJ]
      ext d z
      refine Eq.trans ?_ (hl₁ d ((movedHigh hH c).app d z) _ fun _ => rfl).symm
      refine (hFv c d (γ.app d z) fun i => ⟨c, (fst_toPoints_obj _ _ i).symm⟩).symm.trans
        (congrArg (F.app d) (Subtype.ext ?_))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hγ d) z)
    ((congrArg edgeFamily hleft).trans
      ((edgeFamily_valueEdge hs _).trans (congrArg (· ≫ s) (hh c))))
    (by
      rw [hK]
      ext d z
      let v : (partSpace ω (startPart c)).obj d := z.1
      let u := (h c).target.app d v
      let w₁ := (ι₁ ≫ movedHigh hH c).app d v
      have e₀ := ConcreteCategory.congr_hom (NatTrans.congr_app (ht c) d) v
      have e₁ : w₁.1 = (toPoints ω σ (endPart c)).app d u := e₀.symm
      have e₂ : (toPoints ω σ (endPart c)).app d (L.app d (u, z.2)) = H.app d (w₁, z.2) :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hL d)
          ((u, z.2) : (partSpace ω (endPart c) ⊗ Δ[1]).obj d)).trans
          (congrArg (fun a => H.app d (a, z.2)) (Subtype.ext e₁.symm))
      have hm₁ : w₁.1 ∈ ((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)).obj d :=
        e₁ ▸ fun i => ⟨c, (fst_toPoints_obj _ u i).symm⟩
      have hm₂ : H.app d (w₁, z.2) ∈
          ((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)).obj d :=
        e₂ ▸ fun i => ⟨c, (fst_toPoints_obj _ _ i).symm⟩
      refine Eq.trans ?_ (hlZ d w₁ z.2 hm₁ hm₂).symm
      exact (hFv c d (L.app d (u, z.2)) (e₂ ▸ hm₂)).symm.trans
        (congrArg (F.app d) (Subtype.ext e₂)))
  exact ⟨hval, hend, left, hleft.symm,
    (cancel_mono (HomotopyCategory.homMk K.toTruncated)).1 (hsq.trans hT)⟩

end SatakeTheory

end
