import Canon.Lemmas.InfinityCat.Proofs.ModulesTensorProduct
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CoordinatePush
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.KeptValues

/-!
# Counits of pullback on families of sheaves

Sheaves on a family of spaces over the operations of an operad are pulled back along a map of such
families.  When pullback is fully faithful on every space, its counit is invertible at a sheaf that
is pulled back.  Some of the sheaves of a tuple are kept by an embedding of operads; the counit is
invertible at those that are kept when these are pulled back.

## Main results

* `InfinityCat.Adjunction.isInvertibleEdge_counitArrow_of_edge`
* `MainEquivalence.isInvertibleEdge_keep_counitArrow`
* `MainEquivalence.exists_edge_keepSections`
* `MainEquivalence.exists_edge_valueAt`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.Adjunction

variable {C D : SSet.QCat.{w}} {F : C ⟶ D} {G G' : D ⟶ C}

/-- **Counits of two right adjoints**: a functor that inverts one of them inverts the other. -/
theorem isInvertibleEdge_map_counitArrow (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F G') {X : SSet.{w}} [Quasicategory X] (ψ : D.obj ⟶ X)
    {d : D.obj _⦋0⦌} (h : IsInvertibleEdge ((adj'.counitArrow d).map ψ)) :
    IsInvertibleEdge ((adj.counitArrow d).map ψ) := by
  let P := Truncated.mapHomotopyCategory ((truncation 2).map ψ)
  have h' : IsIso (P.map (adj'.homotopyCategoryAdjunction.counit.app (.mk d))) :=
    (isInvertibleEdge_iff_isIso_class _).1 h
  refine (isInvertibleEdge_iff_isIso_class _).2 ?_
  change IsIso (P.map (adj.homotopyCategoryAdjunction.counit.app (.mk d)))
  rw [← CategoryTheory.Adjunction.rightAdjointUniq_hom_app_counit adj.homotopyCategoryAdjunction
    adj'.homotopyCategoryAdjunction, P.map_comp]
  infer_instance

/-- **The counit at a value** of a fully faithful left adjoint is invertible. -/
theorem isInvertibleEdge_counitArrow_of_edge (adj : InfinityCat.Adjunction F G)
    (hF : (HoCat.functor F).Full ∧ (HoCat.functor F).Faithful) {c : C.obj _⦋0⦌} {d : D.obj _⦋0⦌}
    (e : Edge (F.hom.app _ c) d) (he : IsInvertibleEdge e) :
    IsInvertibleEdge (adj.counitArrow d) := by
  have := D.property
  obtain ⟨_, _⟩ := hF
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  refine (isInvertibleEdge_iff_isIso_class _).2 ?_
  exact CategoryTheory.Adjunction.isIso_counit_app_of_iso adj.homotopyCategoryAdjunction
    (asIso (HomotopyCategory.homMk e.toTruncated)).symm (Y := HomotopyCategory.mk c)

end InfinityCat.Adjunction

open InfinityCat LanglandsTheory LanglandsTheory.Sections LanglandsSpectral SatakeTheory Limits

namespace MainEquivalence

/-- **An object of a fibre equivalent to a value** is equivalent in the fibre to a value. -/
theorem exists_edge_fibreMap {S : Type w} [Category.{0} S] {C D : SSet.{w}} {q : C ⟶ nerve S}
    {q' : D ⟶ nerve S} (hq : IsCoCartesianFibration q) [InnerFibration q'] {F : C ⟶ D}
    (h : F ≫ q' = q) {t : (nerve S) _⦋0⦌} {y : (fibre q' t : SSet.{w}) _⦋0⦌} {c : C _⦋0⦌}
    (e : Edge (F.app _ c) y.1) (he : IsInvertibleEdge e) :
    ∃ (x : (fibre q t : SSet.{w}) _⦋0⦌) (v : Edge ((fibreMap F h t).app _ x) y),
      IsInvertibleEdge v := by
  have hc : q.app _ c = q'.app _ (F.app _ c) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) c).symm
  obtain ⟨-, -, -, hlift⟩ := isIsofibration_of_isCoCartesianFibration hq
  obtain ⟨I⟩ := (he.map q').nonempty_invStruct
  obtain ⟨c', d, hd, hde⟩ := hlift c t
    ((e.map q').ofEq hc.symm ((vertex_mem_fibre_iff _ _ _).1 y.2)) ⟨I.ofEq rfl⟩
  have := hq.1
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration q'
  have hc' : q.app _ c' = t := (d.map q).tgt_eq.symm.trans
    ((congrArg ((nerve S).δ 0) hde).trans (Edge.tgt_eq _))
  have hd' : IsInvertibleEdge d := (isInvertibleEdge_iff_edge _).2 ⟨hd.some.ofEq rfl⟩
  exact ⟨⟨c', (vertex_mem_fibre_iff _ _ _).2 hc'⟩,
    exists_isInvertibleEdge_fibre_of_isCoCartesianEdge (p := q') inferInstance (d.map F)
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance _
        ((isInvertibleEdge_iff_edge _).1 (hd'.map F))) e
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance _ ((isInvertibleEdge_iff_edge _).1 he))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) d.edge).trans hde)⟩

/-- **Values along a commuting square**: an object with the image of a value goes to one with the
image of a value. -/
theorem exists_edge_of_comp_eq {P Q S T X : SSet.{w}} {F : P ⟶ X} {G : Q ⟶ X} {ψ : X ⟶ T}
    {a : P ⟶ S} {f : S ⟶ T} {b : Q ⟶ T} (h₁ : F ≫ ψ = a ≫ f) (h₂ : G ≫ ψ = b) {x : P _⦋0⦌}
    {y : Q _⦋0⦌} (e : Edge (F.app _ x) (G.app _ y)) (he : IsInvertibleEdge e) :
    ∃ (s : S _⦋0⦌) (d : Edge (f.app _ s) (b.app _ y)), IsInvertibleEdge d :=
  ⟨a.app _ x, (e.map ψ).ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) y),
      isInvertibleEdge_of_edge_eq (f := e.map ψ) rfl (he.map ψ)⟩

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W M U V : SSet.{w}}

section Counit

variable {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : M ⟶ nerve (Operation π)} {β' : M ⟶ B}
  {υ : V ⟶ nerve (Operation π')} {γ : V ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  (α : pullback (nerveMap (KeptOperation.toKept ι)) υ ⟶ M)
  (hα : α ≫ ω' = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hαβ : α ≫ β' = pullback.snd _ _ ≫ γ) {g : M ⟶ W} (hω : g ≫ ω = ω') (hβ : g ≫ β = β')
  (σ₀ : ComposableArrows O 0) [InnerFibration p] [Quasicategory (B ⊗ NFin.{w})]
  [Quasicategory (tupleFibre ω β p σ₀)] [Quasicategory (tupleFibre ω' β' p σ₀)]

/-- **The counit of pullback over a tuple** is invertible on the sheaves that are kept when pullback
is fully faithful on their spaces and they are pulled back. -/
theorem isInvertibleEdge_keep_counitArrow (hV : Quasicategory (correspondenceFamily υ γ p))
    (h : ∀ r, ∃ G, Nonempty (InfinityCat.Adjunction (restrictionFunctor (q := p)
      (mapPosition σ₀ g hω r) (mapPosition_base σ₀ g hω hβ r)) G))
    (hfull : ∀ a, (HoCat.functor (restrictionFunctor (q := p)
      (mapPosition σ₀ g hω (ι.toFun _ a)) (mapPosition_base σ₀ g hω hβ _))).Full ∧
        (HoCat.functor (restrictionFunctor (q := p)
          (mapPosition σ₀ g hω (ι.toFun _ a)) (mapPosition_base σ₀ g hω hβ _))).Faithful)
    {R : (⟨tupleFibre ω' β' p σ₀, inferInstance⟩ : SSet.QCat.{w}) ⟶
        ⟨tupleFibre ω β p σ₀, inferInstance⟩}
    (A : InfinityCat.Adjunction (ObjectProperty.homMk
        (fibreMap (correspondenceFamily.pullback p g hω hβ)
          (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌)) :
        (⟨tupleFibre ω β p σ₀, inferInstance⟩ : SSet.QCat.{w}) ⟶
          ⟨tupleFibre ω' β' p σ₀, inferInstance⟩) R)
    (y : (tupleFibre ω' β' p σ₀) _⦋0⦌)
    (hy : ∀ v, (toFibre ω' β' p σ₀).app _ v = y → ∀ a,
      ∃ (s : (MarkedPair.sectionsOver p (positionBase ω β σ₀ (ι.toFun _ a))) _⦋0⦌)
        (e : Edge ((MarkedPair.restriction p (mapPosition σ₀ g hω _)
            (mapPosition_base σ₀ g hω hβ _)).app _ s)
          ((valueAt ω' β' p σ₀ (ι.toFun _ a)).app _ v)), IsInvertibleEdge e) :
    (correspondenceFamily υ γ p).IsInvertibleEdge ((correspondenceFamily.keep ι p α hα hαβ).app _
      ((fibre _ _).ι.app _ (A.counitArrow y).edge)) := by
  choose G adj using h
  obtain ⟨R', A', hA'⟩ := exists_adjunction_fibreMap_pullback p σ₀ g hω hβ G fun r => (adj r).some
  refine (isInvertibleEdge_iff_edge _).1 (A.isInvertibleEdge_map_counitArrow A'
    ((fibre _ _).ι ≫ correspondenceFamily.keep ι p α hα hαβ) ?_)
  obtain ⟨e, he, hr⟩ := hA' y
  refine (isInvertibleEdge_iff_edge _).2 ?_
  have h := isInvertibleEdge_keep_toFibre ι α hα hαβ σ₀ e fun a => ?_
  · have h' := LocalizationExistence.isInvertibleEdge_app (pullback.fst _ _) h
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (correspondenceFamily.keep ι p α hα hαβ) (correspondenceFamily.proj ω' β' p)
      (correspondenceFamily.keep_proj ι p α hα hαβ)) (op ⦋1⦌)) ((fibre _ _).ι.app _
        ((toFibre ω' β' p σ₀).app _ e))
    exact Eq.mp (congrArg (SSet.IsInvertibleEdge _) (e₁.trans (congrArg
      (fun z => (correspondenceFamily.keep ι p α hα hαβ).app _ ((fibre _ _).ι.app _ z)) he.symm)))
      h'
  · obtain ⟨z, hz⟩ := hr (ι.toFun _ a)
    have hv : (toFibre ω' β' p σ₀).app _ ((vertexSections ω' β' p σ₀).δ 0 e) = y :=
      (δ_naturality_apply (toFibre ω' β' p σ₀) 0 e).trans
        ((congrArg ((tupleFibre ω' β' p σ₀).δ 0) he.symm).trans (A'.counitArrow y).tgt_eq)
    obtain ⟨s, f, hf⟩ := hy _ hv a
    have hz' : (valueAt ω' β' p σ₀ (ι.toFun _ a)).app _ ((vertexSections ω' β' p σ₀).δ 0 e) = z :=
      (δ_naturality_apply (valueAt ω' β' p σ₀ (ι.toFun _ a)) 0 e).trans
        ((congrArg ((MarkedPair.sectionsOver p _).δ 0) hz).trans
          ((adj (ι.toFun _ a)).some.counitArrow z).tgt_eq)
    subst hz'
    rw [hz]
    have := MarkedPair.quasicategory_sectionsOver (q := p) inferInstance
      (positionBase ω' β' σ₀ (ι.toFun _ a))
    exact (isInvertibleEdge_iff_edge _).1
      ((adj (ι.toFun _ a)).some.isInvertibleEdge_counitArrow_of_edge (hfull a) f hf)

end Counit

variable {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : M ⟶ nerve (Operation π)} {β' : M ⟶ B}
  {υ : U ⟶ nerve (Operation π')} {γ : U ⟶ B}
  {υ' : V ⟶ nerve (Operation π')} {γ' : V ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {α : pullback (nerveMap (KeptOperation.toKept ι)) υ ⟶ W}
  (hα : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hαβ : α ≫ β = pullback.snd _ _ ≫ γ)
  {α' : pullback (nerveMap (KeptOperation.toKept ι)) υ' ⟶ M}
  (hα' : α' ≫ ω' = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hαβ' : α' ≫ β' = pullback.snd _ _ ≫ γ') {g : M ⟶ W} (hω : g ≫ ω = ω') (hβ : g ≫ β = β')
  {h : V ⟶ U} (hυ : h ≫ υ = υ') (hγ : h ≫ γ = γ') (hαα' : keptPointsMap ι hυ ≫ α = α' ≫ g)
  (σ₀ : ComposableArrows O 0)

include hαα' in
/-- The kept points at a position move with all points there. -/
theorem keptPositionPoints_mapPosition (a : Fin (π'.obj ((σ₀ ⋙ Φ).obj 0)).card) :
    keptPositionPoints ι α' hα' σ₀ a ≫ mapPosition σ₀ g hω (keptPosition ι σ₀ a) =
      mapPosition (σ₀ ⋙ Φ) h hυ a ≫ keptPositionPoints ι α hα σ₀ a := by
  let κ := keptOperationAt ι σ₀ a
  have h₁ : toKeptPoints ι κ ≫ keptPointsMap ι hυ =
      mapPosition (σ₀ ⋙ Φ) h hυ a ≫ toKeptPoints ι κ := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
      exact (pullback.lift_fst_assoc _ _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
      exact (pullback.lift_snd _ _ _).symm
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
    exact (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hαα'.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α) h₁).trans (Category.assoc _ _ _))

/-- Pullback of sections at a position. -/
theorem pullbackSections_valueAt (r : Fin (π.obj (σ₀.obj 0)).card) :
    pullbackSections p σ₀ g hω hβ ≫ valueAt ω' β' p σ₀ r = valueAt ω β p σ₀ r ≫
      MarkedPair.restriction p (mapPosition σ₀ g hω r) (mapPosition_base σ₀ g hω hβ r) := by
  refine (MarkedPair.restriction_comp _ _).trans
    (Eq.trans ?_ (MarkedPair.restriction_comp _ _).symm)
  congr 1
  exact (mapPosition_toParts σ₀ g hω r).symm

include hαα' hαβ hαβ' in
/-- **Sections that are pulled back at the colours that are kept** are so at the positions of these
colours. -/
theorem exists_edge_valueAt {w : (vertexSections υ γ p (σ₀ ⋙ Φ)) _⦋0⦌}
    {v : (vertexSections ω' β' p σ₀) _⦋0⦌}
    (e : Edge ((pullbackSections p (σ₀ ⋙ Φ) h hυ hγ).app _ w)
      ((keepSections ι p α' hα' hαβ' σ₀).app _ v)) (he : IsInvertibleEdge e)
    (a : Fin (π'.obj ((σ₀ ⋙ Φ).obj 0)).card) [IsIso (keptPositionPoints ι α hα σ₀ a)]
    [IsIso (keptPositionPoints ι α' hα' σ₀ a)] :
    ∃ (s : (MarkedPair.sectionsOver p (positionBase ω β σ₀ (keptPosition ι σ₀ a))) _⦋0⦌)
      (f : Edge ((MarkedPair.restriction p (mapPosition σ₀ g hω _)
          (mapPosition_base σ₀ g hω hβ _)).app _ s)
        ((valueAt ω' β' p σ₀ (keptPosition ι σ₀ a)).app _ v)), IsInvertibleEdge f := by
  let κ := keptPositionPoints ι α hα σ₀ a
  let κ' := keptPositionPoints ι α' hα' σ₀ a
  have hκ : inv κ ≫ positionBase υ γ (σ₀ ⋙ Φ) a = positionBase ω β σ₀ (keptPosition ι σ₀ a) :=
    (IsIso.inv_comp_eq _).2 (keptPositionPoints_base ι α hα hαβ σ₀ a).symm
  have hκ' : inv κ' ≫ positionBase υ' γ' (σ₀ ⋙ Φ) a =
      positionBase ω' β' σ₀ (keptPosition ι σ₀ a) :=
    (IsIso.inv_comp_eq _).2 (keptPositionPoints_base ι α' hα' hαβ' σ₀ a).symm
  let ρ := MarkedPair.restriction p (inv κ) hκ
  let ρ' := MarkedPair.restriction p (inv κ') hκ'
  have h₁ : pullbackSections p (σ₀ ⋙ Φ) h hυ hγ ≫ valueAt υ' γ' p (σ₀ ⋙ Φ) a ≫ ρ' =
      (valueAt υ γ p (σ₀ ⋙ Φ) a ≫ ρ) ≫ MarkedPair.restriction p (mapPosition σ₀ g hω _)
        (mapPosition_base σ₀ g hω hβ _) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ')
      (pullbackSections_valueAt hυ hγ (σ₀ ⋙ Φ) a)).trans ((Category.assoc _ _ _).trans
        (Eq.trans ?_ (Category.assoc _ _ _).symm)))
    refine congrArg (_ ≫ ·) ((MarkedPair.restriction_comp _ _).trans
      (Eq.trans ?_ (MarkedPair.restriction_comp _ _).symm))
    congr 1
    refine (IsIso.inv_comp_eq κ').2 (Eq.trans ?_ (Category.assoc _ _ _))
    exact (IsIso.eq_comp_inv κ).2
      (keptPositionPoints_mapPosition ι hα hα' hω hυ hαα' σ₀ a).symm
  have h₂ : keepSections ι p α' hα' hαβ' σ₀ ≫ valueAt υ' γ' p (σ₀ ⋙ Φ) a ≫ ρ' =
      valueAt ω' β' p σ₀ (keptPosition ι σ₀ a) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ')
      (keepSections_valueAt ι p α' hα' hαβ' σ₀ a)).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (_ ≫ ·) ((MarkedPair.restriction_comp _ _).trans ?_)).trans
      (Category.comp_id _)
    have key : ∀ (r : positionPoints ω' σ₀ (keptPosition ι σ₀ a) ⟶ _) (hr : r = 𝟙 _)
        (hr' : r ≫ positionBase ω' β' σ₀ (keptPosition ι σ₀ a) = _),
        MarkedPair.restriction p r hr' = 𝟙 _ := by
      rintro _ rfl _
      exact MarkedPair.restriction_id p _
    exact key _ (IsIso.inv_hom_id κ') _
  exact exists_edge_of_comp_eq h₁ h₂ e he

include hυ in
/-- **Sheaves that are kept and pulled back** are so as sections over the tuple. -/
theorem exists_edge_keepSections [InnerFibration p] [Quasicategory (B ⊗ NFin.{w})]
    (hq : IsCoCartesianFibration (correspondenceFamily.proj υ γ p))
    (hq' : InnerFibration (correspondenceFamily.proj υ' γ' p))
    {w : (correspondenceFamily υ γ p) _⦋0⦌} {v : (vertexSections ω' β' p σ₀) _⦋0⦌}
    (e : Edge ((correspondenceFamily.pullback p h hυ hγ).app _ w)
      ((correspondenceFamily.keep ι p α' hα' hαβ').app _ ((toFibre ω' β' p σ₀).app _ v).1))
    (he : IsInvertibleEdge e) :
    ∃ (u : (vertexSections υ γ p (σ₀ ⋙ Φ)) _⦋0⦌)
      (f : Edge ((pullbackSections p (σ₀ ⋙ Φ) h hυ hγ).app _ u)
        ((keepSections ι p α' hα' hαβ' σ₀).app _ v)), IsInvertibleEdge f := by
  obtain ⟨x, f, hf⟩ := exists_edge_fibreMap hq (correspondenceFamily.pullback_proj p h hυ hγ)
    (t := (σ₀ ⋙ Φ : ComposableArrows O' 0))
    (y := (keepFibre ι p α' hα' hαβ' σ₀).app _ ((toFibre ω' β' p σ₀).app _ v)) e he
  obtain ⟨u, rfl⟩ := exists_toFibre_eq x
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toFibre_fibreMap p (σ₀ ⋙ Φ) h hυ hγ) (op ⦋0⦌)) u
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toFibre_keepFibre ι p α' hα' hαβ' σ₀) (op ⦋0⦌)) v
  have : Quasicategory (tupleFibre υ' γ' p (σ₀ ⋙ Φ)) :=
    quasicategory_fibre (correspondenceFamily.proj υ' γ' p) _
  obtain ⟨I⟩ := hf.nonempty_invStruct
  obtain ⟨d, hd, -⟩ := exists_toFibre_homMk_eq (f.ofEq h₁ h₂) ⟨I.ofEq rfl⟩
  have := MarkedPair.quasicategory_sectionsOver (q := p) inferInstance
    (vertexBase υ' γ' (σ₀ ⋙ Φ))
  exact ⟨u, d, (isInvertibleEdge_iff_edge d).2 ⟨hd.some.ofEq rfl⟩⟩

end MainEquivalence

end
