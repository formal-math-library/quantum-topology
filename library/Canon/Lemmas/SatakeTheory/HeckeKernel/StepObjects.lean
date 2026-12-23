import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.LinkedBundles
import Canon.Lemmas.SatakeTheory.HeckeKernel.StepMorphisms

/-!
# Chains by which one Hecke colour acts: every modification is one

Two bundles on the curve with an isomorphism off the labels of the colour are the bundles before
and after the modification of a chain.

## Main definitions

* `SatakeTheory.HeckeKernel.stepData`: the bundles at the cuts.

## Main results

* `SatakeTheory.HeckeKernel.exists_chain_of_modification`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke LanglandsTheory.SegalSquare
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.HeckeKernel

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{u + 1}} {ι : Type u} [Fintype ι] {l : ι → Fin ρ.tgt.size}
  {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}

/-- The part of the curve off the labels of a step. -/
abbrev offLabels (l : ι → Fin ρ.tgt.size) (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    graphsComplement (fun i => x (l i)) ⟶ X ⊗ testScheme R :=
  graphsComplementι fun i => x (l i)

/-- The part off all labels in that off the labels of a step. -/
def topToStep (l : ι → Fin ρ.tgt.size) (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    (wholeNode ρ).domain x ⟶ graphsComplement fun i => x (l i) :=
  graphsComplementRelabel (fun i : ι => (⟨x (l i), (GlobalNode.mem_puncturedPoints x).2
    ⟨l i, Set.mem_univ _, rfl⟩⟩ : {p // p ∈ (wholeNode ρ).puncturedPoints x})) fun p => p.1

theorem topToStep_ι (l : ι → Fin ρ.tgt.size) (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    topToStep l x ≫ offLabels l x = domainι x (wholeNode ρ) :=
  graphsComplementRelabel_ι _ _

variable {S Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
  (β : S.pullback (offLabels l x) ≅ Q.pullback (offLabels l x))

/-- The restriction of a bundle off all labels to that off the labels of a step. -/
def stepSource (l : ι → Fin ρ.tgt.size) (S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)) :
    MapOver (topToStep l x) (S.pullback (domainι x (wholeNode ρ))) (S.pullback (offLabels l x)) :=
  (MapOver.ofPullback S (offLabels l x)).lift
    (MapOver.ofPullback S (domainι x (wholeNode ρ))) (topToStep l x) (topToStep_ι l x)

theorem stepSource_fst (l : ι → Fin ρ.tgt.size)
    (S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)) :
    (stepSource l S).hom ≫ S.pullbackFst (offLabels l x) =
      S.pullbackFst (domainι x (wholeNode ρ)) :=
  MapOver.lift_hom_fst _ _ _ _

/-- The restriction of the modified bundle off all labels. -/
def stepTop : MapOver (topToStep l x) (S.pullback (domainι x (wholeNode ρ)))
    (Q.pullback (offLabels l x)) :=
  (stepSource l S).compOver (MapOver.ofIso β) (Category.comp_id _)

theorem stepTop_fst : (stepTop β).hom ≫ Q.pullbackFst (offLabels l x) =
    (stepSource l S).hom ≫ β.hom.hom ≫ Q.pullbackFst (offLabels l x) :=
  Category.assoc _ _ _

/-- Carried back it is the restriction of the bundle before the modification. -/
theorem stepTop_inv : (stepTop β).hom ≫ β.inv.hom ≫ S.pullbackFst (offLabels l x) =
    S.pullbackFst (domainι x (wholeNode ρ)) := by
  have h : β.hom.hom ≫ β.inv.hom = 𝟙 _ := by
    rw [← SchemeTorsor.comp_hom, β.hom_inv_id, SchemeTorsor.id_hom]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.id_comp _)))).trans (stepSource_fst l S))

open Classical in
/-- The bundle at a cut, with its restriction off all labels. -/
def stepBundle (c : GlobalCut ρ) : Σ P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R),
    MapOver (domainι x (wholeNode ρ)) (S.pullback (domainι x (wholeNode ρ))) P :=
  if c = GlobalCut.start ρ then ⟨S, MapOver.ofPullback S _⟩ else
    ⟨Q, (stepTop β).compOver (MapOver.ofPullback Q _) (topToStep_ι l x)⟩

/-- The bundles before and after a modification, as bundles at the cuts of a step. -/
def stepData : CutData X H x where
  top := S.pullback (domainι x (wholeNode ρ))
  bundle c := (stepBundle β c).1
  toBundle c := (stepBundle β c).2

omit [IsSmoothProjectiveCurve X.hom] in
/-- Equal bundles with maps to them are isomorphic compatibly. -/
theorem exists_mapOver_of_sigma_eq {Y Z : Over (Spec (CommRingCat.of k))} {f : Z ⟶ Y}
    {M : SchemeTorsor (hopfGroup k H) Z} {P : SchemeTorsor (hopfGroup k H) Y} {s : MapOver f M P}
    {B : Σ P : SchemeTorsor (hopfGroup k H) Y, MapOver f M P} (h : B = ⟨P, s⟩) :
    ∃ e : MapOver (𝟙 Y) B.1 P, B.2.hom ≫ e.hom = s.hom := by
  subst h
  exact ⟨MapOver.idMap P rfl, Category.comp_id _⟩

/-- The bundle at the start is that before the modification. -/
theorem exists_stepData_start : ∃ e : MapOver (𝟙 _) ((stepData β).bundle (GlobalCut.start ρ)) S,
    ((stepData β).toBundle (GlobalCut.start ρ)).hom ≫ e.hom =
      S.pullbackFst (domainι x (wholeNode ρ)) :=
  exists_mapOver_of_sigma_eq (if_pos rfl)

/-- The bundle at the end is the modified one. -/
theorem exists_stepData_finish (h : IsStep l) :
    ∃ e : MapOver (𝟙 _) ((stepData β).bundle (finish ρ)) Q,
      ((stepData β).toBundle (finish ρ)).hom ≫ e.hom =
        (stepTop β).hom ≫ Q.pullbackFst (offLabels l x) := by
  refine exists_mapOver_of_sigma_eq (if_neg fun e => ?_)
  obtain ⟨a, ha, -⟩ := h.exists_actingInputs
  have h₁ : a ∈ (finish ρ).1.inputs := ha.ge (Set.mem_singleton a)
  rw [e] at h₁
  exact h₁

/-- The modified bundle is linked to that before the modification off the labels. -/
theorem linked_stepData (h : IsStep l) (c n : GlobalNode ρ) (a : Fin ρ.src.points.index.card)
    (hc : c.punctured = ∅) (ha : a ∉ c.inputs) (hn : n.inputs = insert a c.inputs)
    (hp : n.punctured = {j | ModuleOperation.Reaches ρ a j}) : (stepData β).Linked n ⟨c, hc⟩ := by
  obtain ⟨b, hb, hl⟩ := h.exists_actingInputs
  have hab : a = b := by
    have := n.inputs_subset (hn ▸ Set.mem_insert a c.inputs)
    rwa [hb] at this
  subst hab
  have hc' : (⟨c, hc⟩ : GlobalCut ρ) = GlobalCut.start ρ :=
    (h.eq_start_or_eq_finish ⟨c, hc⟩).resolve_right fun e => ha (by
      rw [show c = (finish ρ).1 from congrArg Subtype.val e]
      exact hb.ge (Set.mem_singleton a))
  have hn' : cutOf n = finish ρ := (h.eq_start_or_eq_finish (cutOf n)).resolve_left fun e => by
    have h₁ : a ∈ (cutOf n).1.inputs := hn ▸ Set.mem_insert a c.inputs
    rw [e] at h₁
    exact h₁
  rw [hc']
  obtain ⟨e, he⟩ := exists_stepData_start β
  obtain ⟨e', he'⟩ : ∃ e : MapOver (𝟙 _) ((stepData β).bundle (cutOf n)) Q,
      ((stepData β).toBundle (cutOf n)).hom ≫ e.hom =
        (stepTop β).hom ≫ Q.pullbackFst (offLabels l x) := by
    rw [hn']
    exact exists_stepData_finish β h
  let j : n.domain x ⟶ graphsComplement fun i => x (l i) :=
    graphsComplementRelabel (fun i : ι => (⟨x (l i), (GlobalNode.mem_puncturedPoints x).2
      ⟨l i, hp ▸ (hl _).2 ⟨i, rfl⟩, rfl⟩⟩ : {p // p ∈ n.puncturedPoints x})) fun p => p.1
  have hj : j ≫ offLabels l x = domainι x n := graphsComplementRelabel_ι _ _
  have hj' : topIncl x n ≫ j = topToStep l x := graphsComplement.hom_ext (by
    rw [Category.assoc, hj, topIncl_domainι, topToStep_ι])
  let u := ((stepData β).fromNode n).compOver e' (Category.comp_id _)
  obtain ⟨u', hu⟩ : ∃ u' : MapOver j ((stepData β).nodeTorsor n) (Q.pullback (offLabels l x)),
      ((stepData β).topMap n).hom ≫ u'.hom = (stepTop β).hom :=
    ⟨_, comp_lift_hom (MapOver.ofPullback Q (offLabels l x)) u hj ((stepData β).topMap n)
      (stepTop β) hj' ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e'.hom)
        ((stepData β).topMap_fromNode n)).trans he'))⟩
  let r := (u'.comp (MapOver.ofIso β.symm)).compOver (MapOver.ofPullback S (offLabels l x))
    ((congrArg (· ≫ _) (Category.comp_id j)).trans hj)
  refine ⟨e.lift r (domainι x n) (Category.comp_id _), comp_lift_hom e r _ ((stepData β).topMap n)
    ((stepData β).toBundle (GlobalCut.start ρ)) (topIncl_domainι x n) ?_⟩
  refine Eq.trans ?_ ((stepTop_inv β).trans he.symm)
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hu))

/-- The part off all labels in that off the labels of a step, through the node of the step. -/
def nodeToStep (l : ι → Fin ρ.tgt.size) (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    (offNode l).domain x ⟶ graphsComplement fun i => x (l i) :=
  graphsComplementRelabel (fun i : ι => (⟨x (l i), (GlobalNode.mem_puncturedPoints x).2
    ⟨l i, ⟨i, rfl⟩, rfl⟩⟩ : {p // p ∈ (offNode l).puncturedPoints x})) fun p => p.1

theorem nodeToStep_ι (l : ι → Fin ρ.tgt.size) (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    nodeToStep l x ≫ offLabels l x = domainι x (offNode l) :=
  graphsComplementRelabel_ι _ _

/-- A restriction to a cut from the bundle off all labels. -/
theorem topMap_restrict_fromNode (T : CutData X H x) {n c : GlobalNode ρ}
    {r : (T.nodeTorsor n).tot ⟶ (T.nodeTorsor c).tot} (hr : (T.topMap n).hom ≫ r = (T.topMap c).hom)
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)} {e : (T.bundle (cutOf c)).tot ⟶ P.tot}
    {z : T.top.tot ⟶ P.tot} (he : (T.toBundle (cutOf c)).hom ≫ e = z) :
    (T.topMap n).hom ≫ r ≫ (T.fromNode c).hom ≫ e = z := by
  rw [← Category.assoc, hr, ← Category.assoc, T.topMap_fromNode, he]

/-- Restrictions of the bundles of a modification are compatible with it. -/
theorem exists_stepMaps [IsAlgClosed k] (h : IsStep l) {r₀ : MapOver (GlobalNode.restrictDomain x
      (start_le_offNode l)) ((stepData β).nodeTorsor (offNode l))
        ((stepData β).nodeTorsor (GlobalCut.start ρ).1)}
    {r₁ : MapOver (GlobalNode.restrictDomain x h.finish_le_offNode)
      ((stepData β).nodeTorsor (offNode l)) ((stepData β).nodeTorsor (finish ρ).1)}
    (h₀ : ((stepData β).topMap (offNode l)).hom ≫ r₀.hom =
      ((stepData β).topMap (GlobalCut.start ρ).1).hom)
    (h₁ : ((stepData β).topMap (offNode l)).hom ≫ r₁.hom =
      ((stepData β).topMap (finish ρ).1).hom) :
    ∃ (a : MapOver (domainι x (GlobalCut.start ρ).1)
          ((stepData β).nodeTorsor (GlobalCut.start ρ).1) S)
      (b : MapOver (domainι x (finish ρ).1) ((stepData β).nodeTorsor (finish ρ).1) Q)
      (n : MapOver (nodeToStep l x) ((stepData β).nodeTorsor (offNode l))
        (S.pullback (offLabels l x))),
      r₀.hom ≫ a.hom = n.hom ≫ S.pullbackFst (offLabels l x) ∧
        r₁.hom ≫ b.hom = n.hom ≫ β.hom.hom ≫ Q.pullbackFst (offLabels l x) := by
  obtain ⟨e, he⟩ := exists_stepData_start β
  obtain ⟨e', he'⟩ := exists_stepData_finish β h
  let a : MapOver (domainι x (GlobalCut.start ρ).1)
      ((stepData β).nodeTorsor (GlobalCut.start ρ).1) S :=
    ((stepData β).fromNode (GlobalCut.start ρ).1).compOver e (Category.comp_id _)
  let b : MapOver (domainι x (finish ρ).1) ((stepData β).nodeTorsor (finish ρ).1) Q :=
    ((stepData β).fromNode (finish ρ).1).compOver e' (Category.comp_id _)
  obtain ⟨n, hn, hp⟩ : ∃ n : MapOver (nodeToStep l x) ((stepData β).nodeTorsor (offNode l))
      (S.pullback (offLabels l x)),
      ((stepData β).topMap (offNode l)).hom ≫ n.hom = (stepSource l S).hom ∧
        n.hom ≫ S.pullbackFst (offLabels l x) = r₀.hom ≫ a.hom :=
    ⟨_, comp_lift_hom (MapOver.ofPullback S (offLabels l x))
        (r₀.compOver a (restrictDomain_domainι x _)) (nodeToStep_ι l x)
        ((stepData β).topMap (offNode l)) (stepSource l S)
        (graphsComplement.hom_ext (by
          rw [Category.assoc, nodeToStep_ι, topIncl_domainι, topToStep_ι]))
        ((topMap_restrict_fromNode (stepData β) h₀ he).trans (stepSource_fst l S).symm),
      MapOver.lift_hom_fst (MapOver.ofPullback S (offLabels l x))
        (r₀.compOver a (restrictDomain_domainι x _)) (nodeToStep l x) (nodeToStep_ι l x)⟩
  refine ⟨a, b, n, hp.symm, congrArg MapOver.hom
    ((stepData β).mapOver_ext_topMap (m := r₁.compOver b (restrictDomain_domainι x _))
      (m' := n.compOver ((MapOver.ofIso β).compOver (MapOver.ofPullback Q (offLabels l x))
        (Category.id_comp _)) (nodeToStep_ι l x)) ?_)⟩
  have h₂ : ((stepData β).topMap (offNode l)).hom ≫ r₁.hom ≫
      ((stepData β).fromNode (finish ρ).1).hom ≫ e'.hom =
        (stepTop β).hom ≫ Q.pullbackFst (offLabels l x) :=
    topMap_restrict_fromNode (stepData β) h₁ he'
  have h₃ : ((stepData β).topMap (offNode l)).hom ≫ r₁.hom ≫
      ((stepData β).fromNode (finish ρ).1).hom ≫ e'.hom =
        ((stepData β).topMap (offNode l)).hom ≫ n.hom ≫ β.hom.hom ≫
          Q.pullbackFst (offLabels l x) := by
    rw [h₂, stepTop_fst]
    refine eq_of_heq (.trans (comp_heq_comp ?_ ?_ ?_ ?_ ?_ (heq_of_eq hn.symm) ?_)
      (heq_of_eq (Category.assoc ((stepData β).topMap (offNode l)).hom n.hom _)))
    all_goals rfl
  exact h₃

section Chain

/- Properness is assumed by itself, so that the chain has it as a variable. -/
set_option linter.overlappingInstances false

variable [IsProper X.hom]

/-- **Every modification is that of a chain** over an operation by which one colour acts. -/
theorem exists_chain_of_modification [IsAlgClosed k] (h : IsStep l) :
    ∃ (T : CutData X H x) (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
        MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n))
      (hr : IsRestriction T @r)
      (g : (⟨R, fun i => x (l i), S, Q, β⟩ : HeckePoint X (hopfGroup k H) ι) ⟶
        chainPoint (A := T.chainOf @r hr) (d := GlobalCut.start ρ) (c := finish ρ)
          (N := offNode l) (l := l) (start_le_offNode l) h.finish_le_offNode subset_rfl),
      HeckePoint.Hom.map g = 𝟙 R := by
  obtain ⟨r, hr⟩ := (stepData β).exists_isRestriction fun c n a hc ha hn hp =>
    linked_stepData β h c n a hc ha hn hp
  obtain ⟨a, b, n, hp, hq⟩ := exists_stepMaps β h (hr.topMap_restrict (start_le_offNode l))
    (hr.topMap_restrict h.finish_le_offNode)
  exact ⟨stepData β, @r, hr, exists_hom_chainPoint (A := (stepData β).chainOf @r hr)
    (d := GlobalCut.start ρ) (c := finish ρ) (N := offNode l) (l := l) (start_le_offNode l)
    h.finish_le_offNode subset_rfl β a b (nodeToStep_ι l x) n hp hq⟩

end Chain

end SatakeTheory.HeckeKernel

end
