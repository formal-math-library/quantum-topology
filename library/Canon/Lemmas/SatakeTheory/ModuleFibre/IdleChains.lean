import Canon.Lemmas.LanglandsTheory.Hecke.NodeExtension
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.PlainChainHom

/-!
# Chains over operations without modifications

When no Hecke colour acts, the nodes of an operation have no modifications, so the bundle at every
node is the restriction of that at the start.  So a morphism of chains is one of their bundles at
the start, with points that correspond.

## Main results

* `SatakeTheory.ModuleFibre.chainHom_ext`: a morphism is determined by its map of bundles.
* `SatakeTheory.ModuleFibre.exists_chainHom`: every map of bundles is one of a morphism.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement

namespace SatakeTheory.ModuleFibre

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B : GlobalChain.{u, u + 1} X G}
  {c : GlobalCut B.operation} (hc : ∀ n, c.1 ≤ n) (o : A.operation ⟶ B.operation)
  (φ : A.algebra ⟶ B.algebra)
  (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))

/-- The maps of the parts of the curve commute with restriction. -/
theorem restrictDomain_liftDomain {n n' : GlobalNode B.operation} (h : n ≤ n') :
    GlobalNode.restrictDomain B.points h ≫ GlobalChain.liftDomain o φ hp n =
      GlobalChain.liftDomain o φ hp n' ≫
        GlobalNode.restrictDomain A.points (GlobalNode.lift_monotone o h) := by
  refine graphsComplement.hom_ext ?_
  simp only [GlobalChain.liftDomain, GlobalNode.restrictDomain, Category.assoc,
    GlobalNode.domainHom_ι]
  simp only [← Category.assoc, GlobalNode.domainHom_ι]
  simp [testHom]

section Start

variable {φ} {hp} (t : SchemeTorsor.MapOver (GlobalChain.liftDomain o φ hp c.1) (B.torsor c.1)
  (A.torsor (c.1.lift o)))

/-- The map of the bundles at a node of a map of those at a cut below it. -/
def nodeMap (n : GlobalNode B.operation) : SchemeTorsor.MapOver
    (GlobalChain.liftDomain o φ hp n) (B.torsor n) (A.torsor (n.lift o)) :=
  (A.restrict (GlobalNode.lift_monotone o (hc n))).lift
    ((B.restrict (hc n)).compOver t rfl) _ (restrictDomain_liftDomain o φ hp _).symm

/-- It restricts to the map at the cut. -/
theorem nodeMap_restrict (n : GlobalNode B.operation) :
    (nodeMap hc o t n).hom ≫ (A.restrict (GlobalNode.lift_monotone o (hc n))).hom =
      (B.restrict (hc n)).hom ≫ t.hom :=
  SchemeTorsor.MapOver.lift_hom_fst _ _ _ _

/-- **The morphism of chains of a map of the bundles at the least cut.** -/
def homOfCut : GlobalChain.Hom A B where
  operation := o
  map := φ
  points_eq := hp
  torsor := nodeMap hc o t
  naturality {n n'} h := by
    refine congrArg SchemeTorsor.MapOver.hom (SchemeTorsor.MapOver.hom_ext_of_comp
      (A.restrict (GlobalNode.lift_monotone o (hc n)))
      (m := (B.restrict h).compOver (nodeMap hc o t n) (restrictDomain_liftDomain o φ hp h))
      (m' := (nodeMap hc o t n').compOver (A.restrict (GlobalNode.lift_monotone o h)) rfl) ?_)
    change ((B.restrict h).hom ≫ (nodeMap hc o t n).hom) ≫ _ =
      ((nodeMap hc o t n').hom ≫ (A.restrict _).hom) ≫ (A.restrict _).hom
    rw [Category.assoc, nodeMap_restrict, Category.assoc, A.restrict_trans, nodeMap_restrict,
      ← Category.assoc, B.restrict_trans]

/-- At the cut it is the given map. -/
theorem nodeMap_cut : (nodeMap hc o t c.1).hom = t.hom := by
  have h := nodeMap_restrict hc o t c.1
  rw [show (A.restrict (GlobalNode.lift_monotone o (hc c.1))).hom = 𝟙 _ from A.restrict_refl _,
    show (B.restrict (hc c.1)).hom = 𝟙 _ from B.restrict_refl _] at h
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

end Start

/-- The map of the parts of the curve at a cut, through the whole curve. -/
theorem wholeCurve_liftDomain (c : GlobalCut B.operation) :
    graphsComplementι (fun p : {p // p ∈ c.1.puncturedPoints B.points} => p.1) ≫
        (X ◁ testHom φ) ≫ (c.lift o).1.wholeCurve A.points (c.lift o).2 =
      GlobalChain.liftDomain o φ hp c.1 := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, Category.assoc, GlobalNode.wholeCurve_ι, Category.comp_id]
  exact (GlobalNode.domainHom_ι _ _ _ _ _).symm

include hc in
/-- **Every map of bundles is one of a morphism.** -/
theorem exists_chainHom {D : GlobalCut A.operation} (hD : D = c.lift o)
    (m : A.cutBundle D.1 D.2 ⟶ B.cutBundle c.1 c.2)
    (hp : ∀ i, B.points i = testHom m.map ≫ A.points (ModuleOperation.labelMap o i)) :
    ∃ f : GlobalChain.Hom A B, f.operation = o ∧
      ∀ h : D.1 ≤ c.1.lift f.operation, GlobalChain.cutMap f h = m := by
  subst hD
  obtain ⟨t, ht⟩ := LanglandsTheory.PlainChain.exists_across m.torsor
    (LanglandsTheory.PlainChain.fromWhole B c.1 c.2)
    (LanglandsTheory.PlainChain.pullbackFst_fromWhole B c.1 c.2)
  let t' : SchemeTorsor.MapOver (GlobalChain.liftDomain o m.map hp c.1) (B.torsor c.1)
      (A.torsor (c.1.lift o)) :=
    { hom := t.hom
      isPullback := GlobalChain.isPullback_of_eq (wholeCurve_liftDomain o m.map hp c) t.isPullback
      act_hom := t.act_hom }
  refine ⟨homOfCut hc o t', rfl, fun h => LanglandsTheory.PlainChain.bunHom_ext_of_fst rfl ?_⟩
  refine (GlobalChain.cutMap_pullbackFst (homOfCut hc o t') h).trans (Eq.trans ?_ ht)
  refine congrArg (_ ≫ ·) ((congrArg₂ (· ≫ ·) (nodeMap_cut hc o t')
    (A.restrict_refl _)).trans (Category.comp_id _))

include hc in
/-- **A morphism is determined by its maps of operations and of bundles.** -/
theorem chainHom_ext {f g : GlobalChain.Hom A B} (ho : f.operation = g.operation)
    {D : GlobalCut A.operation} (h : D.1 ≤ c.1.lift f.operation)
    (h' : D.1 ≤ c.1.lift g.operation)
    (e : GlobalChain.cutMap f h = GlobalChain.cutMap g h') : f = g := by
  have hm : f.map = g.map := congrArg BunPoint.Hom.map e
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  dsimp only at ho hm h h'
  subst ho hm
  have h₀ : t c.1 = t' c.1 := by
    have := LanglandsTheory.PlainChain.isIso_pullbackFst_wholeCurve B c.1 c.2
    refine SchemeTorsor.MapOver.hom_ext_of_comp (A.restrict h) ((cancel_epi
      ((B.torsor c.1).pullbackFst (c.1.wholeCurve B.points c.2))).1 ?_)
    exact (GlobalChain.cutMap_pullbackFst (⟨o, φ, hp, t, hn⟩ : GlobalChain.Hom A B) h).symm.trans
      ((congrArg (fun x => (BunPoint.Hom.torsor x).hom ≫ _) e).trans
        (GlobalChain.cutMap_pullbackFst (⟨o, φ, hp', t', hn'⟩ : GlobalChain.Hom A B) h'))
  obtain rfl : t = t' := funext fun n => SchemeTorsor.MapOver.hom_ext_of_comp
    (A.restrict (GlobalNode.lift_monotone o (hc n)))
    ((hn (hc n)).symm.trans ((congrArg (fun x => _ ≫ SchemeTorsor.MapOver.hom x) h₀).trans
      (hn' (hc n))))
  rfl

end SatakeTheory.ModuleFibre

end
