import Canon.Lemmas.LanglandsTheory.Hecke.CurveFibres
import Canon.Lemmas.SatakeTheory.HeckeKernel.CommonRestriction

/-!
# The points of the Hecke stack of chains on the curve

Two cuts of a chain on the curve under one node have bundles on the curve that agree off the
graphs of the punctured points of the node.  So a chain gives a point of the Hecke stack for every
tuple of labels that has the punctured ones among it, and a morphism of chains gives one of these
points.

## Main definitions

* `SatakeTheory.HeckeKernel.chainPoint`: the point of the Hecke stack.
* `SatakeTheory.HeckeKernel.chainPointMap`: the morphism of these points of one of chains.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.HeckeKernel

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ι : Type u} [Fintype ι]

section Domain

variable {ρ : ModuleOperation.{u + 1}} {R : CommAlgCat.{u} k}
  (y : Fin ρ.tgt.size → (testScheme R ⟶ X)) (N : GlobalNode ρ) {l : ι → Fin ρ.tgt.size}
  (hl : N.punctured ⊆ Set.range l)

omit [IsProper X.hom] in
/-- The inclusion of the part of the curve of a node. -/
abbrev nodeι : N.domain y ⟶ X ⊗ testScheme R :=
  graphsComplementι fun p : {p // p ∈ N.puncturedPoints y} => p.1

variable {N}

/-- The complement of the graphs of the points of some labels in the part of the curve of a node
whose punctured labels are among them. -/
def complementToNode : graphsComplement (fun i => y (l i)) ⟶ N.domain y :=
  have h : ∀ p : {p // p ∈ N.puncturedPoints y}, ∃ i : ι, y (l i) = p.1 := fun p => by
    obtain ⟨j, hj, hp⟩ := (GlobalNode.mem_puncturedPoints y).1 p.2
    obtain ⟨i, rfl⟩ := hl hj
    exact ⟨i, hp⟩
  graphsComplementRelabel (fun p => (h p).choose) (fun i => y (l i)) ≫
    graphsComplementMap (𝟙 _) _ _ fun p => ((h p).choose_spec).trans (Category.id_comp _).symm

/-- It is an inclusion in the curve. -/
theorem complementToNode_ι :
    complementToNode y hl ≫ nodeι y N = graphsComplementι (fun i => y (l i)) := by
  rw [complementToNode, Category.assoc, graphsComplementMap_ι, MonoidalCategory.whiskerLeft_id]
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (graphsComplementRelabel_ι _ _)

/-- It is all of it when these labels are the punctured ones. -/
theorem isIso_complementToNode (hl' : Set.range l ⊆ N.punctured) :
    IsIso (complementToNode y hl) := by
  let j : N.domain y ⟶ graphsComplement (fun i => y (l i)) :=
    graphsComplementRelabel (fun i : ι => (⟨y (l i), (GlobalNode.mem_puncturedPoints y).2
      ⟨l i, hl' ⟨i, rfl⟩, rfl⟩⟩ : {p // p ∈ N.puncturedPoints y}))
      (fun p : {p // p ∈ N.puncturedPoints y} => p.1)
  have hj : j ≫ graphsComplementι (fun i => y (l i)) = nodeι y N := graphsComplementRelabel_ι _ _
  refine ⟨j, graphsComplement.hom_ext ?_, graphsComplement.hom_ext ?_⟩
  · rw [Category.assoc, hj, complementToNode_ι, Category.id_comp]
  · rw [Category.assoc, complementToNode_ι, hj, Category.id_comp]

/-- Restriction of parts of the curve keeps the inclusions. -/
theorem restrictDomain_nodeι {n n' : GlobalNode ρ} (h : n ≤ n') :
    GlobalNode.restrictDomain y h ≫ nodeι y n = nodeι y n' :=
  (GlobalNode.domainHom_ι _ _ _ _ _).trans (by simp [testHom])

end Domain

section Chain

variable {A B : GlobalChain.{u, u + 1} X G} {d c : GlobalCut A.operation}
  {N : GlobalNode A.operation} {l : ι → Fin A.operation.tgt.size}

/-- The bundle on the whole curve at a cut. -/
abbrev cutWhole (A : GlobalChain.{u, u + 1} X G) (d : GlobalCut A.operation) :
    SchemeTorsor G (X ⊗ testScheme A.algebra) :=
  (A.torsor d.1).pullback (d.1.wholeCurve A.points d.2)

/-- The part of the curve of a node under a cut, through the whole curve. -/
theorem nodeι_wholeCurve (h : d.1 ≤ N) :
    nodeι A.points N ≫ d.1.wholeCurve A.points d.2 = GlobalNode.restrictDomain A.points h := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, GlobalNode.wholeCurve_ι, Category.comp_id, restrictDomain_nodeι]

/-- The bundle at a node in that on the whole curve at a cut under it. -/
def nodeToCut (h : d.1 ≤ N) : MapOver (nodeι A.points N) (A.torsor N) (cutWhole A d) :=
  (MapOver.ofPullback (A.torsor d.1) (d.1.wholeCurve A.points d.2)).lift (A.restrict h)
    (nodeι A.points N) (nodeι_wholeCurve h)

/-- Its projection is the restriction. -/
theorem nodeToCut_fst (h : d.1 ≤ N) :
    (nodeToCut h).hom ≫ (A.torsor d.1).pullbackFst (d.1.wholeCurve A.points d.2) =
      (A.restrict h).hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- **The point of the Hecke stack** of two cuts of a chain under a node. -/
def chainPoint (hd : d.1 ≤ N) (hc : c.1 ≤ N) (hl : N.punctured ⊆ Set.range l) :
    HeckePoint X G ι :=
  commonPoint (nodeToCut (d := d) hd) (nodeToCut (d := c) hc) (complementToNode A.points hl)
    (complementToNode_ι A.points hl) (complementToNode_ι A.points hl)

/-- A map out of the bundle at a cut is one out of that on the whole curve. -/
def fromWholeCut {P : SchemeTorsor G (X ⊗ testScheme A.algebra)}
    (a : MapOver (nodeι A.points d.1) (A.torsor d.1) P) :
    MapOver (X ◁ testHom (𝟙 A.algebra)) (cutWhole A d) P :=
  (MapOver.ofPullback (A.torsor d.1) (d.1.wholeCurve A.points d.2)).compOver a
    ((GlobalNode.wholeCurve_ι A.points d.1 d.2).trans (by simp [testHom]))

/-- Its composite with the map from a node. -/
theorem nodeToCut_fromWholeCut (h : d.1 ≤ N) {P : SchemeTorsor G (X ⊗ testScheme A.algebra)}
    (a : MapOver (nodeι A.points d.1) (A.torsor d.1) P) :
    (nodeToCut (d := d) h).hom ≫ (fromWholeCut a).hom = (A.restrict h).hom ≫ a.hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.hom) (nodeToCut_fst h))

/-- **A morphism to the point of a chain** with the same points of the curve, from maps out of the
bundles at the two cuts. -/
theorem exists_hom_chainPoint (hd : d.1 ≤ N) (hc : c.1 ≤ N) (hl : N.punctured ⊆ Set.range l)
    {S S' : SchemeTorsor G (X ⊗ testScheme A.algebra)}
    (β : S.pullback (graphsComplementι fun i => A.points (l i)) ≅
      S'.pullback (graphsComplementι fun i => A.points (l i)))
    (a : MapOver (nodeι A.points d.1) (A.torsor d.1) S)
    (b : MapOver (nodeι A.points c.1) (A.torsor c.1) S')
    {ν : N.domain A.points ⟶ graphsComplement fun i => A.points (l i)}
    (hν : ν ≫ graphsComplementι (fun i => A.points (l i)) = nodeι A.points N)
    (n : MapOver ν (A.torsor N) (S.pullback (graphsComplementι fun i => A.points (l i))))
    (hp : (A.restrict hd).hom ≫ a.hom =
      n.hom ≫ S.pullbackFst (graphsComplementι fun i => A.points (l i)))
    (hq : (A.restrict hc).hom ≫ b.hom =
      n.hom ≫ β.hom.hom ≫ S'.pullbackFst (graphsComplementι fun i => A.points (l i))) :
    ∃ g : (⟨A.algebra, fun i => A.points (l i), S, S', β⟩ : HeckePoint X G ι) ⟶
      chainPoint hd hc hl, HeckePoint.Hom.map g = 𝟙 A.algebra :=
  exists_hom_commonPoint β n (fromWholeCut a) (fromWholeCut b)
    (hν.trans (by simp [testHom])) ((nodeToCut_fromWholeCut hd a).trans hp)
    ((nodeToCut_fromWholeCut hc b).trans hq)

variable {d' c' : GlobalCut B.operation} {N' : GlobalNode B.operation}
  {l' : ι → Fin B.operation.tgt.size}

/-- The map of the bundles on the whole curve at a cut and one under its lift. -/
def cutTorsor (f : GlobalChain.Hom A B) (hf : d.1 ≤ d'.1.lift f.operation) :
    MapOver (X ◁ testHom f.map) (cutWhole B d') (cutWhole A d) :=
  ((f.torsor d'.1).compOver (A.restrict hf) rfl).restrict (X ◁ testHom f.map)
    (GlobalChain.fromCurve_cutMap f hf)

theorem cutTorsor_fst (f : GlobalChain.Hom A B) (hf : d.1 ≤ d'.1.lift f.operation) :
    (cutTorsor f hf).hom ≫ (A.torsor d.1).pullbackFst (d.1.wholeCurve A.points d.2) =
      (B.torsor d'.1).pullbackFst (d'.1.wholeCurve B.points d'.2) ≫ (f.torsor d'.1).hom ≫
        (A.restrict hf).hom :=
  MapOver.restrict_hom_fst ((f.torsor d'.1).compOver (A.restrict hf) rfl) _
    (GlobalChain.fromCurve_cutMap f hf)

/-- It is the map of bundles of the cuts. -/
theorem torsor_cutMap_hom (f : GlobalChain.Hom A B) (hf : d.1 ≤ d'.1.lift f.operation) :
    (BunPoint.Hom.torsor (GlobalChain.cutMap f hf)).hom = (cutTorsor f hf).hom :=
  rfl

/-- The identity gives the identity. -/
theorem cutTorsor_id (A : GlobalChain.{u, u + 1} X G) (d : GlobalCut A.operation)
    (h : d.1 ≤ d.1.lift (GlobalChain.Hom.id A).operation) :
    (cutTorsor (GlobalChain.Hom.id A) h).hom = 𝟙 _ := by
  rw [← torsor_cutMap_hom, GlobalChain.cutMap_id d h]
  rfl

section Comp

variable {C : GlobalChain.{u, u + 1} X G} (f : GlobalChain.Hom A B) (g : GlobalChain.Hom B C)

/-- The maps of bundles of a composite. -/
theorem comp_torsor_hom (n : GlobalNode C.operation) :
    ((GlobalChain.Hom.comp f g).torsor n).hom =
      ((g.torsor n).hom ≫ (f.torsor (n.lift g.operation)).hom) ≫
        (A.restrict (GlobalNode.lift_comp f.operation g.operation n).le).hom :=
  rfl

/-- Successive maps of bundles with restrictions in between. -/
theorem torsor_restrict_torsor {m : GlobalNode A.operation} {n' : GlobalNode B.operation}
    {n : GlobalNode C.operation} (h₀ : m ≤ (n.lift g.operation).lift f.operation)
    (h₁ : m ≤ n'.lift f.operation) (h₂ : n' ≤ n.lift g.operation) :
    ((g.torsor n).hom ≫ (f.torsor (n.lift g.operation)).hom) ≫ (A.restrict h₀).hom =
      ((g.torsor n).hom ≫ (B.restrict h₂).hom) ≫ (f.torsor n').hom ≫ (A.restrict h₁).hom := by
  rw [Category.assoc, Category.assoc, ← Category.assoc (B.restrict h₂).hom, f.naturality h₂,
    Category.assoc, A.restrict_trans]

/-- The map of bundles of a composite with a restriction. -/
theorem comp_torsor_restrict {m : GlobalNode A.operation} {n' : GlobalNode B.operation}
    {n : GlobalNode C.operation} (h : m ≤ n.lift (GlobalChain.Hom.comp f g).operation)
    (h₁ : m ≤ n'.lift f.operation) (h₂ : n' ≤ n.lift g.operation) :
    ((GlobalChain.Hom.comp f g).torsor n).hom ≫ (A.restrict h).hom =
      ((g.torsor n).hom ≫ (B.restrict h₂).hom) ≫ (f.torsor n').hom ≫ (A.restrict h₁).hom :=
  (congrArg (· ≫ (A.restrict h).hom) (comp_torsor_hom f g n)).trans
    ((GlobalChain.comp_restrict _ h _).trans (torsor_restrict_torsor f g _ h₁ h₂))

variable {e : GlobalCut C.operation} (h : d.1 ≤ e.1.lift (GlobalChain.Hom.comp f g).operation)
  (h₁ : d.1 ≤ d'.1.lift f.operation) (h₂ : d'.1 ≤ e.1.lift g.operation)

/-- Successive maps of the bundles at cuts, projected to the chain. -/
theorem cutTorsor_cutTorsor_fst : ((cutTorsor g h₂).hom ≫ (cutTorsor f h₁).hom) ≫
      (A.torsor d.1).pullbackFst (d.1.wholeCurve A.points d.2) =
    (C.torsor e.1).pullbackFst (e.1.wholeCurve C.points e.2) ≫
      ((g.torsor e.1).hom ≫ (B.restrict h₂).hom) ≫ (f.torsor d'.1).hom ≫ (A.restrict h₁).hom := by
  rw [Category.assoc, cutTorsor_fst, ← Category.assoc, cutTorsor_fst, Category.assoc]

/-- Successive maps of the bundles at cuts, projected to the curve. -/
theorem cutTorsor_comp_proj :
    (cutTorsor (GlobalChain.Hom.comp f g) h).hom ≫ (cutWhole A d).proj =
      ((cutTorsor g h₂).hom ≫ (cutTorsor f h₁).hom) ≫ (cutWhole A d).proj := by
  refine (cutTorsor (GlobalChain.Hom.comp f g) h).isPullback.w.trans
    ((congrArg (_ ≫ ·) ?_).trans ((cutTorsor g h₂).comp (cutTorsor f h₁)).isPullback.w.symm)
  rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp]
  rfl

/-- Composites give composites. -/
theorem cutTorsor_comp : (cutTorsor (GlobalChain.Hom.comp f g) h).hom =
    (cutTorsor g h₂).hom ≫ (cutTorsor f h₁).hom :=
  ((A.torsor d.1).isPullback_pullbackFst _).hom_ext
    ((cutTorsor_fst (GlobalChain.Hom.comp f g) h).trans ((congrArg (_ ≫ ·)
      (comp_torsor_restrict f g h h₁ h₂)).trans (cutTorsor_cutTorsor_fst f g h₁ h₂).symm))
    (cutTorsor_comp_proj f g h h₁ h₂)

end Comp

/-- The map of the bundles at a node and one under its lift. -/
def nodeTorsor (f : GlobalChain.Hom A B) (hN : N ≤ N'.lift f.operation) :
    MapOver (GlobalChain.liftDomain f.operation f.map f.points_eq N' ≫
      GlobalNode.restrictDomain A.points hN) (B.torsor N') (A.torsor N) :=
  (f.torsor N').compOver (A.restrict hN) rfl

theorem nodeTorsor_hom (f : GlobalChain.Hom A B) (hN : N ≤ N'.lift f.operation) :
    (nodeTorsor f hN).hom = (f.torsor N').hom ≫ (A.restrict hN).hom :=
  rfl

/-- The maps of parts of the curve lie over that of the test schemes. -/
theorem liftDomain_nodeι (f : GlobalChain.Hom A B) (hN : N ≤ N'.lift f.operation) :
    (GlobalChain.liftDomain f.operation f.map f.points_eq N' ≫
        GlobalNode.restrictDomain A.points hN) ≫ nodeι A.points N =
      nodeι B.points N' ≫ X ◁ testHom f.map := by
  rw [Category.assoc, restrictDomain_nodeι, GlobalChain.liftDomain, GlobalNode.domainHom_ι]

/-- The map from a node through the cut of the part, projected to the chain. -/
theorem nodeToCut_cutTorsor_fst (f : GlobalChain.Hom A B) (hd' : d'.1 ≤ N')
    (hf : d.1 ≤ d'.1.lift f.operation) :
    ((nodeToCut hd').hom ≫ (cutTorsor f hf).hom) ≫
        (A.torsor d.1).pullbackFst (d.1.wholeCurve A.points d.2) =
      (B.restrict hd').hom ≫ (f.torsor d'.1).hom ≫ (A.restrict hf).hom := by
  rw [Category.assoc, cutTorsor_fst, ← Category.assoc, nodeToCut_fst]

/-- The map from a node through that of the whole, projected to the chain. -/
theorem nodeTorsor_nodeToCut_fst (f : GlobalChain.Hom A B) (hd : d.1 ≤ N)
    (hN : N ≤ N'.lift f.operation) :
    ((nodeTorsor f hN).hom ≫ (nodeToCut hd).hom) ≫
        (A.torsor d.1).pullbackFst (d.1.wholeCurve A.points d.2) =
      (nodeTorsor f hN).hom ≫ (A.restrict hd).hom := by
  rw [Category.assoc, nodeToCut_fst]

/-- Restriction before and after a morphism of chains. -/
theorem nodeTorsor_restrict (f : GlobalChain.Hom A B) (hd : d.1 ≤ N) (hd' : d'.1 ≤ N')
    (hf : d.1 ≤ d'.1.lift f.operation) (hN : N ≤ N'.lift f.operation) :
    (nodeTorsor f hN).hom ≫ (A.restrict hd).hom =
      (B.restrict hd').hom ≫ (f.torsor d'.1).hom ≫ (A.restrict hf).hom := by
  rw [← Category.assoc, f.naturality hd', nodeTorsor_hom, Category.assoc,
    Category.assoc, A.restrict_trans, A.restrict_trans]

/-- The bases of the maps from a node to the cuts under it. -/
theorem nodeToCut_cutTorsor_proj (f : GlobalChain.Hom A B) (hd : d.1 ≤ N) (hd' : d'.1 ≤ N')
    (hf : d.1 ≤ d'.1.lift f.operation) (hN : N ≤ N'.lift f.operation) :
    ((nodeToCut hd').hom ≫ (cutTorsor f hf).hom) ≫ (cutWhole A d).proj =
      ((nodeTorsor f hN).hom ≫ (nodeToCut hd).hom) ≫ (cutWhole A d).proj := by
  have h₁ := ((nodeToCut hd').comp (cutTorsor f hf)).isPullback.w
  have h₂ := ((nodeTorsor f hN).comp (nodeToCut hd)).isPullback.w
  exact h₁.trans ((congrArg (_ ≫ ·) (liftDomain_nodeι f hN).symm).trans h₂.symm)

/-- The maps from a node to the cuts under it are natural. -/
theorem nodeToCut_cutTorsor (f : GlobalChain.Hom A B) (hd : d.1 ≤ N) (hd' : d'.1 ≤ N')
    (hf : d.1 ≤ d'.1.lift f.operation) (hN : N ≤ N'.lift f.operation) :
    (nodeToCut hd').hom ≫ (cutTorsor f hf).hom = (nodeTorsor f hN).hom ≫ (nodeToCut hd).hom :=
  ((A.torsor d.1).isPullback_pullbackFst _).hom_ext
    ((nodeToCut_cutTorsor_fst f hd' hf).trans ((nodeTorsor_restrict f hd hd' hf hN).symm.trans
      (nodeTorsor_nodeToCut_fst f hd hN).symm)) (nodeToCut_cutTorsor_proj f hd hd' hf hN)

/-- **The map of points of the Hecke stack** of a morphism of chains. -/
def chainPointMap (f : GlobalChain.Hom A B) (hd : d.1 ≤ N) (hc : c.1 ≤ N)
    (hl : N.punctured ⊆ Set.range l) (hd' : d'.1 ≤ N') (hc' : c'.1 ≤ N')
    (hl' : N'.punctured ⊆ Set.range l') (ed : d.1 ≤ d'.1.lift f.operation)
    (ec : c.1 ≤ c'.1.lift f.operation) (eN : N ≤ N'.lift f.operation)
    (el : ∀ i, l i = ModuleOperation.labelMap f.operation (l' i)) :
    chainPoint hd hc hl ⟶ chainPoint hd' hc' hl' :=
  commonPointMap f.map
    (fun i => (f.points_eq (l' i)).trans
      (congrArg (fun j => testHom f.map ≫ A.points j) (el i).symm))
    (nodeTorsor f eN) (cutTorsor f ed) (cutTorsor f ec) (liftDomain_nodeι f eN)
    (nodeToCut_cutTorsor f hd hd' ed eN) (nodeToCut_cutTorsor f hc hc' ec eN)

/-- The identity gives the identity. -/
theorem chainPointMap_id (hd : d.1 ≤ N) (hc : c.1 ≤ N) (hl : N.punctured ⊆ Set.range l)
    (ed : d.1 ≤ d.1.lift (GlobalChain.Hom.id A).operation)
    (ec : c.1 ≤ c.1.lift (GlobalChain.Hom.id A).operation)
    (eN : N ≤ N.lift (GlobalChain.Hom.id A).operation)
    (el : ∀ i, l i = ModuleOperation.labelMap (GlobalChain.Hom.id A).operation (l i)) :
    chainPointMap (GlobalChain.Hom.id A) hd hc hl hd hc hl ed ec eN el = 𝟙 (chainPoint hd hc hl) :=
  commonPointMap_id (cutTorsor_id A d ed) (cutTorsor_id A c ec)

/-- Composites give composites. -/
theorem chainPointMap_comp {C : GlobalChain.{u, u + 1} X G} (f : GlobalChain.Hom A B)
    (g : GlobalChain.Hom B C) {d'' c'' : GlobalCut C.operation} {N'' : GlobalNode C.operation}
    {l'' : ι → Fin C.operation.tgt.size} (hd : d.1 ≤ N) (hc : c.1 ≤ N)
    (hl : N.punctured ⊆ Set.range l) (hd' : d'.1 ≤ N') (hc' : c'.1 ≤ N')
    (hl' : N'.punctured ⊆ Set.range l') (hd'' : d''.1 ≤ N'') (hc'' : c''.1 ≤ N'')
    (hl'' : N''.punctured ⊆ Set.range l'') (ed : d.1 ≤ d'.1.lift f.operation)
    (ec : c.1 ≤ c'.1.lift f.operation) (eN : N ≤ N'.lift f.operation)
    (el : ∀ i, l i = ModuleOperation.labelMap f.operation (l' i))
    (ed' : d'.1 ≤ d''.1.lift g.operation) (ec' : c'.1 ≤ c''.1.lift g.operation)
    (eN' : N' ≤ N''.lift g.operation)
    (el' : ∀ i, l' i = ModuleOperation.labelMap g.operation (l'' i))
    (ed'' : d.1 ≤ d''.1.lift (GlobalChain.Hom.comp f g).operation)
    (ec'' : c.1 ≤ c''.1.lift (GlobalChain.Hom.comp f g).operation)
    (eN'' : N ≤ N''.lift (GlobalChain.Hom.comp f g).operation)
    (el'' : ∀ i, l i = ModuleOperation.labelMap (GlobalChain.Hom.comp f g).operation (l'' i)) :
    chainPointMap (GlobalChain.Hom.comp f g) hd hc hl hd'' hc'' hl'' ed'' ec'' eN'' el'' =
      chainPointMap f hd hc hl hd' hc' hl' ed ec eN el ≫
        chainPointMap g hd' hc' hl' hd'' hc'' hl'' ed' ec' eN' el' :=
  commonPointMap_comp (φ'' := (GlobalChain.Hom.comp f g).map) rfl
    (cutTorsor_comp f g ed'' ed ed') (cutTorsor_comp f g ec'' ec ec')

end Chain

end SatakeTheory.HeckeKernel

end
