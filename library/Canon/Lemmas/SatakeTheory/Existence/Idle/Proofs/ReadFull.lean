import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepCuts
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.ReadFibres

/-!
# The chains read over another operation

When every node of an operation is read from a second one with the same output, reading chains is
fully faithful, over all algebras: maps of bundles are determined where all labels are punctured.
When the nodes are also read back, the chains over the second operation that are read are those
whose bundles at any two nodes read as one agree.  So inserting an idle step identifies the chains
with those whose new step is trivial.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.exists_readMap_eq`, `SatakeTheory.eq_of_readMap_eq`: maps of chains.
* `SatakeTheory.exists_readChain_hom`: chains read back.
* `SatakeTheory.bijective_map_readFibre`, `SatakeTheory.exists_readFibre_hom`: over an operation.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.LoopFamilies
open LanglandsStatement.FactorisationOperation (labelMap colour)
open LanglandsStatement.ChainPoint (functionsTestHom_comp functionsTestHom_congr liftDiscHom)
open AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory

section Maps

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)} {YA YB : FactorisationOperad.{w}}
  {hA : YA ⟶ A.operation.tgt} {hB : YB ⟶ B.operation.tgt}
  {rA : NodeReading A.operation hA} {rB : NodeReading B.operation hB}
  {f : otherOperation A.operation hA ⟶ otherOperation B.operation hB}

/-- **Every map of chains read over other operations is read**, when all nodes are read and lifts of
nodes read are read from lifts. -/
theorem exists_readMap_eq (hr : ∀ m, ∃ n, rB.node n = m) {o : A.operation ⟶ B.operation}
    (hf : rA.Follows rB f o) (hl : ∀ n, (rB.node n).lift o ≤ rA.node (n.lift f))
    (g : ChainPoint.Hom (readChain A rA) (readChain B rB)) (hg : g.operation = f) :
    ∃ (φ : ChainPoint.Hom A B) (ho : φ.operation = o), readMap φ (ho ▸ hf) = g := by
  subst hg
  have hp : ∀ i, B.points i = testHom g.map ≫ A.points (labelMap o i) := fun i =>
    (g.points_eq i).trans (congrArg (fun j => testHom g.map ≫ A.points j) (hf.labelMap_eq i))
  by_cases h' : (colour B.operation).isHecke = true
  swap
  · refine ⟨⟨o, g.map, hp, fun n => absurd n.isHecke h', fun {n} _ _ => absurd n.isHecke h'⟩, rfl,
      ChainPoint.Hom.ext' rfl rfl fun n => absurd n.isHecke h'⟩
  -- the map at a node read
  have key : ∀ m, ∃ n, ∃ _ : rB.node n = m,
      ∃ t : MapOver (functionsTestHom X (liftDiscHom o g.map hp m)) (B.torsor m)
        (A.torsor (m.lift o)), ∀ h₁ : rB.node n ≤ m, ∀ h₂ : m.lift o ≤ rA.node (n.lift g.operation),
          t.hom = (B.restrict h₁).hom ≫ (g.torsor n).hom ≫ (A.restrict h₂).hom := by
    intro m
    obtain ⟨n, rfl⟩ := hr m
    exact ⟨n, rfl, (g.torsor n).compOver (A.restrict (hl n))
      (functionsTestHom_comp (ChainNode.discHom A.disjoint (hl n))
        (liftDiscHom (A := readChain A rA) (B := readChain B rB) _ g.map g.points_eq n) _
        (Category.id_comp _)), fun h₁ h₂ => by
          rw [B.restrict_refl, Category.id_comp]; rfl⟩
  choose s hs t ht using key
  -- restriction moves the nodes read
  have nat : ∀ {n n' : ChainNode (otherOperation B.operation hB)} (h : n ≤ n')
      {m : ChainNode B.operation} {a : ChainNode A.operation} (h₁ : rB.node n' ≤ m)
      (h₂ : a ≤ rA.node (n.lift g.operation)),
      (B.restrict ((rB.node_mono h).trans h₁)).hom ≫ (g.torsor n).hom ≫ (A.restrict h₂).hom =
        (B.restrict h₁).hom ≫ (g.torsor n').hom ≫
          (A.restrict (h₂.trans (rA.node_mono (ChainNode.lift_monotone _ h)))).hom := by
    intro n n' h m a h₁ h₂
    rw [← B.restrict_trans (rB.node_mono h) h₁, Category.assoc,
      ← A.restrict_trans h₂ (rA.node_mono (ChainNode.lift_monotone _ h))]
    refine congrArg ((B.restrict h₁).hom ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (A.restrict h₂).hom) (g.naturality h)).trans (Category.assoc _ _ _))
  have hst : ∀ {n : ChainNode (otherOperation B.operation hB)}, n.support = Set.univ →
      n ≤ s (topNode h') := fun {n} hn =>
    have hj : ∀ j, j ∈ (s (topNode h')).punctured := fun j =>
      (congrArg ChainNode.punctured (hs (topNode h'))).ge (Set.mem_univ j)
    ⟨hn ▸ Set.subset_univ _, fun j _ _ => hj j, fun _ _ j _ _ => hj j⟩
  have hl' : ∀ m, m.lift o ≤ rA.node ((s m).lift g.operation) := fun m => by
    have h := hl (s m)
    rwa [hs m] at h
  obtain ⟨φ, rfl, hm, hφ⟩ := exists_chainHom_of_cuts h' o g.map hp (t (topNode h'))
    (fun c => t (aroundAll c ∅)) fun c => by
      rw [ht (aroundAll c ∅) (hs _).le (hl' _), ht (topNode h') (hs _).le (hl' _), ← Category.assoc,
        B.restrict_trans, Category.assoc, Category.assoc, A.restrict_trans]
      exact nat (hst (congrArg ChainNode.support (hs (aroundAll c ∅)))) (hs _).le (hl' _)
  refine ⟨φ, rfl, chainHom_ext_top (A := readChain A rA) (B := readChain B rB) h' rfl hm ?_⟩
  refine (ChainPoint.comp_restrict_self (A := readChain A rA) _ _).trans ?_
  let n : ChainNode (otherOperation B.operation hB) := topNode h'
  have h₁ : topNode h' ≤ rB.node n :=
    ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩
  have h₂ : rA.node (n.lift g.operation) ≤ (topNode h').lift φ.operation :=
    (hf.node_lift_le n).trans (ChainNode.lift_monotone _ (le_topNode h' (rB.node n) Set.univ))
  have e : (φ.torsor (rB.node n)).hom ≫ (A.restrict (hf.node_lift_le n)).hom =
      (B.restrict h₁).hom ≫ (t (topNode h')).hom ≫ (A.restrict h₂).hom := by
    rw [← A.restrict_trans h₂ (ChainNode.lift_monotone _ h₁), ← Category.assoc, ← φ.naturality h₁,
      Category.assoc]
    exact congrArg (fun x => (B.restrict h₁).hom ≫ x ≫ (A.restrict h₂).hom)
      ((ChainPoint.comp_restrict_self _ _).symm.trans hφ)
  have e' := nat (n := n) (hst rfl) ((hs _).le.trans h₁) (le_refl _)
  refine e.trans ?_
  rw [ht (topNode h') (hs _).le (hl' _), Category.assoc, Category.assoc, A.restrict_trans,
    ← Category.assoc, B.restrict_trans]
  exact e'.symm.trans ((congrArg (· ≫ _) (B.restrict_refl _)).trans ((Category.id_comp _).trans
    (ChainPoint.comp_restrict_self (A := readChain A rA) (g.torsor n).hom (le_refl _))))

omit [IsAlgClosed k] in
/-- **Maps of chains read over other operations are determined there**, when all nodes are read and
lifts of nodes read are read from lifts. -/
theorem eq_of_readMap_eq (hr : ∀ m, ∃ n, rB.node n = m) {g g' : ChainPoint.Hom A B}
    (ho : g.operation = g'.operation) (hf : rA.Follows rB f g.operation)
    (hl : ∀ n, (rB.node n).lift g.operation ≤ rA.node (n.lift f))
    (h : readMap g hf = readMap g' (ho ▸ hf)) : g = g' := by
  obtain ⟨o, a, hp, t, ht⟩ := g
  obtain ⟨o', a', hp', t', ht'⟩ := g'
  dsimp only at ho
  subst ho
  obtain rfl : a = a' := congrArg ChainPoint.Hom.map h
  refine ChainPoint.Hom.ext' rfl rfl fun m => (ChainPoint.comp_restrict_self _ _).trans ?_
  obtain ⟨n, rfl⟩ := hr m
  have key : ∀ {p q : ChainPoint.Hom (readChain A rA) (readChain B rB)} (e : p = q)
      (e' : n.lift q.operation ≤ n.lift p.operation),
      (p.torsor n).hom ≫ ((readChain A rA).restrict e').hom = (q.torsor n).hom := by
    rintro p _ rfl e'
    exact ChainPoint.comp_restrict_self _ _
  have e : (t (rB.node n)).hom ≫ (A.restrict (hf.node_lift_le n)).hom =
      (t' (rB.node n)).hom ≫ (A.restrict (hf.node_lift_le n)).hom :=
    (ChainPoint.comp_restrict_self (A := readChain A rA) _ _).symm.trans (key h (le_refl _))
  have cancel : ∀ x : (B.torsor (rB.node n)).tot ⟶ (A.torsor ((rB.node n).lift o)).tot,
      (x ≫ (A.restrict (hf.node_lift_le n)).hom) ≫ (A.restrict (hl n)).hom = x := fun x =>
    (ChainPoint.comp_restrict _ _ _).trans (ChainPoint.comp_restrict_self _ _)
  rw [← cancel (t _).hom, e, cancel]

/-- **A chain whose bundles at nodes read as one agree is read back**: reading it over another
operation and back gives it. -/
theorem exists_readChain_hom (W : ChainPoint.{u, w} X (hopfGroup k H)) {Y : FactorisationOperad.{w}}
    {h : Y ⟶ W.operation.tgt} (s : NodeReading W.operation h)
    (r : NodeReading (otherOperation W.operation h) W.operation.hom)
    (hs : ∀ m, r.node (s.node m) = m)
    (hw : ∀ n n' : ChainNode W.operation, r.inputs n = r.inputs n' → UnitLocus.CutsExtend W n n') :
    ∃ f : ChainPoint.Hom (readChain (readChain W s) r) W, f.operation = 𝟙 W.operation ∧
      f.map = 𝟙 W.algebra := by
  have hp : ∀ i, W.points i = testHom (𝟙 W.algebra) ≫ W.points (labelMap (𝟙 W.operation) i) :=
    (ChainPoint.Hom.id W).points_eq
  by_cases h' : (colour W.operation).isHecke = true
  swap
  · exact ⟨⟨𝟙 W.operation, 𝟙 _, hp, fun n => absurd n.isHecke h',
      fun {n} _ _ => absurd n.isHecke h'⟩, rfl, rfl⟩
  have hn : ∀ n : ChainNode W.operation, s.node (r.node (n.lift (𝟙 _))) ≤ s.node (r.node n) :=
    fun n => s.node_mono (r.node_mono (ChainNode.lift_id n).le)
  have ht : ∀ c : ChainNode W.operation, ∃ t : MapOver (functionsTestHom X
      (liftDiscHom (A := readChain (readChain W s) r) (B := W) (𝟙 _) (𝟙 _) hp (aroundAll c ∅)))
      (W.torsor (aroundAll c ∅)) (W.torsor (s.node (r.node ((aroundAll c ∅).lift (𝟙 _))))),
      ∀ h₁, (W.restrict (le_topNode h' c ∅)).hom ≫ t.hom = (W.restrict h₁).hom := by
    intro c
    obtain ⟨d, hd, t, ht⟩ := hw (aroundAll c ∅) (s.node (r.node (aroundAll c ∅)))
      (congrArg ChainNode.inputs (hs (r.node (aroundAll c ∅)))).symm
    exact ⟨t.compOver (W.restrict (hn (aroundAll c ∅))) (functionsTestHom_comp
      (ChainNode.discHom W.disjoint (hn (aroundAll c ∅))) d _
        (by rw [hd]; exact Category.id_comp _)), fun h₁ =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht).trans (W.restrict_trans _ _))⟩
  choose t ht using ht
  have htop : s.node (r.node ((topNode h').lift (𝟙 _))) ≤ topNode h' :=
    (hn _).trans (le_topNode h' (s.node (r.node (topNode h'))) Set.univ)
  obtain ⟨f, hf, hm, -⟩ := exists_chainHom_of_cuts (A := readChain (readChain W s) r) h' (𝟙 _)
    (𝟙 _) hp ((W.restrict htop).compOver (MapOver.idMap _ rfl) ((Category.comp_id _).trans
      (functionsTestHom_congr rfl))) t fun c => by
        refine (ht c ((s.node_mono (r.node_mono (ChainNode.lift_monotone (𝟙 W.operation)
          (le_topNode h' c ∅)))).trans htop)).trans ?_
        exact ((congrArg (· ≫ _) (Category.comp_id (W.restrict htop).hom)).trans
          (W.restrict_trans _ htop)).symm
  exact ⟨f, hf, hm⟩

end Maps

section Readings

variable {ρ : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  (r : NodeReading ρ h)

variable {r} in
/-- Every node is read also for an equal operation. -/
theorem NodeReading.exists_node_cast (hr : ∀ m, ∃ n, r.node n = m)
    {σ : FactorisationOperation.{u + 1}} (e : ρ = σ) (m : ChainNode σ) :
    ∃ n, (r.cast e).node n = m := by
  subst e
  exact hr m

/-- Along equalities of operations lifts of nodes read are read from lifts. -/
theorem NodeReading.lift_node_cast_le {σ τ : FactorisationOperation.{u + 1}} (e : ρ = σ)
    (e' : ρ = τ) (n : ChainNode (otherOperation τ (castHom e' h))) :
    ((r.cast e').node n).lift (eqToHom (e.symm.trans e')) ≤ (r.cast e).node (n.lift
      (eqToHom ((otherOperation_castHom e h).trans (otherOperation_castHom e' h).symm))) := by
  subst e e'
  exact (ChainNode.lift_id (r.node n)).le.trans (r.node_mono (ChainNode.lift_id n).ge)

end Readings

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  {ρ : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  (r : NodeReading ρ h)

/-- **Reading chains is fully faithful** when every node is read. -/
theorem bijective_map_readFibre (hr : ∀ m, ∃ n, r.node n = m) (A B : ChainFibre k H X ρ) :
    Function.Bijective ((readFibre hC hC' r).map : (A ⟶ B) → _) := by
  constructor
  · intro φ φ' e
    exact Subtype.ext (eq_of_readMap_eq (NodeReading.exists_node_cast hr B.2.symm)
      ((chainFibre_hom_operation φ).trans (chainFibre_hom_operation φ').symm) (follows_fibre r φ)
      (fun n => by
        rw [chainFibre_hom_operation φ]
        exact r.lift_node_cast_le A.2.symm B.2.symm n) (congrArg Subtype.val e))
  · intro ψ
    obtain ⟨φ, ho, e⟩ := exists_readMap_eq (NodeReading.exists_node_cast hr B.2.symm)
      (rA := r.cast A.2.symm) (o := eqToHom (A.2.trans B.2.symm))
      (f := eqToHom (otherOperation_fibre A B h)) ((NodeReading.Follows.id r).cast A.2.symm
        B.2.symm (eqToHom_eq_comp _ _ _) (eqToHom_eq_comp _ _ _))
      (r.lift_node_cast_le A.2.symm B.2.symm) ψ.1 (chainFibre_hom_operation ψ)
    exact ⟨⟨φ, IsHomLift.of_fac' _ _ _ A.2 B.2 (ho.trans (eqToHom_eq_comp _ _ _))⟩, Subtype.ext e⟩

/-- **Chains whose bundles at nodes read as one agree are read**, when the nodes are read back. -/
theorem exists_readFibre_hom (s : NodeReading (otherOperation ρ h) ρ.hom)
    (hs : ∀ m : ChainNode ρ, r.node (s.node m) = m) (w : ChainFibre k H X (otherOperation ρ h))
    (hw : ∀ n n', r.inputs n = r.inputs n' →
      UnitLocus.CutsExtend w.1 (nodeAt w.2.symm n) (nodeAt w.2.symm n')) :
    ∃ (A : ChainFibre k H X ρ) (f : (readFibre hC hC' r).obj A ⟶ w),
      IsMapOver (chainBase k H X) (𝟙 (otherOperation ρ h)) f.1 := by
  obtain ⟨⟨τ, R, x, hx, t, res, h₁, h₂⟩, e⟩ := w
  obtain rfl : τ = otherOperation ρ h := e
  obtain ⟨f, hf, hm⟩ := exists_readChain_hom ⟨_, R, x, hx, t, res, h₁, h₂⟩ s r hs hw
  have hf' := hf.trans (eqToHom_eq_comp (a := otherOperation ρ h) (b := otherOperation ρ h)
    (c := otherOperation ρ h) rfl rfl rfl)
  exact ⟨⟨readChain ⟨_, R, x, hx, t, res, h₁, h₂⟩ s, rfl⟩,
    ⟨f, IsHomLift.of_fac' _ _ _ rfl rfl hf'⟩, rfl, rfl, rfl, Prod.ext hf' hm⟩

end SatakeTheory

end
