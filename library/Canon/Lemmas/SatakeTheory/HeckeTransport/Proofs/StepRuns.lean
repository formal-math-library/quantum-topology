import Canon.LanglandsStatement.CrossChain.Witnesses.HeckeMorphisms
import Canon.Lemmas.SatakeTheory.HeckeKernel.ChainModification

/-!
# Modifications under runs of steps on discs

A map from a chain of modifications on the curve to one on discs restricts the modification of a
bundle into a later one to a run of steps on discs.  The morphism of the local Hecke stack that it
gives commutes with maps of both chains.

## Main definitions

* `SatakeTheory.HeckeTransport.IsUnder`
* `SatakeTheory.HeckeTransport.IsStepRun`

## Main results

* `SatakeTheory.HeckeTransport.exists_isStepRun`
* `SatakeTheory.HeckeTransport.IsStepRun.comp_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsStatement LanglandsStatement.CrossRuns SatakeTheory.HeckeKernel
open LanglandsStatement.FactorisationOperation (Label labelMap)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.HeckeTransport

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι]

section Fst

variable {P Q : HeckePoint X (hopfGroup k H) (ULift.{u} ι)}

variable (P) in
/-- The first bundle on the disc in that on the curve. -/
def localFst : (HeckePoint.toLocal P).source.tot ⟶ P.source.tot :=
  P.source.pullbackFst (tupleDiscToCurve P.points)

theorem toLocalMap_localFst (m : HeckePoint.Hom P Q) :
    (HeckePoint.toLocalMap m).source.hom ≫ localFst P = localFst Q ≫ m.source.hom :=
  MapOver.restrict_hom_fst _ _ (tupleDiscMap_toCurve m.map m.points_eq)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
theorem comp_source_hom [IsProper X.hom] {L M N : LocalHeckePoint X (hopfGroup k H) ι}
    (m : LocalHeckePoint.Hom L M) (m' : LocalHeckePoint.Hom M N) :
    (LocalHeckePoint.Hom.comp m m').source.hom = m'.source.hom ≫ m.source.hom :=
  rfl

/-- Maps of bundles on discs are determined by those to the curve. -/
theorem localFst_ext {L : LocalHeckePoint X (hopfGroup k H) ι}
    {m m' : LocalHeckePoint.Hom (HeckePoint.toLocal P) L} (h : m.map = m'.map)
    {Y : Over (Spec (CommRingCat.of k))} {T : SchemeTorsor (hopfGroup k H) Y}
    {f : X ⊗ testScheme P.algebra ⟶ Y} (u : MapOver f P.source T)
    (h' : m.source.hom ≫ localFst P ≫ u.hom = m'.source.hom ≫ localFst P ≫ u.hom) :
    m.source.hom = m'.source.hom := by
  obtain ⟨φ, hx, s, t, w⟩ := m
  obtain ⟨φ', hx', s', t', w'⟩ := m'
  obtain rfl : φ = φ' := h
  have h₁ : s.compOver (MapOver.ofPullback P.source (tupleDiscToCurve P.points)) rfl =
      s'.compOver (MapOver.ofPullback P.source (tupleDiscToCurve P.points)) rfl :=
    u.hom_ext_of_comp ((Category.assoc _ _ _).trans (h'.trans (Category.assoc _ _ _).symm))
  exact congrArg MapOver.hom ((MapOver.ofPullback P.source _).hom_ext_of_comp
    (congrArg MapOver.hom h₁))

end Fst

variable {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {B B' : ColourChain.{u, u + 1} X (hopfGroup k H)} {d c : GlobalCut A.operation}
  {N : GlobalNode A.operation}
  {l : ULift.{u} ι → Fin A.operation.tgt.size}
  {hd : d.1 ≤ N} {hc : c.1 ≤ N} {hl : N.punctured ⊆ Set.range l}

variable (hd hc hl) in
/-- The first bundle of the modification of a chain in that of the chain. -/
def chainFst : MapOver (d.1.wholeCurve A.points d.2) (chainPoint hd hc hl).source (A.torsor d.1) :=
  .ofPullback (A.torsor d.1) (d.1.wholeCurve A.points d.2)

omit [IsAlgClosed k] in
theorem chainPointMap_chainFst {d' c' : GlobalCut A'.operation} {N' : GlobalNode A'.operation}
    {l' : ULift.{u} ι → Fin A'.operation.tgt.size} (g : GlobalChain.Hom A A')
    {hd' : d'.1 ≤ N'} {hc' : c'.1 ≤ N'} {hl' : N'.punctured ⊆ Set.range l'}
    (ed : d.1 ≤ d'.1.lift g.operation) (ec : c.1 ≤ c'.1.lift g.operation)
    (eN : N ≤ N'.lift g.operation) (el : ∀ i, l i = ModuleOperation.labelMap g.operation (l' i)) :
    (HeckePoint.Hom.source (chainPointMap g hd hc hl hd' hc' hl' ed ec eN el)).hom ≫
        (chainFst hd hc hl).hom =
      (chainFst hd' hc' hl').hom ≫ (g.torsor d'.1).hom ≫ (A.restrict ed).hom :=
  cutTorsor_fst g ed

theorem comp_left {C : Type*} [Category C] {a b c d e z x y : C} {m : a ⟶ b} {r : b ⟶ c} {p : c ⟶ d}
    {p' : b ⟶ e} {v : e ⟶ d} {q : d ⟶ z} {q' : e ⟶ x} {t : x ⟶ z} {w : a ⟶ y} {w' : y ⟶ x}
    (h₁ : r ≫ p = p' ≫ v) (h₂ : v ≫ q = q' ≫ t) (h₃ : m ≫ p' ≫ q' = w ≫ w') :
    (m ≫ r) ≫ p ≫ q = w ≫ w' ≫ t := by
  rw [Category.assoc, reassoc_of% h₁, h₂, reassoc_of% h₃]

section Run

variable {D : RootSet B.chain.operation}
  {j : ι → Label (ColourOperation.toFactorisation.obj B.operation)} (f : CrossChain A B)
  (hj : Set.range (fun i => B.label (j i)) = D.labels)

/-- The cuts `d` and `c` and the labels `l` of a chain on the curve are those under a run of steps
on discs, and the node `N` is the part of the curve off these labels. -/
structure IsUnder (o : CrossMap A.operation B.operation) (D : RootSet B.chain.operation)
    (j : ι → Label (ColourOperation.toFactorisation.obj B.operation))
    (d c : GlobalCut A.operation) (N : GlobalNode A.operation)
    (l : ULift.{u} ι → Fin A.operation.tgt.size) : Prop where
  before : o.lift (B.node D.before) = d.1
  after : o.lift (B.node D.after) = c.1
  le_off : N ≤ o.lift (B.node (D.after.offPoints D.labels))
  off_le : o.lift (B.node (D.after.offPoints D.labels)) ≤ N
  label : ∀ i, o.labelMap (j i) = l ⟨i⟩

variable (hd hc hl) in
/-- A morphism of the local Hecke stack from the modification of a chain on the curve to that of a
run on discs, at given labels, is that of a map of chains. -/
structure IsStepRun {b : ι → Label B.chain.operation} (hb : Set.range b = D.labels)
    (m : LocalHeckePoint.Hom (HeckePoint.toLocal (chainPoint hd hc hl))
      (B.chain.runPoint D b hb)) : Prop where
  map : m.map = f.map
  source (h : d.1 ≤ f.operation.lift (B.node D.before)) :
    m.source.hom ≫ localFst (chainPoint hd hc hl) ≫ (chainFst hd hc hl).hom =
      (tupleToNode (C := B.chain) (n := D.before) hb (Set.image_empty _)).hom ≫
        (f.restriction D.before).torsor.hom ≫ (A.restrict h).hom

theorem exists_hom_commonPoint_under {v : graphsComplement (pointsUnder f.operation j) ⟶
      (f.operation.lift (B.node (D.after.offPoints D.labels))).domain A.points}
    (hs : v ≫ LanglandsSpectral.domainι A.points _ =
      graphsComplementι (pointsUnder f.operation j)) :
    ∃ m : LocalHeckePoint.Hom (HeckePoint.toLocal (commonPoint
        (toWhole f.operation rfl (before_le f.operation D))
        (toWhole f.operation rfl (after_le f.operation D)) v hs hs))
      (B.chain.runPoint D (fun i => B.label (j i)) hj),
      m.map = f.map ∧ m.source.hom ≫ (MapOver.ofPullback (wholeUnder f.operation D.before rfl)
        (tupleDiscToCurve (pointsUnder f.operation j))).hom =
          (tupleToNode (C := B.chain) (n := D.before) hj (Set.image_empty _)).hom ≫
            (nodeToWhole f D.before rfl).hom := by
  obtain rfl : v = offUnder f.operation D hj := graphsComplement.hom_ext (by
    rw [offUnder_ι]
    exact hs)
  exact ⟨toRun f D hj, rfl, MapOver.lift_hom_fst _ _ _ rfl⟩

theorem exists_isStepRun_of_eq (h : IsUnder f.operation D j d c N l)
    (h₂ : f.operation.lift (B.node (D.after.offPoints D.labels)) = N) :
    ∃ m, IsStepRun hd hc hl f hj m := by
  obtain ⟨h₀, h₁, -, -, h₃⟩ := h
  obtain ⟨d, h₄⟩ := d
  obtain ⟨c, h₅⟩ := c
  subst h₀ h₁ h₂
  obtain rfl : (fun i : ULift.{u} ι => f.operation.labelMap (j i.down)) = l :=
    funext fun i => h₃ i.down
  obtain ⟨m, hm, hm'⟩ := exists_hom_commonPoint_under f hj (complementToNode_ι A.points hl)
  refine ⟨m, hm, fun h => ?_⟩
  have := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hm').trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (toWhole_fst f.operation rfl h))))))
  exact this

omit [IsAlgClosed k] in
/-- The identity of a chain with a restriction. -/
theorem id_torsor_restrict {n n' : GlobalNode A.operation}
    (h : n ≤ n'.lift (GlobalChain.Hom.id A).operation) (h' : n ≤ n') :
    ((GlobalChain.Hom.id A).torsor n').hom ≫ (A.restrict h).hom = (A.restrict h').hom :=
  A.restrict_trans h (GlobalNode.lift_id n').le

omit [IsAlgClosed k] in
theorem map_chainPointMap {d' c' : GlobalCut A'.operation} {N' : GlobalNode A'.operation}
    {l' : ULift.{u} ι → Fin A'.operation.tgt.size} (g : GlobalChain.Hom A A')
    {hd' : d'.1 ≤ N'} {hc' : c'.1 ≤ N'} {hl' : N'.punctured ⊆ Set.range l'}
    (ed : d.1 ≤ d'.1.lift g.operation) (ec : c.1 ≤ c'.1.lift g.operation)
    (eN : N ≤ N'.lift g.operation) (el : ∀ i, l i = ModuleOperation.labelMap g.operation (l' i)) :
    HeckePoint.Hom.map (chainPointMap g hd hc hl hd' hc' hl' ed ec eN el) = g.map :=
  rfl

omit [IsAlgClosed k] in
/-- The modification of two bundles of a chain does not depend on the part where they agree. -/
theorem exists_chainPoint_hom {N' : GlobalNode A.operation} (hN : N ≤ N') (hd' : d.1 ≤ N')
    (hc' : c.1 ≤ N') (hl' : N'.punctured ⊆ Set.range l) :
    ∃ g : HeckePoint.Hom (chainPoint hd hc hl) (chainPoint hd' hc' hl'),
      HeckePoint.Hom.map g = 𝟙 A.algebra ∧
        (HeckePoint.Hom.source g).hom ≫ (chainFst hd hc hl).hom = (chainFst hd' hc' hl').hom := by
  have id_le (n : GlobalNode A.operation) : n ≤ n.lift (GlobalChain.Hom.id A).operation :=
    (GlobalNode.lift_id n).ge
  have el (i) : l i = ModuleOperation.labelMap (GlobalChain.Hom.id A).operation (l i) := rfl
  have eN := hN.trans (id_le _)
  refine ⟨chainPointMap (GlobalChain.Hom.id A) hd hc hl hd' hc' hl' (id_le _) (id_le _)
    eN el, map_chainPointMap (GlobalChain.Hom.id A) (id_le _) (id_le _) eN el, ?_⟩
  refine (chainPointMap_chainFst (GlobalChain.Hom.id A) (id_le _) (id_le _) eN el).trans ?_
  exact (congrArg (_ ≫ ·) ((id_torsor_restrict (id_le d.1) le_rfl).trans
    (A.restrict_refl d.1))).trans (Category.comp_id _)

/-- **A map of chains from the curve to discs gives a morphism of the local Hecke stack.** -/
theorem exists_isStepRun (h : IsUnder f.operation D j d c N l) :
    ∃ m, IsStepRun hd hc hl f hj m := by
  have hd' := hd.trans h.le_off
  have hc' := hc.trans h.le_off
  have hl' := h.off_le.1.trans hl
  obtain ⟨m, hm, hm'⟩ := exists_isStepRun_of_eq (hd := hd') (hc := hc') (hl := hl') f hj
    ⟨h.before, h.after, le_rfl, le_rfl, h.label⟩ rfl
  obtain ⟨g, hg, hg'⟩ := exists_chainPoint_hom (hd := hd) (hc := hc) (hl := hl) h.le_off hd' hc' hl'
  refine ⟨LocalHeckePoint.Hom.comp (HeckePoint.toLocalMap g) m, ?_, fun h₀ => ?_⟩
  · have h₁ : (LocalHeckePoint.Hom.comp (HeckePoint.toLocalMap g) m).map =
        HeckePoint.Hom.map g ≫ m.map := rfl
    rw [h₁, hg, hm]
    exact Category.id_comp _
  · have h₁ := comp_left (toLocalMap_localFst g) (hg'.trans (Category.comp_id _).symm) (hm' h₀)
    rw [comp_source_hom]
    exact h₁.trans (congrArg (_ ≫ ·) (Category.comp_id _))

end Run

section Square

theorem comp_square {C : Type*} [Category C] {a b c d e z : C} {T : a ⟶ b} {r : b ⟶ c} {s : c ⟶ z}
    {t : z ⟶ e} {v : b ⟶ d} {w : d ⟶ z} {x : d ⟶ e} (h : r ≫ s = v ≫ w) (h' : w ≫ t = x) :
    (T ≫ r) ≫ s ≫ t = (T ≫ v) ≫ x := by
  rw [Category.assoc, reassoc_of% h, h', Category.assoc]

theorem comp_square' {C : Type*} [Category C] {a b c d e z : C} {r : a ⟶ b} {s : b ⟶ c} {t : c ⟶ z}
    {u : z ⟶ e} {v : b ⟶ d} {w : d ⟶ z} {x : d ⟶ e} (h : s ≫ t = v ≫ w) (h' : w ≫ u = x) :
    r ≫ s ≫ t ≫ u = (r ≫ v) ≫ x := by
  rw [reassoc_of% h, h', Category.assoc]

variable {D' : RootSet B'.chain.operation} {f' : CrossChain A' B'} {g : A ⟶ A'} {h : B ⟶ B'}
  {n : ChainNode B.chain.operation} {n' : ChainNode B'.chain.operation}
  {d' : GlobalNode A'.operation}

/-- A square of maps of chains at nodes over each other. -/
theorem restriction_square (f : CrossChain A B) (e : f.postcomp h = f'.precomp g)
    (hn : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    (hs : n'.support.Nonempty) {d : GlobalNode A.operation}
    (h₁ : d ≤ f.operation.lift (B.node n)) (h₂ : d' ≤ f'.operation.lift (B'.node n'))
    (ed : d ≤ d'.lift (GlobalChain.Hom.operation g)) :
    ((ChainPoint.Hom.torsor (ColourChain.Hom.chain h) n').hom ≫ (B.chain.restrict hn).hom) ≫
        (f.restriction n).torsor.hom ≫ (A.restrict h₁).hom =
      (f'.restriction n').torsor.hom ≫ (A'.restrict h₂).hom ≫ (GlobalChain.Hom.torsor g d').hom ≫
        (A.restrict ed).hom := by
  have hm := f.operation.lift_mono (B.node_mono hn) (B.node_support_nonempty (hs.image _))
  have q : d ≤ (f'.precomp g).operation.lift (B'.node n') :=
    (ed.trans (GlobalNode.lift_monotone _ h₂)).trans
      (f'.operation.lift_precomp (GlobalChain.Hom.operation g) (B'.node n')).ge
  have q' : (f'.precomp g).operation.lift (B'.node n') ≤
      (f.postcomp h).operation.lift (B'.node n') := e ▸ le_rfl
  have key := congrArg (· ≫ (A.restrict q).hom)
    (LanglandsSpectral.CrossChain.restriction_congr e n' q')
  refine (comp_square (f.naturality hn (hs.image _)) (A.restrict_trans h₁ hm)).trans (Eq.trans ?_
    (comp_square' (GlobalChain.Hom.naturality g h₂)
      (A.restrict_trans ed (GlobalNode.lift_monotone _ h₂))).symm)
  have k₁ := (GlobalChain.comp_restrict _ q q').trans (GlobalChain.comp_restrict
    ((ChainPoint.Hom.torsor (ColourChain.Hom.chain h) n').hom ≫ (f.restriction _).torsor.hom)
    (q.trans q')
    ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node n')).trans
      (congrArg f.operation.lift (ColourChain.node_lift h n').symm)).le)
  have k₂ := GlobalChain.comp_restrict
    ((f'.restriction n').torsor.hom ≫ (GlobalChain.Hom.torsor g _).hom) q
    (f'.operation.lift_precomp (GlobalChain.Hom.operation g) (B'.node n')).le
  exact k₁.symm.trans (key.trans k₂)

theorem comp_right {C : Type*} [Category C] {a b c d e z x : C} {s : a ⟶ b} {m : b ⟶ c} {p : c ⟶ d}
    {n : b ⟶ e} {q : d ⟶ z} {y : e ⟶ z} {n' : a ⟶ x} {v : x ⟶ e}
    (h₁ : s ≫ n = n' ≫ v) (h₂ : m ≫ p ≫ q = n ≫ y) :
    (s ≫ m) ≫ p ≫ q = n' ≫ v ≫ y := by
  rw [Category.assoc, h₂, reassoc_of% h₁]

section TupleMap

variable {C C' : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom C C')
  {l : ι → Label C.operation} {l' : ι → Label C'.operation} {s : Set ι} {N : ChainNode C.operation}
  {N' : ChainNode C'.operation} (hN : N ≤ N'.lift f.operation) (h : Set.range l = N.support)
  (hs : l '' s = N.punctured) (h' : Set.range l' = N'.support) (hs' : l' '' s = N'.punctured)
  (hp : ∀ i, C'.points (l' i) = testHom f.map ≫ C.points (l i))

omit [IsAlgClosed k] in
theorem tupleMap_fst : (ChainPoint.tupleMap f hN h hs h' hs' hp).hom ≫ (tupleToNode h hs).hom =
    (tupleToNode h' hs').hom ≫ (LocalHecke.nodePush f hN (ChainPoint.nodeDiscHom f hN)
      (ChainPoint.nodeDiscHom_map f hN)).hom :=
  MapOver.restrict_hom_fst _ _ (ChainPoint.tupleDiscMap_tupleHom f h hs h' hs'
    (ChainPoint.nodeDiscHom_map f hN) hp)

omit [IsAlgClosed k] in
theorem runMap_source_fst {D : RootSet C.operation} {D' : RootSet C'.operation}
    (hl : Set.range l = D.labels) (hl' : Set.range l' = D'.labels)
    (h : RootSet.IsComap f.operation D D') (e : ∀ i, l i = labelMap f.operation (l' i)) :
    (ChainPoint.runMap f hl hl' h e).source.hom ≫
        (tupleToNode (n := D.before) hl (Set.image_empty _)).hom =
      (tupleToNode (n := D'.before) hl' (Set.image_empty _)).hom ≫
        (f.torsor D'.before).hom ≫ (C.restrict h.before_le_lift).hom :=
  tupleMap_fst f h.before_le_lift hl (Set.image_empty _) hl' (Set.image_empty _)
    (ChainPoint.points_comp_eq f e)

end TupleMap

variable {d₁ c₁ : GlobalCut A'.operation} {N₁ : GlobalNode A'.operation}
  {l₁ : ULift.{u} ι → Fin A'.operation.tgt.size} {D : RootSet B.chain.operation}
  {b : ι → Label B.chain.operation} {f : CrossChain A B} {hb : Set.range b = D.labels}
  {b' : ι → Label B'.chain.operation} {hb' : Set.range b' = D'.labels}
  {hd₁ : d₁.1 ≤ N₁} {hc₁ : c₁.1 ≤ N₁} {hl₁ : N₁.punctured ⊆ Set.range l₁}
  {m : LocalHeckePoint.Hom (HeckePoint.toLocal (chainPoint hd hc hl)) (B.chain.runPoint D b hb)}
  {m' : LocalHeckePoint.Hom (HeckePoint.toLocal (chainPoint hd₁ hc₁ hl₁))
    (B'.chain.runPoint D' b' hb')}

/-- **The morphisms of the local Hecke stack of a square of maps of chains commute.** -/
theorem IsStepRun.comp_eq (hm : IsStepRun hd hc hl f hb m) (hm' : IsStepRun hd₁ hc₁ hl₁ f' hb' m')
    (e : f.postcomp h = f'.precomp g)
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (eb : ∀ i, b i = labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) (b' i))
    (ed : d.1 ≤ d₁.1.lift (GlobalChain.Hom.operation g))
    (ec : c.1 ≤ c₁.1.lift (GlobalChain.Hom.operation g))
    (eN : N ≤ N₁.lift (GlobalChain.Hom.operation g))
    (el : ∀ i, l i = ModuleOperation.labelMap (GlobalChain.Hom.operation g) (l₁ i))
    (h₁ : d.1 ≤ f.operation.lift (B.node D.before))
    (h₂ : d₁.1 ≤ f'.operation.lift (B'.node D'.before)) :
    LocalHeckePoint.Hom.comp
        (HeckePoint.toLocalMap (chainPointMap g hd hc hl hd₁ hc₁ hl₁ ed ec eN el)) m' =
      LocalHeckePoint.Hom.comp m (ChainPoint.runMap (ColourChain.Hom.chain h) hb hb' hD eb) := by
  have hmap : GlobalChain.Hom.map g ≫ m'.map =
      m.map ≫ ChainPoint.Hom.map (ColourChain.Hom.chain h) := by
    rw [hm.map, hm'.map]
    exact (congrArg CrossChain.map e).symm
  have h₃ := comp_left (toLocalMap_localFst (chainPointMap g hd hc hl hd₁ hc₁ hl₁ ed ec eN el))
    (chainPointMap_chainFst g ed ec eN el) (hm'.source h₂)
  have h₄ := comp_right (runMap_source_fst (ColourChain.Hom.chain h) hb hb' hD eb) (hm.source h₁)
  have h₅ := restriction_square f e hD.before_le_lift D'.labels_nonempty h₁ h₂ ed
  have h₆ := h₃.trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h₅.symm))
  have h₇ : (LocalHeckePoint.Hom.comp
        (HeckePoint.toLocalMap (chainPointMap g hd hc hl hd₁ hc₁ hl₁ ed ec eN el)) m').source.hom =
      (LocalHeckePoint.Hom.comp m
        (ChainPoint.runMap (ColourChain.Hom.chain h) hb hb' hD eb)).source.hom := by
    refine localFst_ext (P := chainPoint hd hc hl) hmap (chainFst hd hc hl) ?_
    rw [comp_source_hom, comp_source_hom]
    exact h₆.trans h₄.symm
  exact hom_ext_source hmap h₇

end Square

end SatakeTheory.HeckeTransport

end
