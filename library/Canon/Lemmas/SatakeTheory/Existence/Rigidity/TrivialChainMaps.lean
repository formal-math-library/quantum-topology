import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.LanglandsTheory.UnitLocus.Rigid
import Canon.Lemmas.SatakeTheory.Chains.TwistedTrivial

/-!
# Maps of chains of trivial bundles

A map of trivial bundles is translation by an element of the group over its source, the image of
the unit section.  A map of chains of trivial bundles over one operation is such an element at every
node, compatibly with restriction.  All are restrictions of the one on the disc around all labels
before all steps, where every element occurs.

## Main definitions and results

* `SatakeTheory.nodeValue`: the element at a node;
* `SatakeTheory.nodeValue_comp`: the elements of a composite;
* `SatakeTheory.translateChain`: the map of an element on the disc around all labels;
* `SatakeTheory.chainHom_eq_of_startAround`: the element there determines the map.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement InfinityCat LanglandsStatement.FactorisationOperation
  LanglandsStatement.ChainPoint.Sanity
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped MonObj

namespace SatakeTheory

section Maps

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}

/-- The element by which a map moves the unit section of a trivial bundle. -/
def unitValue (m : SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y)) :
    Y' ⟶ G :=
  lift (𝟙 Y') 1 ≫ m.hom ≫ snd Y G

/-- It determines the map. -/
theorem eq_of_unitValue_eq
    {m m' : SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y)}
    (h : unitValue m = unitValue m') : m = m' := by
  refine LanglandsTheory.mapOver_ext_of_section (lift (𝟙 Y') 1) (lift_fst _ _) ?_
  have hw : m.hom ≫ fst Y G = m'.hom ≫ fst Y G := m.isPullback.w.trans m'.isPullback.w.symm
  apply CartesianMonoidalCategory.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

theorem unitValue_translateMap (a : Y' ⟶ G) : unitValue (translateMap f a) = a := by
  change lift (𝟙 Y') 1 ≫ lift (fst Y' G ≫ f) ((fst Y' G ≫ a) * snd Y' G) ≫ snd Y G = a
  rw [lift_snd, MonObj.comp_mul, lift_fst_assoc, Category.id_comp, lift_snd, mul_one]

/-- Restriction of trivial bundles takes the element of a map to that of its restriction. -/
theorem unitValue_square {Y₁ Y₂ : Over (Spec (CommRingCat.of k))} {p : Y₂ ⟶ Y'} {p' : Y₂ ⟶ Y₁}
    {q : Y₁ ⟶ Y}
    {m : SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y)}
    {m' : SchemeTorsor.MapOver p' (SchemeTorsor.trivial G Y₂) (SchemeTorsor.trivial G Y₁)}
    (e : (trivialMap (G := G) p).hom ≫ m.hom = m'.hom ≫ (trivialMap q).hom) :
    p ≫ unitValue m = unitValue m' := by
  have h₁ : lift (𝟙 Y₂) (1 : Y₂ ⟶ G) ≫ lift (fst Y₂ G ≫ p) (snd Y₂ G) =
      p ≫ lift (𝟙 Y') (1 : Y' ⟶ G) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]
  have h₂ := congrArg (fun t => (lift (𝟙 Y₂) (1 : Y₂ ⟶ G) ≫ t) ≫ snd Y G) e
  have h₃ : (trivialMap (G := G) q).hom ≫ snd Y G = snd Y₁ G := lift_snd _ _
  have h₄ : (lift (𝟙 Y₂) (1 : Y₂ ⟶ G) ≫ (trivialMap (G := G) p).hom ≫ m.hom) ≫ snd Y G =
      p ≫ unitValue m := (congrArg (· ≫ snd Y G) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ m.hom) h₁))).trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
  have h₅ : (lift (𝟙 Y₂) (1 : Y₂ ⟶ G) ≫ m'.hom ≫ (trivialMap (G := G) q).hom) ≫ snd Y G =
      unitValue m' := (Category.assoc _ _ _).trans (congrArg (lift (𝟙 Y₂) (1 : Y₂ ⟶ G) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (m'.hom ≫ ·) h₃)))
  exact h₄.symm.trans (h₂.trans h₅)

theorem unitValue_trivialMap : unitValue (trivialMap (G := G) f) = 1 := by
  change lift (𝟙 Y') 1 ≫ lift (fst Y' G ≫ f) (snd Y' G) ≫ snd Y G = 1
  rw [lift_snd, lift_snd]

/-- The elements of a composite multiply. -/
theorem unitValue_comp {Y'' : Over (Spec (CommRingCat.of k))} {g : Y'' ⟶ Y'} {h : Y'' ⟶ Y}
    {m : SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y)}
    {m' : SchemeTorsor.MapOver g (SchemeTorsor.trivial G Y'') (SchemeTorsor.trivial G Y')}
    {n : SchemeTorsor.MapOver h (SchemeTorsor.trivial G Y'') (SchemeTorsor.trivial G Y)}
    (hg : g ≫ f = h) (e : m'.hom ≫ m.hom = n.hom) :
    unitValue n = (g ≫ unitValue m) * unitValue m' := by
  have h₁ : m = translateMap f (unitValue m) := eq_of_unitValue_eq (unitValue_translateMap _).symm
  have h₂ : m' = translateMap g (unitValue m') :=
    eq_of_unitValue_eq (unitValue_translateMap _).symm
  have h₃ : n = translateMap h ((g ≫ unitValue m) * unitValue m') := by
    refine SchemeTorsor.MapOver.ext (e.symm.trans (Eq.trans ?_ (translateMap_comp hg _ _)))
    exact congrArg₂ (fun a b => SchemeTorsor.MapOver.hom a ≫ SchemeTorsor.MapOver.hom b) h₂ h₁
  exact (congrArg unitValue h₃).trans (unitValue_translateMap _)

/-- The elements of a composite with a map of trivial bundles. -/
theorem unitValue_compOver {Y₁ Y₂ : Over (Spec (CommRingCat.of k))} {g : Y₁ ⟶ Y'} {r : Y ⟶ Y₂}
    {p : Y₁ ⟶ Y} {h : Y₁ ⟶ Y₂}
    (m : SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y))
    (m' : SchemeTorsor.MapOver g (SchemeTorsor.trivial G Y₁) (SchemeTorsor.trivial G Y'))
    (hp : g ≫ f = p) (hr : p ≫ r = h) :
    unitValue ((m'.compOver m hp).compOver (trivialMap r) hr) =
      (g ≫ unitValue m) * unitValue m' := by
  have h₁ := unitValue_comp (m := trivialMap r) (m' := m'.compOver m hp)
    (n := (m'.compOver m hp).compOver (trivialMap r) hr) hr rfl
  rw [unitValue_trivialMap, MonObj.comp_one, one_mul] at h₁
  exact h₁.trans (unitValue_comp hp rfl)

/-- Translations by one element commute with maps of trivial bundles. -/
theorem trivialMap_translateMap {Y₀ Y₁ Y₁' Y₂ : Over (Spec (CommRingCat.of k))} {p : Y₂ ⟶ Y₁}
    {q : Y₁ ⟶ Y₀} {p' : Y₂ ⟶ Y₁'} {q' : Y₁' ⟶ Y₀} (e : p ≫ q = p' ≫ q') {a : Y₁ ⟶ G} {b : Y₂ ⟶ G}
    (h : p ≫ a = b) :
    (trivialMap (G := G) p).hom ≫ (translateMap q a).hom =
      (translateMap p' b).hom ≫ (trivialMap q').hom := by
  subst h
  change lift (fst Y₂ G ≫ p) (snd Y₂ G) ≫ lift (fst Y₁ G ≫ q) ((fst Y₁ G ≫ a) * snd Y₁ G) =
    lift (fst Y₂ G ≫ p') ((fst Y₂ G ≫ p ≫ a) * snd Y₂ G) ≫ lift (fst Y₁' G ≫ q') (snd Y₁' G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, e]

end Maps

section Chains

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {ρ : FactorisationOperation.{w}} {R S : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {hx : IsClusterDisjoint X (colour ρ) x} {y : Label ρ → (testScheme S ⟶ X)}
  {hy : IsClusterDisjoint X (colour ρ) y}

/-- The element by which a map of trivial chains moves the unit section at a node. -/
def nodeValue (f : ChainPoint.Hom (trivialPoint (G := G) ρ x hx) (trivialPoint ρ y hy))
    (n : ChainNode ρ) : testScheme (functionsFunctor.obj (n.disc y)) ⟶ G :=
  unitValue (f.torsor n)

variable (f : ChainPoint.Hom (trivialPoint (G := G) ρ x hx) (trivialPoint ρ y hy))

/-- The map of discs of a lifted node. -/
abbrev liftedDisc (n : ChainNode ρ) : (n.lift f.operation).disc x ⟶ n.disc y :=
  ChainPoint.liftDiscHom f.operation f.map f.points_eq n

/-- The map at a node, as one of trivial bundles. -/
private def nodeMap (n : ChainNode ρ) :
    SchemeTorsor.MapOver (functionsTestHom X (liftedDisc f n))
      (SchemeTorsor.trivial G (testScheme (functionsFunctor.obj (n.disc y))))
      (SchemeTorsor.trivial G (testScheme (functionsFunctor.obj ((n.lift f.operation).disc x)))) :=
  f.torsor n

private theorem nodeValue_eq (n : ChainNode ρ) : nodeValue f n = unitValue (nodeMap f n) := rfl

private theorem nodeMap_natural {n n' : ChainNode ρ} (h : n ≤ n') :
    (trivialMap (G := G) (functionsTestHom X (ChainNode.discHom hy h))).hom ≫ (nodeMap f n).hom =
      (nodeMap f n').hom ≫ (trivialMap (functionsTestHom X
        (ChainNode.discHom hx (ChainNode.lift_monotone f.operation h)))).hom := by
  have e := congrArg CommaMorphism.left (f.naturality h)
  exact Over.OverMorphism.ext e

/-- Restriction takes these elements to each other. -/
theorem nodeValue_of_le {n n' : ChainNode ρ} (h : n ≤ n') :
    functionsTestHom X (ChainNode.discHom hy h) ≫ nodeValue f n = nodeValue f n' := by
  rw [nodeValue_eq, nodeValue_eq]
  with_reducible exact unitValue_square (nodeMap_natural f h)

/-- The elements of a composite. -/
theorem nodeValue_comp {T : CommAlgCat.{u} k} {z : Label ρ → (testScheme T ⟶ X)}
    {hz : IsClusterDisjoint X (colour ρ) z}
    (f' : ChainPoint.Hom (trivialPoint (G := G) ρ y hy) (trivialPoint ρ z hz)) (n : ChainNode ρ) :
    nodeValue (ChainPoint.Hom.comp f f') n =
      (functionsTestHom X (liftedDisc f' n) ≫ nodeValue f (n.lift f'.operation)) *
        nodeValue f' n := by
  have e : nodeMap (ChainPoint.Hom.comp f f') n =
      ((nodeMap f' n).compOver (nodeMap f (n.lift f'.operation))
        (ChainPoint.functionsTestHom_comp _ _ _ rfl)).compOver
      (trivialMap (functionsTestHom X (ChainNode.discHom hx
        (ChainNode.lift_comp_le f.operation f'.operation n).1)))
      (ChainPoint.functionsTestHom_comp (ChainNode.discHom hx _)
        (liftedDisc f _ ≫ liftedDisc f' n) _ (Category.id_comp _)) :=
    SchemeTorsor.MapOver.ext (Over.OverMorphism.ext rfl)
  exact (congrArg unitValue e).trans (unitValue_compOver _ _ _ _)

/-- The element of a composite with a map of element one over the same operation. -/
theorem nodeValue_comp_left {T : CommAlgCat.{u} k} {z : Label ρ → (testScheme T ⟶ X)}
    {hz : IsClusterDisjoint X (colour ρ) z}
    {f' : ChainPoint.Hom (trivialPoint (G := G) ρ y hy) (trivialPoint ρ z hz)} {n : ChainNode ρ}
    (ho : f'.operation = 𝟙 ρ) (h : nodeValue f' n = 1) (d : n.disc y ⟶ n.disc z)
    (hd : d.map = f'.map) :
    nodeValue (ChainPoint.Hom.comp f f') n = functionsTestHom X d ≫ nodeValue f n := by
  have hn : n ≤ n.lift f'.operation := (ChainNode.lift_id n).ge.trans_eq
    (congrArg (fun o : ρ ⟶ ρ => n.lift o) ho.symm)
  have e : functionsTestHom X (liftedDisc f' n) ≫ functionsTestHom X (ChainNode.discHom hy hn) =
      functionsTestHom X d := ChainPoint.functionsTestHom_comp _ _ _
    ((Category.id_comp _).trans hd.symm)
  refine (nodeValue_comp f f' n).trans ((congrArg (_ * ·) h).trans ((mul_one _).trans ?_))
  exact (congrArg (_ ≫ ·) (nodeValue_of_le f hn).symm).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ nodeValue f n) e))

/-- The element of a composite after a map of elements one. -/
theorem nodeValue_comp_right {T : CommAlgCat.{u} k} {z : Label ρ → (testScheme T ⟶ X)}
    {hz : IsClusterDisjoint X (colour ρ) z} (h : ∀ n, nodeValue f n = 1)
    (f' : ChainPoint.Hom (trivialPoint (G := G) ρ y hy) (trivialPoint ρ z hz)) (n : ChainNode ρ) :
    nodeValue (ChainPoint.Hom.comp f f') n = nodeValue f' n :=
  (nodeValue_comp f f' n).trans ((congrArg (· * nodeValue f' n)
    ((congrArg (_ ≫ ·) (h _)).trans (MonObj.comp_one _))).trans (one_mul _))

/-- They determine the map. -/
theorem chainHom_eq_of_nodeValue_eq
    {f f' : ChainPoint.Hom (trivialPoint (G := G) ρ x hx) (trivialPoint ρ y hy)}
    (ho : f.operation = f'.operation) (hm : f.map = f'.map)
    (h : ∀ n, nodeValue f n = nodeValue f' n) : f = f' := by
  obtain ⟨o, φ, hp, t, nat⟩ := f
  obtain ⟨o', φ', hp', t', nat'⟩ := f'
  dsimp only at ho hm
  subst ho hm
  obtain rfl : t = t' := funext fun n => eq_of_unitValue_eq (h n)
  rfl

/-- Compatible elements at the nodes give a map of trivial chains. -/
def valueChainMap (o : ρ ⟶ ρ) (g : R ⟶ S) (h : ∀ i, y i = testHom g ≫ x (labelMap o i))
    (a : ∀ n : ChainNode ρ, testScheme (functionsFunctor.obj (n.disc y)) ⟶ G)
    (ha : ∀ {n n' : ChainNode ρ} (h : n ≤ n'),
      functionsTestHom X (ChainNode.discHom hy h) ≫ a n = a n') :
    ChainPoint.Hom (trivialPoint (G := G) ρ x hx) (trivialPoint ρ y hy) where
  operation := o
  map := g
  points_eq := h
  torsor n := translateMap _ (a n)
  naturality {n n'} h' := by
    dsimp only [trivialPoint]
    with_reducible refine trivialMap_translateMap (functionsTestHom_square _ _ _ _ ?e) (ha h')
    exact (Category.comp_id g).trans (Category.id_comp g).symm

/-- The node around all labels before all steps. -/
abbrev startAround (h : (colour ρ).isHecke = true) : ChainNode ρ :=
  LanglandsTheory.aroundAll (LanglandsTheory.Hecke.topNode h) ∅

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] [GrpObj G] in
/-- The part of the disc around all labels that a node looks at. -/
def discPart (y : Label ρ → (testScheme S ⟶ X)) (hy : IsClusterDisjoint X (colour ρ) y)
    (h : (colour ρ).isHecke = true) (n : ChainNode ρ) : (startAround h).disc y ⟶ n.disc y :=
  ChainNode.discHom hy (n' := { n with
    inputs := ∅
    inputs_subset := Set.empty_subset _
    mem_of_precedes := fun _ _ _ hb => hb.elim }) ⟨Set.subset_univ _, fun _ hj _ => hj.elim,
      fun _ ha => absurd Iff.rfl ha⟩

/-- An element over the disc around all labels gives a map of trivial chains. -/
def translateChain (h : (colour ρ).isHecke = true) (o : ρ ⟶ ρ) (g : R ⟶ S)
    (hg : ∀ i, y i = testHom g ≫ x (labelMap o i))
    (a : testScheme (functionsFunctor.obj ((startAround h).disc y)) ⟶ G) :
    ChainPoint.Hom (trivialPoint (G := G) ρ x hx) (trivialPoint ρ y hy) :=
  valueChainMap o g hg (fun n => functionsTestHom X (discPart y hy h n) ≫ a) fun _ =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) (ChainPoint.functionsTestHom_comp _ _ _
      (Category.id_comp _)))

theorem nodeValue_translateChain (h : (colour ρ).isHecke = true) (o : ρ ⟶ ρ) (g : R ⟶ S)
    (hg : ∀ i, y i = testHom g ≫ x (labelMap o i))
    (a : testScheme (functionsFunctor.obj ((startAround h).disc y)) ⟶ G) :
    nodeValue (translateChain (hx := hx) (hy := hy) h o g hg a) (startAround h) = a := by
  have e : functionsTestHom X (discPart y hy h (startAround h)) = 𝟙 _ :=
    functionsTestHom_eq_id _ rfl
  have e' : unitValue ((translateChain (hx := hx) (hy := hy) h o g hg a).torsor (startAround h)) =
      functionsTestHom X (discPart y hy h (startAround h)) ≫ a := by
    dsimp only [translateChain, valueChainMap]
    exact unitValue_translateMap (functionsTestHom X (discPart y hy h (startAround h)) ≫ a)
  exact e'.trans ((congrArg (· ≫ a) e).trans (Category.id_comp _))

end Chains

section Whole

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : FactorisationOperation.{w}} {R S : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {hx : IsClusterDisjoint X (colour ρ) x} {y : Label ρ → (testScheme S ⟶ X)}
  {hy : IsClusterDisjoint X (colour ρ) y}

/-- **A map of trivial chains is determined by its element before all steps.** -/
theorem chainHom_eq_of_startAround (h : (colour ρ).isHecke = true)
    {f f' : ChainPoint.Hom (trivialPoint (G := hopfGroup k H) ρ x hx) (trivialPoint ρ y hy)}
    (ho : f.operation = f'.operation) (hm : f.map = f'.map)
    (hv : nodeValue f (startAround h) = nodeValue f' (startAround h)) : f = f' := by
  refine chainHom_eq_of_nodeValue_eq ho hm fun n => ?_
  let top := LanglandsTheory.Hecke.topNode h
  let N := LanglandsTheory.aroundAll n ∅
  have h₀ : startAround h ≤ top := LanglandsTheory.Hecke.le_topNode h top ∅
  have h₁ : N ≤ top := LanglandsTheory.Hecke.le_topNode h n ∅
  have h₂ : N ≤ n := ⟨Set.subset_univ _, fun _ hj _ => hj.elim, fun _ ha => absurd Iff.rfl ha⟩
  have e₀ : nodeValue f top = nodeValue f' top := by
    rw [← nodeValue_of_le f h₀, ← nodeValue_of_le f' h₀, hv]
  have e₁ : nodeValue f N = nodeValue f' N := by
    let B := trivialPoint (G := hopfGroup k H) ρ y hy
    let _ : Algebra B.algebra (functionsFunctor.obj (N.disc B.points)) :=
      DiscSections.baseAlgebra (N.disc B.points)
    let _ := (functionsFunctor.map (ChainNode.discHom B.disjoint h₁)).hom.toRingHom.toAlgebra
    refine LanglandsTheory.UnitLocus.eq_of_testHom_comp_eq_of_injective
      (functionsFunctor.map (ChainNode.discHom hy h₁))
      (LanglandsTheory.UnitLocus.isBandIdeal_node B h₁ rfl rfl rfl).injective ?_
    exact (nodeValue_of_le f h₁).trans (e₀.trans (nodeValue_of_le f' h₁).symm)
  rw [← nodeValue_of_le f h₂, ← nodeValue_of_le f' h₂, e₁]

end Whole

end SatakeTheory

end
