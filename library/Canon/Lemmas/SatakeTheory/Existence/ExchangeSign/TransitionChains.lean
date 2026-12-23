import Canon.Lemmas.SatakeTheory.Chains.TwistedTrivial

/-!
# Chains of trivial bundles with given transitions

Elements of the group over the discs of the nodes that form a cocycle for restriction glue trivial
bundles to a chain of modifications, for any operation and any number of labels.  Elements over the
discs of a part that carry the transitions of one chain to those of another give a morphism.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `SatakeTheory.Transitions hx G`: cocycles over the discs of the nodes.
* `SatakeTheory.Transitions.chain`: the chain of trivial bundles.
* `SatakeTheory.Transitions.hom`: a morphism by translations at the nodes.

## Main results

* `SatakeTheory.Transitions.hom_comp`: composites of such morphisms.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation

open scoped MonObj

namespace SatakeTheory

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Three translations of trivial bundles compose to one. -/
theorem translateMap_comp₃ {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {Y₀ Y₁ Y₂ Y₃ : Over (Spec (CommRingCat.of k))}
    {f₁ : Y₀ ⟶ Y₁} {f₂ : Y₁ ⟶ Y₂} {f₃ : Y₂ ⟶ Y₃} {h : Y₀ ⟶ Y₃} (e : f₁ ≫ f₂ ≫ f₃ = h)
    (a : Y₀ ⟶ G) (b : Y₁ ⟶ G) (c : Y₂ ⟶ G) {d : Y₀ ⟶ G}
    (hd : d = (f₁ ≫ f₂ ≫ c) * ((f₁ ≫ b) * a)) :
    ((translateMap f₁ a).hom ≫ (translateMap f₂ b).hom) ≫ (translateMap f₃ c).hom =
      (translateMap h d).hom := by
  subst hd
  rw [translateMap_comp rfl, translateMap_comp ((Category.assoc _ _ _).trans e), Category.assoc]

/-- A commutative square with the same objects and maps as another. -/
private theorem square_of_heq {C : Type*} [Category* C] {Y Y' Z Z' V V' W W' : C} {f : Y ⟶ Z}
    {g : Z ⟶ W} {p : Y ⟶ V} {q : V ⟶ W} {f' : Y' ⟶ Z'} {g' : Z' ⟶ W'} {p' : Y' ⟶ V'} {q' : V' ⟶ W'}
    (h : f' ≫ g' = p' ≫ q') (hY : Y = Y') (hZ : Z = Z') (hV : V = V') (hW : W = W') (hf : f ≍ f')
    (hg : g ≍ g') (hp : p ≍ p') (hq : q ≍ q') : f ≫ g = p ≫ q := by
  subst hY hZ hV hW hf hg hp hq
  exact h

/-- A composite of three maps with the same objects and maps as another. -/
private theorem comp₃_of_heq {C : Type*} [Category* C] {Y Y' Z Z' V V' W W' : C} {f : Y ⟶ Z}
    {g : Z ⟶ V} {p : V ⟶ W} {q : Y ⟶ W} {f' : Y' ⟶ Z'} {g' : Z' ⟶ V'} {p' : V' ⟶ W'} {q' : Y' ⟶ W'}
    (h : (f' ≫ g') ≫ p' = q') (hY : Y = Y') (hZ : Z = Z') (hV : V = V') (hW : W = W') (hf : f ≍ f')
    (hg : g ≍ g') (hp : p ≍ p') (hq : q ≍ q') : (f ≫ g) ≫ p = q := by
  subst hY hZ hV hW hf hg hp hq
  exact h

/-- The scheme of the functions on the disc of a node. -/
@[reducible] def nodeScheme {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Label ρ → (testScheme R ⟶ X)) (n : ChainNode ρ) : Over (Spec (CommRingCat.of k)) :=
  testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))

/-- The disc of a node of a part in that of its lift. -/
@[reducible] def nodeLift {ρ ρ' : FactorisationOperation.{w}} {R R' : CommAlgCat.{u} k}
    {x : Label ρ → (testScheme R ⟶ X)} {x' : Label ρ' → (testScheme R' ⟶ X)} (f : ρ ⟶ ρ')
    (φ : R ⟶ R') (hp : ∀ i, x' i = testHom φ ≫ x (labelMap f i)) (n : ChainNode ρ') :
    (n.lift f).disc x ⟶ n.disc x' where
  map := φ
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩, (hp i).symm⟩
  mem_punctured p hp' := by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp'
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hi, hp i⟩)

/-- Elements of a group over the discs of the nodes, for each two nodes, which form a cocycle for
restriction. -/
structure Transitions {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : Label ρ → (testScheme R ⟶ X)} (hx : IsClusterDisjoint X (colour ρ) x)
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] where
  /-- The element by which the bundle at the second node is translated into that at the first. -/
  elt (n n' : ChainNode ρ) : nodeScheme x n' ⟶ G
  elt_self (n : ChainNode ρ) : elt n n = 1
  elt_mul {n n' n'' : ChainNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    (functionsTestHom X (ChainNode.discHom hx h') ≫ elt n n') * elt n' n'' = elt n n''

namespace Transitions

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {ρ ρ' ρ'' : FactorisationOperation.{w}}
  {R R' R'' : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {x' : Label ρ' → (testScheme R' ⟶ X)} {x'' : Label ρ'' → (testScheme R'' ⟶ X)}
  {hx : IsClusterDisjoint X (colour ρ) x} {hx' : IsClusterDisjoint X (colour ρ') x'}
  {hx'' : IsClusterDisjoint X (colour ρ'') x''}

/-- The restriction of trivial bundles along nodes, translated by the transition. -/
def restrictMap (t : Transitions hx G) {n n' : ChainNode ρ} (h : n ≤ n') :
    SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h))
      (SchemeTorsor.trivial G (nodeScheme x n')) (SchemeTorsor.trivial G (nodeScheme x n)) :=
  translateMap (functionsTestHom X (ChainNode.discHom hx h)) (t.elt n n')

theorem restrictMap_refl (t : Transitions hx G) (n : ChainNode ρ) :
    (t.restrictMap (le_refl n)).hom = 𝟙 _ := by
  unfold restrictMap
  rw [t.elt_self]
  exact translateMap_self (ChainPoint.Sanity.functionsTestHom_eq_id _ rfl)

theorem restrictMap_comp (t : Transitions hx G) {n n' n'' : ChainNode ρ} (h : n ≤ n')
    (h' : n' ≤ n'') :
    (t.restrictMap h').hom ≫ (t.restrictMap h).hom = (t.restrictMap (h.trans h')).hom := by
  have hj := ChainPoint.functionsTestHom_comp (X := X) (ChainNode.discHom hx h)
    (ChainNode.discHom hx h') (ChainNode.discHom hx (h.trans h')) (Category.id_comp _)
  have hm := translateMap_comp hj (t.elt n n') (t.elt n' n'')
  rw [t.elt_mul h h'] at hm
  unfold restrictMap
  with_reducible exact hm

/-- **The chain of trivial bundles with given transitions.** -/
def chain (t : Transitions hx G) : ChainPoint.{u, w} X G where
  operation := ρ
  algebra := R
  points := x
  disjoint := hx
  torsor n := SchemeTorsor.trivial G (nodeScheme x n)
  restrict h := t.restrictMap h
  restrict_refl n := t.restrictMap_refl n
  restrict_trans {n n' n''} h h' := by
    with_reducible exact t.restrictMap_comp (n := n) (n' := n') (n'' := n'') h h'

variable (t : Transitions hx G) (t' : Transitions hx' G) (t'' : Transitions hx'' G)
  (f : ρ ⟶ ρ') (φ : R ⟶ R') (hp : ∀ i, x' i = testHom φ ≫ x (labelMap f i))

/-- Elements at the nodes of a part carry the transitions of one chain to those of another. -/
def Carries (a : ∀ n : ChainNode ρ', nodeScheme x' n ⟶ G) : Prop :=
  ∀ ⦃n n' : ChainNode ρ'⦄ (h : n ≤ n'),
    (functionsTestHom X (nodeLift f φ hp n') ≫ t.elt (n.lift f) (n'.lift f)) * a n' =
      (functionsTestHom X (ChainNode.discHom hx' h) ≫ a n) * t'.elt n n'

variable {t t' t'' f φ hp} {a : ∀ n : ChainNode ρ', nodeScheme x' n ⟶ G}

variable (t t' f φ hp a) in
/-- The translation at a node as a map of the bundles of the chains. -/
def homTorsor (n : ChainNode ρ') : SchemeTorsor.MapOver
    (functionsTestHom X (ChainPoint.liftDiscHom (A := t.chain) (B := t'.chain) f φ hp n))
    (t'.chain.torsor n) (t.chain.torsor (n.lift f)) :=
  translateMap
    (functionsTestHom X (ChainPoint.liftDiscHom (A := t.chain) (B := t'.chain) f φ hp n)) (a n)

theorem homTorsor_hom (n : ChainNode ρ') : (homTorsor t t' f φ hp a n).hom =
    (translateMap (functionsTestHom X (nodeLift f φ hp n)) (a n)).hom :=
  have e : ChainPoint.liftDiscHom (A := t.chain) (B := t'.chain) f φ hp n = nodeLift f φ hp n := rfl
  congrArg (fun F => (translateMap (functionsTestHom X F) (a n)).hom) e

theorem translateMap_natural (ha : Carries t t' f φ hp a) {n n' : ChainNode ρ'} (h : n ≤ n') :
    (t'.restrictMap h).hom ≫ (translateMap (functionsTestHom X (nodeLift f φ hp n)) (a n)).hom =
      (translateMap (functionsTestHom X (nodeLift f φ hp n')) (a n')).hom ≫
        (t.restrictMap (ChainNode.lift_monotone f h)).hom := by
  have e := ChainPoint.functionsTestHom_comp (X := X) (nodeLift f φ hp n)
    (ChainNode.discHom hx' h) (nodeLift f φ hp n ≫ ChainNode.discHom hx' h) rfl
  have e' := ChainPoint.functionsTestHom_comp (X := X)
    (ChainNode.discHom hx (ChainNode.lift_monotone f h)) (nodeLift f φ hp n')
    (nodeLift f φ hp n ≫ ChainNode.discHom hx' h)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h₁ := translateMap_comp e (a n) (t'.elt n n')
  have h₂ := translateMap_comp e' (t.elt (n.lift f) (n'.lift f)) (a n')
  rw [ha h] at h₂
  unfold restrictMap
  with_reducible exact h₁.trans h₂.symm

/-- **The morphism by translations at the nodes.** -/
def hom (ha : Carries t t' f φ hp a) : ChainPoint.Hom t.chain t'.chain where
  operation := f
  map := φ
  points_eq := hp
  torsor := homTorsor t t' f φ hp a
  naturality {n n' : ChainNode ρ'} (h : n ≤ n') := by
    refine square_of_heq (f' := (t'.restrictMap h).hom)
      (g' := (translateMap (functionsTestHom X (nodeLift f φ hp n)) (a n)).hom)
      (p' := (translateMap (functionsTestHom X (nodeLift f φ hp n')) (a n')).hom)
      (q' := (t.restrictMap (ChainNode.lift_monotone f h)).hom) ?_ rfl rfl rfl rfl HEq.rfl
      (heq_of_eq (homTorsor_hom n)) (heq_of_eq (homTorsor_hom n')) HEq.rfl
    with_reducible exact translateMap_natural ha (n := n) (n' := n') h

theorem hom_torsor_hom (ha : Carries t t' f φ hp a) (n : ChainNode ρ') :
    ((hom ha).torsor n).hom =
      (translateMap (functionsTestHom X (nodeLift f φ hp n)) (a n)).hom :=
  homTorsor_hom n

/-- Morphisms by translations are equal when they have the same maps and the same translations. -/
theorem hom_congr {a' : ∀ n : ChainNode ρ', nodeScheme x' n ⟶ G} (ha : Carries t t' f φ hp a)
    (ha' : Carries t t' f φ hp a') (e : ∀ n, a n = a' n) : hom ha = hom ha' := by
  obtain rfl : a = a' := funext e
  rfl

variable {g : ρ' ⟶ ρ''} {ψ : R' ⟶ R''} {hq : ∀ i, x'' i = testHom ψ ≫ x' (labelMap g i)}
  {hr : ∀ i, x'' i = testHom (φ ≫ ψ) ≫ x (labelMap (f ≫ g) i)}
  {b c : ∀ n : ChainNode ρ'', nodeScheme x'' n ⟶ G}

/-- **Composites of morphisms by translations.**  The lifts of a node along a composite differ by a
transition. -/
theorem hom_comp (ha : Carries t t' f φ hp a) (hb : Carries t' t'' g ψ hq b)
    (hc : Carries t t'' (f ≫ g) (φ ≫ ψ) hr c)
    (e : ∀ n : ChainNode ρ'', c n =
      (functionsTestHom X (nodeLift g ψ hq n) ≫
        functionsTestHom X (nodeLift f φ hp (n.lift g)) ≫
          t.elt (n.lift (f ≫ g)) ((n.lift g).lift f)) *
      ((functionsTestHom X (nodeLift g ψ hq n) ≫ a (n.lift g)) * b n)) :
    ChainPoint.Hom.comp (hom ha) (hom hb) = hom hc := by
  refine ChainPoint.Hom.ext' rfl rfl fun (n : ChainNode ρ'') => ?_
  dsimp only [ChainPoint.Hom.comp, SchemeTorsor.MapOver.compOver]
  refine (ChainPoint.comp_restrict _ _ _).trans ?_
  have e₁ := ChainPoint.functionsTestHom_comp (X := X)
    (ChainNode.discHom hx (ChainNode.lift_comp_le f g n).1) (nodeLift f φ hp (n.lift g))
    (ChainNode.discHom hx (ChainNode.lift_comp_le f g n).1 ≫ nodeLift f φ hp (n.lift g)) rfl
  have e₂ := ChainPoint.functionsTestHom_comp (X := X)
    (ChainNode.discHom hx (ChainNode.lift_comp_le f g n).1 ≫ nodeLift f φ hp (n.lift g))
    (nodeLift g ψ hq n) (nodeLift (f ≫ g) (φ ≫ ψ) hr n)
    (congrArg (· ≫ ψ) (Category.id_comp φ))
  have h₃ := translateMap_comp₃ ((congrArg (_ ≫ ·) e₁).trans e₂) (b n) (a (n.lift g))
    (t.elt (n.lift (f ≫ g)) ((n.lift g).lift f)) (e n)
  exact comp₃_of_heq h₃ rfl rfl rfl rfl (heq_of_eq (homTorsor_hom _)) (heq_of_eq (homTorsor_hom _))
    HEq.rfl (heq_of_eq (homTorsor_hom _))

end Transitions

end SatakeTheory
