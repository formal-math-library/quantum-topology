import Canon.Lemmas.LanglandsTheory.Spherical.NodeMaps

/-!
# Morphisms of chains at two nodes

A morphism of chains maps the bundles at nodes over each other.  When every node of its target
restricts from one of two nodes, it is determined by these two maps, and two maps are those of a
morphism when they come with one at a third node, from which every node restricts that restricts
from both.

## Main definitions and results

* `SatakeTheory.LocalHecke.nodePush`: the map of a morphism at nodes over each other.
* `SatakeTheory.LocalHecke.chainHom_ext`, `SatakeTheory.LocalHecke.exists_chainHom`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.ChainPoint (functionsTestHom_comp functionsTestHom_congr liftDiscHom)

namespace SatakeTheory.LocalHecke

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B C : ChainPoint.{u, w} X G}

/-- The map of the bundles at nodes over each other, over any map of the discs. -/
def nodePush (f : ChainPoint.Hom A B) {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n ≤ n'.lift f.operation) (d : n.disc A.points ⟶ n'.disc B.points) (hd : d.map = f.map) :
    SchemeTorsor.MapOver (functionsTestHom X d) (B.torsor n') (A.torsor n) :=
  (f.torsor n').compOver (A.restrict h)
    (functionsTestHom_comp (ChainNode.discHom A.disjoint h)
      (liftDiscHom f.operation f.map f.points_eq n') d ((Category.id_comp _).trans hd.symm))

variable {f g : ChainPoint.Hom A B}

/-- The map at nodes commutes with restriction. -/
theorem nodePush_restrict {n m : ChainNode A.operation} {n' m' : ChainNode B.operation}
    {h : n ≤ n'.lift f.operation} {h' : m ≤ m'.lift f.operation}
    {d : n.disc A.points ⟶ n'.disc B.points} {hd : d.map = f.map}
    {d' : m.disc A.points ⟶ m'.disc B.points} {hd' : d'.map = f.map} (e : n ≤ m) (e' : n' ≤ m') :
    (nodePush f h' d' hd').hom ≫ (A.restrict e).hom =
      (B.restrict e').hom ≫ (nodePush f h d hd).hom := by
  refine (ChainPoint.comp_restrict _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  rw [f.naturality e']
  exact (ChainPoint.comp_restrict _ _ _).symm

/-- **A morphism is determined at two nodes** from which every node restricts. -/
theorem chainHom_ext (ho : f.operation = g.operation) (hm : f.map = g.map)
    {N₀ N₁ : ChainNode A.operation} {M₀ M₁ : ChainNode B.operation}
    (hcover : ∀ n, M₀ ≤ n ∨ M₁ ≤ n) (h₀ : N₀ ≤ M₀.lift f.operation) (h₁ : N₁ ≤ M₁.lift f.operation)
    {d₀ : N₀.disc A.points ⟶ M₀.disc B.points} {hd₀ : d₀.map = f.map}
    {d₁ : N₁.disc A.points ⟶ M₁.disc B.points} {hd₁ : d₁.map = f.map}
    (e₀ : (nodePush f h₀ d₀ hd₀).hom =
      (nodePush g (h₀.trans (ho ▸ le_rfl)) d₀ (hd₀.trans hm)).hom)
    (e₁ : (nodePush f h₁ d₁ hd₁).hom =
      (nodePush g (h₁.trans (ho ▸ le_rfl)) d₁ (hd₁.trans hm)).hom) : f = g := by
  obtain ⟨o, φ, hp, t, ht⟩ := f
  obtain ⟨o', φ', hp', t', ht'⟩ := g
  dsimp only at ho hm
  subst ho hm
  obtain rfl : t = t' := by
    funext n
    have key : ∀ {N : ChainNode A.operation} {M : ChainNode B.operation} (h : N ≤ M.lift o)
        (hn : M ≤ n), (t M).hom ≫ (A.restrict h).hom = (t' M).hom ≫ (A.restrict h).hom →
        t n = t' n := fun {N M} h hn e => by
      refine (A.restrict (h.trans (ChainNode.lift_monotone o hn))).hom_ext_of_comp ?_
      have k₁ := ChainPoint.comp_restrict (A := A) (t n).hom h (ChainNode.lift_monotone o hn)
      have k₂ := ChainPoint.comp_restrict (A := A) (t' n).hom h (ChainNode.lift_monotone o hn)
      rw [← ht hn, Category.assoc] at k₁
      rw [← ht' hn, Category.assoc] at k₂
      exact k₁.symm.trans ((congrArg (_ ≫ ·) e).trans k₂)
    exact (hcover n).elim (fun hn => key h₀ hn e₀) fun hn => key h₁ hn e₁
  rfl

/-- **Maps at two nodes are those of a morphism** when they come with one at a third node. -/
theorem exists_chainHom {o : A.operation ⟶ B.operation} {φ : A.algebra ⟶ B.algebra}
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap o i))
    {N₀ N₁ N : ChainNode A.operation} {M₀ M₁ M : ChainNode B.operation} (h₀ : N₀ ≤ M₀.lift o)
    (h₁ : N₁ ≤ M₁.lift o) (h : N ≤ M.lift o) (hN₀ : N₀ ≤ N) (hN₁ : N₁ ≤ N) (hM₀ : M₀ ≤ M)
    (hM₁ : M₁ ≤ M) (hcover : ∀ n, M₀ ≤ n ∨ M₁ ≤ n) (hboth : ∀ n, M₀ ≤ n → M₁ ≤ n → M ≤ n)
    {d₀ : N₀.disc A.points ⟶ M₀.disc B.points} (hd₀ : d₀.map = φ)
    {d₁ : N₁.disc A.points ⟶ M₁.disc B.points} (hd₁ : d₁.map = φ)
    {d : N.disc A.points ⟶ M.disc B.points} (hd : d.map = φ)
    (t₀ : SchemeTorsor.MapOver (functionsTestHom X d₀) (B.torsor M₀) (A.torsor N₀))
    (t₁ : SchemeTorsor.MapOver (functionsTestHom X d₁) (B.torsor M₁) (A.torsor N₁))
    (t : SchemeTorsor.MapOver (functionsTestHom X d) (B.torsor M) (A.torsor N))
    (e₀ : t.hom ≫ (A.restrict hN₀).hom = (B.restrict hM₀).hom ≫ t₀.hom)
    (e₁ : t.hom ≫ (A.restrict hN₁).hom = (B.restrict hM₁).hom ≫ t₁.hom) :
    ∃ (f : ChainPoint.Hom A B) (ho : f.operation = o) (hf : f.map = φ),
      nodePush f (h₀.trans (ho ▸ le_rfl)) d₀ (hd₀.trans hf.symm) = t₀ ∧
        nodePush f (h₁.trans (ho ▸ le_rfl)) d₁ (hd₁.trans hf.symm) = t₁ := by
  have hdisc : ∀ {n : ChainNode A.operation} {m : ChainNode B.operation} (h : n ≤ m.lift o)
      {d : n.disc A.points ⟶ m.disc B.points}, d.map = φ →
      functionsTestHom X (liftDiscHom o φ hp m) ≫ functionsTestHom X
        (ChainNode.discHom A.disjoint h) = functionsTestHom X d := fun h d hd =>
    functionsTestHom_comp _ _ _ ((Category.id_comp _).trans hd.symm)
  let θ₀ := (A.restrict h₀).lift t₀ (functionsTestHom X (liftDiscHom o φ hp M₀)) (hdisc h₀ hd₀)
  let θ₁ := (A.restrict h₁).lift t₁ (functionsTestHom X (liftDiscHom o φ hp M₁)) (hdisc h₁ hd₁)
  let θ := (A.restrict h).lift t (functionsTestHom X (liftDiscHom o φ hp M)) (hdisc h hd)
  have hθ₀ : θ₀.hom ≫ (A.restrict h₀).hom = t₀.hom := SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  have hθ₁ : θ₁.hom ≫ (A.restrict h₁).hom = t₁.hom := SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  have hθ : θ.hom ≫ (A.restrict h).hom = t.hom := SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  have key : ∀ {n : ChainNode A.operation} {m : ChainNode B.operation} (hn : n ≤ m.lift o)
      (hnN : n ≤ N) (hm : m ≤ M)
      (η : SchemeTorsor.MapOver (functionsTestHom X (liftDiscHom o φ hp m)) (B.torsor m)
        (A.torsor (m.lift o))),
      t.hom ≫ (A.restrict hnN).hom = (B.restrict hm).hom ≫ η.hom ≫ (A.restrict hn).hom →
      θ.hom ≫ (A.restrict (ChainNode.lift_monotone o hm)).hom = (B.restrict hm).hom ≫ η.hom :=
    fun {n m} hn hnN hm η e => congrArg SchemeTorsor.MapOver.hom
      ((A.restrict hn).hom_ext_of_comp (m := θ.compOver (A.restrict (ChainNode.lift_monotone o hm))
          (LanglandsTheory.functionsTestHom_lift_square hm))
        (m' := (B.restrict hm).compOver η rfl) (by
          refine (ChainPoint.comp_restrict _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
          rw [← e, ← hθ]
          exact (ChainPoint.comp_restrict _ _ _).symm))
  obtain ⟨f, hf, ho, k₀, k₁⟩ := LanglandsTheory.exists_chainHom_of_nodes (hp := hp) hM₀ hM₁ hcover
    hboth θ₀ θ₁ θ (key h₀ hN₀ hM₀ θ₀ (e₀.trans (congrArg (_ ≫ ·) hθ₀.symm)))
    (key h₁ hN₁ hM₁ θ₁ (e₁.trans (congrArg (_ ≫ ·) hθ₁.symm)))
  refine ⟨f, ho, hf, SchemeTorsor.MapOver.ext ?_, SchemeTorsor.MapOver.ext ?_⟩
  · exact (ChainPoint.comp_restrict (f.torsor M₀).hom h₀
      (congrArg (ChainNode.lift · M₀) ho.symm).le).symm.trans
        ((congrArg (· ≫ (A.restrict h₀).hom) k₀).trans hθ₀)
  · exact (ChainPoint.comp_restrict (f.torsor M₁).hom h₁
      (congrArg (ChainNode.lift · M₁) ho.symm).le).symm.trans
        ((congrArg (· ≫ (A.restrict h₁).hom) k₁).trans hθ₁)

end SatakeTheory.LocalHecke

end
