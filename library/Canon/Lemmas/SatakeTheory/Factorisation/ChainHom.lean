import Canon.Lemmas.SatakeTheory.Factorisation.ChainPieces

/-!
# Morphisms into a chain are morphisms into its parts

A chain over an operation in which no Hecke input precedes another, with morphisms to chains over
the parts of the inputs, is their product: a morphism into it over given maps of operations and of
algebras is the same as compatible morphisms into all of these.

## Main results

* `SatakeTheory.Factorisation.chainHom_ext`, `existsUnique_chainHom`
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open AlgebraicGeometry.SchemeTorsor (MapOver)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.Factorisation

section General

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B C : ChainPoint.{u, w} X G}

/-- A square of restrictions of punctured discs gives one of their test schemes. -/
theorem functionsTestHom_square {D D₁ D₂ D' E : PuncturedDiscData X} (f : D ⟶ D₁) (r : D₁ ⟶ D₂)
    (l : D₂ ⟶ E) (r' : D ⟶ D') (g : D' ⟶ E) (h : r'.map ≫ g.map = f.map ≫ r.map ≫ l.map) :
    functionsTestHom X g ≫ functionsTestHom X r' =
      (functionsTestHom X l ≫ functionsTestHom X r) ≫ functionsTestHom X f := by
  rw [Category.assoc, ChainPoint.functionsTestHom_comp r' g (r' ≫ g) rfl,
    ChainPoint.functionsTestHom_comp f r (f ≫ r) rfl,
    ChainPoint.functionsTestHom_comp (f ≫ r) l ((f ≫ r) ≫ l) rfl]
  exact ChainPoint.functionsTestHom_congr (h.trans (Category.assoc _ _ _).symm)

/-- The bundle map of a composite on the bundle at a lifted node, restricted to a larger disc. -/
theorem comp_torsor_hom_restrict (g : B ⟶ A) (π : A ⟶ C) {n : ChainNode A.operation}
    {m : ChainNode C.operation} (hle : n ≤ m.lift (ChainPoint.Hom.operation π))
    (hle' : n.lift (ChainPoint.Hom.operation g) ≤
      m.lift (ChainPoint.Hom.operation g ≫ ChainPoint.Hom.operation π)) :
    ((ChainPoint.Hom.torsor π m).hom ≫ (A.restrict hle).hom) ≫
        (ChainPoint.Hom.torsor g n).hom =
      (ChainPoint.Hom.torsor (g ≫ π) m).hom ≫ (B.restrict hle').hom := by
  change _ = (((ChainPoint.Hom.torsor π m).hom ≫ _) ≫ _) ≫ _
  rw [Category.assoc, ChainPoint.Hom.naturality, Category.assoc, Category.assoc, B.restrict_trans]

/-- Bundle maps of equal morphisms agree after restriction. -/
theorem torsor_hom_restrict_congr {g g' : B ⟶ C} (e : g = g') {n : ChainNode B.operation}
    {m : ChainNode C.operation} (hle : n ≤ m.lift (ChainPoint.Hom.operation g))
    (hle' : n ≤ m.lift (ChainPoint.Hom.operation g')) :
    (ChainPoint.Hom.torsor g m).hom ≫ (B.restrict hle).hom =
      (ChainPoint.Hom.torsor g' m).hom ≫ (B.restrict hle').hom := by
  subst e
  rfl

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {A B : ChainPoint.{u, w} X G} (hρ : ∀ a b, ¬ Precedes A.operation a b)
  {A' : heckeInputs A.operation → ChainPoint.{u, w} X G} (π : ∀ a, A ⟶ A' a)
  (hπ : ∀ a, IsInputPart (ChainPoint.Hom.operation (π a)) a.1)

/-- The bundle of the node in a part maps to that of the node. -/
abbrev partTorsorMap (n : ChainNode A.operation) (a : heckeInputs A.operation) :
    MapOver (partDiscMap hρ π hπ n a) ((A' a).torsor ((hπ a).partNode n)) (A.torsor n) :=
  (ChainPoint.Hom.torsor (π a) ((hπ a).partNode n)).comp
    (A.restrict ((hπ a).le_lift_partNode hρ n))

omit [IsAlgClosed k] in
/-- The maps from the bundles in the parts commute with restriction. -/
theorem restrict_partTorsorMap {n n' : ChainNode A.operation} (h : n ≤ n')
    (a : heckeInputs A.operation) :
    (partTorsorMap hρ π hπ n' a).hom ≫ (A.restrict h).hom =
      ((A' a).restrict ((hπ a).partNode_mono h)).hom ≫ (partTorsorMap hρ π hπ n a).hom := by
  change ((ChainPoint.Hom.torsor (π a) _).hom ≫ _) ≫ _ =
    _ ≫ (ChainPoint.Hom.torsor (π a) _).hom ≫ _
  rw [Category.assoc, A.restrict_trans, ← Category.assoc, ChainPoint.Hom.naturality,
    Category.assoc, A.restrict_trans]

variable [∀ a, IsIso (ChainPoint.Hom.map (π a))]

include hρ hπ in
/-- **A morphism into a chain is determined by the operation, the map of algebras and the
composites with the morphisms to the parts.** -/
theorem chainHom_ext {g g' : B ⟶ A} (ho : ChainPoint.Hom.operation g = ChainPoint.Hom.operation g')
    (hm : ChainPoint.Hom.map g = ChainPoint.Hom.map g') (h : ∀ a, g ≫ π a = g' ≫ π a) :
    g = g' := by
  obtain ⟨o, φ, hp, t, ht⟩ := g
  obtain ⟨o', φ', hp', t', ht'⟩ := g'
  dsimp only at ho hm
  subst ho hm
  obtain rfl : t = t' := funext fun n => by
    refine mapOver_eq_of_pieces (isPieces_chainDiscs hρ π hπ n) (partTorsorMap hρ π hπ n)
      fun a => ?_
    let g₁ : B ⟶ A := ⟨o, φ, hp, t, ht⟩
    let g₂ : B ⟶ A := ⟨o, φ, hp', t', ht'⟩
    have hle : n.lift o ≤ ((hπ a).partNode n).lift (o ≫ ChainPoint.Hom.operation (π a)) :=
      (ChainNode.lift_monotone o ((hπ a).le_lift_partNode hρ n)).trans
        (ChainNode.lift_comp_le _ _ _).2
    exact (comp_torsor_hom_restrict g₁ (π a) _ hle).trans
      ((torsor_hom_restrict_congr (h a) hle hle).trans
        (comp_torsor_hom_restrict g₂ (π a) _ hle).symm)
  rfl

include hρ hπ in
/-- **Compatible morphisms into the parts come from one into the chain.** -/
theorem existsUnique_chainHom (o : B.operation ⟶ A.operation) (φ : B.algebra ⟶ A.algebra)
    (hp : ∀ i, A.points i = testHom φ ≫ B.points (labelMap o i)) (g : ∀ a, B ⟶ A' a)
    (hgo : ∀ a, ChainPoint.Hom.operation (g a) = o ≫ ChainPoint.Hom.operation (π a))
    (hgm : ∀ a, ChainPoint.Hom.map (g a) = φ ≫ ChainPoint.Hom.map (π a)) :
    ∃! f : B ⟶ A, ChainPoint.Hom.operation f = o ∧ ChainPoint.Hom.map f = φ ∧
      ∀ a, f ≫ π a = g a := by
  have hle : ∀ n a, n.lift o ≤ ((hπ a).partNode n).lift (ChainPoint.Hom.operation (g a)) :=
    fun n a => by
      rw [hgo a]
      exact (ChainNode.lift_monotone o ((hπ a).le_lift_partNode hρ n)).trans
        (ChainNode.lift_comp_le _ _ _).2
  have hw : ∀ n a, functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation (g a))
        (ChainPoint.Hom.map (g a)) (ChainPoint.Hom.points_eq (g a)) ((hπ a).partNode n)) ≫
      functionsTestHom X (ChainNode.discHom B.disjoint (hle n a)) =
      partDiscMap hρ π hπ n a ≫ functionsTestHom X (ChainPoint.liftDiscHom o φ hp n) :=
    fun n a => functionsTestHom_square _ _ _ _ _
      (((Category.id_comp _).trans (hgm a)).trans (congrArg (φ ≫ ·) (Category.id_comp _)).symm)
  choose t ht using fun n => exists_mapOver_of_pieces (isPieces_chainDiscs hρ π hπ n)
    (partTorsorMap hρ π hπ n) (functionsTestHom X (ChainPoint.liftDiscHom o φ hp n))
    fun a => (ChainPoint.Hom.torsor (g a) ((hπ a).partNode n)).compOver
      (B.restrict (hle n a)) (hw n a)
  have hnat : ∀ {n n' : ChainNode A.operation} (h : n ≤ n'),
      (A.restrict h).hom ≫ (t n).hom =
        (t n').hom ≫ (B.restrict (ChainNode.lift_monotone o h)).hom := fun {n n'} h => by
    refine ((isPieces_chainDiscs hρ π hπ n').torsor (partTorsorMap hρ π hπ n')).hom_ext
      fun a => ?_
    rw [← Category.assoc, restrict_partTorsorMap hρ π hπ h, Category.assoc, ht n a,
      ← Category.assoc (partTorsorMap hρ π hπ n' a).hom, ht n' a]
    change _ ≫ (ChainPoint.Hom.torsor (g a) _).hom ≫ _ =
      ((ChainPoint.Hom.torsor (g a) _).hom ≫ _) ≫ _
    rw [Category.assoc, B.restrict_trans, ← Category.assoc, ChainPoint.Hom.naturality,
      Category.assoc, B.restrict_trans]
  let f : B ⟶ A := ⟨o, φ, hp, t, hnat⟩
  have hf : ∀ a, f ≫ π a = g a := fun a => by
    refine ChainPoint.Hom.ext' (hgo a).symm (hgm a).symm fun m => ?_
    have key : ∀ {n : ChainNode A.operation} {m : ChainNode (A' a).operation},
        (hπ a).partNode n = m → ∀ (hn : n ≤ m.lift (ChainPoint.Hom.operation (π a)))
          (hn' : n.lift o ≤ m.lift (ChainPoint.Hom.operation (g a))),
        ((ChainPoint.Hom.torsor (π a) m).hom ≫ (A.restrict hn).hom) ≫ (t n).hom =
          (ChainPoint.Hom.torsor (g a) m).hom ≫ (B.restrict hn').hom := by
      rintro n _ rfl _ _
      exact ht n a
    have hl : (m.lift (ChainPoint.Hom.operation (π a))).lift o ≤
        m.lift (ChainPoint.Hom.operation (g a)) := by
      rw [hgo a]
      exact (ChainNode.lift_comp_le _ _ _).2
    have e := key ((hπ a).partNode_lift hρ m) le_rfl hl
    rw [ChainPoint.comp_restrict_self] at e
    change (((ChainPoint.Hom.torsor (π a) m).hom ≫ (t _).hom) ≫ _) ≫ _ = _
    rw [e, ChainPoint.comp_restrict, ChainPoint.comp_restrict, ChainPoint.comp_restrict_self]
  refine ⟨f, ⟨rfl, rfl, hf⟩, fun f' ⟨ho, hm, hf'⟩ => chainHom_ext hρ π hπ ho hm fun a => ?_⟩
  rw [hf' a, hf a]

end SatakeTheory.Factorisation
