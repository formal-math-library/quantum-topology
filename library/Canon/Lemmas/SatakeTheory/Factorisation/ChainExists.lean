import Canon.Lemmas.SatakeTheory.Factorisation.ChainPieces
import Canon.Lemmas.LanglandsSpectral.HK.ChainPointPush

/-!
# Chains over the parts come from one chain

Over an operation in which no Hecke input precedes another and points disjoint for different
clusters, chains over the parts of the inputs at these points are the parts of one chain.  With
`existsUnique_chainHom` of `ChainHom` this makes the chains over such an operation the product of
those over the parts.

## Main results

* `SatakeTheory.Factorisation.exists_chain_of_parts`
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsSpectral.ChainPoint (ofRestrictions)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.Factorisation

section Discs

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ρ : FactorisationOperation.{w}}
  {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)} {B : ChainPoint.{u, w} X G}
  (f : ρ ⟶ B.operation) (φ : R ⟶ B.algebra)
  (hp : ∀ i, B.points i = testHom φ ≫ x (labelMap f i))

/-- The map of discs from a node over a node of a part, at given points. -/
def toPartDisc (m : ChainNode B.operation) : (m.lift f).disc x ⟶ m.disc B.points where
  map := φ
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩, (hp i).symm⟩
  mem_punctured p h := by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 h
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hi, (hp i)⟩)

/-- Along an isomorphism of algebras that map of discs is an isomorphism. -/
theorem isIso_toPartDisc [IsIso φ] (m : ChainNode B.operation) :
    IsIso (toPartDisc f φ hp m) := by
  refine ⟨⟨inv φ, fun q hq => ?_, fun p h => Or.inl ?_⟩, ?_, ?_⟩
  · obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩,
      (congrArg (testHom (inv φ) ≫ ·) (hp i)).trans (LanglandsSpectral.testHom_inv_comp φ _)⟩
  · obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 h
    exact (ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩,
      ((congrArg (testHom (inv φ) ≫ ·) (hp i)).trans
        (LanglandsSpectral.testHom_inv_comp φ _)).symm⟩
  · exact PuncturedDiscData.Hom.ext (IsIso.hom_inv_id φ)
  · exact PuncturedDiscData.Hom.ext (IsIso.inv_hom_id φ)

/-- The maps of test schemes of three successive restrictions of punctured discs compose. -/
theorem functionsTestHom_comp₃ {D D₁ D₂ E : PuncturedDiscData X} (f : D ⟶ D₁) (g : D₁ ⟶ D₂)
    (l : D₂ ⟶ E) (c : D ⟶ E) (h : f.map ≫ g.map ≫ l.map = c.map) :
    functionsTestHom X l ≫ functionsTestHom X g ≫ functionsTestHom X f =
      functionsTestHom X c := by
  rw [ChainPoint.functionsTestHom_comp f g (f ≫ g) rfl]
  exact ChainPoint.functionsTestHom_comp _ _ _ ((Category.assoc _ _ _).trans h)

end Discs

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)}

/-- **Chains over the parts at disjoint points are the parts of one chain.** -/
theorem exists_chain_of_parts [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (hρ : ∀ a b, ¬ Precedes ρ a b)
    (hx : IsClusterDisjoint X (colour ρ) x) {A' : heckeInputs ρ → ChainPoint.{u, w} X G}
    (f : ∀ a, ρ ⟶ (A' a).operation) (hf : ∀ a, IsInputPart (f a) a.1)
    (φ : ∀ a, R ⟶ (A' a).algebra) [∀ a, IsIso (φ a)]
    (hp : ∀ a i, (A' a).points i = testHom (φ a) ≫ x (labelMap (f a) i)) :
    ∃ (T : ∀ n : ChainNode ρ,
        SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))))
      (r : ∀ n n' (h : n ≤ n'),
        MapOver (functionsTestHom X (ChainNode.discHom hx h)) (T n') (T n))
      (hr : ∀ n, (r n n le_rfl).hom = 𝟙 _)
      (ht : ∀ n n' n'' (h : n ≤ n') (h' : n' ≤ n''),
        (r n' n'' h').hom ≫ (r n n' h).hom = (r n n'' (h.trans h')).hom)
      (π : ∀ a, ofRestrictions x hx T r hr ht ⟶ A' a),
      ∀ a, ChainPoint.Hom.operation (π a) = f a ∧ ChainPoint.Hom.map (π a) = φ a := by
  classical
  let j : ∀ (n : ChainNode ρ) (a : heckeInputs ρ),
      testScheme (PuncturedDiscData.functionsFunctor.obj
          (((hf a).partNode n).disc (A' a).points)) ⟶
        testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)) := fun n a =>
    functionsTestHom X (toPartDisc (f a) (φ a) (hp a) ((hf a).partNode n)) ≫
      functionsTestHom X (ChainNode.discHom hx ((hf a).le_lift_partNode hρ n))
  have hj : ∀ n, IsPieces (j n) := fun n => by
    have : ∀ a, IsIso (functionsTestHom X
        (toPartDisc (f a) (φ a) (hp a) ((hf a).partNode n))) := fun a =>
      have := isIso_toPartDisc (f a) (φ a) (hp a) ((hf a).partNode n)
      inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map
        ((PuncturedDiscData.functionsFunctor.map _).op)))
    exact (isPieces_partDiscs hρ hf hx n).comp_iso fun a =>
      functionsTestHom X (toPartDisc (f a) (φ a) (hp a) ((hf a).partNode n))
  choose T hT using fun n => exists_torsor_of_pieces (hj n)
    fun a => (A' a).torsor ((hf a).partNode n)
  let q := fun n a => (hT n a).some
  have hw : ∀ {n n'} (h : n ≤ n') (a : heckeInputs ρ),
      functionsTestHom X (ChainNode.discHom (A' a).disjoint ((hf a).partNode_mono h)) ≫ j n a =
        j n' a ≫ functionsTestHom X (ChainNode.discHom hx h) := fun {n n'} h a => by
    refine (functionsTestHom_comp₃ _ _ _ (ChainNode.discHom hx h ≫
      ChainNode.discHom hx ((hf a).le_lift_partNode hρ n') ≫
        toPartDisc (f a) (φ a) (hp a) ((hf a).partNode n')) ?_).trans
      ((functionsTestHom_comp₃ _ _ _ _ rfl).symm.trans (Category.assoc _ _ _).symm)
    show 𝟙 R ≫ φ a ≫ 𝟙 _ = 𝟙 R ≫ 𝟙 R ≫ φ a
    simp only [Category.id_comp, Category.comp_id]
  choose r hr using fun n n' (h : n ≤ n') => exists_mapOver_of_pieces (hj n') (q n')
    (functionsTestHom X (ChainNode.discHom hx h))
    fun a => ((A' a).restrict ((hf a).partNode_mono h)).compOver (q n a) (hw h a)
  have hext : ∀ {n Y} {u v : (T n).tot ⟶ Y}, (∀ a, (q n a).hom ≫ u = (q n a).hom ≫ v) → u = v :=
    fun {n} _ _ _ e => ((hj n).torsor (q n)).hom_ext e
  have hr' : ∀ {n n'} (h : n ≤ n') a, (q n' a).hom ≫ (r n n' h).hom =
      ((A' a).restrict ((hf a).partNode_mono h)).hom ≫ (q n a).hom := fun h a => hr _ _ h a
  have hrefl : ∀ n, (r n n le_rfl).hom = 𝟙 _ := fun n => hext fun a => by
    rw [hr' le_rfl a, (A' a).restrict_refl, Category.id_comp, Category.comp_id]
  have htrans : ∀ n n' n'' (h : n ≤ n') (h' : n' ≤ n''),
      (r n' n'' h').hom ≫ (r n n' h).hom = (r n n'' (h.trans h')).hom := fun n n' n'' h h' =>
    hext fun a => by
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (r n n' h).hom) (hr' h' a))).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hr' h a))).trans ?_
      refine ((Category.assoc _ _ _).symm.trans ?_).trans (hr' (h.trans h') a).symm
      exact congrArg (· ≫ (q n a).hom) ((A' a).restrict_trans _ _)
  refine ⟨T, r, hrefl, htrans, fun a => ⟨f a, φ a, hp a, fun m => ((A' a).restrict
    ((hf a).partNode_lift hρ m).le).compOver (q (m.lift (f a)) a) ?_, fun {m m'} h => ?_⟩,
    fun a => ⟨rfl, rfl⟩⟩
  · refine functionsTestHom_comp₃ _ _ _ (toPartDisc (f a) (φ a) (hp a) m) ?_
    show 𝟙 R ≫ φ a ≫ 𝟙 _ = φ a
    simp only [Category.id_comp, Category.comp_id]
  · change ((A' a).restrict h).hom ≫ ((A' a).restrict _).hom ≫ (q _ a).hom =
      (((A' a).restrict _).hom ≫ (q _ a).hom) ≫ (r _ _ _).hom
    rw [Category.assoc, hr' (ChainNode.lift_monotone (f a) h) a, ← Category.assoc, ← Category.assoc,
      (A' a).restrict_trans, (A' a).restrict_trans]

end SatakeTheory.Factorisation
