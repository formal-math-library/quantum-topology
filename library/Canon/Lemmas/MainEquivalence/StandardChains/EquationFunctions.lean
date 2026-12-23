import Canon.Lemmas.MainEquivalence.StandardChains.GluedSteps
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.LabelUnits
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscFunction

/-!
# Equations of points as functions for the labels

Equations of the points of a tuple on the disc around them restrict to the discs of all nodes.
There they are invertible where their label is punctured or far away, and generate the ideal of the
graph of their point where this is the only one.  So chains of trivial bundles can be glued at them.

## Main definition and result

* `MainEquivalence.equationFunctions`: the functions.
* `MainEquivalence.graphsFunctionsIdeal_equationFunctions`: they are equations of the labels.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {ρ : FactorisationOperation.{v}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  (hx : IsClusterDisjoint X (colour ρ) x)

/-- The disc of a node lies in the disc around all labels, off those that are punctured or far. -/
def toNodeDisc {s : Set (Label ρ)} {n : ChainNode ρ}
    (h : ∀ i ∈ s, Near ρ n.support i → i ∈ n.punctured) : tupleDisc x s ⟶ n.disc x where
  map := 𝟙 R
  exists_eq q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨x i, by simp, by rw [PuncturedDiscData.testHom_id, Category.id_comp]⟩
  mem_punctured p hp := by
    obtain ⟨i, hi, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
    by_cases hn : Near ρ n.support i
    · exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, h i hi hn, rfl⟩)
    · refine Or.inr fun t q => ?_
      obtain ⟨l, hl, he⟩ := (ChainNode.mem_pointsAt _).1 q.2
      change _ ≠ _ ≫ _ ≫ q.1.left
      rw [← he]
      exact hx l i (fun hc => hn ⟨l, hl, (colour ρ).cluster.symm hc⟩) t PUnit.unit

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

omit hx in
/-- On a disc off a point the ideal of its graph is everything. -/
theorem comap_graphsIdeal_tupleDisc_eq_top {i : Label ρ}
    {g : tupleDiscScheme x {i} ⟶ X ⊗ testScheme R} (hg : IsDiscToCurve (tupleDisc x {i}) (𝟙 R) g) :
    (graphsIdeal fun _ : PUnit.{u + 1} => x i).comap g.left = ⊤ := by
  obtain ⟨b, hb⟩ := exists_discToComplement (fun _ : PUnit.{u + 1} => x i) (tupleDisc x {i}) (𝟙 R)
    fun _ => by
      rw [PuncturedDiscData.testHom_id, Category.id_comp]
      exact (Set.Finite.mem_toFinset _).2 ⟨i, rfl, rfl⟩
  obtain rfl := discToCurve_eq hb hg
  have h : (graphsIdeal fun _ : PUnit.{u + 1} => x i).comap
      (graphsComplementι fun _ : PUnit.{u + 1} => x i).left = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    exact TopologicalSpace.Closeds.ext (Set.eq_empty_of_forall_notMem fun y hy => y.2 hy)
  rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, h, Scheme.IdealSheafData.comap_top]

variable (f : Label ρ → functionsFunctor.obj (tupleDisc x ∅))

omit [IsAlgClosed k] in
/-- A function on the disc around all labels on the disc of a node. -/
@[reducible] def nodeFunction (i : Label ρ) (n : ChainNode ρ) : NodeFunctions x n :=
  (functionsFunctor.map (toNodeDisc (s := ∅) (n := n) hx fun _ h => h.elim)).hom (f i)

variable {f} (hf : IsDiscEquation (x ∘ ULift.down) f)

include hf in
/-- An equation of a point generates the ideal of its graph on the disc of every node. -/
theorem ideal_comap_graphsIdeal_node (i : Label ρ) {n : ChainNode ρ}
    {g : testScheme (functionsFunctor.obj (n.disc x)) ⟶ X ⊗ testScheme R}
    (hg : IsDiscToCurve (n.disc x) (𝟙 R) g) :
    ((graphsIdeal fun _ : PUnit.{u + 1} => x i).comap g.left).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {DiscSections.globalHom (n.disc x) (nodeFunction hx f i n)} := by
  let t := toNodeDisc (s := ∅) (n := n) hx fun _ h => h.elim
  have h := (isDiscToCurve_tupleDiscToCurve (x ∘ ULift.down.{u})).functionsTestHom_comp t
  rw [Category.id_comp] at h
  obtain rfl := discToCurve_eq h hg
  have : IsAffine (tupleDiscScheme x ∅).left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine (testScheme (functionsFunctor.obj (n.disc x))).left :=
    inferInstanceAs (IsAffine (Spec _))
  rw [Over.comp_left, Scheme.IdealSheafData.comap_comp]
  refine (congrArg (fun I : Scheme.IdealSheafData _ => (I.comap (functionsTestHom X t).left).ideal
    ⟨⊤, isAffineOpen_top _⟩) (hf i)).trans ?_
  rw [Scheme.IdealSheafData.ideal_comap_top_of_isAffine]
  refine (congrArg (Ideal.map _)
    (Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _)).trans ?_
  refine (Ideal.map_span _ _).trans (congrArg Ideal.span (Set.image_singleton.trans ?_))
  exact congrArg singleton congr($(Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (functionsFunctor.map t).hom.toRingHom)).hom (f i)).symm

/-- **Equations of the points of a tuple as functions for the labels.** -/
def equationFunctions : LabelFunctions hx where
  fn := nodeFunction hx f
  map_fn j n n' h := by
    have e : toNodeDisc (s := ∅) (n := n) hx (fun _ h => h.elim) ≫ ChainNode.discHom hx h =
        toNodeDisc (s := ∅) (n := n') hx fun _ h => h.elim :=
      PuncturedDiscData.Hom.ext (Category.id_comp _)
    exact congr($((functionsFunctor.map_comp _ _).symm.trans
      (congrArg functionsFunctor.map e)).hom (f j))
  isUnit_fn j n h := by
    obtain ⟨g, hg⟩ := exists_isDiscToCurve (tupleDisc x {j})
    have h₁ := hg.functionsTestHom_comp (toNodeDisc (n := n) hx (by rintro _ rfl; exact h))
    rw [Category.id_comp] at h₁
    have h₂ := ideal_comap_graphsIdeal_node hx hf j h₁
    rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, comap_graphsIdeal_tupleDisc_eq_top hg,
      Scheme.IdealSheafData.comap_top] at h₂
    have h₃ := (Ideal.span_singleton_eq_top.1 h₂.symm).map
      (Scheme.ΓSpecIso (.of (functionsFunctor.obj (n.disc x)))).hom.hom
    exact (congrArg IsUnit congr($((Scheme.ΓSpecIso (.of (functionsFunctor.obj
      (n.disc x)))).inv_hom_id).hom (nodeFunction hx f j n))).mp h₃

/-- They are equations of the labels. -/
theorem graphsFunctionsIdeal_equationFunctions {i : Label ρ} {n : ChainNode ρ}
    (hn : n.support = {i}) :
    graphsFunctionsIdeal (n.disc x) = Ideal.span {(equationFunctions hx hf).fn i n} := by
  obtain ⟨g, hg⟩ := exists_isDiscToCurve (n.disc x)
  obtain ⟨j, hj, e⟩ := exists_eq_toDisc_comp hg
  have hp (p : {p // p ∈ (n.disc x).points}) : p.1 = x i := by
    obtain ⟨l, hl, h⟩ := (ChainNode.mem_pointsAt _).1 p.2
    rw [hn] at hl
    rw [← h, hl]
  let : Unique {p // p ∈ (n.disc x).points} :=
    ⟨⟨⟨x i, (ChainNode.mem_pointsAt _).2 ⟨i, hn ▸ rfl, rfl⟩⟩⟩, fun p => Subtype.ext (hp p)⟩
  have hI : graphsIdeal (n.disc x).tuple = graphsIdeal fun _ : PUnit.{u + 1} => x i := by
    rw [graphsIdeal, graphsIdeal, Fintype.prod_unique, Fintype.prod_unique]
    rfl
  have h := ideal_comap_toDisc_pow hj 1
  rw [PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] at e
  rw [pow_one, pow_one, ← e, hI, ideal_comap_graphsIdeal_node hx hf i hg] at h
  have hi : Function.Injective (Ideal.map (DiscSections.globalHom (n.disc x))) :=
    Function.LeftInverse.injective (g := Ideal.comap (DiscSections.globalHom (n.disc x)))
      fun _ => Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of (functionsFunctor.obj (n.disc x)))).inv)
  exact hi (h.symm.trans ((Ideal.map_span _ _).trans (congrArg _ Set.image_singleton)).symm)

end MainEquivalence

end
