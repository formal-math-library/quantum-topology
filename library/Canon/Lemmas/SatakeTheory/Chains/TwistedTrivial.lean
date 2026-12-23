import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures

/-!
# The chain of one modification given by a loop

For one step at one point, an element of the group over the punctured disc glues the trivial
bundle on the disc to itself off the point.  This gives a chain with trivial bundles at all nodes
whose comparison of the two bundles off the point is left translation by that element.

## Main definitions

* `SatakeTheory.translateMap f a`: trivial bundles over `f`, translated on the left by `a`.
* `SatakeTheory.loopPoint x g`: the chain of one modification by the loop `g`.

## Main results

* `SatakeTheory.loopPoint_restrict_hom`: the restriction from the bundle after the step, off the
  point, is translation by `g`.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation

open scoped MonObj

namespace SatakeTheory

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

section Translate

variable {Y Y' Y'' : Over (Spec (CommRingCat.of k))}

/-- Translation of the trivial bundle on the left by an element over its base. -/
def translateIso (a : Y ⟶ G) : Y ⊗ G ≅ Y ⊗ G where
  hom := lift (fst Y G) ((fst Y G ≫ a) * snd Y G)
  inv := lift (fst Y G) ((fst Y G ≫ a)⁻¹ * snd Y G)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]

/-- The map of trivial bundles over `f` translated on the left by an element over the source. -/
def translateMap (f : Y' ⟶ Y) (a : Y' ⟶ G) :
    SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y) where
  hom := lift (fst Y' G ≫ f) ((fst Y' G ≫ a) * snd Y' G)
  isPullback := by
    have h := (IsPullback.of_horiz_isIso (fst := (translateIso a).hom) (snd := fst Y' G)
      (f := fst Y' G) (g := 𝟙 Y') ⟨by simp [translateIso]⟩).paste_horiz (isPullback_map_fst f G)
    rw [Category.id_comp] at h
    have e : (translateIso a).hom ≫ lift (fst Y' G ≫ f) (snd Y' G) =
        lift (fst Y' G ≫ f) ((fst Y' G ≫ a) * snd Y' G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [translateIso]
    exact e ▸ h
  act_hom := by
    change lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫
        lift (fst Y' G ≫ f) ((fst Y' G ≫ a) * snd Y' G) =
      lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ f) ((fst Y' G ≫ a) * snd Y' G))
          (snd (Y' ⊗ G) G) ≫
        lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G)
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc]

/-- Translation by the unit over an identity changes nothing. -/
theorem translateMap_self {f : Y ⟶ Y} (e : f = 𝟙 Y) :
    (translateMap (G := G) f 1).hom = 𝟙 _ := by
  subst e
  change lift (fst Y G ≫ 𝟙 Y) ((fst Y G ≫ 1) * snd Y G) = 𝟙 (Y ⊗ G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]

/-- Translations compose by multiplying. -/
theorem translateMap_comp {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} {h : Y'' ⟶ Y} (e : g ≫ f = h)
    (a : Y' ⟶ G) (b : Y'' ⟶ G) :
    (translateMap g b).hom ≫ (translateMap f a).hom = (translateMap h ((g ≫ a) * b)).hom := by
  subst e
  change lift (fst Y'' G ≫ g) ((fst Y'' G ≫ b) * snd Y'' G) ≫
      lift (fst Y' G ≫ f) ((fst Y' G ≫ a) * snd Y' G) =
    lift (fst Y'' G ≫ g ≫ f) ((fst Y'' G ≫ ((g ≫ a) * b)) * snd Y'' G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc]

end Translate

/-- The identity of the colour with one label. -/
abbrev oneStep : FactorisationOperation.{w} :=
  identity (FactorisationColour.whole 0 true)

/-- The node that looks at the point, punctured there, before the step. -/
def offNode : ChainNode oneStep.{w} where
  support := Set.univ
  punctured := Set.univ
  inputs := ∅
  isHecke := rfl
  punctured_subset := subset_rfl
  inputs_subset := Set.empty_subset _
  mem_of_precedes _ _ _ h := h.elim

/-- A node restricts from the punctured one when all its labels are punctured. -/
theorem offNode_le {n : ChainNode oneStep.{w}} (h : n.support ⊆ n.punctured) : offNode ≤ n :=
  ⟨Set.subset_univ _, fun j _ ⟨i, hi, _⟩ => Subsingleton.elim (α := Fin 1) i j ▸ h hi,
    fun _ _ j _ ⟨i, hi, _⟩ => Subsingleton.elim (α := Fin 1) i j ▸ h hi⟩

/-- Restriction keeps all labels punctured. -/
theorem support_subset_of_le {n n' : ChainNode oneStep.{w}} (hn : n ≤ n')
    (h : n.support ⊆ n.punctured) : n'.support ⊆ n'.punctured :=
  fun j hj => hn.2.1 j (h (hn.1 hj)) ⟨j, hj, (colour oneStep).cluster.refl _⟩

/-- The step is made at both of two nodes or at neither, unless the smaller disc is punctured. -/
theorem inputs_eq_of_le {n n' : ChainNode oneStep.{w}} (hn : n ≤ n')
    (h : ¬ n'.support ⊆ n'.punctured) : n.inputs = n'.inputs := by
  obtain ⟨j, hj, hj'⟩ := Set.not_subset.1 h
  refine Set.ext fun a => ?_
  by_contra ha
  refine hj' (hn.2.2 a ha j ⟨?_, (0 : Fin 1), ?_⟩ ⟨j, hj, (colour oneStep).cluster.refl _⟩)
  · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  · exact Subsingleton.elim (α := Fin 1) _ _

variable {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X)

/-- The one point is disjoint from those of other clusters. -/
theorem disjoint_point : IsClusterDisjoint X (colour oneStep.{w}) (fun _ => x) :=
  fun _ _ h => absurd trivial h

variable [IsProper X.hom]

/-- The loops at the point: the elements over its punctured disc. -/
abbrev Loop : Type u :=
  testScheme (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x)) ⟶ G

variable {x} (g : Loop.{u, w} (G := G) x)

open Classical in
/-- The loop on the disc of a node where it is defined, and the unit elsewhere. -/
def loopAt (n : ChainNode oneStep.{w}) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G :=
  if h : n.support ⊆ n.punctured then
    functionsTestHom X (ChainNode.discHom (disjoint_point x) (offNode_le h)) ≫ g
  else 1

open Classical in
/-- At the disc of `m`, the frame of the node `n` read in that before the step. -/
def frameAt (n m : ChainNode oneStep.{w}) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc fun _ => x)) ⟶ G :=
  if n.inputs.Nonempty then loopAt g m else 1

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The frame depends on the inputs of the node alone. -/
theorem frameAt_congr {n n' m : ChainNode oneStep.{w}} (h : n.inputs = n'.inputs) :
    frameAt g n m = frameAt g n' m :=
  by classical exact if_congr (by rw [h]) rfl rfl

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Restriction takes frames to frames, as far as both nodes are concerned. -/
theorem comp_frame {n m m' : ChainNode oneStep.{w}} (h : m ≤ m')
    (hm : m.support ⊆ m.punctured) :
    functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ frameAt g n m =
      frameAt g n m' := by
  unfold frameAt
  split_ifs
  · rw [loopAt, loopAt, dif_pos hm, dif_pos (support_subset_of_le h hm), ← Category.assoc,
      ChainPoint.functionsTestHom_comp (ChainNode.discHom (disjoint_point x) (offNode_le hm))
        (ChainNode.discHom (disjoint_point x) h)
        (ChainNode.discHom (disjoint_point x) (offNode_le (support_subset_of_le h hm)))
        (Category.id_comp _)]
  · exact MonObj.comp_one _

/-- The element by which the bundle at `n'` is translated into that at `n`. -/
def transition (n n' : ChainNode oneStep.{w}) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n'.disc fun _ => x)) ⟶ G :=
  (frameAt g n n')⁻¹ * frameAt g n' n'

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Nothing is translated where the step is made at both or at neither. -/
theorem transition_eq_one {n n' : ChainNode oneStep.{w}} (h : n.inputs = n'.inputs) :
    transition g n n' = 1 := by
  rw [transition, frameAt_congr g h, inv_mul_cancel]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The transitions are a cocycle. -/
theorem transition_mul {n n' n'' : ChainNode oneStep.{w}} (h : n ≤ n') (h' : n' ≤ n'') :
    (functionsTestHom X (ChainNode.discHom (disjoint_point x) h') ≫ transition g n n') *
      transition g n' n'' = transition g n n'' := by
  by_cases hp : n'.support ⊆ n'.punctured
  · rw [transition, transition, transition, MonObj.comp_mul, GrpObj.comp_inv,
      comp_frame g h' hp, comp_frame g h' hp]
    group
  · have e := inputs_eq_of_le h hp
    rw [transition_eq_one g e, MonObj.comp_one, one_mul]
    rw [transition, transition, frameAt_congr g e]

variable (x) in
/-- **The chain of one modification by a loop**: trivial bundles, glued off the point by left
translation by the loop. -/
def loopPoint : ChainPoint.{u, w} X G where
  operation := oneStep
  algebra := R
  points _ := x
  disjoint := disjoint_point x
  torsor _ := SchemeTorsor.trivial G _
  restrict {n n'} h :=
    translateMap (functionsTestHom X (ChainNode.discHom (disjoint_point x) h)) (transition g n n')
  restrict_refl n := by
    have e : transition g n n = 1 := transition_eq_one g rfl
    simp only [e]
    exact translateMap_self (ChainPoint.Sanity.functionsTestHom_eq_id _ rfl)
  restrict_trans {n n' n''} h h' := by
    rw [translateMap_comp (ChainPoint.functionsTestHom_comp (ChainNode.discHom (disjoint_point x) h)
      (ChainNode.discHom (disjoint_point x) h')
      (ChainNode.discHom (disjoint_point x) (h.trans h')) (Category.id_comp _)),
      transition_mul g h h']

/-- The punctured node after the step. -/
def offNodeAfter : ChainNode oneStep.{w} :=
  { offNode with
    inputs := Set.univ
    inputs_subset := fun _ _ => ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
    mem_of_precedes := fun _ _ _ _ => trivial }

/-- Off the point the bundle after the step is carried to the one before by the loop. -/
theorem loopPoint_restrict_hom :
    ((loopPoint x g).restrict (n := offNode) (n' := offNodeAfter)
        (offNode_le (n := offNodeAfter) subset_rfl)).hom =
      (translateMap (functionsTestHom X (ChainNode.discHom (disjoint_point x)
          (offNode_le (n := offNodeAfter) subset_rfl)))
        (functionsTestHom X (ChainNode.discHom (disjoint_point x)
          (offNode_le (n := offNodeAfter) subset_rfl)) ≫ g)).hom := by
  have e : transition g offNode offNodeAfter =
      functionsTestHom X (ChainNode.discHom (disjoint_point x)
        (offNode_le (n := offNodeAfter) subset_rfl)) ≫ g := by
    have h₀ : ¬ (offNode.{w}).inputs.Nonempty := Set.not_nonempty_empty
    have h₁ : (offNodeAfter.{w}).inputs.Nonempty := ⟨(0 : Fin 1), trivial⟩
    rw [transition, frameAt, frameAt, if_neg h₀, if_pos h₁, loopAt,
      dif_pos (show (offNodeAfter.{w}).support ⊆ offNodeAfter.punctured from subset_rfl)]
    simp
  exact congrArg (fun a => (translateMap _ a).hom) e

end SatakeTheory

end
