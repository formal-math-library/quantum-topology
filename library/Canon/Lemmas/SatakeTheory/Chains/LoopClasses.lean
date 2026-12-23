import Canon.Lemmas.LanglandsTheory.CartanPosition.Disc
import Canon.Lemmas.LanglandsSpectral.HK.DiscMonogenic
import Canon.Lemmas.LanglandsStatement.Hecke.DiscMaps
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.LanglandsTheory.PuncturedDiscTwoPoints
import Canon.Lemmas.SatakeTheory.Chains.TwistedTrivial
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.GroupScheme.MultiplicativeGroupField
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Chains of one modification and classes of loops

Two chains of one modification by loops are isomorphic over the point when the loops lie in the
same double coset of the group over the disc.  For the multiplicative group at a rational point of
a curve the coordinate is not in the coset of the unit.

## Main results

* `SatakeTheory.exists_hom_loopPoint_iff`: morphisms over the identities and double cosets.
* `SatakeTheory.exists_loop_not_hom_one`: a chain that is not isomorphic to that of the unit.
* `SatakeTheory.loopPoint_one`: the chain of the unit is that of trivial bundles.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation

open scoped MonObj

namespace SatakeTheory

section Translations

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {Y Y' : Over (Spec (CommRingCat.of k))}

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- An equivariant map of products with the group is a translation on the left. -/
theorem eq_translation {f : Y' ⟶ Y} {q : Y' ⊗ G ⟶ Y ⊗ G} (hfst : q ≫ fst Y G = fst Y' G ≫ f)
    (hact : lift (fst (Y' ⊗ G) G ≫ fst Y' G)
        ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫ q =
      lift (fst (Y' ⊗ G) G ≫ q) (snd (Y' ⊗ G) G) ≫
        lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G)) :
    q = lift (fst Y' G ≫ f) ((fst Y' G ≫ lift (𝟙 Y') 1 ≫ q ≫ snd Y G) * snd Y' G) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by rw [hfst, lift_fst]) ?_
  have h := congrArg
    (fun z => lift (lift (fst Y' G) 1) (snd Y' G) ≫ z ≫ snd Y G) hact
  simp only [Category.assoc, comp_lift_assoc, comp_lift, MonObj.comp_mul, lift_fst, lift_snd,
    lift_fst_assoc, one_mul, lift_fst_snd, Category.id_comp] at h
  rw [lift_snd]
  conv_lhs => rw [h]
  congr 1
  rw [← Category.assoc (fst Y' G), comp_lift, Category.comp_id, MonObj.comp_one]

/-- A map of trivial bundles is a translation on the left. -/
theorem exists_eq_translateMap (f : Y' ⟶ Y)
    (m : SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y)) :
    ∃ a : Y' ⟶ G, m.hom = (translateMap f a).hom :=
  ⟨_, eq_translation (q := m.hom) m.isPullback.w m.act_hom⟩

/-- Translations over one map are those of one element only. -/
theorem translateMap_injective (f : Y' ⟶ Y) {a b : Y' ⟶ G}
    (h : (translateMap f a).hom = (translateMap f b).hom) : a = b := by
  have h' := congrArg (fun z => lift (𝟙 Y') (1 : Y' ⟶ G) ≫ z ≫ snd Y G) h
  change lift (𝟙 Y') 1 ≫ lift (fst Y' G ≫ f) ((fst Y' G ≫ a) * snd Y' G) ≫ snd Y G =
    lift (𝟙 Y') 1 ≫ lift (fst Y' G ≫ f) ((fst Y' G ≫ b) * snd Y' G) ≫ snd Y G at h'
  rw [lift_snd, lift_snd, MonObj.comp_mul, MonObj.comp_mul, lift_fst_assoc, lift_fst_assoc,
    lift_snd, mul_one, mul_one, Category.id_comp, Category.id_comp] at h'
  exact h'

/-- Translation by the unit is the map of trivial bundles. -/
theorem translateMap_one (f : Y' ⟶ Y) :
    translateMap f (1 : Y' ⟶ G) = ChainPoint.Sanity.trivialMap f :=
  SchemeTorsor.MapOver.ext
    (congrArg (lift (fst Y' G ≫ f)) (by rw [MonObj.comp_one, one_mul]))

/-- Two composites of translations over one map agree exactly when their elements do. -/
theorem translateMap_comp_eq_iff {Y₁ Y₁' Y₂ Y₂' : Over (Spec (CommRingCat.of k))} {r : Y₂ ⟶ Y₁}
    {l : Y₁ ⟶ Y₁'} {l' : Y₂ ⟶ Y₂'} {r' : Y₂' ⟶ Y₁'} (e : l' ≫ r' = r ≫ l) (b : Y₂ ⟶ G)
    (a : Y₁ ⟶ G) (a' : Y₂ ⟶ G) (b' : Y₂' ⟶ G) :
    (translateMap r b).hom ≫ (translateMap l a).hom =
        (translateMap l' a').hom ≫ (translateMap r' b').hom ↔
      (r ≫ a) * b = (l' ≫ b') * a' := by
  rw [translateMap_comp rfl a b, translateMap_comp e b' a']
  exact ⟨translateMap_injective _, fun h => by rw [h]⟩

end Translations

section Classes

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}

/-- The node of the whole disc before the step. -/
def diskNode : ChainNode oneStep.{w} :=
  { offNode with
    punctured := ∅
    punctured_subset := Set.empty_subset _ }

/-- The node of the whole disc after the step. -/
def diskNodeAfter : ChainNode oneStep.{w} :=
  { offNodeAfter with
    punctured := ∅
    punctured_subset := Set.empty_subset _ }

/-- The whole disc restricts to the punctured one. -/
theorem diskNode_le : diskNode.{w} ≤ offNode :=
  ⟨subset_rfl, fun _ h => h.elim, fun _ h => absurd Iff.rfl h⟩

/-- The same after the step. -/
theorem diskNodeAfter_le : diskNodeAfter.{w} ≤ offNodeAfter :=
  ⟨subset_rfl, fun _ h => h.elim, fun _ h => absurd Iff.rfl h⟩

variable (x) in
/-- The elements over the disc. -/
abbrev Arc : Type u :=
  testScheme (PuncturedDiscData.functionsFunctor.obj (diskNode.{w}.disc fun _ => x)) ⟶ G

/-- An element over the disc as a loop. -/
def arcLoop (b : Arc.{u, w} (G := G) x) : Loop.{u, w} (G := G) x :=
  functionsTestHom X (ChainNode.discHom (disjoint_point x) diskNode_le) ≫ b

/-- An element over the disc on the disc of a node. -/
def arcAt (b : Arc.{u, w} (G := G) x) (n : ChainNode oneStep.{w}) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G :=
  functionsTestHom X
    ({ map := 𝟙 R
       exists_eq := fun q hq => by
        obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩,
          (congrArg (· ≫ x) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)⟩
       mem_punctured := fun p hp => by
        obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
        exact hi.elim } : diskNode.{w}.disc (fun _ => x) ⟶ n.disc fun _ => x) ≫ b

omit [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Restrictions of an element over the disc are compatible. -/
theorem comp_arcAt {b : Arc.{u, w} (G := G) x} {n n' : ChainNode oneStep.{w}}
    {f : n.disc (fun _ => x) ⟶ n'.disc fun _ => x} (hf : f.map = 𝟙 R) :
    functionsTestHom X f ≫ arcAt b n = arcAt b n' := by
  unfold arcAt
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b)
    (ChainPoint.functionsTestHom_comp _ f _ ((Category.id_comp _).trans hf)))

/-- The element translating the bundle of the second chain to that of the first at a node. -/
def intertwiner (b₀ b₁ : Arc.{u, w} (G := G) x) (n : ChainNode oneStep.{w}) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G :=
  haveI := Classical.dec n.inputs.Nonempty
  if n.inputs.Nonempty then arcAt b₁ n else arcAt b₀ n

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Between the punctured nodes the transition is the loop. -/
theorem transition_off (g : Loop.{u, w} (G := G) x) : transition g offNode offNodeAfter = g := by
  have h₀ : ¬ (offNode.{w}).inputs.Nonempty := Set.not_nonempty_empty
  have h₁ : (offNodeAfter.{w}).inputs.Nonempty := ⟨(0 : Fin 1), trivial⟩
  rw [transition, frameAt, frameAt, if_neg h₀, if_pos h₁, loopAt,
    dif_pos (show (offNodeAfter.{w}).support ⊆ offNodeAfter.punctured from subset_rfl),
    inv_one, one_mul]
  exact (congrArg (· ≫ g) (ChainPoint.Sanity.functionsTestHom_eq_id
    (D := offNode.{w}.disc fun _ => x) _ rfl)).trans (Category.id_comp g)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The intertwiners of a double coset relation intertwine all transitions. -/
theorem intertwiner_transition {g g' : Loop.{u, w} (G := G) x}
    {b₀ b₁ : Arc.{u, w} (G := G) x} (hb : arcLoop b₀ * g' = g * arcLoop b₁)
    {n n' : ChainNode oneStep.{w}} (h : n ≤ n') :
    (functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ intertwiner b₀ b₁ n) *
      transition g' n n' = transition g n n' * intertwiner b₀ b₁ n' := by
  classical
  have hc : ∀ b : Arc.{u, w} (G := G) x,
      functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ arcAt b n = arcAt b n' :=
    fun b => comp_arcAt rfl
  by_cases hs : n'.support ⊆ n'.punctured
  · have e : arcAt b₀ n' * loopAt g' n' = loopAt g n' * arcAt b₁ n' := by
      let q := functionsTestHom X (ChainNode.discHom (disjoint_point x) (offNode_le hs))
      have hq : ∀ b : Arc.{u, w} (G := G) x, q ≫ arcLoop b = arcAt b n' := fun b =>
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b)
          (ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)))
      have := congrArg (q ≫ ·) hb
      simp only [MonObj.comp_mul, hq] at this
      rw [loopAt, loopAt, dif_pos hs, dif_pos hs]
      exact this
    simp only [intertwiner, transition, frameAt]
    split_ifs with h₁ h₂ <;> simp only [hc, inv_one, one_mul, mul_one, inv_mul_cancel]
    · rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e, mul_inv_cancel_right]
    · exact e
  · have e := inputs_eq_of_le h hs
    rw [transition_eq_one g e, transition_eq_one g' e, mul_one, one_mul]
    simp only [intertwiner, e]
    split_ifs <;> exact hc _

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A transition read at lifts along the identity is the transition. -/
theorem comp_transition_of_eq (g : Loop.{u, w} (G := G) x) {m m' n n' : ChainNode oneStep.{w}}
    (hm : m = n) (hm' : m' = n') (q : m'.disc (fun _ => x) ⟶ n'.disc fun _ => x)
    (hq : q.map = 𝟙 R) : functionsTestHom X q ≫ transition g m m' = transition g n n' := by
  subst hm hm'
  rw [ChainPoint.Sanity.functionsTestHom_eq_id q hq, Category.id_comp]

/-- The translation by an element at a node, between the bundles of two chains of loops there. -/
def nodeMap (g g' : Loop.{u, w} (G := G) x)
    (hp : ∀ i, (loopPoint x g').points i =
      testHom (𝟙 R) ≫ (loopPoint x g).points (labelMap (𝟙 oneStep.{w}) i))
    (n : ChainNode oneStep.{w})
    (a : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G) :
    SchemeTorsor.MapOver (functionsTestHom X
      (ChainPoint.liftDiscHom (A := loopPoint x g) (B := loopPoint x g') (𝟙 _) (𝟙 R) hp n))
      ((loopPoint x g').torsor n) ((loopPoint x g).torsor (n.lift (𝟙 _))) :=
  translateMap _ a

/-- Naturality of translations along the identity is the intertwining of transitions. -/
theorem naturality_iff (g g' : Loop.{u, w} (G := G) x)
    (hp : ∀ i, (loopPoint x g').points i =
      testHom (𝟙 R) ≫ (loopPoint x g).points (labelMap (𝟙 oneStep.{w}) i))
    {n n' : ChainNode oneStep.{w}} (h : n ≤ n')
    (a : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G)
    (a' : testScheme (PuncturedDiscData.functionsFunctor.obj (n'.disc fun _ => x)) ⟶ G) :
    ((loopPoint x g').restrict h).hom ≫ (nodeMap g g' hp n a).hom =
      (nodeMap g g' hp n' a').hom ≫
        ((loopPoint x g).restrict (ChainNode.lift_monotone (𝟙 oneStep.{w}) h)).hom ↔
      (functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ a) * transition g' n n' =
        transition g n n' * a' := by
  dsimp only [loopPoint, nodeMap]
  rw [translateMap_comp_eq_iff]
  case e =>
    exact ChainPoint.Sanity.functionsTestHom_square _ _ _ _
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  rw [comp_transition_of_eq g (ChainNode.lift_id n) (ChainNode.lift_id n') _ rfl]

/-- The morphism of a double coset relation. -/
def cosetHom {g g' : Loop.{u, w} (G := G) x} {b₀ b₁ : Arc.{u, w} (G := G) x}
    (hb : arcLoop b₀ * g' = g * arcLoop b₁) : ChainPoint.Hom (loopPoint x g) (loopPoint x g') where
  operation := 𝟙 _
  map := 𝟙 R
  points_eq i := by simp [loopPoint, PuncturedDiscData.testHom_id]
  torsor n := nodeMap g g' (fun i => by simp [loopPoint, PuncturedDiscData.testHom_id]) n
    (intertwiner b₀ b₁ n)
  naturality {n n'} h :=
    (naturality_iff g g' (fun i => by simp [loopPoint, PuncturedDiscData.testHom_id]) h
      (intertwiner b₀ b₁ n) (intertwiner b₀ b₁ n')).2 (intertwiner_transition hb h)

/-- A morphism over the identities gives a double coset relation. -/
theorem exists_coset_of_hom {g g' : Loop.{u, w} (G := G) x}
    (f : ChainPoint.Hom (loopPoint x g) (loopPoint x g')) (ho : f.operation = 𝟙 _)
    (hm : f.map = 𝟙 R) :
    ∃ b₀ b₁ : Arc.{u, w} (G := G) x, arcLoop b₀ * g' = g * arcLoop b₁ := by
  obtain ⟨o, φ, hp, t, nat⟩ := f
  dsimp only at ho hm
  subst ho hm
  have ht : ∀ n : ChainNode oneStep.{w},
      ∃ a : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G,
        t n = nodeMap g g' hp n a := fun n =>
    (exists_eq_translateMap _ (t n)).imp fun _ h => SchemeTorsor.MapOver.ext h
  choose a ha using ht
  obtain rfl : t = fun n => nodeMap g g' hp n (a n) := funext ha
  have key : ∀ {n n' : ChainNode oneStep.{w}} (h : n ≤ n'),
      (functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ a n) * transition g' n n' =
        transition g n n' * a n' := fun {n n'} h =>
    (naturality_iff g g' hp h (a n) (a n')).1 (nat h)
  have same : ∀ {n n' : ChainNode oneStep.{w}} (h : n ≤ n'), n.inputs = n'.inputs →
      functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ a n = a n' := by
    intro n n' h e
    simpa only [transition_eq_one g' e, transition_eq_one g e, mul_one, one_mul] using key h
  refine ⟨a diskNode, a diskNodeAfter, ?_⟩
  have h₁ := key (offNode_le (n := offNodeAfter) subset_rfl)
  have h₀ := same diskNode_le rfl
  have h₂ := same diskNodeAfter_le rfl
  have eid : functionsTestHom X (ChainNode.discHom (disjoint_point x)
      (offNode_le (n := offNodeAfter) subset_rfl)) = 𝟙 _ :=
    ChainPoint.Sanity.functionsTestHom_eq_id (D := offNode.{w}.disc fun _ => x) _ rfl
  rw [transition_off g, transition_off g', ← h₂] at h₁
  refine Eq.trans ?_ h₁
  refine congrArg (· * g') ?_
  refine Eq.trans ?_ ((congrArg (· ≫ a offNode) eid).trans (Category.id_comp _)).symm
  exact h₀

/-- **Morphisms over the identities, between chains of one modification, are the relations of a
double coset of the group over the disc.** -/
theorem exists_hom_loopPoint_iff (g g' : Loop.{u, w} (G := G) x) :
    (∃ f : ChainPoint.Hom (loopPoint x g) (loopPoint x g'), f.operation = 𝟙 _ ∧ f.map = 𝟙 R) ↔
      ∃ b₀ b₁ : Arc.{u, w} (G := G) x, arcLoop b₀ * g' = g * arcLoop b₁ :=
  ⟨fun ⟨f, ho, hm⟩ => exists_coset_of_hom f ho hm,
    fun ⟨_, _, hb⟩ => ⟨cosetHom hb, rfl, rfl⟩⟩

/-- The chain of the unit is that of trivial bundles with their restrictions. -/
theorem loopPoint_one : loopPoint x (1 : Loop.{u, w} (G := G) x) =
    ChainPoint.Sanity.trivialPoint oneStep.{w} (fun _ => x) (disjoint_point x) := by
  have ht : ∀ n n' : ChainNode oneStep.{w}, transition (1 : Loop.{u, w} (G := G) x) n n' = 1 := by
    intro n n'
    simp [transition, frameAt, loopAt]
  simp only [loopPoint, ChainPoint.Sanity.trivialPoint, ht, translateMap_one]

end Classes

section MultiplicativeGroup

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

open scoped LaurentPolynomial PowerSeries LaurentSeries

/-- The multiplicative group is flat. -/
instance : Flat (GroupScheme.multiplicativeGroupOver k).X.hom :=
  GroupScheme.flat_multiplicativeGroupOver k

/-- The multiplicative group is locally of finite presentation. -/
instance : LocallyOfFinitePresentation (GroupScheme.multiplicativeGroupOver k).X.hom :=
  GroupScheme.locallyOfFinitePresentation_multiplicativeGroupOver k

omit [IsAlgClosed k] in
/-- A unit on a smaller disc that is no unit of a larger one is a point of the multiplicative
group that does not extend. -/
theorem exists_point_ne_restriction {D₀ D : PuncturedDiscData X} (δ : D₀ ⟶ D)
    (t : (PuncturedDiscData.functionsFunctor.obj D : Type u)ˣ)
    (h : ∀ a : (PuncturedDiscData.functionsFunctor.obj D₀ : Type u)ˣ,
      (PuncturedDiscData.functionsFunctor.map δ).hom a.val ≠ t.val) :
    ∃ p : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ (GroupScheme.multiplicativeGroupOver k).X,
      ∀ b : testScheme (PuncturedDiscData.functionsFunctor.obj D₀) ⟶ (GroupScheme.multiplicativeGroupOver k).X,
        p ≠ functionsTestHom X δ ≫ b := by
  let φ : k[T;T⁻¹] →ₐ[k] (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
    AddMonoidAlgebra.lift k (PuncturedDiscData.functionsFunctor.obj D : Type u) ℤ
      ((Units.coeHom _).comp
        (zpowersHom (PuncturedDiscData.functionsFunctor.obj D : Type u)ˣ t))
  have hφ : φ (LaurentPolynomial.T 1) = t.val := by
    simp [φ, LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]
  refine ⟨testHom (CommAlgCat.ofHom φ : CommAlgCat.of k k[T;T⁻¹] ⟶ _), fun b hb => ?_⟩
  let β : Spec (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D₀)) ⟶
      Spec (CommRingCat.of k[T;T⁻¹]) := b.left
  have h₁ : Spec.map (CommRingCat.ofHom φ.toRingHom) =
      Spec.map (CommRingCat.ofHom (PuncturedDiscData.functionsFunctor.map δ).hom.toRingHom) ≫
        Spec.map (Spec.preimage β) :=
    (congrArg CommaMorphism.left hb).trans (congrArg (_ ≫ ·) (Spec.map_preimage β).symm)
  have h₂ := Spec.map_injective (h₁.trans (Spec.map_comp _ _).symm)
  refine h (((LaurentPolynomial.isUnit_T 1).map (Spec.preimage β).hom).unit) ?_
  exact (congrArg (fun z => z.hom (LaurentPolynomial.T 1)) h₂).symm.trans hφ

/-- **At a rational point the coordinate, as a loop in the multiplicative group, gives a chain
that no translation over the disc takes to that of the unit.** -/
theorem exists_loop_not_hom_one (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ g : Loop.{u, w} (G := (GroupScheme.multiplicativeGroupOver k).X) x,
      ¬ ∃ f : ChainPoint.Hom (loopPoint x g) (loopPoint x 1), f.operation = 𝟙 _ ∧ f.map = 𝟙 _ := by
  classical
  let D₀ := diskNode.{w}.disc fun _ => x
  let D := offNode.{w}.disc fun _ => x
  let δ : D₀ ⟶ D := ChainNode.discHom (disjoint_point x) diskNode_le
  have hx : x ∈ D.points := (ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, rfl⟩
  let i : {p // p ∈ D.points} := ⟨x, hx⟩
  have : Subsingleton {p // p ∈ D.points} := ⟨fun p q => Subtype.ext <| by
    obtain ⟨_, -, hp⟩ := (ChainNode.mem_pointsAt _).1 p.2
    obtain ⟨_, -, hq⟩ := (ChainNode.mem_pointsAt _).1 q.2
    exact hp.symm.trans hq⟩
  obtain ⟨ϖ, e, hϖ, he⟩ := LanglandsTheory.exists_algEquiv_powerSeries_discRing (R := k) D.tuple i
  obtain ⟨e', he'⟩ := LanglandsTheory.exists_ringEquiv_laurentSeries D.tuple i
    (P := D.puncturedLabels) (show i.1 ∈ D.punctured from hx) e hϖ he
  obtain ⟨t, ht⟩ : IsUnit (e'.symm (algebraMap k⟦X⟧ k⸨X⸩ PowerSeries.X)) :=
    (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2
      PowerSeries.X_ne_zero)).map _
  have hD₀ : D₀.punctured = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨_, hq, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hq.elim
  obtain ⟨g, hg⟩ := exists_point_ne_restriction δ t fun v hv => by
    have hbij : Function.Bijective (toPuncturedAt D₀.tuple D₀.puncturedLabels).hom := by
      have hm : ∀ {U : (Spec (discRing D₀.tuple)).Opens}, U = ⊤ →
          IsIso ((Spec (discRing D₀.tuple)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
        rintro _ rfl
        rw [Subsingleton.elim (homOfLE _).op (𝟙 _), CategoryTheory.Functor.map_id]
        infer_instance
      have := hm (U := puncturedAt D₀.tuple D₀.puncturedLabels) <| eq_top_iff.2 fun z _ hz => by
        obtain ⟨p, hp, -⟩ := Set.mem_iUnion₂.1 hz
        change p.1 ∈ D₀.punctured at hp
        rw [hD₀] at hp
        cases hp
      have : IsIso (toPuncturedAt D₀.tuple D₀.puncturedLabels) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance this
      exact ConcreteCategory.bijective_of_isIso (toPuncturedAt D₀.tuple D₀.puncturedLabels)
    obtain ⟨a, ha⟩ := hbij.2 v.val
    have hunit : IsUnit a := (isUnit_map_iff
      (RingEquiv.ofBijective _ hbij) a).1
        (show IsUnit ((toPuncturedAt D₀.tuple D₀.puncturedLabels).hom a) from ha ▸ v.isUnit)
    have hd : (PuncturedDiscData.isSubtuple δ).discMap = 𝟙 _ :=
      (PuncturedDiscData.isSubtuple δ).discMap_id (PuncturedDiscData.testHom_id _)
    have hto : toPuncturedAt D₀.tuple D₀.puncturedLabels ≫ PuncturedDiscData.functionsMap δ =
        (PuncturedDiscData.isSubtuple δ).discMap ≫ toPuncturedAt D.tuple D.puncturedLabels :=
      ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple δ).discMap
        (PuncturedDiscData.puncturedAt_le δ)
    have hta : (toPuncturedAt D.tuple D.puncturedLabels).hom a =
        t.val := by
      refine Eq.trans ?_ hv
      refine Eq.trans ?_ (congrArg (PuncturedDiscData.functionsFunctor.map δ).hom ha)
      refine Eq.trans ?_ (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hto) a).symm
      exact (congrArg (toPuncturedAt D.tuple D.puncturedLabels).hom
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hd) a)).symm
    have hea : e a = PowerSeries.X := by
      apply FaithfulSMul.algebraMap_injective k⟦X⟧ k⸨X⸩
      exact (he' a).symm.trans ((congrArg e' (hta.trans ht)).trans (e'.apply_symm_apply _))
    have hX' : IsUnit (PowerSeries.constantCoeff (PowerSeries.X : k⟦X⟧)) :=
      (hea ▸ hunit.map e).map PowerSeries.constantCoeff
    rw [PowerSeries.constantCoeff_X] at hX'
    exact not_isUnit_zero hX'
  refine ⟨g, fun hf => ?_⟩
  obtain ⟨b₀, b₁, hb⟩ := (exists_hom_loopPoint_iff g 1).1 hf
  rw [mul_one] at hb
  refine hg (b₀ * b₁⁻¹) ?_
  change g = arcLoop (b₀ * b₁⁻¹)
  rw [arcLoop, MonObj.comp_mul, GrpObj.comp_inv]
  change g = arcLoop b₀ * (arcLoop b₁)⁻¹
  rw [hb, mul_inv_cancel_right]

/-- Such chains exist over the projective line. -/
theorem exists_chain_not_trivial (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ (x : testScheme (CommAlgCat.of k k) ⟶ projectiveLine k)
      (g : Loop.{u, w} (G := (GroupScheme.multiplicativeGroupOver k).X) x),
      ¬ ∃ f : ChainPoint.Hom (loopPoint x g) (loopPoint x 1), f.operation = 𝟙 _ ∧ f.map = 𝟙 _ := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  obtain ⟨p⟩ := projectiveLine.nonempty_closedPoints k
  let y := (pointEquivClosedPoint (projectiveLine k).hom).symm p
  let x : testScheme (CommAlgCat.of k k) ⟶ projectiveLine k :=
    Over.homMk y.1 (y.2.trans (Spec.map_id (CommRingCat.of k)).symm)
  exact ⟨x, exists_loop_not_hom_one.{u, w} x⟩

end MultiplicativeGroup

end SatakeTheory

end
