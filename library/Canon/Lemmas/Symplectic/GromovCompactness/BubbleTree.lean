/-
Trees of bubbles at a point of concentration.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleNode

/-!
# Trees of bubbles

A tree of bubbles of maps with one point of concentration has a bubble at the origin and, at each
point of each bubble, a bubble of the maps seen there.  Centres and scales are given both
absolutely and relative to the point of the parent.

## Main definition

* `Symplectic.GromovCompactness.BubbleTree`: the tree with its data.

## Main results

* `Symplectic.GromovCompactness.BubbleTree.comp`: subsequences.
* `Symplectic.GromovCompactness.BubbleTree.exists_of_children`: the tree over given subtrees.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The data of a tree of bubbles of the maps `v k`, whose outer limit is `w`, with the amount
`m` at the origin of the side `S`.  For every vertex `i` the map `limit i` is a bubble, at the
point `attach i` of its parent's bubble, of the maps seen at that point. -/
structure BubbleTree (L : Set X) (e : X → W) (Ω : X → W →L[ℝ] W →L[ℝ] ℝ)
    (J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (ħ : ℝ)
    (S : Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ → X) (w : ℝ × ℝ → X) (m : ℝ) where
  /-- The vertices. -/
  vertex : Type
  /-- There are finitely many. -/
  fintype : Fintype vertex
  /-- The bubble at the origin. -/
  root : vertex
  /-- The parent. -/
  parent : vertex → Option vertex
  /-- The root alone has no parent. -/
  parent_eq_none : ∀ i, parent i = none ↔ i = root
  /-- The distance from the root. -/
  depth : vertex → ℕ
  /-- A parent is nearer the root. -/
  depth_lt : ∀ i j, parent i = some j → depth j < depth i
  /-- The sides. -/
  side : vertex → Set (ℝ × ℝ)
  /-- They are sides. -/
  isCurveSide : ∀ i, IsCurveSide (side i)
  /-- The point of the parent at which a vertex sits. -/
  attach : vertex → ℝ × ℝ
  /-- The absolute centres. -/
  centre : vertex → ℕ → ℝ × ℝ
  /-- The absolute scales. -/
  scale : vertex → ℕ → ℝ
  /-- The centres seen from the point of the parent. -/
  relCentre : vertex → ℕ → ℝ × ℝ
  /-- The scales seen from the parent. -/
  relScale : vertex → ℕ → ℝ
  /-- The bubbles. -/
  limit : vertex → ℝ × ℝ → X
  /-- The amount that each bubble carries with its descendants. -/
  mass : vertex → ℝ
  /-- The points of concentration on each bubble. -/
  points : vertex → Finset (ℝ × ℝ)
  /-- The amounts at them. -/
  pointMass : vertex → ℝ × ℝ → ℝ
  /-- The root is on the side `S`. -/
  side_root : side root = S
  /-- The root carries `m`. -/
  mass_root : mass root = m
  /-- The root is seen from the origin. -/
  centre_root : centre root = relCentre root
  /-- The scales of the root are relative to one. -/
  scale_root : scale root = relScale root
  /-- The bubble at the origin. -/
  node_root : IsBubbleNode L e Ω J₀ ħ (side root) v (w 0) m (relCentre root) (relScale root)
    (limit root) (points root) (pointMass root)
  /-- A child sits at a point of its parent. -/
  attach_mem : ∀ i j, parent i = some j → attach i ∈ points j
  /-- With the amount that concentrates there. -/
  pointMass_attach : ∀ i j, parent i = some j → pointMass j (attach i) = mass i
  /-- Each point of a bubble has one child. -/
  existsUnique_child : ∀ j, ∀ z ∈ points j, ∃! i, parent i = some j ∧ attach i = z
  /-- At an admissible point the side stays. -/
  side_of_mem : ∀ i j, parent i = some j → attach i ∈ scalingCentres (side j) → side i = side j
  /-- At any other point it becomes the plane. -/
  side_of_notMem : ∀ i j, parent i = some j → attach i ∉ scalingCentres (side j) → side i = univ
  /-- The centres of a child. -/
  centre_eq : ∀ i j, parent i = some j → ∀ k, centre i k =
    affineMap (affineMap (centre j k) (scale j k) (attach i)) (scale j k) (relCentre i k)
  /-- The scales of a child. -/
  scale_eq : ∀ i j, parent i = some j → ∀ k, scale i k = scale j k * relScale i k
  /-- The bubble at a point of a parent. -/
  node : ∀ i j, parent i = some j → IsBubbleNode L e Ω J₀ ħ (side i)
    (fun k => v k ∘ affineMap (affineMap (centre j k) (scale j k) (attach i)) (scale j k))
    (limit j (attach i)) (mass i) (relCentre i) (relScale i) (limit i) (points i) (pointMass i)

variable {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ħ : ℝ}
  {S : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {m : ℝ}

/-- A subsequence has the same tree. -/
def BubbleTree.comp (T : BubbleTree L e Ω J₀ ħ S v w m) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : BubbleTree L e Ω J₀ ħ S (fun k => v (φ k)) w m where
  vertex := T.vertex
  fintype := T.fintype
  root := T.root
  parent := T.parent
  parent_eq_none := T.parent_eq_none
  depth := T.depth
  depth_lt := T.depth_lt
  side := T.side
  isCurveSide := T.isCurveSide
  attach := T.attach
  centre i := T.centre i ∘ φ
  scale i := T.scale i ∘ φ
  relCentre i := T.relCentre i ∘ φ
  relScale i := T.relScale i ∘ φ
  limit := T.limit
  mass := T.mass
  points := T.points
  pointMass := T.pointMass
  side_root := T.side_root
  mass_root := T.mass_root
  centre_root := by rw [T.centre_root]
  scale_root := by rw [T.scale_root]
  node_root := T.node_root.comp hφ
  attach_mem := T.attach_mem
  pointMass_attach := T.pointMass_attach
  existsUnique_child := T.existsUnique_child
  side_of_mem := T.side_of_mem
  side_of_notMem := T.side_of_notMem
  centre_eq i j h k := T.centre_eq i j h (φ k)
  scale_eq i j h k := T.scale_eq i j h (φ k)
  node i j h := (T.node i j h).comp hφ

variable {p : ℕ → ℝ × ℝ} {δ : ℕ → ℝ} {u : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}

/-- **The tree over subtrees.**  A bubble at the origin with a tree at each of its points gives a
tree. -/
theorem BubbleTree.exists_of_children (hS : IsCurveSide S)
    (h : IsBubbleNode L e Ω J₀ ħ S v (w 0) m p δ u B mass)
    (hT : ∀ z ∈ B, ∃ S', (z ∈ scalingCentres S → S' = S) ∧ (z ∉ scalingCentres S → S' = univ) ∧
      Nonempty (BubbleTree L e Ω J₀ ħ S'
        (fun k => v k ∘ affineMap (affineMap (p k) (δ k) z) (δ k)) (u ∘ affineMap z 1) (mass z))) :
    Nonempty (BubbleTree L e Ω J₀ ħ S v w m) := by
  classical
  choose S' hin hout hne using hT
  let T := fun z : B => (hne z.1 z.2).some
  let b : B → ℕ → ℝ × ℝ := fun z k => affineMap (p k) (δ k) z.1
  have hb : ∀ (z : B) (k : ℕ) (c : ℝ × ℝ) (r : ℝ),
      (v k ∘ affineMap (b z k) (δ k)) ∘ affineMap c r =
        v k ∘ affineMap (affineMap (b z k) (δ k) c) (δ k * r) := fun z k c r => by
    funext x
    simp [affineMap, smul_add, mul_smul, add_assoc]
  refine ⟨{
    vertex := Option (Σ z : B, (T z).vertex)
    fintype := by have := fun z => (T z).fintype; exact inferInstance
    root := none
    parent := fun i => i.elim none fun a => some (((T a.1).parent a.2).elim none fun c => some ⟨a.1, c⟩)
    parent_eq_none := fun i => by cases i <;> simp
    depth := fun i => i.elim 0 fun a => (T a.1).depth a.2 + 1
    depth_lt := ?_
    side := fun i => i.elim S fun a => (T a.1).side a.2
    isCurveSide := fun i => by
      cases i with
      | none => exact hS
      | some a => exact (T a.1).isCurveSide a.2
    attach := fun i => i.elim 0 fun a => ((T a.1).parent a.2).elim a.1.1 fun _ => (T a.1).attach a.2
    centre := fun i => i.elim p fun a k => affineMap (b a.1 k) (δ k) ((T a.1).centre a.2 k)
    scale := fun i => i.elim δ fun a k => δ k * (T a.1).scale a.2 k
    relCentre := fun i => i.elim p fun a => (T a.1).relCentre a.2
    relScale := fun i => i.elim δ fun a => (T a.1).relScale a.2
    limit := fun i => i.elim u fun a => (T a.1).limit a.2
    mass := fun i => i.elim m fun a => (T a.1).mass a.2
    points := fun i => i.elim B fun a => (T a.1).points a.2
    pointMass := fun i => i.elim mass fun a => (T a.1).pointMass a.2
    side_root := rfl
    mass_root := rfl
    centre_root := rfl
    scale_root := rfl
    node_root := h
    attach_mem := ?_
    pointMass_attach := ?_
    existsUnique_child := ?_
    side_of_mem := ?_
    side_of_notMem := ?_
    centre_eq := ?_
    scale_eq := ?_
    node := ?_ }⟩
  · rintro (_ | ⟨z, i⟩) j hj
    · simp at hj
    · rcases hp : (T z).parent i with _ | c
      · simp [hp] at hj; subst hj; simp
      · simp [hp] at hj; subst hj
        simpa using (T z).depth_lt i c hp
  · rintro (_ | ⟨z, i⟩) j hj
    · simp at hj
    · rcases hp : (T z).parent i with _ | c
      · simp [hp] at hj; subst hj; simp [hp]
      · simp [hp] at hj; subst hj
        simpa [hp] using (T z).attach_mem i c hp
  · rintro (_ | ⟨z, i⟩) j hj
    · simp at hj
    · rcases hp : (T z).parent i with _ | c
      · simp [hp] at hj; subst hj
        obtain rfl := ((T z).parent_eq_none i).1 hp
        simpa [hp] using (T z).mass_root.symm
      · simp [hp] at hj; subst hj
        simpa [hp] using (T z).pointMass_attach i c hp
  · rintro (_ | ⟨z, j⟩) x hx
    · have hroot := ((T ⟨x, hx⟩).parent_eq_none _).2 rfl
      refine ⟨some ⟨⟨x, hx⟩, (T ⟨x, hx⟩).root⟩, ⟨by simp [hroot], by simp [hroot]⟩, ?_⟩
      rintro (_ | ⟨z, i⟩) ⟨hi, hi'⟩
      · simp at hi
      · rcases hp : (T z).parent i with _ | c
        · simp [hp] at hi'
          obtain rfl : z = ⟨x, hx⟩ := Subtype.ext hi'
          obtain rfl := ((T _).parent_eq_none i).1 hp
          rfl
        · simp [hp] at hi
    · obtain ⟨i, ⟨hi, hi'⟩, huniq⟩ := (T z).existsUnique_child j x hx
      refine ⟨some ⟨z, i⟩, ⟨by simp [hi], by simp [hi, hi']⟩, ?_⟩
      rintro (_ | ⟨z', i'⟩) ⟨h1, h2⟩
      · simp at h1
      · rcases hp : (T z').parent i' with _ | c
        · simp [hp] at h1
        · simp [hp] at h1 h2
          obtain ⟨rfl, h1⟩ := h1
          obtain rfl := eq_of_heq h1
          rw [huniq i' ⟨hp, h2⟩]
  · rintro (_ | ⟨z, i⟩) j hj hmem
    · simp at hj
    · rcases hp : (T z).parent i with _ | c
      · simp [hp] at hj; subst hj
        obtain rfl := ((T z).parent_eq_none i).1 hp
        simp [hp] at hmem
        simpa using (T z).side_root.trans (hin z.1 z.2 hmem)
      · simp [hp] at hj; subst hj
        simp [hp] at hmem
        simpa using (T z).side_of_mem i c hp hmem
  · rintro (_ | ⟨z, i⟩) j hj hmem
    · simp at hj
    · rcases hp : (T z).parent i with _ | c
      · simp [hp] at hj; subst hj
        obtain rfl := ((T z).parent_eq_none i).1 hp
        simp [hp] at hmem
        simpa using (T z).side_root.trans (hout z.1 z.2 hmem)
      · simp [hp] at hj; subst hj
        simp [hp] at hmem
        simpa using (T z).side_of_notMem i c hp hmem
  · rintro (_ | ⟨z, i⟩) j hj k
    · simp at hj
    · rcases hp : (T z).parent i with _ | c
      · simp [hp] at hj; subst hj
        obtain rfl := ((T z).parent_eq_none i).1 hp
        simp [hp, b, (T z).centre_root]
      · simp [hp] at hj; subst hj
        simp [hp, b, (T z).centre_eq i c hp k, affineMap, smul_add, mul_smul, add_assoc]
  · rintro (_ | ⟨z, i⟩) j hj k
    · simp at hj
    · rcases hp : (T z).parent i with _ | c
      · simp [hp] at hj; subst hj
        obtain rfl := ((T z).parent_eq_none i).1 hp
        simp [(T z).scale_root]
      · simp [hp] at hj; subst hj
        simp [(T z).scale_eq i c hp k, mul_assoc]
  · rintro (_ | ⟨z, i⟩) j hj
    · simp at hj
    · rcases hp : (T z).parent i with _ | c
      · simp [hp] at hj; subst hj
        obtain rfl := ((T z).parent_eq_none i).1 hp
        have hn := (T z).node_root
        simp only [Option.elim_some, Option.elim_none, hp, (T z).mass_root]
        simpa only [Function.comp_def, affineMap, one_smul, smul_zero, add_zero] using hn
      · simp [hp] at hj; subst hj
        have hn := (T z).node i c hp
        have heq := funext fun k =>
          hb z k (affineMap ((T z).centre c k) ((T z).scale c k) ((T z).attach i)) ((T z).scale c k)
        rw [show (fun k => (v k ∘ affineMap (affineMap (p k) (δ k) z.1) (δ k)) ∘
          affineMap (affineMap ((T z).centre c k) ((T z).scale c k) ((T z).attach i))
            ((T z).scale c k)) = _ from heq] at hn
        simp only [Option.elim_some, hp]
        convert hn using 3 with k
        simp [b, affineMap, smul_add, mul_smul, add_assoc]

end Symplectic.GromovCompactness
