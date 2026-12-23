/-
Edge paths of a labelled cube complex and the developing condition.
-/
import Canon.Lemmas.Topology.CubeComplex.LabelCover
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Logic.Relation

/-!
# Edge paths with their labels

For a labelled cube complex the pairs of a vertex and a label that edge paths from a base point
reach are the vertices of one component of the covering space. A labelling with a length function
develops the complex when this component has, above each vertex, the descending links of a
nonpositively curved complex: the ends going down are pairwise adjacent and stay going down.
-/

noncomputable section

universe u w

open Set

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- The point of a vertex. -/
def vertexPoint (v : K.cell 0) : X :=
  K.map v fun i => i.elim0

/-- Every corner of a cube is a vertex. -/
theorem exists_vertexPoint_eq {n : ℕ} (e : K.cell n) (c : Fin n → Bool) :
    ∃ v, K.vertexPoint v = K.map e (corner c) := by
  let φ₀ : Subcube 0 n := ⟨⟨Fin.elim0, fun a => a.elim0⟩, Fin.elim0, c⟩
  obtain ⟨e', ψ, -, hv, hψ⟩ := K.exists_face_of e φ₀
  have hnr : ∀ {φ : Subcube 0 n} (j : Fin n), j ∉ Set.range φ.free :=
    fun j ⟨a, _⟩ => a.elim0
  refine ⟨e', ?_⟩
  rw [vertexPoint, ← hψ]
  congr 1
  funext j
  rw [ψ.apply_fixed _ (hnr j), hv j (hnr j)]
  rfl

namespace Labelling

variable {K} {G : Type w} [Group G] (Λ : K.Labelling G)

/-- One edge: from a vertex with a label to the other end, with the label multiplied by that of
the edge. -/
def Step (p q : X × G) : Prop :=
  ∃ a : K.End, a.origin = p.1 ∧ a.reverse.origin = q.1 ∧ q.2 = p.2 * Λ.lab a

/-- An edge path from the base point ends at `v` and has the label `g`. -/
def Reach (x₀ : X) (v : X) (g : G) : Prop :=
  Relation.ReflTransGen Λ.Step (x₀, 1) (v, g)

/-- Reversing an edge. -/
theorem Step.symm {p q : X × G} (h : Λ.Step p q) : Λ.Step q p := by
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨a.reverse, h2, ?_, ?_⟩
  · rw [← h1]
    simp [End.reverse]
  · rw [h3, Λ.lab_reverse, mul_inv_cancel_right]

/-- Edge paths can be reversed. -/
theorem reflTransGen_step_symm {p q : X × G} (h : Relation.ReflTransGen Λ.Step p q) :
    Relation.ReflTransGen Λ.Step q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (Step.symm Λ hs) ih

/-- Edge paths can be translated. -/
theorem reflTransGen_step_translate (k : G) {p q : X × G}
    (h : Relation.ReflTransGen Λ.Step p q) :
    Relation.ReflTransGen Λ.Step (p.1, k * p.2) (q.1, k * q.2) :=
  h.lift (fun p => (p.1, k * p.2)) fun _ _ ⟨a, h1, h2, h3⟩ =>
    ⟨a, h1, h2, by simp [h3, mul_assoc]⟩

/-- The empty path. -/
theorem reach_base (x₀ : X) : Λ.Reach x₀ x₀ 1 :=
  Relation.ReflTransGen.refl

/-- A path followed by an edge. -/
theorem Reach.step {x₀ v : X} {g : G} (h : Λ.Reach x₀ v g) (a : K.End) (ha : a.origin = v) :
    Λ.Reach x₀ a.reverse.origin (g * Λ.lab a) :=
  Relation.ReflTransGen.tail h ⟨a, ha, rfl, rfl⟩

/-- The closed paths at the base point have a set of labels closed under inverses. -/
theorem Reach.inv {x₀ : X} {g : G} (h : Λ.Reach x₀ x₀ g) : Λ.Reach x₀ x₀ g⁻¹ := by
  have := Λ.reflTransGen_step_translate g⁻¹ (Λ.reflTransGen_step_symm h)
  simpa [Reach] using this

/-- The corners of a cube of the covering space are joined by edges. -/
theorem reflTransGen_step_corner {n : ℕ} (e : K.cell n) (h : G) (c : Fin n → Bool) :
    Relation.ReflTransGen Λ.Step (K.map e (corner fun _ => false), h)
      (K.map e (corner c), h * Λ.cornerLabel e c) := by
  have key : ∀ s : Finset (Fin n), Relation.ReflTransGen Λ.Step
      (K.map e (corner fun _ => false), h)
      (K.map e (corner fun i => decide (i ∈ s)),
        h * Λ.cornerLabel e fun i => decide (i ∈ s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, decide_false, cornerLabel_zero, mul_one]
      exact Relation.ReflTransGen.refl
    | @insert a s ha ih =>
      refine ih.tail ⟨K.side e (fun i => decide (i ∈ s)) a, K.origin_side e _ a, ?_, ?_⟩
      · have hu : (fun i => decide (i ∈ insert a s)) =
            Function.update (fun i => decide (i ∈ s)) a (!decide (a ∈ s)) := funext fun i => by
          rcases eq_or_ne i a with rfl | hi <;> simp [*]
        rw [origin_reverse_side, hu]
      · have hu : (fun i => decide (i ∈ insert a s)) =
            Function.update (fun i => decide (i ∈ s)) a (!decide (a ∈ s)) := funext fun i => by
          rcases eq_or_ne i a with rfl | hi <;> simp [*]
        rw [hu, Λ.cornerLabel_update, ← mul_assoc]
        rfl
  have hc : (fun i => decide (i ∈ Finset.univ.filter fun i => c i = true)) = c :=
    funext fun i => by cases hi : c i <;> simp [hi]
  have := key (Finset.univ.filter fun i => c i = true)
  rwa [hc] at this

/-- A corner of a cube of the covering space is reached exactly when its first corner is. -/
theorem reach_corner_iff (x₀ : X) {n : ℕ} (e : K.cell n) (h : G) (c : Fin n → Bool) :
    Λ.Reach x₀ (K.map e (corner c)) (h * Λ.cornerLabel e c) ↔
      Λ.Reach x₀ (K.map e (corner fun _ => false)) h :=
  ⟨fun H => H.trans (Λ.reflTransGen_step_symm (Λ.reflTransGen_step_corner e h c)),
    fun H => H.trans (Λ.reflTransGen_step_corner e h c)⟩

/-- A labelling with a length function **develops** the complex at the base point: a label
determines the vertex that is reached; balls are finite; every edge changes the length; away from
`1` some edge goes down; two edges going down are adjacent and the square on them goes down
twice; the corners of a cube have different labels. -/
structure IsDeveloping (x₀ : X) (len : G → ℕ) : Prop where
  /-- A label determines the vertex. -/
  endpoint_unique : ∀ v v' g, Λ.Reach x₀ v g → Λ.Reach x₀ v' g → v = v'
  /-- There are finitely many reached labels of bounded length. -/
  finite_le : ∀ N, {g | (∃ v, Λ.Reach x₀ v g) ∧ len g ≤ N}.Finite
  /-- An edge changes the length. -/
  length_ne : ∀ v g (a : K.End), Λ.Reach x₀ v g → a.origin = v → len (g * Λ.lab a) ≠ len g
  /-- Away from `1` some edge goes down. -/
  exists_down : ∀ v g, Λ.Reach x₀ v g → g ≠ 1 →
    ∃ a : K.End, a.origin = v ∧ len (g * Λ.lab a) < len g
  /-- Two edges going down span a square that goes down. -/
  down_square : ∀ v g (a b : K.End), Λ.Reach x₀ v g → a.origin = v → b.origin = v → a ≠ b →
    len (g * Λ.lab a) < len g → len (g * Λ.lab b) < len g →
      K.Adjacent a b ∧ len (g * Λ.lab a * Λ.lab b) < len (g * Λ.lab a)
  /-- The corners of a cube have different labels. -/
  cornerLabel_injective : ∀ (n : ℕ) (e : K.cell n), Function.Injective (Λ.cornerLabel e)

/-- The sides at a corner of a nonpositively curved complex are different ends. -/
theorem side_injective (hK : K.IsNonpositivelyCurved) {n : ℕ} (e : K.cell n)
    (c : Fin n → Bool) : Function.Injective (K.side e c) :=
  fun i j h => hK.1 n e c i j (K.side e c i) (K.isEdgeAt_side e c i) (h ▸ K.isEdgeAt_side e c j)

/-- Two different sides at a corner are adjacent ends. -/
theorem adjacent_side (hK : K.IsNonpositivelyCurved) {n : ℕ} (e : K.cell n) (c : Fin n → Bool)
    {i j : Fin n} (hij : i ≠ j) : K.Adjacent (K.side e c i) (K.side e c j) := by
  refine ⟨(side_injective hK e c).ne hij, ?_⟩
  obtain ⟨e', c', k, l, hkl, h1, h2, -⟩ := K.exists_square e c hij
  refine ⟨e', c', ?_⟩
  rw [endsAt_eq_range, h1, h2]
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    obtain rfl | rfl : x = k ∨ x = l := by
      fin_cases x <;> fin_cases k <;> fin_cases l <;> simp_all
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩

/-- The corners of cubes have different labels when each end has a character that does not
vanish on its label and vanishes on the labels of the adjacent ends. -/
theorem cornerLabel_injective_of_characters (hK : K.IsNonpositivelyCurved)
    (χ : K.End → G →* Multiplicative ℤ) (h1 : ∀ a, χ a (Λ.lab a) ≠ 1)
    (h2 : ∀ a b, K.Adjacent a b → χ a (Λ.lab b) = 1) (n : ℕ) (e : K.cell n) :
    Function.Injective (Λ.cornerLabel e) := by
  intro c c' h
  funext i
  have key : ∀ c : Fin n → Bool, χ (K.side e (fun _ => false) i) (Λ.cornerLabel e c) =
      if c i then χ (K.side e (fun _ => false) i) (Λ.sideLabel e (fun _ => false) i) else 1 := by
    intro c
    rw [cornerLabel, Finset.map_noncommProd, Finset.noncommProd_eq_prod,
      Finset.prod_eq_single i]
    · simp only [cornerFactor]
      split_ifs <;> simp
    · intro j _ hji
      simp only [cornerFactor]
      split_ifs
      · exact h2 _ _ (adjacent_side hK e _ (Ne.symm hji))
      · exact map_one _
    · exact fun h => absurd (Finset.mem_univ i) h
  have := (key c).symm.trans ((congrArg _ h).trans (key c'))
  have hne : χ (K.side e (fun _ => false) i) (Λ.sideLabel e (fun _ => false) i) ≠ 1 := h1 _
  cases hc : c i <;> cases hc' : c' i <;> simp [hc, hc', hne, Ne.symm hne] at this ⊢

end Labelling

end CubeComplex
