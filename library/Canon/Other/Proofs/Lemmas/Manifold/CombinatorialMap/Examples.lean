import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialMap

/-!
# Small combinatorial maps

The sphere with one vertex, with one segment, with one loop and with two loops, the torus and the
surface of genus 2 with one vertex, and a torus on which two vertices are far apart. For each we
label the orbits of the rotation, of the edge involution and of the face permutation.
-/

namespace Canon.CombinatorialMap

open Equiv Equiv.Perm

section Label

variable {D : Type*} [Fintype D] [DecidableEq D] {σ : Perm D} {k : ℕ} {f : D → Fin k}

/-- A labelling of the orbits of a permutation: it is invariant, and every dart reaches the
chosen dart with its label. -/
def IsOrbitLabel (σ : Perm D) (f : D → Fin k) (g : Fin k → D) : Prop :=
  (∀ d, f (σ d) = f d) ∧ (∀ i, f (g i) = i) ∧
    ∀ d, ∃ i : Fin (Fintype.card D + 1), (σ ^ (i : ℕ)) d = g (f d)

theorem sameCycle_iff_label {g : Fin k → D} (h : IsOrbitLabel σ f g) (a b : D) :
    σ.SameCycle a b ↔ f a = f b := by
  constructor
  · intro hab
    obtain ⟨i, -, -, rfl⟩ := hab.exists_pow_eq σ
    have : ∀ j : ℕ, f ((σ ^ j) a) = f a := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', Perm.mul_apply, h.1, ih]
    exact (this i).symm
  · intro hab
    obtain ⟨i, hi⟩ := h.2.2 a
    obtain ⟨j, hj⟩ := h.2.2 b
    have ha : σ.SameCycle a (g (f a)) := ⟨((i : ℕ) : ℤ), by rw [zpow_natCast]; exact hi⟩
    have hb : σ.SameCycle b (g (f b)) := ⟨((j : ℕ) : ℤ), by rw [zpow_natCast]; exact hj⟩
    exact ha.trans (hab ▸ hb.symm)

/-- The orbits of a labelled permutation are counted by the labels. -/
noncomputable def orbitEquiv {g : Fin k → D} (h : IsOrbitLabel σ f g) :
    Quotient (SameCycle.setoid σ) ≃ Fin k :=
  Equiv.ofBijective (Quotient.lift f fun _ _ hab => (sameCycle_iff_label h _ _).mp hab)
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ hab =>
      Quotient.sound ((sameCycle_iff_label h _ _).mpr hab), fun i => ⟨Quotient.mk _ (g i), h.2.1 i⟩⟩

end Label

theorem connected_of_words {D : Type} (σ α : Perm D) (r : D) (word : D → List Bool)
    (h : ∀ d, (word d).foldr (fun b x => if b then σ x else α x) r = d) (d e : D) :
    ∃ g ∈ Subgroup.closure ({σ, α} : Set (Perm D)), g d = e := by
  have key : ∀ l : List Bool, ∃ g ∈ Subgroup.closure ({σ, α} : Set (Perm D)),
      g r = l.foldr (fun b x => if b then σ x else α x) r := fun l => by
    induction l with
    | nil => exact ⟨1, one_mem _, rfl⟩
    | cons b l ih =>
        obtain ⟨g, hg, hgr⟩ := ih
        refine ⟨(if b then σ else α) * g, mul_mem (Subgroup.subset_closure ?_) hg, ?_⟩
        · split_ifs <;> simp
        · rw [Perm.mul_apply, hgr]; cases b <;> simp
  obtain ⟨g₁, hg₁, h₁⟩ := key (word d)
  obtain ⟨g₂, hg₂, h₂⟩ := key (word e)
  rw [h] at h₁ h₂
  exact ⟨g₂ * g₁⁻¹, mul_mem hg₂ (inv_mem hg₁), by
    rw [← h₁, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, h₂]⟩

namespace Examples

/-- The sphere with one vertex, no edge and one face. -/
abbrev point : CombinatorialMap where
  Dart := Fin 0
  rotation := 1
  edgeFlip := 1
  edgeFlip_edgeFlip d := d.elim0
  edgeFlip_ne d := d.elim0
  connected d := d.elim0

/-- The sphere with one segment between two vertices. -/
abbrev segment : CombinatorialMap where
  Dart := Fin 2
  rotation := 1
  edgeFlip := swap 0 1
  edgeFlip_edgeFlip := by decide
  edgeFlip_ne := by decide
  connected := connected_of_words _ _ 0 ![[], [false]] (by decide)

/-- The sphere with one loop. -/
abbrev loop : CombinatorialMap where
  Dart := Fin 2
  rotation := swap 0 1
  edgeFlip := swap 0 1
  edgeFlip_edgeFlip := by decide
  edgeFlip_ne := by decide
  connected := connected_of_words _ _ 0 ![[], [false]] (by decide)

/-- The sphere with two loops at one vertex, not interlaced. -/
abbrev twoLoops : CombinatorialMap where
  Dart := Fin 4
  rotation := finRotate 4
  edgeFlip := swap 0 1 * swap 2 3
  edgeFlip_edgeFlip := by decide
  edgeFlip_ne := by decide
  connected := connected_of_words _ _ 0 ![[], [true], [true, true], [true, true, true]] (by decide)

/-- The torus with one vertex and two interlaced loops. -/
abbrev torus : CombinatorialMap where
  Dart := Fin 4
  rotation := finRotate 4
  edgeFlip := swap 0 2 * swap 1 3
  edgeFlip_edgeFlip := by decide
  edgeFlip_ne := by decide
  connected := connected_of_words _ _ 0 ![[], [true], [true, true], [true, true, true]] (by decide)

/-- The surface of genus 2 obtained from an octagon with opposite sides identified. -/
abbrev octagon : CombinatorialMap where
  Dart := Fin 8
  rotation := finRotate 8
  edgeFlip := swap 0 4 * swap 1 5 * swap 2 6 * swap 3 7
  edgeFlip_edgeFlip := by decide
  edgeFlip_ne := by decide
  connected := connected_of_words _ _ 0 (fun d => List.replicate d.val true) (by decide)

/-- A torus with four vertices `v`, `a`, `b`, `w`: segments `va`, `ab`, `bw`, a separating loop
at `a`, a separating loop at `b`, and two interlaced loops at `b` between these. -/
abbrev farVertices : CombinatorialMap where
  Dart := Fin 14
  rotation :=
    { toFun := ![0, 3, 1, 4, 2, 7, 10, 8, 6, 9, 12, 13, 11, 5]
      invFun := ![0, 2, 4, 1, 3, 13, 8, 5, 7, 9, 6, 12, 10, 11]
      left_inv := by decide
      right_inv := by decide }
  edgeFlip :=
    { toFun := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12]
      invFun := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12]
      left_inv := by decide
      right_inv := by decide }
  edgeFlip_edgeFlip := by decide
  edgeFlip_ne := by decide
  connected := connected_of_words _ _ 0 ![[], [false], [true, true, true, false], [true, false],
    [true, true, false], [false, true, true, false], [true, true, true, false, true, true, false],
    [true, false, true, true, false], [true, true, false, true, true, false],
    [false, true, true, false, true, true, false],
    [true, true, true, true, false, true, true, false],
    [true, true, true, true, true, true, false, true, true, false],
    [true, true, true, true, true, false, true, true, false],
    [true, true, true, true, true, true, true, false, true, true, false]] (by decide)

/-- The vertices of `farVertices`, numbered `v`, `a`, `b`, `w`. -/
def farVertexLabel : Fin 14 → Fin 4 := ![0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 2, 2, 2, 2]

/-- The faces of `farVertices`: inside the first loop, between the loops, inside the second. -/
def farFaceLabel : Fin 14 → Fin 3 := ![0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 1, 1, 1, 1]

/-- The edges of `farVertices`. -/
def farEdgeLabel : Fin 14 → Fin 7 := ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6]

theorem farVertices_vertex :
    IsOrbitLabel farVertices.rotation farVertexLabel ![0, 1, 5, 9] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem farVertices_face :
    IsOrbitLabel farVertices.facePerm farFaceLabel ![0, 2, 6] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem farVertices_edge :
    IsOrbitLabel farVertices.edgeFlip farEdgeLabel ![0, 2, 4, 6, 8, 10, 12] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Examples

/-- The number of vertices of a map with a dart, from a labelling. -/
theorem natCard_vertex (m : CombinatorialMap) (d : m.Dart) {k : ℕ} {f : m.Dart → Fin k}
    {g : Fin k → m.Dart} (h : IsOrbitLabel m.rotation f g) : Nat.card m.Vertex = k := by
  have : IsEmpty (PLift (IsEmpty m.Dart)) := ⟨fun e => e.down.false d⟩
  rw [Nat.card_sum, Nat.card_of_isEmpty (α := PLift (IsEmpty m.Dart)), add_zero,
    Nat.card_congr (orbitEquiv h), Nat.card_fin]

/-- The number of faces of a map with a dart, from a labelling. -/
theorem natCard_face (m : CombinatorialMap) (d : m.Dart) {k : ℕ} {f : m.Dart → Fin k}
    {g : Fin k → m.Dart} (h : IsOrbitLabel m.facePerm f g) : Nat.card m.Face = k := by
  have : IsEmpty (PLift (IsEmpty m.Dart)) := ⟨fun e => e.down.false d⟩
  rw [Nat.card_sum, Nat.card_of_isEmpty (α := PLift (IsEmpty m.Dart)), add_zero,
    Nat.card_congr (orbitEquiv h), Nat.card_fin]

/-- The number of edges, from a labelling. -/
theorem natCard_edge (m : CombinatorialMap) {k : ℕ} {f : m.Dart → Fin k}
    {g : Fin k → m.Dart} (h : IsOrbitLabel m.edgeFlip f g) : Nat.card m.Edge = k := by
  rw [Nat.card_congr (orbitEquiv h), Nat.card_fin]

theorem vertexOf_eq_iff (m : CombinatorialMap) {k : ℕ} {f : m.Dart → Fin k}
    {g : Fin k → m.Dart} (h : IsOrbitLabel m.rotation f g) (a b : m.Dart) :
    m.vertexOf a = m.vertexOf b ↔ f a = f b :=
  (Sum.inl_injective.eq_iff.trans Quotient.eq).trans (sameCycle_iff_label h a b)

theorem faceOf_eq_iff (m : CombinatorialMap) {k : ℕ} {f : m.Dart → Fin k}
    {g : Fin k → m.Dart} (h : IsOrbitLabel m.facePerm f g) (a b : m.Dart) :
    m.faceOf a = m.faceOf b ↔ f a = f b :=
  (Sum.inl_injective.eq_iff.trans Quotient.eq).trans (sameCycle_iff_label h a b)

theorem edgeOf_eq_iff_label (m : CombinatorialMap) {k : ℕ} {f : m.Dart → Fin k}
    {g : Fin k → m.Dart} (h : IsOrbitLabel m.edgeFlip f g) (a b : m.Dart) :
    m.edgeOf a = m.edgeOf b ↔ f a = f b :=
  Quotient.eq.trans (sameCycle_iff_label h a b)

end Canon.CombinatorialMap
