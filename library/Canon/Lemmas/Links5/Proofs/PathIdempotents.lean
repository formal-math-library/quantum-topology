/-
Two versions of systems of path idempotents.
-/
import Canon.Lemmas.KazhdanWenzl.PathIdempotents
import Canon.Lemmas.Published5.RightPowers
import Canon.Published5.KazhdanWenzl.PathIdempotents

/-!
# Two versions of systems of path idempotents

Path idempotents in the tensor powers of an object `X` of a linear monoidal category come in two
forms. In `Published5.KazhdanWenzl.PathIdempotents` the paths are those of any quiver. In
`KazhdanWenzl.PathIdempotents` there are finitely many labels on each level, two labels of
consecutive levels are joined by an edge or not, and the tensor powers are bracketed to the left.
The second form is the first one for the graph of the labels, in which there is at most one arrow
between two vertices and every arrow goes to the next level, together with isomorphisms that move
`X` past all idempotents.

## Main definitions

* `Links5.Paths.HasSwaps P`: isomorphisms move `X` past the path idempotents `P`.

## Main results

* `Links5.Paths.ofLevels`, `Links5.Paths.hasSwaps_ofLevels`: path idempotents in the second form are
  path idempotents in the first form for the graph of the labels, and `X` moves past them.
* `Links5.Paths.toLevels`: the converse, if there is one label of level `0` and every label is the
  end of a path.
-/

universe w v u

namespace Links5.Paths

open CategoryTheory MonoidalCategory KazhdanWenzl BraidRep FrobeniusSchur Quiver

variable {I : ℕ → Type} {edge : ∀ m, I m → I (m + 1) → Prop}

/-- The vertices of the graph of the labels: the labels of all levels. -/
structure Vertex (edge : ∀ m, I m → I (m + 1) → Prop) where
  /-- The level of a vertex. -/
  level : ℕ
  /-- The label of a vertex. -/
  label : I level

/-- The arrows of the graph of the labels: an arrow goes from a label to one of the next level. -/
inductive Arrow (edge : ∀ m, I m → I (m + 1) → Prop) : Vertex edge → Vertex edge → Type
  /-- The arrow of an edge. -/
  | mk {m : ℕ} {i : I m} {j : I (m + 1)} (h : edge m i j) : Arrow edge ⟨m, i⟩ ⟨m + 1, j⟩

/-- The graph of the labels. -/
instance quiver (edge : ∀ m, I m → I (m + 1) → Prop) : Quiver (Vertex edge) where
  Hom := Arrow edge

/-- The sequence of labels of a path in the graph of the labels. -/
def labels {r : I 0} : ∀ {x : Vertex edge}, Path (V := Vertex edge) ⟨0, r⟩ x →
    PieriPath edge x.level x.label
  | _, .nil => ()
  | _, .cons p (.mk h) => ⟨⟨_, h⟩, labels p⟩

/-- The arrows out of a label are the edges out of it. -/
def starEquiv (m : ℕ) (i : I m) :
    Star (U := Vertex edge) ⟨m, i⟩ ≃ {j : I (m + 1) // edge m i j} where
  toFun
    | ⟨_, .mk h⟩ => ⟨_, h⟩
  invFun j := ⟨⟨m + 1, j.1⟩, .mk j.2⟩
  left_inv
    | ⟨_, .mk _⟩ => rfl
  right_inv _ := rfl

section Finite

variable [∀ m, Fintype (I m)]

/-- Finitely many arrows leave a label. -/
noncomputable instance fintypeStar (x : Vertex edge) : Fintype (Star x) :=
  have := Classical.decPred fun j => edge x.level x.label j
  Fintype.ofEquiv _ (starEquiv x.level x.label).symm

open Classical in
/-- A sum over the arrows out of a label. -/
theorem sum_star {M : Type*} [AddCommMonoid M] {m : ℕ} {i : I m}
    (f : Star (U := Vertex edge) ⟨m, i⟩ → M) : ∑ e, f e =
      ∑ j : I (m + 1), if h : edge m i j then f ⟨⟨m + 1, j⟩, .mk h⟩ else 0 := by
  let g : I (m + 1) → M := fun j => if h : edge m i j then f ⟨⟨m + 1, j⟩, .mk h⟩ else 0
  have h1 : ∀ j : {j : I (m + 1) // edge m i j}, f ((starEquiv m i).symm j) = g j.1 := fun j => by
    simp only [g, dif_pos j.2]
    rfl
  rw [← (starEquiv m i).symm.sum_comp, Fintype.sum_congr _ _ h1,
    ← Finset.sum_subtype (Finset.univ.filter fun j => edge m i j) (by simp) g, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : edge m i j <;> simp [g, h]

end Finite

/-- The length of a path from a label of level `0` is the level of its end. -/
theorem length_eq {r : I 0} : ∀ {x : Vertex edge} (t : Path (V := Vertex edge) ⟨0, r⟩ x),
    t.length = x.level
  | _, .nil => rfl
  | _, .cons t (.mk _) => congrArg (· + 1) (length_eq t)

/-- A path in the graph of the labels is determined by its sequence of labels. -/
theorem labels_injective {r : I 0} : ∀ {x : Vertex edge} (s t : Path (V := Vertex edge) ⟨0, r⟩ x),
    labels s = labels t → s = t
  | _, .nil, t, _ => by
    cases t with
    | nil => rfl
    | cons t e => exact absurd (length_eq (t.cons e)) (Nat.succ_ne_zero _)
  | _, .cons s (.mk h), .cons t (.mk h'), e => by
    obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := congrArg Subtype.val e1
    rw [labels_injective s t (eq_of_heq e2)]

/-- Every sequence of labels comes from a path, if there is only one label of level `0`. -/
theorem labels_surjective {r : I 0} (hr : ∀ i, i = r) : ∀ (m : ℕ) (i : I m)
    (s : PieriPath edge m i), ∃ t : Path (V := Vertex edge) ⟨0, r⟩ ⟨m, i⟩, labels t = s
  | 0, i, _ => by
    obtain rfl := hr i
    exact ⟨.nil, rfl⟩
  | m + 1, j, ⟨⟨i, h⟩, s⟩ => by
    obtain ⟨t, rfl⟩ := labels_surjective hr m i s
    exact ⟨.cons t (.mk h), rfl⟩

section Labels

variable {r : I 0} (hr : ∀ i, i = r)

/-- A path with a given sequence of labels. -/
noncomputable def ofLabels {m : ℕ} {i : I m} (s : PieriPath edge m i) :
    Path (V := Vertex edge) ⟨0, r⟩ ⟨m, i⟩ :=
  (labels_surjective hr m i s).choose

theorem labels_ofLabels {m : ℕ} {i : I m} (s : PieriPath edge m i) :
    labels (ofLabels hr s) = s :=
  (labels_surjective hr m i s).choose_spec

theorem ofLabels_snoc {m : ℕ} {i : I m} {j : I (m + 1)} (h : edge m i j) (s : PieriPath edge m i) :
    ofLabels hr (PieriPath.snoc h s) = (ofLabels hr s).cons (.mk h) := by
  refine labels_injective _ _ ((labels_ofLabels hr _).trans ?_)
  change _ = (⟨⟨i, h⟩, labels (ofLabels hr s)⟩ : PieriPath edge (m + 1) j)
  rw [labels_ofLabels]
  rfl

end Labels

variable [∀ m, Fintype (I m)] {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] {X : C}
  (Q : PathIdempotents k X I edge)

/-- The idempotent of a path in the graph of the labels, on the right-bracketed tensor power. -/
def idem {x : Vertex edge} (t : Path (V := Vertex edge) ⟨0, Q.root⟩ x) {m : ℕ} (ht : t.length = m) :
    tensorPow X m ⟶ tensorPow X m :=
  toTensorPow (((length_eq t).symm.trans ht) ▸ Q.p x.level x.label (labels t))

omit [MonoidalPreadditive C] in
theorem idem_eq {m : ℕ} {i : I m} (t : Path (V := Vertex edge) ⟨0, Q.root⟩ ⟨m, i⟩)
    (ht : t.length = m) : idem Q t ht = toTensorPow (Q.p m i (labels t)) :=
  rfl

/-- Isomorphisms that move `X` from the left of a tensor power to its right commute with the path
idempotents. -/
def HasSwaps {V : Type*} [Quiver V] [∀ x : V, Fintype (Star x)] {o : V}
    (P : Published5.KazhdanWenzl.PathIdempotents k X o) : Prop :=
  ∀ m, ∃ s : X ⊗ tensorPow X m ≅ tensorPow X m ⊗ X,
    ∀ {x : V} (t : Path o x) (ht : t.length = m), X ◁ P.idem t ht ≫ s.hom = s.hom ≫ P.idem t ht ▷ X

/-- **Path idempotents with levels of labels are path idempotents for the graph of the labels.** -/
def ofLevels : Published5.KazhdanWenzl.PathIdempotents k X (V := Vertex edge) ⟨0, Q.root⟩ where
  idem := idem Q
  idem_nil := by
    change toTensorPow (Q.p 0 Q.root _) = _
    rw [Q.p_zero]
    exact toTensorPow_id 0
  addStrand_idem {x} t m ht := by
    obtain ⟨l, i⟩ := x
    obtain rfl : l = m := (length_eq t).symm.trans ht
    classical
    rw [sum_star]
    refine (Published5.toTensorPow_whiskerRight (Q.p l i (labels t))).symm.trans ?_
    rw [← Q.sum_p_succ, toTensorPow, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : edge l i j
    · rw [dif_pos h, dif_pos h]
      rfl
    · rw [dif_neg h, dif_neg h, Limits.zero_comp, Limits.comp_zero]
  idem_comp_self {x} t m ht := by
    obtain ⟨l, i⟩ := x
    obtain rfl : l = m := (length_eq t).symm.trans ht
    rw [idem_eq, ← toTensorPow_comp, Q.idem]
  idem_ne_zero {x} t m ht := by
    obtain ⟨l, i⟩ := x
    obtain rfl : l = m := (length_eq t).symm.trans ht
    exact fun h => Q.ne_zero l i _ ((Published5.toTensorPow_eq_zero_iff _).1 h)
  idem_comp_of_ne {x} s t h m hs ht := by
    obtain ⟨l, i⟩ := x
    obtain rfl : l = m := (length_eq t).symm.trans ht
    rw [idem_eq, idem_eq, ← toTensorPow_comp, Published5.toTensorPow_eq_zero_iff]
    exact Q.orth l ⟨i, labels s⟩ ⟨i, labels t⟩ fun e =>
      h (labels_injective s t (eq_of_heq (Sigma.mk.inj_iff.1 e).2))
  exists_eq_smul {x} t m ht f := by
    obtain ⟨l, i⟩ := x
    obtain rfl : l = m := (length_eq t).symm.trans ht
    obtain ⟨g, rfl⟩ := toTensorPow_surjective f
    obtain ⟨c, hc⟩ := Q.scalar l i (labels t) g
    exact ⟨c, by rw [idem_eq, ← toTensorPow_comp, ← toTensorPow_comp, hc,
      Published5.toTensorPow_smul]⟩
  equivalent {x} s t m hs ht := by
    obtain ⟨l, i⟩ := x
    obtain rfl : l = m := (length_eq t).symm.trans ht
    obtain ⟨u, u', hu⟩ := Q.iso l i (labels s) (labels t)
    have h1 : (Q.p l i (labels s) ≫ u ≫ Q.p l i (labels t)) ≫
        Q.p l i (labels t) ≫ u' ≫ Q.p l i (labels s) = Q.p l i (labels s) := by
      simp only [Category.assoc]
      rw [reassoc_of% Q.idem l i (labels t), hu]
    have h2 : (Q.p l i (labels t) ≫ u' ≫ Q.p l i (labels s)) ≫
        Q.p l i (labels s) ≫ u ≫ Q.p l i (labels t) = Q.p l i (labels t) := by
      obtain ⟨c, hc⟩ := Q.scalar l i (labels t) (u' ≫ Q.p l i (labels s) ≫ u)
      have h3 : (Q.p l i (labels t) ≫ u' ≫ Q.p l i (labels s)) ≫
          Q.p l i (labels s) ≫ u ≫ Q.p l i (labels t) = c • Q.p l i (labels t) := by
        rw [← hc]
        simp only [Category.assoc, reassoc_of% Q.idem l i (labels s)]
      refine eq_of_idem_of_eq_smul ?_ (Q.idem l i (labels t)) (fun h0 => ?_) h3
      · calc _ = (Q.p l i (labels t) ≫ u' ≫ Q.p l i (labels s)) ≫
              ((Q.p l i (labels s) ≫ u ≫ Q.p l i (labels t)) ≫
                Q.p l i (labels t) ≫ u' ≫ Q.p l i (labels s)) ≫
              Q.p l i (labels s) ≫ u ≫ Q.p l i (labels t) := by simp only [Category.assoc]
          _ = _ := by
            rw [h1]
            simp only [Category.assoc, reassoc_of% Q.idem l i (labels s)]
      · refine Q.ne_zero l i (labels s) ?_
        calc Q.p l i (labels s) = ((Q.p l i (labels s) ≫ u ≫ Q.p l i (labels t)) ≫
              Q.p l i (labels t) ≫ u' ≫ Q.p l i (labels s)) ≫
              (Q.p l i (labels s) ≫ u ≫ Q.p l i (labels t)) ≫
                Q.p l i (labels t) ≫ u' ≫ Q.p l i (labels s) := by rw [h1, Q.idem]
          _ = (Q.p l i (labels s) ≫ u ≫ Q.p l i (labels t)) ≫
              ((Q.p l i (labels t) ≫ u' ≫ Q.p l i (labels s)) ≫
                Q.p l i (labels s) ≫ u ≫ Q.p l i (labels t)) ≫
                Q.p l i (labels t) ≫ u' ≫ Q.p l i (labels s) := by simp only [Category.assoc]
          _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]
    exact ⟨toTensorPow (Q.p l i (labels s) ≫ u ≫ Q.p l i (labels t)),
      toTensorPow (Q.p l i (labels t) ≫ u' ≫ Q.p l i (labels s)),
      by rw [← toTensorPow_comp, h1, idem_eq], by rw [← toTensorPow_comp, h2, idem_eq]⟩
  idem_comp_comp_of_ne {x y} h s t m hs ht f := by
    obtain ⟨l, i⟩ := x
    obtain ⟨l', i'⟩ := y
    obtain rfl : l = m := (length_eq s).symm.trans hs
    obtain rfl : l' = l := (length_eq t).symm.trans ht
    obtain ⟨g, rfl⟩ := toTensorPow_surjective f
    rw [idem_eq, idem_eq, ← toTensorPow_comp, ← toTensorPow_comp,
      Published5.toTensorPow_eq_zero_iff]
    exact Q.zero l' i i' _ _ g fun e => h (congrArg (Vertex.mk l') e)

/-- The object `X` moves past path idempotents with levels of labels. -/
theorem hasSwaps_ofLevels : HasSwaps (ofLevels Q) := fun m => by
  refine ⟨whiskerLeftIso X (lpowTensorPowIso X m).symm ≪≫ Q.swap m ≪≫
    whiskerRightIso (lpowTensorPowIso X m) X, fun {x} t ht => ?_⟩
  obtain ⟨l, i⟩ := x
  obtain rfl : l = m := (length_eq t).symm.trans ht
  have h := Q.swap_comm l i (labels t)
  change X ◁ idem Q t ht ≫ _ = _ ≫ idem Q t ht ▷ X
  simp [idem_eq, toTensorPow, reassoc_of% h]

section Converse

variable {r : I 0} (hr : ∀ i, i = r)

variable (P : Published5.KazhdanWenzl.PathIdempotents k X (V := Vertex edge) ⟨0, r⟩)

/-- The idempotent of a sequence of labels, on the left-bracketed tensor power. -/
noncomputable def levelIdem (m : ℕ) (i : I m) (s : PieriPath edge m i) : lpow X m ⟶ lpow X m :=
  (lpowTensorPowIso X m).hom ≫ P.idem (ofLabels hr s) (length_eq _) ≫ (lpowTensorPowIso X m).inv

theorem toTensorPow_levelIdem (m : ℕ) (i : I m) (s : PieriPath edge m i) :
    toTensorPow (levelIdem hr P m i s) = P.idem (ofLabels hr s) (length_eq _) := by
  simp [levelIdem, toTensorPow]

open Classical in
/-- The idempotent of a sequence of labels, with one more factor, is the sum over the ways to go
on. -/
theorem levelIdem_whiskerRight (m : ℕ) (i : I m) (s : PieriPath edge m i) :
    levelIdem hr P m i s ▷ X = ∑ j : I (m + 1),
      if h : edge m i j then levelIdem hr P (m + 1) j (PieriPath.snoc h s) else 0 := by
  refine Published5.toTensorPow_injective (m := m + 1) (n := m + 1) ?_
  rw [Published5.toTensorPow_whiskerRight, toTensorPow_levelIdem]
  refine (P.addStrand_idem (ofLabels hr s) (length_eq _)).trans ?_
  rw [sum_star, toTensorPow, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : edge m i j
  · rw [dif_pos h, dif_pos h]
    refine Eq.trans ?_ (toTensorPow_levelIdem hr P (m + 1) j (PieriPath.snoc h s)).symm
    simp only [ofLabels_snoc hr h s]
  · rw [dif_neg h, dif_neg h, Limits.zero_comp, Limits.comp_zero]

theorem levelIdem_comp_self (m : ℕ) (i : I m) (s : PieriPath edge m i) :
    levelIdem hr P m i s ≫ levelIdem hr P m i s = levelIdem hr P m i s := by
  refine Published5.toTensorPow_injective ?_
  rw [toTensorPow_comp, toTensorPow_levelIdem, P.idem_comp_self]

/-- The idempotents of sequences of labels with different ends annihilate each other. -/
theorem levelIdem_comp_comp_of_ne {m : ℕ} {i j : I m} (h : i ≠ j) (s : PieriPath edge m i)
    (t : PieriPath edge m j) (f : lpow X m ⟶ lpow X m) :
    levelIdem hr P m i s ≫ f ≫ levelIdem hr P m j t = 0 := by
  refine Published5.toTensorPow_injective ?_
  rw [toTensorPow_comp, toTensorPow_comp, toTensorPow_levelIdem, toTensorPow_levelIdem,
    P.idem_comp_comp_of_ne]
  · exact ((Published5.toTensorPow_eq_zero_iff _).2 rfl).symm
  · rintro e
    cases e
    exact h rfl

/-- The idempotents of different sequences of labels of one level are orthogonal. -/
theorem levelIdem_comp_of_ne {m : ℕ} (a b : Σ i : I m, PieriPath edge m i) (h : a ≠ b) :
    levelIdem hr P m a.1 a.2 ≫ levelIdem hr P m b.1 b.2 = 0 := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  by_cases hij : i = j
  · subst hij
    refine Published5.toTensorPow_injective ?_
    rw [toTensorPow_comp, toTensorPow_levelIdem, toTensorPow_levelIdem, P.idem_comp_of_ne]
    · exact ((Published5.toTensorPow_eq_zero_iff _).2 rfl).symm
    · intro e
      have h1 := congrArg labels e
      rw [labels_ofLabels, labels_ofLabels] at h1
      exact h (congrArg (Sigma.mk i) h1)
  · have h1 := levelIdem_comp_comp_of_ne hr P hij s t (𝟙 _)
    rwa [Category.id_comp] at h1

/-- The idempotents of all sequences of labels of one level add up to the identity. -/
theorem sum_levelIdem : ∀ m : ℕ,
    ∑ a : Σ i : I m, PieriPath edge m i, levelIdem hr P m a.1 a.2 = 𝟙 (lpow X m)
  | 0 => by
    rw [Fintype.sum_eq_single (⟨r, ()⟩ : Σ i : I 0, PieriPath edge 0 i) fun b hb => ?_]
    · refine Published5.toTensorPow_injective ?_
      rw [toTensorPow_levelIdem, labels_injective (ofLabels hr _) .nil rfl]
      exact P.idem_nil.trans (toTensorPow_id 0).symm
    · obtain ⟨i, s⟩ := b
      obtain rfl := hr i
      exact absurd rfl hb
  | m + 1 => by
    classical
    have h1 : 𝟙 (lpow X (m + 1)) = 𝟙 (lpow X m) ▷ X := (id_whiskerRight _ _).symm
    rw [h1, ← sum_levelIdem m, sum_whiskerRight, Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [levelIdem_whiskerRight, PieriPath.sum_snoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : edge m i j
    · simp only [dif_pos h]
    · simp only [dif_neg h, Finset.sum_const_zero]

/-- **Path idempotents for the graph of the labels are path idempotents with levels of labels**, if
`X` moves past them, there is one label of level `0` and every label is the end of a path. -/
noncomputable def toLevels (hP : HasSwaps P)
    (hpath : ∀ m (i : I m), Nonempty (PieriPath edge m i)) : PathIdempotents k X I edge where
  root := r
  root_unique := hr
  nonempty_path := hpath
  p := levelIdem hr P
  idem := levelIdem_comp_self hr P
  orth _ := levelIdem_comp_of_ne hr P
  sum := sum_levelIdem hr P
  ne_zero m i s h := P.idem_ne_zero (ofLabels hr s) (length_eq _) (by
    rw [← toTensorPow_levelIdem, h]
    exact (Published5.toTensorPow_eq_zero_iff _).2 rfl)
  succ m i j h s := by
    classical
    rw [levelIdem_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]
    constructor
    · rw [Finset.sum_eq_single j]
      · rw [dif_pos h, levelIdem_comp_self]
      · intro j' _ hj'
        by_cases h' : edge m i j'
        · rw [dif_pos h']
          have h1 := levelIdem_comp_comp_of_ne hr P hj'.symm (PieriPath.snoc h s)
            (PieriPath.snoc h' s) (𝟙 _)
          rwa [Category.id_comp] at h1
        · rw [dif_neg h', Limits.comp_zero]
      · exact fun hj => absurd (Finset.mem_univ j) hj
    · rw [Finset.sum_eq_single j]
      · rw [dif_pos h, levelIdem_comp_self]
      · intro j' _ hj'
        by_cases h' : edge m i j'
        · rw [dif_pos h']
          have h1 := levelIdem_comp_comp_of_ne hr P hj' (PieriPath.snoc h' s)
            (PieriPath.snoc h s) (𝟙 _)
          rwa [Category.id_comp] at h1
        · rw [dif_neg h', Limits.zero_comp]
      · exact fun hj => absurd (Finset.mem_univ j) hj
  scalar m i s f := by
    obtain ⟨c, hc⟩ := P.exists_eq_smul (ofLabels hr s) (length_eq _) (toTensorPow f)
    refine ⟨c, Published5.toTensorPow_injective ?_⟩
    rw [toTensorPow_comp, toTensorPow_comp, toTensorPow_levelIdem, Published5.toTensorPow_smul,
      toTensorPow_levelIdem, hc]
  zero m i i' s s' f h := levelIdem_comp_comp_of_ne hr P h s s' f
  iso m i s s' := by
    obtain ⟨a, b, hab, hba⟩ := P.equivalent (ofLabels hr s) (ofLabels hr s') (length_eq _)
      (length_eq _)
    obtain ⟨u, rfl⟩ := toTensorPow_surjective a
    obtain ⟨u', rfl⟩ := toTensorPow_surjective b
    refine ⟨u, u', Published5.toTensorPow_injective ?_⟩
    have h1 := P.idem_comp_self (ofLabels hr s) (length_eq _)
    simp only [toTensorPow_comp, toTensorPow_levelIdem]
    calc P.idem (ofLabels hr s) (length_eq _) ≫ toTensorPow u ≫
          P.idem (ofLabels hr s') (length_eq _) ≫ toTensorPow u' ≫
            P.idem (ofLabels hr s) (length_eq _)
        = P.idem (ofLabels hr s) (length_eq _) ≫ (toTensorPow u ≫ toTensorPow u') ≫
            (toTensorPow u ≫ toTensorPow u') ≫ P.idem (ofLabels hr s) (length_eq _) := by
          rw [← hba]
          simp only [Category.assoc]
      _ = _ := by rw [hab, h1, h1, h1]
  swap m := whiskerLeftIso X (lpowTensorPowIso X m) ≪≫ (hP m).choose ≪≫
    whiskerRightIso (lpowTensorPowIso X m).symm X
  swap_comm m i s := by
    have h := (hP m).choose_spec (ofLabels hr s) (length_eq _)
    simp [levelIdem, reassoc_of% h]

end Converse

end Links5.Paths
