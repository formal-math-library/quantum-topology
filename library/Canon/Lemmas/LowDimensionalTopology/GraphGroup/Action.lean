/-
The group of a graph of groups on its normal words.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Defs

/-!
# The action on normal words

The vertex group at `v` permutes the normal words from `v`, a dart carries the normal words from
its end to those from its start, and the spanning tree carries all of them to the root.  So the
group of the graph acts on the normal words from the root.  Evaluating a word gives an element of
the group, the action multiplies it, and normal words from the root with end `v` correspond
bijectively to the elements: each element has one normal form for every end.

## Main definitions

* `LowDimensionalTopology.GraphGroup.vert`, `LowDimensionalTopology.GraphGroup.dart`: the generators.
* `LowDimensionalTopology.GraphGroup.value`: the element of a word.

## Main results

* `LowDimensionalTopology.GraphGroup.vert_injective`: the vertex groups embed.
* `LowDimensionalTopology.GraphGroup.value_bijective`: normal forms.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

universe u

variable {K : Type u} [_root_.Group K] {V D : Type} (Γ : GraphGroup K V D)

/-- The normal words from a vertex. -/
abbrev Word (v : V) : Type u := {w : List (K × D) × K // Γ.IsNormal v w}

/-- An element of a vertex group as an element of the group of the graph. -/
def vert (v : V) : Γ.grp v →* Γ.Group :=
  MonoidHom.mk' (fun a => PresentedGroup.of (.inl ⟨v, a⟩)) fun a b => by
    have h : PresentedGroup.mk Γ.relations (FreeGroup.of (.inl ⟨v, a⟩) *
        FreeGroup.of (.inl ⟨v, b⟩) * (FreeGroup.of (.inl ⟨v, a * b⟩))⁻¹) = 1 :=
      PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl ⟨v, a, b, rfl⟩)))
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h
    exact h.symm

variable {Γ} in
/-- Equal elements at equal vertices give equal elements of the group of the graph. -/
theorem vert_congr {v w : V} (hvw : v = w) {a : Γ.grp v} {b : Γ.grp w} (hab : (a : K) = b) :
    Γ.vert v a = Γ.vert w b := by
  subst hvw
  exact congrArg _ (Subtype.ext hab)

/-- A dart as an element of the group of the graph. -/
def dart (d : D) : Γ.Group := PresentedGroup.of (.inr d)

/-- A dart times its opposite. -/
@[simp] theorem dart_mul_dart_rev (d : D) : Γ.dart d * Γ.dart (Γ.rev d) = 1 := by
  have h := PresentedGroup.one_of_mem (rels := Γ.relations)
    (x := FreeGroup.of (.inr d) * FreeGroup.of (.inr (Γ.rev d))) (Or.inl (Or.inl (Or.inr ⟨d, rfl⟩)))
  rw [map_mul] at h
  exact h

/-- The opposite dart is the inverse. -/
theorem dart_rev (d : D) : Γ.dart (Γ.rev d) = (Γ.dart d)⁻¹ :=
  eq_inv_of_mul_eq_one_right (Γ.dart_mul_dart_rev d)

/-- The relation of a dart. -/
theorem vert_mul_dart {d : D} {a : K} (ha : a ∈ Γ.edge d) :
    Γ.vert (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * Γ.dart d =
      Γ.dart d * Γ.vert (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩ := by
  have h := PresentedGroup.one_of_mem (rels := Γ.relations)
    (x := FreeGroup.of (.inl ⟨Γ.src d, a, Γ.edge_le d ha⟩) * FreeGroup.of (.inr d) *
      (FreeGroup.of (.inr d) * FreeGroup.of (.inl ⟨Γ.tgt d, Γ.tr d a, Γ.tr_mem_grp ha⟩))⁻¹)
    (Or.inl (Or.inr ⟨d, a, ha, rfl⟩))
  rw [map_mul, map_mul, map_inv, map_mul, mul_inv_eq_one] at h
  exact h

/-- The darts of the spanning tree are the identity. -/
@[simp] theorem dart_parent (v : V) (h : v ≠ Γ.root) : Γ.dart (Γ.parent v h) = 1 :=
  PresentedGroup.one_of_mem (Or.inr ⟨v, h, rfl⟩)

/-- A vertex group moves the normal words from the vertex. -/
def moveWord (v : V) (g : Γ.grp v) (w : Γ.Word v) : Γ.Word v :=
  ⟨((Γ.act g w.1.1).1, (Γ.act g w.1.1).2 * w.1.2), Γ.isNormal_act g.2 w.2⟩

/-- Moving by the identity. -/
theorem moveWord_one (v : V) (w : Γ.Word v) : Γ.moveWord v 1 w = w := Subtype.ext (by
  simp [moveWord, Γ.act_one w.2.1])

/-- Moving twice. -/
theorem moveWord_mul (v : V) (g h : Γ.grp v) (w : Γ.Word v) :
    Γ.moveWord v (g * h) w = Γ.moveWord v g (Γ.moveWord v h w) := Subtype.ext (by
  simp [moveWord, Γ.act_mul g.2 h.2 w.2.1, mul_assoc])

/-- A vertex group permutes the normal words from the vertex. -/
def wordPerm (v : V) : Γ.grp v →* Equiv.Perm (Γ.Word v) :=
  MonoidHom.mk'
    (fun g => ⟨Γ.moveWord v g, Γ.moveWord v g⁻¹,
      fun w => by rw [← Γ.moveWord_mul, inv_mul_cancel, Γ.moveWord_one],
      fun w => by rw [← Γ.moveWord_mul, mul_inv_cancel, Γ.moveWord_one]⟩)
    fun g h => Equiv.ext fun w => Γ.moveWord_mul v g h w

@[simp] theorem wordPerm_val (v : V) (g : Γ.grp v) (w : Γ.Word v) :
    (Γ.wordPerm v g w).1 = ((Γ.act g w.1.1).1, (Γ.act g w.1.1).2 * w.1.2) := rfl

/-- Words from equal vertices. -/
def castWord {v v' : V} (h : v = v') : Γ.Word v ≃ Γ.Word v' :=
  Equiv.subtypeEquivRight fun _ => h ▸ Iff.rfl

@[simp] theorem castWord_val {v v' : V} (h : v = v') (w : Γ.Word v) :
    (Γ.castWord h w).1 = w.1 := rfl

/-- A dart carries normal words from its end to normal words from its start. -/
def pushEquiv (d : D) : Γ.Word (Γ.tgt d) ≃ Γ.Word (Γ.src d) where
  toFun w := ⟨Γ.push d w.1, Γ.isNormal_push w.2⟩
  invFun w := ⟨Γ.push (Γ.rev d) w.1, by
    simpa [Γ.src_rev] using Γ.isNormal_push (d := Γ.rev d) (w := w.1) (by simpa using w.2)⟩
  left_inv w := Subtype.ext (by
    simpa [Γ.rev_rev] using Γ.push_push (d := Γ.rev d) (w := w.1) (by simpa [Γ.src_rev] using w.2))
  right_inv w := Subtype.ext (Γ.push_push w.2)

open Classical in
/-- The spanning tree carries the words from every vertex to the root. -/
def gauge (v : V) : Γ.Word v ≃ Γ.Word Γ.root :=
  if h : v = Γ.root then Γ.castWord h
  else (Γ.castWord (Γ.src_rev_parent v h).symm).trans
    ((Γ.pushEquiv (Γ.parent v h)).trans (gauge (Γ.src (Γ.parent v h))))
termination_by Γ.rank v
decreasing_by exact Γ.rank_parent v h

/-- The spanning tree carries a word one dart down at a time. -/
theorem gauge_of_ne (v : V) (h : v ≠ Γ.root) (w : Γ.Word v) :
    Γ.gauge v w = Γ.gauge (Γ.src (Γ.parent v h))
      (Γ.pushEquiv (Γ.parent v h) (Γ.castWord (Γ.src_rev_parent v h).symm w)) := by
  conv_lhs => rw [gauge, dif_neg h]
  rfl

/-- The spanning tree does nothing at the root. -/
theorem gauge_root (w : Γ.Word Γ.root) : Γ.gauge Γ.root w = w := by
  rw [gauge, dif_pos rfl]; rfl

/-- A generator as a permutation of the words from the root. -/
def generatorPerm : (Σ v, Γ.grp v) ⊕ D → Equiv.Perm (Γ.Word Γ.root)
  | .inl x => (Γ.gauge x.1).symm.trans ((Γ.wordPerm x.1 x.2).trans (Γ.gauge x.1))
  | .inr d => (Γ.gauge (Γ.tgt d)).symm.trans ((Γ.pushEquiv d).trans (Γ.gauge (Γ.src d)))

/-- The relations hold among the permutations. -/
theorem lift_generatorPerm : ∀ r ∈ Γ.relations, FreeGroup.lift Γ.generatorPerm r = 1 := by
  rintro r (((⟨v, a, b, rfl⟩ | ⟨d, rfl⟩) | ⟨d, a, ha, rfl⟩) | ⟨v, h, rfl⟩)
  · rw [map_mul, map_mul, map_inv, mul_inv_eq_one]
    ext w : 1
    simp [generatorPerm, map_mul]
  · rw [map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    refine Equiv.ext fun w => ?_
    have key : ∀ (v : V) (hv : v = Γ.src d) (x : Γ.Word Γ.root),
        Γ.castWord hv ((Γ.gauge v).symm x) = (Γ.gauge (Γ.src d)).symm x := fun v hv x => by
      subst hv; rfl
    have h2 : ∀ x : Γ.Word (Γ.tgt (Γ.rev d)),
        Γ.pushEquiv (Γ.rev d) x = (Γ.pushEquiv d).symm (Γ.castWord (Γ.tgt_rev d) x) :=
      fun x => rfl
    show Γ.gauge (Γ.src d) (Γ.pushEquiv d ((Γ.gauge (Γ.tgt d)).symm (Γ.gauge (Γ.tgt d)
      (Γ.pushEquiv (Γ.rev d) ((Γ.gauge (Γ.tgt (Γ.rev d))).symm w))))) = w
    rw [Equiv.symm_apply_apply, h2, Equiv.apply_symm_apply, key, Equiv.apply_symm_apply]
  · rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    refine Equiv.ext fun w => ?_
    simp only [Equiv.Perm.mul_apply, generatorPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
    congr 1
    apply Subtype.ext
    exact Γ.act_push ha ((Γ.gauge (Γ.tgt d)).symm w).2
  · rw [FreeGroup.lift_apply_of]
    refine Equiv.ext fun w => ?_
    have key : ∀ (u : V) (hu : v = u) (x : Γ.Word Γ.root),
        (Γ.gauge u).symm x = Γ.castWord hu ((Γ.gauge v).symm x) := fun u hu x => by
      subst hu; rfl
    simp only [generatorPerm, Equiv.trans_apply, Equiv.Perm.one_apply]
    rw [key (Γ.tgt (Γ.parent v h)) (Γ.src_rev_parent v h).symm, ← Γ.gauge_of_ne v h]
    exact (Γ.gauge v).apply_symm_apply w

/-- The group of the graph acts on the normal words from the root. -/
def toPerm : Γ.Group →* Equiv.Perm (Γ.Word Γ.root) := PresentedGroup.toGroup Γ.lift_generatorPerm

/-- A vertex group acts through the spanning tree. -/
theorem toPerm_vert (v : V) (g : Γ.grp v) (w : Γ.Word v) :
    Γ.toPerm (Γ.vert v g) (Γ.gauge v w) = Γ.gauge v (Γ.wordPerm v g w) := by
  show Γ.toPerm (PresentedGroup.of (.inl ⟨v, g⟩)) _ = _
  rw [toPerm, PresentedGroup.toGroup.of]
  simp [generatorPerm]

/-- A dart acts through the spanning tree. -/
theorem toPerm_dart (d : D) (w : Γ.Word (Γ.tgt d)) :
    Γ.toPerm (Γ.dart d) (Γ.gauge (Γ.tgt d) w) = Γ.gauge (Γ.src d) (Γ.pushEquiv d w) := by
  simp [toPerm, dart, generatorPerm]

/-- The word without steps. -/
def emptyWord (v : V) : Γ.Word v := ⟨([], 1), trivial, one_mem _⟩

/-- **The vertex groups embed.** -/
theorem vert_injective (v : V) : Function.Injective (Γ.vert v) := fun a b hab => by
  have h := congrArg (fun x => Γ.toPerm x (Γ.gauge v (Γ.emptyWord v))) hab
  simp only [toPerm_vert, EmbeddingLike.apply_eq_iff_eq] at h
  simpa [emptyWord, act] using congrArg (fun w => w.1.2) h

open Classical in
/-- An element of a vertex group given by itself, the identity outside the group. -/
def vertOf (v : V) (a : K) : Γ.Group := if h : a ∈ Γ.grp v then Γ.vert v ⟨a, h⟩ else 1

theorem vertOf_mem {v : V} {a : K} (h : a ∈ Γ.grp v) : Γ.vertOf v a = Γ.vert v ⟨a, h⟩ := dif_pos h

theorem vertOf_one (v : V) : Γ.vertOf v 1 = 1 := by
  rw [Γ.vertOf_mem (one_mem _)]; exact map_one _

theorem vertOf_mul {v : V} {a b : K} (ha : a ∈ Γ.grp v) (hb : b ∈ Γ.grp v) :
    Γ.vertOf v (a * b) = Γ.vertOf v a * Γ.vertOf v b := by
  rw [Γ.vertOf_mem ha, Γ.vertOf_mem hb, Γ.vertOf_mem (mul_mem ha hb), ← map_mul]; rfl

/-- The element of a list of steps and a last element. -/
def value : V → List (K × D) → K → Γ.Group
  | v, [], k => Γ.vertOf v k
  | v, p :: l, k => Γ.vertOf v p.1 * Γ.dart p.2 * value (Γ.tgt p.2) l k

/-- The last element splits off. -/
theorem value_mul {v : V} {l : List (K × D)} {a b : K} (ha : a ∈ Γ.grp (Γ.endPoint v l))
    (hb : b ∈ Γ.grp (Γ.endPoint v l)) :
    Γ.value v l (a * b) = Γ.value v l a * Γ.vertOf (Γ.endPoint v l) b := by
  induction l generalizing v with
  | nil => exact Γ.vertOf_mul ha hb
  | cons p l ih => simp only [value, endPoint, ih ha hb, mul_assoc]

/-- Moving multiplies the value. -/
theorem value_act {v : V} {g : K} (hg : g ∈ Γ.grp v) {l : List (K × D)}
    (hl : Γ.IsReducedPath v l) :
    Γ.value v (Γ.act g l).1 (Γ.act g l).2 = Γ.vertOf v g * Γ.value v l 1 := by
  induction l generalizing v g with
  | nil => simp [value, act, vertOf_one]
  | cons p l ih =>
    obtain ⟨hsrc, hp, -, hl', -⟩ := hl
    subst hsrc
    have hb := Γ.rep_inv_mul p.2 (g * p.1)
    have hc : Γ.carry g p ∈ Γ.grp (Γ.tgt p.2) := Γ.tr_mem_grp hb
    have hr := Γ.rep_mem (mul_mem hg hp)
    have hrel := Γ.vert_mul_dart hb
    simp only [value, act]
    rw [ih hc hl', ← mul_assoc, ← mul_assoc, mul_assoc (Γ.vertOf _ _) (Γ.dart _)]
    rw [show Γ.vertOf (Γ.tgt p.2) (Γ.carry g p) = Γ.vert _ ⟨_, Γ.tr_mem_grp hb⟩ from
      Γ.vertOf_mem hc]
    rw [← hrel, ← Γ.vertOf_mem (Γ.edge_le _ hb), ← mul_assoc (Γ.vertOf _ _),
      ← Γ.vertOf_mul hr (Γ.edge_le _ hb), mul_inv_cancel_left, Γ.vertOf_mul hg hp]
    simp only [mul_assoc]

/-- The value of a normal word. -/
def wordValue {v : V} (w : Γ.Word v) : Γ.Group := Γ.value v w.1.1 w.1.2

/-- The end of a normal word. -/
def wordEnd {v : V} (w : Γ.Word v) : V := Γ.endPoint v w.1.1

/-- Vertex groups multiply values and keep ends. -/
theorem wordValue_perm {v : V} (g : Γ.grp v) (w : Γ.Word v) :
    Γ.wordValue (Γ.wordPerm v g w) = Γ.vert v g * Γ.wordValue w ∧
      Γ.wordEnd (Γ.wordPerm v g w) = Γ.wordEnd w := by
  obtain ⟨-, h2, h3⟩ := Γ.isReducedPath_act g.2 w.2.1
  refine ⟨?_, h2⟩
  simp only [wordValue, wordPerm_val]
  rw [Γ.value_mul (h2.symm ▸ h3) (h2.symm ▸ w.2.2), Γ.value_act g.2 w.2.1, h2,
    Γ.vertOf_mem g.2, mul_assoc, ← Γ.value_mul (one_mem _) w.2.2, one_mul]

/-- Darts multiply values and keep ends. -/
theorem wordValue_push (d : D) (w : Γ.Word (Γ.tgt d)) :
    Γ.wordValue (Γ.pushEquiv d w) = Γ.dart d * Γ.wordValue w ∧
      Γ.wordEnd (Γ.pushEquiv d w) = Γ.wordEnd w := by
  obtain ⟨⟨l, k⟩, hw⟩ := w
  cases l with
  | nil => simp [wordValue, wordEnd, pushEquiv, push, value, endPoint, vertOf_one]
  | cons p l =>
    by_cases hp : p = (1, Γ.rev d)
    · subst hp
      simp [wordValue, wordEnd, pushEquiv, push, value, endPoint, vertOf_one, ← mul_assoc]
    · simp [wordValue, wordEnd, pushEquiv, push, hp, value, endPoint, vertOf_one, mul_assoc]

/-- The spanning tree keeps values and ends. -/
theorem wordValue_gauge (v : V) (w : Γ.Word v) :
    Γ.wordValue (Γ.gauge v w) = Γ.wordValue w ∧ Γ.wordEnd (Γ.gauge v w) = Γ.wordEnd w := by
  induction v using gauge.induct Γ with
  | case1 => rw [Γ.gauge_root]; exact ⟨rfl, rfl⟩
  | case2 v h ih =>
    have hc : ∀ (u : V) (hu : v = u), Γ.wordValue (Γ.castWord hu w) = Γ.wordValue w ∧
        Γ.wordEnd (Γ.castWord hu w) = Γ.wordEnd w := fun u hu => by subst hu; exact ⟨rfl, rfl⟩
    obtain ⟨hc1, hc2⟩ := hc _ (Γ.src_rev_parent v h).symm
    obtain ⟨hp1, hp2⟩ := Γ.wordValue_push (Γ.parent v h)
      (Γ.castWord (Γ.src_rev_parent v h).symm w)
    obtain ⟨hg1, hg2⟩ := ih (Γ.pushEquiv (Γ.parent v h)
      (Γ.castWord (Γ.src_rev_parent v h).symm w))
    rw [Γ.gauge_of_ne v h]
    exact ⟨hg1.trans (by rw [hp1, Γ.dart_parent, one_mul]; exact hc1),
      hg2.trans (hp2.trans hc2)⟩

/-- **The action multiplies values and keeps ends.** -/
theorem wordValue_toPerm (x : Γ.Group) (w : Γ.Word Γ.root) :
    Γ.wordValue (Γ.toPerm x w) = x * Γ.wordValue w ∧
      Γ.wordEnd (Γ.toPerm x w) = Γ.wordEnd w := by
  have hx : x ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := Γ.relations))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hx using Subgroup.closure_induction generalizing w with
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, Equiv.Perm.mul_apply]
    exact ⟨by rw [(hx _).1, (hy w).1, mul_assoc], (hx _).2.trans (hy w).2⟩
  | inv x _ hx =>
    obtain ⟨h1, h2⟩ := hx (Γ.toPerm x⁻¹ w)
    rw [show Γ.toPerm x (Γ.toPerm x⁻¹ w) = w by rw [map_inv, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]] at h1 h2
    exact ⟨eq_inv_mul_iff_mul_eq.2 h1.symm, h2.symm⟩
  | mem x hx =>
    obtain ⟨(⟨v, a⟩ | d), rfl⟩ := hx
    · obtain ⟨u, rfl⟩ := (Γ.gauge v).surjective w
      show Γ.wordValue (Γ.toPerm (Γ.vert v a) _) = Γ.vert v a * _ ∧
        Γ.wordEnd (Γ.toPerm (Γ.vert v a) _) = _
      rw [Γ.toPerm_vert, (Γ.wordValue_gauge v _).1, (Γ.wordValue_gauge v _).1,
        (Γ.wordValue_gauge v _).2, (Γ.wordValue_gauge v _).2]
      exact Γ.wordValue_perm a u
    · obtain ⟨u, rfl⟩ := (Γ.gauge (Γ.tgt d)).surjective w
      show Γ.wordValue (Γ.toPerm (Γ.dart d) _) = Γ.dart d * _ ∧
        Γ.wordEnd (Γ.toPerm (Γ.dart d) _) = _
      rw [Γ.toPerm_dart, (Γ.wordValue_gauge _ _).1, (Γ.wordValue_gauge _ _).1,
        (Γ.wordValue_gauge _ _).2, (Γ.wordValue_gauge _ _).2]
      exact Γ.wordValue_push d u

/-- A normal word is the action of its value on the empty word at its end. -/
theorem toPerm_wordValue {v : V} (w : Γ.Word v) :
    Γ.toPerm (Γ.wordValue w) (Γ.gauge _ (Γ.emptyWord (Γ.wordEnd w))) = Γ.gauge v w := by
  obtain ⟨⟨l, k⟩, hw⟩ := w
  induction l generalizing v with
  | nil =>
    show Γ.toPerm (Γ.vertOf v k) (Γ.gauge v (Γ.emptyWord v)) = _
    rw [Γ.vertOf_mem (show k ∈ Γ.grp v from hw.2)]
    refine (Γ.toPerm_vert v _ _).trans ?_
    refine congrArg _ (Subtype.ext ?_)
    simp [emptyWord, act]
  | cons p l ih =>
    obtain ⟨⟨hsrc, hp, hrep, hl, hback⟩, hk⟩ := hw
    subst hsrc
    show Γ.toPerm (Γ.vertOf _ p.1 * Γ.dart p.2 * Γ.value (Γ.tgt p.2) l k)
      (Γ.gauge _ (Γ.emptyWord (Γ.endPoint (Γ.tgt p.2) l))) = _
    have h : Γ.toPerm (Γ.value (Γ.tgt p.2) l k)
        (Γ.gauge _ (Γ.emptyWord (Γ.endPoint (Γ.tgt p.2) l))) =
          Γ.gauge (Γ.tgt p.2) ⟨(l, k), hl, hk⟩ := ih ⟨hl, hk⟩
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, Γ.toPerm_dart,
      Γ.vertOf_mem hp, Γ.toPerm_vert]
    refine congrArg _ (Subtype.ext ?_)
    have hpush : Γ.push p.2 (l, k) = ((1, p.2) :: l, k) := by
      cases l with
      | nil => rfl
      | cons q l =>
        have hq : q ≠ (1, Γ.rev p.2) := fun e => hback q rfl (by rw [e]) (by rw [e])
        simp [push, hq]
    have hc : Γ.carry p.1 (1, p.2) = 1 := by simp [carry, hrep]
    simp [pushEquiv, hpush, act, hc, Γ.act_one hl, hrep]

/-- **Normal forms**: for each vertex, every element is the value of exactly one normal word from
the root that ends there. -/
theorem value_bijective :
    Function.Bijective fun w : Γ.Word Γ.root => (Γ.wordEnd w, Γ.wordValue w) := by
  have hroot := Γ.gauge_root
  refine ⟨fun w w' h => ?_, fun ⟨v, x⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    rw [← hroot w, ← hroot w', ← Γ.toPerm_wordValue w, ← Γ.toPerm_wordValue w']
    simp only at h1 h2
    rw [h1, h2]
  · obtain ⟨h1, h2⟩ := Γ.wordValue_toPerm x (Γ.gauge v (Γ.emptyWord v))
    rw [(Γ.wordValue_gauge v _).1] at h1
    rw [(Γ.wordValue_gauge v _).2] at h2
    exact ⟨_, Prod.ext h2 (h1.trans (by simp [wordValue, emptyWord, value, vertOf_one]))⟩

end LowDimensionalTopology.GraphGroup
