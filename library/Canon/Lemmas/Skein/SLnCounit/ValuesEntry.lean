/-
The entries of morphisms of coloured strands at lists of states.
-/
import Canon.Lemmas.SLnSkein.VectorRelations
import Canon.Lemmas.RibbonGraph.Eval.Objects

/-!
# Entries at lists of states

The indices of a word of coloured strands are read as the lists of the states of its strands, from
left to right, whatever the bracketing.  The entry of a morphism at two lists of states is then
the same before and after a rebracketing, is linear, and is multiplicative for juxtapositions.

## Main definitions

* `Skein.SLnCounit.stateList`: the list of the states of an index.
* `Skein.SLnCounit.entry`: the entry of a morphism at two lists of states.
* `Skein.SLnCounit.Preserves`: a morphism that keeps the list of states.

## Main results

* `Skein.SLnCounit.entry_comp`, `Skein.SLnCounit.entry_tensorHom`: composites and juxtapositions.
* `Skein.SLnCounit.entry_evalObjTensor`: the juxtaposition of boundaries is concatenation.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}

/-- The number of strands of a word. -/
def strandCount : Word Bool → ℕ
  | .unit => 0
  | .gen _ => 1
  | .tensor l r => strandCount l + strandCount r

/-- The states of the strands at an index of a word, from left to right. -/
def stateList (v : Rˣ) : ∀ w : Word Bool, ((vectorBraiding (R := R) n v).val w).ι → List (Fin n)
  | .unit, _ => []
  | .gen _, a => [a]
  | .tensor l r, p => stateList v l p.1 ++ stateList v r p.2

/-- An index gives one state to each strand. -/
theorem length_stateList : ∀ (w : Word Bool) (p), (stateList (R := R) (n := n) v w p).length =
    strandCount w
  | .unit, _ => rfl
  | .gen _, _ => rfl
  | .tensor l r, p => by
    rw [stateList, List.length_append, length_stateList l, length_stateList r]
    rfl

/-- An index is determined by its list of states. -/
theorem stateList_injective : ∀ w : Word Bool,
    Function.Injective (stateList (R := R) (n := n) v w)
  | .unit => fun p q _ => rfl
  | .gen _ => fun p q h => List.head_eq_of_cons_eq h
  | .tensor l r => fun p q h => by
    obtain ⟨h1, h2⟩ :=
      List.append_inj h ((length_stateList l p.1).trans (length_stateList l q.1).symm)
    exact Prod.ext (stateList_injective l h1) (stateList_injective r h2)

/-- Every list with one state for each strand comes from an index. -/
theorem exists_stateList_eq (v : Rˣ) : ∀ (w : Word Bool) (a : List (Fin n)),
    a.length = strandCount w → ∃ p, stateList (R := R) v w p = a
  | .unit, a, h => ⟨PUnit.unit, (List.eq_nil_of_length_eq_zero h).symm⟩
  | .gen _, a, h => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h
    exact ⟨x, rfl⟩
  | .tensor l r, a, h => by
    have h' : a.length = strandCount l + strandCount r := h
    obtain ⟨p, hp⟩ := exists_stateList_eq v l (a.take (strandCount l))
      (List.length_take_of_le (by omega))
    obtain ⟨q, hq⟩ := exists_stateList_eq v r (a.drop (strandCount l))
      (by rw [List.length_drop]; omega)
    exact ⟨(p, q), by rw [stateList, hp, hq, List.take_append_drop]⟩

variable {X Y Z : VectorCat R n v}

/-- The entry of a morphism at two lists of states, zero for lists of other lengths. -/
def entry (f : X ⟶ Y) (a b : List (Fin n)) : R :=
  ∑ p, ∑ q, if stateList v X.word p = a ∧ stateList v Y.word q = b then f.1.1 p q else 0

/-- The entry at the lists of two indices is the entry of the matrix. -/
theorem entry_stateList (f : X ⟶ Y) (p : ((vectorBraiding (R := R) n v).val X.word).ι)
    (q : ((vectorBraiding (R := R) n v).val Y.word).ι) :
    entry f (stateList v X.word p) (stateList v Y.word q) = f.1.1 p q := by
  unfold entry
  rw [Finset.sum_eq_single p ?_ (by simp), Finset.sum_eq_single q ?_ (by simp)]
  · simp
  · exact fun q' _ h => if_neg fun e => h (stateList_injective _ e.2)
  · exact fun p' _ h => Finset.sum_eq_zero fun q' _ => if_neg fun e => h (stateList_injective _ e.1)

/-- Entries are additive. -/
theorem entry_add (f g : X ⟶ Y) (a b : List (Fin n)) :
    entry (f + g) a b = entry f a b + entry g a b := by
  unfold entry
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  show (if _ then f.1.1 p q + g.1.1 p q else 0) = _
  split_ifs <;> simp

/-- Entries are homogeneous. -/
theorem entry_smul (c : R) (f : X ⟶ Y) (a b : List (Fin n)) :
    entry (c • f) a b = c * entry f a b := by
  simp only [entry, Finset.mul_sum, mul_ite, mul_zero]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => rfl

/-- The entry as a linear map. -/
def entryLinear (a b : List (Fin n)) : (X ⟶ Y) →ₗ[R] R where
  toFun f := entry f a b
  map_add' f g := entry_add f g a b
  map_smul' c f := entry_smul c f a b

/-- The value of the linear map. -/
theorem entryLinear_apply (f : X ⟶ Y) (a b : List (Fin n)) :
    entryLinear a b f = entry f a b := rfl

/-- The entry vanishes at a list with the wrong number of states on the left. -/
theorem entry_eq_zero_left (f : X ⟶ Y) {a : List (Fin n)} (h : a.length ≠ strandCount X.word)
    (b : List (Fin n)) : entry f a b = 0 :=
  Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun _ _ =>
    if_neg fun e => h ((congrArg List.length e.1).symm.trans (length_stateList _ p))

/-- The entry vanishes at a list with the wrong number of states on the right. -/
theorem entry_eq_zero_right (f : X ⟶ Y) (a : List (Fin n)) {b : List (Fin n)}
    (h : b.length ≠ strandCount Y.word) : entry f a b = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun q _ =>
    if_neg fun e => h ((congrArg List.length e.2).symm.trans (length_stateList _ q))

/-- Morphisms with the same entries are equal. -/
theorem hom_ext_entry {f g : X ⟶ Y} (h : ∀ a b, entry f a b = entry g a b) : f = g :=
  GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext (RMat.hom_ext fun p q => by
    rw [← entry_stateList f, ← entry_stateList g, h]))

/-- The entries of an identity. -/
theorem entry_id (a b : List (Fin n)) :
    entry (𝟙 X) a b = if a.length = strandCount X.word ∧ a = b then 1 else 0 := by
  by_cases ha : a.length = strandCount X.word
  · by_cases hb : b.length = strandCount X.word
    · obtain ⟨p, rfl⟩ := exists_stateList_eq v X.word a ha
      obtain ⟨q, rfl⟩ := exists_stateList_eq v X.word b hb
      rw [entry_stateList]
      exact (RMat.id_apply _ p q).trans (if_congr
        ⟨fun e => ⟨ha, e ▸ rfl⟩, fun e => stateList_injective _ e.2⟩ rfl rfl)
    · rw [entry_eq_zero_right _ _ hb, if_neg]
      rintro ⟨-, rfl⟩
      exact hb ha
  · rw [entry_eq_zero_left _ ha, if_neg fun e => ha e.1]

/-- **The entries of a composite**, summed over the states in between. -/
theorem entry_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a c : List (Fin n)) :
    entry (f ≫ g) a c =
      ∑ p, entry f a (stateList v Y.word p) * entry g (stateList v Y.word p) c := by
  by_cases ha : a.length = strandCount X.word
  · by_cases hc : c.length = strandCount Z.word
    · obtain ⟨p, rfl⟩ := exists_stateList_eq v X.word a ha
      obtain ⟨q, rfl⟩ := exists_stateList_eq v Z.word c hc
      simp only [entry_stateList]
      exact RMat.comp_apply _ _ p q
    · simp [entry_eq_zero_right _ _ hc]
  · simp [entry_eq_zero_left _ ha]

/-- A morphism keeps the list of states. -/
def Preserves (f : X ⟶ Y) : Prop :=
  strandCount X.word = strandCount Y.word ∧
    ∀ a b, entry f a b = if a.length = strandCount X.word ∧ a = b then 1 else 0

/-- The identity keeps the states. -/
theorem Preserves.id (X : VectorCat R n v) : Preserves (𝟙 X) :=
  ⟨rfl, entry_id⟩

/-- An equality of objects keeps the states. -/
theorem Preserves.eqToHom (h : X = Y) : Preserves (CategoryTheory.eqToHom h) := by
  subst h
  exact Preserves.id X

/-- A morphism that keeps the states does not change the entries of what follows it. -/
theorem Preserves.entry_comp_left {f : X ⟶ Y} (hf : Preserves f) (g : Y ⟶ Z)
    (a c : List (Fin n)) : entry (f ≫ g) a c = entry g a c := by
  rw [entry_comp]
  by_cases ha : a.length = strandCount Y.word
  · obtain ⟨p, rfl⟩ := exists_stateList_eq v Y.word a ha
    rw [Finset.sum_eq_single p (fun p' _ h => by
      rw [hf.2, if_neg fun e => h (stateList_injective _ e.2).symm, zero_mul]) (by simp),
      hf.2, if_pos ⟨ha.trans hf.1.symm, rfl⟩, one_mul]
  · rw [entry_eq_zero_left g ha]
    exact Finset.sum_eq_zero fun p _ => by
      rw [hf.2, if_neg fun e => ha (e.1.trans hf.1), zero_mul]

/-- A morphism that keeps the states does not change the entries of what precedes it. -/
theorem Preserves.entry_comp_right {g : Y ⟶ Z} (hg : Preserves g) (f : X ⟶ Y)
    (a c : List (Fin n)) : entry (f ≫ g) a c = entry f a c := by
  rw [entry_comp]
  by_cases hc : c.length = strandCount Y.word
  · obtain ⟨p, rfl⟩ := exists_stateList_eq v Y.word c hc
    rw [Finset.sum_eq_single p (fun p' _ h => by
      rw [hg.2, if_neg fun e => h (stateList_injective _ e.2), mul_zero]) (by simp),
      hg.2, if_pos ⟨hc, rfl⟩, mul_one]
  · rw [entry_eq_zero_right f _ hc]
    exact Finset.sum_eq_zero fun p _ => by
      rw [hg.2, if_neg, mul_zero]
      rintro ⟨e, rfl⟩
      exact hc e

/-- Composites keep the states. -/
theorem Preserves.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Preserves f) (hg : Preserves g) :
    Preserves (f ≫ g) :=
  ⟨hf.1.trans hg.1, fun a b => by rw [hg.entry_comp_right, hf.2]⟩

/-- The inverse of an isomorphism that keeps the states keeps them. -/
theorem Preserves.inv {e : X ≅ Y} (he : Preserves e.hom) : Preserves e.inv := by
  refine ⟨he.1.symm, fun a b => ?_⟩
  rw [← he.entry_comp_left e.inv, e.hom_inv_id, entry_id]
  exact if_congr (by rw [he.1]) rfl rfl

/-- **Juxtaposition concatenates the states.** -/
theorem entry_tensorHom {X' Y' : VectorCat R n v} (f : X ⟶ Y) (g : X' ⟶ Y')
    {a a' b b' : List (Fin n)} (ha : a.length = strandCount X.word)
    (hb : b.length = strandCount Y.word) :
    entry (f ⊗ₘ g) (a ++ a') (b ++ b') = entry f a b * entry g a' b' := by
  obtain ⟨p, rfl⟩ := exists_stateList_eq v X.word a ha
  obtain ⟨q, rfl⟩ := exists_stateList_eq v Y.word b hb
  by_cases ha' : a'.length = strandCount X'.word
  · by_cases hb' : b'.length = strandCount Y'.word
    · obtain ⟨p', rfl⟩ := exists_stateList_eq v X'.word a' ha'
      obtain ⟨q', rfl⟩ := exists_stateList_eq v Y'.word b' hb'
      rw [entry_stateList f, entry_stateList g]
      refine (entry_stateList (f ⊗ₘ g) (p, p') (q, q')).trans ?_
      exact congrFun (congrFun ((GenBraiding.NatObj.tensorHom_val f.1 g.1).trans
        (RMat.tensorHom_def' f.1.1 g.1.1)) (p, p')) (q, q')
    · rw [entry_eq_zero_right g _ hb', mul_zero, entry_eq_zero_right _ _ ?_]
      rw [List.length_append, hb]
      exact fun h => hb' (Nat.add_left_cancel h)
  · rw [entry_eq_zero_left g ha', mul_zero, entry_eq_zero_left _ ?_]
    rw [List.length_append, ha]
    exact fun h => ha' (Nat.add_left_cancel h)

/-- The entries of a morphism whose matrix is that of a map keeping the states. -/
theorem Preserves.of_perm {f : X ⟶ Y}
    {e : ((vectorBraiding (R := R) n v).val X.word).ι → ((vectorBraiding (R := R) n v).val Y.word).ι}
    (hf : f.1.1 = RMat.perm e) (he : ∀ p, stateList v Y.word (e p) = stateList v X.word p)
    (hcount : strandCount X.word = strandCount Y.word) : Preserves f := by
  refine ⟨hcount, fun a b => ?_⟩
  by_cases ha : a.length = strandCount X.word
  · by_cases hb : b.length = strandCount Y.word
    · obtain ⟨p, rfl⟩ := exists_stateList_eq v X.word a ha
      obtain ⟨q, rfl⟩ := exists_stateList_eq v Y.word b hb
      rw [entry_stateList, hf]
      exact if_congr ⟨fun h => ⟨ha, h ▸ (he p).symm⟩,
        fun h => stateList_injective _ ((he p).trans h.2)⟩ rfl rfl
    · rw [entry_eq_zero_right _ _ hb, if_neg fun e => hb (by rw [← e.2, e.1, hcount])]
  · rw [entry_eq_zero_left _ ha, if_neg fun e => ha e.1]

/-- Reassociation keeps the states. -/
theorem Preserves.associator (X Y Z : VectorCat R n v) : Preserves (α_ X Y Z).hom :=
  Preserves.of_perm (e := RMat.assocFun _ _ _) rfl
    (fun _ => (List.append_assoc _ _ _).symm) (Nat.add_assoc _ _ _)

/-- The left unitor keeps the states. -/
theorem Preserves.leftUnitor (X : VectorCat R n v) : Preserves (λ_ X).hom :=
  Preserves.of_perm (e := Prod.snd) rfl (fun _ => rfl) (Nat.zero_add _)

/-- The right unitor keeps the states. -/
theorem Preserves.rightUnitor (X : VectorCat R n v) : Preserves (ρ_ X).hom :=
  Preserves.of_perm (e := Prod.fst) rfl (fun _ => (List.append_nil _).symm) rfl

/-- Juxtapositions keep the states. -/
theorem Preserves.tensorHom {X' Y' : VectorCat R n v} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : Preserves f) (hg : Preserves g) : Preserves (f ⊗ₘ g) := by
  refine ⟨congrArg₂ (· + ·) hf.1 hg.1, fun a b => ?_⟩
  by_cases ha : a.length = strandCount (X ⊗ X').word
  · by_cases hb : b.length = strandCount (Y ⊗ Y').word
    · have ha' : a.length = strandCount X.word + strandCount X'.word := ha
      have hb' : b.length = strandCount Y.word + strandCount Y'.word := hb
      obtain ⟨a₁, a₂, rfl, h1, -⟩ : ∃ a₁ a₂, a = a₁ ++ a₂ ∧ a₁.length = strandCount X.word ∧ True :=
        ⟨_, _, (List.take_append_drop _ a).symm, List.length_take_of_le (by omega), trivial⟩
      obtain ⟨b₁, b₂, rfl, h2, -⟩ : ∃ b₁ b₂, b = b₁ ++ b₂ ∧ b₁.length = strandCount Y.word ∧ True :=
        ⟨_, _, (List.take_append_drop _ b).symm, List.length_take_of_le (by omega), trivial⟩
      rw [List.length_append] at ha'
      rw [entry_tensorHom f g h1 h2, hf.2, hg.2, ite_zero_mul_ite_zero, mul_one]
      refine if_congr ⟨fun h => ⟨ha, h.1.2 ▸ h.2.2 ▸ rfl⟩, fun h => ?_⟩ rfl rfl
      obtain ⟨e1, e2⟩ := List.append_inj h.2 (h1.trans (hf.1.trans h2.symm))
      exact ⟨⟨h1, e1⟩, ⟨by omega, e2⟩⟩
    · rw [entry_eq_zero_right _ _ hb, if_neg]
      rintro ⟨e, rfl⟩
      exact hb (e.trans (congrArg₂ (· + ·) hf.1 hg.1))
  · rw [entry_eq_zero_left _ ha, if_neg fun e => ha e.1]

/-- Whiskering keeps the states. -/
theorem Preserves.whiskerLeft (W : VectorCat R n v) {f : X ⟶ Y} (hf : Preserves f) :
    Preserves (W ◁ f) := by
  rw [← id_tensorHom]
  exact (Preserves.id W).tensorHom hf

/-- Whiskering keeps the states. -/
theorem Preserves.whiskerRight {f : X ⟶ Y} (hf : Preserves f) (W : VectorCat R n v) :
    Preserves (f ▷ W) := by
  rw [← tensorHom_id]
  exact hf.tensorHom (Preserves.id W)

/-- Splitting off the first object of a list keeps the states. -/
theorem Preserves.tensorListCons (X : VectorCat R n v) : ∀ L : List (VectorCat R n v),
    Preserves (RibbonGraphB.tensorListCons X L).hom
  | [] => Preserves.inv (e := ρ_ X) (Preserves.rightUnitor X)
  | _ :: _ => Preserves.id _

/-- The comparison of a product of two lists keeps the states. -/
theorem Preserves.tensorListAppend : ∀ L L' : List (VectorCat R n v),
    Preserves (RibbonGraphB.tensorListAppend L L').hom
  | [], L' => Preserves.leftUnitor _
  | X :: L, L' => by
    rw [tensorListAppend_cons_hom]
    exact ((Preserves.tensorListCons X L).whiskerRight _).comp
      ((Preserves.associator _ _ _).comp
        (((Preserves.tensorListAppend L L').whiskerLeft X).comp
          (Preserves.inv (Preserves.tensorListCons X (L ++ L')))))

/-- The tensorator of boundaries keeps the states. -/
theorem Preserves.evalObjTensor (A B : Boundary (VectorCat R n v)) :
    Preserves (Boundary.evalObjTensor A B).hom := by
  rw [Boundary.evalObjTensor_hom]
  exact (Preserves.tensorListAppend _ _).comp (Preserves.eqToHom _)

/-- **Juxtaposed boundaries**: the entries are the products of the entries. -/
theorem entry_evalObjTensor {A A' B B' : Boundary (VectorCat R n v)}
    (f : A.evalObj ⟶ B.evalObj) (g : A'.evalObj ⟶ B'.evalObj) {a a' b b' : List (Fin n)}
    (ha : a.length = strandCount A.evalObj.word) (hb : b.length = strandCount B.evalObj.word) :
    entry ((Boundary.evalObjTensor A A').inv ≫ (f ⊗ₘ g) ≫ (Boundary.evalObjTensor B B').hom)
      (a ++ a') (b ++ b') = entry f a b * entry g a' b' := by
  rw [(Preserves.inv (Preserves.evalObjTensor A A')).entry_comp_left,
    (Preserves.evalObjTensor B B').entry_comp_right, entry_tensorHom f g ha hb]

/-- A product of generators has a strand for each of them. -/
theorem strandCount_tensorList : ∀ L : List (VectorCat R n v),
    strandCount (tensorList L).word = (L.map fun X => strandCount X.word).sum
  | [] => rfl
  | [X] => by simp [tensorList]
  | X :: Y :: L => by
    have h : strandCount (tensorList (X :: Y :: L)).word =
      strandCount X.word + strandCount (tensorList (Y :: L)).word := rfl
    rw [h, strandCount_tensorList (Y :: L)]
    rfl

/-- A boundary of points coloured by a strand has a strand for each point. -/
theorem strandCount_evalObj {A : Boundary (VectorCat R n v)} {x : Bool}
    (hA : ∀ p ∈ A.pts, p.2.2.1 = (⟨.gen x⟩ : VectorCat R n v)) :
    strandCount A.evalObj.word = A.pointList.length := by
  rw [Boundary.evalObj, strandCount_tensorList, List.map_map]
  have h : ∀ l : List _, (∀ p ∈ l, p ∈ A.pointList) →
      (l.map ((fun X : VectorCat R n v => strandCount X.word) ∘ Boundary.ptObj)).sum =
        l.length := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hl
      obtain ⟨q, w, X, d⟩ := p
      have hp : X = (⟨.gen x⟩ : VectorCat R n v) :=
        hA _ (A.mem_pointList.1 (hl _ List.mem_cons_self))
      subst hp
      rw [List.map_cons, List.sum_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq),
        List.length_cons, Nat.add_comm]
      cases d <;> rfl
  exact h _ fun _ hp => hp

/-- The entries of a turn with its ends on the right. -/
theorem entry_cup (x : Bool) (a b : Fin n) :
    entry (VectorCat.cup (R := R) v x) [] [a, b] = cupMat v PUnit.unit (a, b) :=
  entry_stateList (VectorCat.cup v x) PUnit.unit (a, b)

/-- The entries of a turn with its ends on the left. -/
theorem entry_cap (x : Bool) (a b : Fin n) :
    entry (VectorCat.cap (R := R) v x) [a, b] [] = capMat v (a, b) PUnit.unit :=
  entry_stateList (VectorCat.cap v x) (a, b) PUnit.unit

/-- A word of equal strands has their number of strands. -/
theorem strandCount_genPow (x : Bool) : ∀ k : ℕ, strandCount (genPow x k) = k
  | 0 => rfl
  | k + 1 => by rw [strandCount, strandCount, strandCount_genPow x k, Nat.add_comm]

/-- The states of strands of one direction. -/
theorem stateList_genPow (x : Bool) : ∀ (k : ℕ)
    (p : ((vectorBraiding (R := R) n v).val (genPow x k)).ι),
    stateList v (genPow x k) p = List.ofFn (powStates v x k p)
  | 0, _ => List.ofFn_zero.symm
  | k + 1, p => by
    rw [powStates_succ, List.ofFn_cons, stateList, stateList, stateList_genPow x k]
    rfl

end Skein.SLnCounit

end
