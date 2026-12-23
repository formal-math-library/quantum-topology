/-
Coloured braids in the category of framed tangles: a braid on `n` strands acts on the morphisms
into the words of `n` letters by crossings of neighbouring strands, and a pure braid, which
keeps every word, is drawn on a word as an endomorphism of it.
-/
import Canon.Tangle.FramedRibbon
import Canon.Braid.Pure
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.Pure

/-!
# Coloured braids in the category of framed tangles

The strands of a braid drawn in the category `TangleB.FT` of framed tangles are directed, each
downwards or upwards, as the letters of a word say, and a crossing of two neighbouring strands
exchanges two letters of the word. So the braid group on `n` strands acts on the morphisms from
a fixed word into all the words of `n` letters, and a pure braid keeps the target.

## Main definitions

* `TangleB.FT.crossAt p i v`: the crossing of the strands in the places `i` and `i + 1` of the
  word `v`.
* `TangleB.FT.braidAction u n`: the action of the braid group on `n` strands on the morphisms
  from `u` into the words of `n` letters.
* `TangleB.FT.colouredBraid v h β`: the pure braid `β` drawn on the word `v`.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The word `v` with the letters in its places `i` and `i + 1` exchanged; places are counted
from `0`, and a word without a place `i + 1` is left as it is. -/
def swapAt : ℕ → List Bool → List Bool
  | 0, a :: b :: v => b :: a :: v
  | 0, v => v
  | i + 1, a :: v => a :: swapAt i v
  | _ + 1, [] => []

/-- The crossing of a strand on the letter `a` with a strand on the letter `b` on its right: the
braiding of the two one-letter words when `p` holds, and otherwise the inverse of the braiding
of the two words taken in the other order. -/
noncomputable def cross (p : Bool) (a b : Bool) : of [a] ⊗ of [b] ⟶ of [b] ⊗ of [a] :=
  bif p then (β_ (of [a]) (of [b])).hom else (β_ (of [b]) (of [a])).inv

theorem cross_comp_cross_not (p : Bool) (a b : Bool) :
    cross p a b ≫ cross (!p) b a = 𝟙 (of [a] ⊗ of [b]) := by
  cases p
  · exact (β_ (of [b]) (of [a])).inv_hom_id
  · exact (β_ (of [a]) (of [b])).hom_inv_id

/-- The crossing of the strands in the places `i` and `i + 1` of the word `v`, beside the
vertical strands on the other letters: the crossing `cross p` of the two letters in these places.
A word without a place `i + 1` has no such crossing, and gets the identity. -/
noncomputable def crossAt (p : Bool) : (i : ℕ) → (v : List Bool) → (of v ⟶ of (swapAt i v))
  | 0, a :: b :: v => (cross p a b ▷ of v : of (a :: b :: v) ⟶ of (b :: a :: v))
  | 0, [] => 𝟙 _
  | 0, [_] => 𝟙 _
  | i + 1, a :: v => (of [a] ◁ crossAt p i v : of (a :: v) ⟶ of (a :: swapAt i v))
  | _ + 1, [] => 𝟙 _

/-- A letter put in front of a morphism out of a word, with its target. -/
noncomputable def consOut (a : Bool) {v : List Bool} (x : Σ w : List Bool, (of v ⟶ of w)) :
    Σ w : List Bool, (of (a :: v) ⟶ of w) :=
  ⟨a :: x.1, (of [a] ◁ x.2 : of (a :: v) ⟶ of (a :: x.1))⟩

theorem swapAt_swapAt_crossAt (p : Bool) : ∀ (i : ℕ) (v : List Bool),
    (⟨swapAt i (swapAt i v), crossAt p i v ≫ crossAt (!p) i (swapAt i v)⟩ :
      Σ w : List Bool, (of v ⟶ of w)) = ⟨v, 𝟙 (of v)⟩
  | 0, a :: b :: v => by
    show (⟨a :: b :: v, (cross p a b ▷ of v : of (a :: b :: v) ⟶ of (b :: a :: v)) ≫
      (cross (!p) b a ▷ of v : of (b :: a :: v) ⟶ of (a :: b :: v))⟩ :
      Σ w : List Bool, (of (a :: b :: v) ⟶ of w)) = _
    refine congrArg (Sigma.mk (a :: b :: v)) ?_
    refine (comp_whiskerRight (cross p a b) (cross (!p) b a) (of v)).symm.trans ?_
    rw [cross_comp_cross_not]
    exact id_whiskerRight _ _
  | 0, [] => congrArg (Sigma.mk []) (Category.comp_id _)
  | 0, [a] => congrArg (Sigma.mk [a]) (Category.comp_id _)
  | i + 1, a :: v => by
    have h := congrArg (consOut a) (swapAt_swapAt_crossAt p i v)
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (Sigma.mk (a :: swapAt i (swapAt i v)))
        (whiskerLeft_comp (of [a]) (crossAt p i v) (crossAt (!p) i (swapAt i v))).symm
    · exact congrArg (Sigma.mk (a :: v)) (whiskerLeft_id (of [a]) (of v))
  | _ + 1, [] => congrArg (Sigma.mk []) (Category.comp_id _)

theorem whiskerLeft_whiskerLeft_singleton (a b : Bool) {w w' : List Bool} (g : of w ⟶ of w') :
    (of [a] ◁ (of [b] ◁ g) : of (a :: b :: w) ⟶ of (a :: b :: w')) = (of [a] ⊗ of [b]) ◁ g :=
  ((tensor_whiskerLeft (of [a]) (of [b]) g).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm

theorem whiskerRight_whiskerRight_singleton {a b a' b' : Bool}
    (f : of [a] ⊗ of [b] ⟶ of [a'] ⊗ of [b']) (c : Bool) (w : List Bool) :
    ((f ▷ of [c]) ▷ of w : of (a :: b :: c :: w) ⟶ of (a' :: b' :: c :: w)) = f ▷ of (c :: w) :=
  ((whiskerRight_tensor f (of [c]) (of w)).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm

theorem whiskerLeft_whiskerRight_singleton (b : Bool) {a c a' c' : Bool}
    (g : of [a] ⊗ of [c] ⟶ of [a'] ⊗ of [c']) (w : List Bool) :
    ((of [b] ◁ g) ▷ of w : of (b :: a :: c :: w) ⟶ of (b :: a' :: c' :: w)) = of [b] ◁ (g ▷ of w) :=
  (whisker_assoc (of [b]) g (of w)).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- Crossings in places that are at least two apart commute. -/
theorem crossAt_comm (p : Bool) : ∀ (i j : ℕ) (_ : i + 2 ≤ j) (v : List Bool),
    (⟨swapAt i (swapAt j v), crossAt p j v ≫ crossAt p i (swapAt j v)⟩ :
      Σ w : List Bool, (of v ⟶ of w)) =
      ⟨swapAt j (swapAt i v), crossAt p i v ≫ crossAt p j (swapAt i v)⟩
  | 0, j + 2, _, a :: b :: w => by
    refine congrArg (Sigma.mk (b :: a :: swapAt j w)) ?_
    show (of [a] ◁ (of [b] ◁ crossAt p j w) : of (a :: b :: w) ⟶ of (a :: b :: swapAt j w)) ≫
        (cross p a b ▷ of (swapAt j w) : of (a :: b :: swapAt j w) ⟶ of (b :: a :: swapAt j w)) =
      (cross p a b ▷ of w : of (a :: b :: w) ⟶ of (b :: a :: w)) ≫
        (of [b] ◁ (of [a] ◁ crossAt p j w) : of (b :: a :: w) ⟶ of (b :: a :: swapAt j w))
    rw [whiskerLeft_whiskerLeft_singleton, whiskerLeft_whiskerLeft_singleton]
    exact whisker_exchange (cross p a b) (crossAt p j w)
  | 0, j + 2, _, [] => rfl
  | 0, j + 2, _, [a] => by
    refine congrArg (Sigma.mk [a]) ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | i + 1, j + 1, h, a :: v => by
    have h' := congrArg (consOut a) (crossAt_comm p i j (by omega) v)
    refine Eq.trans ?_ (h'.trans ?_)
    · exact congrArg (Sigma.mk (a :: swapAt i (swapAt j v)))
        (whiskerLeft_comp (of [a]) (crossAt p j v) (crossAt p i (swapAt j v))).symm
    · exact congrArg (Sigma.mk (a :: swapAt j (swapAt i v)))
        (whiskerLeft_comp (of [a]) (crossAt p i v) (crossAt p j (swapAt i v)))
  | i + 1, j + 1, _, [] => rfl

theorem associator_inv_comp_singleton (a b c : Bool) {z : FT}
    (f : (of [a] ⊗ of [b]) ⊗ of [c] ⟶ z) : (α_ (of [a]) (of [b]) (of [c])).inv ≫ f = f :=
  Category.id_comp f

theorem associator_hom_comp_singleton (a b c : Bool) {z : FT}
    (f : of [a] ⊗ of [b] ⊗ of [c] ⟶ z) : (α_ (of [a]) (of [b]) (of [c])).hom ≫ f = f :=
  Category.id_comp f

theorem comp_associator_hom_singleton (a b c : Bool) {z : FT}
    (f : z ⟶ (of [a] ⊗ of [b]) ⊗ of [c]) : f ≫ (α_ (of [a]) (of [b]) (of [c])).hom = f :=
  Category.comp_id f

/-- The Yang–Baxter equation for the crossings of three strands. -/
theorem yang_baxter_singleton (a b c : Bool) :
    ((β_ (of [a]) (of [b])).hom ▷ of [c] : of [a, b, c] ⟶ of [b, a, c]) ≫
        (of [b] ◁ (β_ (of [a]) (of [c])).hom : of [b, a, c] ⟶ of [b, c, a]) ≫
        ((β_ (of [b]) (of [c])).hom ▷ of [a] : of [b, c, a] ⟶ of [c, b, a]) =
      (of [a] ◁ (β_ (of [b]) (of [c])).hom : of [a, b, c] ⟶ of [a, c, b]) ≫
        ((β_ (of [a]) (of [c])).hom ▷ of [b] : of [a, c, b] ⟶ of [c, a, b]) ≫
        (of [c] ◁ (β_ (of [a]) (of [b])).hom : of [c, a, b] ⟶ of [c, b, a]) := by
  have h := BraidedCategory.yang_baxter (of [a]) (of [b]) (of [c])
  rw [associator_inv_comp_singleton, associator_hom_comp_singleton,
    associator_inv_comp_singleton, comp_associator_hom_singleton,
    associator_inv_comp_singleton, associator_hom_comp_singleton] at h
  exact h

/-- The braid relation between the crossings in neighbouring places. -/
theorem crossAt_braid : ∀ (i : ℕ) (v : List Bool) (_ : i + 2 < v.length),
    (⟨swapAt i (swapAt (i + 1) (swapAt i v)), crossAt true i v ≫
        crossAt true (i + 1) (swapAt i v) ≫ crossAt true i (swapAt (i + 1) (swapAt i v))⟩ :
      Σ w : List Bool, (of v ⟶ of w)) =
      ⟨swapAt (i + 1) (swapAt i (swapAt (i + 1) v)), crossAt true (i + 1) v ≫
        crossAt true i (swapAt (i + 1) v) ≫ crossAt true (i + 1) (swapAt i (swapAt (i + 1) v))⟩
  | 0, a :: b :: c :: w, _ => by
    refine congrArg (Sigma.mk (c :: b :: a :: w)) ?_
    show ((β_ (of [a]) (of [b])).hom ▷ of (c :: w) :
          of (a :: b :: c :: w) ⟶ of (b :: a :: c :: w)) ≫
        (of [b] ◁ ((β_ (of [a]) (of [c])).hom ▷ of w) :
          of (b :: a :: c :: w) ⟶ of (b :: c :: a :: w)) ≫
        ((β_ (of [b]) (of [c])).hom ▷ of (a :: w) : of (b :: c :: a :: w) ⟶ of (c :: b :: a :: w)) =
      (of [a] ◁ ((β_ (of [b]) (of [c])).hom ▷ of w) :
          of (a :: b :: c :: w) ⟶ of (a :: c :: b :: w)) ≫
        ((β_ (of [a]) (of [c])).hom ▷ of (b :: w) : of (a :: c :: b :: w) ⟶ of (c :: a :: b :: w)) ≫
        (of [c] ◁ ((β_ (of [a]) (of [b])).hom ▷ of w) :
          of (c :: a :: b :: w) ⟶ of (c :: b :: a :: w))
    have h := congrArg (fun f => f ▷ of w) (yang_baxter_singleton a b c)
    simp only [comp_whiskerRight] at h
    rw [whiskerRight_whiskerRight_singleton, whiskerRight_whiskerRight_singleton,
      whiskerRight_whiskerRight_singleton, whiskerLeft_whiskerRight_singleton,
      whiskerLeft_whiskerRight_singleton, whiskerLeft_whiskerRight_singleton] at h
    exact h
  | i + 1, a :: v, h => by
    have h' := congrArg (consOut a)
      (crossAt_braid i v (by simp only [List.length_cons] at h; omega))
    refine Eq.trans ?_ (h'.trans ?_)
    · refine congrArg (Sigma.mk (a :: swapAt i (swapAt (i + 1) (swapAt i v)))) ?_
      exact ((whiskerLeft_comp (of [a]) _ _).trans
        (congrArg (fun f => of [a] ◁ crossAt true i v ≫ f) (whiskerLeft_comp (of [a]) _ _))).symm
    · refine congrArg (Sigma.mk (a :: swapAt (i + 1) (swapAt i (swapAt (i + 1) v)))) ?_
      exact (whiskerLeft_comp (of [a]) _ _).trans
        (congrArg (fun f => of [a] ◁ crossAt true (i + 1) v ≫ f) (whiskerLeft_comp (of [a]) _ _))

theorem length_swapAt : ∀ (i : ℕ) (v : List Bool), (swapAt i v).length = v.length
  | 0, _ :: _ :: _ => rfl
  | 0, [] => rfl
  | 0, [_] => rfl
  | i + 1, _ :: v => congrArg (· + 1) (length_swapAt i v)
  | _ + 1, [] => rfl

/-- The morphisms of the category of framed tangles from the word `u` to the words of `n`
letters, each with its target. -/
abbrev WordHom (u : FT) (n : ℕ) : Type :=
  Σ v : {v : List Bool // v.length = n}, (u ⟶ of v.1)

variable {u : FT} {n : ℕ}

theorem WordHom.ext_of_eq {x y : WordHom u n}
    (h : (⟨x.1.1, x.2⟩ : Σ w : List Bool, (u ⟶ of w)) = ⟨y.1.1, y.2⟩) : x = y := by
  obtain ⟨⟨v, hv⟩, f⟩ := x
  obtain ⟨⟨w, hw⟩, g⟩ := y
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h2
  rfl

/-- A morphism to a word followed by the crossing of the strands in the places `i` and `i + 1`
of that word. -/
noncomputable def crossHom (p : Bool) (i : ℕ) (x : WordHom u n) : WordHom u n :=
  ⟨⟨swapAt i x.1.1, (length_swapAt i x.1.1).trans x.1.2⟩, x.2 ≫ crossAt p i x.1.1⟩

theorem crossHom_crossHom_eq (p q : Bool) (i j : ℕ) (x y : WordHom u n) {w : List Bool}
    {g : of x.1.1 ⟶ of w} (hy : (⟨y.1.1, y.2⟩ : Σ w : List Bool, (u ⟶ of w)) = ⟨w, x.2 ≫ g⟩)
    (h : (⟨swapAt j (swapAt i x.1.1), crossAt p i x.1.1 ≫ crossAt q j (swapAt i x.1.1)⟩ :
      Σ w : List Bool, (of x.1.1 ⟶ of w)) = ⟨w, g⟩) :
    crossHom q j (crossHom p i x) = y := by
  refine WordHom.ext_of_eq (Eq.trans ?_ hy.symm)
  have h' := congrArg (fun z : Σ w : List Bool, (of x.1.1 ⟶ of w) =>
    (⟨z.1, x.2 ≫ z.2⟩ : Σ w : List Bool, (u ⟶ of w))) h
  refine Eq.trans ?_ h'
  exact congrArg (Sigma.mk (swapAt j (swapAt i x.1.1))) (Category.assoc _ _ _)

/-- The crossing of the strands in the places `i` and `i + 1`, acting on the morphisms from `u`
to the words of `n` letters: a morphism is followed by the crossing in which the strand from the
bottom left passes in front. Its inverse is the crossing in which that strand passes behind. -/
noncomputable def crossPerm (u : FT) (n i : ℕ) : Equiv.Perm (WordHom u n) where
  toFun := crossHom true i
  invFun := crossHom false i
  left_inv x := crossHom_crossHom_eq true false i i x x
    (congrArg (Sigma.mk x.1.1) (Category.comp_id x.2).symm) (swapAt_swapAt_crossAt true i x.1.1)
  right_inv x := crossHom_crossHom_eq false true i i x x
    (congrArg (Sigma.mk x.1.1) (Category.comp_id x.2).symm) (swapAt_swapAt_crossAt false i x.1.1)

theorem crossPerm_comm (u : FT) (n : ℕ) {i j : ℕ} (h : i + 2 ≤ j) :
    crossPerm u n i * crossPerm u n j = crossPerm u n j * crossPerm u n i := by
  refine Equiv.ext fun x => ?_
  exact crossHom_crossHom_eq true true j i x (crossHom true j (crossHom true i x))
    (congrArg (Sigma.mk (swapAt j (swapAt i x.1.1))) (Category.assoc _ _ _))
    (crossAt_comm true i j h x.1.1)

theorem crossPerm_braid (u : FT) (n : ℕ) {i : ℕ} (h : i + 2 < n) :
    crossPerm u n i * crossPerm u n (i + 1) * crossPerm u n i =
      crossPerm u n (i + 1) * crossPerm u n i * crossPerm u n (i + 1) := by
  refine Equiv.ext fun x => ?_
  refine WordHom.ext_of_eq ?_
  have h' := congrArg (fun z : Σ w : List Bool, (of x.1.1 ⟶ of w) =>
    (⟨z.1, x.2 ≫ z.2⟩ : Σ w : List Bool, (u ⟶ of w))) (crossAt_braid i x.1.1 (x.1.2.symm ▸ h))
  refine Eq.trans ?_ (h'.trans ?_)
  · exact congrArg (Sigma.mk (swapAt i (swapAt (i + 1) (swapAt i x.1.1))))
      ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
  · exact congrArg (Sigma.mk (swapAt (i + 1) (swapAt i (swapAt (i + 1) x.1.1))))
      ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

/-- The action of the braid group on `n` strands on the morphisms from `u` to the words of `n`
letters: the generator `σ i` follows a morphism by the crossing of the strands in the places `i`
and `i + 1` in which the strand from the bottom left passes in front, and in a product of braids
the right factor acts first. -/
noncomputable def braidAction (u : FT) (n : ℕ) : Braid.BraidGroup n →* Equiv.Perm (WordHom u n) :=
  Braid.BraidGroup.lift (fun i => crossPerm u n i.val)
    (fun _ _ h => crossPerm_comm u n h)
    (fun i j h => by
      have hj := j.2
      rw [← h]
      exact crossPerm_braid u n (by omega))

/-- The exchange of the numbers `i` and `i + 1`. -/
def swapNat (i j : ℕ) : ℕ :=
  if j = i then i + 1 else if j = i + 1 then i else j

theorem getElem?_swapAt : ∀ (i : ℕ) (v : List Bool) (_ : i + 1 < v.length) (j : ℕ),
    (swapAt i v)[j]? = v[swapNat i j]?
  | 0, a :: b :: v, _, 0 => rfl
  | 0, a :: b :: v, _, 1 => rfl
  | 0, a :: b :: v, _, j + 2 => rfl
  | i + 1, a :: v, _, 0 => rfl
  | i + 1, a :: v, h, j + 1 => by
    have h1 := getElem?_swapAt i v (by simp only [List.length_cons] at h; omega) j
    have h2 : swapNat (i + 1) (j + 1) = swapNat i j + 1 := by
      unfold swapNat
      split_ifs <;> omega
    rw [h2]
    exact h1

theorem getElem?_braidAction (β : Braid.BraidGroup n) (x : WordHom u n) (j : Fin n) :
    (braidAction u n β x).1.1[j.val]? = x.1.1[((Braid.BraidGroup.toPerm n β)⁻¹ j).val]? := by
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction generalizing x j with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hi := i.2
    have h1 : braidAction u n (Braid.BraidGroup.σ i) x = crossHom true i.val x := by
      unfold braidAction
      rw [Braid.BraidGroup.lift_σ]
      rfl
    have h2 : (Braid.BraidGroup.toPerm n (Braid.BraidGroup.σ i))⁻¹ =
        Braid.BraidGroup.adjSwap n i := by
      unfold Braid.BraidGroup.toPerm
      rw [Braid.BraidGroup.lift_σ]
      unfold Braid.BraidGroup.adjSwap
      exact Equiv.swap_inv _ _
    rw [h1, h2]
    refine (getElem?_swapAt i.val x.1.1 (by rw [x.1.2]; omega) j.val).trans ?_
    congr 1
    unfold swapNat Braid.BraidGroup.adjSwap
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4 h5 h6 h7 h8 <;> simp_all [Fin.ext_iff]
  | one => simp
  | mul a b _ _ iha ihb =>
    rw [map_mul, Equiv.Perm.mul_apply, iha, ihb, map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
  | inv a _ iha =>
    have h1 := iha ((braidAction u n a)⁻¹ x) (Braid.BraidGroup.toPerm n a j)
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1
    rw [map_inv, map_inv, inv_inv]
    exact h1.symm

/-- A pure braid does not change the word: it acts on the morphisms to each word of `n`
letters. -/
theorem fst_braidAction (β : ↥(Braid.PureBraidGroup n)) (x : WordHom u n) :
    (braidAction u n β.1 x).1 = x.1 := by
  refine Subtype.ext (List.ext_getElem? fun j => ?_)
  by_cases hj : j < n
  · have h := getElem?_braidAction β.1 x ⟨j, hj⟩
    have h1 : Braid.BraidGroup.toPerm n β.1 = 1 := β.2
    rw [h1] at h
    exact h
  · rw [List.getElem?_eq_none (by rw [(braidAction u n β.1 x).1.2]; omega),
      List.getElem?_eq_none (by rw [x.1.2]; omega)]

/-- The pure braid `β` on `n` strands, drawn on the word `v` of `n` letters: the class of the
braid whose strands are directed as the letters of `v` say. Each generator `σ i` of a word for
`β` is the crossing of the strands in the places `i` and `i + 1` in which the strand from the
bottom left passes in front, its inverse the crossing in which it passes behind, and the first
letter of the word is on top. -/
noncomputable def colouredBraid (v : List Bool) {n : ℕ} (h : v.length = n)
    (β : ↥(Braid.PureBraidGroup n)) : of v ⟶ of v :=
  (braidAction (of v) n β.1 ⟨⟨v, h⟩, 𝟙 (of v)⟩).2 ≫
    eqToHom (congrArg (fun w : {v : List Bool // v.length = n} => of w.1)
      (fst_braidAction β ⟨⟨v, h⟩, 𝟙 (of v)⟩))

/-- A morphism into a word of `n` letters, with another morphism put before it. -/
noncomputable def WordHom.precomp {u' u : FT} {n : ℕ} (f : u' ⟶ u) (x : WordHom u n) :
    WordHom u' n :=
  ⟨x.1, f ≫ x.2⟩

theorem braidAction_σ (u : FT) (i : Fin (n - 1)) (x : WordHom u n) :
    braidAction u n (Braid.BraidGroup.σ i) x = crossHom true i.val x := by
  unfold braidAction
  rw [Braid.BraidGroup.lift_σ]
  rfl

/-- The action of a braid commutes with putting a morphism before. -/
theorem braidAction_precomp {u' u : FT} (f : u' ⟶ u) (β : Braid.BraidGroup n) (x : WordHom u n) :
    braidAction u' n β (WordHom.precomp f x) = WordHom.precomp f (braidAction u n β x) := by
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction generalizing x with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [braidAction_σ, braidAction_σ]
    exact WordHom.ext_of_eq (congrArg (Sigma.mk (swapAt i.val x.1.1)) (Category.assoc _ _ _))
  | one => simp
  | mul a b _ _ iha ihb =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihb, iha]
  | inv a _ iha =>
    apply (braidAction u' n a).injective
    rw [iha, map_inv, map_inv]
    simp

/-- A pure braid drawn on a word is the second component of its action on the identity of the
word. -/
theorem braidAction_id (v : List Bool) (h : v.length = n) (β : ↥(Braid.PureBraidGroup n)) :
    braidAction (of v) n β.1 ⟨⟨v, h⟩, 𝟙 (of v)⟩ = ⟨⟨v, h⟩, colouredBraid v h β⟩ := by
  have key : ∀ (y : WordHom (of v) n) (e : y.1 = ⟨v, h⟩),
      y = ⟨⟨v, h⟩,
        y.2 ≫ eqToHom (congrArg (fun w : {v : List Bool // v.length = n} => of w.1) e)⟩ := by
    rintro ⟨⟨w, hw⟩, f⟩ e
    obtain rfl : w = v := congrArg Subtype.val e
    simp
  exact key _ (fst_braidAction β ⟨⟨v, h⟩, 𝟙 (of v)⟩)

/-- A pure braid acts on a morphism into a word by the braid drawn on the word, put after
it. -/
theorem braidAction_pure (v : List Bool) (h : v.length = n) (β : ↥(Braid.PureBraidGroup n))
    (f : u ⟶ of v) :
    braidAction u n β.1 ⟨⟨v, h⟩, f⟩ = ⟨⟨v, h⟩, f ≫ colouredBraid v h β⟩ := by
  have h1 := braidAction_precomp f β.1 ⟨⟨v, h⟩, 𝟙 (of v)⟩
  rw [braidAction_id] at h1
  refine Eq.trans (congrArg (braidAction u n β.1) ?_) h1
  exact congrArg (Sigma.mk (⟨v, h⟩ : {v : List Bool // v.length = n})) (Category.comp_id f).symm

/-- The pure braid `β` drawn on the word `v` is `g` when the action of `β` sends the identity of
`v` to `g`. -/
theorem colouredBraid_eq (v : List Bool) (h : v.length = n) (β : ↥(Braid.PureBraidGroup n))
    {g : of v ⟶ of v} (hg : braidAction (of v) n β.1 ⟨⟨v, h⟩, 𝟙 (of v)⟩ = ⟨⟨v, h⟩, g⟩) :
    colouredBraid v h β = g := by
  rw [braidAction_id] at hg
  exact eq_of_heq (Sigma.mk.inj_iff.1 hg).2

/-- The trivial braid drawn on a word is the identity of the word. -/
theorem colouredBraid_one (v : List Bool) (h : v.length = n) :
    colouredBraid v h 1 = 𝟙 (of v) :=
  colouredBraid_eq v h 1 (by simp)

/-- A product of pure braids drawn on a word: the left factor is on top. -/
theorem colouredBraid_mul (v : List Bool) (h : v.length = n) (β γ : ↥(Braid.PureBraidGroup n)) :
    colouredBraid v h (β * γ) = colouredBraid v h γ ≫ colouredBraid v h β :=
  colouredBraid_eq v h (β * γ) (by
    rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, braidAction_id, braidAction_pure])

/-- The square of a generator acts by two crossings of the same two places. -/
theorem braidAction_σ_sq (u : FT) (i : Fin (n - 1)) (x : WordHom u n) :
    braidAction u n (Braid.BraidGroup.σ i ^ 2) x = crossHom true i.val (crossHom true i.val x) := by
  rw [pow_two, map_mul, Equiv.Perm.mul_apply, braidAction_σ, braidAction_σ]

/-- The square of the first generator, drawn on a word of at least two letters, is the double
braiding of the strands on its first two letters beside the strands on the others. -/
theorem colouredBraid_σ_zero_sq (a b : Bool) (w : List Bool) {n : ℕ}
    (h : (a :: b :: w).length = n) (i : Fin (n - 1)) (hi : i.val = 0)
    (hmem : Braid.BraidGroup.σ i ^ 2 ∈ Braid.PureBraidGroup n) :
    colouredBraid (a :: b :: w) h ⟨Braid.BraidGroup.σ i ^ 2, hmem⟩ =
      (((β_ (of [a]) (of [b])).hom ≫ (β_ (of [b]) (of [a])).hom) ▷ of w :
        of (a :: b :: w) ⟶ of (a :: b :: w)) := by
  refine colouredBraid_eq _ h _ ?_
  rw [braidAction_σ_sq, hi]
  refine WordHom.ext_of_eq (congrArg (Sigma.mk (a :: b :: w)) ?_)
  show (𝟙 (of (a :: b :: w)) ≫ ((β_ (of [a]) (of [b])).hom ▷ of w :
      of (a :: b :: w) ⟶ of (b :: a :: w))) ≫ ((β_ (of [b]) (of [a])).hom ▷ of w :
      of (b :: a :: w) ⟶ of (a :: b :: w)) = _
  rw [Category.id_comp]
  exact (comp_whiskerRight _ _ _).symm

/-- The square of the second generator, drawn on a word of at least three letters, is the double
braiding of the strands on its second and third letters beside the strands on the others. -/
theorem colouredBraid_σ_one_sq (a b c : Bool) (w : List Bool) {n : ℕ}
    (h : (a :: b :: c :: w).length = n) (i : Fin (n - 1)) (hi : i.val = 1)
    (hmem : Braid.BraidGroup.σ i ^ 2 ∈ Braid.PureBraidGroup n) :
    colouredBraid (a :: b :: c :: w) h ⟨Braid.BraidGroup.σ i ^ 2, hmem⟩ =
      (of [a] ◁ (((β_ (of [b]) (of [c])).hom ≫ (β_ (of [c]) (of [b])).hom) ▷ of w) :
        of (a :: b :: c :: w) ⟶ of (a :: b :: c :: w)) := by
  refine colouredBraid_eq _ h _ ?_
  rw [braidAction_σ_sq, hi]
  refine WordHom.ext_of_eq (congrArg (Sigma.mk (a :: b :: c :: w)) ?_)
  show (𝟙 (of (a :: b :: c :: w)) ≫ (of [a] ◁ ((β_ (of [b]) (of [c])).hom ▷ of w) :
      of (a :: b :: c :: w) ⟶ of (a :: c :: b :: w))) ≫
      (of [a] ◁ ((β_ (of [c]) (of [b])).hom ▷ of w) :
        of (a :: c :: b :: w) ⟶ of (a :: b :: c :: w)) = _
  rw [Category.id_comp]
  refine (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans ?_
  exact congrArg (fun f => (of [a] ◁ f : of (a :: b :: c :: w) ⟶ of (a :: b :: c :: w)))
    (comp_whiskerRight _ _ _).symm

end FT

end TangleB
