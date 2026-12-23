/-
The central objects of the twisted pointed category of a semidirect product of two cyclic groups.
-/
import Canon.Lemmas.TensorCat.MignardSchauenburg.Sector
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement

/-!
# Central objects for a semidirect product of two cyclic groups

A `Frame G p q` identifies `G` with the semidirect product of `ZMod q` by `ZMod p`, the
generator of `ZMod p` acting by multiplication with a unit `n ≠ 1` with `n ^ p = 1`. For it we
define two families of sector data, for the homomorphism `Frame.proj` to the cyclic quotient.

* `Frame.pSector k m`: the degrees are the elements `(i, k)`, with `i = 0` if `k = 0`; the
  representation is the conjugation permutation times the character `t ↦ exp (2πi m t / p)`.
* `Frame.jSector x y`: the degrees are the `(n ^ i x, 0)`, permuted cyclically, and an element
  `(z, 0)` acts at `i` by `exp (2πi n ^ (-i) y z / q)`.

For prime `p` and `q` their objects are simple (`Frame.simple_pObj`, `Frame.simple_jObj`) and
pairwise non-isomorphic, up to the orbits of `(x, y)` under `(n, n⁻¹)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace MignardSchauenburg

open groupCohomology DrinfeldCenter VecG

/-- An identification of `G` with a semidirect product of two cyclic groups. -/
structure Frame (G : Type) [Group G] (p q : ℕ) where
  /-- The unit by which the generator of the quotient acts. -/
  n : (ZMod q)ˣ
  /-- The two coordinates. -/
  coord : G ≃ ZMod q × ZMod p
  /-- The multiplication in coordinates. -/
  coord_mul : ∀ g h, coord (g * h) =
    ((coord g).1 + ((n ^ (coord g).2.val : (ZMod q)ˣ) : ZMod q) * (coord h).1,
      (coord g).2 + (coord h).2)
  /-- The order of the unit divides `p`. -/
  pow_eq_one : n ^ p = 1
  /-- The action is not trivial. -/
  ne_one : n ≠ 1

namespace Frame

variable {G : Type} [Group G] {p q : ℕ} [NeZero p] [NeZero q] (F : Frame G p q)

/-- The action of `ZMod p` on `ZMod q` by the powers of `n`. -/
def act : AddChar (ZMod p) (ZMod q)ˣ :=
  AddChar.zmodChar p F.pow_eq_one

omit [NeZero q] in
/-- The action by `t` is the power `n ^ t`. -/
theorem act_apply (t : ZMod p) : F.act t = F.n ^ t.val := rfl

omit [NeZero q] in
/-- The action is additive, on the values in `ZMod q`. -/
theorem act_add (s t : ZMod p) :
    (F.act (s + t) : ZMod q) = (F.act s : ZMod q) * (F.act t : ZMod q) := by
  rw [AddChar.map_add_eq_mul, Units.val_mul]

omit [NeZero q] in
/-- The action by `0` is trivial. -/
@[simp] theorem act_zero : (F.act 0 : ZMod q) = 1 := by
  rw [AddChar.map_zero_eq_one, Units.val_one]

omit [NeZero q] in
/-- The action by `-t` undoes the action by `t`. -/
@[simp] theorem act_neg_mul (t : ZMod p) : (F.act (-t) : ZMod q) * (F.act t : ZMod q) = 1 := by
  rw [← act_add, neg_add_cancel, act_zero]

omit [NeZero q] in
/-- The action is injective for a prime `p`. -/
theorem act_injective [Fact p.Prime] : Function.Injective F.act := by
  intro s t h
  have ho : orderOf F.n = p := orderOf_eq_prime F.pow_eq_one F.ne_one
  rw [act_apply, act_apply, pow_inj_mod, ho, Nat.mod_eq_of_lt (ZMod.val_lt s),
    Nat.mod_eq_of_lt (ZMod.val_lt t)] at h
  exact ZMod.val_injective p h

omit [NeZero q] in
/-- A non-zero element acts non-trivially, in the field `ZMod q`. -/
theorem act_ne_one [Fact p.Prime] {t : ZMod p} (h : t ≠ 0) : (F.act t : ZMod q) ≠ 1 :=
  fun e => h (F.act_injective (Units.ext (e.trans F.act_zero.symm)))

omit [NeZero q] in
/-- The product in coordinates, with the action. -/
theorem coord_mul' (g h : G) : F.coord (g * h) =
    ((F.coord g).1 + (F.act (F.coord g).2 : ZMod q) * (F.coord h).1,
      (F.coord g).2 + (F.coord h).2) :=
  F.coord_mul g h

omit [NeZero q] in
/-- The coordinates of the identity. -/
theorem coord_one : F.coord 1 = (0, 0) := by
  have h := F.coord_mul' 1 1
  rw [one_mul] at h
  have h2 : (F.coord 1).2 = 0 := by simpa using congrArg Prod.snd h
  refine Prod.ext ?_ h2
  simpa [h2] using congrArg Prod.fst h

/-- The element with given coordinates. -/
def elem (z : ZMod q) (t : ZMod p) : G :=
  F.coord.symm (z, t)

omit [NeZero p] [NeZero q] in
/-- The coordinates of the element with given coordinates. -/
@[simp] theorem coord_elem (z : ZMod q) (t : ZMod p) : F.coord (F.elem z t) = (z, t) :=
  F.coord.apply_symm_apply _

/-- The projection to the cyclic quotient. -/
def proj : G →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (F.coord g).2
  map_one' := by rw [coord_one]; rfl
  map_mul' g h := by rw [coord_mul']; rfl

omit [NeZero q] in
/-- The projection is the second coordinate. -/
@[simp] theorem toAdd_proj (g : G) : (F.proj g).toAdd = (F.coord g).2 := rfl

/-- The basis of a sector datum of the first family. -/
abbrev PIdx (_F : Frame G p q) (k : ZMod p) : Type :=
  {i : ZMod q // k = 0 → i = 0}

/-- Conjugation on the degrees `(i, k)`: the `j` with `(i, k) g = g (j, k)`. -/
def pMove (k : ZMod p) (g : G) (i : F.PIdx k) : F.PIdx k :=
  ⟨(F.act (-(F.coord g).2) : ZMod q) * (i.1 + ((F.act k : ZMod q) - 1) * (F.coord g).1),
    fun hk => by subst hk; simp [i.2 rfl]⟩

omit [NeZero q] in
/-- Conjugation by a product. -/
theorem pMove_mul (k : ZMod p) (g h : G) (i : F.PIdx k) :
    F.pMove k (g * h) i = F.pMove k h (F.pMove k g i) := by
  refine Subtype.ext ?_
  simp only [pMove, coord_mul', neg_add, act_add]
  linear_combination ((F.act k : ZMod q) - 1) * (F.act (-(F.coord h).2) : ZMod q) *
    (F.coord h).1 * F.act_neg_mul (F.coord g).2

omit [NeZero q] in
/-- Conjugation by the identity. -/
theorem pMove_one (k : ZMod p) (i : F.PIdx k) : F.pMove k 1 i = i := by
  refine Subtype.ext ?_
  simp [pMove, coord_one]

/-- The representation of a sector datum of the first family. -/
def pRep (k m : ZMod p) : G →* Matrix (F.PIdx k) (F.PIdx k) ℂ where
  toFun g := Matrix.of fun i j =>
    if F.pMove k g i = j then (rootChar p (m * (F.coord g).2) : ℂ) else 0
  map_one' := Matrix.ext fun i j => by
    simp [pMove_one, coord_one, Matrix.one_apply]
  map_mul' g h := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (F.pMove k g i) fun x hx =>
      mul_eq_zero_of_left (if_neg (Ne.symm hx)) _]
    simp only [Matrix.of_apply, if_true, mul_ite, mul_zero, pMove_mul, coord_mul', mul_add,
      AddChar.map_add_eq_mul, Units.val_mul]

/-- The sector datum of the first family. -/
@[reducible] def pSector (k m : ZMod p) : Sector F.proj where
  k := k
  ι := F.PIdx k
  deg i := F.elem i.1 k
  map_deg i := by simp
  N := F.pRep k m
  N_deg g i j h := by
    refine if_neg fun e => h (F.coord.injective ?_)
    rw [coord_mul', coord_mul', coord_elem, coord_elem, ← e]
    simp only [pMove, Prod.mk.injEq]
    refine ⟨?_, add_comm _ _⟩
    linear_combination -((i.1 + ((F.act k : ZMod q) - 1) * (F.coord g).1) *
      F.act_neg_mul (F.coord g).2)

/-- The entries of the representation of the first family. -/
theorem pSector_N_apply (k m : ZMod p) (g : G) (i j : F.PIdx k) :
    (F.pSector k m).N g i j =
      if F.pMove k g i = j then (rootChar p (m * (F.coord g).2) : ℂ) else 0 := rfl

/-- The representation of a sector datum of the second family. -/
def jRep (y : ZMod q) : G →* Matrix (ZMod p) (ZMod p) ℂ where
  toFun g := Matrix.of fun i j => if i - (F.coord g).2 = j then
    (rootChar q ((F.act (-i) : ZMod q) * y * (F.coord g).1) : ℂ) else 0
  map_one' := Matrix.ext fun i j => by simp [coord_one, Matrix.one_apply]
  map_mul' g h := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (i - (F.coord g).2) fun x hx =>
      mul_eq_zero_of_left (if_neg (Ne.symm hx)) _]
    simp only [Matrix.of_apply, if_true, mul_ite, mul_zero, coord_mul', sub_sub,
      ← Units.val_mul, ← AddChar.map_add_eq_mul]
    refine if_congr Iff.rfl (congrArg (fun t => ((rootChar q t : ℂˣ) : ℂ)) ?_) rfl
    rw [neg_sub, sub_eq_add_neg, act_add]
    ring

/-- The sector datum of the second family. -/
@[reducible] def jSector (x y : ZMod q) : Sector F.proj where
  k := 0
  ι := ZMod p
  deg i := F.elem ((F.act i : ZMod q) * x) 0
  map_deg i := by simp
  N := F.jRep y
  N_deg g _ _ h := by
    refine if_neg fun e => h (F.coord.injective ?_)
    rw [coord_mul', coord_mul', coord_elem, coord_elem, ← e]
    simp only [act_zero, Prod.mk.injEq, zero_add, add_zero, and_true, one_mul]
    rw [← mul_assoc, ← act_add, add_sub_cancel, add_comm]

/-- The entries of the representation of the second family. -/
theorem jSector_N_apply (x y : ZMod q) (g : G) (i j : ZMod p) :
    (F.jSector x y).N g i j = if i - (F.coord g).2 = j then
      (rootChar q ((F.act (-i) : ZMod q) * y * (F.coord g).1) : ℂ) else 0 := rfl

/-- The central object of the first family. -/
abbrev pObj (u : ℕ) (k m : ZMod p) : DrinfeldCenter (VecG ℂ (inflCocycle F.proj u)) :=
  (F.pSector k m).obj u

/-- The central object of the second family. -/
abbrev jObj (u : ℕ) (x y : ZMod q) : DrinfeldCenter (VecG ℂ (inflCocycle F.proj u)) :=
  (F.jSector x y).obj u

instance nonempty_pSector (k m : ZMod p) : Nonempty (F.pSector k m).ι :=
  ⟨⟨0, fun _ => rfl⟩⟩

instance nonempty_jSector (x y : ZMod q) : Nonempty (F.jSector x y).ι :=
  ⟨(0 : ZMod p)⟩

/-- The basis of the first family in the sector `0` has one vector. -/
instance subsingleton_pIdx_zero : Subsingleton (F.PIdx 0) :=
  ⟨fun i j => Subtype.ext ((i.2 rfl).trans (j.2 rfl).symm)⟩

omit [NeZero p] in
/-- An object of the first family in the sector `0` has one basis vector. -/
theorem card_pIdx_zero : Fintype.card (F.PIdx 0) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨⟨0, fun _ => rfl⟩, fun _ => Subsingleton.elim _ _⟩

omit [NeZero p] in
/-- An object of the first family outside the sector `0` has `q` basis vectors. -/
theorem card_pIdx {k : ZMod p} (hk : k ≠ 0) : Fintype.card (F.PIdx k) = q := by
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun i => fun h => absurd h hk), ZMod.card]

section Prime

variable [hp : Fact p.Prime] [hq : Fact q.Prime]

omit hp hq in
/-- An entry of an intertwiner of the first family lies on the diagonal of one sector. -/
theorem pSector_entry {k m k' m' : ZMod p}
    {A : Matrix (F.pSector k m).ι (F.pSector k' m').ι ℂ}
    (hA : Sector.IsIntertwiner (F.pSector k m) (F.pSector k' m') A) {i : F.PIdx k}
    {j : F.PIdx k'} (h : A i j ≠ 0) : i.1 = j.1 ∧ k = k' :=
  Prod.mk.injEq _ _ _ _ ▸ F.coord.symm.injective (not_imp_comm.1 (hA.1 i j) h)

omit [NeZero q] in
/-- Every element of the basis is moved to every other. -/
theorem exists_pMove_eq (k : ZMod p) (i j : F.PIdx k) :
    ∃ g, (F.coord g).2 = 0 ∧ F.pMove k g i = j := by
  by_cases hk : k = 0
  · refine ⟨1, by rw [coord_one], (F.pMove_one k i).trans ?_⟩
    exact Subtype.ext ((i.2 hk).trans (j.2 hk).symm)
  · refine ⟨F.elem ((j.1 - i.1) / ((F.act k : ZMod q) - 1)) 0, by simp, Subtype.ext ?_⟩
    have : ((F.act k : ZMod q) - 1) ≠ 0 := sub_ne_zero.2 (F.act_ne_one hk)
    simp [pMove, mul_div_cancel₀ _ this]

/-- The objects of the first family are simple. -/
theorem simple_pObj [Finite G] (u : ℕ) (k m : ZMod p) : Simple (F.pObj u k m) := by
  refine Sector.simple_obj_of_forall_scalar (fun A hA => ?_) u
  refine Sector.exists_eq_smul_one_of_transitive hA (fun i j hij => ?_) fun i j => ?_
  · by_contra h
    exact hij (Subtype.ext (F.pSector_entry hA h).1)
  · obtain ⟨g, -, hg⟩ := F.exists_pMove_eq k i j
    exact ⟨g, by rw [pSector_N_apply, if_pos hg]; exact Units.ne_zero _⟩

omit [NeZero q] in
/-- An element of second coordinate `1` fixes a given basis vector of the first family. -/
theorem exists_pMove_fixed (k : ZMod p) (i : F.PIdx k) :
    ∃ g, (F.coord g).2 = 1 ∧ F.pMove k g i = i := by
  have hneg : (F.act (-1 : ZMod p) : ZMod q) * (F.act 1 : ZMod q) = 1 := F.act_neg_mul 1
  by_cases hk : k = 0
  · exact ⟨F.elem 0 1, by simp, Subtype.ext (by simp [pMove, i.2 hk])⟩
  · have hne : ((F.act k : ZMod q) - 1) ≠ 0 := sub_ne_zero.2 (F.act_ne_one hk)
    refine ⟨F.elem ((F.act 1 * i.1 - i.1) / ((F.act k : ZMod q) - 1)) 1, by simp,
      Subtype.ext ?_⟩
    simp only [pMove, coord_elem, mul_div_cancel₀ _ hne]
    linear_combination i.1 * hneg

/-- An intertwiner between different objects of the first family vanishes. -/
theorem pSector_intertwiner_eq_zero {k m k' m' : ZMod p} (hne : (k, m) ≠ (k', m'))
    {A : Matrix (F.pSector k m).ι (F.pSector k' m').ι ℂ}
    (hA : Sector.IsIntertwiner (F.pSector k m) (F.pSector k' m') A) : A = 0 := by
  refine Matrix.ext fun i j => by_contra fun h => ?_
  have h : A i j ≠ 0 := h
  obtain ⟨hij, rfl⟩ := F.pSector_entry hA h
  obtain rfl : i = j := Subtype.ext hij
  obtain ⟨g, hg, hfix⟩ := F.exists_pMove_fixed k i
  have h1 := congrFun (congrFun (hA.2 g) i) i
  simp only [Matrix.mul_apply] at h1
  rw [Fintype.sum_eq_single i (fun x hx => mul_eq_zero_of_left (by_contra fun h' =>
      hx (Subtype.ext (F.pSector_entry hA h').1.symm)) _),
    Fintype.sum_eq_single i (fun x hx => mul_eq_zero_of_right _ (by_contra fun h' =>
      hx (Subtype.ext (F.pSector_entry hA h').1))), pSector_N_apply, pSector_N_apply,
    if_pos hfix, if_pos hfix, hg, mul_comm] at h1
  refine hne (Prod.ext rfl ?_)
  have := rootChar_injective (Units.ext (mul_right_cancel₀ h h1))
  simpa using this.symm

/-- An entry of an intertwiner of the second family joins basis vectors with the same pair. -/
theorem jSector_entry {x y x' y' : ZMod q}
    {A : Matrix (F.jSector x y).ι (F.jSector x' y').ι ℂ}
    (hA : Sector.IsIntertwiner (F.jSector x y) (F.jSector x' y') A) {i j : ZMod p}
    (h : A i j ≠ 0) : (F.act i : ZMod q) * x = (F.act j : ZMod q) * x' ∧
      (F.act (-i) : ZMod q) * y = (F.act (-j) : ZMod q) * y' := by
  refine ⟨congrArg Prod.fst (F.coord.symm.injective (not_imp_comm.1 (hA.1 i j) h)), ?_⟩
  have h1 := congrFun (congrFun (hA.2 (F.elem 1 0)) i) j
  simp only [Matrix.mul_apply] at h1
  rw [Fintype.sum_eq_single j (fun z hz => mul_eq_zero_of_right _ (if_neg (by simpa using hz))),
    Fintype.sum_eq_single i (fun z hz => mul_eq_zero_of_left (if_neg (by
      simpa using (Ne.symm hz))) _), jSector_N_apply, jSector_N_apply] at h1
  simp only [coord_elem, sub_zero, if_true, mul_one] at h1
  rw [mul_comm] at h1
  exact (rootChar_injective (Units.ext (mul_right_cancel₀ h h1))).symm

/-- The objects of the second family are simple away from `(0, 0)`. -/
theorem simple_jObj [Finite G] (u : ℕ) {x y : ZMod q} (hxy : (x, y) ≠ 0) :
    Simple (F.jObj u x y) := by
  refine Sector.simple_obj_of_forall_scalar (fun A hA => ?_) u
  refine Sector.exists_eq_smul_one_of_transitive hA (fun i j hij => ?_) fun i j => ?_
  · by_contra h
    obtain ⟨h1, h2⟩ := F.jSector_entry hA h
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => hxy (by rw [hx, hy]; rfl)
      exact hij (neg_injective (F.act_injective (Units.ext (mul_right_cancel₀ hy h2))))
    · exact hij (F.act_injective (Units.ext (mul_right_cancel₀ hx h1)))
  · refine ⟨F.elem 0 (i - j : ZMod p), ?_⟩
    rw [jSector_N_apply, if_pos (by simp)]
    exact Units.ne_zero _

/-- An intertwiner between objects of the second family of different orbits vanishes. -/
theorem jSector_intertwiner_eq_zero {x y x' y' : ZMod q}
    (hne : ∀ t, x' = (F.act t : ZMod q) * x → y' = (F.act (-t) : ZMod q) * y → False)
    {A : Matrix (F.jSector x y).ι (F.jSector x' y').ι ℂ}
    (hA : Sector.IsIntertwiner (F.jSector x y) (F.jSector x' y') A) : A = 0 := by
  refine Matrix.ext fun (i : ZMod p) (j : ZMod p) => by_contra fun h => ?_
  obtain ⟨h1, h2⟩ := F.jSector_entry hA h
  refine hne (i - j) ?_ ?_
  · rw [sub_eq_add_neg, add_comm, act_add, mul_assoc, h1, ← mul_assoc, act_neg_mul, one_mul]
  · rw [neg_sub, sub_eq_add_neg, act_add, mul_assoc, h2, ← mul_assoc, mul_comm (F.act j : ZMod q),
      act_neg_mul, one_mul]

/-- An intertwiner from the first family to the second vanishes away from `(0, 0)`. -/
theorem pSector_jSector_intertwiner_eq_zero {k m : ZMod p} {x y : ZMod q} (hxy : (x, y) ≠ 0)
    {A : Matrix (F.pSector k m).ι (F.jSector x y).ι ℂ}
    (hA : Sector.IsIntertwiner (F.pSector k m) (F.jSector x y) A) : A = 0 := by
  refine Matrix.ext fun (i : F.PIdx k) (j : ZMod p) => by_contra fun h => ?_
  obtain ⟨h1, h2⟩ : i.1 = (F.act j : ZMod q) * x ∧ k = 0 :=
    Prod.mk.injEq _ _ _ _ ▸ F.coord.symm.injective (not_imp_comm.1 (hA.1 i j) h)
  subst h2
  rw [i.2 rfl, eq_comm, mul_eq_zero_iff_left (Units.ne_zero _)] at h1
  have hy : y ≠ 0 := fun hy => hxy (by rw [h1, hy]; rfl)
  have h3 := congrFun (congrFun (hA.2 (F.elem 1 0)) i) j
  simp only [Matrix.mul_apply] at h3
  rw [Fintype.sum_eq_single j (fun z hz => mul_eq_zero_of_right _ (if_neg (by simpa using hz))),
    Fintype.sum_eq_single i (fun z hz => absurd (Subsingleton.elim z i) hz), jSector_N_apply,
    pSector_N_apply, if_pos (Subsingleton.elim (F.pMove 0 (F.elem 1 0) i) i)] at h3
  simp only [coord_elem, sub_zero, if_true, mul_one, mul_zero] at h3
  rw [mul_comm] at h3
  have := rootChar_injective (Units.ext ((mul_right_cancel₀ h h3).trans (by simp)) :
    rootChar q ((F.act (-j) : ZMod q) * y) = rootChar q 0)
  exact hy ((mul_eq_zero_iff_left (Units.ne_zero _)).1 this)

end Prime

end Frame

end MignardSchauenburg

end TensorCat
