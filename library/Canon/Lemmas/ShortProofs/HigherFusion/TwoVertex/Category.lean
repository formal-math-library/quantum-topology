import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Atom
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Pi

/-!
# The categories of words of the two-vertex model

An object between the vertices `i` and `j` is a number of bits, at least one at an end with the
vertex `1`.  A 1-morphism is a typed word that keeps the first bit when `i = 1` and moves the last
by the flux when `j = 1`.  A 2-morphism is a matrix at each state between the bases of two words
that keeps the end, the flux and the parity and commutes with the signed flips.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.Obj k i j`: the objects.
* `ShortProofs.HigherFusion.TwoVertex.Arrow`: the 1-morphisms.
* `ShortProofs.HigherFusion.TwoVertex.Mat`: the 2-morphisms, a linear category.
-/

universe u

open CategoryTheory

namespace ShortProofs.HigherFusion.TwoVertex

variable (k : Type u) [Field k]

/-- The scalar of a sign. -/
def unitSign (c : ZMod 2) : k := if c = 0 then 1 else -1

theorem unitSign_zero : unitSign k 0 = 1 := if_pos rfl

theorem unitSign_add : ∀ c d : ZMod 2, unitSign k (c + d) = unitSign k c * unitSign k d := by
  intro c d
  have h : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  rcases h c with rfl | rfl <;> rcases h d with rfl | rfl <;>
    simp [unitSign, show (1 : ZMod 2) + 1 = 0 from rfl]

theorem unitSign_mul_self (c : ZMod 2) : unitSign k c * unitSign k c = 1 := by
  rw [← unitSign_add, CharTwo.add_self_eq_zero, unitSign_zero]

/-- An object between the vertices `i` and `j`: a number of bits. -/
@[ext]
structure Obj (k : Type u) (i j : Fin 2) : Type u where
  /-- The number of bits. -/
  bits : ℕ
  left_le : i.val ≤ bits
  right_le : j.val ≤ bits

variable {k} {i j : Fin 2}

/-- A word respects the vertices `i` and `j`: it keeps the first `i` bits and moves the last `j`
bits by the flux. -/
def Respects (i j : Fin 2) (n : ℕ) (w : List Atom) (m : ℕ) : Prop :=
  ∀ z ∈ states n, ∀ a ∈ basis w z,
    (endState w z a).take i.val = z.take i.val ∧
      (endState w z a).drop (m - j.val) = shift (flux w a) (z.drop (n - j.val))

/-- A 1-morphism: a typed word that respects the vertices. -/
@[ext]
structure Arrow (x y : Obj k i j) : Type u where
  /-- The atoms. -/
  word : List Atom
  typed : IsTyped x.bits word y.bits
  respects : Respects i j x.bits word y.bits

/-- A line of `v` and one of `w` may have an entry. -/
def Compatible (v w : List Atom) (n : ℕ) (z : State) (a b : List ℕ) : Prop :=
  z ∈ states n ∧ a ∈ basis v z ∧ b ∈ basis w z ∧ endState v z a = endState w z b ∧
    flux v a = flux w b ∧ parity v a = parity w b

instance (v w : List Atom) (n : ℕ) (z : State) (a b : List ℕ) :
    Decidable (Compatible v w n z a b) := by
  unfold Compatible; infer_instance

variable {x y z : Obj k i j}

/-- A 2-morphism: matrices that keep the ends, fluxes and parities and commute with the signed
flips. -/
@[ext]
structure Mat (V W : Arrow x y) : Type u where
  /-- The entries. -/
  toFun : State → List ℕ → List ℕ → k
  supp : ∀ s a b, toFun s a b ≠ 0 → Compatible V.word W.word x.bits s a b
  equivariant : ∀ s a b, Compatible V.word W.word x.bits s a b →
    toFun (shift 1 s) (flip V.word a) (flip W.word b) =
      unitSign k (sign V.word a + sign W.word b) * toFun s a b

namespace Mat

variable {V W U : Arrow x y}

theorem eq_zero (f : Mat V W) {s : State} {a b : List ℕ}
    (h : ¬ Compatible V.word W.word x.bits s a b) : f.toFun s a b = 0 :=
  not_not.1 fun hne => h (f.supp s a b hne)

theorem compatible_flip {v w : List Atom} {n : ℕ} {s : State} {a b : List ℕ}
    (h : Compatible v w n s a b) : Compatible v w n (shift 1 s) (flip v a) (flip w b) := by
  obtain ⟨hs, ha, hb, he, hf, hp⟩ := h
  refine ⟨?_, flip_mem ha, flip_mem hb, ?_, ?_, ?_⟩
  · rw [mem_states] at *
    simpa using hs
  · rw [endState_flip ha, endState_flip hb, he]
  · rw [flux_flip ha, flux_flip hb, hf]
  · rw [parity_flip ha, parity_flip hb, hp]

/-- The identity matrix. -/
def id (V : Arrow x y) : Mat V V where
  toFun s a b := if s ∈ states x.bits ∧ a ∈ basis V.word s ∧ a = b then 1 else 0
  supp s a b h := by
    obtain ⟨hs, ha, rfl⟩ := of_not_not (fun hn => h (if_neg hn))
    exact ⟨hs, ha, ha, rfl, rfl, rfl⟩
  equivariant s a b h := by
    obtain ⟨hs, ha, hb, -⟩ := h
    by_cases hab : a = b
    · subst hab
      rw [if_pos ⟨mem_states.2 (by rw [length_shift]; exact mem_states.1 hs), flip_mem ha, rfl⟩,
        if_pos ⟨hs, ha, rfl⟩, CharTwo.add_self_eq_zero, unitSign_zero, mul_one]
    · rw [if_neg, if_neg (fun h' => hab h'.2.2), mul_zero]
      rintro ⟨-, -, he⟩
      exact hab ((flip_flip ha).symm.trans ((congrArg (flip V.word) he).trans (flip_flip hb)))

/-- Summing over the basis at the flipped state is summing over the flips. -/
theorem sum_basis_flip {M : Type*} [AddCommMonoid M] {w : List Atom} (s : State)
    (F : List ℕ → M) :
    ∑ b ∈ basis w (shift 1 s), F b = ∑ b ∈ basis w s, F (flip w b) := by
  have hh : ∀ {t : State} {b : List ℕ}, b ∈ basis w (shift 1 t) → flip w b ∈ basis w t := by
    intro t b hb
    simpa [CharTwo.add_self_eq_zero] using flip_mem hb
  exact (Finset.sum_bij' (fun b _ => flip w b) (fun b _ => flip w b)
    (fun b hb => flip_mem hb) (fun b hb => hh hb) (fun b hb => flip_flip hb)
    (fun b hb => flip_flip hb) fun b _ => rfl).symm

/-- The composite: the product of matrices. -/
def comp (f : Mat V W) (g : Mat W U) : Mat V U where
  toFun s a c := ∑ b ∈ basis W.word s, f.toFun s a b * g.toFun s b c
  supp s a c h := by
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hs, ha, -, he, hf, hp⟩ := f.supp s a b (left_ne_zero_of_mul hb)
    obtain ⟨-, -, hc, he', hf', hp'⟩ := g.supp s b c (right_ne_zero_of_mul hb)
    exact ⟨hs, ha, hc, he.trans he', hf.trans hf', hp.trans hp'⟩
  equivariant s a c h := by
    rw [sum_basis_flip, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hab : Compatible V.word W.word x.bits s a b
    · have hbc : Compatible W.word U.word x.bits s b c :=
        ⟨h.1, hb, h.2.2.1, hab.2.2.2.1.symm.trans h.2.2.2.1,
          hab.2.2.2.2.1.symm.trans h.2.2.2.2.1, hab.2.2.2.2.2.symm.trans h.2.2.2.2.2⟩
      have key : unitSign k (sign V.word a + sign U.word c) =
          unitSign k (sign V.word a + sign W.word b) *
            unitSign k (sign W.word b + sign U.word c) := by
        rw [← unitSign_add, add_assoc, ← add_assoc (sign W.word b) (sign W.word b),
          CharTwo.add_self_eq_zero, zero_add]
      rw [f.equivariant s a b hab, g.equivariant s b c hbc, key]
      ring
    · rw [f.eq_zero hab, f.eq_zero, zero_mul, zero_mul, mul_zero]
      intro hn
      apply hab
      have h' := compatible_flip hn
      rwa [shift_shift, CharTwo.add_self_eq_zero, shift_zero, flip_flip h.2.1, flip_flip hb] at h'

end Mat

instance : Category.{u} (Arrow x y) where
  Hom := Mat
  id := Mat.id
  comp := Mat.comp
  id_comp {V W} f := by
    apply Mat.ext
    funext s a b
    change ∑ c ∈ basis V.word s, _ = _
    by_cases h : Compatible V.word W.word x.bits s a b
    · rw [Finset.sum_eq_single a]
      · simp [Mat.id, h.1, h.2.1]
      · intro c _ hc; simp [Mat.id, Ne.symm hc]
      · exact fun hn => absurd h.2.1 hn
    · rw [f.eq_zero h]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : a = c
      · subst hc; simp [f.eq_zero h]
      · simp [Mat.id, hc]
  comp_id {V W} f := by
    apply Mat.ext
    funext s a b
    change ∑ c ∈ basis W.word s, _ = _
    by_cases h : Compatible V.word W.word x.bits s a b
    · rw [Finset.sum_eq_single b]
      · simp [Mat.id, h.1, h.2.2.1]
      · intro c _ hc; simp [Mat.id, hc]
      · exact fun hn => absurd h.2.2.1 hn
    · rw [f.eq_zero h]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c = b
      · subst hc; simp [f.eq_zero h]
      · simp [Mat.id, hc]
  assoc {V W U T} f g h := by
    apply Mat.ext
    funext s a d
    change ∑ c ∈ basis U.word s, (∑ b ∈ basis W.word s, _) * _ =
      ∑ b ∈ basis W.word s, _ * ∑ c ∈ basis U.word s, _
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

variable {V W U : Arrow x y}

theorem toFun_comp (f : V ⟶ W) (g : W ⟶ U) (s : State) (a c : List ℕ) :
    Mat.toFun (f ≫ g) s a c = ∑ b ∈ basis W.word s, Mat.toFun f s a b * Mat.toFun g s b c :=
  rfl

theorem toFun_id (V : Arrow x y) (s : State) (a b : List ℕ) :
    Mat.toFun (𝟙 V) s a b =
      if s ∈ states x.bits ∧ a ∈ basis V.word s ∧ a = b then 1 else 0 :=
  rfl

theorem hom_ext {f g : V ⟶ W} (h : ∀ s a b, Mat.toFun f s a b = Mat.toFun g s a b) : f = g :=
  Mat.ext (funext fun s => funext fun a => funext fun b => h s a b)

/-- The matrix of an equality of 1-morphisms is the identity matrix. -/
theorem toFun_eqToHom (h : V = W) (s : State) (a b : List ℕ) :
    Mat.toFun (eqToHom h) s a b =
      if s ∈ states x.bits ∧ a ∈ basis V.word s ∧ a = b then 1 else 0 := by
  subst h
  rfl

instance : Zero (V ⟶ W) :=
  ⟨⟨fun _ _ _ => 0, fun _ _ _ h => absurd rfl h, fun _ _ _ _ => (mul_zero _).symm⟩⟩

instance : Add (V ⟶ W) :=
  ⟨fun f g => ⟨fun s a b => f.toFun s a b + g.toFun s a b,
    fun s a b h => not_not.1 fun hn => h (by rw [f.eq_zero hn, g.eq_zero hn, add_zero]),
    fun s a b h => by rw [f.equivariant s a b h, g.equivariant s a b h, mul_add]⟩⟩

instance : Neg (V ⟶ W) :=
  ⟨fun f => ⟨fun s a b => -f.toFun s a b,
    fun s a b h => f.supp s a b (neg_ne_zero.1 h),
    fun s a b h => by rw [f.equivariant s a b h, mul_neg]⟩⟩

instance : Sub (V ⟶ W) :=
  ⟨fun f g => ⟨fun s a b => f.toFun s a b - g.toFun s a b,
    fun s a b h => not_not.1 fun hn => h (by rw [f.eq_zero hn, g.eq_zero hn, sub_zero]),
    fun s a b h => by rw [f.equivariant s a b h, g.equivariant s a b h, mul_sub]⟩⟩

instance : SMul k (V ⟶ W) :=
  ⟨fun r f => ⟨fun s a b => r * f.toFun s a b,
    fun s a b h => f.supp s a b (right_ne_zero_of_mul h),
    fun s a b h => by rw [f.equivariant s a b h, mul_left_comm]⟩⟩

instance instSMulNat : SMul ℕ (V ⟶ W) :=
  ⟨fun n f => ⟨fun s a b => n • f.toFun s a b,
    fun s a b h => f.supp s a b fun h0 => h (by rw [h0, smul_zero]),
    fun s a b h => by rw [f.equivariant s a b h, mul_smul_comm]⟩⟩

instance instSMulInt : SMul ℤ (V ⟶ W) :=
  ⟨fun n f => ⟨fun s a b => n • f.toFun s a b,
    fun s a b h => f.supp s a b fun h0 => h (by rw [h0, smul_zero]),
    fun s a b h => by rw [f.equivariant s a b h, mul_smul_comm]⟩⟩

theorem toFun_zero (s : State) (a b : List ℕ) : Mat.toFun (0 : V ⟶ W) s a b = 0 := rfl

theorem toFun_add (f g : V ⟶ W) (s : State) (a b : List ℕ) :
    Mat.toFun (f + g) s a b = Mat.toFun f s a b + Mat.toFun g s a b := rfl

theorem toFun_smul (r : k) (f : V ⟶ W) (s : State) (a b : List ℕ) :
    Mat.toFun (r • f) s a b = r * Mat.toFun f s a b := rfl

instance : AddCommGroup (V ⟶ W) :=
  Function.Injective.addCommGroup (fun f : V ⟶ W => Mat.toFun f)
    (fun _ _ => Mat.ext) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

instance instPreadditive : Preadditive (Arrow x y) where
  add_comp V W U f g h := hom_ext fun s a c => by
    simp only [toFun_comp, toFun_add, add_mul, Finset.sum_add_distrib]
  comp_add V W U f g h := hom_ext fun s a c => by
    simp only [toFun_comp, toFun_add, mul_add, Finset.sum_add_distrib]

instance instModule : Module k (V ⟶ W) :=
  Function.Injective.module k
    { toFun := fun f : V ⟶ W => Mat.toFun f, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => Mat.ext) fun _ _ => rfl

instance instLinear : Linear k (Arrow x y) where
  smul_comp V W U r f g := hom_ext fun s a c => by
    simp only [toFun_comp, toFun_smul, Finset.mul_sum, mul_assoc]
  comp_smul V W U f r g := hom_ext fun s a c => by
    simp only [toFun_comp, toFun_smul, Finset.mul_sum, mul_left_comm]

theorem toFun_sum {α : Type*} (S : Finset α) (f : α → (V ⟶ W)) (s : State) (a b : List ℕ) :
    Mat.toFun (∑ t ∈ S, f t : V ⟶ W) s a b = ∑ t ∈ S, Mat.toFun (f t) s a b := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons t S ht ih => rw [Finset.sum_cons, Finset.sum_cons, toFun_add, ih]

/-- The permutation matrix of a bijection of bases that keeps ends, fluxes and parities, with
scalars that commute with the signed flips. -/
def monomial (e : State → List ℕ → List ℕ) (c : State → List ℕ → k)
    (he : ∀ s ∈ states x.bits, ∀ a ∈ basis V.word s,
      Compatible V.word W.word x.bits s a (e s a))
    (hflip : ∀ s ∈ states x.bits, ∀ a ∈ basis V.word s,
      e (shift 1 s) (flip V.word a) = flip W.word (e s a))
    (hc : ∀ s ∈ states x.bits, ∀ a ∈ basis V.word s,
      c (shift 1 s) (flip V.word a) =
        unitSign k (sign V.word a + sign W.word (e s a)) * c s a) : V ⟶ W where
  toFun s a b := if s ∈ states x.bits ∧ a ∈ basis V.word s ∧ e s a = b then c s a else 0
  supp s a b h := by
    obtain ⟨hs, ha, rfl⟩ := of_not_not (fun hn => h (if_neg hn))
    exact he s hs a ha
  equivariant s a b h := by
    obtain ⟨hs, ha, hb, -⟩ := h
    have hs' := (Mat.compatible_flip (he s hs a ha)).1
    by_cases heq : e s a = b
    · subst heq
      rw [if_pos ⟨hs', flip_mem ha, hflip s hs a ha⟩, if_pos ⟨hs, ha, rfl⟩, hc s hs a ha]
    · rw [if_neg, if_neg (fun h' => heq h'.2.2), mul_zero]
      rintro ⟨-, -, h'⟩
      rw [hflip s hs a ha] at h'
      exact heq ((flip_flip (he s hs a ha).2.2.1).symm.trans
        ((congrArg (flip W.word) h').trans (flip_flip hb)))

/-- A monomial matrix followed by a matrix. -/
theorem monomial_comp {e : State → List ℕ → List ℕ} {c : State → List ℕ → k} {he hflip hc}
    (g : W ⟶ U) (s : State) (a d : List ℕ) :
    Mat.toFun (monomial (V := V) (W := W) e c he hflip hc ≫ g) s a d =
      if s ∈ states x.bits ∧ a ∈ basis V.word s then c s a * Mat.toFun g s (e s a) d else 0 := by
  rw [toFun_comp]
  by_cases h : s ∈ states x.bits ∧ a ∈ basis V.word s
  · rw [if_pos h, Finset.sum_eq_single (e s a)]
    · simp [monomial, h.1, h.2]
    · intro b _ hb; simp [monomial, Ne.symm hb]
    · exact fun hn => absurd (he s h.1 a h.2).2.2.1 hn
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [monomial]
    rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩, zero_mul]

/-- A bijection of bases that keeps ends, fluxes and parities, commutes with the flips and has
signs that make it commute with the signed flips. -/
structure BasisEquiv (V W : Arrow x y) where
  /-- The line that corresponds to a line. -/
  toFun : State → List ℕ → List ℕ
  /-- The inverse. -/
  invFun : State → List ℕ → List ℕ
  /-- The sign of a line. -/
  twist : State → List ℕ → ZMod 2
  compatible : ∀ s ∈ states x.bits, ∀ a ∈ basis V.word s,
    Compatible V.word W.word x.bits s a (toFun s a)
  invFun_mem : ∀ s ∈ states x.bits, ∀ b ∈ basis W.word s, invFun s b ∈ basis V.word s
  left_inv : ∀ s ∈ states x.bits, ∀ a ∈ basis V.word s, invFun s (toFun s a) = a
  right_inv : ∀ s ∈ states x.bits, ∀ b ∈ basis W.word s, toFun s (invFun s b) = b
  map_flip : ∀ s ∈ states x.bits, ∀ a ∈ basis V.word s,
    toFun (shift 1 s) (flip V.word a) = flip W.word (toFun s a)
  twist_flip : ∀ s ∈ states x.bits, ∀ a ∈ basis V.word s,
    twist (shift 1 s) (flip V.word a) = sign V.word a + sign W.word (toFun s a) + twist s a

namespace BasisEquiv

variable (e : BasisEquiv V W)

omit [Field k] in
theorem compatible_inv {s : State} (hs : s ∈ states x.bits) {b : List ℕ} (hb : b ∈ basis W.word s) :
    Compatible W.word V.word x.bits s b (e.invFun s b) := by
  have h := e.compatible s hs _ (e.invFun_mem s hs b hb)
  rw [e.right_inv s hs b hb] at h
  exact ⟨hs, hb, h.2.1, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- The permutation matrix of a bijection of bases, with its signs. -/
def hom : V ⟶ W :=
  monomial e.toFun (fun s a => unitSign k (e.twist s a)) e.compatible e.map_flip
    fun s hs a ha => by rw [e.twist_flip s hs a ha, unitSign_add]

/-- The inverse permutation matrix. -/
def inv : W ⟶ V :=
  monomial e.invFun (fun s b => unitSign k (e.twist s (e.invFun s b)))
    (fun s hs b hb => e.compatible_inv hs hb)
    (fun s hs b hb => by
      have ha := e.invFun_mem s hs b hb
      have hs' := (Mat.compatible_flip (e.compatible s hs _ ha)).1
      have h := e.map_flip s hs _ ha
      rw [e.right_inv s hs b hb] at h
      rw [← h, e.left_inv _ hs' _ (flip_mem ha)])
    fun s hs b hb => by
      have ha := e.invFun_mem s hs b hb
      have hs' := (Mat.compatible_flip (e.compatible s hs _ ha)).1
      have h := e.map_flip s hs _ ha
      rw [e.right_inv s hs b hb] at h
      rw [← h, e.left_inv _ hs' _ (flip_mem ha), e.twist_flip s hs _ ha, e.right_inv s hs b hb,
        unitSign_add, add_comm (sign V.word _)]

theorem hom_inv_id : e.hom ≫ e.inv (k := k) = 𝟙 V := hom_ext fun s a b => by
  rw [hom, monomial_comp, toFun_id]
  by_cases h : s ∈ states x.bits ∧ a ∈ basis V.word s
  · rw [if_pos h]
    simp only [inv, monomial, h.1, (e.compatible s h.1 a h.2).2.2.1, e.left_inv s h.1 a h.2,
      true_and, h.2]
    split_ifs <;> simp [unitSign_mul_self]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1⟩]

theorem inv_hom_id : e.inv (k := k) ≫ e.hom = 𝟙 W := hom_ext fun s a b => by
  rw [inv, monomial_comp, toFun_id]
  by_cases h : s ∈ states x.bits ∧ a ∈ basis W.word s
  · rw [if_pos h]
    simp only [hom, monomial, h.1, e.invFun_mem s h.1 a h.2, e.right_inv s h.1 a h.2,
      true_and, h.2]
    split_ifs <;> simp [unitSign_mul_self]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1⟩]

/-- A bijection of bases gives an isomorphism of 1-morphisms. -/
@[simps]
def iso : V ≅ W where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- A matrix followed by the permutation matrix. -/
theorem comp_hom (f : U ⟶ V) (s : State) (c b : List ℕ) (hs : s ∈ states x.bits)
    (hb : b ∈ basis W.word s) :
    Mat.toFun (f ≫ e.hom) s c b =
      Mat.toFun f s c (e.invFun s b) * unitSign k (e.twist s (e.invFun s b)) := by
  rw [toFun_comp, Finset.sum_eq_single (e.invFun s b)]
  · simp [hom, monomial, hs, e.invFun_mem s hs b hb, e.right_inv s hs b hb]
  · intro a ha hne
    have : e.toFun s a ≠ b := fun h => hne (by rw [← h, e.left_inv s hs a ha])
    simp [hom, monomial, this]
  · exact fun hn => absurd (e.invFun_mem s hs b hb) hn

/-- The permutation matrix followed by a matrix. -/
theorem hom_comp (g : W ⟶ U) (s : State) (a c : List ℕ) (hs : s ∈ states x.bits)
    (ha : a ∈ basis V.word s) :
    Mat.toFun (e.hom ≫ g) s a c =
      unitSign k (e.twist s a) * Mat.toFun g s (e.toFun s a) c := by
  rw [hom, monomial_comp, if_pos ⟨hs, ha⟩]

theorem toFun_hom (s : State) (a b : List ℕ) (hs : s ∈ states x.bits)
    (ha : a ∈ basis V.word s) :
    Mat.toFun (e.hom (k := k)) s a b =
      if e.toFun s a = b then unitSign k (e.twist s a) else 0 := by
  simp [hom, monomial, hs, ha]

end BasisEquiv

end ShortProofs.HigherFusion.TwoVertex
