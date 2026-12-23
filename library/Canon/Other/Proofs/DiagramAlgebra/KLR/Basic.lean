import Canon.Other.Proofs.DiagramAlgebra.KLR.Parameters
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.List

/-!
# Khovanov–Lauda–Rouquier algebras

For parameters `Q` of a Cartan datum and a weight `ν : I →₀ ℕ`, the algebra `R(ν)` is generated
by idempotents `e s`, one for each colour sequence `s` of weight `ν`, by dots `x k` and by
crossings `tau k`, subject to the local relations of the braid-like diagrams.

Strands are counted from `0` at the left; a product `a * b` puts the diagram of `a` on top.
-/

noncomputable section

namespace Canon.KLR

universe u v

variable {I : Type u}

/-- Interchange the entries in positions `k` and `k + 1` of a list. -/
def swapAt : List I → ℕ → List I
  | i :: j :: l, 0 => j :: i :: l
  | i :: l, k + 1 => i :: swapAt l k
  | l, _ => l

lemma swapAt_append (l₁ l₂ : List I) (i j : I) :
    swapAt (l₁ ++ i :: j :: l₂) l₁.length = l₁ ++ j :: i :: l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp [swapAt, ih]

lemma swapAt_perm (l : List I) (k : ℕ) : (swapAt l k).Perm l := by
  induction l generalizing k with
  | nil => cases k <;> exact List.Perm.refl _
  | cons a l ih =>
    cases k with
    | zero =>
      cases l with
      | nil => exact List.Perm.refl _
      | cons b l => exact List.Perm.swap a b l
    | succ k => simpa [swapAt] using (ih k).cons a

/-- The set `Seq(ν)` of colour sequences of weight `ν`: the lists in which each colour `i`
occurs `ν i` times.


-/
@[ext]
structure Seq (ν : I →₀ ℕ) : Type u where
  /-- The colours, from left to right. -/
  val : List I
  coe_val : (val : Multiset I) = Finsupp.toMultiset ν

/-- The number `|ν|` of strands. -/
def size (ν : I →₀ ℕ) : ℕ := Multiset.card (Finsupp.toMultiset ν)

@[simp] lemma size_add (ν ν' : I →₀ ℕ) : size (ν + ν') = size ν + size ν' := by
  simp [size]

namespace Seq

variable {ν ν' : I →₀ ℕ}

@[simp] lemma length_eq (s : Seq ν) : s.1.length = size ν := by
  rw [size, ← s.2, Multiset.coe_card]

instance : Finite (Seq ν) := by
  classical
  let S := (Finsupp.toMultiset ν).lists.toFinset
  refine Finite.of_injective (fun s : Seq ν => (⟨s.1, ?_⟩ : {l // l ∈ S})) fun s t h => ?_
  · rw [Multiset.mem_toFinset, Multiset.mem_lists_iff, ← s.2]; rfl
  · exact Seq.ext (congrArg Subtype.val h)

noncomputable instance : Fintype (Seq ν) := Fintype.ofFinite _

lemma coe_swapAt (s : Seq ν) (k : ℕ) : (swapAt s.1 k : Multiset I) = Finsupp.toMultiset ν := by
  rw [← s.2, Multiset.coe_eq_coe]; exact swapAt_perm _ _

/-- The sequence with the entries in positions `k` and `k + 1` interchanged. -/
def swap (s : Seq ν) (k : ℕ) : Seq ν :=
  ⟨swapAt s.1 k, s.coe_swapAt k⟩

lemma coe_append (s : Seq ν) (t : Seq ν') :
    ((s.1 ++ t.1 : List I) : Multiset I) = Finsupp.toMultiset (ν + ν') := by
  rw [← Multiset.coe_add, s.2, t.2, map_add]

/-- The concatenation of two colour sequences. -/
def append (s : Seq ν) (t : Seq ν') : Seq (ν + ν') :=
  ⟨s.1 ++ t.1, s.coe_append t⟩

@[simp] lemma append_val (s : Seq ν) (t : Seq ν') : (s.append t).1 = s.1 ++ t.1 := rfl

lemma append_injective {s s' : Seq ν} {t t' : Seq ν'} (h : s.append t = s'.append t') :
    s = s' ∧ t = t' := by
  have h' := congrArg Seq.val h
  obtain ⟨h1, h2⟩ := List.append_inj h' (by simp)
  exact ⟨Seq.ext h1, Seq.ext h2⟩

end Seq

section evalPair

variable {k : Type v} [CommRing k] {A : Type*} [Semiring A] [Algebra k A]

/-- The value of `p (u, v)` at elements `a`, `b` of an algebra, with powers of `a` to the left. -/
def evalPair (p : MvPolynomial (Fin 2) k) (a b : A) : A :=
  ∑ m ∈ p.support, MvPolynomial.coeff m p • (a ^ m 0 * b ^ m 1)

/-- The value of the polynomial `(p (u, v) - p (w, v)) / (u - w)` at elements `a`, `b`, `c`
substituted for `u`, `v`, `w`. -/
def dividedDiff (p : MvPolynomial (Fin 2) k) (a b c : A) : A :=
  ∑ m ∈ p.support, MvPolynomial.coeff m p •
    ((∑ n ∈ Finset.range (m 0), a ^ n * c ^ (m 0 - 1 - n)) * b ^ m 1)

variable {B : Type*} [Semiring B] [Algebra k B] (f : A →ₐ[k] B)

@[simp] lemma map_evalPair (p : MvPolynomial (Fin 2) k) (a b : A) :
    f (evalPair p a b) = evalPair p (f a) (f b) := by
  simp [evalPair]

@[simp] lemma map_dividedDiff (p : MvPolynomial (Fin 2) k) (a b c : A) :
    f (dividedDiff p a b c) = dividedDiff p (f a) (f b) (f c) := by
  simp [dividedDiff]

@[simp] lemma evalPair_zero (a b : A) : evalPair (0 : MvPolynomial (Fin 2) k) a b = 0 := by
  simp [evalPair]

@[simp] lemma dividedDiff_zero (a b c : A) :
    dividedDiff (0 : MvPolynomial (Fin 2) k) a b c = 0 := by
  simp [dividedDiff]

end evalPair

variable {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k) (ν : I →₀ ℕ)

/-- The type of generators of a KLR algebra. -/
abbrev Gen : Type u := Seq ν ⊕ ℕ ⊕ ℕ

variable {ν} in
/-- The generator of vertical strands coloured by a sequence. -/
@[match_pattern] abbrev Gen.e (s : Seq ν) : Gen ν := Sum.inl s

variable {ν} in
/-- The generator of a dot on the strand in position `a`. -/
@[match_pattern] abbrev Gen.x (a : ℕ) : Gen ν := Sum.inr (Sum.inl a)

variable {ν} in
/-- The generator of the crossing of the strands in positions `a` and `a + 1`. -/
@[match_pattern] abbrev Gen.tau (a : ℕ) : Gen ν := Sum.inr (Sum.inr a)

open FreeAlgebra (ι)

open scoped Classical in
/-- The defining quiver Hecke relations of `R(ν)`, as pairs of elements of the free algebra that
are to be equal. In them `i`, `j`, `l` are the colours, read at the bottom, of neighbouring strands,
the first of which stands in the position named in the generators.



-/
inductive Rel : FreeAlgebra k (Gen ν) → FreeAlgebra k (Gen ν) → Prop
  | e_mul_e (s t : Seq ν) :
      Rel ((ι k (Gen.e s)) * (ι k (Gen.e t))) (if s = t then ι k (Gen.e s) else 0)
  | sum_e : Rel (∑ s : Seq ν, ι k (Gen.e s)) 1
  | x_out (a : ℕ) (h : size ν ≤ a) : Rel (ι k (Gen.x a)) 0
  | tau_out (a : ℕ) (h : size ν ≤ a + 1) : Rel (ι k (Gen.tau a)) 0
  | x_mul_e (a : ℕ) (s : Seq ν) :
      Rel (ι k (Gen.x a) * ι k (Gen.e s)) (ι k (Gen.e s) * ι k (Gen.x a))
  | tau_mul_e (a : ℕ) (s : Seq ν) :
      Rel (ι k (Gen.tau a) * ι k (Gen.e s)) ((ι k (Gen.e (s.swap a))) * ι k (Gen.tau a))
  | x_mul_x (a b : ℕ) : Rel (ι k (Gen.x a) * ι k (Gen.x b)) (ι k (Gen.x b) * ι k (Gen.x a))
  | tau_mul_tau (a b : ℕ) (h : a + 1 < b) :
      Rel (ι k (Gen.tau a) * ι k (Gen.tau b)) (ι k (Gen.tau b) * ι k (Gen.tau a))
  | tau_mul_x (a b : ℕ) (h : b ≠ a) (h' : b ≠ a + 1) :
      Rel (ι k (Gen.tau a) * ι k (Gen.x b)) (ι k (Gen.x b) * ι k (Gen.tau a))
  | tau_mul_x_left (s : Seq ν) (l₁ l₂ : List I) (i j : I) (hs : s.1 = l₁ ++ i :: j :: l₂) :
      Rel (((ι k (Gen.tau l₁.length)) * (ι k (Gen.x l₁.length)) -
          (ι k (Gen.x (l₁.length + 1))) * (ι k (Gen.tau l₁.length))) *
          ι k (Gen.e s))
        (if i = j then ι k (Gen.e s) else 0)
  | x_mul_tau_left (s : Seq ν) (l₁ l₂ : List I) (i j : I) (hs : s.1 = l₁ ++ i :: j :: l₂) :
      Rel (((ι k (Gen.x l₁.length)) * (ι k (Gen.tau l₁.length)) -
          (ι k (Gen.tau l₁.length)) * (ι k (Gen.x (l₁.length + 1)))) *
          ι k (Gen.e s))
        (if i = j then ι k (Gen.e s) else 0)
  | tau_sq (s : Seq ν) (l₁ l₂ : List I) (i j : I) (hs : s.1 = l₁ ++ i :: j :: l₂) :
      Rel ((ι k (Gen.tau l₁.length)) * (ι k (Gen.tau l₁.length)) * ι k (Gen.e s))
        (evalPair (P.Q i j) (ι k (Gen.x l₁.length)) (ι k (Gen.x (l₁.length + 1))) * ι k (Gen.e s))
  | braid (s : Seq ν) (l₁ l₂ : List I) (i j l : I) (hs : s.1 = l₁ ++ i :: j :: l :: l₂) :
      Rel (((ι k (Gen.tau l₁.length)) * (ι k (Gen.tau (l₁.length + 1))) *
            (ι k (Gen.tau l₁.length)) -
          (ι k (Gen.tau (l₁.length + 1))) * (ι k (Gen.tau l₁.length)) *
            (ι k (Gen.tau (l₁.length + 1)))) * ι k (Gen.e s))
        (if i = l then dividedDiff (P.Q i j) (ι k (Gen.x l₁.length)) (ι k (Gen.x (l₁.length + 1)))
          (ι k (Gen.x (l₁.length + 2))) * ι k (Gen.e s) else 0)

/-- The Khovanov–Lauda–Rouquier algebra `R(ν)` of the parameters `P`: the algebra generated by
`e s` (`s ∈ Seq(ν)`), dots `x a` and crossings `tau a`, where the `e s` are orthogonal idempotents
of sum `1`, dots commute, `tau a` interchanges two colours, and crossings and dots obey the quiver
Hecke relations.




-/
def KLRAlgebra : Type (max u v) := RingQuot (Rel P ν)

instance : Ring (KLRAlgebra P ν) := inferInstanceAs (Ring (RingQuot _))

instance : Algebra k (KLRAlgebra P ν) := inferInstanceAs (Algebra k (RingQuot _))

/-- The quotient map from the free algebra. -/
def mk : FreeAlgebra k (Gen ν) →ₐ[k] KLRAlgebra P ν := RingQuot.mkAlgHom k (Rel P ν)

lemma mk_rel {a b : FreeAlgebra k (Gen ν)} (h : Rel P ν a b) : mk P ν a = mk P ν b :=
  RingQuot.mkAlgHom_rel k h

lemma mk_surjective : Function.Surjective (mk P ν) := RingQuot.mkAlgHom_surjective k _

variable {ν}

/-- The idempotent of a colour sequence: vertical strands. -/
def e (s : Seq ν) : KLRAlgebra P ν := mk P ν (ι k (Gen.e s))

variable (ν)

/-- A dot on the strand in position `a`. -/
def x (a : ℕ) : KLRAlgebra P ν := mk P ν (ι k (Gen.x a))

/-- The crossing of the strands in positions `a` and `a + 1`. -/
def tau (a : ℕ) : KLRAlgebra P ν := mk P ν (ι k (Gen.tau a))

section relations

variable {ν}

open scoped Classical in
lemma e_mul_e (s t : Seq ν) : e P s * e P t = if s = t then e P s else 0 := by
  have h := mk_rel P ν (Rel.e_mul_e (P := P) s t)
  rw [map_mul, apply_ite (mk P ν), map_zero] at h
  exact h

lemma e_mul_self (s : Seq ν) : e P s * e P s = e P s := by rw [e_mul_e, if_pos rfl]

lemma e_mul_of_ne {s t : Seq ν} (h : s ≠ t) : e P s * e P t = 0 := by rw [e_mul_e, if_neg h]

lemma sum_e : ∑ s : Seq ν, e P s = 1 := by
  simpa [e] using mk_rel P ν (Rel.sum_e (P := P))

lemma x_out {a : ℕ} (h : size ν ≤ a) : x P ν a = 0 := by
  simpa [x] using mk_rel P ν (Rel.x_out (P := P) a h)

lemma tau_out {a : ℕ} (h : size ν ≤ a + 1) : tau P ν a = 0 := by
  simpa [tau] using mk_rel P ν (Rel.tau_out (P := P) a h)

lemma x_mul_e (a : ℕ) (s : Seq ν) : x P ν a * e P s = e P s * x P ν a := by
  simpa [x, e] using mk_rel P ν (Rel.x_mul_e (P := P) a s)

lemma tau_mul_e (a : ℕ) (s : Seq ν) : tau P ν a * e P s = e P (s.swap a) * tau P ν a := by
  simpa [tau, e] using mk_rel P ν (Rel.tau_mul_e (P := P) a s)

lemma x_mul_x (a b : ℕ) : x P ν a * x P ν b = x P ν b * x P ν a := by
  simpa [x] using mk_rel P ν (Rel.x_mul_x (P := P) a b)

lemma tau_mul_tau {a b : ℕ} (h : a + 1 < b) : tau P ν a * tau P ν b = tau P ν b * tau P ν a := by
  simpa [tau] using mk_rel P ν (Rel.tau_mul_tau (P := P) a b h)

lemma tau_mul_x {a b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) :
    tau P ν a * x P ν b = x P ν b * tau P ν a := by
  simpa [tau, x] using mk_rel P ν (Rel.tau_mul_x (P := P) a b h h')

variable {s : Seq ν} {l₁ l₂ : List I} {i j l : I} {a : ℕ}

open scoped Classical in
lemma tau_mul_x_left (hs : s.1 = l₁ ++ i :: j :: l₂) (ha : a = l₁.length) :
    (tau P ν a * x P ν a - x P ν (a + 1) * tau P ν a) * e P s = if i = j then e P s else 0 := by
  subst ha
  simpa [tau, x, e, apply_ite (mk P ν)] using
    mk_rel P ν (Rel.tau_mul_x_left (P := P) s l₁ l₂ i j hs)

open scoped Classical in
lemma x_mul_tau_left (hs : s.1 = l₁ ++ i :: j :: l₂) (ha : a = l₁.length) :
    (x P ν a * tau P ν a - tau P ν a * x P ν (a + 1)) * e P s = if i = j then e P s else 0 := by
  subst ha
  simpa [tau, x, e, apply_ite (mk P ν)] using
    mk_rel P ν (Rel.x_mul_tau_left (P := P) s l₁ l₂ i j hs)

lemma tau_sq (hs : s.1 = l₁ ++ i :: j :: l₂) (ha : a = l₁.length) :
    tau P ν a * tau P ν a * e P s = evalPair (P.Q i j) (x P ν a) (x P ν (a + 1)) * e P s := by
  subst ha
  simpa [tau, x, e] using mk_rel P ν (Rel.tau_sq (P := P) s l₁ l₂ i j hs)

open scoped Classical in
lemma braid (hs : s.1 = l₁ ++ i :: j :: l :: l₂) (ha : a = l₁.length) :
    (tau P ν a * tau P ν (a + 1) * tau P ν a -
        tau P ν (a + 1) * tau P ν a * tau P ν (a + 1)) * e P s =
      if i = l then dividedDiff (P.Q i j) (x P ν a) (x P ν (a + 1)) (x P ν (a + 2)) * e P s
      else 0 := by
  subst ha
  simpa [tau, x, e, apply_ite (mk P ν)] using
    mk_rel P ν (Rel.braid (P := P) s l₁ l₂ i j l hs)

end relations

variable {P ν}

/-- The algebra map given by values of the generators satisfying the relations. -/
def lift {A : Type*} [Semiring A] [Algebra k A] (f : Gen ν → A)
    (h : ∀ ⦃a b⦄, Rel P ν a b → FreeAlgebra.lift k f a = FreeAlgebra.lift k f b) :
    KLRAlgebra P ν →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, h⟩

@[simp] lemma lift_mk {A : Type*} [Semiring A] [Algebra k A] (f : Gen ν → A)
    (h : ∀ ⦃a b⦄, Rel P ν a b → FreeAlgebra.lift k f a = FreeAlgebra.lift k f b) (g : Gen ν) :
    lift f h (mk P ν (FreeAlgebra.ι k g)) = f g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ h _).trans (FreeAlgebra.lift_ι_apply _ _)

lemma algHom_ext {A : Type*} [Semiring A] [Algebra k A] {f g : KLRAlgebra P ν →ₐ[k] A}
    (he : ∀ s, f (e P s) = g (e P s)) (hx : ∀ a, f (x P ν a) = g (x P ν a))
    (ht : ∀ a, f (tau P ν a) = g (tau P ν a)) : f = g := by
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun c => ?_))
  match c with
  | .e s => exact he s
  | .x a => exact hx a
  | .tau a => exact ht a

lemma induction {motive : KLRAlgebra P ν → Prop}
    (algebraMap : ∀ r, motive (algebraMap k (KLRAlgebra P ν) r))
    (e : ∀ s, motive (e P s)) (x : ∀ a, motive (x P ν a)) (tau : ∀ a, motive (tau P ν a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) (r : KLRAlgebra P ν) : motive r := by
  obtain ⟨c, rfl⟩ := mk_surjective P ν r
  induction c using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap r
  | grade1 g => match g with
    | .e s => exact e s
    | .x a => exact x a
    | .tau a => exact tau a
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

end Canon.KLR
