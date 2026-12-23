import Canon.Other.Proofs.Lemmas.Algebra.LeadingTerm.Exponent
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Domain
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# The leading exponent of a face

On a face of full rank the largest member, by weight and then lexicographically, of an element
multiplied by a power of the element at the sum of the generators, less that power, is an exponent
in the group of the face. When nothing non-zero is negligible on the face it is a leading exponent,
and threaded elements take exponents in `N` times the group.

## Main results

* `Canon.StandardFaces.Data.isLeadingExponent_faceExponent`
* `Canon.StandardFaces.Data.exists_faceExponent_algebraMap`
-/

noncomputable section

open Finset
open scoped Classical

namespace Canon.StandardFaces

variable {ι : Type*} [Finite ι] {S : Shape ι}

/-- Exponents: a weight, then a lexicographic key. -/
abbrev Exponent (ι : Type*) := Lex (ℤ × Lex (Fin (Nat.card ι) → ℤ))

namespace Shape

variable (S) in
/-- An exponent vector read by weight and then lexicographically. -/
def key : (ι → ℕ) →+ Exponent ι where
  toFun s := toLex ((S.weight s : ℤ), toLex fun i => (s ((Finite.equivFin ι).symm i) : ℤ))
  map_zero' := by simp only [map_zero, Pi.zero_apply, Nat.cast_zero]; rfl
  map_add' s t := by simp only [map_add, Pi.add_apply, Nat.cast_add]; rfl

/-- The key separates exponent vectors. -/
lemma key_injective : Function.Injective S.key := fun s t h => funext fun i => by
  have := congrFun (toLex.injective (congrArg Prod.snd (toLex.injective h))) (Finite.equivFin ι i)
  simpa using this

/-- A smaller weight gives a smaller key. -/
lemma key_lt_of_weight_lt {s t : ι → ℕ} (h : S.weight s < S.weight t) : S.key s < S.key t :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl (Int.ofNat_lt.2 h))

variable (S) in
/-- The group of a set of generators: the differences of keys in its monoid. -/
def faceGroup (F : Finset (ι → ℕ)) : AddSubgroup (Exponent ι) where
  carrier := {g | ∃ a ∈ AddSubmonoid.closure (F : Set (ι → ℕ)),
    ∃ b ∈ AddSubmonoid.closure (F : Set (ι → ℕ)), g = S.key a - S.key b}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by rw [map_add, map_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, by abel⟩

end Shape

namespace Data

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] (D : Data S k A)

/-- The largest key of a member in the monoid of a set of generators. -/
def faceTop (F : Finset (ι → ℕ)) (x : A) : WithBot (Exponent ι) :=
  ((D.basis.repr x).support.filter fun s : S.L =>
    (s : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ))).sup
      fun s => (S.key s : WithBot (Exponent ι))

variable {D} {F : Finset (ι → ℕ)}

/-- The top is at most a bound when the keys of the members in the monoid are. -/
lemma faceTop_le_iff {x : A} {B : WithBot (Exponent ι)} :
    D.faceTop F x ≤ B ↔ ∀ s : S.L, (s : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) →
      D.basis.repr x s ≠ 0 → (S.key s : WithBot (Exponent ι)) ≤ B := by
  simp only [faceTop, Finset.sup_le_iff, mem_filter, Finsupp.mem_support_iff, and_imp]
  exact ⟨fun h s hs hx => h s hx hs, fun h s hx hs => h s hs hx⟩

/-- A member in the monoid has key at most the top. -/
lemma le_faceTop {x : A} {s : S.L} (hs : (s : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)))
    (hx : D.basis.repr x s ≠ 0) : (S.key s : WithBot (Exponent ι)) ≤ D.faceTop F x :=
  faceTop_le_iff.1 le_rfl s hs hx

/-- The top of a sum is at most the larger one. -/
lemma faceTop_add_le (x y : A) : D.faceTop F (x + y) ≤ max (D.faceTop F x) (D.faceTop F y) := by
  refine faceTop_le_iff.2 fun s hs hxy => ?_
  rcases ne_or_eq (D.basis.repr x s) 0 with h | h
  · exact (le_faceTop hs h).trans (le_max_left _ _)
  · exact (le_faceTop hs (by simpa [h] using hxy)).trans (le_max_right _ _)

/-- The member of the top of an element that leads on the face. -/
lemma InFace.exists_faceTop {x : A} (h : D.InFace F x) :
    ∃ z : S.L, (z : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) ∧ D.basis.repr x z ≠ 0 ∧
      D.deg x = (S.weight z : WithBot ℕ) ∧ D.faceTop F x = (S.key z : WithBot (Exponent ι)) := by
  obtain ⟨p, hpF, hp, hpd⟩ := h
  obtain ⟨z, hz, e⟩ := Finset.exists_mem_eq_sup
    ((D.basis.repr x).support.filter fun s : S.L =>
      (s : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)))
    ⟨p, mem_filter.2 ⟨Finsupp.mem_support_iff.2 hp, hpF⟩⟩ fun s => (S.key s : WithBot (Exponent ι))
  rw [mem_filter, Finsupp.mem_support_iff] at hz
  refine ⟨z, hz.2, hz.1, le_antisymm ?_ (D.le_deg hz.1), e⟩
  rw [hpd, Nat.cast_le]
  by_contra! hlt
  exact (le_faceTop hpF hp).not_gt (by
    rw [faceTop, e]
    exact WithBot.coe_lt_coe.2 (Shape.key_lt_of_weight_lt hlt))

/-- A scalar multiple leads on the face when the element does, with the same top. -/
lemma InFace.smul {x : A} (h : D.InFace F x) {c : k} (hc : c ≠ 0) :
    D.InFace F (c • x) ∧ D.faceTop F (c • x) = D.faceTop F x := by
  have hs : (D.basis.repr (c • x)).support = (D.basis.repr x).support := by
    rw [map_smul, Finsupp.support_smul_eq hc]
  obtain ⟨z, hzF, hz, hzd⟩ := h
  exact ⟨⟨z, hzF, by simpa [hc] using hz, by rwa [deg, hs]⟩, by rw [faceTop, faceTop, hs]⟩

variable (hF : S.IsFace F) (hd : Shape.rank F = S.dim)

include hF hd

/-- A member in the face of the top of a product is a sum of such members of the factors. -/
theorem exists_add_eq_of_mem_face {x y : A} {m n : ℕ} (hx : D.deg x ≤ m) (hy : D.deg y ≤ n)
    {z : S.L} (hzF : (z : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)))
    (hz : D.basis.repr (x * y) z ≠ 0) :
    S.weight z < m + n ∨ ∃ s t : S.L, (s : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) ∧
      (t : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) ∧ D.basis.repr x s ≠ 0 ∧
        D.basis.repr y t ≠ 0 ∧ (s : ι → ℕ) + t = z := by
  have hw : S.weight z ≤ m + n := by
    exact_mod_cast ((D.le_deg hz).trans (D.deg_mul_le x y)).trans (add_le_add hx hy)
  refine hw.lt_or_eq.imp id fun e => ?_
  obtain ⟨s, t, -, -, hs, ht, hst⟩ := D.exists_add_eq_of_repr_mul_ne_zero hx hy e hz
  exact ⟨s, t, hF.mem_of_add_mem_closure hd s.2 t.2 (hst ▸ hzF),
    hF.mem_of_add_mem_closure hd t.2 s.2 (add_comm (s : ι → ℕ) t ▸ hst ▸ hzF), hs, ht, hst⟩

/-- The tops of elements that lead on the face add. -/
theorem faceTop_mul {x y : A} (hx : D.InFace F x) (hy : D.InFace F y) :
    D.faceTop F (x * y) = D.faceTop F x + D.faceTop F y := by
  obtain ⟨p, hpF, hp, hpd, hpt⟩ := hx.exists_faceTop
  obtain ⟨q, hqF, hq, hqd, hqt⟩ := hy.exists_faceTop
  rw [hpt, hqt, ← WithBot.coe_add, ← map_add]
  refine le_antisymm (faceTop_le_iff.2 fun z hzF hz => WithBot.coe_le_coe.2 ?_) ?_
  · rcases exists_add_eq_of_mem_face hF hd hpd.le hqd.le hzF hz with h | ⟨s, t, hs, ht, hs', ht', e⟩
    · exact (Shape.key_lt_of_weight_lt (by rwa [map_add])).le
    · rw [← e, map_add, map_add]
      exact add_le_add (WithBot.coe_le_coe.1 (hpt ▸ le_faceTop hs hs'))
        (WithBot.coe_le_coe.1 (hqt ▸ le_faceTop ht ht'))
  let z : S.L := ⟨(p : ι → ℕ) + q, hF.1.mem (add_mem hpF hqF)⟩
  refine le_faceTop (s := z) (add_mem hpF hqF) ?_
  have hpm : p ∈ (D.basis.repr x).support.filter fun s : S.L => S.weight s = S.weight p :=
    mem_filter.2 ⟨Finsupp.mem_support_iff.2 hp, rfl⟩
  have hqm : q ∈ (D.basis.repr y).support.filter fun s : S.L => S.weight s = S.weight q :=
    mem_filter.2 ⟨Finsupp.mem_support_iff.2 hq, rfl⟩
  rw [D.repr_mul_eq_top hpd.le hqd.le z (by simp [z]), sum_eq_single_of_mem p hpm,
    sum_eq_single_of_mem q hqm, if_pos rfl]
  · exact mul_ne_zero (mul_ne_zero hp hq) (D.twist_ne_zero _ _)
  · exact fun t _ hne => if_neg fun e => hne (Subtype.ext (add_left_cancel e))
  intro s hs hne
  refine sum_eq_zero fun t ht => if_neg fun e => hne ?_
  obtain ⟨hs, -⟩ := mem_filter.1 hs
  obtain ⟨ht, -⟩ := mem_filter.1 ht
  have hsF := hF.mem_of_add_mem_closure hd s.2 t.2 (e ▸ add_mem hpF hqF)
  have htF := hF.mem_of_add_mem_closure hd t.2 s.2
    (add_comm (s : ι → ℕ) t ▸ e ▸ add_mem hpF hqF)
  exact Subtype.ext (Shape.key_injective ((add_eq_add_iff_eq_and_eq
    (WithBot.coe_le_coe.1 (hpt ▸ le_faceTop hsF (Finsupp.mem_support_iff.1 hs)))
    (WithBot.coe_le_coe.1 (hqt ▸ le_faceTop htF (Finsupp.mem_support_iff.1 ht)))).1
      (by rw [← map_add, ← map_add]; exact congrArg S.key e)).1)

/-- The top of a power of the element at the sum of the generators. -/
theorem faceTop_faceElem_pow (n : ℕ) :
    D.faceTop F (D.faceElem hF ^ n) =
      ((n • S.key (∑ g ∈ F, g) : Exponent ι) : WithBot (Exponent ι)) := by
  have hmem : ∑ g ∈ F, g ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) :=
    sum_mem fun g hg => AddSubmonoid.subset_closure hg
  have h1 : ∀ s : S.L, (s : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) →
      D.faceTop F (D.basis s) = (S.key s : WithBot (Exponent ι)) := fun s hs => by
    refine le_antisymm (faceTop_le_iff.2 fun t _ ht => ?_) (le_faceTop hs (by simp))
    rw [D.basis.repr_self, Finsupp.single_apply_ne_zero] at ht
    rw [ht.1]
  induction n with
  | zero =>
    rw [pow_zero, zero_smul, ← D.basis_zero, h1 ⟨0, S.zero_std⟩ (zero_mem _), map_zero]
  | succ n ih =>
    have hI : D.InFace F (D.faceElem hF) := inFace_basis hmem
    have hT : D.faceTop F (D.faceElem hF) =
        (S.key (∑ g ∈ F, g) : WithBot (Exponent ι)) := h1 _ hmem
    rw [pow_succ, faceTop_mul hF hd (inFace_faceElem_pow hF hd n).1 hI, ih, hT, succ_nsmul,
      WithBot.coe_add]

variable (D) in
omit hd in
/-- The exponent of an element on a face: the top of a multiple that leads on it, less the power
multiplied by; `⊥` when there is none. -/
def faceExponent (x : A) : WithBot (Exponent ι) :=
  if h : ∃ n, D.InFace F (D.faceElem hF ^ n * x) then
    D.faceTop F (D.faceElem hF ^ Nat.find h * x) +
      ((-(Nat.find h • S.key (∑ g ∈ F, g)) : Exponent ι) : WithBot (Exponent ι))
  else ⊥

/-- A further power keeps leading and shifts the top. -/
theorem inFace_pow_add {x : A} {n : ℕ} (h : D.InFace F (D.faceElem hF ^ n * x)) (m : ℕ) :
    D.InFace F (D.faceElem hF ^ (m + n) * x) ∧
      D.faceTop F (D.faceElem hF ^ (m + n) * x) =
        ((m • S.key (∑ g ∈ F, g) : Exponent ι) : WithBot (Exponent ι)) +
          D.faceTop F (D.faceElem hF ^ n * x) := by
  have hm := (inFace_faceElem_pow (D := D) hF hd m).1
  rw [pow_add, mul_assoc, faceTop_mul hF hd hm h, faceTop_faceElem_pow hF hd]
  exact ⟨(InFace.mul hF hd hm h).1, rfl⟩

/-- Every power that makes an element lead computes its exponent. -/
theorem faceExponent_eq {x : A} {n : ℕ} (h : D.InFace F (D.faceElem hF ^ n * x)) :
    D.faceExponent hF x = D.faceTop F (D.faceElem hF ^ n * x) +
      ((-(n • S.key (∑ g ∈ F, g)) : Exponent ι) : WithBot (Exponent ι)) := by
  have hex : ∃ n, D.InFace F (D.faceElem hF ^ n * x) := ⟨n, h⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.find_le h : Nat.find hex ≤ n)
  rw [faceExponent, dif_pos hex, hm, (inFace_pow_add hF hd (Nat.find_spec hex) m).2,
    add_comm (((m • S.key (∑ g ∈ F, g) : Exponent ι) : WithBot (Exponent ι))), add_assoc,
    ← WithBot.coe_add]
  congr 2
  rw [add_smul]
  abel

/-- An element that leads on the face has its top as exponent. -/
theorem InFace.faceExponent {x : A} (h : D.InFace F x) :
    D.faceExponent hF x = D.faceTop F x := by
  rw [faceExponent_eq hF hd (n := 0) (by rwa [pow_zero, one_mul]), pow_zero, one_mul, zero_smul,
    neg_zero, WithBot.coe_zero, add_zero]

/-- A power on the right shifts the exponent. -/
theorem faceExponent_mul_pow {x : A} {n : ℕ} (h : D.InFace F (D.faceElem hF ^ n * x)) (j : ℕ) :
    D.faceExponent hF (x * D.faceElem hF ^ j) =
      D.faceExponent hF x + ((j • S.key (∑ g ∈ F, g) : Exponent ι) : WithBot (Exponent ι)) := by
  have hj := (inFace_faceElem_pow (D := D) hF hd j).1
  rw [faceExponent_eq hF hd (n := n) (by rw [← mul_assoc]; exact (InFace.mul hF hd h hj).1),
    faceExponent_eq hF hd h, ← mul_assoc, faceTop_mul hF hd h hj, faceTop_faceElem_pow hF hd,
    add_right_comm]

/-- **The exponent of a face is a leading exponent**, when nothing non-zero is negligible there. -/
theorem isLeadingExponent_faceExponent (hneg : ∀ x, D.Negligible hF x → x = 0) :
    IsLeadingExponent k (D.faceExponent hF) := by
  have hex : ∀ x, x ≠ 0 → ∃ n, D.InFace F (D.faceElem hF ^ n * x) := fun x hx =>
    not_forall_not.1 fun h => hx (hneg x h)
  have hlevel : ∀ x, x ≠ 0 → ∃ n₀, ∀ n, n₀ ≤ n → D.InFace F (D.faceElem hF ^ n * x) :=
    fun x hx => (hex x hx).imp fun n₀ h n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (inFace_pow_add hF hd h m).1
  have hzero : D.faceExponent hF 0 = ⊥ :=
    dif_neg fun ⟨n, h⟩ => h.ne_zero (mul_zero _)
  refine ⟨fun x => ⟨fun hx => ?_, fun hx => hx ▸ hzero⟩, fun x y => ?_, fun c hc x => ?_,
    fun x y => ?_, fun a b ha hab => ?_⟩
  · by_contra h0
    obtain ⟨n, hn⟩ := hex x h0
    obtain ⟨z, -, -, -, hz⟩ := hn.exists_faceTop
    rw [faceExponent_eq hF hd hn, hz, ← WithBot.coe_add] at hx
    exact WithBot.coe_ne_bot hx
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    rcases eq_or_ne (x + y) 0 with hxy | hxy
    · rw [hxy, hzero]; exact bot_le
    obtain ⟨a, ha⟩ := hlevel x hx
    obtain ⟨b, hb⟩ := hlevel y hy
    obtain ⟨c, hc⟩ := hlevel _ hxy
    rw [faceExponent_eq hF hd (ha (a + b + c) (by omega)),
      faceExponent_eq hF hd (hb (a + b + c) (by omega)),
      faceExponent_eq hF hd (hc (a + b + c) (by omega)), max_add_add_right, mul_add]
    exact add_le_add (faceTop_add_le _ _) le_rfl
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    obtain ⟨n, hn⟩ := hex x hx
    have h' := hn.smul hc
    rw [← mul_smul_comm] at h'
    rw [faceExponent_eq hF hd hn, faceExponent_eq hF hd h'.1, h'.2]
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_mul, hzero, WithBot.bot_add]
    rcases eq_or_ne y 0 with rfl | hy
    · rw [mul_zero, hzero, WithBot.add_bot]
    obtain ⟨i, hi⟩ := hex x hx
    obtain ⟨n, hn⟩ := hex y hy
    obtain ⟨j, hj⟩ := exists_inFace_mul_pow hF hd (a := D.faceElem hF ^ n) (j := 0) (x := y)
      (by rwa [pow_zero, mul_one])
    have hP : D.InFace F (D.faceElem hF ^ i * (x * y * D.faceElem hF ^ j)) := by
      simpa only [mul_assoc] using (InFace.mul hF hd hi hj).1
    obtain ⟨l, hl⟩ := hex (x * y) fun e => hP.ne_zero (by rw [e, zero_mul, mul_zero])
    have h1 := faceExponent_mul_pow hF hd hl j
    have h2 := faceExponent_mul_pow hF hd hn j
    rw [InFace.faceExponent hF hd hj] at h2
    rw [faceExponent_eq hF hd hP, show D.faceElem hF ^ i * (x * y * D.faceElem hF ^ j) =
      D.faceElem hF ^ i * x * (y * D.faceElem hF ^ j) by simp only [mul_assoc],
      faceTop_mul hF hd hi hj, h2] at h1
    refine WithBot.add_right_cancel WithBot.coe_ne_bot (h1.symm.trans ?_)
    rw [faceExponent_eq hF hd hi, add_right_comm, add_assoc, add_assoc, add_assoc, add_left_comm]
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [hzero] at hab
      obtain ⟨n, hn⟩ := hex a ha
      obtain ⟨z, -, -, -, hz⟩ := hn.exists_faceTop
      rw [faceExponent_eq hF hd hn, hz, ← WithBot.coe_add] at hab
      exact absurd hab WithBot.coe_ne_bot
    obtain ⟨i, hi⟩ := hlevel a ha
    obtain ⟨j, hj⟩ := hlevel b hb
    obtain ⟨z, hzF, hz, hzd, hzt⟩ := (hi (i + j) (by omega)).exists_faceTop
    obtain ⟨z', hzF', hz', hzd', hzt'⟩ := (hj (i + j) (by omega)).exists_faceTop
    have hzz : z' = z := by
      rw [faceExponent_eq hF hd (hi (i + j) (by omega)),
        faceExponent_eq hF hd (hj (i + j) (by omega)), hzt, hzt'] at hab
      exact Subtype.ext (Shape.key_injective
        (add_right_cancel (WithBot.coe_inj.1 (by exact_mod_cast hab.symm))))
    subst hzz
    set c := D.basis.repr (D.faceElem hF ^ (i + j) * b) z' /
      D.basis.repr (D.faceElem hF ^ (i + j) * a) z' with hc
    refine ⟨c, ?_⟩
    rcases eq_or_ne (b - c • a) 0 with hr | hr
    · rw [hr, hzero, faceExponent_eq hF hd (hi (i + j) (by omega)), hzt, ← WithBot.coe_add]
      exact WithBot.bot_lt_coe _
    obtain ⟨l, hl⟩ := hlevel _ hr
    set r := D.faceElem hF ^ (i + j) * (b - c • a) with hrdef
    have hrd : D.deg r ≤ (S.weight z' : WithBot ℕ) := by
      refine D.deg_le_iff.2 fun s hs => ?_
      rw [hrdef, mul_sub, mul_smul_comm, map_sub, map_smul, Finsupp.sub_apply] at hs
      rcases ne_or_eq (D.basis.repr (D.faceElem hF ^ (i + j) * b) s) 0 with h | h
      · exact (D.le_deg h).trans hzd'.le
      · exact (D.le_deg (x := D.faceElem hF ^ (i + j) * a) fun h' => hs (by simp [h, h'])).trans
          hzd.le
    have hl' := hl (l + (i + j)) (by omega)
    rw [faceExponent_eq hF hd hl', faceExponent_eq hF hd (hi (i + j) (by omega)), hzt,
      pow_add, mul_assoc, ← hrdef]
    have hlt : D.faceTop F (D.faceElem hF ^ l * r) <
        ((l • S.key (∑ g ∈ F, g) + S.key z' : Exponent ι) : WithBot (Exponent ι)) := by
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun s hs => WithBot.coe_lt_coe.2 ?_
      rw [mem_filter, Finsupp.mem_support_iff] at hs
      rw [← map_nsmul, ← map_add]
      rcases exists_add_eq_of_mem_face hF hd (inFace_faceElem_pow hF hd l).2.le hrd hs.2 hs.1 with
        h | ⟨u, v, hu, hv, hu', hv', e⟩
      · exact Shape.key_lt_of_weight_lt (by rwa [map_add, map_nsmul, smul_eq_mul])
      · rw [← e, map_add, map_add, map_nsmul]
        refine add_lt_add_of_le_of_lt (WithBot.coe_le_coe.1 ?_) ?_
        · exact faceTop_faceElem_pow (D := D) hF hd l ▸ le_faceTop hu hu'
        refine lt_of_le_of_ne ?_ fun e' => hv' ?_
        · rw [hrdef, mul_sub, mul_smul_comm, map_sub, map_smul, Finsupp.sub_apply] at hv'
          rcases ne_or_eq (D.basis.repr (D.faceElem hF ^ (i + j) * b) v) 0 with h | h
          · exact WithBot.coe_le_coe.1 (hzt' ▸ le_faceTop hv h)
          · exact WithBot.coe_le_coe.1 (hzt ▸ le_faceTop hv fun h' => hv' (by simp [h, h']))
        · rw [Subtype.ext (Shape.key_injective e'), hrdef, mul_sub, mul_smul_comm, map_sub,
            map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hc,
            div_mul_cancel₀ _ hz, sub_self]
    refine (WithBot.add_lt_add_right WithBot.coe_ne_bot hlt).trans_le (le_of_eq ?_)
    rw [← WithBot.coe_add, ← WithBot.coe_add]
    congr 1
    rw [add_smul]
    abel

/-- The exponent of a member in the monoid of the face is its key. -/
theorem faceExponent_basis {s : S.L}
    (hs : (s : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ))) :
    D.faceExponent hF (D.basis s) = (S.key s : WithBot (Exponent ι)) := by
  rw [InFace.faceExponent hF hd (inFace_basis hs)]
  refine le_antisymm (faceTop_le_iff.2 fun t _ ht => ?_) (le_faceTop hs (by simp))
  rw [D.basis.repr_self, Finsupp.single_apply_ne_zero] at ht
  rw [ht.1]

/-- **Threaded elements have exponents in `N` times the group of the face.** -/
theorem exists_faceExponent_algebraMap {C : Type*} [CommRing C] [IsDomain C] [Algebra k C]
    [Algebra C A] [IsScalarTower k C A] {DC : Data S k C} {N : ℕ} [NeZero N]
    (hthr : IsThreading DC D N) (hneg : ∀ x, D.Negligible hF x → x = 0) {c : C} (hc : c ≠ 0) :
    ∃ g : Exponent ι, g ∈ (S.faceGroup F).map (nsmulAddMonoidHom N) ∧
      D.faceExponent hF (algebraMap C A c) = (g : WithBot (Exponent ι)) := by
  have hν := isLeadingExponent_faceExponent hF hd hneg
  have hlead : ∀ u : C, DC.InFace F u → ∃ a ∈ AddSubmonoid.closure (F : Set (ι → ℕ)),
      D.faceExponent hF (algebraMap C A u) = (N • S.key a : Exponent ι) := by
    intro u hu
    have hI : D.InFace F (algebraMap C A u) := by
      rw [← RingHom.smulOneHom_eq_algebraMap]
      exact InFace.map_algebraMap hthr hu
    obtain ⟨p, hpF, hp, hpd⟩ := hu
    obtain ⟨z, hzF, hz, hzd, hzt⟩ := hI.exists_faceTop
    have hdeg := (repr_algebraMap_nsmul hthr hp hpd).2
    rw [RingHom.smulOneHom_eq_algebraMap, hzd, Nat.cast_inj] at hdeg
    obtain ⟨t, -, ht⟩ := eq_nsmul_of_repr_algebraMap hthr (c := u) (z := z)
      (fun t ht => by
        rw [hdeg]
        exact Nat.mul_le_mul_left N (by exact_mod_cast (DC.le_deg ht).trans hpd.le))
      (by rwa [RingHom.smulOneHom_eq_algebraMap])
    refine ⟨t, ?_, by rw [InFace.faceExponent hF hd hI, hzt, ht, map_nsmul]⟩
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel (NeZero.pos N)).symm⟩
    rw [ht, succ_nsmul] at hzF
    exact hF.mem_of_add_mem_closure hd t.2 (S.nsmul_std M _ t.2)
      (add_comm _ (M • (t : ι → ℕ)) ▸ hzF)
  obtain ⟨n, hn⟩ := not_forall_not.1 (DC.not_negligible_of_isDomain hF hd hc)
  obtain ⟨a, ha, hae⟩ := hlead _ hn
  obtain ⟨b, hb, hbe⟩ := hlead _ (inFace_faceElem_pow (D := DC) hF hd n).1
  refine ⟨N • (S.key a - S.key b), ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩, ?_⟩
  rw [map_mul, hν.map_mul, hbe] at hae
  refine WithBot.add_left_cancel WithBot.coe_ne_bot (hae.trans ?_)
  rw [← WithBot.coe_add, ← nsmul_add, add_sub_cancel]

end Data

end Canon.StandardFaces
