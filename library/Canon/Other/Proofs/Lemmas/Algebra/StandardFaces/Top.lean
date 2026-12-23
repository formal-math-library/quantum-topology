import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Basic
import Mathlib.Algebra.Group.UniqueProds.Basic

/-!
# Leading terms on a face and the ideal of elements negligible on it

Fix a face of full rank and let `t` be the basis element at the sum of its generators. An element
leads on the face when some member of largest weight in its expansion lies in the monoid of the
face. Products of such elements lead on the face, as the sum of two members of the monoid of the
face is standard and a standard element with a summand outside never lies in it. If an element does
not lead on the face, multiplying it by `t` loses degree. So the elements `x` with no `t ^ i * x`
leading on the face are those with `x * t ^ j` never leading there; they form a two-sided ideal
whose complement is closed under products.
-/

noncomputable section

open Finset

namespace Canon.StandardFaces

variable {ι : Type*} {S : Shape ι}

/-- A standard element that stays standard after adding an element of the monoid of a face of full
rank, with sum in that monoid, lies in it. -/
theorem Shape.IsFace.mem_of_add_mem_closure [Finite ι] {F : Finset (ι → ℕ)} (hF : S.IsFace F)
    (hd : Shape.rank F = S.dim) {s t : ι → ℕ} (hs : s ∈ S.L) (ht : t ∈ S.L)
    (h : s + t ∈ AddSubmonoid.closure (F : Set (ι → ℕ))) :
    s ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) := by
  have hFm := Shape.sum_mem_monoid hF.1.1
  have hsum : ∑ g ∈ F, g ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) :=
    sum_mem fun g hg => AddSubmonoid.subset_closure hg
  refine hF.mem_of_add_mem hd (S.subset_closure hs)
    (S.left_mem (add_mem (S.subset_closure hs) hFm) (S.subset_closure ht) ?_)
  rw [add_right_comm]
  exact hF.1.mem (add_mem h hsum)

namespace Data

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] (D : Data S k A)

/-- A non-zero element has a member of largest weight in its expansion. -/
lemma exists_weight_eq_deg {x : A} (hx : x ≠ 0) :
    ∃ z, D.basis.repr x z ≠ 0 ∧ D.deg x = (S.weight z : WithBot ℕ) := by
  obtain ⟨z, hz, e⟩ := Finset.exists_mem_eq_sup (D.basis.repr x).support
    (by simpa [Finsupp.support_nonempty_iff] using hx) fun s : S.L => (S.weight s : WithBot ℕ)
  exact ⟨z, Finsupp.mem_support_iff.1 hz, e⟩

/-- An element leads on a set of generators when a member of largest weight in its expansion lies
in their monoid. -/
def InFace (F : Finset (ι → ℕ)) (x : A) : Prop :=
  ∃ z : S.L, (z : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) ∧ D.basis.repr x z ≠ 0 ∧
    D.deg x = (S.weight z : WithBot ℕ)

/-- The basis element at the sum of the generators of a face. -/
def faceElem {F : Finset (ι → ℕ)} (hF : S.IsFace F) : A :=
  D.basis ⟨∑ g ∈ F, g, hF.1.2⟩

/-- An element is negligible on a face when no multiple of it by a power of the element at the sum
of the generators leads on the face. -/
def Negligible {F : Finset (ι → ℕ)} (hF : S.IsFace F) (x : A) : Prop :=
  ∀ n, ¬ D.InFace F (D.faceElem hF ^ n * x)

variable {D} {F : Finset (ι → ℕ)}

/-- An element that leads on a face is not zero. -/
lemma InFace.ne_zero {x : A} (h : D.InFace F x) : x ≠ 0 := fun e => by
  obtain ⟨z, -, hz, -⟩ := h
  simp [e] at hz

/-- A basis element of the monoid of a face leads on it. -/
lemma inFace_basis {s : S.L} (hs : (s : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ))) :
    D.InFace F (D.basis s) :=
  ⟨s, hs, by simp, D.deg_basis s⟩

/-- The unit leads on every face. -/
lemma inFace_one : D.InFace F 1 := D.basis_zero ▸ inFace_basis (zero_mem _)

/-- An element that leads on the face is not negligible on it. -/
lemma InFace.not_negligible {hF : S.IsFace F} {x : A} (h : D.InFace F x) : ¬ D.Negligible hF x :=
  fun hx => hx 0 (by rwa [pow_zero, one_mul])

/-- Zero is negligible. -/
lemma negligible_zero {hF : S.IsFace F} : D.Negligible hF 0 := fun _ h => h.ne_zero (mul_zero _)

variable [Finite ι] (hF : S.IsFace F) (hd : Shape.rank F = S.dim)

include hF hd

/-- Products of elements that lead on a face lead on it, and their degrees add. -/
theorem InFace.mul {x y : A} (hx : D.InFace F x) (hy : D.InFace F y) :
    D.InFace F (x * y) ∧ D.deg (x * y) = D.deg x + D.deg y := by
  classical
  obtain ⟨p₀, hp₀, hxp, hdx⟩ := hx
  obtain ⟨q₀, hq₀, hyq, hdy⟩ := hy
  set X := (((D.basis.repr x).support.filter fun s : S.L => S.weight s = S.weight p₀).image
    Subtype.val).filter (· ∈ AddSubmonoid.closure (F : Set (ι → ℕ))) with hX
  set Y := (((D.basis.repr y).support.filter fun s : S.L => S.weight s = S.weight q₀).image
    Subtype.val).filter (· ∈ AddSubmonoid.closure (F : Set (ι → ℕ))) with hY
  obtain ⟨a, ha, c, hc, huniq⟩ := UniqueSums.uniqueAdd_of_nonempty (A := X) (B := Y)
    ⟨p₀, by simp [hX, hp₀, hxp]⟩ ⟨q₀, by simp [hY, hq₀, hyq]⟩
  simp only [hX, hY, mem_filter, mem_image] at ha hc
  obtain ⟨⟨p, ⟨hp, hpw⟩, rfl⟩, hpF⟩ := ha
  obtain ⟨⟨q, ⟨hq, hqw⟩, rfl⟩, hqF⟩ := hc
  let z : S.L := ⟨(p : ι → ℕ) + q, hF.1.mem (add_mem hpF hqF)⟩
  have hzw : S.weight z = S.weight p₀ + S.weight q₀ := by simp [z, hpw, hqw]
  have hval : D.basis.repr (x * y) z = D.basis.repr x p * D.basis.repr y q * D.twist p q := by
    rw [D.repr_mul_eq_top hdx.le hdy.le z hzw]
    have key : ∀ s ∈ (D.basis.repr x).support.filter fun s : S.L => S.weight s = S.weight p₀,
        ∀ t ∈ (D.basis.repr y).support.filter fun t : S.L => S.weight t = S.weight q₀,
        (s : ι → ℕ) + t = z → s = p ∧ t = q := by
      intro s hs t ht hst
      have hz : (s : ι → ℕ) + t ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) :=
        hst ▸ add_mem hpF hqF
      have hsF := hF.mem_of_add_mem_closure hd s.2 t.2 hz
      have htF := hF.mem_of_add_mem_closure hd t.2 s.2 (add_comm (s : ι → ℕ) t ▸ hz)
      have := huniq (mem_filter.2 ⟨mem_image_of_mem _ hs, hsF⟩)
        (mem_filter.2 ⟨mem_image_of_mem _ ht, htF⟩) hst
      exact ⟨Subtype.ext this.1, Subtype.ext this.2⟩
    rw [sum_eq_single_of_mem p (mem_filter.2 ⟨hp, hpw⟩), sum_eq_single_of_mem q
      (mem_filter.2 ⟨hq, hqw⟩), if_pos rfl]
    · exact fun t ht hne => if_neg fun e => hne (key p (mem_filter.2 ⟨hp, hpw⟩) t ht e).2
    · exact fun s hs hne => sum_eq_zero fun t ht => if_neg fun e => hne (key s hs t ht e).1
  have hne : D.basis.repr (x * y) z ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.1 hp) (Finsupp.mem_support_iff.1 hq))
      (D.twist_ne_zero _ _)
  have hdeg : D.deg (x * y) = D.deg x + D.deg y := by
    refine le_antisymm (D.deg_mul_le x y) ?_
    rw [hdx, hdy, ← Nat.cast_add, ← hzw]
    exact D.le_deg hne
  exact ⟨⟨z, add_mem hpF hqF, hne, by rw [hdeg, hdx, hdy, hzw, Nat.cast_add]⟩, hdeg⟩

/-- The powers of the element at the sum of the generators lead on the face. -/
theorem inFace_faceElem_pow (n : ℕ) :
    D.InFace F (D.faceElem hF ^ n) ∧
      D.deg (D.faceElem hF ^ n) = ((n * S.weight (∑ g ∈ F, g) : ℕ) : WithBot ℕ) := by
  induction n with
  | zero => simpa using ⟨inFace_one, D.deg_one⟩
  | succ n ih =>
    have h := InFace.mul hF hd ih.1 (inFace_basis (s := ⟨∑ g ∈ F, g, hF.1.2⟩)
      (sum_mem fun g hg => AddSubmonoid.subset_closure hg))
    rw [pow_succ]
    exact ⟨h.1, h.2.trans (by rw [ih.2, deg_basis, ← Nat.cast_add, Nat.succ_mul])⟩

/-- An element whose degree is not lowered by the element at the sum of the generators, on either
side, leads on the face. -/
theorem inFace_of_deg_le {x : A} (hx : x ≠ 0)
    (h : D.deg x + S.weight (∑ g ∈ F, g) ≤ D.deg (D.faceElem hF * x) ∨
      D.deg x + S.weight (∑ g ∈ F, g) ≤ D.deg (x * D.faceElem hF)) : D.InFace F x := by
  classical
  obtain ⟨y, -, hdx⟩ := D.exists_weight_eq_deg hx
  have hT : D.deg (D.faceElem hF) = (S.weight (∑ g ∈ F, g) : WithBot ℕ) := D.deg_basis _
  have key : ∀ (t s : S.L), (s : ι → ℕ) = ∑ g ∈ F, g → S.weight t = S.weight y →
      D.basis.repr x t ≠ 0 → (t : ι → ℕ) + s ∈ S.L → D.InFace F x := fun t s hs htw htx hL =>
    ⟨t, hF.mem_of_add_mem hd (S.subset_closure t.2) (hs ▸ hL), htx, by rw [hdx, htw]⟩
  have hsupp : ∀ s, s ∈ (D.basis.repr (D.faceElem hF)).support → (s : ι → ℕ) = ∑ g ∈ F, g := by
    intro s hs
    rw [Finsupp.mem_support_iff, faceElem, D.basis.repr_self, Finsupp.single_apply_ne_zero] at hs
    rw [hs.1]
  have hw : ∀ {v : A} {z : S.L}, D.deg v = (S.weight z : WithBot ℕ) →
      D.deg x + S.weight (∑ g ∈ F, g) ≤ D.deg v → D.deg v ≤ D.deg x + S.weight (∑ g ∈ F, g) →
      S.weight z = S.weight y + S.weight (∑ g ∈ F, g) := fun {v z} hv h1 h2 => by
    rw [hdx, ← Nat.cast_add, hv, Nat.cast_le] at h1 h2
    omega
  rcases h with h | h
  · have hne : D.faceElem hF * x ≠ 0 := fun e => by
      rw [e, D.deg_eq_bot.2 rfl, hdx, ← Nat.cast_add, le_bot_iff] at h
      exact WithBot.natCast_ne_bot _ h
    obtain ⟨z, hz, hdz⟩ := D.exists_weight_eq_deg hne
    have hzw := hw hdz h ((D.deg_mul_le _ _).trans (by rw [hT, add_comm]))
    rw [D.repr_mul_eq_top hT.le hdx.le z (by omega)] at hz
    obtain ⟨s, hs, hz⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨t, ht, hz⟩ := exists_ne_zero_of_sum_ne_zero hz
    refine key t s (hsupp s (mem_filter.1 hs).1) (mem_filter.1 ht).2
      (Finsupp.mem_support_iff.1 (mem_filter.1 ht).1) ?_
    rw [add_comm, (ite_ne_right_iff.1 hz).1]
    exact z.2
  · have hne : x * D.faceElem hF ≠ 0 := fun e => by
      rw [e, D.deg_eq_bot.2 rfl, hdx, ← Nat.cast_add, le_bot_iff] at h
      exact WithBot.natCast_ne_bot _ h
    obtain ⟨z, hz, hdz⟩ := D.exists_weight_eq_deg hne
    have hzw := hw hdz h ((D.deg_mul_le _ _).trans (by rw [hT]))
    rw [D.repr_mul_eq_top hdx.le hT.le z hzw] at hz
    obtain ⟨t, ht, hz⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨s, hs, hz⟩ := exists_ne_zero_of_sum_ne_zero hz
    refine key t s (hsupp s (mem_filter.1 hs).1) (mem_filter.1 ht).2
      (Finsupp.mem_support_iff.1 (mem_filter.1 ht).1) ?_
    rw [(ite_ne_right_iff.1 hz).1]
    exact z.2

/-- A sequence obtained by repeated multiplication by the element at the sum of the generators,
on one side, whose degree keeps up with the multiples of the weight up to a constant reaches an
element that leads on the face. -/
theorem exists_inFace_of_le_deg (f : ℕ → A)
    (hf : (∀ n, f (n + 1) = D.faceElem hF * f n) ∨ ∀ n, f (n + 1) = f n * D.faceElem hF)
    {M : WithBot ℕ} (hM : ∀ n, ((n * S.weight (∑ g ∈ F, g) : ℕ) : WithBot ℕ) ≤ D.deg (f n) + M) :
    ∃ n, D.InFace F (f n) := by
  by_contra! hno
  have hne : ∀ n, f n ≠ 0 := fun n e => by
    have h := hM n
    rw [e, D.deg_eq_bot.2 rfl, WithBot.bot_add, le_bot_iff] at h
    exact WithBot.natCast_ne_bot _ h
  choose p hp hpd using fun n => D.exists_weight_eq_deg (hne n)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = m := by
    refine (WithBot.ne_bot_iff_exists.1 fun (e : M = ⊥) => ?_).imp fun m hm => hm.symm
    have h := hM 0
    rw [e, WithBot.add_bot, le_bot_iff] at h
    exact WithBot.natCast_ne_bot _ h
  have hstep : ∀ n, S.weight (p (n + 1)) + 1 ≤ S.weight (p n) + S.weight (∑ g ∈ F, g) := by
    intro n
    by_contra hlt
    refine hno n (inFace_of_deg_le hF hd (hne n) ?_)
    rcases hf with e | e
    · refine Or.inl ?_
      rw [← e, hpd, hpd, ← Nat.cast_add, Nat.cast_le]
      omega
    · refine Or.inr ?_
      rw [← e, hpd, hpd, ← Nat.cast_add, Nat.cast_le]
      omega
  have hlin : ∀ n, S.weight (p n) + n ≤ S.weight (p 0) + n * S.weight (∑ g ∈ F, g) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hstep n
      rw [Nat.succ_mul]
      omega
  have h1 := hlin (S.weight (p 0) + m + 1)
  have h2 := hM (S.weight (p 0) + m + 1)
  rw [hpd, ← Nat.cast_add, Nat.cast_le] at h2
  omega

/-- If a product with a left factor leads on the face after multiplying by powers, so does some
multiple of the right factor on the right. -/
theorem exists_inFace_mul_pow {a x : A} {j : ℕ} (h : D.InFace F (a * x * D.faceElem hF ^ j)) :
    ∃ n, D.InFace F (x * D.faceElem hF ^ n) := by
  refine (exists_inFace_of_le_deg hF hd (fun n => x * D.faceElem hF ^ (j + n))
    (Or.inr fun n => by rw [← add_assoc, pow_succ, mul_assoc]) (M := D.deg a) fun n => ?_).elim
    fun n hn => ⟨_, hn⟩
  have e : a * x * D.faceElem hF ^ j * D.faceElem hF ^ n = a * (x * D.faceElem hF ^ (j + n)) := by
    rw [pow_add]; simp only [mul_assoc]
  refine le_trans ?_ ((D.deg_mul_le a (x * D.faceElem hF ^ (j + n))).trans (add_comm _ _).le)
  rw [← e, (InFace.mul hF hd h (inFace_faceElem_pow hF hd n).1).2,
    (inFace_faceElem_pow hF hd n).2]
  obtain ⟨z, -, -, hz⟩ := h
  rw [hz, ← Nat.cast_add, Nat.cast_le]
  exact Nat.le_add_left _ _

/-- If a product with a right factor leads on the face after multiplying by powers, so does some
multiple of the left factor on the left. -/
theorem exists_inFace_pow_mul {a x : A} {i : ℕ} (h : D.InFace F (D.faceElem hF ^ i * x * a)) :
    ∃ n, D.InFace F (D.faceElem hF ^ n * x) := by
  refine (exists_inFace_of_le_deg hF hd (fun n => D.faceElem hF ^ (n + i) * x)
    (Or.inl fun n => by rw [add_right_comm, pow_succ', mul_assoc]) (M := D.deg a) fun n => ?_).elim
    fun n hn => ⟨_, hn⟩
  have e : D.faceElem hF ^ n * (D.faceElem hF ^ i * x * a) = D.faceElem hF ^ (n + i) * x * a := by
    rw [pow_add]; simp only [mul_assoc]
  refine le_trans ?_ (D.deg_mul_le (D.faceElem hF ^ (n + i) * x) a)
  rw [← e, (InFace.mul hF hd (inFace_faceElem_pow hF hd n).1 h).2,
    (inFace_faceElem_pow hF hd n).2]
  obtain ⟨z, -, -, hz⟩ := h
  rw [hz, ← Nat.cast_add, Nat.cast_le]
  exact Nat.le_add_right _ _

/-- Negligible elements absorb factors on the left. -/
theorem Negligible.mul_left {x : A} (hx : D.Negligible hF x) (a : A) :
    D.Negligible hF (a * x) := fun n hn => by
  obtain ⟨j, hj⟩ := exists_inFace_mul_pow hF hd (a := D.faceElem hF ^ n * a) (j := 0) (x := x)
    (by rw [pow_zero, mul_one, mul_assoc]; exact hn)
  obtain ⟨i, hi⟩ := exists_inFace_pow_mul hF hd (a := D.faceElem hF ^ j) (i := 0) (x := x)
    (by rwa [pow_zero, one_mul])
  exact hx i hi

/-- Negligible elements absorb factors on the right. -/
theorem Negligible.mul_right {x : A} (hx : D.Negligible hF x) (a : A) :
    D.Negligible hF (x * a) := fun n hn => by
  obtain ⟨i, hi⟩ := exists_inFace_pow_mul hF hd (a := a) (i := n) (x := x)
    (by rw [mul_assoc]; exact hn)
  exact hx i hi

/-- A sum of negligible elements is negligible. -/
theorem Negligible.add {x y : A} (hx : D.Negligible hF x) (hy : D.Negligible hF y) :
    D.Negligible hF (x + y) := fun i hi => by
  set w := S.weight (∑ g ∈ F, g) with hw
  obtain ⟨z, hzF, hz, hzd⟩ := hi
  -- the degrees of the multiples of the sum grow with the multiples of the weight
  have hgrow : ∀ n, ((n * w : ℕ) : WithBot ℕ) ≤ D.deg (D.faceElem hF ^ (n + i) * (x + y)) := by
    intro n
    rw [pow_add, mul_assoc,
      (InFace.mul hF hd (inFace_faceElem_pow hF hd n).1 ⟨z, hzF, hz, hzd⟩).2,
      (inFace_faceElem_pow hF hd n).2, hzd, ← Nat.cast_add, Nat.cast_le]
    exact Nat.le_add_right _ _
  have hdrop : ∀ v, D.Negligible hF v →
      ∃ N, ∀ n, N ≤ n → D.deg (D.faceElem hF ^ (n + i) * v) < ((n * w : ℕ) : WithBot ℕ) := by
    intro v hv
    by_contra! hc
    choose n hn hge using hc
    refine (exists_inFace_of_le_deg hF hd (fun n => D.faceElem hF ^ (n + i) * v)
      (Or.inl fun n => by rw [add_right_comm, pow_succ', mul_assoc]) (M := 0)
      fun l => ?_).elim fun m hm => hv _ hm
    -- later degrees bound the earlier ones
    have hle : ((n l * w : ℕ) : WithBot ℕ) ≤
        (((n l - l) * w : ℕ) : WithBot ℕ) + D.deg (D.faceElem hF ^ (l + i) * v) := by
      refine (hge l).trans ?_
      have := hn l
      rw [show n l + i = (n l - l) + (l + i) by omega, pow_add, mul_assoc,
        ← (inFace_faceElem_pow (D := D) hF hd (n l - l)).2]
      exact D.deg_mul_le _ _
    rw [show n l * w = (n l - l) * w + l * w by rw [← add_mul, Nat.sub_add_cancel (hn l)],
      Nat.cast_add] at hle
    simpa [hw] using WithBot.le_of_add_le_add_left (WithBot.natCast_ne_bot _) hle
  obtain ⟨N, hN⟩ := hdrop x hx
  obtain ⟨N', hN'⟩ := hdrop y hy
  refine (hgrow (N + N')).not_gt ?_
  rw [mul_add]
  exact lt_of_le_of_lt (D.deg_add_le _ _)
    (max_lt (hN _ (Nat.le_add_right _ _)) (hN' _ (Nat.le_add_left _ _)))

/-- A product of elements that are not negligible is not negligible. -/
theorem not_negligible_mul {x y : A} (hx : ¬ D.Negligible hF x) (hy : ¬ D.Negligible hF y) :
    ¬ D.Negligible hF (x * y) := by
  simp only [Negligible, not_forall, not_not] at hx hy
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨n, hn⟩ := exists_inFace_mul_pow hF hd (a := D.faceElem hF ^ j) (j := 0) (x := y)
    (by rwa [pow_zero, mul_one])
  intro hxy
  have h := (InFace.mul hF hd hi hn).1
  obtain ⟨m, hm⟩ := exists_inFace_pow_mul hF hd (a := D.faceElem hF ^ n) (i := i) (x := x * y)
    (by simpa only [mul_assoc] using h)
  exact hxy m hm

end Data

end Canon.StandardFaces
