import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Pi

/-!
# A calculus of local operators on words

The free module on the words in an alphabet `I` is the monoid algebra of the free monoid, so
that concatenation of words is its product.  A linear operator can be applied to a block of
consecutive letters of each word; this file proves that such local operators on disjoint blocks
commute, and computes nested families of pair insertions and pair contractions.  It is the
algebra behind the evaluation of planar tangles on tensors.
-/

open MonoidAlgebra

namespace PlanarAlgebraB.WordCalc

variable (K : Type*) [CommRing K] (I : Type*)

/-- Noncommutative polynomials in the letters of `I`: the free `K`-module on words. -/
abbrev W := MonoidAlgebra K (FreeMonoid I)

variable {K I}

/-- A word, as a basis element. -/
noncomputable def wd (w : List I) : W K I := MonoidAlgebra.single (FreeMonoid.ofList w) 1

/-- The word of a concatenation is the product of the words. -/
theorem wd_append (u v : List I) : (wd (u ++ v) : W K I) = wd u * wd v := by
  simp [wd, MonoidAlgebra.single_mul_single, FreeMonoid.ofList_append]

/-- The empty word is the unit. -/
theorem wd_nil : (wd [] : W K I) = 1 := rfl

/-- A word is the word of its first letter times the word of the remaining letters. -/
theorem wd_cons (c : I) (v : List I) : (wd (c :: v) : W K I) = wd [c] * wd v := by
  rw [← wd_append]; rfl

/-- A multiple of a basis element of the monoid algebra is that multiple of the word. -/
theorem single_eq_smul_wd (v : FreeMonoid I) (c : K) :
    (MonoidAlgebra.single v c : W K I) = c • wd (FreeMonoid.toList v) := by
  simp [wd, MonoidAlgebra.smul_single]

/-- Linear maps out of the word module agree if they agree on words. -/
theorem ext_wd {M : Type*} [AddCommMonoid M] [Module K M] {F G : W K I →ₗ[K] M}
    (h : ∀ w : List I, F (wd w) = G (wd w)) : F = G := by
  apply (MonoidAlgebra.basis (FreeMonoid I) K).ext
  intro w
  simpa [wd] using h (FreeMonoid.toList w)

/-- Induction on the word module: a property that holds for `0`, is stable under sums and holds
for the scalar multiples of words holds for every element. -/
theorem induction_wd {motive : W K I → Prop} (x : W K I) (zero : motive 0)
    (add : ∀ f g, motive f → motive g → motive (f + g))
    (smul_wd : ∀ (c : K) (w : List I), motive (c • wd w)) : motive x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact zero
  | add f g hf hg => exact add f g hf hg
  | single a b => rw [single_eq_smul_wd]; exact smul_wd _ _

/-- The coefficient of a word. -/
noncomputable def cf (w : List I) (x : W K I) : K := x.coeff (FreeMonoid.ofList w)

/-- The coefficient of a word is additive. -/
theorem cf_add (w : List I) (x y : W K I) : cf w (x + y) = cf w x + cf w y := by
  simp [cf]

/-- The coefficient of a word commutes with multiplication by scalars. -/
theorem cf_smul (w : List I) (c : K) (x : W K I) : cf w (c • x) = c * cf w x := by
  simp [cf]

/-- The coefficients of `0` vanish. -/
theorem cf_zero (w : List I) : cf w (0 : W K I) = 0 := by
  simp [cf]

/-- The coefficient of a word in a finite sum is the sum of the coefficients. -/
theorem cf_sum {ι : Type*} (s : Finset ι) (f : ι → W K I) (w : List I) :
    cf w (∑ i ∈ s, f i) = ∑ i ∈ s, cf w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cf_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cf_add, ih]

/-- The coefficient of `w` in the word `v` is `1` if `v = w` and `0` otherwise. -/
theorem cf_wd [DecidableEq I] (w v : List I) : cf w (wd v : W K I) = if v = w then 1 else 0 := by
  by_cases h : v = w
  · subst h
    simp [cf, wd]
  · rw [if_neg h]
    simp only [cf, wd, MonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne' h

variable (K I) in
/-- The span of the words of length `d`. -/
noncomputable def Deg (d : ℕ) : Submodule K (W K I) :=
  Submodule.span K {x | ∃ w : List I, w.length = d ∧ x = wd w}

/-- A word lies in the span of the words of its length. -/
theorem wd_mem_Deg (w : List I) : (wd w : W K I) ∈ Deg K I w.length :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- A word of length `d` lies in the span of the words of length `d`. -/
theorem wd_mem_Deg' {w : List I} {d : ℕ} (h : w.length = d) : (wd w : W K I) ∈ Deg K I d :=
  h ▸ wd_mem_Deg w

/-- The unit lies in the span of the words of length `0`. -/
theorem one_mem_Deg : (1 : W K I) ∈ Deg K I 0 := wd_mem_Deg' (w := []) rfl

/-- The product of combinations of words of lengths `d` and `e` is a combination of words of
length `d + e`. -/
theorem mul_mem_Deg {d e : ℕ} {x y : W K I} (hx : x ∈ Deg K I d) (hy : y ∈ Deg K I e) :
    x * y ∈ Deg K I (d + e) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      rw [← wd_append]
      exact wd_mem_Deg' (by simp [hu, hv])
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- An operator that sends words of length `m` to combinations of words of length `m'`. -/
def MapsDeg (F : W K I →ₗ[K] W K I) (m m' : ℕ) : Prop :=
  ∀ w : List I, w.length = m → F (wd w) ∈ Deg K I m'

/-- An operator that sends words of length `m` to combinations of words of length `m'` sends
every combination of words of length `m` to a combination of words of length `m'`. -/
theorem MapsDeg.map_mem {F : W K I →ₗ[K] W K I} {m m' : ℕ} (hF : MapsDeg F m m') {x : W K I}
    (hx : x ∈ Deg K I m) : F x ∈ Deg K I m' := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨w, hw, rfl⟩ := hx; exact hF w hw
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- If `F` sends words of length `m` to combinations of words of length `m'`, and `G` those of
length `m'` to combinations of words of length `m''`, then `G ∘ₗ F` sends words of length `m` to
combinations of words of length `m''`. -/
theorem MapsDeg.comp {F G : W K I →ₗ[K] W K I} {m m' m'' : ℕ} (hG : MapsDeg G m' m'')
    (hF : MapsDeg F m m') : MapsDeg (G ∘ₗ F) m m'' :=
  fun w hw => hG.map_mem (hF w hw)

/-- The identity sends words of length `m` to words of length `m`. -/
theorem MapsDeg.id (m : ℕ) : MapsDeg (LinearMap.id : W K I →ₗ[K] W K I) m m :=
  fun _ hw => wd_mem_Deg' hw

/-- The operator `F` applied to the `m` letters that follow the first `a` letters of a word;
words with fewer than `a + m` letters are sent to zero. -/
noncomputable def locAt (a m : ℕ) (F : W K I →ₗ[K] W K I) : W K I →ₗ[K] W K I :=
  (MonoidAlgebra.basis (FreeMonoid I) K).constr K fun w =>
    if a + m ≤ w.toList.length then
      wd (w.toList.take a) * F (wd ((w.toList.drop a).take m)) * wd (w.toList.drop (a + m))
    else 0

/-- The local operator on a word: `F` is applied to the `m` letters that follow the first `a`
letters, and a word with fewer than `a + m` letters is sent to `0`. -/
theorem locAt_wd (a m : ℕ) (F : W K I →ₗ[K] W K I) (w : List I) :
    locAt a m F (wd w) = if a + m ≤ w.length then
      wd (w.take a) * F (wd ((w.drop a).take m)) * wd (w.drop (a + m)) else 0 := by
  have : (wd w : W K I) = MonoidAlgebra.basis (FreeMonoid I) K (FreeMonoid.ofList w) := by
    simp [wd]
  rw [locAt, this, Module.Basis.constr_basis]
  rfl

/-- The local operator on a product of three words, the first of length `a` and the second of
length `m`: `F` is applied to the second word. -/
theorem locAt_wd_mul (a m : ℕ) (F : W K I →ₗ[K] W K I) (u v t : List I)
    (hu : u.length = a) (hv : v.length = m) :
    locAt a m F (wd u * wd v * wd t) = wd u * F (wd v) * wd t := by
  rw [← wd_append, ← wd_append, locAt_wd]
  have h1 : a + m ≤ (u ++ v ++ t).length := by simp [hu, hv]
  rw [if_pos h1]
  have h2 : (u ++ v ++ t).take a = u := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have h3 : ((u ++ v ++ t).drop a).take m = v := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have h4 : (u ++ v ++ t).drop (a + m) = t := by
    have : a + m = (u ++ v).length := by simp [hu, hv]
    rw [this, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
  rw [h2, h3, h4]

/-- The local operator on a product of a block of `a` letters, a block of `m` letters, and
anything. -/
theorem locAt_mul (a m : ℕ) (F : W K I →ₗ[K] W K I) {U X : W K I} (hU : U ∈ Deg K I a)
    (hX : X ∈ Deg K I m) (T : W K I) : locAt a m F (U * X * T) = U * F X * T := by
  induction hU using Submodule.span_induction with
  | mem U hU =>
    obtain ⟨u, hu, rfl⟩ := hU
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨v, hv, rfl⟩ := hX
      induction T using induction_wd with
      | zero => simp
      | add f g hf hg => simp only [mul_add, map_add, hf, hg]
      | smul_wd c t =>
        simp only [mul_smul_comm, map_smul, locAt_wd_mul a m F u v t hu hv]
    | zero => simp
    | add y z _ _ hy hz => simp only [mul_add, add_mul, map_add, hy, hz]
    | smul c y _ hy => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hy]
  | zero => simp
  | add x z _ _ hx hz => simp only [add_mul, map_add, hx, hz]
  | smul c x _ hx => simp only [smul_mul_assoc, map_smul, hx]

/-- A local operator kills words that are too short. -/
theorem locAt_of_lt (a m : ℕ) (F : W K I →ₗ[K] W K I) {e : ℕ} (he : e < a + m) {x : W K I}
    (hx : x ∈ Deg K I e) : locAt a m F x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [locAt_wd, if_neg (by omega)]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- Every word with at least `a + m` letters splits into blocks of `a` and `m` letters and a
rest. -/
theorem exists_split (a m : ℕ) (w : List I) (hw : a + m ≤ w.length) :
    ∃ u v t : List I, u.length = a ∧ v.length = m ∧ w = u ++ v ++ t :=
  ⟨w.take a, (w.drop a).take m, w.drop (a + m), by simp; omega, by simp; omega, by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]⟩

/-- If `F` sends words of length `m` to combinations of words of length `m'`, then `F` applied
after the first `a` letters sends words of length `a + m + r` to combinations of words of length
`a + m' + r`. -/
theorem MapsDeg.locAt {F : W K I →ₗ[K] W K I} {m m' : ℕ} (hF : MapsDeg F m m') (a r : ℕ) :
    MapsDeg (locAt a m F) (a + m + r) (a + m' + r) := by
  intro w hw
  obtain ⟨u, v, t, hu, hv, rfl⟩ := exists_split a m w (by omega)
  rw [wd_append, wd_append, locAt_wd_mul a m F u v t hu hv]
  refine mul_mem_Deg (mul_mem_Deg (wd_mem_Deg' hu) (hF v hv)) (wd_mem_Deg' ?_)
  simp at hw; omega

/-- Left multiplication by a word shifts the position of a local operator. -/
theorem locAt_wd_mul_left (a m : ℕ) (F : W K I →ₗ[K] W K I) (u : List I) (x : W K I) :
    locAt (u.length + a) m F (wd u * x) = wd u * locAt a m F x := by
  induction x using induction_wd with
  | zero => simp
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | smul_wd c w =>
    simp only [mul_smul_comm, map_smul]
    congr 1
    by_cases h : a + m ≤ w.length
    · obtain ⟨p, v, t, hp, hv, rfl⟩ := exists_split a m w h
      have e1 : (wd u * wd (p ++ v ++ t) : W K I) = wd (u ++ p) * wd v * wd t := by
        simp only [wd_append, mul_assoc]
      have e2 : (wd (p ++ v ++ t) : W K I) = wd p * wd v * wd t := by
        simp only [wd_append]
      rw [e1, locAt_wd_mul _ m F (u ++ p) v t (by simp [hp]) hv, e2,
        locAt_wd_mul a m F p v t hp hv]
      simp only [wd_append, mul_assoc]
    · rw [← wd_append, locAt_wd, locAt_wd, if_neg h, if_neg (by simp; omega), mul_zero]

/-- Right multiplication passes through a local operator on words that are long enough. -/
theorem locAt_mul_right (a m : ℕ) (F : W K I →ₗ[K] W K I) {e : ℕ} (he : a + m ≤ e) {x : W K I}
    (hx : x ∈ Deg K I e) (T : W K I) : locAt a m F (x * T) = locAt a m F x * T := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨p, v, t, hp, hv, rfl⟩ := exists_split a m w (by omega)
    have e1 : (wd (p ++ v ++ t) * T : W K I) = wd p * wd v * (wd t * T) := by
      simp only [wd_append, mul_assoc]
    have e2 : (wd (p ++ v ++ t) : W K I) = wd p * wd v * wd t := by
      simp only [wd_append]
    rw [e1, locAt_mul a m F (wd_mem_Deg' hp) (wd_mem_Deg' hv), e2,
      locAt_wd_mul a m F p v t hp hv]
    simp only [mul_assoc]
  | zero => simp
  | add y z _ _ hy hz => simp only [add_mul, map_add, hy, hz]
  | smul c y _ hy => simp only [smul_mul_assoc, map_smul, hy]

/-- The interchange law: local operators on disjoint blocks commute. -/
theorem locAt_interchange {F : W K I →ₗ[K] W K I} {p p' : ℕ} (hF : MapsDeg F p p')
    (G : W K I →ₗ[K] W K I) (q a d : ℕ) :
    locAt a p F ∘ₗ locAt (a + p + d) q G = locAt (a + p' + d) q G ∘ₗ locAt a p F := by
  apply ext_wd
  intro w
  simp only [LinearMap.comp_apply]
  by_cases h : a + p + d + q ≤ w.length
  · obtain ⟨r, x, z, hr, hx, rfl⟩ := exists_split (a + p + d) q w h
    obtain ⟨u, v, s, hu, hv, rfl⟩ := exists_split a p r (by omega)
    have hs : s.length = d := by simp at hr; omega
    have e1 : (wd (u ++ v ++ s ++ x ++ z) : W K I) = wd (u ++ v ++ s) * wd x * wd z := by
      simp only [wd_append, mul_assoc]
    have e2 : (wd (u ++ v ++ s ++ x ++ z) : W K I) = wd u * wd v * wd (s ++ x ++ z) := by
      simp only [wd_append, mul_assoc]
    have e3 : (wd (u ++ v ++ s) * G (wd x) * wd z : W K I) =
        wd u * wd v * (wd s * G (wd x) * wd z) := by
      simp only [wd_append, mul_assoc]
    have e4 : (wd u * F (wd v) * wd (s ++ x ++ z) : W K I) =
        (wd u * F (wd v) * wd s) * wd x * wd z := by
      simp only [wd_append, mul_assoc]
    have L : locAt a p F (locAt (a + p + d) q G (wd (u ++ v ++ s ++ x ++ z))) =
        wd u * F (wd v) * (wd s * G (wd x) * wd z) := by
      rw [e1, locAt_wd_mul _ _ _ _ _ _ hr hx, e3,
        locAt_mul a p F (wd_mem_Deg' hu) (wd_mem_Deg' hv)]
    have R : locAt (a + p' + d) q G (locAt a p F (wd (u ++ v ++ s ++ x ++ z))) =
        (wd u * F (wd v) * wd s) * G (wd x) * wd z := by
      rw [e2, locAt_wd_mul _ _ _ _ _ _ hu hv, e4,
        locAt_mul _ q G (mul_mem_Deg (mul_mem_Deg (wd_mem_Deg' hu) (hF v hv)) (wd_mem_Deg' hs))
        (wd_mem_Deg' hx)]
    rw [L, R]
    simp only [mul_assoc]
  · rw [locAt_of_lt (a + p + d) q G (by omega) (wd_mem_Deg w), map_zero]
    by_cases h' : a + p ≤ w.length
    · have := (hF.locAt a (w.length - (a + p))) w (by omega)
      rw [locAt_of_lt _ q G (by omega) this]
    · rw [locAt_of_lt a p F (by omega) (wd_mem_Deg w), map_zero]


/-- Two local operators agree when the operators agree on the words of length `m`. -/
theorem locAt_congr (a m : ℕ) {F F' : W K I →ₗ[K] W K I}
    (h : ∀ v : List I, v.length = m → F (wd v) = F' (wd v)) : locAt a m F = locAt a m F' := by
  apply ext_wd
  intro w
  rw [locAt_wd, locAt_wd]
  split_ifs with hw
  · rw [h _ (by simp; omega)]
  · rfl

/-- A local operator is additive in the operator applied. -/
theorem locAt_add (a m : ℕ) (F F' : W K I →ₗ[K] W K I) :
    locAt a m (F + F') = locAt a m F + locAt a m F' := by
  apply ext_wd
  intro w
  rw [LinearMap.add_apply, locAt_wd, locAt_wd, locAt_wd]
  split_ifs
  · rw [LinearMap.add_apply, mul_add, add_mul]
  · rw [add_zero]

/-- A local operator is homogeneous in the operator applied. -/
theorem locAt_smul (a m : ℕ) (c : K) (F : W K I →ₗ[K] W K I) :
    locAt a m (c • F) = c • locAt a m F := by
  apply ext_wd
  intro w
  rw [LinearMap.smul_apply, locAt_wd, locAt_wd]
  split_ifs
  · rw [LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc]
  · rw [smul_zero]

section Pieces

variable [Fintype I] [DecidableEq I]

/-- The sum of all doubled letters. -/
noncomputable def pairElt : W K I := ∑ c : I, wd [c, c]

omit [DecidableEq I] in
/-- The sum of all doubled letters is a combination of words of length `2`. -/
theorem pairElt_mem_Deg : (pairElt : W K I) ∈ Deg K I 2 :=
  Submodule.sum_mem _ fun _ _ => wd_mem_Deg' rfl

/-- Insertion of a pair of equal letters, summed over the letter: the operator of a string with
both ends on the upper side. -/
noncomputable def cupOp : W K I →ₗ[K] W K I := LinearMap.mulRight K pairElt

omit [DecidableEq I] in
/-- The insertion of a pair sends the empty word to the sum of all doubled letters. -/
theorem cupOp_one : cupOp (1 : W K I) = pairElt := by simp [cupOp]

omit [DecidableEq I] in
/-- The insertion of a pair sends the empty word to a combination of words of length `2`. -/
theorem mapsDeg_cupOp : MapsDeg (cupOp : W K I →ₗ[K] W K I) 0 2 := by
  intro w hw
  have : w = [] := List.length_eq_zero_iff.mp hw
  subst this
  rw [wd_nil, cupOp_one]
  exact pairElt_mem_Deg

/-- Contraction of two letters: a word of two equal letters goes to the empty word, every other
word to zero; the operator of a string with both ends on the lower side. -/
noncomputable def capOp : W K I →ₗ[K] W K I :=
  (MonoidAlgebra.basis (FreeMonoid I) K).constr K fun w =>
    match w.toList with
    | [c, d] => if c = d then 1 else 0
    | _ => 0

omit [Fintype I] in
/-- The contraction on a word: a word of two equal letters goes to the unit, and every other word
to `0`. -/
theorem capOp_wd (w : List I) : (capOp (wd w) : W K I) =
    match w with
    | [c, d] => if c = d then 1 else 0
    | _ => 0 := by
  have : (wd w : W K I) = MonoidAlgebra.basis (FreeMonoid I) K (FreeMonoid.ofList w) := by
    simp [wd]
  rw [capOp, this, Module.Basis.constr_basis]
  rfl

omit [Fintype I] in
/-- The contraction of a word of two letters is `1` if the letters are equal and `0` otherwise. -/
theorem capOp_wd_pair (c d : I) : (capOp (wd [c, d]) : W K I) = if c = d then 1 else 0 := by
  rw [capOp_wd]

omit [Fintype I] in
/-- The contraction sends words of length `2` to multiples of the empty word. -/
theorem mapsDeg_capOp : MapsDeg (capOp : W K I →ₗ[K] W K I) 2 0 := by
  intro w hw
  match w, hw with
  | [c, d], _ =>
    rw [capOp_wd_pair]
    split_ifs
    · exact one_mem_Deg
    · exact zero_mem _

/-- The first zigzag: a pair inserted after a letter and contracted with it. -/
theorem snake_left (i : ℕ) {e : ℕ} (he : i + 1 ≤ e) {x : W K I} (hx : x ∈ Deg K I e) :
    locAt i 2 capOp (locAt (i + 1) 0 cupOp x) = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨u, v, t, hu, hv, rfl⟩ := exists_split i 1 w (by omega)
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hv
    have e1 : (wd (u ++ [c] ++ t) : W K I) = wd (u ++ [c]) * 1 * wd t := by
      simp only [wd_append, mul_one]
    rw [e1, locAt_mul (i + 1) 0 cupOp (wd_mem_Deg' (by simp [hu])) one_mem_Deg, cupOp_one,
      pairElt, Finset.mul_sum, Finset.sum_mul, map_sum]
    have e3 : ∀ d : I, locAt i 2 capOp (wd (u ++ [c]) * wd [d, d] * wd t : W K I) =
        if c = d then wd u * wd ([d] ++ t) else 0 := by
      intro d
      have e2 : (wd (u ++ [c]) * wd [d, d] * wd t : W K I) =
          wd u * wd [c, d] * wd ([d] ++ t) := by
        simp only [← wd_append]
        congr 1
        simp
      rw [e2, locAt_wd_mul i 2 capOp u [c, d] ([d] ++ t) hu rfl, capOp_wd_pair]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun d _ => e3 d, Finset.sum_ite_eq, if_pos (Finset.mem_univ c)]
    simp only [wd_append, mul_assoc, mul_one]
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul c y _ hy => simp only [map_smul, hy]

/-- The second zigzag: a pair inserted before a letter and contracted with it. -/
theorem snake_right (i : ℕ) {e : ℕ} (he : i + 1 ≤ e) {x : W K I} (hx : x ∈ Deg K I e) :
    locAt (i + 1) 2 capOp (locAt i 0 cupOp x) = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨u, v, t, hu, hv, rfl⟩ := exists_split i 1 w (by omega)
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hv
    have e1 : (wd (u ++ [c] ++ t) : W K I) = wd u * 1 * wd ([c] ++ t) := by
      simp only [wd_append, mul_one, mul_assoc]
    rw [e1, locAt_mul i 0 cupOp (wd_mem_Deg' hu) one_mem_Deg, cupOp_one,
      pairElt, Finset.mul_sum, Finset.sum_mul, map_sum]
    have e3 : ∀ d : I, locAt (i + 1) 2 capOp (wd u * wd [d, d] * wd ([c] ++ t) : W K I) =
        if c = d then wd (u ++ [d]) * wd t else 0 := by
      intro d
      have e2 : (wd u * wd [d, d] * wd ([c] ++ t) : W K I) =
          wd (u ++ [d]) * wd [d, c] * wd t := by
        simp only [← wd_append]
        congr 1
        simp
      rw [e2, locAt_wd_mul (i + 1) 2 capOp (u ++ [d]) [d, c] t (by simp [hu]) rfl,
        capOp_wd_pair]
      by_cases h : c = d
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h)]; simp
    rw [Finset.sum_congr rfl fun d _ => e3 d, Finset.sum_ite_eq, if_pos (Finset.mem_univ c)]
    simp only [wd_append, mul_assoc, mul_one]
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul c y _ hy => simp only [map_smul, hy]

end Pieces

section Matrices

variable [Fintype I] [DecidableEq I]

/-- The coefficient of a word, as a linear functional. -/
noncomputable def cfL (w : List I) : W K I →ₗ[K] K where
  toFun := cf w
  map_add' := cf_add w
  map_smul' c x := by simp [cf_smul]

omit [Fintype I] [DecidableEq I] in
/-- The coefficient functional of a word takes the coefficient of that word. -/
theorem cfL_apply (w : List I) (x : W K I) : cfL w x = cf w x := rfl

omit [Fintype I] in
/-- The coefficient of the word of the colouring `α` in the word of the colouring `β` is `1` if
`α = β` and `0` otherwise. -/
theorem cf_wd_ofFn {d : ℕ} (α β : Fin d → I) :
    cf (List.ofFn α) (wd (List.ofFn β) : W K I) = if α = β then 1 else 0 := by
  rw [cf_wd]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (List.ofFn_injective h').symm

omit [Fintype I] [DecidableEq I] in
/-- A word of length `d` is the list of values of a colouring of `d` points. -/
theorem exists_ofFn_of_length {w : List I} {d : ℕ} (h : w.length = d) :
    ∃ α : Fin d → I, w = List.ofFn α := by
  subst h
  exact ⟨w.get, (List.ofFn_get w).symm⟩

/-- A combination of words of length `d` is the sum of its coefficients times the words. -/
theorem Deg_expand {d : ℕ} {x : W K I} (hx : x ∈ Deg K I d) :
    x = ∑ α : Fin d → I, cf (List.ofFn α) x • wd (List.ofFn α) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨β, rfl⟩ := exists_ofFn_of_length hw
    rw [Finset.sum_eq_single β]
    · rw [cf_wd_ofFn, if_pos rfl, one_smul]
    · intro α _ hα
      rw [cf_wd_ofFn, if_neg hα, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  | zero => simp [cf_zero]
  | add y z _ _ hy hz =>
    simp only [cf_add, add_smul, Finset.sum_add_distrib]
    rw [← hy, ← hz]
  | smul c y _ hy =>
    simp only [cf_smul, mul_smul]
    rw [← Finset.smul_sum, ← hy]

/-- The operator of a rectangular matrix whose rows and columns are indexed by colourings:
a word of length `b` is read as a column index, and sent to the combination of the words of
length `a` given by that column. -/
noncomputable def matOp {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K) :
    W K I →ₗ[K] W K I :=
  ∑ α : Fin a → I, ∑ β : Fin b → I,
    M α β • (LinearMap.toSpanSingleton K (W K I) (wd (List.ofFn α))) ∘ₗ cfL (List.ofFn β)

omit [DecidableEq I] in
/-- The operator of a matrix, written out: the sum over the colourings `α` and `β` of the words
of `α` with coefficient `M α β` times the coefficient of the argument at the word of `β`. -/
theorem matOp_apply {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K) (x : W K I) :
    matOp M x = ∑ α : Fin a → I, ∑ β : Fin b → I,
      (M α β * cf (List.ofFn β) x) • wd (List.ofFn α) := by
  simp only [matOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, cfL_apply, smul_smul]

/-- The operator of a matrix sends the word of a colouring `β` to the combination of the words
of the colourings `α` given by the column `β`. -/
theorem matOp_wd_ofFn {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K) (β : Fin b → I) :
    matOp M (wd (List.ofFn β)) = ∑ α : Fin a → I, M α β • wd (List.ofFn α) := by
  rw [matOp_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single β]
  · rw [cf_wd_ofFn, if_pos rfl, mul_one]
  · intro γ _ hγ
    rw [cf_wd_ofFn, if_neg hγ, mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq I] in
/-- The operator of a matrix whose rows are indexed by the colourings of `a` points takes its
values in the span of the words of length `a`. -/
theorem matOp_mem_Deg {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K) (x : W K I) :
    matOp M x ∈ Deg K I a := by
  rw [matOp_apply]
  exact Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun β _ =>
    Submodule.smul_mem _ _ (wd_mem_Deg' (by simp))

omit [DecidableEq I] in
/-- The operator of a matrix sends words of length `b` to combinations of words of length `a`. -/
theorem mapsDeg_matOp {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K) :
    MapsDeg (matOp M) b a :=
  fun w _ => matOp_mem_Deg M (wd w)

omit [DecidableEq I] in
/-- The operator of a matrix is additive in the matrix. -/
theorem matOp_add {a b : ℕ} (M N : Matrix (Fin a → I) (Fin b → I) K) :
    matOp (M + N) = matOp M + matOp N := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.add_apply, matOp_apply, Matrix.add_apply, add_mul, add_smul,
    Finset.sum_add_distrib]

omit [DecidableEq I] in
/-- The operator of a matrix is homogeneous in the matrix. -/
theorem matOp_smul {a b : ℕ} (c : K) (M : Matrix (Fin a → I) (Fin b → I) K) :
    matOp (c • M) = c • matOp M := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.smul_apply, matOp_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    mul_smul, Finset.smul_sum]

/-- The matrix of an operator between words of length `b` and words of length `a`. -/
noncomputable def toMat (a b : ℕ) (F : W K I →ₗ[K] W K I) : Matrix (Fin a → I) (Fin b → I) K :=
  fun α β => cf (List.ofFn α) (F (wd (List.ofFn β)))

omit [Fintype I] [DecidableEq I] in
/-- The entry at `α`, `β` of the matrix of an operator is the coefficient, at the word of `α`, of
the image of the word of `β`. -/
theorem toMat_apply (a b : ℕ) (F : W K I →ₗ[K] W K I) (α : Fin a → I) (β : Fin b → I) :
    toMat a b F α β = cf (List.ofFn α) (F (wd (List.ofFn β))) := rfl

/-- The matrix of the operator of a matrix is that matrix. -/
theorem toMat_matOp {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K) :
    toMat a b (matOp M) = M := by
  ext α β
  rw [toMat_apply, matOp_wd_ofFn, cf_sum, Finset.sum_eq_single α]
  · rw [cf_smul, cf_wd_ofFn, if_pos rfl, mul_one]
  · intro γ _ hγ
    rw [cf_smul, cf_wd_ofFn, if_neg (Ne.symm hγ), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- An operator that sends words of length `b` to combinations of words of length `a` agrees,
on the combinations of words of length `b`, with the operator of its matrix. -/
theorem matOp_toMat {a b : ℕ} {F : W K I →ₗ[K] W K I} (hF : MapsDeg F b a) {x : W K I}
    (hx : x ∈ Deg K I b) : matOp (toMat a b F) x = F x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨β, rfl⟩ := exists_ofFn_of_length hw
    rw [matOp_wd_ofFn]
    exact (Deg_expand (hF _ (by simp))).symm
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul c y _ hy => rw [map_smul, map_smul, hy]

omit [Fintype I] [DecidableEq I] in
/-- Operators that agree on the combinations of words of length `b` have the same matrix. -/
theorem toMat_congr {a b : ℕ} {F G : W K I →ₗ[K] W K I}
    (h : ∀ x ∈ Deg K I b, F x = G x) : toMat a b F = toMat a b G := by
  ext α β
  rw [toMat_apply, toMat_apply, h _ (wd_mem_Deg' (by simp))]

omit [Fintype I] in
/-- The matrix of the identity is the identity matrix. -/
theorem toMat_id (a : ℕ) : toMat a a (LinearMap.id : W K I →ₗ[K] W K I) = 1 := by
  ext α β
  rw [toMat_apply, LinearMap.id_apply, cf_wd_ofFn, Matrix.one_apply]

/-- The matrix of a composite is the product of the matrices. -/
theorem toMat_comp (a : ℕ) {b c : ℕ} (F : W K I →ₗ[K] W K I) {G : W K I →ₗ[K] W K I}
    (hG : MapsDeg G c b) : toMat a c (F ∘ₗ G) = toMat a b F * toMat b c G := by
  ext α γ
  rw [toMat_apply, LinearMap.comp_apply, Matrix.mul_apply]
  conv_lhs => rw [Deg_expand (hG (List.ofFn γ) (by simp))]
  rw [map_sum, cf_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, cf_smul, toMat_apply, toMat_apply, mul_comm]

omit [Fintype I] [DecidableEq I] in
/-- The matrix of a sum of operators is the sum of their matrices. -/
theorem toMat_add (a b : ℕ) (F G : W K I →ₗ[K] W K I) :
    toMat a b (F + G) = toMat a b F + toMat a b G := by
  ext α β
  simp [toMat_apply, cf_add]

omit [Fintype I] [DecidableEq I] in
/-- The matrix of a scalar multiple of an operator is that multiple of its matrix. -/
theorem toMat_smul (a b : ℕ) (c : K) (F : W K I →ₗ[K] W K I) :
    toMat a b (c • F) = c • toMat a b F := by
  ext α β
  simp [toMat_apply, cf_smul]

end Matrices

end PlanarAlgebraB.WordCalc
