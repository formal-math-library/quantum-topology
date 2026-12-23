import Canon.Other.Proofs.Lemmas.Algebra.CrossingTopTerm
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CycleTriples
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose

/-!
# Adding a strand at the right end

A placement that adds one strand at the right identifies the diagrams in which the last strand
stays in place with the smaller algebra with a free variable for the dot on that strand, or with
the smaller algebra itself when the strand is red.

## Main statements

* `Canon.Stendhal.AddsLastStrand.attach_eq_zero`: the identification is injective.
* `Canon.Stendhal.AddsLastStrand.exists_attach_eq`: it is surjective.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open scoped Classical
open StendhalAlgebra (e x tau)
open IsCrossingFamily (strandSpan cycleProd)

variable {I : Type u}

/-- Powers of a variable are independent over the polynomials in the other variables. -/
lemma coeff_eq_zero_of_sum_X_pow {k σ : Type*} [CommRing k] (n : σ) (S : Finset ℕ)
    (A : ℕ → MvPolynomial σ k) (hA : ∀ c, ∀ v ∈ (A c).vars, v ≠ n)
    (h : ∑ c ∈ S, A c * MvPolynomial.X n ^ c = 0) : ∀ c ∈ S, A c = 0 := by
  intro c hc
  have hzero : ∀ c (μ : σ →₀ ℕ), μ n ≠ 0 → MvPolynomial.coeff μ (A c) = 0 := fun c μ hμ => by
    by_contra hne
    exact hA c n ((MvPolynomial.mem_vars_iff_mem_support n).2
      ⟨μ, MvPolynomial.mem_support_iff.2 hne, Finsupp.mem_support_iff.2 hμ⟩) rfl
  refine MvPolynomial.ext _ _ fun μ => ?_
  rw [MvPolynomial.coeff_zero]
  by_cases hμ : μ n = 0
  swap
  · exact hzero c μ hμ
  have h' := congrArg (MvPolynomial.coeff (μ + Finsupp.single n c)) h
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single c] at h'
  · rwa [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one] at h'
  · intro d _ hd
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
    split_ifs with hle
    · rw [hzero, zero_mul]
      have h'' := hle n
      simp [hμ] at h''
      simp [hμ]
      omega
    · rfl
  · exact fun hn => absurd hc hn

/-- A placement that adds the strand `p` at the right end. -/
structure AddsLastStrand {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
    (π : Placement lam Λ ν N) (p : Option I) where
  /-- The only context. -/
  context : π.Context
  eq_context : ∀ c, c = context
  offset : π.offset = 0
  post : π.post context = [p]
  size_eq : KLR.size N + L = KLR.size ν + m + 1
  exists_place : ∀ (z : Triple N L) (l : List (Option I)), z.1 = l ++ [p] →
    ∃ w, π.place context w = z

namespace AddsLastStrand

variable {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  {π : Placement lam Λ ν N} {p : Option I} (h : AddsLastStrand π p)

/-- The triple with the new strand. -/
def extend (w : Triple ν m) : Triple N L := π.place h.context w

lemma extend_val (w : Triple ν m) : (h.extend w).1 = w.1 ++ [p] := by
  have hpre : π.pre h.context = [] :=
    List.length_eq_zero_iff.1 ((π.length_pre _).trans h.offset)
  rw [extend, π.val_place, h.post, hpre, List.nil_append]

lemma extend_injective : Function.Injective h.extend := fun _ _ e => (π.place_inj e).2

lemma getLast?_extend (w : Triple ν m) : (h.extend w).1.getLast? = some p := by
  rw [h.extend_val, List.getLast?_append]
  rfl

lemma exists_extend {z : Triple N L} (hz : z.1.getLast? = some p) : ∃ w, h.extend w = z := by
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hz
  exact h.exists_place z l hl

variable {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}

include h

lemma idem_eq (w : Triple ν m) : π.idem P w = e P Λ (h.extend w) := by
  rw [Placement.idem, Finset.sum_eq_single h.context]
  · rfl
  · exact fun c _ hc => absurd (h.eq_context c) hc
  · simp

lemma hom_e (w : Triple ν m) : π.hom P (e P lam w) = e P Λ (h.extend w) := by
  rw [Placement.hom_e, h.idem_eq]

lemma unit_eq : π.unit P = ∑ z : Triple N L, if z.1.getLast? = some p then e P Λ z else 0 := by
  rw [← π.sum_idem P, ← Finset.sum_filter]
  simp only [h.idem_eq]
  refine Finset.sum_bij (fun w _ => h.extend w) (fun w _ => ?_) (fun a _ b _ e => ?_)
    (fun z hz => ?_) fun _ _ => rfl
  · simp [h.getLast?_extend]
  · exact h.extend_injective e
  · obtain ⟨w, hw⟩ := h.exists_extend (Finset.mem_filter.1 hz).2
    exact ⟨w, Finset.mem_univ _, hw⟩

/-- The unit absorbs the triples that end in the new strand. -/
lemma unit_mul_e_extend (w : Triple ν m) : π.unit P * e P Λ (h.extend w) = e P Λ (h.extend w) := by
  rw [h.unit_eq, sum_ite_mul_e, if_pos (h.getLast?_extend w)]

/-- The unit kills the other triples. -/
lemma unit_mul_e_eq_zero {z : Triple N L} (hz : z.1.getLast? ≠ some p) :
    π.unit P * e P Λ z = 0 := by
  rw [h.unit_eq, sum_ite_mul_e, if_neg hz]

lemma hom_x {a : ℕ} (ha : a < KLR.size ν + m) :
    π.hom P (x P lam ν a) = x P Λ N a * π.unit P := by
  rw [π.hom_x P ha, h.offset, zero_add]

lemma hom_tau {a : ℕ} (ha : a + 1 < KLR.size ν + m) :
    π.hom P (tau P lam ν a) = tau P Λ N a * π.unit P := by
  rw [π.hom_tau P ha, h.offset, zero_add]

lemma commute_tau_unit {a : ℕ} (ha : a + 1 < KLR.size ν + m) :
    Commute (tau P Λ N a) (π.unit P) := by
  rw [h.unit_eq]
  exact commute_tau_sum fun z hz => by rwa [getLast?_swap (by have := h.size_eq; omega)]

lemma commute_x_unit (a : ℕ) : Commute (x P Λ N a) (π.unit P) := by
  rw [h.unit_eq]
  exact commute_x_sum a _

/-- The diagrams in which the last strand stays commute with the unit. -/
lemma commute_unit_of_mem {r : StendhalAlgebra P Λ N}
    (hr : r ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) (KLR.size ν + m)) :
    Commute r (π.unit P) := by
  rw [h.unit_eq]
  exact commute_strandSpan_sum (fun j hj => ⟨j, rfl, fun z hz => by
    rwa [getLast?_swap (by have := h.size_eq; omega)]⟩) hr

/-- The dot on the new strand commutes with the image. -/
lemma commute_x_hom (r : StendhalAlgebra P lam ν) :
    Commute (x P Λ N (KLR.size ν + m)) (π.hom P r) := by
  induction r using StendhalAlgebra.induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, π.hom_one]
    exact (h.commute_x_unit _).smul_right c
  | e w =>
    rw [h.hom_e]
    exact StendhalAlgebra.x_mul_e P Λ _ _
  | x a =>
    rcases lt_or_ge a (KLR.size ν + m) with ha | ha
    · rw [h.hom_x ha]
      exact Commute.mul_right (StendhalAlgebra.x_mul_x P Λ _ _) (h.commute_x_unit _)
    · simp [StendhalAlgebra.x_out P lam ha]
  | tau a =>
    rcases lt_or_ge (a + 1) (KLR.size ν + m) with ha | ha
    · rw [h.hom_tau ha]
      exact Commute.mul_right (StendhalAlgebra.tau_mul_x P Λ (by omega) (by omega)).symm
        (h.commute_x_unit _)
    · simp [StendhalAlgebra.tau_out P lam ha]
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb

/-- The image of the first strands lies among the first strands. -/
lemma hom_mem_strandSpan {n : ℕ} (hn : n ≤ KLR.size ν + m) {r : StendhalAlgebra P lam ν}
    (hr : r ∈ strandSpan (dotAlgebra P lam ν) (tau P lam ν) n) :
    π.hom P r ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) n := by
  have hu : π.unit P ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) n :=
    IsCrossingFamily.le_strandSpan n <| sum_mem fun _ _ => sum_mem fun _ _ => e_mem_dotAlgebra _
  have hscalar : ∀ c, π.hom P (algebraMap k _ c) ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) n :=
    fun c => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, π.hom_one]
      exact Subalgebra.smul_mem _ hu c
  induction hr using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨j, hj, rfl⟩
    · induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨a, rfl⟩ | ⟨w, rfl⟩
        · rcases lt_or_ge a (KLR.size ν + m) with ha | ha
          · rw [h.hom_x ha]
            exact mul_mem (IsCrossingFamily.le_strandSpan n (x_mem_dotAlgebra a)) hu
          · simp [StendhalAlgebra.x_out P lam ha]
        · rw [h.hom_e]
          exact IsCrossingFamily.le_strandSpan n (e_mem_dotAlgebra _)
      | algebraMap c => exact hscalar c
      | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
      | mul p q _ _ hp hq => rw [map_mul]; exact mul_mem hp hq
    · rw [Set.mem_ofPred_eq] at hj
      rw [h.hom_tau (by omega)]
      exact mul_mem (IsCrossingFamily.mem_strandSpan hj) hu
  | algebraMap c => exact hscalar c
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | mul p q _ _ hp hq => rw [map_mul]; exact mul_mem hp hq

/-- The image of a cycle word of the first strands. -/
lemma hom_cycleProd {n : ℕ} (hn : n < KLR.size ν + m) : ∀ {d : ℕ}, d ≤ n →
    π.hom P (cycleProd (tau P lam ν) n d) = cycleProd (tau P Λ N) n d * π.unit P
  | 0, _ => by simp [cycleProd]
  | d + 1, hd => by
    rw [cycleProd, cycleProd, map_mul, hom_cycleProd hn (Nat.le_of_succ_le hd),
      h.hom_tau (by omega), mul_assoc, ← mul_assoc (π.unit P),
      ← (h.commute_tau_unit (P := P) (a := n - 1 - d) (by omega)).eq, mul_assoc (tau P Λ N _),
      π.unit_mul_unit, ← mul_assoc]

/-- Cycle words of the first strands over an extended triple. -/
lemma crossesRed_extend {n d : ℕ} (hn : n < KLR.size ν + m) (hd : d ≤ n) (w : Triple ν m) :
    cycleTriple n d (h.extend w) = h.extend (cycleTriple n d w) ∧
      (CrossesRed n d (h.extend w) ↔ CrossesRed n d w) := by
  obtain ⟨A, C', q, hw, hA⟩ := w.exists_split₁ (a := n - d) (by omega)
  obtain ⟨B, C, rfl, hB⟩ : ∃ B C, C' = B ++ C ∧ B.length = d :=
    ⟨C'.take d, C'.drop d, (List.take_append_drop d C').symm, by
      have := congrArg List.length hw
      simp at this
      simp
      omega⟩
  have hw' : w.1 = A ++ q :: B ++ C := by simpa using hw
  have hz : (h.extend w).1 = A ++ q :: B ++ (C ++ [p]) := by simp [h.extend_val, hw']
  have := h.size_eq
  exact ⟨Triple.ext <| by
      rw [cycleTriple_split d _ A B (C ++ [p]) q hz hB (by omega), h.extend_val,
        cycleTriple_split d w A B C q hw' hB (by omega)]
      simp,
    (crossesRed_iff (by omega) d _ A B (C ++ [p]) q hz hB (by omega)).trans
      (crossesRed_iff hn d w A B C q hw' hB (by omega)).symm⟩

variable (P) in
/-- A polynomial in the dot of the new strand with coefficients in the smaller algebra. -/
def attach (_h : AddsLastStrand π p) : (ℕ →₀ StendhalAlgebra P lam ν) →ₗ[k] StendhalAlgebra P Λ N :=
  Finsupp.lsum k fun c => (LinearMap.mulRight k (x P Λ N (KLR.size ν + m) ^ c)).comp
    (π.hom P : StendhalAlgebra P lam ν →ₗ[k] StendhalAlgebra P Λ N)

lemma attach_apply (f : ℕ →₀ StendhalAlgebra P lam ν) :
    h.attach P f = f.sum fun c r => π.hom P r * x P Λ N (KLR.size ν + m) ^ c := rfl

lemma attach_single (c : ℕ) (r : StendhalAlgebra P lam ν) :
    h.attach P (Finsupp.single c r) = π.hom P r * x P Λ N (KLR.size ν + m) ^ c :=
  Finsupp.lsum_single _ _ _ _

/-- A polynomial in the dot of the new strand, as a finite sum. -/
lemma attach_eq_sum (f : ℕ →₀ StendhalAlgebra P lam ν) {S : Finset ℕ} (hS : f.support ⊆ S) :
    h.attach P f = ∑ c ∈ S, π.hom P (f c) * x P Λ N (KLR.size ν + m) ^ c := by
  rw [h.attach_apply]
  exact Finsupp.sum_of_support_subset f hS _ fun c _ => by simp

/-- The dot on a red strand vanishes. -/
lemma hom_mul_x_of_none (hp : p = none) (r : StendhalAlgebra P lam ν) {c : ℕ} (hc : c ≠ 0) :
    π.hom P r * x P Λ N (KLR.size ν + m) ^ c = 0 := by
  subst hp
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  have hu : π.hom P r = π.hom P r * π.unit P := by rw [← π.hom_one P, ← map_mul, mul_one]
  have h0 : π.unit P * x P Λ N (KLR.size ν + m) = 0 := by
    rw [← (h.commute_x_unit _).eq, ← π.sum_idem P, Finset.mul_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [h.idem_eq]
    exact StendhalAlgebra.x_red P Λ (l₂ := []) (h.extend_val w) w.length_eq.symm
  rw [hu, pow_succ', mul_assoc, ← mul_assoc (π.unit P), h0, zero_mul, mul_zero]

/-- Every element that leaves the last strand in place comes from a polynomial in its dot. -/
theorem exists_attach_eq {r : StendhalAlgebra P Λ N}
    (hr : r ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) (KLR.size ν + m)) :
    ∃ f, h.attach P f = r * π.unit P ∧ (p = none → ∀ c, c ≠ 0 → f c = 0) := by
  suffices key : r * π.unit P ∈ LinearMap.range (h.attach P) by
    obtain ⟨f, hf⟩ := key
    by_cases hp : p = none
    · refine ⟨Finsupp.single 0 (f 0), ?_, fun _ c hc => Finsupp.single_eq_of_ne hc⟩
      rw [← hf, h.attach_eq_sum _ Finsupp.support_single_subset, Finset.sum_singleton,
        Finsupp.single_eq_same, h.attach_eq_sum f (S := insert 0 f.support)
          (Finset.subset_insert _ _), Finset.sum_eq_single 0 (fun c _ hc =>
          h.hom_mul_x_of_none hp _ hc) (by simp)]
    · exact ⟨f, hf, fun h' => absurd h' hp⟩
  have mul_closed : ∀ {y z}, y ∈ LinearMap.range (h.attach P) → z ∈ LinearMap.range (h.attach P) →
      y * z ∈ LinearMap.range (h.attach P) := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    rw [h.attach_apply, h.attach_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine sum_mem fun c _ => ?_
    rw [Finset.mul_sum]
    refine sum_mem fun c' _ => ⟨Finsupp.single (c + c') (f c * g c'), ?_⟩
    rw [h.attach_single, map_mul, pow_add, mul_assoc, mul_assoc,
      ← mul_assoc (x P Λ N (KLR.size ν + m) ^ c), ((h.commute_x_hom (g c')).pow_left c).eq]
    simp only [mul_assoc]
  have hunit : π.unit P ∈ LinearMap.range (h.attach P) :=
    ⟨Finsupp.single 0 1, by rw [h.attach_single, pow_zero, mul_one, π.hom_one]⟩
  have hscalar : ∀ c : k, algebraMap k _ c * π.unit P ∈ LinearMap.range (h.attach P) := fun c => by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ c hunit
  have hmul : ∀ {y z : StendhalAlgebra P Λ N},
      z ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) (KLR.size ν + m) →
      y * π.unit P ∈ LinearMap.range (h.attach P) → z * π.unit P ∈ LinearMap.range (h.attach P) →
      y * z * π.unit P ∈ LinearMap.range (h.attach P) := fun {y z} hz hy hz' => by
    have e : y * z * π.unit P = (y * π.unit P) * (z * π.unit P) := by
      rw [mul_assoc y (π.unit P), ← mul_assoc (π.unit P), ← (h.commute_unit_of_mem hz).eq,
        mul_assoc z, π.unit_mul_unit, ← mul_assoc]
    rw [e]
    exact mul_closed hy hz'
  induction hr using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨j, hj, rfl⟩
    · induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨a, rfl⟩ | ⟨z, rfl⟩
        · rcases lt_trichotomy a (KLR.size ν + m) with ha | rfl | ha
          · exact ⟨Finsupp.single 0 (x P lam ν a),
              by rw [h.attach_single, pow_zero, mul_one, h.hom_x ha]⟩
          · exact ⟨Finsupp.single 1 1, by
              rw [h.attach_single, pow_one, π.hom_one, (h.commute_x_unit _).eq]⟩
          · have := h.size_eq
            simp [StendhalAlgebra.x_out P Λ (a := a) (ν := N) (by omega)]
        · by_cases hz : z.1.getLast? = some p
          · obtain ⟨w, rfl⟩ := h.exists_extend hz
            refine ⟨Finsupp.single 0 (e P lam w), ?_⟩
            rw [h.attach_single, pow_zero, mul_one, h.hom_e, h.unit_eq, e_mul_sum_ite,
              if_pos (h.getLast?_extend w)]
          · simp [h.unit_eq, e_mul_sum_ite, hz]
      | algebraMap c => exact hscalar c
      | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
      | mul p q _ hq' hp hq => exact hmul (IsCrossingFamily.le_strandSpan _ hq') hp hq
    · rw [Set.mem_ofPred_eq] at hj
      exact ⟨Finsupp.single 0 (tau P lam ν j),
        by rw [h.attach_single, pow_zero, mul_one, h.hom_tau hj]⟩
  | algebraMap c => exact hscalar c
  | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
  | mul p q _ hq' hp hq => exact hmul hq' hp hq

section injective

variable {k : Type v} [Field k] {P : KLRParameters D k}

/-- The substitution that sets the dots on red strands to zero. -/
def blackPart (w : Triple ν m) :
    MvPolynomial (Fin (KLR.size (redContent ν m))) k →ₐ[k]
      MvPolynomial (Fin (KLR.size (redContent ν m))) k :=
  MvPolynomial.aeval fun q =>
    if ∃ i, w.1[(q : ℕ)]? = some (some i) then MvPolynomial.X q else 0

omit h in
lemma dotPoly_blackPart_mul_e (w : Triple ν m)
    (g : MvPolynomial (Fin (KLR.size (redContent ν m))) k) :
    dotPoly (P := P) (lam := lam) (blackPart w g) * e P lam w = dotPoly g * e P lam w := by
  induction g using MvPolynomial.induction_on with
  | C r => simp [blackPart]
  | add a b ha hb => rw [map_add, map_add, map_add, add_mul, add_mul, ha, hb]
  | mul_X a q ha =>
    have hq : dotPoly (P := P) (lam := lam) (blackPart w (MvPolynomial.X q)) * e P lam w =
        x P lam ν q * e P lam w := by
      simp only [blackPart, MvPolynomial.aeval_X]
      split_ifs with hb
      · rw [dotPoly_X]
      · obtain ⟨A, C, s, hw, hA⟩ := w.exists_split₁ (a := q.1)
          (lt_of_lt_of_eq q.2 (size_redContent ν m))
        obtain rfl : s = none := by
          rcases s with _ | i
          · rfl
          · exact absurd ⟨i, by simp [hw, ← hA]⟩ hb
        rw [map_zero, zero_mul, StendhalAlgebra.x_red P lam hw hA.symm]
    rw [map_mul, map_mul, map_mul, mul_assoc, hq, mul_assoc, dotPoly_X,
      StendhalAlgebra.x_mul_e, ← mul_assoc, ← mul_assoc, ha]

/-- The action of the dots of the first strands and of the new strand on the polynomial
representation. -/
lemma polynomialRepresentation_attach_term (w : Triple ν m)
    (g : MvPolynomial (Fin (KLR.size (redContent ν m))) k) (c : ℕ) (hc : p = none → c = 0) :
    polynomialRepresentation P Λ N
        (π.hom P (dotPoly g * e P lam w) * x P Λ N (KLR.size ν + m) ^ c)
        (Pi.single (h.extend w) 1) =
      Pi.single (h.extend w) (MvPolynomial.rename Fin.val (blackPart w g) *
        MvPolynomial.X (KLR.size ν + m) ^ c) := by
  have hdot : ∀ (a : ℕ) (f : MvPolynomial ℕ k), polynomialRepresentation P Λ N (x P Λ N a)
      (Pi.single (h.extend w) f) = Pi.single (h.extend w) (dotEntry a (h.extend w).1 f) :=
    fun a f => polynomialRepresentation_x P Λ a _ f
  have hpow : polynomialRepresentation P Λ N (x P Λ N (KLR.size ν + m) ^ c)
      (Pi.single (h.extend w) 1) =
      Pi.single (h.extend w) (MvPolynomial.X (KLR.size ν + m) ^ c) := by
    clear g
    induction c with
    | zero => simp
    | succ c ih =>
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 fun hp => absurd (hc hp) (by simp)
      rw [pow_succ', map_mul, Module.End.mul_apply, ih (by simp), hdot,
        show dotEntry (k := k) (KLR.size ν + m) (h.extend w).1 = LinearMap.mulLeft k
          (MvPolynomial.X (KLR.size ν + m)) by simp [dotEntry, h.extend_val],
        LinearMap.mulLeft_apply, ← pow_succ']
  rw [map_mul, Module.End.mul_apply, hpow]
  generalize MvPolynomial.X (R := k) (KLR.size ν + m) ^ c = f
  induction g using MvPolynomial.induction_on generalizing f with
  | C r =>
    rw [show (MvPolynomial.C r : MvPolynomial _ k) = algebraMap k _ r from rfl, AlgHom.commutes,
      AlgHom.commutes, ← Algebra.smul_def, map_smul, h.hom_e, map_smul, LinearMap.smul_apply,
      polynomialRepresentation_e, if_pos rfl, AlgHom.commutes, ← Algebra.smul_def, Pi.single_smul]
  | add a b ha hb => simp only [map_add, add_mul, LinearMap.add_apply, ha, hb, Pi.single_add]
  | mul_X a q ha =>
    have hq : (q : ℕ) < KLR.size ν + m := lt_of_lt_of_eq q.2 (size_redContent ν m)
    have hX : MvPolynomial.rename Fin.val (blackPart w (MvPolynomial.X q)) * f =
        dotEntry (k := k) (q : ℕ) (h.extend w).1 f := by
      obtain ⟨A, C, s, hw, hA⟩ := w.exists_split₁ hq
      rcases s with _ | i <;> simp [blackPart, dotEntry, h.extend_val, hw, ← hA]
    rw [map_mul dotPoly, dotPoly_X, mul_assoc, StendhalAlgebra.x_mul_e, ← mul_assoc, map_mul,
      h.hom_x hq, (h.commute_x_unit _).eq, ← mul_assoc, ← π.hom_one P, ← map_mul, mul_one, map_mul,
      Module.End.mul_apply, hdot, ha, map_mul, map_mul, ← hX, mul_assoc]

/-- The identification is injective. -/
theorem attach_eq_zero {f : ℕ →₀ StendhalAlgebra P lam ν}
    (hf : p = none → ∀ c, c ≠ 0 → f c = 0) (h0 : h.attach P f = 0) : f = 0 := by
  suffices key : ∀ n ≤ KLR.size ν + m, ∀ (S : Finset ℕ) (g : ℕ → StendhalAlgebra P lam ν),
      (∀ c, g c ∈ strandSpan (dotAlgebra P lam ν) (tau P lam ν) n) →
      (p = none → ∀ c, c ≠ 0 → g c = 0) →
      ∑ c ∈ S, π.hom P (g c) * x P Λ N (KLR.size ν + m) ^ c = 0 → ∀ c ∈ S, g c = 0 by
    refine Finsupp.ext fun c => ?_
    by_cases hc : c ∈ f.support
    · refine key _ le_rfl f.support f (fun c => ?_) hf
        ((h.attach_eq_sum f subset_rfl).symm.trans h0) c hc
      rw [strandSpan_eq_top fun a ha => ⟨a, ha, rfl⟩]
      trivial
    · exact Finsupp.notMem_support_iff.1 hc
  intro n
  induction n with
  | zero =>
    intro _ S g hg hred hsum c hc
    rw [← mul_one (g c), ← StendhalAlgebra.sum_e P lam, Finset.mul_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hdots : ∀ c, g c ∈ dotAlgebra P lam ν := fun c => Algebra.adjoin_le (by
      rintro y (hy | ⟨j, hj, -⟩)
      · exact hy
      · simp at hj) (hg c)
    have hex : ∀ c, ∃ q, g c * e P lam w = dotPoly q * e P lam w ∧
        (g c = 0 → q = 0) := fun c => by
      by_cases h0 : g c = 0
      · exact ⟨0, by simp [h0], fun _ => rfl⟩
      · obtain ⟨q, hq⟩ := exists_dotPoly_mul_e (hdots c) w
        exact ⟨q, hq, fun h => absurd h h0⟩
    choose q hq hq0 using hex
    let G : MvPolynomial ℕ k := ∑ c ∈ S, MvPolynomial.rename Fin.val (blackPart w (q c)) *
      MvPolynomial.X (KLR.size ν + m) ^ c
    have hG : G = 0 := by
      have hz : ∑ c ∈ S, π.hom P (dotPoly (q c) * e P lam w) *
          x P Λ N (KLR.size ν + m) ^ c = 0 := by
        have := congrArg (· * e P Λ (h.extend w)) hsum
        simp only [Finset.sum_mul, zero_mul, mul_assoc,
          ((Commute.pow_left (show Commute (x P Λ N (KLR.size ν + m)) (e P Λ (h.extend w)) from
            StendhalAlgebra.x_mul_e P Λ _ _) _)).eq] at this
        refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) this
        rw [← hq, map_mul, h.hom_e, mul_assoc]
      have h1 := congrFun (LinearMap.congr_fun (congrArg (polynomialRepresentation P Λ N) hz)
        (Pi.single (h.extend w) 1)) (h.extend w)
      rw [map_sum, LinearMap.sum_apply, Finset.sum_apply, map_zero, LinearMap.zero_apply,
        Pi.zero_apply] at h1
      refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h1
      by_cases hcz : p = none ∧ c ≠ 0
      · rw [hq0 c (hred hcz.1 c hcz.2)]
        simp
      · rw [h.polynomialRepresentation_attach_term w (q c) c fun hp => by
          by_contra hne; exact hcz ⟨hp, hne⟩, Pi.single_eq_same]
    suffices hb : blackPart w (q c) = 0 by
      rw [hq, ← dotPoly_blackPart_mul_e, hb, map_zero, zero_mul]
    refine MvPolynomial.rename_injective _ Fin.val_injective ?_
    rw [map_zero]
    exact coeff_eq_zero_of_sum_X_pow (KLR.size ν + m) S
      (fun c => MvPolynomial.rename Fin.val (blackPart w (q c)))
      (fun c v hv => by
        obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ _ hv)
        have := lt_of_lt_of_eq v'.2 (size_redContent ν m)
        omega) hG c hc
  | succ n ih =>
    intro hn S g hg hred hsum c hc
    have hex : ∀ c, ∃ b : ℕ → StendhalAlgebra P lam ν,
        (∀ d, b d ∈ strandSpan (dotAlgebra P lam ν) (tau P lam ν) n) ∧
        g c = ∑ d ∈ Finset.range (n + 1), b d * cycleProd (tau P lam ν) n d ∧
        (g c = 0 → b = 0) := fun c => by
      by_cases h0 : g c = 0
      · exact ⟨0, fun _ => zero_mem _, by simp [h0], fun _ => rfl⟩
      · obtain ⟨b, hb, hb'⟩ := exists_eq_sum_of_mem_cycleSpan
          (IsCrossingFamily.span_succ_le (isCrossingFamily P lam ν) n (hg c))
        exact ⟨b, hb, hb', fun h => absurd h h0⟩
    choose b hb hgb hb0 using hex
    rw [← mul_one (g c), ← StendhalAlgebra.sum_e P lam, Finset.mul_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    let xN := x P Λ N (KLR.size ν + m)
    let A : ℕ → StendhalAlgebra P Λ N := fun d => ∑ c ∈ S, π.hom P (b c d) * xN ^ c
    have hA : ∀ d, A d ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) n := fun d =>
      sum_mem fun c _ => mul_mem (h.hom_mem_strandSpan (by omega) (hb c d))
        (pow_mem (IsCrossingFamily.le_strandSpan n (x_mem_dotAlgebra _)) c)
    have hcyc : ∀ d ≤ n, ∀ c, π.hom P (b c d * cycleProd (tau P lam ν) n d) * xN ^ c =
        π.hom P (b c d) * xN ^ c * cycleProd (tau P Λ N) n d * π.unit P := fun d hd c => by
      rw [map_mul, mul_assoc, ← ((h.commute_x_hom _).pow_left c).eq, ← mul_assoc,
        h.hom_cycleProd (by omega) hd, ← mul_assoc]
    have hsum' : (∑ d ∈ Finset.range (n + 1), A d * cycleProd (tau P Λ N) n d) *
        e P Λ (h.extend w) = 0 := by
      have e1 : ∑ c ∈ S, π.hom P (g c) * xN ^ c =
          (∑ d ∈ Finset.range (n + 1), A d * cycleProd (tau P Λ N) n d) * π.unit P := by
        simp only [A, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hgb, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d hd => hcyc d (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)) c
      rw [← h.unit_mul_e_extend w, ← mul_assoc, ← e1, hsum, zero_mul]
    rw [hgb, Finset.sum_mul]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd' : d ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
    obtain ⟨ht, hcr⟩ := h.crossesRed_extend (n := n) (d := d) (by omega) hd' w
    by_cases hx : CrossesRed n d w
    · rw [mul_assoc, cycleProd_mul_e_eq_zero n d w hx, mul_zero]
    have h2 := mul_e_eq_zero_of_sum_cycleProd_eq_zero (by have := h.size_eq; omega) A hA _ hsum' d
      hd' (fun hc' => hx (hcr.1 hc'))
    rw [ht] at h2
    rw [mul_assoc, cycleProd_mul_e, ← mul_assoc]
    refine mul_eq_zero_of_left (ih (by omega) S (fun c => b c d * e P lam (cycleTriple n d w))
      (fun c => mul_mem (hb c d) (IsCrossingFamily.le_strandSpan n (e_mem_dotAlgebra _)))
      (fun hp c hc => by rw [hb0 c (hred hp c hc)]; simp) ?_ c hc) _
    simp only [A, Finset.sum_mul] at h2
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h2
    rw [map_mul, h.hom_e, mul_assoc, mul_assoc,
      ((Commute.pow_left (show Commute xN (e P Λ (h.extend (cycleTriple n d w))) from
        StendhalAlgebra.x_mul_e P Λ _ _) c)).eq]

end injective

end AddsLastStrand

end Canon.Stendhal

end
