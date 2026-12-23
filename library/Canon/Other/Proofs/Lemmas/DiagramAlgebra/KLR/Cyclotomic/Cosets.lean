import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.SizeAlgebra
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.JuxtaposeInjective
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SmallWeights

/-!
# The cosets of `n` strands in `n + 1` strands

`SizeAlgebra P (n + 1)` is free as a left module over the diagrams on the first `n` strands times
the polynomials in the last dot and the last colour, on the `n + 1` words
`T (n - 1) ⋯ T (n - d)`. This gives the projection `topProj` onto the part without mixing of the
last strand, a map of bimodules over `SizeAlgebra P n`.

## Main statements

* `Canon.KLR.SizeAlgebra.cosetMap_bijective`: the free basis.
* `Canon.KLR.SizeAlgebra.sub_topColour_topProj_mem`: the complement of the projection.
* `Canon.KLR.SizeAlgebra.topProj_mul_addStrand`: the projection is linear on the right.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped TensorProduct
open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v}

section crossings

variable [CommRing k] {P : KLRParameters D k}

namespace SizeAlgebra

variable {n N : ℕ}

variable (P) in
/-- The product `T (n - 1) T (n - 2) ⋯ T (n - d)`. -/
def cycle (n : ℕ) : ℕ → SizeAlgebra P N
  | 0 => 1
  | d + 1 => cycle n d * T P (n - 1 - d)

lemma cycle_apply (n d : ℕ) (ν : SizeWeight I N) :
    cycle P n d ν = cycleWord P ν.1 n d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [cycle, cycleWord, Pi.mul_apply, ih]
    rfl

/-- Peeling the first crossing off a cycle. -/
lemma cycle_succ (m d : ℕ) : cycle (N := N) P (m + 1) (d + 1) = T P m * cycle P m d := by
  induction d with
  | zero => simp [cycle]
  | succ d ih =>
    rw [cycle, ih, cycle, show m + 1 - 1 - (d + 1) = m - 1 - d by omega, mul_assoc]

variable [Fintype I]

lemma addStrand_cycle {m d : ℕ} (hd : d ≤ m) (hm : m < n) :
    addStrand P n (cycle P m d) = cycle P m d := by
  induction d with
  | zero => exact map_one _
  | succ d ih => rw [cycle, cycle, map_mul, ih (by omega), addStrand_T (by omega)]

variable (P n) in
/-- Polynomials in the last dot with coefficients in the first `n` strands. -/
def topHom : Polynomial (SizeAlgebra P n) →ₐ[k] SizeAlgebra P (n + 1) :=
  Polynomial.eval₂AlgHom (addStrand P n) (X P n) commute_addStrand_X

@[simp] lemma topHom_C (r : SizeAlgebra P n) :
    topHom P n (Polynomial.C r) = addStrand P n r := Polynomial.eval₂_C _ _

@[simp] lemma topHom_X : topHom P n Polynomial.X = X P n := Polynomial.eval₂_X _ _

lemma topHom_monomial (p : ℕ) (r : SizeAlgebra P n) :
    topHom P n (Polynomial.monomial p r) = addStrand P n r * X P n ^ p :=
  Polynomial.eval₂_monomial _ _

lemma commute_topHom_colour (q : Polynomial (SizeAlgebra P n)) (i : I) :
    Commute (topHom P n q) (colour P n i) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial p r =>
    rw [topHom_monomial]
    exact (commute_addStrand_colour r i).mul_left ((commute_X_colour n n i).pow_left p)

variable (P n) in
/-- Polynomials in the last dot, one for each colour of the last strand. -/
def topColour : (I → Polynomial (SizeAlgebra P n)) →ₐ[k] SizeAlgebra P (n + 1) :=
  AlgHom.ofLinearMap
    { toFun := fun c => ∑ i, topHom P n (c i) * colour P n i
      map_add' := fun c c' => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply] }
    (by
      show ∑ i, topHom P n 1 * colour P n i = 1
      simp only [map_one, one_mul]
      exact sum_colour (Nat.lt_succ_self n))
    fun c c' => by
      show ∑ i, topHom P n (c i * c' i) * colour P n i =
        (∑ i, topHom P n (c i) * colour P n i) * ∑ i, topHom P n (c' i) * colour P n i
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Finset.sum_eq_single i]
      · rw [(commute_topHom_colour (c' i) i).symm.mul_mul_mul_comm, colour_mul_self]
      · intro j _ h
        rw [(commute_topHom_colour (c' j) i).symm.mul_mul_mul_comm, colour_mul_colour,
          if_neg h.symm, mul_zero]
      · simp

lemma topColour_apply (c : I → Polynomial (SizeAlgebra P n)) :
    topColour P n c = ∑ i, topHom P n (c i) * colour P n i := rfl

lemma topColour_single (i : I) (q : Polynomial (SizeAlgebra P n)) :
    topColour P n (Pi.single i q) = topHom P n q * colour P n i := by
  rw [topColour_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, map_zero, zero_mul]
  · simp

/-- The constants of `topColour` are the old diagrams. -/
lemma topColour_C (r : SizeAlgebra P n) :
    topColour P n (fun _ => Polynomial.C r) = addStrand P n r := by
  rw [topColour_apply, ← Finset.mul_sum, topHom_C, sum_colour (Nat.lt_succ_self n), mul_one]

lemma topColour_X : topColour P n (fun _ => Polynomial.X) = X P n := by
  rw [topColour_apply, ← Finset.mul_sum, topHom_X, sum_colour (Nat.lt_succ_self n), mul_one]

/-- The old diagrams stay below position `n`. -/
lemma topColour_mem_strandAlgebra (c : I → Polynomial (SizeAlgebra P n))
    (ν : SizeWeight I (n + 1)) : topColour P n c ν ∈ strandAlgebra P ν.1 n := by
  have hdot {r : KLRAlgebra P ν.1} (h : r ∈ dotAlgebra P ν.1) : r ∈ strandAlgebra P ν.1 n :=
    dotAlgebra_le_strandAlgebra P n h
  have hE (l : List I) : E (n := n + 1) P l ν ∈ strandAlgebra P ν.1 n := by
    rw [E]
    split_ifs
    · exact hdot (e_mem_dotAlgebra P _)
    · exact zero_mem _
  have hadd (r : SizeAlgebra P n) : addStrand P n r ν ∈ strandAlgebra P ν.1 n := by
    induction r using SizeAlgebra.induction with
    | algebraMap a => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ a
    | E l =>
      rw [addStrand_E]
      split_ifs
      · rw [Finset.sum_apply]; exact sum_mem fun i _ => hE _
      · exact zero_mem _
    | X a h => rw [addStrand_X h]; exact hdot (x_mem_dotAlgebra P a)
    | T a h => rw [addStrand_T h]; exact tau_mem_strandAlgebra P h
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  rw [topColour_apply, Finset.sum_apply]
  have htop (q : Polynomial (SizeAlgebra P n)) : topHom P n q ν ∈ strandAlgebra P ν.1 n := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial p r =>
      rw [topHom_monomial, Pi.mul_apply, Pi.pow_apply]
      exact mul_mem (hadd r) (pow_mem (hdot (x_mem_dotAlgebra P n)) p)
  refine sum_mem fun i _ => mul_mem (htop _) (hdot (sum_mem fun s _ => ?_))
  split_ifs
  · exact e_mem_dotAlgebra P s
  · exact zero_mem _

/-- The idempotent of a sequence is in the image of `topColour`. -/
lemma E_mem_range_topColour (l : List I) :
    E (n := n + 1) P l ∈ (topColour P n).range := by
  rcases eq_or_ne l.length (n + 1) with hl | hl
  · obtain ⟨l', i, rfl⟩ : ∃ l' i, l = l' ++ [i] := by
      rcases List.eq_nil_or_concat' l with rfl | h
      · simp at hl
      · exact h
    refine ⟨Pi.single i (Polynomial.C (E P l')), ?_⟩
    show topColour P n _ = _
    have hl' : l'.length = n := by simpa using hl
    rw [topColour_single, topHom_C, addStrand_E, if_pos hl', Finset.sum_mul,
      Finset.sum_eq_single i]
    · refine funext fun ν => ?_
      by_cases h : ((l' ++ [i] : List I) : Multiset I) = Finsupp.toMultiset ν.1
      · rw [Pi.mul_apply, show E (n := n + 1) P (l' ++ [i]) ν = e P ⟨_, h⟩ from dif_pos h,
          e_mul_colour, if_pos]
        simp [← hl']
      · rw [Pi.mul_apply, E_apply_of_ne _ h, zero_mul]
    · intro j _ hj
      refine funext fun ν => ?_
      by_cases h : ((l' ++ [j] : List I) : Multiset I) = Finsupp.toMultiset ν.1
      · rw [Pi.mul_apply, show E (n := n + 1) P (l' ++ [j]) ν = e P ⟨_, h⟩ from dif_pos h,
          e_mul_colour, if_neg, Pi.zero_apply]
        simp [← hl', hj]
      · rw [Pi.mul_apply, E_apply_of_ne _ h, zero_mul, Pi.zero_apply]
    · simp
  · refine ⟨0, ?_⟩
    show topColour P n 0 = _
    rw [map_zero]
    refine funext fun ν => (E_apply_of_ne ν fun h => hl ?_).symm
    have := congrArg Multiset.card h
    rw [Multiset.coe_card] at this
    exact this.trans ν.2

variable (P n) in
/-- The combinations of the coset words with coefficients in the image of `topColour`. -/
def cosetMap : (Fin (n + 1) → I → Polynomial (SizeAlgebra P n)) →ₗ[k] SizeAlgebra P (n + 1) :=
  ∑ d : Fin (n + 1), (LinearMap.mulRight k (cycle P n d)).comp
    ((topColour P n).toLinearMap.comp (LinearMap.proj d))

lemma cosetMap_apply (c : Fin (n + 1) → I → Polynomial (SizeAlgebra P n)) :
    cosetMap P n c = ∑ d : Fin (n + 1), topColour P n (c d) * cycle P n d := by
  simp only [cosetMap, LinearMap.sum_apply]
  rfl

lemma cosetMap_mul (a : I → Polynomial (SizeAlgebra P n))
    (c : Fin (n + 1) → I → Polynomial (SizeAlgebra P n)) :
    cosetMap P n (fun d => a * c d) = topColour P n a * cosetMap P n c := by
  simp only [cosetMap_apply, map_mul, Finset.mul_sum, mul_assoc]

lemma cosetMap_single (d : Fin (n + 1)) (a : I → Polynomial (SizeAlgebra P n)) :
    cosetMap P n (Pi.single d a) = topColour P n a * cycle P n d := by
  rw [cosetMap_apply, Finset.sum_eq_single d]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, map_zero, zero_mul]
  · simp

/-- The coset words span. -/
theorem cosetMap_surjective : Function.Surjective (cosetMap P n) := fun y => by
  have : Fintype (SizeWeight I (n + 1)) := Fintype.ofFinite _
  suffices h : y ∈ LinearMap.range (cosetMap P n) from h
  rw [← Finset.univ_sum_single y]
  refine sum_mem fun ν _ => ?_
  have hsingle : Pi.single ν 1 ∈ (topColour P n).range := by
    have h1 : (Pi.single ν 1 : SizeAlgebra P (n + 1)) = ∑ s : Seq ν.1, E P s.1 := by
      funext μ
      rw [Finset.sum_apply]
      rcases eq_or_ne μ ν with rfl | h
      · simp [E_apply, sum_e]
      · rw [Pi.single_eq_of_ne h]
        refine (Finset.sum_eq_zero fun s _ => E_apply_of_ne μ fun e => ?_).symm
        exact h (Subtype.ext (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp
          (e.symm.trans s.2)))
    rw [h1]
    exact sum_mem fun s _ => E_mem_range_topColour _
  have hgen {q : SizeAlgebra P (n + 1)} (hq : q ∈ (topColour P n).range) :
      Pi.single ν (q ν) ∈ (topColour P n).range := by
    rw [show Pi.single ν (q ν) = Pi.single ν 1 * q from by
      funext μ
      rcases eq_or_ne μ ν with rfl | h <;> simp [*]]
    exact mul_mem hsingle hq
  have hlow : ∀ b ∈ strandAlgebra P ν.1 n, Pi.single ν b ∈ (topColour P n).range := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      rcases hb with (⟨a, rfl⟩ | ⟨s, rfl⟩) | ⟨a, ha, rfl⟩
      · rcases lt_trichotomy a n with h | rfl | h
        · exact hgen ⟨_, (topColour_C (X P a)).trans (addStrand_X h)⟩
        · exact hgen ⟨_, topColour_X⟩
        · rw [x_out P (ν.2.trans_le h), Pi.single_zero]; exact zero_mem _
      · simpa [E_apply] using hgen (E_mem_range_topColour s.1)
      · exact hgen ⟨_, (topColour_C (T P a)).trans (addStrand_T ha)⟩
    | algebraMap a => exact hgen (q := algebraMap k _ a) (Subalgebra.algebraMap_mem _ a)
    | add a b _ _ ha hb => rw [Pi.single_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [Pi.single_mul]; exact mul_mem ha hb
  have hy : y ν ∈ cycleSpan P ν.1 n n := by
    refine strandAlgebra_succ_le P n ?_
    have := strandAlgebra_eq_top P (ν := ν.1)
    rw [ν.2] at this
    rw [Subalgebra.mem_toSubmodule, this]
    exact Algebra.mem_top
  refine cycleSpan_induction P (C := fun z => Pi.single ν z ∈ LinearMap.range (cosetMap P n)) hy
    (fun b hb l hl => ?_) fun a b ha hb => by rw [Pi.single_add]; exact add_mem ha hb
  obtain ⟨a, ha⟩ := hlow b hb
  refine ⟨Pi.single ⟨l, Nat.lt_succ_of_le hl⟩ a, ?_⟩
  rw [cosetMap_single]
  funext μ
  rw [Pi.mul_apply, show topColour P n a = Pi.single ν b from ha, cycle_apply]
  rcases eq_or_ne μ ν with rfl | h <;> simp [*]

end SizeAlgebra

end crossings

namespace SizeAlgebra

variable [Field k] {P : KLRParameters D k} [Fintype I] {n : ℕ}

omit [Fintype I] in
lemma weightCast_injective {μ ν : I →₀ ℕ} (h : μ = ν) :
    Function.Injective (weightCast P h) := by
  subst h
  intro a b e
  simpa [weightCast_rfl] using e

/-- A polynomial in the last dot and colour is determined by its coefficients. -/
theorem topColour_injective : Function.Injective (topColour P n) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => ?_
  refine Polynomial.ext fun m => funext fun μ => ?_
  let ν : SizeWeight I (n + 1) := ⟨μ.1 + Finsupp.single i 1, by
    have := μ.2
    simp [size] at this ⊢
    omega⟩
  let p : Prev ν := ⟨(μ, i), rfl⟩
  have hX (b : ℕ) : X (n := n + 1) P n ν ^ b * addColour P ν p 1 =
      weightCast P p.2 (juxtapose P μ.1 (Finsupp.single i 1)
        (1 ⊗ₜ (x P (Finsupp.single i 1) 0 ^ b))) := by
    induction b with
    | zero => rw [pow_zero, pow_zero, one_mul, addColour_apply]
    | succ b ih =>
      have h1 : juxtapose P μ.1 (Finsupp.single i 1)
            (1 ⊗ₜ (x P (Finsupp.single i 1) 0 ^ (b + 1))) =
          x P (μ.1 + Finsupp.single i 1) n *
            juxtapose P μ.1 (Finsupp.single i 1) (1 ⊗ₜ (x P (Finsupp.single i 1) 0 ^ b)) := by
        rw [pow_succ', ← one_mul (1 : KLRAlgebra P μ.1), juxtapose_mul_mul, juxtapose_one_x,
          mul_assoc, concatUnit_mul_juxtapose_tmul, μ.2, Nat.add_zero, one_mul]
      rw [pow_succ', mul_assoc, ih, h1, map_mul, weightCast_x]
      rfl
  have hsum (q : Polynomial (SizeAlgebra P n)) :
      (topHom P n q * colour P n i : SizeAlgebra P (n + 1)) ν =
      weightCast P p.2 (juxtapose P μ.1 (Finsupp.single i 1)
        (q.sum fun b r => r μ ⊗ₜ[k] (x P (Finsupp.single i 1) 0 ^ b))) := by
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' =>
      rw [map_add, add_mul, Pi.add_apply, hq, hq', Polynomial.sum_add_index, map_add, map_add]
      · intro b; rw [Pi.zero_apply, TensorProduct.zero_tmul]
      · intro b r r'; rw [Pi.add_apply, TensorProduct.add_tmul]
    | monomial b r =>
      have hr : addStrand P n r ν * addColour P ν p 1 = addColour P ν p (r μ) := by
        rw [addStrand_apply, Finset.sum_mul, Finset.sum_eq_single p]
        · rw [← map_mul, mul_one]
        · intro q _ hq
          exact addColour_mul_addColour_of_ne ν hq _ _
        · simp
      have hone : colour (n := n + 1) P n i ν = addColour P ν p 1 := (addColour_one ν p).symm
      rw [topHom_monomial, Polynomial.sum_monomial_index, Pi.mul_apply, Pi.mul_apply,
        Pi.pow_apply, hone, mul_assoc, hX]
      · have hsplit : addColour P ν p (r μ) * weightCast P p.2 (juxtapose P μ.1
            (Finsupp.single i 1) (1 ⊗ₜ (x P (Finsupp.single i 1) 0 ^ b))) =
            weightCast P p.2 (juxtapose P μ.1 (Finsupp.single i 1)
              (r μ ⊗ₜ (x P (Finsupp.single i 1) 0 ^ b))) := by
          rw [addColour_apply, ← map_mul, ← juxtapose_mul_mul, mul_one, one_mul]
        rw [← hsplit, ← hr, mul_assoc, addColour_apply, ← map_mul, ← juxtapose_mul_mul,
          one_mul, one_mul]
      · rw [Pi.zero_apply, TensorProduct.zero_tmul]
  have h0 : (topHom P n (c i) * colour P n i : SizeAlgebra P (n + 1)) ν = 0 := by
    rw [← topColour_single]
    have : Pi.single i (c i) = c * Pi.single i 1 := by
      funext j
      rcases eq_or_ne j i with rfl | h <;> simp [*]
    rw [this, map_mul, hc, zero_mul, Pi.zero_apply]
  rw [hsum, ← map_zero (weightCast P p.2)] at h0
  have h1 := weightCast_injective _ h0
  rw [← map_zero (juxtapose P μ.1 (Finsupp.single i 1))] at h1
  have h2 := juxtapose_injective P μ.1 _ h1
  let e := AlgEquiv.ofBijective _ (aeval_x_bijective P (ν := Finsupp.single i 1) rfl)
  let φ := (TensorProduct.rid k (KLRAlgebra P μ.1)).toLinearMap.comp
    (LinearMap.lTensor _ ((Polynomial.lcoeff k m).comp e.symm.toLinearMap))
  have h3 := congrArg φ h2
  have he (b : ℕ) : e.symm (x P (Finsupp.single i 1) 0 ^ b) = Polynomial.X ^ b := by
    rw [AlgEquiv.symm_apply_eq, map_pow]
    simp [e]
  rw [Polynomial.sum, map_sum, map_zero] at h3
  simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, AlgEquiv.toLinearMap_apply, he, Polynomial.lcoeff_apply,
    Polynomial.coeff_X_pow, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Polynomial.mem_support_iff, ne_eq] at h3
  rw [Pi.zero_apply, Polynomial.coeff_zero, Pi.zero_apply]
  by_cases hm : (c i).coeff m = 0
  · rw [hm, Pi.zero_apply]
  · rwa [if_pos hm] at h3

/-- The coset words are independent. -/
theorem cosetMap_injective : Function.Injective (cosetMap P n) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => funext fun d => ?_
  refine topColour_injective ?_
  rw [Pi.zero_apply, map_zero]
  refine ext_e fun ν t => ?_
  rw [Pi.zero_apply, zero_mul]
  let a : ℕ → KLRAlgebra P ν.1 := fun l =>
    if h : l < n + 1 then topColour P n (c ⟨l, h⟩) ν else 0
  have ha : ∀ l, a l ∈ strandAlgebra P ν.1 n := fun l => by
    simp only [a]
    split_ifs
    · exact topColour_mem_strandAlgebra _ _
    · exact zero_mem _
  have hsum : ∑ l ∈ Finset.range (n + 1), a l * cycleWord P ν.1 n l = 0 := by
    have h := congrFun hc ν
    rw [cosetMap_apply, Finset.sum_apply, Pi.zero_apply] at h
    rw [Finset.sum_range]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.mul_apply, cycle_apply]
    simp only [a, dif_pos l.2]
  have hn : n < size ν.1 := by rw [ν.2]; omega
  obtain ⟨s, rfl⟩ : ∃ s, wordSeq (cycleLetters n d) s = t := by
    have : Function.Injective (wordSeq (ν := ν.1) (cycleLetters n d)) := by
      generalize cycleLetters n d = w
      induction w with
      | nil => exact fun _ _ h => h
      | cons b w ih =>
        intro s s' h
        exact ih ((Function.LeftInverse.injective (g := fun u : Seq ν.1 => u.swap b)
          fun u => Seq.swap_swap u b) h)
    exact (Finite.injective_iff_surjective.1 this) t
  have := mul_e_eq_zero_of_sum_cycleWord_eq_zero P hn s a ha (by rw [hsum, zero_mul]) d
    (Nat.lt_succ_iff.1 d.2)
  simpa [a, d.2, Nat.lt_succ_iff.1 d.2] using this

theorem cosetMap_bijective : Function.Bijective (cosetMap P n) :=
  ⟨cosetMap_injective, cosetMap_surjective⟩

variable (P n) in
/-- The coefficients on the coset words. -/
def cosetEquiv :
    (Fin (n + 1) → I → Polynomial (SizeAlgebra P n)) ≃ₗ[k] SizeAlgebra P (n + 1) :=
  LinearEquiv.ofBijective _ cosetMap_bijective

end SizeAlgebra

/-- The quotient by `z - x`: it sends `r z^p` to the sum of the `r x^(p - 1 - l) z^l`, `l < p`. -/
def divXSub [CommRing k] {A : Type*} [Ring A] [Algebra k A] (x : A) :
    Polynomial A →ₗ[k] Polynomial A :=
  Polynomial.lsum fun p => ∑ l ∈ Finset.range p,
    ((Polynomial.monomial l).restrictScalars k).comp (LinearMap.mulRight k (x ^ (p - 1 - l)))

lemma divXSub_monomial [CommRing k] {A : Type*} [Ring A] [Algebra k A] (x : A) (p : ℕ) (r : A) :
    divXSub (k := k) x (Polynomial.monomial p r) =
      ∑ l ∈ Finset.range p, Polynomial.monomial l (r * x ^ (p - 1 - l)) := by
  simp [divXSub, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

namespace SizeAlgebra

variable [Field k] {P : KLRParameters D k} [Fintype I] {n : ℕ}

variable (P n) in
/-- One coefficient of a combination of coset words. -/
def coeffAt (d : Fin (n + 1)) (i : I) :
    (Fin (n + 1) → I → Polynomial (SizeAlgebra P n)) →ₗ[k] Polynomial (SizeAlgebra P n) :=
  (LinearMap.proj (φ := fun _ : I => Polynomial (SizeAlgebra P n)) i).comp
    (LinearMap.proj (φ := fun _ : Fin (n + 1) => I → Polynomial (SizeAlgebra P n)) d)

variable (P n) in
/-- The projection onto the part in which the last strand is not mixed with the others. -/
def topProj : SizeAlgebra P (n + 1) →ₗ[k] (I → Polynomial (SizeAlgebra P n)) :=
  LinearMap.pi (φ := fun _ : I => Polynomial (SizeAlgebra P n))
      (fun i => (coeffAt P n 0 i) -
        ∑ d : Fin n, (LinearMap.mulRight k
            (Polynomial.C (colour (n := n) P (n - 1) i * cycle P (n - 1) d))).comp
          ((divXSub (X (n := n) P (n - 1))).comp (coeffAt P n d.succ i))) ∘ₗ
    (cosetEquiv P n).symm.toLinearMap

lemma topProj_cosetMap (c : Fin (n + 1) → I → Polynomial (SizeAlgebra P n)) (i : I) :
    topProj P n (cosetMap P n c) i = c 0 i - ∑ d : Fin n,
      divXSub (k := k) (X P (n - 1)) (c d.succ i) *
        Polynomial.C (colour P (n - 1) i * cycle P (n - 1) d) := by
  have h : (cosetEquiv P n).symm (cosetMap P n c) = c := (cosetEquiv P n).symm_apply_apply c
  simp [topProj, coeffAt, h, LinearMap.sum_apply, mul_assoc]

omit [Fintype I] in
lemma divXSub_C_mul (x r : SizeAlgebra P n) (q : Polynomial (SizeAlgebra P n)) :
    divXSub (k := k) x (Polynomial.C r * q) = Polynomial.C r * divXSub (k := k) x q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial p s =>
    rw [Polynomial.C_mul_monomial, divXSub_monomial, divXSub_monomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Polynomial.C_mul_monomial, mul_assoc]

/-- The projection is linear on the left. -/
lemma topProj_addStrand_mul (r : SizeAlgebra P n) (y : SizeAlgebra P (n + 1)) :
    topProj P n (addStrand P n r * y) = fun i => Polynomial.C r * topProj P n y i := by
  obtain ⟨c, rfl⟩ := cosetMap_surjective y
  rw [← topColour_C r, ← cosetMap_mul]
  funext i
  rw [topProj_cosetMap, topProj_cosetMap, mul_sub, Finset.mul_sum]
  simp only [Pi.mul_apply, divXSub_C_mul, mul_assoc]

/-- The projection is the identity on the unmixed part. -/
lemma topProj_topColour (c : I → Polynomial (SizeAlgebra P n)) :
    topProj P n (topColour P n c) = c := by
  have h : cosetMap P n (Pi.single 0 c) = topColour P n c := by
    rw [cosetMap_single]; exact mul_one _
  rw [← h]
  funext i
  rw [topProj_cosetMap, Pi.single_eq_same, Finset.sum_eq_zero, sub_zero]
  intro d _
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero d), Pi.zero_apply, map_zero, zero_mul]

variable (P n) in
/-- The span of the diagrams in which the last strand crosses the others. -/
def mixed : Submodule k (SizeAlgebra P (n + 1)) :=
  Submodule.span k (Set.range fun rs : SizeAlgebra P n × SizeAlgebra P n =>
    addStrand P n rs.1 * T P (n - 1) * addStrand P n rs.2)

lemma mul_mem_mixed {y : SizeAlgebra P (n + 1)} (hy : y ∈ mixed P n) (r s : SizeAlgebra P n) :
    addStrand P n r * y * addStrand P n s ∈ mixed P n := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hy
    refine Submodule.subset_span ⟨(r * a, b * s), ?_⟩
    simp only [map_mul, mul_assoc]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

/-- A power of the last dot moves past the last crossing up to a remainder on one colour. -/
lemma X_pow_mul_T (p : ℕ) :
    X (n := n + 2) P (n + 1) ^ p * T P n = T P n * X P n ^ p -
      (∑ l ∈ Finset.range p, X P (n + 1) ^ l * X P n ^ (p - 1 - l)) * sameColour P n := by
  have hbase : X (n := n + 2) P (n + 1) * T P n = T P n * X P n - sameColour P n :=
    X_succ_mul_T (by omega)
  have hD (b : ℕ) : Commute (sameColour P n) (X (n := n + 2) P b) :=
    (commute_X_sameColour b n).symm
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_assoc, ih, mul_sub, ← mul_assoc, hbase, sub_mul,
      ((hD n).pow_right p).eq, sub_sub, mul_assoc (T P n), ← pow_succ', ← mul_assoc, ← add_mul]
    congr 2
    conv_rhs => rw [Finset.sum_range_succ']
    rw [Finset.mul_sum, add_comm (X (n := n + 2) P n ^ p)]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, ← pow_succ', show p + 1 - 1 - (l + 1) = p - 1 - l by omega]
    · simp

/-- A diagram that crosses the last strand, in the coset basis. -/
lemma addStrand_mul_T_mul (p : ℕ) (i : I) (d : Fin (n + 1)) (r : SizeAlgebra P (n + 1)) :
    addStrand P (n + 1) r * T P n *
        addStrand P (n + 1) (X P n ^ p * colour P n i * cycle P n d) =
      cosetMap P (n + 1) (Pi.single d.succ (Pi.single i (Polynomial.monomial p r)) +
        Pi.single 0 (Pi.single i (divXSub (k := k) (X P n) (Polynomial.monomial p r) *
          Polynomial.C (colour P n i * cycle P n d)))) := by
  have hT : T (n := n + 2) P n * colour P n i = colour P (n + 1) i * T P n := by
    rw [T_mul_colour (by omega), Equiv.swap_apply_left]
  have hD : sameColour (n := n + 2) P n * colour P n i =
      addStrand P (n + 1) (colour P n i) * colour (n := n + 2) P (n + 1) i := by
    rw [sameColour, Finset.sum_mul, Finset.sum_eq_single i, addStrand_colour (by omega)]
    · rw [mul_assoc, (commute_colour (n + 1) n i i).eq, ← mul_assoc, colour_mul_self]
    · intro j _ hj
      rw [mul_assoc, (commute_colour (n + 1) n j i).eq, ← mul_assoc, colour_mul_colour,
        if_neg hj, zero_mul]
    · simp
  have hcy : addStrand P (n + 1) (cycle P n d) = cycle P n d :=
    addStrand_cycle (Nat.lt_succ_iff.1 d.2) (Nat.lt_succ_self n)
  have hp : T (n := n + 2) P n * X P n ^ p = X P (n + 1) ^ p * T P n +
      (∑ l ∈ Finset.range p, X P (n + 1) ^ l * X P n ^ (p - 1 - l)) * sameColour P n := by
    rw [X_pow_mul_T, sub_add_cancel]
  rw [map_add, cosetMap_single, cosetMap_single, topColour_single, topColour_single,
    show cycle (N := n + 2) P (n + 1) (0 : Fin (n + 2)) = 1 from rfl, mul_one, Fin.val_succ,
    cycle_succ, topHom_monomial, map_mul, map_mul, map_pow, addStrand_X (by omega),
    addStrand_colour (by omega), hcy, mul_assoc (addStrand P (n + 1) r) (T P n),
    ← mul_assoc (T P n), ← mul_assoc (T P n), hp, add_mul, add_mul, mul_add]
  congr 1
  · rw [mul_assoc (X P (n + 1) ^ p) (T P n), hT]
    simp only [mul_assoc]
  · rw [divXSub_monomial]
    simp only [Finset.sum_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Polynomial.monomial_mul_C, topHom_monomial, map_mul, map_mul, map_mul, map_pow,
      addStrand_X (by omega), hcy, mul_assoc (X P (n + 1) ^ l * X P n ^ _) (sameColour P n), hD]
    have h1 : Commute (X (n := n + 2) P (n + 1) ^ l)
        (X P n ^ (p - 1 - l) * (addStrand P (n + 1) (colour P n i) * cycle P n d)) := by
      rw [← addStrand_X (P := P) (Nat.lt_succ_self n), ← hcy, ← map_pow, ← map_mul, ← map_mul]
      exact (commute_addStrand_X _).symm.pow_left l
    have h2 : Commute (colour (n := n + 2) P (n + 1) i) (cycle P n d) := by
      rw [← hcy]
      exact (commute_addStrand_colour _ i).symm
    calc addStrand P (n + 1) r * (X P (n + 1) ^ l * X P n ^ (p - 1 - l) *
          (addStrand P (n + 1) (colour P n i) * colour P (n + 1) i) * cycle P n d)
        = addStrand P (n + 1) r * ((X P (n + 1) ^ l * (X P n ^ (p - 1 - l) *
            (addStrand P (n + 1) (colour P n i) * cycle P n d))) * colour P (n + 1) i) := by
          simp only [mul_assoc, h2.eq]
      _ = _ := by rw [h1.eq]; simp only [mul_assoc]

/-- A property closed under sums holds for every element if it holds for the coset words with
monomial coefficients. -/
lemma coset_induction {motive : SizeAlgebra P (n + 1) → Prop} (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (single : ∀ (d : Fin (n + 1)) (i : I) (p : ℕ) (r : SizeAlgebra P n),
      motive (cosetMap P n (Pi.single d (Pi.single i (Polynomial.monomial p r)))))
    (y : SizeAlgebra P (n + 1)) : motive y := by
  obtain ⟨c, rfl⟩ := cosetMap_surjective y
  rw [← Finset.univ_sum_single c, map_sum]
  refine Finset.sum_induction _ motive add zero fun d _ => ?_
  rw [← Finset.univ_sum_single (c d), show (Pi.single d (∑ i, Pi.single i (c d i)) :
      Fin (n + 1) → I → Polynomial (SizeAlgebra P n)) = ∑ i, Pi.single d (Pi.single i (c d i))
    from map_sum (AddMonoidHom.single (fun _ : Fin (n + 1) => I → Polynomial (SizeAlgebra P n)) d)
      _ _, map_sum]
  refine Finset.sum_induction _ motive add zero fun i _ => ?_
  induction c d i using Polynomial.induction_on' with
  | add q q' hq hq' => rw [Pi.single_add, Pi.single_add, map_add]; exact add _ _ hq hq'
  | monomial p r => exact single d i p r

lemma topProj_single_succ (d : Fin (n + 1)) (i : I) (q : Polynomial (SizeAlgebra P (n + 1))) :
    topProj P (n + 1) (cosetMap P (n + 1) (Pi.single d.succ (Pi.single i q))) =
      -Pi.single i (divXSub (k := k) (X P n) q * Polynomial.C (colour P n i * cycle P n d)) := by
  funext j
  rw [topProj_cosetMap, Pi.single_eq_of_ne (Fin.succ_ne_zero d).symm, Pi.zero_apply, zero_sub,
    Finset.sum_eq_single d, Pi.single_eq_same, Pi.neg_apply, Nat.add_sub_cancel]
  · rcases eq_or_ne j i with rfl | h
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero, zero_mul]
  · intro e _ he
    rw [Pi.single_eq_of_ne fun h => he (Fin.succ_injective _ h), Pi.zero_apply, map_zero, zero_mul]
  · simp

lemma topProj_T_mul (s : SizeAlgebra P n) :
    topProj P n (T P (n - 1) * addStrand P n s) = 0 := by
  rcases n with - | m
  · rw [T_out (by omega), zero_mul, map_zero]
  show topProj P (m + 1) (T P m * addStrand P (m + 1) s) = 0
  induction s using coset_induction with
  | zero => rw [map_zero, mul_zero, map_zero]
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, add_zero]
  | single d i p r =>
    have h1 : T P m * addStrand P (m + 1) (addStrand P m r) =
        addStrand P (m + 1) (addStrand P m r) * T P m :=
      (commute_addStrand_addStrand_T r).eq.symm
    rw [cosetMap_single, topColour_single, topHom_monomial, mul_assoc (addStrand P m r),
      mul_assoc (addStrand P m r), map_mul (addStrand P (m + 1)), ← mul_assoc, h1, addStrand_mul_T_mul, map_add, map_add,
      topProj_single_succ,
      show cosetMap P (m + 1) (Pi.single 0 _) = topColour P (m + 1) _ from
        (cosetMap_single 0 _).trans (mul_one _), topProj_topColour, neg_add_cancel]

/-- The projection kills the mixed diagrams. -/
lemma topProj_eq_zero_of_mem_mixed {y : SizeAlgebra P (n + 1)} (hy : y ∈ mixed P n) :
    topProj P n y = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨r, s⟩, rfl⟩ := hy
    show topProj P n (addStrand P n r * T P (n - 1) * addStrand P n s) = 0
    rw [mul_assoc, topProj_addStrand_mul, topProj_T_mul]
    funext i
    rw [Pi.zero_apply, mul_zero]
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

/-- Every diagram is an unmixed one plus a mixed one. -/
theorem sub_topColour_topProj_mem (y : SizeAlgebra P (n + 1)) :
    y - topColour P n (topProj P n y) ∈ mixed P n := by
  induction y using coset_induction with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact add_mem ha hb
  | single d i p r =>
    cases d using Fin.cases with
    | zero =>
      rw [show cosetMap P n (Pi.single 0 _) = topColour P n _ from
        (cosetMap_single 0 _).trans (mul_one _), topProj_topColour, sub_self]
      exact zero_mem _
    | succ d =>
      rcases n with - | m
      · exact d.elim0
      rw [topProj_single_succ, map_neg, sub_neg_eq_add,
        ← mul_one (topColour P (m + 1) _),
        show topColour P (m + 1) _ * 1 = cosetMap P (m + 1) (Pi.single 0 _) from
          (cosetMap_single 0 _).symm, ← map_add, ← addStrand_mul_T_mul]
      exact Submodule.subset_span ⟨(r, _), rfl⟩

/-- The projection is linear on the right. -/
lemma topProj_mul_addStrand (y : SizeAlgebra P (n + 1)) (s : SizeAlgebra P n) :
    topProj P n (y * addStrand P n s) = fun i => topProj P n y i * Polynomial.C s := by
  have h1 := mul_mem_mixed (sub_topColour_topProj_mem y) 1 s
  rw [map_one, one_mul] at h1
  conv_lhs => rw [← sub_add_cancel y (topColour P n (topProj P n y)), add_mul, map_add,
    topProj_eq_zero_of_mem_mixed h1, zero_add, ← topColour_C s, ← map_mul, topProj_topColour]
  rfl

end SizeAlgebra

end Canon.KLR

end
