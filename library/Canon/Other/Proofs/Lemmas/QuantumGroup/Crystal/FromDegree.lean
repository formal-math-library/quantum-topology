import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Assembly
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Degree
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.OrthonormalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.StringLattice

/-!
# Crystal bases from the properties of every degree

If the word vectors of every degree are orthonormal or zero modulo `q` in `f` and in every `V(λ)`,
then `(L(∞), B(∞))` and `(L(λ), B(λ))` are crystal bases, unique with the class of the starting
vector, and `P ↦ P v_λ` carries the first to the second.

## Main statements

* `Canon.CrystalLattice.HasOrthonormalWords.isCrystalBasis`
* `Canon.QuantumGroup.crystalBasis_existence_uniqueness_of_isCrystalDegree`
-/

noncomputable section

open Finsupp (single)

namespace Canon

open NegativeHalf (wordWeight wordWeight_cons)

namespace CrystalLattice

variable {I M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  {B : LinearMap.BilinForm (RatFunc ℚ) M} {e f : I → M →ₗ[RatFunc ℚ] M} {x₀ : M}

/-- The vectors of the words in `f` applied to `x₀` are orthogonal between weights, span, and are
orthonormal or zero modulo `q` in each weight; modulo `q`, each `e i` is adjoint to `f i` and
sends a word to a shorter one or to zero. -/
structure HasOrthonormalWords (B : LinearMap.BilinForm (RatFunc ℚ) M)
    (e f : I → M →ₗ[RatFunc ℚ] M) (x₀ : M) : Prop where
  orth : ∀ w v : List I, wordWeight w ≠ wordWeight v →
    B (w.foldr (fun j => f j) x₀) (v.foldr (fun j => f j) x₀) = 0
  orthonormal : ∀ η : I →₀ ℕ, IsOrthonormalModQ B
    (Submodule.span regularAtZero
      (Set.range fun w : {w : List I // wordWeight w = η} => w.1.foldr (fun j => f j) x₀))
    fun w : {w : List I // wordWeight w = η} => w.1.foldr (fun j => f j) x₀
  adjoint : ∀ i (w v : List I), IsSmall (B (f i (w.foldr (fun j => f j) x₀))
    (v.foldr (fun j => f j) x₀) - B (w.foldr (fun j => f j) x₀) (e i (v.foldr (fun j => f j) x₀)))
  shortening : IsShortening e f x₀
  span : Submodule.span (RatFunc ℚ) (Set.range fun w : List I => w.foldr (fun j => f j) x₀) = ⊤

namespace HasOrthonormalWords

variable (h : HasOrthonormalWords B e f x₀) {w v : List I} {z : M}
include h

lemma regular (w v : List I) :
    B (w.foldr (fun j => f j) x₀) (v.foldr (fun j => f j) x₀) ∈ regularAtZero := by
  by_cases e' : wordWeight w = wordWeight v
  · exact (h.orthonormal _).regular ⟨w, e'⟩ ⟨v, rfl⟩
  · rw [h.orth w v e']
    exact zero_mem _

lemma isSmall_left (hz : z ∈ qMul (wordLattice f x₀)) (v : List I) :
    IsSmall (B z (v.foldr (fun j => f j) x₀)) := by
  change _ / RatFunc.X ∈ regularAtZero
  rw [div_eq_inv_mul, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul]
  exact bilin_mem_of_mem_span h.regular hz (foldr_mem_wordLattice f x₀ v)

lemma isSmall_right (w : List I) (hz : z ∈ qMul (wordLattice f x₀)) :
    IsSmall (B (w.foldr (fun j => f j) x₀) z) := by
  change _ / RatFunc.X ∈ regularAtZero
  rw [div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
  exact bilin_mem_of_mem_span h.regular (foldr_mem_wordLattice f x₀ w) hz

omit h in
lemma le_wordLattice (η : I →₀ ℕ) : Submodule.span regularAtZero
    (Set.range fun w : {w : List I // wordWeight w = η} => w.1.foldr (fun j => f j) x₀) ≤
      wordLattice f x₀ :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun w => foldr_mem_wordLattice f x₀ w.1)

lemma isSmall_norm_sub_one (hw : w.foldr (fun j => f j) x₀ ∉ qMul (wordLattice f x₀)) :
    IsSmall (B (w.foldr (fun j => f j) x₀) (w.foldr (fun j => f j) x₀) - 1) :=
  (h.orthonormal _).isSmall_norm_sub_one (a := ⟨w, rfl⟩)
    fun hq => hw (qMul_mono (le_wordLattice _) hq)

lemma congr_iff (hv : v.foldr (fun j => f j) x₀ ∉ qMul (wordLattice f x₀)) :
    w.foldr (fun j => f j) x₀ - v.foldr (fun j => f j) x₀ ∈ qMul (wordLattice f x₀) ↔
      IsSmall (B (w.foldr (fun j => f j) x₀) (v.foldr (fun j => f j) x₀) - 1) := by
  refine ⟨fun hd => ?_, fun hs => ?_⟩
  · have := (h.isSmall_left hd v).add (h.isSmall_norm_sub_one hv)
    rwa [map_sub, LinearMap.sub_apply, sub_add_sub_cancel] at this
  · by_cases e' : wordWeight w = wordWeight v
    · exact qMul_mono (le_wordLattice _) ((h.orthonormal _).congr ⟨w, e'⟩ ⟨v, rfl⟩ hs)
    · exact absurd (h.orth w v e') fun h0 => not_isSmall_of_sub_one hs (h0 ▸ isSmall_zero)

lemma isPairing : IsPairing e f x₀ := fun i w v hw hv => by
  have hadj := h.adjoint i w v
  refine ⟨fun hf => ?_, fun he => ?_⟩
  · have h1 : IsSmall (B (w.foldr (fun j => f j) x₀) (e i (v.foldr (fun j => f j) x₀)) - 1) := by
      convert ((h.congr_iff (w := i :: w) hv).1 hf).sub hadj using 1
      rw [List.foldr_cons]
      ring
    rcases h.shortening i v with h0 | ⟨u, -, hu⟩
    · exact absurd (h.isSmall_right w h0) (not_isSmall_of_sub_one h1)
    · have h2 : IsSmall (B (w.foldr (fun j => f j) x₀) (u.foldr (fun j => f j) x₀) - 1) := by
        convert h1.sub (h.isSmall_right w hu) using 1
        rw [map_sub]
        ring
      have hun : u.foldr (fun j => f j) x₀ ∉ qMul (wordLattice f x₀) := fun hq =>
        not_isSmall_of_sub_one h2 (h.isSmall_right w hq)
      simpa using sub_mem hu ((h.congr_iff hun).2 h2)
  · refine (h.congr_iff (w := i :: w) hv).2 ?_
    convert (hadj.add (h.isSmall_right w he)).add (h.isSmall_norm_sub_one hw) using 1
    rw [List.foldr_cons, map_sub]
    ring

lemma isLattice_and_isReductionBasis :
    IsLattice (wordLattice f x₀) ∧ IsReductionBasis (wordClasses f x₀) :=
  CrystalLattice.isLattice_and_isReductionBasis (B := B)
    (x := fun w : List I => w.foldr (fun j => f j) x₀) (L := wordLattice f x₀) wordWeight
    (fun η => (NegativeHalf.finite_words η).to_subtype) (fun w v e' => h.orth w v e')
    (fun η => h.orthonormal η) rfl h.span fun w => foldr_mem_wordLattice f x₀ w

/-- The word vectors give a crystal basis. -/
theorem isCrystalBasis {κ : Type*} {W : κ → Submodule (RatFunc ℚ) M} (g : List I → κ)
    (hW : iSupIndep W) (hg : ∀ w : List I, w.foldr (fun j => f j) x₀ ∈ W (g w)) :
    IsCrystalBasis W e f (wordLattice f x₀) (wordClasses f x₀) :=
  isCrystalBasis_wordLattice g hW hg h.isLattice_and_isReductionBasis.1
    h.isLattice_and_isReductionBasis.2 h.shortening h.isPairing

/-- It is the only crystal basis with the class of `x₀`. -/
theorem unique {κ : Type*} {W : κ → Submodule (RatFunc ℚ) M} {L' : Submodule regularAtZero M}
    {B' : Set (Reduction L')} (h' : IsCrystalBasis W e f L' B')
    (hx₀ : ∃ hm : x₀ ∈ L', reduce ⟨x₀, hm⟩ ∈ B') :
    (⟨L', B'⟩ : Σ L : Submodule regularAtZero M, Set (Reduction L)) =
      ⟨wordLattice f x₀, wordClasses f x₀⟩ :=
  eq_wordLattice_of_isCrystalBasis h.isLattice_and_isReductionBasis.1
    h.isLattice_and_isReductionBasis.2 h.shortening h.isPairing h' hx₀

end HasOrthonormalWords

end CrystalLattice

namespace QuantumGroup

open CrystalLattice

variable {I : Type*} {D : CartanDatum I} (h : ∀ η, IsCrystalDegree D η) (n : I → ℕ)

lemma length_lt_of_wordWeight {i : I} {v w : List I}
    (e : single i 1 + wordWeight v = wordWeight w) : v.length < w.length := by
  have key : ∀ u : List I, (wordWeight u).sum (fun _ m => m) = u.length := fun u => by
    induction u with
    | nil => simp
    | cons j u ih =>
      rw [wordWeight_cons, Finsupp.sum_add_index' (h := fun _ m => m) (fun _ => rfl)
        (fun _ _ _ => rfl), ih,
        Finsupp.sum_single_index rfl, List.length_cons, add_comm]
  have := congrArg (fun ν : I →₀ ℕ => ν.sum fun _ m => m) e
  simp only [Finsupp.sum_add_index' (h := fun _ m => m) (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index] at this
  rw [key, key] at this
  omega

lemma latticePart_le_crystalLattice (ν : I →₀ ℕ) :
    NegativeHalf.latticePart D ν ≤ NegativeHalf.crystalLattice D :=
  Submodule.span_mono fun _ ⟨w, _, hx⟩ => ⟨w, hx⟩

lemma latticePart_le_highestWeightCrystalLattice (ν : I →₀ ℕ) :
    latticePart D n ν ≤ highestWeightCrystalLattice D n :=
  Submodule.span_mono fun _ ⟨w, _, hx⟩ => ⟨w, hx⟩

include h

/-- The word vectors of `f`. -/
lemma hasOrthonormalWords : HasOrthonormalWords (NegativeHalf.form D)
    (NegativeHalf.kashiwaraE D) (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) where
  orth w v hwv := NegativeHalf.form_eq_zero_of_ne hwv
    (NegativeHalf.wordVector_mem_weightSpace w) (NegativeHalf.wordVector_mem_weightSpace v)
  orthonormal η := by
    have := (h η).orthonormal
    rw [← this.span_eq] at this
    exact this
  adjoint i w v := by
    have hw := NegativeHalf.wordVector_mem_weightSpace (D := D) w
    have hv := NegativeHalf.wordVector_mem_weightSpace (D := D) v
    by_cases e : single i 1 + wordWeight w = wordWeight v
    · obtain ⟨c, hc⟩ := NegativeHalf.exists_isString i hw
      rw [← e] at hv
      obtain ⟨c', hc'⟩ := NegativeHalf.exists_isString i hv
      refine hc.isSmall_form_kashiwaraF_sub hc' fun m hm =>
        (h _).orthonormal.bilin_mem
          ((hc.mem_latticePart (fun μ _ => (h μ).toIsLatticeDegree)
            (NegativeHalf.wordVector_mem_latticePart D w)).1 m) ?_
      rw [← NegativeHalf.single_add_tsub_single_succ i _ m]
      refine (hc'.mem_latticePart (fun μ _ => (h μ).toIsLatticeDegree) ?_).1 (m + 1)
      rw [e]
      exact NegativeHalf.wordVector_mem_latticePart D v
    · change IsSmall (NegativeHalf.form D
        (NegativeHalf.kashiwaraF D i (NegativeHalf.wordVector D w))
        (NegativeHalf.wordVector D v) - NegativeHalf.form D (NegativeHalf.wordVector D w)
          (NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D v)))
      rw [NegativeHalf.form_eq_zero_of_ne e (NegativeHalf.kashiwaraF_mem_weightSpace i hw) hv,
        zero_sub]
      refine IsSmall.neg ?_
      by_cases h0 : wordWeight v i = 0
      · rw [NegativeHalf.kashiwaraE_eq_zero_of_apply_eq_zero i h0 hv, map_zero]
        exact isSmall_zero
      · have hs : single i 1 ≤ wordWeight v := Finsupp.single_le_iff.2 (by omega)
        rw [NegativeHalf.form_eq_zero_of_ne (fun e' => e (by rw [e', add_tsub_cancel_of_le hs]))
          hw (NegativeHalf.kashiwaraE_mem_weightSpace i (ν := wordWeight v - single i 1)
            (by rwa [add_tsub_cancel_of_le hs]))]
        exact isSmall_zero
  shortening i w := by
    by_cases h0 : wordWeight w i = 0
    · refine .inl ?_
      change NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w) ∈ _
      rw [NegativeHalf.kashiwaraE_eq_zero_of_apply_eq_zero i h0
        (NegativeHalf.wordVector_mem_weightSpace w)]
      exact zero_mem _
    have hs : single i 1 ≤ wordWeight w := Finsupp.single_le_iff.2 (by omega)
    have hle := qMul_mono (latticePart_le_crystalLattice (D := D) (wordWeight w - single i 1))
    rcases (h (wordWeight w)).kashiwaraE_mem i _ (add_tsub_cancel_of_le hs) w rfl with
      he | ⟨v, hv, he⟩
    · exact .inl (hle he)
    · exact .inr ⟨v, length_lt_of_wordWeight (by rw [hv, add_tsub_cancel_of_le hs]), hle he⟩
  span := by
    rw [← top_le_iff, ← NegativeHalf.iSup_weightSpace]
    refine iSup_le fun ν => ?_
    rw [← NegativeHalf.span_latticePart, NegativeHalf.latticePart, Submodule.span_span_of_tower]
    exact Submodule.span_mono fun _ ⟨w, _, hx⟩ => ⟨w, hx⟩

/-- The word vectors of `V(λ)`. -/
lemma hasOrthonormalWords_module : HasOrthonormalWords (polarisation D n)
    (highestWeightModule_isIntegrable D n).kashiwaraE
    (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n) where
  orth w v hwv := polarisation_eq_zero_of_ne hwv
    (wordVector_mem_degreeSpace D n w) (wordVector_mem_degreeSpace D n v)
  orthonormal η := by
    have := (h η).orthonormal_module n
    rw [← this.span_eq] at this
    exact this
  adjoint i w v := by
    have hw := wordVector_mem_degreeSpace D n w
    have hv := wordVector_mem_degreeSpace D n v
    by_cases e : single i 1 + wordWeight w = wordWeight v
    · obtain ⟨c, hc⟩ := exists_isString i hw
      rw [← e] at hv
      obtain ⟨c', hc'⟩ := exists_isString i hv
      refine hc.isSmall_polarisation_kashiwaraF_sub hc' fun m hm =>
        ((h _).orthonormal_module n).bilin_mem
          ((hc.mem_latticePart (fun μ _ => (h μ).toIsLatticeDegree)
            (wordVector_mem_latticePart D n w)).1 m) ?_
      rw [← NegativeHalf.single_add_tsub_single_succ i _ m]
      refine (hc'.mem_latticePart (fun μ _ => (h μ).toIsLatticeDegree) ?_).1 (m + 1)
      rw [e]
      exact wordVector_mem_latticePart D n v
    · change IsSmall (polarisation D n
        ((highestWeightModule_isIntegrable D n).kashiwaraF i (wordVector D n w))
          (wordVector D n v) -
          polarisation D n (wordVector D n w)
            ((highestWeightModule_isIntegrable D n).kashiwaraE i (wordVector D n v)))
      rw [polarisation_eq_zero_of_ne e (kashiwaraF_mem_degreeSpace i hw) hv, zero_sub]
      refine IsSmall.neg ?_
      by_cases h0 : wordWeight v i = 0
      · rw [kashiwaraE_eq_zero_of_apply_eq_zero i h0 hv, map_zero]
        exact isSmall_zero
      · have hs : single i 1 ≤ wordWeight v := Finsupp.single_le_iff.2 (by omega)
        rw [polarisation_eq_zero_of_ne (fun e' => e (by rw [e', add_tsub_cancel_of_le hs]))
          hw (kashiwaraE_mem_degreeSpace i (ν := wordWeight v - single i 1)
            (by rwa [add_tsub_cancel_of_le hs]))]
        exact isSmall_zero
  shortening i w := by
    by_cases h0 : wordWeight w i = 0
    · refine .inl ?_
      change (highestWeightModule_isIntegrable D n).kashiwaraE i (wordVector D n w) ∈ _
      rw [kashiwaraE_eq_zero_of_apply_eq_zero i h0 (wordVector_mem_degreeSpace D n w)]
      exact zero_mem _
    have hs : single i 1 ≤ wordWeight w := Finsupp.single_le_iff.2 (by omega)
    have hle := qMul_mono
      (latticePart_le_highestWeightCrystalLattice (D := D) n (wordWeight w - single i 1))
    rcases (h (wordWeight w)).kashiwaraE_mem_module n i _ (add_tsub_cancel_of_le hs) w rfl with
      he | ⟨v, hv, he⟩
    · exact .inl (hle he)
    · exact .inr ⟨v, length_lt_of_wordWeight (by rw [hv, add_tsub_cancel_of_le hs]), hle he⟩
  span := by
    rw [← top_le_iff, ← iSup_degreeSpace D n]
    refine iSup_le fun ν => ?_
    rw [← span_latticePart, latticePart, Submodule.span_span_of_tower]
    exact Submodule.span_mono fun _ ⟨w, _, hx⟩ => ⟨w, hx⟩

/-- `P ↦ P v_λ` maps the lattice of a degree onto that of `V(λ)`. -/
lemma map_latticePart (η : I →₀ ℕ) :
    (NegativeHalf.latticePart D η).map ((projHighestWeight D n).restrictScalars regularAtZero) =
      latticePart D n η := by
  refine le_antisymm ?_ (le_of_le_sup_qMul (fg_latticePart D n η) ?_)
  · rw [NegativeHalf.latticePart, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl, rfl⟩, rfl⟩
    simpa using add_mem (qMul_le _ ((h _).proj_sub n w rfl)) (wordVector_mem_latticePart D n w)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl, rfl⟩
    rw [← sub_sub_cancel (projHighestWeight D n (NegativeHalf.wordVector D w)) (wordVector D n w)]
    exact sub_mem (Submodule.mem_sup_left
      ⟨_, NegativeHalf.wordVector_mem_latticePart D w, rfl⟩)
      (Submodule.mem_sup_right ((h _).proj_sub n w rfl))

/-- `P ↦ P v_λ` maps `L(∞)` onto `L(λ)`. -/
lemma map_crystalLattice :
    (NegativeHalf.crystalLattice D).map ((projHighestWeight D n).restrictScalars regularAtZero) =
      highestWeightCrystalLattice D n := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [NegativeHalf.crystalLattice, wordLattice, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine latticePart_le_highestWeightCrystalLattice n _
      ((map_latticePart h n (wordWeight w)).le ?_)
    exact ⟨_, NegativeHalf.wordVector_mem_latticePart D w, rfl⟩
  · rintro _ ⟨w, rfl⟩
    refine Submodule.map_mono (latticePart_le_crystalLattice (wordWeight w)) ?_
    rw [map_latticePart h n]
    exact wordVector_mem_latticePart D n w

lemma proj_wordVector_sub (w : List I) :
    projHighestWeight D n (NegativeHalf.wordVector D w) - wordVector D n w ∈
      qMul (highestWeightCrystalLattice D n) :=
  qMul_mono (latticePart_le_highestWeightCrystalLattice n _) ((h _).proj_sub n w rfl)

/-- `P ↦ P v_λ` commutes with `f̃ i` modulo `q` on `L(∞)`. -/
lemma proj_kashiwaraF_sub (i : I) {P : NegativeHalf D} (hP : P ∈ NegativeHalf.crystalLattice D) :
    projHighestWeight D n (NegativeHalf.kashiwaraF D i P) -
        (highestWeightModule_isIntegrable D n).kashiwaraF i (projHighestWeight D n P) ∈
      qMul (highestWeightCrystalLattice D n) := by
  refine (Submodule.span_le (p := (qMul (highestWeightCrystalLattice D n)).comap
    (((projHighestWeight D n) ∘ₗ NegativeHalf.kashiwaraF D i -
      (highestWeightModule_isIntegrable D n).kashiwaraF i ∘ₗ
        projHighestWeight D n).restrictScalars regularAtZero))).2 ?_ hP
  rintro _ ⟨w, rfl⟩
  change projHighestWeight D n (NegativeHalf.wordVector D (i :: w)) -
      (highestWeightModule_isIntegrable D n).kashiwaraF i
        (projHighestWeight D n (NegativeHalf.wordVector D w)) ∈
    qMul (highestWeightCrystalLattice D n)
  have := sub_mem (proj_wordVector_sub h n (i :: w))
    (map_mem_qMul ((highestWeightModule_isIntegrable D n).kashiwaraF i)
      (map_mem_wordLattice i) (proj_wordVector_sub h n w))
  rwa [map_sub, wordVector_cons, sub_sub_sub_cancel_right] at this

lemma proj_mem_crystalLattice {P : NegativeHalf D} (hP : P ∈ NegativeHalf.crystalLattice D) :
    projHighestWeight D n P ∈ highestWeightCrystalLattice D n :=
  (map_crystalLattice h n).le ⟨P, hP, rfl⟩

omit h in
lemma wordVector_replicate_eq_dividedF_smul (i : I) {k : ℕ} (hk : k ≤ n i + 1) :
    wordVector D n (List.replicate k i) =
      (dividedF i k : QuantumGroup D.rootLattice qVar) • highestWeightVector D n := by
  induction k with
  | zero => simp [dividedF, qFactorial_zero]
  | succ k ih =>
    rw [List.replicate_succ, wordVector_cons, ih (by omega),
      IsIntegrable.kashiwaraF_dividedF_smul _
        (degreeSpace_le_weightSpace D n 0 highestWeightVector_mem_degreeSpace)
        (E_smul_eq_zero_of_apply_eq_zero i (by simp) highestWeightVector_mem_degreeSpace)
        (by rw [degreeWeight_zero]; omega)]

/-- Some class of `B(∞)` is sent to zero. -/
lemma exists_proj_mem_qMul (i : I) : ∃ w : List I,
    NegativeHalf.wordVector D w ∉ qMul (NegativeHalf.crystalLattice D) ∧
      wordVector D n w = 0 := by
  refine ⟨List.replicate (n i + 1) i, fun hq => ?_, ?_⟩
  · have hs := (hasOrthonormalWords h).isSmall_left hq (List.replicate (n i + 1) i)
    change IsSmall (NegativeHalf.form D (NegativeHalf.wordVector D (List.replicate (n i + 1) i))
      (NegativeHalf.wordVector D (List.replicate (n i + 1) i))) at hs
    rw [NegativeHalf.wordVector_replicate] at hs
    exact not_isSmall_of_sub_one (NegativeHalf.isSmall_dividedNorm_sub_one i _) hs
  · rw [wordVector_replicate_eq_dividedF_smul n i le_rfl]
    refine dividedF_smul_eq_zero (k := n i) ?_
      (E_smul_eq_zero_of_apply_eq_zero i (by simp) highestWeightVector_mem_degreeSpace) (by omega)
    rw [← degreeWeight_zero (D := D) (n := n) i]
    exact degreeSpace_le_weightLine D n i 0 highestWeightVector_mem_degreeSpace

/-- The theorem of existence, uniqueness and compatibility of crystal bases, from the properties
of every degree. -/
theorem crystalBasis_existence_uniqueness_of_isCrystalDegree {X : Type*} [AddCommGroup X]
    (R : RootDatum D X) (hR : LinearIndependent ℤ R.root) :
    (IsCrystalBasis (NegativeHalf.weightSpace (D := D)) (NegativeHalf.kashiwaraE D)
        (NegativeHalf.kashiwaraF D) (NegativeHalf.crystalLattice D) (NegativeHalf.crystalSet D) ∧
      ∀ (L : Submodule regularAtZero (NegativeHalf D)) (B : Set (Reduction L)),
        IsCrystalBasis (fun _ : Unit => (⊤ : Submodule (RatFunc ℚ) (NegativeHalf D)))
          (NegativeHalf.kashiwaraE D) (NegativeHalf.kashiwaraF D) L B →
        L ⊓ (NegativeHalf.weightSpace (D := D) 0).restrictScalars regularAtZero =
          Submodule.span regularAtZero {1} →
        (∃ h : (1 : NegativeHalf D) ∈ L, reduce (⟨1, h⟩ : L) ∈ B) →
        (⟨L, B⟩ : Σ L : Submodule regularAtZero (NegativeHalf D), Set (Reduction L)) =
          ⟨NegativeHalf.crystalLattice D, NegativeHalf.crystalSet D⟩) ∧
    ∀ lam : {x : X // R.IsDominant x},
      let n := R.dominantValues lam
      let hV := QuantumGroup.highestWeightModule_isIntegrable D n
      let π := QuantumGroup.projHighestWeight D n
      let Llam := QuantumGroup.highestWeightCrystalLattice D n
      (IsCrystalBasis (R.highestWeightPart lam) hV.kashiwaraE hV.kashiwaraF Llam
          (QuantumGroup.highestWeightCrystalSet D n) ∧
        ∀ (L : Submodule regularAtZero (QuantumGroup.HighestWeightModule D n))
          (B : Set (Reduction L)),
          IsCrystalBasis (R.highestWeightPart lam) hV.kashiwaraE hV.kashiwaraF L B →
          L ⊓ (R.highestWeightPart lam lam).restrictScalars regularAtZero =
            Submodule.span regularAtZero {QuantumGroup.highestWeightVector D n} →
          (∃ h : QuantumGroup.highestWeightVector D n ∈ L,
            reduce (⟨QuantumGroup.highestWeightVector D n, h⟩ : L) ∈ B) →
          (⟨L, B⟩ : Σ L : Submodule regularAtZero (QuantumGroup.HighestWeightModule D n),
              Set (Reduction L)) = ⟨Llam, QuantumGroup.highestWeightCrystalSet D n⟩) ∧
      (NegativeHalf.crystalLattice D).map (π.restrictScalars regularAtZero) = Llam ∧
      (∀ (i : I), ∀ P ∈ NegativeHalf.crystalLattice D,
        π (NegativeHalf.kashiwaraF D i P) - hV.kashiwaraF i (π P) ∈
          Ideal.span {qZero} • Llam) ∧
      ∃ p : Reduction (NegativeHalf.crystalLattice D) →ₗ[regularAtZero] Reduction Llam,
        (∀ P : NegativeHalf.crystalLattice D,
          ∃ h : π P ∈ Llam, p (reduce P) = reduce (⟨π P, h⟩ : Llam)) ∧
        (Nonempty I → p '' NegativeHalf.crystalSet D =
          insert 0 (QuantumGroup.highestWeightCrystalSet D n)) ∧
        ∀ (i : I)
          (h : ∀ x ∈ NegativeHalf.crystalLattice D,
            NegativeHalf.kashiwaraF D i x ∈ NegativeHalf.crystalLattice D)
          (h' : ∀ x ∈ Llam, hV.kashiwaraF i x ∈ Llam)
          (b : Reduction (NegativeHalf.crystalLattice D)),
          p (reductionMap (NegativeHalf.kashiwaraF D i) h b) =
            reductionMap (hV.kashiwaraF i) h' (p b) := by
  refine ⟨⟨(hasOrthonormalWords h).isCrystalBasis wordWeight NegativeHalf.iSupIndep_weightSpace
    NegativeHalf.wordVector_mem_weightSpace,
    fun L B h' _ hx => (hasOrthonormalWords h).unique h' hx⟩, fun lam => ?_⟩
  intro n hV π Llam
  have hW := hasOrthonormalWords_module h n
  refine ⟨⟨hW.isCrystalBasis (fun w => (lam : X) - R.natRootHom (wordWeight w))
    (R.iSupIndep_highestWeightPart hR lam (iSupIndep_degreeSpace D n))
    (fun w => (R.highestWeightPart_apply hR lam (wordWeight w)).ge
      (wordVector_mem_degreeSpace D n w)),
    fun L B h' _ hx => hW.unique h' hx⟩, map_crystalLattice h n,
    fun i P hP => qMul_eq_smul Llam ▸ proj_kashiwaraF_sub h n i hP, ?_⟩
  let p : Reduction (NegativeHalf.crystalLattice D) →ₗ[regularAtZero] Reduction Llam :=
    Submodule.mapQ _ _ ((π.restrictScalars regularAtZero).restrict
      fun P hP => proj_mem_crystalLattice h n hP) <| by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top
  have hp : ∀ P : NegativeHalf.crystalLattice D,
      p (reduce P) = reduce (⟨π P, proj_mem_crystalLattice h n P.2⟩ : Llam) := fun P => rfl
  have hpw : ∀ w : List I,
      p (reduce ⟨_, foldr_mem_wordLattice (NegativeHalf.kashiwaraF D) 1 w⟩) =
        reduce (⟨wordVector D n w, foldr_mem_wordLattice _ _ w⟩ : Llam) := fun w =>
    (hp _).trans (reduce_eq_reduce_iff.2 (proj_wordVector_sub h n w))
  refine ⟨p, fun P => ⟨_, hp P⟩, fun hI => ?_, fun i h₁ h₂ b => ?_⟩
  · refine Set.Subset.antisymm ?_ (Set.insert_subset ?_ ?_)
    · rintro _ ⟨_, ⟨-, w, rfl⟩, rfl⟩
      exact Set.mem_insert_iff.2 (or_iff_not_imp_left.2 fun h0 => ⟨h0, w, (hpw w).symm⟩)
    · obtain ⟨i⟩ := hI
      obtain ⟨w, hw, hw0⟩ := exists_proj_mem_qMul h n i
      exact ⟨_, ⟨fun h0 => hw (reduce_eq_zero_iff.1 h0), w, rfl⟩,
        (hpw w).trans (reduce_eq_zero_iff.2 (by simp [hw0]))⟩
    · rintro _ ⟨hb, w, rfl⟩
      exact ⟨_, ⟨fun h0 => hb ((hpw w).symm.trans ((congrArg p h0).trans (map_zero p))), w, rfl⟩,
        hpw w⟩
  · obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change p (reductionMap _ h₁ (reduce P)) = reductionMap _ h₂ (p (reduce P))
    rw [reductionMap_reduce, hp, hp, reductionMap_reduce]
    exact reduce_eq_reduce_iff.2 (proj_kashiwaraF_sub h n i P.2)

end QuantumGroup

end Canon

end
