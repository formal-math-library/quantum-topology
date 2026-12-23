import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Integral
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.LeadingTerm
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Orthonormal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Star

/-!
# Labellings of the crystal basis

The data that the construction of the global basis uses: labels for the elements of `B(∞)` with
representing vectors in `f`, the operators `f̃_i` and `ε_i` on the labels, and the behaviour of the
representing vectors under `P ↦ P v_λ`.

## Main definitions

* `Canon.NegativeHalf.CrystalLabelling`: a labelling of `B(∞)`.
* `Canon.NegativeHalf.CrystalLabelling.IsCompatible`: its compatibility with `V(λ)`.

## Main statements

* `Canon.NegativeHalf.CrystalLabelling.next_injective`
* `Canon.NegativeHalf.CrystalLabelling.rev_mem_qMul`: the anti-automorphism preserves `qL(∞)`.
-/

noncomputable section

open Finsupp (single)

namespace Canon

namespace CrystalLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  {B : LinearMap.BilinForm (RatFunc ℚ) M} {σ : Type*} {e g : σ → M}

/-- A family congruent to a nearly orthonormal one is nearly orthonormal. -/
lemma IsNearlyOrthonormal.of_congr (h : IsNearlyOrthonormal B e) {L : Submodule regularAtZero M}
    (hL : ∀ v ∈ L, ∀ w ∈ L, B v w ∈ regularAtZero) (he : ∀ s, e s ∈ L)
    (hg : ∀ s, g s - e s ∈ qMul L) : IsNearlyOrthonormal B g := by
  have hgL : ∀ s, g s ∈ L := fun s => by
    simpa using add_mem (qMul_le L (hg s)) (he s)
  have key : ∀ s t, IsSmall (B (g s) (g t) - B (e s) (e t)) := fun s t => by
    have h1 : IsSmall (B (g s - e s) (g t)) := by
      change B (g s - e s) (g t) / RatFunc.X ∈ regularAtZero
      have := hL _ (hg s) _ (hgL t)
      rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at this
    have h2 : IsSmall (B (e s) (g t - e t)) := by
      change B (e s) (g t - e t) / RatFunc.X ∈ regularAtZero
      have := hL _ (he s) _ (hg t)
      rwa [map_smul, smul_eq_mul, ← div_eq_inv_mul] at this
    have e' : B (g s) (g t) - B (e s) (e t) = B (g s - e s) (g t) + B (e s) (g t - e t) := by
      simp only [map_sub, LinearMap.sub_apply]
      ring
    rw [e']
    exact h1.add h2
  refine ⟨fun s => ?_, fun s t hst => ?_⟩
  · simpa using (key s s).add (h.diag s)
  · simpa using (key s t).add (h.offDiag s t hst)

end CrystalLattice

open CrystalLattice

variable {I : Type*} (D : CartanDatum I)

namespace NegativeHalf

/-- A labelling of `B(∞)`: vectors orthonormal modulo `q` whose classes are the elements, with the
operators `f̃_i` and the numbers `ε_i` on the labels. -/
structure CrystalLabelling (ι : Type*) where
  /-- The degree of a label. -/
  deg : ι → I →₀ ℕ
  /-- A vector in the class of a label. -/
  vec : ι → NegativeHalf D
  /-- The label of the class of `1`. -/
  one : ι
  /-- The action of `f̃_i` on labels. -/
  next : I → ι → ι
  /-- The number `ε_i` of a label. -/
  eps : I → ι → ℕ
  vec_one : vec one = 1
  deg_one : deg one = 0
  deg_next : ∀ i b, deg (next i b) = single i 1 + deg b
  vec_mem_weightSpace : ∀ b, vec b ∈ weightSpace (deg b)
  span_eq : Submodule.span regularAtZero (Set.range vec) = crystalLattice D
  span_top : Submodule.span (RatFunc ℚ) (Set.range vec) = ⊤
  orth : IsNearlyOrthonormal (form D) vec
  vec_next : ∀ i b, vec (next i b) - kashiwaraF D i (vec b) ∈ qMul (crystalLattice D)
  eps_next : ∀ i b, eps i (next i b) = eps i b + 1
  exists_next : ∀ i b, eps i b ≠ 0 → ∃ c, next i c = b
  exists_eps : ∀ b, b ≠ one → ∃ i, eps i b ≠ 0
  kashiwaraE_mem : ∀ i, ∀ x ∈ crystalLattice D, kashiwaraE D i x ∈ crystalLattice D
  kashiwaraE_vec : ∀ i b, eps i b = 0 → kashiwaraE D i (vec b) ∈ qMul (crystalLattice D)

variable {D}

lemma kashiwaraE_kashiwaraF_apply (i : I) (x : NegativeHalf D) :
    kashiwaraE D i (kashiwaraF D i x) = x :=
  LinearMap.congr_fun (linearMap_ext_dividedPower_mul (i := i)
    (f := kashiwaraE D i ∘ₗ kashiwaraF D i) (g := LinearMap.id) fun b u hu => by
      simp [kashiwaraF_dividedPower_mul hu, kashiwaraE_dividedPower_mul hu]) x

lemma kashiwaraF_iterate_dividedPower_mul {i : I} {u : NegativeHalf D}
    (hu : skewDerivation i u = 0) (m : ℕ) :
    (kashiwaraF D i)^[m] u = dividedPower i m * u := by
  induction m with
  | zero => simp [dividedPower, qFactorial_zero]
  | succ m ih => rw [Function.iterate_succ_apply', ih, kashiwaraF_dividedPower_mul hu]

namespace CrystalLabelling

variable {ι : Type*} (C : CrystalLabelling D ι)

lemma vec_mem (b : ι) : C.vec b ∈ crystalLattice D :=
  C.span_eq ▸ Submodule.subset_span ⟨b, rfl⟩

lemma vec_mem_span (x : NegativeHalf D) :
    x ∈ Submodule.span (RatFunc ℚ) (Set.range C.vec) := by
  rw [C.span_top]; trivial

include C in
lemma bilin_mem {x y : NegativeHalf D} (hx : x ∈ crystalLattice D) (hy : y ∈ crystalLattice D) :
    form D x y ∈ regularAtZero := by
  rw [← C.span_eq] at hx hy
  exact bilin_mem_of_mem_span C.orth.regular hx hy

include C in
lemma mem_iff {x : NegativeHalf D} : x ∈ crystalLattice D ↔ form D x x ∈ regularAtZero := by
  rw [← C.span_eq]
  exact C.orth.mem_iff (C.vec_mem_span x)

include C in
lemma mem_qMul_iff {x : NegativeHalf D} :
    x ∈ qMul (crystalLattice D) ↔ IsSmall (form D x x) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm : x ∈ crystalLattice D := qMul_le _ h
    rw [← C.span_eq] at h hm
    exact (C.orth.valueAtZero_norm hm).2.2 h
  · rw [← C.span_eq]
    exact C.orth.mem_qMul_of_isSmall (C.vec_mem_span x) h

include C in
lemma rev_mem_qMul {x : NegativeHalf D} (hx : x ∈ qMul (crystalLattice D)) :
    rev D x ∈ qMul (crystalLattice D) := by
  rw [C.mem_qMul_iff, form_rev_rev]
  exact C.mem_qMul_iff.1 hx

include C in
lemma kashiwaraE_mem_qMul (i : I) {x : NegativeHalf D} (hx : x ∈ qMul (crystalLattice D)) :
    kashiwaraE D i x ∈ qMul (crystalLattice D) := by
  rw [mem_qMul, ← map_smul]
  exact C.kashiwaraE_mem i _ hx

lemma eq_of_sub_mem_qMul {b c : ι} (h : C.vec b - C.vec c ∈ qMul (crystalLattice D)) : b = c := by
  by_contra hne
  have h1 : IsSmall (form D (C.vec b - C.vec c) (C.vec b)) := by
    change form D (C.vec b - C.vec c) (C.vec b) / RatFunc.X ∈ regularAtZero
    have := C.bilin_mem h (C.vec_mem b)
    rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at this
  rw [map_sub, LinearMap.sub_apply] at h1
  refine not_isSmall_of_sub_one (C.orth.diag b) ?_
  simpa using h1.add (C.orth.offDiag c b (Ne.symm hne))

lemma next_injective (i : I) : Function.Injective (C.next i) := fun b c h => by
  refine C.eq_of_sub_mem_qMul ?_
  have h1 := C.kashiwaraE_mem_qMul i (sub_mem (C.vec_next i c) (C.vec_next i b))
  rwa [h, sub_sub_sub_cancel_left, map_sub, kashiwaraE_kashiwaraF_apply,
    kashiwaraE_kashiwaraF_apply] at h1

lemma next_iterate_injective (i : I) (m : ℕ) : Function.Injective (C.next i)^[m] :=
  (C.next_injective i).iterate m

lemma deg_iterate (i : I) (m : ℕ) (b : ι) :
    C.deg ((C.next i)^[m] b) = single i m + C.deg b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', C.deg_next, ih, ← add_assoc, ← Finsupp.single_add, add_comm 1]

lemma eps_iterate (i : I) (m : ℕ) (b : ι) : C.eps i ((C.next i)^[m] b) = C.eps i b + m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', C.eps_next, ih]; omega

lemma vec_iterate (i : I) (m : ℕ) (b : ι) :
    C.vec ((C.next i)^[m] b) - (kashiwaraF D i)^[m] (C.vec b) ∈ qMul (crystalLattice D) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h2 := add_mem (C.vec_next i ((C.next i)^[m] b)) (map_mem_qMul _ (map_mem_wordLattice i) ih)
    rwa [map_sub, sub_add_sub_cancel] at h2

/-- Every label is reached from one with `ε_i = 0` by `ε_i` steps of `f̃_i`. -/
lemma exists_iterate (i : I) (b : ι) :
    ∃ c, C.eps i c = 0 ∧ (C.next i)^[C.eps i b] c = b := by
  suffices key : ∀ m b, C.eps i b = m → ∃ c, C.eps i c = 0 ∧ (C.next i)^[m] c = b from key _ b rfl
  intro m
  induction m with
  | zero => exact fun b hb => ⟨b, hb, rfl⟩
  | succ m ih =>
    intro b hb
    obtain ⟨c, rfl⟩ := C.exists_next i b (by omega)
    rw [C.eps_next] at hb
    obtain ⟨d, hd, rfl⟩ := ih c (by omega)
    exact ⟨d, hd, Function.iterate_succ_apply' _ _ _⟩

lemma exists_eq_next {b : ι} (hb : b ≠ C.one) : ∃ i c, C.next i c = b := by
  obtain ⟨i, hi⟩ := C.exists_eps b hb
  exact ⟨i, C.exists_next i b hi⟩

lemma eq_one_of_deg_eq_zero {b : ι} (hb : C.deg b = 0) : b = C.one := by
  by_contra hne
  obtain ⟨i, c, rfl⟩ := C.exists_eq_next hne
  simpa [C.deg_next] using DFunLike.congr_fun hb i

variable (n : I → ℕ)

/-- The labels whose class has a non-zero image in `L(λ)/qL(λ)`. -/
def surviving : Set ι :=
  {b | QuantumGroup.projHighestWeight D n (C.vec b) ∉
    qMul (QuantumGroup.highestWeightCrystalLattice D n)}

/-- Compatibility with `V(λ)`: the images of the surviving labels are orthonormal modulo `q` and
span `L(λ)`, `f̃_i` keeps a label that does not survive from surviving, and from a surviving label
with `ε_i = 0` no more steps lead out of the surviving ones than its weight allows. -/
structure IsCompatible : Prop where
  orth : IsNearlyOrthonormal (QuantumGroup.polarisation D n)
    fun b : C.surviving n => QuantumGroup.projHighestWeight D n (C.vec b)
  span_eq : Submodule.span regularAtZero
      ((fun b => QuantumGroup.projHighestWeight D n (C.vec b)) '' C.surviving n) =
    QuantumGroup.highestWeightCrystalLattice D n
  next_notMem : ∀ i b, b ∉ C.surviving n → C.next i b ∉ C.surviving n
  weight_lt : ∀ i b m, b ∈ C.surviving n → C.eps i b = 0 → (C.next i)^[m] b ∉ C.surviving n →
    QuantumGroup.degreeWeight D n (C.deg b) i < m

end CrystalLabelling

end NegativeHalf

end Canon

end
