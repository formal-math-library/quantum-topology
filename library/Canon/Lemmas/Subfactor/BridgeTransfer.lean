import Canon.Lemmas.Subfactor.StandardRep
import Canon.Lemmas.Subfactor.BridgeFactor
import Canon.Subfactor.Index
import Canon.Subfactor.PimsnerPopa

/-!
# Finite Jones index gives a Pimsner–Popa basis

Let `N ≤ M` be von Neumann algebras on a Hilbert space, `M` a factor with a trace `τ`
(`VonNeumannAlgebra.IsTrace`). If `M` is finitely generated as a left `N`-module, in particular if
it has a finite dual basis over `N` or if the Jones index `jonesIndex N M` is finite, then the
trace-preserving conditional expectation `traceExpectation N τ` of `M` onto `N` has a finite
Pimsner–Popa basis:

* `VonNeumannAlgebra.IsTrace.exists_isQuasiBasis_of_generators`;
* `VonNeumannAlgebra.IsTrace.exists_isQuasiBasis_of_isDualBasis`;
* `VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top`.

The proof transfers the bridge theorem `TracialVector.exists_pimsnerPopa_family_of_isFactor`,
stated for von Neumann algebras in standard form, along the concrete standard representation
`gnsRep M ξ` on `gnsSpace M ξ`: the images of `M` and `N` are von Neumann algebras
(`mem_gnsImage_iff`), the image of `M` is a factor, and the standard vector is cyclic and tracial
for it; the expansion obtained there is pulled back along the injective representation.
-/

open scoped InnerProductSpace ComplexOrder ENNReal

namespace VonNeumannAlgebra

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M N : VonNeumannAlgebra H} {ξ : lp (fun _ : ι => H) 2}

/-- The vector functional of `Ω` on the image of `z ∈ M` is the vector-sum functional at `z`. -/
theorem inner_gnsVec_gnsRep_gnsVec {z : H →L[ℂ] H} (hz : z ∈ M) :
    ⟪gnsVec M ξ, gnsRep M ξ z (gnsVec M ξ)⟫_ℂ = vecSum ξ z := by
  have h := inner_gnsRep_gnsVec M ξ (one_mem M) hz
  rwa [gnsRep_one, one_apply_eq_self, star_one, one_mul] at h

/-- The representation is injective on `M` when the vector-sum functional is faithful. -/
theorem eq_of_gnsRep_eq (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0) {x y : H →L[ℂ] H}
    (hx : x ∈ M) (hy : y ∈ M) (h : gnsRep M ξ x = gnsRep M ξ y) : x = y := by
  refine sub_eq_zero.mp (eq_zero_of_gnsRep_gnsVec_eq_zero M ξ hf (sub_mem hx hy) ?_)
  rw [gnsRep_sub, h, sub_self, zero_apply]

/-- The vector `Ω` is cyclic for the image of `M`. -/
theorem isCyclic_gnsImage : TracialVector.IsCyclic (gnsImage M ξ M) (gnsVec M ξ) := by
  refine (dense_gnsRep_gnsVec M ξ).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨gnsRep M ξ x, gnsRep_mem_gnsImage hx, rfl⟩

/-- The vector `Ω` is tracial for the image of `M`. -/
theorem isTracial_gnsImage (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0) :
    TracialVector.IsTracial (gnsImage M ξ M) (gnsVec M ξ) := by
  intro S hS T hT
  obtain ⟨x, hx, rfl⟩ := (mem_gnsImage_self_iff htr hf).mp hS
  obtain ⟨y, hy, rfl⟩ := (mem_gnsImage_self_iff htr hf).mp hT
  rw [← gnsRep_mul M ξ x hy, ← gnsRep_mul M ξ y hx, inner_gnsVec_gnsRep_gnsVec (mul_mem hx hy),
    inner_gnsVec_gnsRep_gnsVec (mul_mem hy hx), htr x hx y hy]

/-- The image of a factor under the standard representation is a factor. -/
theorem isFactor_gnsImage (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0) (hM : M.IsFactorB) :
    (gnsImage M ξ M).IsFactorB := by
  intro z hz hz'
  obtain ⟨m, hm, rfl⟩ := (mem_gnsImage_self_iff htr hf).mp hz
  have hmc : m ∈ M.commutant := by
    rw [mem_commutant_iff]
    intro g hg
    refine eq_of_gnsRep_eq hf (mul_mem hg hm) (mul_mem hm hg) ?_
    rw [gnsRep_mul M ξ g hm, gnsRep_mul M ξ m hg]
    exact (mem_commutant_iff.mp hz') _ (gnsRep_mem_gnsImage hg)
  obtain ⟨c, rfl⟩ := hM m hm hmc
  exact ⟨c, by rw [gnsRep_smul, gnsRep_one]⟩

/-- The representation maps `0` to `0`. -/
theorem gnsRep_zero : gnsRep M ξ 0 = 0 := by
  have h := gnsRep_sub M ξ 0 0
  rwa [sub_self, sub_self] at h

/-- The representation commutes with finite sums. -/
theorem gnsRep_sum {κ : Type*} (s : Finset κ) (f : κ → H →L[ℂ] H) :
    gnsRep M ξ (∑ i ∈ s, f i) = ∑ i ∈ s, gnsRep M ξ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gnsRep_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gnsRep_add, ih]

/-- The standard cyclic vector is a unit vector when the vector-sum functional is a state. -/
theorem norm_gnsVec (h1 : vecSum ξ 1 = 1) : ‖gnsVec M ξ‖ = 1 := by
  have h := inner_gnsVec_gnsRep_gnsVec (M := M) (ξ := ξ) (one_mem M)
  rw [gnsRep_one, one_apply_eq_self, h1] at h
  have h3 : ((‖gnsVec M ξ‖ : ℂ)) ^ 2 = 1 :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (gnsVec M ξ)).symm.trans h
  have h2 : ‖gnsVec M ξ‖ ^ 2 = 1 := by exact_mod_cast h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

/-- **Bridge theorem, vector-sum form.** Let `N ≤ M` be von Neumann algebras, `M` a factor with a
faithful normal tracial state given by the family `ξ`, and let `E` map `M` into `N` with
`τ (E x * a) = τ (x * a)` for `a ∈ N`. If `M` is generated as a left `N`-module by finitely many
elements, then `M` has a finite Pimsner–Popa basis for `E`. -/
theorem exists_isQuasiBasis_of_generators
    (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0) (h1 : vecSum ξ 1 = 1)
    (hM : M.IsFactorB) (hNM : N ≤ M) {n : ℕ} (b : Fin n → H →L[ℂ] H) (hb : ∀ i, b i ∈ M)
    (hgen : ∀ x ∈ M, ∃ a : Fin n → H →L[ℂ] H, (∀ i, a i ∈ N) ∧ ∑ i, a i * b i = x)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (hE : ∀ x ∈ M, E x ∈ N)
    (hE' : ∀ x ∈ M, ∀ a ∈ N, vecSum ξ (E x * a) = vecSum ξ (x * a)) :
    ∃ u : Fin n → H →L[ℂ] H, Subfactor.IsQuasiBasis M E u := by
  have hNMK : gnsImage M ξ N ≤ gnsImage M ξ M := gnsImage_mono hNM
  have hcyc : TracialVector.IsCyclic (gnsImage M ξ M) (gnsVec M ξ) := isCyclic_gnsImage
  have htrK := isTracial_gnsImage htr hf
  have hΩ : ‖gnsVec M ξ‖ = 1 := norm_gnsVec h1
  have hMK := isFactor_gnsImage htr hf hM
  obtain ⟨u, hu, hexp⟩ := TracialVector.exists_pimsnerPopa_family_of_isFactor hNMK hMK hΩ hcyc
    htrK (fun i => gnsRep M ξ (b i)) (fun i => gnsRep_mem_gnsImage (hb i))
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (mem_gnsImage_self_iff htr hf).mp hx
      obtain ⟨a, ha, hsum⟩ := hgen y hy
      refine ⟨fun i => gnsRep M ξ (a i), fun i => gnsRep_mem_gnsImage (ha i), ?_⟩
      rw [← hsum, gnsRep_sum]
      exact Finset.sum_congr rfl fun i _ => (gnsRep_mul M ξ (a i) (hb i)).symm)
  choose m hm hum using fun i => (mem_gnsImage_self_iff htr hf).mp (hu i)
  refine ⟨m, hm, fun x hx => ?_⟩
  have hEm : ∀ i, E (star (m i) * x) ∈ N := fun i => hE _ (mul_mem (star_mem (hm i)) hx)
  refine eq_of_gnsRep_eq hf (sum_mem fun i _ => mul_mem (hm i) (hNM (hEm i))) hx ?_
  rw [gnsRep_sum]
  have key := hexp (gnsRep M ξ x) (gnsRep_mem_gnsImage hx)
    (fun i => gnsRep M ξ (E (star (m i) * x))) (fun i => gnsRep_mem_gnsImage (hEm i)) (by
      intro i a ha
      obtain ⟨k, hk, rfl⟩ := (mem_gnsImage_iff htr hf hNM).mp ha
      have hkM : k ∈ M := hNM hk
      rw [hum i, ← gnsRep_star, ← gnsRep_mul M ξ _ hkM, ← gnsRep_mul M ξ _ hx,
        ← gnsRep_mul M ξ _ hkM,
        inner_gnsVec_gnsRep_gnsVec (mul_mem (hNM (hEm i)) hkM),
        inner_gnsVec_gnsRep_gnsVec (mul_mem (mul_mem (star_mem (hm i)) hx) hkM),
        hE' _ (mul_mem (star_mem (hm i)) hx) k hk])
  rw [← key]
  exact Finset.sum_congr rfl fun i _ => by rw [gnsRep_mul M ξ _ (hNM (hEm i)), hum i]

/-- **Bridge theorem.** Let `N ≤ M` be von Neumann algebras, `M` a factor with a trace `τ`. If
`M` is generated as a left `N`-module by `n` elements, then `M` has a Pimsner–Popa basis with `n`
elements for the trace-preserving conditional expectation onto `N`. -/
theorem IsTrace.exists_isQuasiBasis_of_generators {τ : (H →L[ℂ] H) → ℂ}
    (hτ : M.IsTrace τ) (hM : M.IsFactorB) (hNM : N ≤ M) {n : ℕ} (b : Fin n → H →L[ℂ] H)
    (hb : ∀ i, b i ∈ M)
    (hgen : ∀ x ∈ M, ∃ a : Fin n → H →L[ℂ] H, (∀ i, a i ∈ N) ∧ ∑ i, a i * b i = x) :
    ∃ u : Fin n → H →L[ℂ] H, Subfactor.IsQuasiBasis M (traceExpectation N τ) u := by
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  refine _root_.VonNeumannAlgebra.exists_isQuasiBasis_of_generators (ξ := Ξ)
    (fun a ha b hb => by
      rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]) hΞf
    (by rw [← hΞ 1 (one_mem M), hτ.map_one]) hM hNM b hb hgen _
    (fun x hx => hτ.traceExpectation_mem hNM hx) fun x hx a ha => ?_
  rw [← hΞ _ (mul_mem (hNM (hτ.traceExpectation_mem hNM hx)) (hNM ha)),
    ← hΞ _ (mul_mem hx (hNM ha)), hτ.traceExpectation_mul hNM hx ha]

/-- **Bridge theorem for dual bases.** If the factor `M` with trace `τ` has a finite dual basis
as a left module over the von Neumann subalgebra `N`, it has a Pimsner–Popa basis of the same
length for the trace-preserving conditional expectation onto `N`. -/
theorem IsTrace.exists_isQuasiBasis_of_isDualBasis {τ : (H →L[ℂ] H) → ℂ}
    (hτ : M.IsTrace τ) (hM : M.IsFactorB) (hNM : N ≤ M) {n : ℕ} {b : Fin n → H →L[ℂ] H}
    {f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H} (hbf : IsDualBasis N M b f) :
    ∃ u : Fin n → H →L[ℂ] H, Subfactor.IsQuasiBasis M (traceExpectation N τ) u :=
  hτ.exists_isQuasiBasis_of_generators hM hNM b hbf.1 fun x hx =>
    ⟨fun i => f i x, fun i => hbf.2.1 i x hx, hbf.2.2.2.2 x hx⟩

/-- A finite Jones index provides a finite dual basis. -/
theorem exists_isDualBasis_of_jonesIndex_ne_top (h : jonesIndex N M ≠ ⊤) :
    ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H) (f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H),
      IsDualBasis N M b f := by
  by_contra hne
  simp only [not_exists] at hne
  apply h
  simp [jonesIndex, hne]

/-- **Finite Jones index gives a Pimsner–Popa basis.** For von Neumann algebras `N ≤ M` with `M` a
factor with trace `τ`, if the Jones index of `N` in `M` is finite then the trace-preserving
conditional expectation of `M` onto `N` has a finite Pimsner–Popa basis. -/
theorem exists_isQuasiBasis_of_jonesIndex_ne_top {τ : (H →L[ℂ] H) → ℂ}
    (hM : M.IsFactorB) (hNM : N ≤ M) (hτ : M.IsTrace τ) (h : jonesIndex N M ≠ ⊤) :
    ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H),
      Subfactor.IsQuasiBasis M (traceExpectation N τ) b := by
  obtain ⟨n, b, f, hbf⟩ := exists_isDualBasis_of_jonesIndex_ne_top h
  exact ⟨n, hτ.exists_isQuasiBasis_of_isDualBasis hM hNM hbf⟩

end VonNeumannAlgebra
