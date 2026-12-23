/-
Entries of the double braiding at lowest vectors and lowest functionals.
-/
import Canon.Lemmas.StatementNotions.GenusOne.LoopImage

/-!
# Entries at lowest vectors

The R-matrix with one leg in the quantum group `U` maps a vector `v` of weight `-x` that the `F_i`
kill to `v ⊗ K_x`.  So the entries of `R₂₁ R` at `v` are those of `R₂₁` times `K_x`, and there is a
similar formula for functionals that the `E_i` kill.

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.entriesOf_matrix_lowest`: the entries at a lowest
  vector.
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.entriesOf_matrix_lowest'`: the entries at a lowest
  functional.
-/

open TensorProduct
open QuantumGroup ChainFactorization FurtherTheory.CharacterVariety
open Uq.latticeSpecialization (K K_mul_K K_zero)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

section Words

omit [Fintype I]

variable {A N : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup N] [Module ℂ N] {X : I → ℕ → A}
  (hX : ∀ i, X i 0 = 1) {ρ : A →ₐ[ℂ] Module.End ℂ N} {ν : I →₀ ℕ} (hν : ν ≠ 0) {u : A}
  (hu : u ∈ Submodule.span ℂ {a | ∃ w : List (I × ℕ),
    (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧ (w.map fun p => X p.1 p.2).prod = a})
include hX hν hu

/-- Words of positive degree kill a vector that their letters kill. -/
theorem apply_eq_zero_of_mem_span {v : N} (hv : ∀ i r, r ≠ 0 → ρ (X i r) v = 0) : ρ u v = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (LinearMap.applyₗ v ∘ₗ ρ.toLinearMap))).2 ?_ hu
  rintro _ ⟨w, rfl, rfl⟩
  clear hu
  change ρ _ v = 0
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hν
  | append_singleton w p ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, map_mul,
      Module.End.mul_apply]
    by_cases hp : p.2 = 0
    · rw [hp, hX, map_one, Module.End.one_apply]
      refine ih ?_
      simpa [hp] using hν
    · rw [hv _ _ hp, map_zero]

/-- Words of positive degree kill a functional that their letters kill. -/
theorem comp_eq_zero_of_mem_span {ψ : Module.Dual ℂ N} (hψ : ∀ i r, r ≠ 0 → ψ ∘ₗ ρ (X i r) = 0) :
    ψ ∘ₗ ρ u = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (LinearMap.llcomp ℂ N N ℂ ψ ∘ₗ ρ.toLinearMap))).2
    ?_ hu
  rintro _ ⟨w, rfl, rfl⟩
  clear hu
  change ψ ∘ₗ ρ _ = 0
  induction w with
  | nil => exact absurd rfl hν
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
    by_cases hp : p.2 = 0
    · rw [hp, hX, map_one]
      refine ih ?_
      simpa [hp] using hν
    · rw [hψ _ _ hp, LinearMap.zero_comp]

end Words

namespace HalfRMatrix

variable {P : HalfRMatrix G q}

variable {V : FreeLusztigRep G ℂ q}

/-- An entry of `R₂₁ R` with terms along a family of indices. -/
theorem entriesOf_matrix_eq_finsum {κ : Type*} {i : κ → (P.ι × Λ) × P.ι × Λ}
    (hi : Function.Injective i) {ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)}
    (h : ∀ m x n y, ξ (P.entryOperator V m x n y) ≠ 0 → ((m, x), n, y) ∈ Set.range i) :
    entriesOf (P.matrix V) ξ =
      ∑ᶠ k, ξ (P.entryOperator V (i k).1.1 (i k).1.2 (i k).2.1 (i k).2.2) •
        (P.f (i k).1.1 * K ℂ G.weightDatum q (-(i k).1.2) *
          (P.e (i k).2.1 * K ℂ G.weightDatum q (-(i k).2.2))) := by
  obtain ⟨S, hS, h0⟩ := P.exists_entriesOf_matrix V
  rw [h0, ← finsum_mem_range (f := fun p : (P.ι × Λ) × P.ι × Λ =>
    ξ (P.entryOperator V p.1.1 p.1.2 p.2.1 p.2.2) • (P.f p.1.1 * K ℂ G.weightDatum q (-p.1.2) *
      (P.e p.2.1 * K ℂ G.weightDatum q (-p.2.2)))) hi, ← finsum_eq_sum_of_support_subset,
    ← finsum_mem_univ]
  · refine finsum_mem_inter_support_eq' _ _ _ fun p hp => ?_
    simp only [Set.mem_univ, true_iff]
    exact h _ _ _ _ fun h1 => hp (by beta_reduce; rw [h1, zero_smul])
  · intro p hp
    by_contra h1
    exact hp (by beta_reduce; rw [hS p h1, map_zero, zero_smul])

/-- The basis in the divided powers of the `F_i` kills a lowest vector in positive degree. -/
theorem rho_lower_eq_zero {v : V.obj.V}
    (hF : ∀ i r, r ≠ 0 → V.obj.ρ (RestrictedUq.F _ ℂ q i r) v = 0) {n : P.ι} (hn : P.deg n ≠ 0) :
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n)) v = 0 :=
  apply_eq_zero_of_mem_span (RestrictedUq.F_zero _ _ _) (ρ := V.obj.ρ.comp _) hn
    ((P.span_lower _).le (Submodule.subset_span ⟨n, rfl, rfl⟩)) fun i r hr => by
      rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_F, hF i r hr]

/-- The basis in the divided powers of the `E_i` kills a lowest functional in positive degree. -/
theorem comp_rho_raise_eq_zero {ψ : Module.Dual ℂ V.obj.V}
    (hE : ∀ i r, r ≠ 0 → ψ ∘ₗ V.obj.ρ (RestrictedUq.E _ ℂ q i r) = 0) {n : P.ι}
    (hn : P.deg n ≠ 0) : ψ ∘ₗ V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise n)) = 0 :=
  comp_eq_zero_of_mem_span (RestrictedUq.E_zero _ _ _) (ρ := V.obj.ρ.comp _) hn
    ((P.span_raise _).le (Submodule.subset_span ⟨n, rfl, rfl⟩)) fun i r hr => by
      rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_E, hE i r hr]

/-- Scalars at the one index that acts on the unit object are dual. -/
private theorem mul_eq_one {ι : Type*} {n₀ : ι} {a b : ℂ}
    {u : ι → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
    {d : ι → Uq.latticeSpecialization ℂ G.weightDatum q} (hu : u n₀ = a • 1) (hd : d n₀ = b • 1)
    (h0 : ∀ n ≠ n₀, (trivialFree G q).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u n)) = 0)
    (h : ∑ᶠ p : ι × Λ, ((trivialFree G q).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) *
      (trivialFree G q).obj.proj p.2) ⊗ₜ[ℂ] (d p.1 * K ℂ G.weightDatum q (-p.2)) = 1)
    (hU : (1 : Uq.latticeSpecialization ℂ G.weightDatum q) ≠ 0) : a * b = 1 := by
  have h1 := entriesOf_unitFunctional h
  rw [finsum_eq_single _ (n₀, 0), entriesOf_tmul, hu, hd, neg_zero, K_zero, mul_one, map_smul,
    map_one, map_smul, map_one, smul_mul_assoc, one_mul, map_smul, smul_smul] at h1
  · have h2 : unitFunctional G q ((trivialFree G q).obj.proj 0) = 1 :=
      LusztigRep.proj_of_mem _ ((singleDegree_self ℂ ℂ (0 : Λ)).ge trivial)
    rw [h2, smul_eq_mul, mul_one] at h1
    exact smul_left_injective ℂ hU (h1.trans (one_smul ℂ 1).symm)
  · rintro ⟨n, x⟩ hn
    by_cases hx : x = 0
    · rw [h0 n fun h => hn (by rw [h, hx]), zero_mul, zero_tmul]
    · have h2 : (trivialFree G q).obj.proj x = 0 := LinearMap.ext fun v =>
        eq_zero_of_mem_singleDegree ℂ ℂ hx ((trivialFree G q).obj.proj_mem x v)
      rw [h2, mul_zero, zero_tmul]

/-- **The index of degree zero**, at which the dual bases have dual scalars. -/
theorem IsRMatrix.exists_index_zero (hP : P.IsRMatrix) : ∃ n₀, (∀ n, P.deg n = 0 ↔ n = n₀) ∧
    (∃ a b : ℂ, a * b = 1 ∧ P.lower n₀ = a • 1 ∧ P.e n₀ = b • 1) ∧
    ∃ a b : ℂ, a * b = 1 ∧ P.raise n₀ = a • 1 ∧ P.f n₀ = b • 1 := by
  have h1 : (1 : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q) ≠ 0 := fun h => by
    have h1 := congrArg (fun u => (trivialFree G q).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q u)) h
    simp only [map_one, map_zero] at h1
    exact one_ne_zero (α := ℂ) (LinearMap.congr_fun h1 (1 : ℂ))
  obtain ⟨n₀, hn₀, ⟨b, hb0, hb⟩, ⟨b', -, hb'⟩, ⟨a', ha'⟩, a, ha⟩ := P.exists_index (w₀ := [])
    (fun _ => eq_nil_of_sum_single_eq) h1
  simp only [List.map_nil, List.sum_nil, List.prod_nil] at hn₀ hb hb' ha ha'
  have hU : (1 : Uq.latticeSpecialization ℂ G.weightDatum q) ≠ 0 := fun h =>
    P.linearIndependent.ne_zero (n₀, 0, n₀) (by rw [← one_mul (_ * _), h, zero_mul])
  have hl : P.lower n₀ = a⁻¹ • 1 := by
    rw [ha, inv_smul_smul₀]
    exact fun h => h1 (by rw [ha, h, zero_smul])
  have hr : P.raise n₀ = a'⁻¹ • 1 := by
    rw [ha', inv_smul_smul₀]
    exact fun h => h1 (by rw [ha', h, zero_smul])
  refine ⟨n₀, hn₀, ⟨a⁻¹, b, mul_eq_one hl hb (fun n hn => ?_) hP.lower_unit hU, hl, hb⟩, a'⁻¹, b',
    mul_eq_one hr hb' (fun n hn => ?_) hP.upper_unit hU, hr, hb'⟩
  · exact LinearMap.ext fun v => rho_lower_eq_zero (V := trivialFree G q) (fun i r hr => by
      have h := RestrictedUq.trivialRep_F G.latticeDatum ℂ q i r
      rw [if_neg hr] at h
      exact LinearMap.congr_fun h v) (mt (hn₀ n).1 hn)
  · exact comp_rho_raise_eq_zero (V := trivialFree G q) (ψ := LinearMap.id (R := ℂ) (M := ℂ))
      (fun i r hr => by
        have h := RestrictedUq.trivialRep_E G.latticeDatum ℂ q i r
        rwa [if_neg hr] at h) (mt (hn₀ n).1 hn)

/-- **The entries of `R₂₁ R` at a lowest vector.** -/
theorem IsRMatrix.entriesOf_matrix_lowest (hP : P.IsRMatrix) (V : FreeLusztigRep G ℂ q)
    {x : Λ} {v : V.obj.V} (hv : v ∈ V.obj.weight (-x))
    (hF : ∀ i r, r ≠ 0 → V.obj.ρ (RestrictedUq.F _ ℂ q i r) v = 0) (ψ : Module.Dual ℂ V.obj.V) :
    entriesOf (P.matrix V) (ψ ∘ₗ LinearMap.applyₗ (R := ℂ) v) =
      (∑ᶠ m, ψ (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise m)) v) • P.f m) *
        K ℂ _ q (2 • x) := by
  obtain ⟨n₀, hn₀, ⟨a, b, hab, ha, hb⟩, -⟩ := hP.exists_index_zero
  have hK : Function.Injective (AddMonoidHom.mulRight (K ℂ G.weightDatum q (2 • x))) :=
    fun u w h => by
    have h1 := congrArg (· * K ℂ G.weightDatum q (-(2 • x))) h
    simpa [mul_assoc, K_mul_K, K_zero] using h1
  have hl (u : V.obj.V) : V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n₀)) u = a • u := by
    rw [ha, map_smul, map_one, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply]
  rw [entriesOf_matrix_eq_finsum (i := fun m => ((m, -x), n₀, -x)) (fun m m' h => by simpa using h)]
  · refine Eq.trans (finsum_congr fun m => ?_) (AddMonoidHom.map_finsum_of_injective _ hK _).symm
    change ψ (V.obj.ρ _ (V.obj.proj (-x) (V.obj.ρ _ (V.obj.proj (-x) v)))) • _ = _ • P.f m * _
    rw [V.obj.proj_of_mem hv, hl, map_smul, V.obj.proj_of_mem hv, map_smul, map_smul, hb, neg_neg,
      smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, mul_assoc, K_mul_K, two_nsmul, smul_eq_mul,
      mul_right_comm, hab, one_mul, smul_mul_assoc]
  · intro m y n z h
    change ψ (V.obj.ρ _ (V.obj.proj y (V.obj.ρ _ (V.obj.proj z v)))) ≠ 0 at h
    obtain rfl : z = -x := by
      by_contra hz
      exact h (by rw [V.obj.proj_of_mem_of_ne hv (Ne.symm hz)]; simp)
    rw [V.obj.proj_of_mem hv] at h
    obtain rfl : n = n₀ := by
      by_contra hn
      exact h (by rw [rho_lower_eq_zero hF (mt (hn₀ n).1 hn)]; simp)
    obtain rfl : y = -x := by
      by_contra hy
      exact h (by rw [hl, map_smul, V.obj.proj_of_mem_of_ne hv (Ne.symm hy)]; simp)
    exact ⟨m, rfl⟩

/-- **The entries of `R₂₁ R` at a lowest functional.** -/
theorem IsRMatrix.entriesOf_matrix_lowest' (hP : P.IsRMatrix) (V : FreeLusztigRep G ℂ q)
    {x y : Λ} {ψ : Module.Dual ℂ V.obj.V} (hψ : ψ ∘ₗ V.obj.proj (-x) = ψ)
    (hE : ∀ i r, r ≠ 0 → ψ ∘ₗ V.obj.ρ (RestrictedUq.E _ ℂ q i r) = 0) {v : V.obj.V}
    (hv : v ∈ V.obj.weight y) :
    entriesOf (P.matrix V) (ψ ∘ₗ LinearMap.applyₗ (R := ℂ) v) = K ℂ _ q x *
      (∑ᶠ n, ψ (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n)) v) • P.e n) *
        K ℂ _ q (-y) := by
  obtain ⟨n₀, hn₀, -, a, b, hab, ha, hb⟩ := hP.exists_index_zero
  have hK : Function.Injective ((AddMonoidHom.mulRight (K ℂ G.weightDatum q (-y))).comp
      (AddMonoidHom.mulLeft (K ℂ G.weightDatum q x))) := fun u w h => by
    have h1 := congrArg (K ℂ G.weightDatum q (-x) * · * K ℂ G.weightDatum q y) h
    simpa [mul_assoc, K_mul_K, K_zero, ← mul_assoc (K ℂ G.weightDatum q (-x))] using h1
  have hψ' (u : V.obj.V) : ψ (V.obj.proj (-x) u) = ψ u := LinearMap.congr_fun hψ u
  have hl (u : V.obj.V) : V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise n₀)) u = a • u := by
    rw [ha, map_smul, map_one, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply]
  rw [entriesOf_matrix_eq_finsum (i := fun n => ((n₀, -x), n, y)) (fun m m' h => by simpa using h)]
  · refine Eq.trans (finsum_congr fun n => ?_) (AddMonoidHom.map_finsum_of_injective _ hK _).symm
    change ψ (V.obj.ρ _ (V.obj.proj (-x) (V.obj.ρ _ (V.obj.proj y v)))) • _ =
      K ℂ G.weightDatum q x * (ψ _ • P.e n) * K ℂ G.weightDatum q (-y)
    rw [V.obj.proj_of_mem hv, hl, map_smul, hψ', hb, neg_neg, smul_mul_assoc, one_mul,
      smul_mul_assoc, smul_smul, smul_eq_mul, mul_right_comm, hab, one_mul, mul_smul_comm,
      smul_mul_assoc, mul_assoc]
  · intro m w n z h
    change ψ (V.obj.ρ _ (V.obj.proj w (V.obj.ρ _ (V.obj.proj z v)))) ≠ 0 at h
    obtain rfl : z = y := by
      by_contra hz
      exact h (by rw [V.obj.proj_of_mem_of_ne hv (Ne.symm hz)]; simp)
    obtain rfl : m = n₀ := by
      by_contra hm
      exact h (LinearMap.congr_fun (comp_rho_raise_eq_zero hE (mt (hn₀ m).1 hm)) _)
    obtain rfl : w = -x := by
      by_contra hw
      refine h ?_
      rw [hl, map_smul, ← hψ', V.obj.proj_of_mem_of_ne (V.obj.proj_mem w _) hw, map_zero, smul_zero]
    exact ⟨n, rfl⟩

end HalfRMatrix

end StatementNotions.GenusOne

end
