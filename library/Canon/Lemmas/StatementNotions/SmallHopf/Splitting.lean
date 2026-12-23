/-
The integral of the small quantum group and the Steinberg object.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Block
import Canon.Lemmas.StatementNotions.SmallHopf.BlockTrace
import Canon.Lemmas.StatementNotions.SmallHopf.SemisimpleAverage
import Canon.Lemmas.StatementNotions.SmallHopf.SteinbergTwist

/-!
# The splitting of the integral

The Steinberg object of the small quantum group and its products with characters have blocks: the
translates of one central idempotent.  On them the integral is a trace.  On the rest the averages
over the integral vanish.

## Main results

* `StatementNotions.SmallHopf.exists_sum_translates`: the translates of a block.
* `StatementNotions.SmallHopf.exists_splitting`: the integral.
-/

open QuantumGroup ChainFactorization

namespace StatementNotions.SmallHopf

section Translates

variable {k H L : Type*} [Field k] [Ring H] [Algebra k H] [AddCommGroup L] [Module k L]
  {ρ : H →ₐ[k] Module.End k L} (hρ : Function.Surjective ρ) {b : H} (hb : ∀ h, b * h = h * b)
  (hb1 : ρ b = 1) (hb0 : ∀ a, ρ a = 0 → b * a = 0)
include hρ hb0

/-- A central idempotent contains the block or does not meet it. -/
private theorem mul_eq_zero_or_mul_eq_self {c : H} (hc : ∀ h, c * h = h * c) (hcc : c * c = c) :
    b * c = 0 ∨ b * c = b := by
  have h1 : ρ c ∈ Subalgebra.center k (Module.End k L) := by
    refine Subalgebra.mem_center_iff.2 fun f => ?_
    obtain ⟨h, rfl⟩ := hρ f
    rw [← map_mul, ← map_mul, hc]
  rw [Algebra.IsCentral.center_eq_bot] at h1
  obtain ⟨z, hz⟩ := Algebra.mem_bot.1 h1
  rcases eq_or_ne z 0 with rfl | hz0
  · exact .inl (hb0 c (by rw [← hz, map_zero]))
  · have h2 := congrArg ρ hcc
    rw [map_mul, ← hz, ← Algebra.smul_def] at h2
    nth_rw 2 [Algebra.algebraMap_eq_smul_one] at h2
    have h3 := hb0 (c - 1) (by
      rw [map_sub, map_one, sub_eq_zero, ← hz]
      exact smul_right_injective _ hz0 h2)
    rw [mul_sub, mul_one, sub_eq_zero] at h3
    exact .inr h3

include hb hb1

/-- **The translates of a block** under automorphisms of the algebra are finitely many orthogonal
idempotents.  What is left is a central idempotent that kills them. -/
theorem exists_sum_translates [Module.Finite k H] [Nontrivial L] {T : Set (H ≃ₐ[k] H)}
    (hT : T.Nonempty) : ∃ (n : ℕ) (τ : Fin (n + 1) → H ≃ₐ[k] H) (e : H), (∀ j, τ j ∈ T) ∧
      ∑ j, (τ j).symm b + e = 1 ∧ e * e = e ∧ (∀ h, e * h = h * e) ∧
      ∀ τ ∈ T, e * τ.symm b = 0 := by
  have hbb : b * b = b := by
    have h := hb0 (b - 1) (by rw [map_sub, map_one, hb1, sub_self])
    rwa [mul_sub, mul_one, sub_eq_zero] at h
  have hb' : b ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((map_zero ρ).symm.trans hb1)
  have hc (τ : H ≃ₐ[k] H) (h : H) : τ b * h = h * τ b := by
    rw [← τ.apply_symm_apply h, ← map_mul, hb, map_mul]
  have hcc (τ : H ≃ₐ[k] H) : τ b * τ b = τ b := by rw [← map_mul, hbb]
  have h1 (σ τ : H ≃ₐ[k] H) : σ.symm b * τ.symm b = 0 ∨ σ.symm b * τ.symm b = σ.symm b := by
    refine (mul_eq_zero_or_mul_eq_self hρ hb0 (hc (τ.symm.trans σ)) (hcc (τ.symm.trans σ))).imp
      (fun h => ?_) fun h => ?_ <;> simpa using congrArg σ.symm h
  have h2 (σ τ : H ≃ₐ[k] H) (h : σ.symm b ≠ τ.symm b) : σ.symm b * τ.symm b = 0 := by
    rcases h1 σ τ with h3 | h3
    · exact h3
    · rcases h1 τ σ with h4 | h4
      · rw [hc σ.symm, h4]
      · exact absurd (h3.symm.trans ((hc σ.symm _).trans h4)) h
  obtain ⟨s, hsT, hs⟩ := T.exists_subset_bijOn fun τ => τ.symm b
  have h3 (σ) (hσ : σ ∈ s) (τ) (hτ : τ ∈ s) (h : σ ≠ τ) : σ.symm b * τ.symm b = 0 :=
    h2 σ τ fun h' => h (hs.injOn hσ hτ h')
  have h4 : LinearIndependent k fun τ : s => (τ : H ≃ₐ[k] H).symm b := by
    refine linearIndependent_iff'.2 fun t g hg σ hσ => ?_
    have h5 := congrArg ((σ : H ≃ₐ[k] H).symm b * ·) hg
    simp only [Finset.mul_sum, mul_zero, mul_smul_comm] at h5
    rw [Finset.sum_eq_single_of_mem σ hσ fun τ _ hτ => by
      rw [h3 σ σ.2 τ τ.2 fun h => hτ (Subtype.ext h.symm), smul_zero], hcc] at h5
    exact (smul_eq_zero.1 h5).resolve_right ((map_ne_zero_iff _ (AlgEquiv.injective _)).2 hb')
  have := h4.finite
  obtain ⟨m, ⟨φ⟩⟩ := Finite.exists_equiv_fin s
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    obtain ⟨τ, hτ⟩ := hT
    obtain ⟨σ, hσ, -⟩ := hs.surjOn ⟨τ, hτ, rfl⟩
    exact Nat.exists_eq_succ_of_ne_zero (Fin.pos (φ ⟨σ, hσ⟩)).ne'
  set τ : Fin (n + 1) → H ≃ₐ[k] H := fun j => φ.symm j
  have h5 (σ) (hσ : σ ∈ T) : (1 - ∑ j, (τ j).symm b) * σ.symm b = 0 := by
    obtain ⟨σ', hσ', h⟩ := hs.surjOn ⟨σ, hσ, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, τ j = σ' := ⟨φ ⟨σ', hσ'⟩, congrArg Subtype.val (φ.symm_apply_apply _)⟩
    have h6 : (τ j).symm b = σ.symm b := hj ▸ h
    rw [← h6, sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      fun i _ hij => h3 _ (φ.symm i).2 _ (φ.symm j).2 fun h =>
        hij (φ.symm.injective (Subtype.ext h)), hcc, sub_self]
  refine ⟨n, τ, 1 - ∑ j, (τ j).symm b, fun j => hsT (φ.symm j).2, add_sub_cancel .., ?_,
    fun h => ?_, h5⟩
  · rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero fun j _ => h5 _ (hsT (φ.symm j).2),
      sub_zero]
  · simp only [sub_mul, mul_sub, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum, hc]

end Translates

/-- The trace on the product with a line. -/
private theorem trace_rTensor {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V] (hW : Module.finrank k W = 1)
    (f : Module.End k V) : LinearMap.trace k _ (f.rTensor W) = LinearMap.trace k _ f := by
  have := Module.finite_of_finrank_eq_succ hW
  rw [LinearMap.rTensor, LinearMap.trace_tensorProduct', LinearMap.trace_id, hW, Nat.cast_one,
    mul_one]

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {L : FreeLusztigRep G ℂ q}

/-- A central element whose translates kill an element does so on irreducible representations on
which another one acts. -/
private theorem rep_eq_zero {H M : Type*} [Ring H] [Algebra ℂ H] [AddCommGroup M] [Module ℂ M]
    {ρ : H →ₐ[ℂ] Module.End ℂ M} (hρ : Hopf.IsIrreducibleRep ρ) {b e : H}
    (hb : ∀ h, b * h = h * b) (hb0 : ρ b ≠ 0) (he : e * b = 0) : ρ e = 0 := by
  have h4 : LinearMap.range (ρ b) = ⊤ := by
    refine (hρ.2 _ ?_).resolve_left fun h => hb0 (LinearMap.range_eq_bot.1 h)
    rintro a _ ⟨w, rfl⟩
    exact ⟨ρ a w, by rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hb]⟩
  refine LinearMap.ext fun w => ?_
  obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 h4 w
  rw [← Module.End.mul_apply, ← map_mul, he, map_zero]
  rfl

/-- The integral on a translate of the block. -/
private theorem apply_symm_mul_eq_trace {l : SmallHopf G q →ₗ[ℂ] ℂ} {μ : Λ →+ ℤ} {c : ℂ}
    {b : SmallHopf G q} (hc : ∀ a, l (b * a) = c * LinearMap.trace ℂ _ (rep L (K G q (-μ) * a)))
    {χ : FreeLusztigRep G ℂ q} (hχ : Module.finrank ℂ χ.obj.V = 1)
    {τ : SmallHopf G q ≃ₐ[ℂ] SmallHopf G q} (hτ : ∀ h,
      rep (ModuliGenerators.tensorObj L χ) h = (rep L (τ h)).rTensor χ.obj.V)
    (hτl : ∀ h, l (τ h) = l h) (a : SmallHopf G q) : l (τ.symm b * a) =
      c * LinearMap.trace ℂ _ ((rep L (K G q (-μ))).rTensor χ.obj.V ∘ₗ
        rep (ModuliGenerators.tensorObj L χ) a) := by
  have := L.property.1
  rw [← hτl, map_mul, AlgEquiv.apply_symm_apply, hc, hτ, ← LinearMap.rTensor_comp, map_mul]
  exact congrArg (c * ·) (trace_rTensor hχ _).symm

variable [hq : Fact (G.IsFrobeniusOrder q)] {x : Λ} {v : L.obj.V} {e : SmallHopf G q}
  (hv0 : v ≠ 0) (hvx : v ∈ L.obj.weight x) (hx : ∀ i, (orderOf q : ℤ) ∣ G.coroot i x + 1)
  (hvE : ∀ i, rep L (E G q i) v = 0) (hv : rep L e v = v)
include hv0 hvx hx hvE hv

/-- **The integral of the small quantum group** is the sum of the traces on the products of the
Steinberg object with characters and a rest on which the averages vanish. -/
theorem exists_splitting (hGq : SatisfiesRootOfUnityAssumption G q) (hgen : ∀ w, ∃ h, rep L h v = w)
    (hee : ∀ h, ∃ c : ℂ, e * h * e = c • e)
    (hS : HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ e) = e) {t : SmallHopf G q} (ht : t ≠ 0)
    (htl : Hopf.IsLeftIntegral ℂ t) (htr : Hopf.IsRightIntegral ℂ t)
    {l : SmallHopf G q →ₗ[ℂ] ℂ} (hl0 : l ≠ 0) (hl : Hopf.IsRightIntegralOn ℂ l)
    (hl' : ∀ a b, l (a * b) = l (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ b) * a))
    {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q, HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) =
      K G q μ * h * K G q (-μ)) :
    ∃ (n : ℕ) (χ : Fin (n + 1) → FreeLusztigRep G ℂ q) (e' : SmallHopf G q) (c : ℂ),
      c ≠ 0 ∧ (∀ j, Module.finrank ℂ (χ j).obj.V = 1) ∧ e' * e' = e' ∧ (∀ h, e' * h = h * e') ∧
      (∀ Q : FreeLusztigRep G ℂ q, (∀ a ∈ Ring.jacobson (SmallHopf G q), rep Q a = 0) →
        ∀ y, rep Q e' * conjMap (rep Q) t y = 0) ∧
      ∀ a, l a = c * ∑ j, LinearMap.trace ℂ _ ((rep L (K G q (-μ))).rTensor (χ j).obj.V ∘ₗ
        rep (ModuliGenerators.tensorObj L (χ j)) a) + l (e' * a) := by
  obtain ⟨hL, b, hb, hbe, hb1, hb0⟩ := exists_block ht htl htr hee hS (rep L) hv0 hv hgen
  have := nontrivial_of_ne v 0 hv0
  obtain ⟨c, hc0, hc⟩ := exists_apply_mul_eq_trace hl0 hl hl' hμ hL hb hb1 hb0
  let T : Set (SmallHopf G q ≃ₐ[ℂ] SmallHopf G q) := {τ | ∃ χ : FreeLusztigRep G ℂ q,
    Module.finrank ℂ χ.obj.V = 1 ∧
      (∀ h, rep (ModuliGenerators.tensorObj L χ) h = (rep L (τ h)).rTensor χ.obj.V) ∧
        ∀ h, l (τ h) = l h}
  have hT {χ : FreeLusztigRep G ℂ q} (hχ : Module.finrank ℂ χ.obj.V = 1) : ∃ τ ∈ T,
      ∀ h, rep (ModuliGenerators.tensorObj L χ) h = (rep L (τ h)).rTensor χ.obj.V := by
    obtain ⟨τ, h1, h2⟩ := exists_twist hχ
    exact ⟨τ, ⟨χ, hχ, h1 L, h2 l hl⟩, h1 L⟩
  have hT0 : T.Nonempty := by
    obtain ⟨χ, -, -, -, hχ⟩ := exists_character (G := G) q (z := 0) fun i => map_zero _
    exact (hT hχ).imp fun _ h => h.1
  obtain ⟨n, τ, e', hτ, he, hee', hcen, he'⟩ := exists_sum_translates hL hb hb1 hb0 hT0
  choose χ hχ hχL hχl using hτ
  refine ⟨n, χ, e', c, hc0, hχ, hee', hcen, fun Q hQ y => mul_conjMap_eq_zero htr hcen
    (fun M _ _ ρ hρ ⟨f, hf⟩ => ?_) (rep Q) hQ y, fun a => ?_⟩
  · obtain ⟨χ', hχ', h1⟩ := exists_twist_apply_ne_zero hv0 hvx hx hvE hv hGq hρ htr hf
    obtain ⟨σ, hσ, h2⟩ := hT hχ'
    refine rep_eq_zero hρ (b := σ.symm b) (fun h => ?_) (fun h => h1 σ h2 ?_) (he' σ hσ)
    · rw [← σ.symm_apply_apply h, ← map_mul, hb, map_mul]
    · rw [← hbe, map_mul, map_mul, h, zero_mul]
  · rw [Finset.mul_sum, ← Finset.sum_congr rfl fun j _ =>
      apply_symm_mul_eq_trace hc (hχ j) (hχL j) (hχl j) a, ← map_sum, ← map_add, ← Finset.sum_mul,
      ← add_mul, he, one_mul]

end StatementNotions.SmallHopf
