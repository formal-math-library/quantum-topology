/-
The signature of a closed oriented manifold of dimension divisible by four exists and is unique.
-/
import Canon.Manifold.Signature
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.SignaturePointValue
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Existence and uniqueness of the signature of a closed manifold

For a chain `z` of degree `2m` on a space `X` whose boundary is carried by a subset `S`, the
pairing `(φ, ψ) ↦ ⟨φ ∪ ψ, z⟩` of relative cocycles vanishes as soon as one argument is the
coboundary of a relative cochain, so that `φ ↦ ⟨φ ∪ φ, z⟩` is a quadratic form on the relative
cohomology `H^m(X, S; ℝ)`.  Hence an oriented manifold has a signature as soon as it has a
fundamental cycle.  On a compact manifold without boundary fundamental cycles exist and any two
of them differ by a boundary, on which cup squares of cocycles vanish; so the intersection
form, and with it the signature, does not depend on the fundamental cycle.

## Main results

* `Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem`: the quadratic form
  `φ ↦ ⟨φ ∪ φ, z⟩` on relative cohomology.
* `Manifold.exists_isSignature_of_isFundamentalCycle`: a manifold with a fundamental cycle has a
  signature.
* `Manifold.IsSignature.eq_of_compactSpace`: a closed manifold has at most one signature.
* `Manifold.existsUnique_isSignature`: a closed oriented manifold of dimension `4k` has exactly
  one signature.
-/

open scoped Manifold
open Module AlgebraicTopology CategoryTheory Simplicial Opposite

namespace Manifold

universe u

namespace IntersectionForm

variable {X : Type u} [TopologicalSpace X]

/-- The map underlying the pull-back of a singular simplex along a morphism of the simplex
category. -/
theorem toMap_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (s : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) s =
      SingularSimplex.toMap σ (stdSimplex.map f.toOrderHom s) := by
  conv_lhs => rw [← SingularSimplex.ofMap_toMap σ]
  rfl

/-- A cochain that vanishes on the singular simplices with image in `S` vanishes on the chains
carried by `S`. -/
theorem linearCombination_eq_zero_of_mem_singularChainsIn {A : Type*} [AddCommGroup A]
    {S : Set X} {n : ℕ} {θ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A}
    (hθ : ∀ σ, (∀ s, SingularSimplex.toMap σ s ∈ S) → θ σ = 0) {c : singularChain X n}
    (hc : c ∈ singularChainsIn X S n) : Finsupp.linearCombination ℤ θ c = 0 := by
  obtain ⟨c', rfl⟩ := hc
  rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  have h0 : θ ∘ ((TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict S))).app
      (op ⦋n⦌)) = 0 := by
    funext τ
    exact hθ _ fun s => by
      rw [toMap_map_restrict]
      exact (SingularSimplex.toMap τ s).2
  rw [h0, Finsupp.linearCombination_zero, LinearMap.zero_apply]

/-- The value of a real cochain on the boundary of a chain is the value of its coboundary on
the chain. -/
theorem linearCombination_singularChainBoundary_real (n : ℕ) (θ : singularCochain X ℝ n)
    (w : singularChain X (n + 1)) :
    Finsupp.linearCombination ℤ θ (singularChainBoundary X (n + 1) w) =
      Finsupp.linearCombination ℤ (singularCoboundary ℝ X ℝ n θ) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s k =>
    simp only [singularChainBoundary, singularCoboundary_apply_eq_sum, LinearMap.sum_apply,
      LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum,
      map_zsmul, Finsupp.linearCombination_single, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The value of a real cochain on an integral chain, as a linear map of the cochain. -/
noncomputable def chainEval {n : ℕ} (z : singularChain X n) : singularCochain X ℝ n →ₗ[ℝ] ℝ where
  toFun θ := Finsupp.linearCombination ℤ θ z
  map_add' θ θ' := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' r θ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply, RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _

variable (S : Set X) {m : ℕ} (z : singularChain X (m + m))

/-- The pairing `(φ, ψ) ↦ ⟨φ ∪ ψ, z⟩` on relative `m`-cocycles of the pair `(X, S)`. -/
noncomputable def cupPairing :
    relativeCocycles ℝ X ℝ S m →ₗ[ℝ] relativeCocycles ℝ X ℝ S m →ₗ[ℝ] ℝ :=
  ((cochainCup (S := TopCat.toSSet.obj (TopCat.of X)) (LinearMap.mul ℝ ℝ) m m).compr₂
    (chainEval z)).domRestrict₁₂ _ _

/-- The pairing of two relative cocycles is the value on `z` of their cup product. -/
theorem cupPairing_apply (φ ψ : relativeCocycles ℝ X ℝ S m) :
    cupPairing S z φ ψ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 ψ.1) z :=
  rfl

variable {S z}

/-- A relative cochain vanishes on the singular simplices with image in `S`. -/
theorem apply_eq_zero_of_mem_relativeCochains {n : ℕ} {χ : singularCochain X ℝ n}
    (hχ : χ ∈ relativeCochains ℝ X ℝ S n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hσ : ∀ s, SingularSimplex.toMap σ s ∈ S) : χ σ = 0 :=
  (singularCochainMap_restrict_eq_zero_iff ℝ).1 (LinearMap.mem_ker.1 hχ) σ hσ

/-- If the boundary of the chain `c` is carried by `S`, then `⟨δχ ∪ ψ, c⟩ = 0` for a cochain `χ`
and a cocycle `ψ` such that `χ ∪ ψ` vanishes on the singular simplices with image in `S`. -/
theorem linearCombination_cochainCupAux_coboundary_left {p q N : ℕ} (hN : N = p + q + 1)
    {c : singularChain X N}
    (hc : singularChainBoundary X N c ∈ singularChainsIn X S (N - 1))
    (χ : singularCochain X ℝ p) {ψ : singularCochain X ℝ q}
    (hψ : singularCoboundary ℝ X ℝ q ψ = 0)
    (h0 : ∀ σ, (∀ s, SingularSimplex.toMap σ s ∈ S) →
      cochainCupAux (LinearMap.mul ℝ ℝ) p q (p + q) χ ψ σ = 0) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) q N (singularCoboundary ℝ X ℝ p χ) ψ) c = 0 := by
  subst hN
  have hleib := singularCoboundary_cochainCupAux (R := ℝ) (X := X) (LinearMap.mul ℝ ℝ) p q χ ψ
  rw [hψ, map_zero, smul_zero, add_zero] at hleib
  rw [← hleib, ← linearCombination_singularChainBoundary_real]
  exact linearCombination_eq_zero_of_mem_singularChainsIn h0 hc

/-- If the boundary of the chain `c` is carried by `S`, then `⟨ψ ∪ δχ, c⟩ = 0` for a cocycle `ψ`
and a cochain `χ` such that `ψ ∪ χ` vanishes on the singular simplices with image in `S`. -/
theorem linearCombination_cochainCupAux_coboundary_right {p q N : ℕ} (hN : N = p + q + 1)
    {c : singularChain X N}
    (hc : singularChainBoundary X N c ∈ singularChainsIn X S (N - 1))
    (χ : singularCochain X ℝ q) {ψ : singularCochain X ℝ p}
    (hψ : singularCoboundary ℝ X ℝ p ψ = 0)
    (h0 : ∀ σ, (∀ s, SingularSimplex.toMap σ s ∈ S) →
      cochainCupAux (LinearMap.mul ℝ ℝ) p q (p + q) ψ χ σ = 0) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) p (q + 1) N ψ (singularCoboundary ℝ X ℝ q χ)) c = 0 := by
  subst hN
  have hleib := singularCoboundary_cochainCupAux (R := ℝ) (X := X) (LinearMap.mul ℝ ℝ) p q ψ χ
  rw [hψ, map_zero, LinearMap.zero_apply, zero_add] at hleib
  have h1 : Finsupp.linearCombination ℤ (singularCoboundary ℝ X ℝ (p + q)
      (cochainCupAux (LinearMap.mul ℝ ℝ) p q (p + q) ψ χ)) c = 0 := by
    rw [← linearCombination_singularChainBoundary_real]
    exact linearCombination_eq_zero_of_mem_singularChainsIn h0 hc
  rw [hleib] at h1
  have h2 : chainEval c ((-1 : ℤ) ^ p • cochainCupAux (LinearMap.mul ℝ ℝ) p (q + 1) (p + q + 1) ψ
      (singularCoboundary ℝ X ℝ q χ)) = 0 := h1
  rw [map_zsmul] at h2
  rcases neg_one_pow_eq_or ℤ p with hp | hp
  · rw [hp, one_zsmul] at h2
    exact h2
  · rw [hp, neg_one_zsmul, neg_eq_zero] at h2
    exact h2

/-- If the boundary of `z` is carried by `S`, the pairing vanishes when its first argument is
the coboundary of a relative cochain. -/
theorem cupPairing_eq_zero_left
    (hz : singularChainBoundary X (m + m) z ∈ singularChainsIn X S (m + m - 1))
    {φ : relativeCocycles ℝ X ℝ S m} (hφ : φ.1 ∈ relativeCoboundaries ℝ X ℝ S m)
    (ψ : relativeCocycles ℝ X ℝ S m) : cupPairing S z φ ψ = 0 := by
  cases m with
  | zero =>
    have h0 : φ.1 = 0 := (Submodule.mem_bot ℝ).1 hφ
    rw [cupPairing_apply, h0, map_zero, LinearMap.zero_apply, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  | succ p =>
    obtain ⟨χ, hχ, hχφ⟩ := hφ
    rw [cupPairing_apply, ← hχφ]
    refine linearCombination_cochainCupAux_coboundary_left (by omega) hz χ ψ.2.2 fun σ hσ => ?_
    rw [cochainCupAux_apply, apply_eq_zero_of_mem_relativeCochains hχ _ fun s => by
      rw [toMap_map]
      exact hσ _, map_zero, LinearMap.zero_apply]

/-- If the boundary of `z` is carried by `S`, the pairing vanishes when its second argument is
the coboundary of a relative cochain. -/
theorem cupPairing_eq_zero_right
    (hz : singularChainBoundary X (m + m) z ∈ singularChainsIn X S (m + m - 1))
    {φ : relativeCocycles ℝ X ℝ S m} (hφ : φ.1 ∈ relativeCoboundaries ℝ X ℝ S m)
    (ψ : relativeCocycles ℝ X ℝ S m) : cupPairing S z ψ φ = 0 := by
  cases m with
  | zero =>
    have h0 : φ.1 = 0 := (Submodule.mem_bot ℝ).1 hφ
    rw [cupPairing_apply, h0, map_zero, Finsupp.linearCombination_zero, LinearMap.zero_apply]
  | succ p =>
    obtain ⟨χ, hχ, hχφ⟩ := hφ
    rw [cupPairing_apply, ← hχφ]
    refine linearCombination_cochainCupAux_coboundary_right (by omega) hz χ ψ.2.2 fun σ hσ => ?_
    rw [cochainCupAux_apply, apply_eq_zero_of_mem_relativeCochains hχ _ fun s => by
      rw [toMap_map]
      exact hσ _, map_zero]

/-- **The intersection form exists**: if the boundary of the chain `z` is carried by `S`, the
values `⟨φ ∪ φ, z⟩` on relative cocycles are those of a quadratic form on the relative cohomology
`H^m(X, S; ℝ)`. -/
theorem exists_quadraticForm_of_boundary_mem
    (hz : singularChainBoundary X (m + m) z ∈ singularChainsIn X S (m + m - 1)) :
    ∃ Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S m),
      ∀ φ : relativeCocycles ℝ X ℝ S m, Q (Submodule.Quotient.mk φ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 φ.1) z := by
  have hN : (relativeCoboundaries ℝ X ℝ S m).submoduleOf (relativeCocycles ℝ X ℝ S m) ≤
      LinearMap.ker (cupPairing S z) := fun φ hφ =>
    LinearMap.mem_ker.2 (LinearMap.ext fun ψ => cupPairing_eq_zero_left hz hφ ψ)
  have hN' : (relativeCoboundaries ℝ X ℝ S m).submoduleOf (relativeCocycles ℝ X ℝ S m) ≤
      LinearMap.ker (cupPairing S z).flip := fun φ hφ =>
    LinearMap.mem_ker.2 (LinearMap.ext fun ψ => cupPairing_eq_zero_right hz hφ ψ)
  exact ⟨LinearMap.BilinMap.toQuadraticMap ((cupPairing S z).liftQ₂ _ _ hN hN'), fun φ => rfl⟩

end IntersectionForm

section Exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  {o : Orientation J W} {k : ℕ}

/-- **A manifold with a fundamental cycle has a signature**: the intersection form of the
fundamental cycle is a quadratic form on `H^{2k}(W, ∂W; ℝ)`. -/
theorem exists_isSignature_of_isFundamentalCycle {z : singularChain W (2 * k + 2 * k)}
    (hz : IsFundamentalCycle o z) : ∃ s : ℤ, IsSignature k o s := by
  obtain ⟨Q, hQ⟩ := IntersectionForm.exists_quadraticForm_of_boundary_mem hz.2.1
  exact ⟨_, isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨z, Q, hz, hQ, rfl⟩⟩

end Exists

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [T2Space W] [CompactSpace W] [BoundarylessManifold J W] {o : Orientation J W} {k : ℕ}

/-- **A closed manifold has at most one signature.**  On a compact manifold without boundary
any two fundamental cycles differ by a boundary, and the cup square of a cocycle vanishes on
boundaries; so the intersection form, and with it the signature, does not depend on the
fundamental cycle. -/
theorem IsSignature.eq_of_compactSpace {s s' : ℤ} (h : IsSignature k o s)
    (h' : IsSignature k o s') : s = s' := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  obtain ⟨z', Q', hz', hQ', rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h'
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
  have hQQ : Q = Q' := by
    ext x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hcocycle : singularCoboundary ℝ W ℝ (2 * k + 2 * k)
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) = 0 :=
      mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2.2 φ.2.2)
    have h1 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1)
        (singularChainBoundary W (2 * k + 2 * k + 1) w) = 0 := by
      rw [IntersectionForm.linearCombination_singularChainBoundary_real, hcocycle,
        Finsupp.linearCombination_zero, LinearMap.zero_apply]
    rw [hw, map_sub, sub_eq_zero] at h1
    rw [hQ, hQ', h1]
  rw [hQQ]

/-- **A closed oriented manifold of dimension `4k` has exactly one signature.**  It has a
fundamental cycle, and any two fundamental cycles give the same intersection form. -/
theorem existsUnique_isSignature (hE : finrank ℝ E = 2 * k + 2 * k) (o : Orientation J W) :
    ∃! s : ℤ, IsSignature k o s := by
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace o hE
  obtain ⟨s, hs⟩ := exists_isSignature_of_isFundamentalCycle hz
  exact ⟨s, hs, fun s' hs' => hs'.eq_of_compactSpace hs⟩

end Closed

end Manifold
