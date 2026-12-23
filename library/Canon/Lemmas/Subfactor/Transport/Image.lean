import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Lemmas.VonNeumann.TraceStarEquiv
import Canon.Lemmas.VonNeumann.TracialGNS
import Canon.Lemmas.VonNeumann.UltrastrongDensity

/-!
# The image of a von Neumann subalgebra under an isomorphism of factors of type II₁

A star-isomorphism `φ` of factors of type II₁ preserves the trace, hence the trace norm. So the
image under `φ` of a von Neumann subalgebra `N₁` of the first factor is again a von Neumann
algebra: an operator of the bicommutant of the image is a limit in trace norm of elements
`φ b` with `b` in `N₁`, so its preimage is a limit in trace norm of elements of `N₁`, and the
trace-preserving conditional expectation onto `N₁` shows that such a limit lies in `N₁`.

## Main statements

* `VonNeumannAlgebra.IsTrace.norm_ampApply_starAlgEquiv`: a star-isomorphism of factors with
  traces preserves the trace norm.
* `VonNeumannAlgebra.IsTrace.norm_ampApply_sub_traceExpectation_le`: the trace-preserving
  conditional expectation of `x` is the element of the subalgebra closest to `x` in trace norm.
* `VonNeumannAlgebra.exists_vonNeumannAlgebra_map`: the image of a von Neumann subalgebra under a
  star-isomorphism of factors of type II₁ is a von Neumann algebra.
* `VonNeumannAlgebra.isIIOneFactor_of_starAlgEquiv`: the image of a subfactor of type II₁ is a
  factor of type II₁.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

universe u₁ u₂

variable {H₁ : Type u₁} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {H₂ : Type u₂} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {M₁ N₁ : VonNeumannAlgebra H₁} {M₂ N₂ : VonNeumannAlgebra H₂}
  {τ₁ : (H₁ →L[ℂ] H₁) → ℂ} {τ₂ : (H₂ →L[ℂ] H₂) → ℂ}

/-- **A star-isomorphism of factors preserves the trace norm.** If the traces `τ₁` of the factor
`M₁` and `τ₂` of `M₂` are the vector-sum functionals of `Ξ₁` and `Ξ₂`, then
`‖φ x‖₂ = ‖x‖₂` for every star-isomorphism `φ` of `M₁` onto `M₂`. -/
theorem IsTrace.norm_ampApply_starAlgEquiv (hM₁ : M₁.IsFactorB) (hτ₁ : M₁.IsTrace τ₁)
    (hτ₂ : M₂.IsTrace τ₂) {Ξ₁ : lp (fun _ : ℕ => H₁) 2} {Ξ₂ : lp (fun _ : ℕ => H₂) 2}
    (hΞ₁ : ∀ x ∈ M₁, τ₁ x = vecSum Ξ₁ x) (hΞ₂ : ∀ x ∈ M₂, τ₂ x = vecSum Ξ₂ x)
    (φ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) (x : M₁.toStarSubalgebra) :
    ‖ampApply Ξ₂ (φ x : H₂ →L[ℂ] H₂)‖ = ‖ampApply Ξ₁ (x : H₁ →L[ℂ] H₁)‖ := by
  have h1 : ((‖ampApply Ξ₂ (φ x : H₂ →L[ℂ] H₂)‖ ^ 2 : ℝ) : ℂ) =
      ((‖ampApply Ξ₁ (x : H₁ →L[ℂ] H₁)‖ ^ 2 : ℝ) : ℂ) := by
    have h := hτ₁.apply_starAlgEquiv hM₁ hτ₂ φ (star x * x)
    rw [_root_.map_mul, StarHomClass.map_star] at h
    rw [← vecSum_star_mul_self, ← vecSum_star_mul_self,
      ← hΞ₁ _ (mul_mem (star_mem x.2) x.2), ← hΞ₂ _ (mul_mem (star_mem (φ x).2) (φ x).2)]
    exact h
  have h2 : ‖ampApply Ξ₂ (φ x : H₂ →L[ℂ] H₂)‖ ^ 2 = ‖ampApply Ξ₁ (x : H₁ →L[ℂ] H₁)‖ ^ 2 :=
    Complex.ofReal_injective h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- **The conditional expectation is the closest point.** Let `τ` be a trace of `M`, the
vector-sum functional of `Ξ`, and let `N ≤ M`. For `x` in `M`, no element of `N` is closer to `x`
in trace norm than the trace-preserving conditional expectation of `x` onto `N`. -/
theorem IsTrace.norm_ampApply_sub_traceExpectation_le {M N : VonNeumannAlgebra H₁}
    {τ : (H₁ →L[ℂ] H₁) → ℂ} (hτ : M.IsTrace τ) (hNM : N ≤ M) {Ξ : lp (fun _ : ℕ => H₁) 2}
    (hΞ : ∀ x ∈ M, τ x = vecSum Ξ x) {x b : H₁ →L[ℂ] H₁} (hx : x ∈ M) (hb : b ∈ N) :
    ‖ampApply Ξ (x - traceExpectation N τ x)‖ ≤ ‖ampApply Ξ (x - b)‖ := by
  set e := traceExpectation N τ x with he
  have heN : e ∈ N := hτ.traceExpectation_mem hNM hx
  have hxe : x - e ∈ M := sub_mem hx (hNM heN)
  have hc : e - b ∈ N := sub_mem heN hb
  -- `x - e` is orthogonal to `N`
  have h1 : τ (star (x - e) * (e - b)) = 0 := by
    have h2 : τ ((x - e) * star (e - b)) = 0 := by
      rw [sub_mul, hτ.map_sub (mul_mem hx (hNM (star_mem hc)))
        (mul_mem (hNM heN) (hNM (star_mem hc))), hτ.traceExpectation_mul hNM hx (star_mem hc),
        sub_self]
    have h3 : star (x - e) * (e - b) = star (star (e - b) * (x - e)) := by
      rw [star_mul, star_star]
    rw [h3, hτ.map_star (mul_mem (hNM (star_mem hc)) hxe),
      hτ.mul_comm (hNM (star_mem hc)) hxe, h2]
    exact _root_.map_zero (starRingEnd ℂ)
  -- so the inner product with `x - b` is the square of the norm
  have h4 : ⟪ampApply Ξ (x - e), ampApply Ξ (x - b)⟫_ℂ =
      ⟪ampApply Ξ (x - e), ampApply Ξ (x - e)⟫_ℂ := by
    rw [inner_ampApply, inner_ampApply, ← hΞ _ (mul_mem (star_mem hxe) (sub_mem hx (hNM hb))),
      ← hΞ _ (mul_mem (star_mem hxe) hxe)]
    have h5 : star (x - e) * (x - b) = star (x - e) * (x - e) + star (x - e) * (e - b) := by
      rw [← mul_add, sub_add_sub_cancel]
    rw [h5, hτ.map_add (mul_mem (star_mem hxe) hxe) (mul_mem (star_mem hxe) (hNM hc)), h1,
      add_zero]
  have h6 : ‖ampApply Ξ (x - e)‖ ^ 2 ≤ ‖ampApply Ξ (x - e)‖ * ‖ampApply Ξ (x - b)‖ := by
    have h7 := norm_inner_le_norm (𝕜 := ℂ) (ampApply Ξ (x - e)) (ampApply Ξ (x - b))
    rw [h4, inner_self_eq_norm_sq_to_K, norm_pow] at h7
    rwa [RCLike.norm_ofReal, abs_norm] at h7
  by_cases h0 : ‖ampApply Ξ (x - e)‖ = 0
  · rw [h0]
    exact norm_nonneg _
  · have hpos : 0 < ‖ampApply Ξ (x - e)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [pow_two] at h6
    exact le_of_mul_le_mul_left h6 hpos

/-- **The image of a von Neumann subalgebra under a star-isomorphism of factors of type II₁ is
a von Neumann algebra.** Let `φ` be a star-isomorphism of the factor `M₁` of type II₁ onto the
factor `M₂` of type II₁, on Hilbert spaces of any two universes, and let `N₁ ≤ M₁`. Then some
von Neumann algebra `N₂ ≤ M₂` consists of the operators `φ x` with `x` in `N₁`. -/
theorem exists_vonNeumannAlgebra_map (hM₁ : M₁.IsIIOneFactor) (hM₂ : M₂.IsIIOneFactor)
    (φ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) {N₁ : VonNeumannAlgebra H₁}
    (hN : N₁ ≤ M₁) :
    ∃ N₂ : VonNeumannAlgebra H₂, N₂ ≤ M₂ ∧
      ∀ x : M₁.toStarSubalgebra, (φ x : H₂ →L[ℂ] H₂) ∈ N₂ ↔ (x : H₁ →L[ℂ] H₁) ∈ N₁ := by
  obtain ⟨hf₁, -, τ₁, hτ₁⟩ := hM₁
  obtain ⟨-, -, τ₂, hτ₂⟩ := hM₂
  obtain ⟨Ξ₁, hΞ₁, hfaith⟩ := hτ₁.exists_vecSum
  obtain ⟨Ξ₂, hΞ₂, -⟩ := hτ₂.exists_vecSum
  -- the image of `N₁`, a star-algebra of operators
  let S : StarSubalgebra ℂ (H₂ →L[ℂ] H₂) :=
    ((N₁.toStarSubalgebra.comap M₁.toStarSubalgebra.subtype).map
      (φ : M₁.toStarSubalgebra →⋆ₐ[ℂ] M₂.toStarSubalgebra)).map M₂.toStarSubalgebra.subtype
  have hS : ∀ y : H₂ →L[ℂ] H₂, y ∈ S ↔
      ∃ x : M₁.toStarSubalgebra, (x : H₁ →L[ℂ] H₁) ∈ N₁ ∧ (φ x : H₂ →L[ℂ] H₂) = y := by
    intro y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨φ x, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨bicommutant S, bicommutant_le fun a ha => ?_, fun x => ⟨fun hx => ?_, fun hx =>
    mem_bicommutant_of_mem ((hS _).2 ⟨x, hx, rfl⟩)⟩⟩
  · obtain ⟨x, -, rfl⟩ := (hS a).1 ha
    exact (φ x).2
  · -- the preimage of an operator of the bicommutant is its own expectation
    have he : traceExpectation N₁ τ₁ x ∈ N₁ := hτ₁.traceExpectation_mem hN x.2
    have h0 : ampApply Ξ₁ ((x : H₁ →L[ℂ] H₁) - traceExpectation N₁ τ₁ x) = 0 := by
      rw [← norm_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      obtain ⟨a, ha, hlt⟩ := Bicommutant.exists_norm_ampApply_sub_lt S
        (mem_centralizer_centralizer_of_mem_bicommutant hx) Ξ₂ hε
      obtain ⟨b, hb, rfl⟩ := (hS a).1 ha
      have h1 : ((φ x : H₂ →L[ℂ] H₂) - (φ b : H₂ →L[ℂ] H₂)) =
          ((φ (x - b) : M₂.toStarSubalgebra) : H₂ →L[ℂ] H₂) := by
        rw [map_sub]
        rfl
      rw [h1, hτ₁.norm_ampApply_starAlgEquiv hf₁ hτ₂ hΞ₁ hΞ₂ φ (x - b)] at hlt
      have h2 := hτ₁.norm_ampApply_sub_traceExpectation_le hN hΞ₁ x.2 hb
      rw [zero_add]
      exact h2.trans hlt.le
    have h3 := hfaith _ (sub_mem x.2 (hN he)) h0
    rw [sub_eq_zero.1 h3]
    exact he

/-- **The image of a subfactor of type II₁ under a star-isomorphism is a factor of type II₁.**
Let `φ` be a star-isomorphism of `M₁` onto the factor `M₂` of type II₁ which carries the von
Neumann subalgebra `N₁` of `M₁` onto the von Neumann subalgebra `N₂` of `M₂`. If `N₁` is a factor
of type II₁, so is `N₂`. -/
theorem isIIOneFactor_of_starAlgEquiv (hM₂ : M₂.IsIIOneFactor)
    (φ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) {N₁ : VonNeumannAlgebra H₁}
    {N₂ : VonNeumannAlgebra H₂} (hN₁ : N₁ ≤ M₁) (hN₂ : N₂ ≤ M₂)
    (hφ : ∀ x : M₁.toStarSubalgebra, (φ x : H₂ →L[ℂ] H₂) ∈ N₂ ↔ (x : H₁ →L[ℂ] H₁) ∈ N₁)
    (h : N₁.IsIIOneFactor) : N₂.IsIIOneFactor := by
  obtain ⟨hf, hinf, -⟩ := h
  obtain ⟨-, -, τ₂, hτ₂⟩ := hM₂
  refine ⟨fun z hz hz' => ?_, fun hfin => hinf ?_, τ₂, hτ₂.of_le hN₂⟩
  · -- the centre
    obtain ⟨w, hw⟩ := φ.surjective ⟨z, hN₂ hz⟩
    have hw' : (φ w : H₂ →L[ℂ] H₂) = z := congrArg Subtype.val hw
    have hwN : (w : H₁ →L[ℂ] H₁) ∈ N₁ := (hφ w).1 (by rw [hw']; exact hz)
    have hwc : (w : H₁ →L[ℂ] H₁) ∈ N₁.commutant := by
      rw [mem_commutant_iff]
      intro n hn
      have h1 : (φ ⟨n, hN₁ hn⟩ : H₂ →L[ℂ] H₂) ∈ N₂ := (hφ ⟨n, hN₁ hn⟩).2 hn
      have h2 := mem_commutant_iff.1 hz' _ h1
      rw [← hw'] at h2
      have h3 : φ (⟨n, hN₁ hn⟩ * w) = φ (w * ⟨n, hN₁ hn⟩) := by
        apply Subtype.ext
        rw [map_mul, map_mul]
        exact h2
      exact congrArg Subtype.val (φ.injective h3)
    obtain ⟨c, hc⟩ := hf _ hwN hwc
    refine ⟨c, ?_⟩
    have h4 : w = c • (1 : M₁.toStarSubalgebra) := Subtype.ext hc
    rw [← hw', h4, map_smul, map_one]
    rfl
  · -- the dimension
    let f : N₁.toStarSubalgebra →ₗ[ℂ] N₂.toStarSubalgebra :=
      { toFun := fun x => ⟨φ ⟨x, hN₁ x.2⟩, (hφ ⟨x, hN₁ x.2⟩).2 x.2⟩
        map_add' := fun x y => Subtype.ext (by
          show ((φ (⟨x, hN₁ x.2⟩ + ⟨y, hN₁ y.2⟩) : M₂.toStarSubalgebra) : H₂ →L[ℂ] H₂) = _
          rw [map_add]
          rfl)
        map_smul' := fun c x => Subtype.ext (by
          show ((φ (c • ⟨x, hN₁ x.2⟩) : M₂.toStarSubalgebra) : H₂ →L[ℂ] H₂) = _
          rw [map_smul]
          rfl) }
    have hf' : Function.Injective f := fun x y hxy => by
      have h0 : ((f x : N₂.toStarSubalgebra) : H₂ →L[ℂ] H₂) = f y := congrArg Subtype.val hxy
      have h1 : φ ⟨x, hN₁ x.2⟩ = φ ⟨y, hN₁ y.2⟩ := Subtype.ext h0
      exact Subtype.ext (Subtype.mk.inj (φ.injective h1))
    exact FiniteDimensional.of_injective f hf'

end VonNeumannAlgebra
