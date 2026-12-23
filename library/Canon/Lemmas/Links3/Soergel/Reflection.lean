import Mathlib.LinearAlgebra.Projection
import Canon.Lemmas.Links3.Soergel.LinearSubstitution
import Canon.Published3.Soergel.TwistedGraph

/-!
# Linear maps acting on polynomial functions

How `Published3.TwistedGraph.pullback` acts on values, its functoriality, and the decomposition of
the ring of polynomial functions under a reflection.
-/

open MvPolynomial

namespace Published3.TwistedGraph

variable {k : Type*} [Field k] {n : ℕ}

theorem pullback_X (y : Module.End k (Fin n → k)) (j : Fin n) :
    pullback y (X j) = (LinearMap.toMatrix' y).toMvPolynomial j := by
  simp [pullback]

/-- The value of `pullback y r` at `v` is the value of `r` at `y v`. -/
theorem eval_pullback (y : Module.End k (Fin n → k)) (r : MvPolynomial (Fin n) k)
    (v : Fin n → k) : eval v (pullback y r) = eval (y v) r :=
  eval_bind₁_toMvPolynomial y r v

theorem pullback_one : pullback (1 : Module.End k (Fin n → k)) = AlgHom.id k _ := by
  ext j : 1
  rw [pullback_X]
  simp

theorem pullback_mul (y z : Module.End k (Fin n → k)) :
    pullback (y * z) = (pullback z).comp (pullback y) := by
  ext j : 1
  simp [pullback, Matrix.toMvPolynomial_mul, LinearMap.toMatrix'_mul]

theorem pullback_injective : Function.Injective (pullback : Module.End k (Fin n → k) → _) :=
  fun _ _ => bind₁_toMvPolynomial_injective

/-- The action of a linear map is a reflection if and only if the linear map is. -/
theorem isReflection_pullback_iff {s : Module.End k (Fin n → k)} :
    IsReflection (pullback s) ↔ Module.finrank k (s.eigenspace (-1)) = 1 ∧
      IsCompl (s.eigenspace (-1)) (s.eigenspace 1) := by
  refine ⟨?_, fun h => ⟨s, h.1, h.2, rfl⟩⟩
  rintro ⟨t, h1, h2, h⟩
  rw [pullback_injective h]
  exact ⟨h1, h2⟩

/-- The linear form `g` on `kⁿ` as a polynomial. -/
noncomputable def formPoly (g : Module.Dual k (Fin n → k)) : MvPolynomial (Fin n) k :=
  ∑ i, g (Pi.single i 1) • X i

theorem isHomogeneous_formPoly (g : Module.Dual k (Fin n → k)) : (formPoly g).IsHomogeneous 1 :=
  (homogeneousSubmodule (Fin n) k 1).sum_mem fun i _ =>
    (homogeneousSubmodule (Fin n) k 1).smul_mem _ (isHomogeneous_X k i)

theorem pullback_formPoly (y : Module.End k (Fin n → k)) (g : Module.Dual k (Fin n → k)) :
    pullback y (formPoly g) = formPoly (g ∘ₗ y) := by
  have h (i : Fin n) : pullback y (X i) = ∑ j, y (Pi.single j 1) i • (X j : MvPolynomial _ k) := by
    rw [pullback_X, Matrix.toMvPolynomial]
    simp [LinearMap.toMatrix'_apply, smul_eq_C_mul, C_mul_X_eq_monomial]
  have h' (j : Fin n) : g (y (Pi.single j 1)) = ∑ i, y (Pi.single j 1) i * g (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' (y (Pi.single j 1))]
    simp
  simp only [formPoly, map_sum, map_smul, h, LinearMap.comp_apply, h', Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem formPoly_ne_zero {g : Module.Dual k (Fin n → k)} (hg : g ≠ 0) : formPoly g ≠ 0 := by
  intro h
  refine hg (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
  have := congrArg (eval (Pi.single i 1)) h
  simpa [formPoly, smul_eval, Pi.single_apply] using this

/-- The linear map of a reflection is `v ↦ v - g v • x` with `g x = 2`. -/
theorem exists_reflection_form {s : Module.End k (Fin n → k)}
    (h1 : Module.finrank k (s.eigenspace (-1)) = 1)
    (h2 : IsCompl (s.eigenspace (-1)) (s.eigenspace 1)) :
    ∃ (g : Module.Dual k (Fin n → k)) (x : Fin n → k), g x = 2 ∧ (2 : k) ≠ 0 ∧
      ∀ v, s v = v - g v • x := by
  let b := Module.basisUnique Unit h1
  let p := Submodule.projectionOnto _ _ h2
  have hb : s (b ()) = -(b () : Fin n → k) := by
    simpa using Module.End.mem_eigenspace_iff.1 (b ()).2
  have hp (v : Fin n → k) : (p v : Fin n → k) = b.coord () (p v) • (b () : Fin n → k) := by
    conv_lhs => rw [← b.sum_repr (p v)]
    simp
  have hpb : p (b ()) = b () := Submodule.projectionOnto_apply_left h2 (b ())
  refine ⟨(2 : k) • (b.coord () ∘ₗ p), b (), ?_, fun h => b.ne_zero () (Subtype.ext ?_),
    fun v => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, hpb, b.coord_apply, b.repr_self]
    simp
  · have h' : s (b ()) = (1 : k) • (b () : Fin n → k) := by
      rw [hb, one_smul, neg_eq_iff_add_eq_zero, ← two_smul k, h, zero_smul]
    exact Submodule.disjoint_def.1 h2.disjoint _ (b ()).2 (Module.End.mem_eigenspace_iff.2 h')
  · have hq : v - p v ∈ s.eigenspace 1 := by
      rw [← Submodule.projectionOnto_apply_eq_zero_iff h2, map_sub, sub_eq_zero]
      exact (Submodule.projectionOnto_apply_left h2 (p v)).symm
    have hv : s v = s (p v) + s (v - p v) := by rw [← map_add, add_sub_cancel]
    rw [hv, Module.End.mem_eigenspace_iff.1 (p v).2, Module.End.mem_eigenspace_iff.1 hq,
      LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, mul_smul, ← hp]
    module

/-- The action of `v ↦ v - g v • x` on the coordinate functions. -/
theorem pullback_X_of_form {s : Module.End k (Fin n → k)} {x : Fin n → k}
    {g : Module.Dual k (Fin n → k)} (hs : ∀ v, s v = v - g v • x) (j : Fin n) :
    pullback s (X j) = X j - x j • formPoly g := by
  have h : X j = formPoly (LinearMap.proj (R := k) (φ := fun _ : Fin n => k) j) := by
    simp [formPoly, Pi.single_apply]
  rw [h, pullback_formPoly]
  simp [formPoly, hs, sub_smul, Finset.smul_sum, smul_smul, mul_comm]

/-- The map `v ↦ v - g v • x` with `g x = 2` is a reflection. -/
theorem isReflection_of_form {s : Module.End k (Fin n → k)} (h2 : (2 : k) ≠ 0) {x : Fin n → k}
    {g : Module.Dual k (Fin n → k)} (h : g x = 2) (hs : ∀ v, s v = v - g v • x) :
    IsReflection (pullback s) := by
  have hx : x ≠ 0 := fun hx => h2 (by rw [← h, hx, map_zero])
  have h1 (v : Fin n → k) : v ∈ s.eigenspace 1 ↔ g v = 0 := by
    rw [Module.End.mem_eigenspace_iff, hs, one_smul, sub_eq_self, smul_eq_zero_iff_left hx]
  have hm : s.eigenspace (-1) = k ∙ x := by
    ext v
    rw [Module.End.mem_eigenspace_iff, hs, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨2⁻¹ * g v, ?_⟩
      have h' : g v • x = (2 : k) • v := by
        rw [sub_eq_iff_eq_add, neg_smul, one_smul] at hv
        rw [two_smul]
        exact (eq_neg_add_iff_add_eq.1 hv).symm
      rw [mul_smul, h', smul_smul, inv_mul_cancel₀ h2, one_smul]
    · rintro ⟨c, rfl⟩
      rw [map_smul, h, smul_eq_mul]
      module
  refine ⟨_, ?_, ?_, rfl⟩
  · rw [hm]
    exact finrank_span_singleton hx
  · rw [hm]
    refine ⟨Submodule.disjoint_def.2 fun v hv hv' => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [h1, map_smul, h, smul_eq_mul, mul_eq_zero, or_iff_left h2] at hv'
      rw [hv', zero_smul]
    · refine Submodule.mem_sup.2 ⟨(2⁻¹ * g v) • x, Submodule.mem_span_singleton.2 ⟨_, rfl⟩,
        v - (2⁻¹ * g v) • x, (h1 _).2 ?_, add_sub_cancel _ _⟩
      rw [map_sub, map_smul, h, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ h2, one_mul, sub_self]

/-- Under a reflection `σ` of the ring `R` of the polynomial functions on `kⁿ` there is a linear
form `α ≠ 0` with `σ α = -α`, an equation of the mirror, and `R = R^σ + α R^σ`. -/
theorem IsReflection.exists_root {σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k}
    (h : IsReflection σ) : ∃ α : MvPolynomial (Fin n) k, α ≠ 0 ∧ α.IsHomogeneous 1 ∧ σ α = -α ∧
      ∀ r, ∃ a b, σ a = a ∧ σ b = b ∧ r = a + α * b := by
  obtain ⟨s, h1, h2, rfl⟩ := h
  obtain ⟨g, x, hx, h0, hs⟩ := exists_reflection_form h1 h2
  have hg : g ≠ 0 := fun h => h0 (by rw [← hx, h, LinearMap.zero_apply])
  have hgs (v : Fin n → k) : g (s v) = -g v := by
    rw [hs, map_sub, map_smul, hx, smul_eq_mul]
    ring
  have hα : pullback s (formPoly g) = -formPoly g := by
    rw [pullback_formPoly]
    simp only [formPoly, LinearMap.comp_apply, hgs, neg_smul, Finset.sum_neg_distrib]
  have hss (r : MvPolynomial (Fin n) k) : pullback s (pullback s r) = r := by
    have h : s * s = 1 := by
      refine LinearMap.ext fun v => ?_
      rw [Module.End.mul_apply, hs (s v), hgs, hs]
      simp
    rw [← AlgHom.comp_apply, ← pullback_mul, h, pullback_one, AlgHom.id_apply]
  have hdvd (r : MvPolynomial (Fin n) k) : formPoly g ∣ r - pullback s r := by
    induction r using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
    | mul_X p j hp =>
      have : p * X j - pullback s (p * X j) =
          (p - pullback s p) * X j + pullback s p * (formPoly g * C (x j)) := by
        rw [map_mul, pullback_X_of_form hs, smul_eq_C_mul]
        ring
      rw [this]
      exact dvd_add (hp.mul_right _) ((dvd_mul_right _ _).mul_left _)
  refine ⟨formPoly g, formPoly_ne_zero hg, isHomogeneous_formPoly g, hα, fun r => ?_⟩
  obtain ⟨b, hb⟩ := hdvd r
  have hsb : pullback s b = b := by
    have h := congrArg (pullback s) hb
    rw [map_sub, hss, map_mul, hα, neg_mul, ← neg_sub, hb, neg_inj] at h
    exact (mul_left_cancel₀ (formPoly_ne_zero hg) h).symm
  refine ⟨C 2⁻¹ * (r + pullback s r), C 2⁻¹ * b, ?_, ?_, ?_⟩
  · rw [map_mul, map_add, hss, add_comm]
    simp [pullback]
  · rw [map_mul, hsb]
    simp [pullback]
  · have h2 : (C 2⁻¹ : MvPolynomial (Fin n) k) * 2 = 1 := by
      rw [← map_ofNat C 2, ← C_mul, inv_mul_cancel₀ h0, C_1]
    linear_combination (-r) * h2 + C 2⁻¹ * hb

end Published3.TwistedGraph
