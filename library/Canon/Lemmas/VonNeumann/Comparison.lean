import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Order.Zorn

/-!
# Comparison of projections in a factor

Lemmas on a concrete von Neumann algebra `M : VonNeumannAlgebra H` of Mathlib, leading to two
results of Murray and von Neumann.

* `VonNeumannAlgebra.exists_partialIsometry_comparison`: if the centre of `M` is the scalars, then
  any two projections `p`, `q` of `M` are comparable: some partial isometry `v` of `M` has
  `star v * v ≤ p` and `v * star v ≤ q`, with equality on one side.
* `VonNeumannAlgebra.one_mem_of_isFactor_of_trace`: if moreover `M` has a faithful trace, then `M`
  has no two-sided ideals besides zero and itself.

The order `e ≤ p` between projections is written as the equation `e * p = e` or `p * e = e`, and
a partial isometry is an operator `v` with `v * star v * v = v`.

## Steps

* `closureProj_mem`: projections onto closures of invariant subspaces lie in `M`.
* `exists_gap_projection`: a nonzero positive element has a nonzero spectral projection on which
  it is invertible; the continuous functional calculus gives it.
* `exists_partialIsometry_of_ne_zero`: a nonzero element `x` gives a nonzero partial isometry
  `x * y`.
* `exists_mul_mul_ne_zero`: in a factor, `q * m * p ≠ 0` for some `m`, for nonzero `p` and `q`.
* `exists_partialIsometry_extending_chain`: a chain of partial isometries, ordered by extension,
  converges strongly to a common extension.
-/

open ContinuousLinearMap Filter Topology

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator lies in a von Neumann algebra exactly when it commutes with every operator of the
commutant. -/
theorem mem_iff_forall_commutant (M : VonNeumannAlgebra H) {x : H →L[ℂ] H} :
    x ∈ M ↔ ∀ y ∈ M.commutant, y * x = x * y := by
  conv_lhs => rw [← M.commutant_commutant]
  exact mem_commutant_iff

/-- The continuous functional calculus of an element of a von Neumann algebra stays in the
algebra. -/
theorem cfc_mem (M : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a ∈ M) (f : ℝ → ℝ) :
    cfc f a ∈ M := by
  rw [mem_iff_forall_commutant]
  intro y hy
  have h : Commute a y := ((mem_iff_forall_commutant M).1 ha y hy).symm
  exact ((h.cfc_real f).eq).symm

section closureProj

variable (S : Submodule ℂ H)

/-- The projection onto the closure of a subspace fixes the vectors of the subspace. -/
theorem closureProj_apply_of_mem {ξ : H} (hξ : ξ ∈ S) :
    S.topologicalClosure.starProjection ξ = ξ :=
  Submodule.starProjection_eq_self_iff.2 (S.le_topologicalClosure hξ)

/-- An operator that vanishes on a subspace kills the projection onto its closure. -/
theorem mul_closureProj_eq_zero {T : H →L[ℂ] H} (hT : ∀ ξ ∈ S, T ξ = 0) :
    T * S.topologicalClosure.starProjection = 0 := by
  ext ξ
  have hmem : S.topologicalClosure.starProjection ξ ∈ S.topologicalClosure :=
    Submodule.starProjection_apply_mem _ ξ
  have hcl : S.topologicalClosure.starProjection ξ ∈ closure (S : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hmem
  have : T (S.topologicalClosure.starProjection ξ) ∈ closure ({0} : Set H) :=
    map_mem_closure T.continuous hcl (fun η hη => by simpa using hT η hη)
  simpa using this

/-- An operator that fixes a subspace pointwise fixes the projection onto its closure. -/
theorem mul_closureProj_eq_self {T : H →L[ℂ] H} (hT : ∀ ξ ∈ S, T ξ = ξ) :
    T * S.topologicalClosure.starProjection = S.topologicalClosure.starProjection := by
  have h := mul_closureProj_eq_zero S (T := T - 1) (fun ξ hξ => by simp [hT ξ hξ])
  rw [sub_mul, one_mul, sub_eq_zero] at h
  exact h

/-- The projection onto the closure of a subspace fixes every operator with range in the
subspace. -/
theorem closureProj_mul_eq_self {T : H →L[ℂ] H} (hT : ∀ ξ, T ξ ∈ S) :
    S.topologicalClosure.starProjection * T = T := by
  ext ξ
  exact closureProj_apply_of_mem S (hT ξ)

/-- The projection onto the closure of a subspace is a self-adjoint idempotent. -/
theorem isStarProjection_closureProj :
    IsStarProjection S.topologicalClosure.starProjection :=
  isStarProjection_starProjection

/-- If the commutant of `M` maps a subspace into itself, the projection onto the closure of the
subspace lies in `M`. -/
theorem closureProj_mem (M : VonNeumannAlgebra H)
    (hS : ∀ y ∈ M.commutant, ∀ ξ ∈ S, y ξ ∈ S) :
    S.topologicalClosure.starProjection ∈ M := by
  rw [IsStarProjection.mem_iff (isStarProjection_closureProj S)]
  intro y hy
  rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule]
  intro ξ hξ
  rw [Submodule.mem_comap]
  have hcl : ξ ∈ closure (S : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hξ
  have : y ξ ∈ closure (S : Set H) :=
    map_mem_closure y.continuous hcl (fun η hη => hS y hy η hη)
  rw [← Submodule.topologicalClosure_coe] at this
  exact this

end closureProj

/-- A nonzero positive element `a` of a von Neumann algebra `M` has a spectral gap projection in
`M`: a nonzero projection `e` and a self-adjoint `k` in `M` commuting with `a` such that
`k * a * k` fixes `e`. -/
theorem exists_gap_projection (M : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a ∈ M)
    (hpos : 0 ≤ a) (hne : a ≠ 0) :
    ∃ e k : H →L[ℂ] H, e ∈ M ∧ k ∈ M ∧ IsStarProjection e ∧ e ≠ 0 ∧ IsSelfAdjoint k ∧
      Commute k a ∧ k * a * k * e = e := by
  have hsa : IsSelfAdjoint a := hpos.isSelfAdjoint
  have : Nontrivial (H →L[ℂ] H) := ⟨⟨a, 0, hne⟩⟩
  set ε : ℝ := ‖a‖ / 2 with hε
  have hεpos : 0 < ε := by positivity
  set f : ℝ → ℝ := fun t => max (t - ε) 0 with hf
  set kf : ℝ → ℝ := fun t => (Real.sqrt (max t ε))⁻¹ with hkf
  have hfc : Continuous f := by fun_prop
  have hkc : Continuous kf := by
    apply Continuous.inv₀ (by fun_prop)
    intro t
    have : 0 < max t ε := lt_of_lt_of_le hεpos (le_max_right _ _)
    exact (Real.sqrt_pos.2 this).ne'
  set b := cfc f a with hb
  set k := cfc kf a with hk
  have hbM : b ∈ M := cfc_mem M ha f
  have hkM : k ∈ M := cfc_mem M ha kf
  -- `k * a * k` is the functional calculus of `t ↦ kf t * t * kf t`
  have hkak : k * a * k = cfc (fun t => kf t * t * kf t) a := by
    rw [cfc_mul (fun t => kf t * t) kf a (by fun_prop) hkc.continuousOn,
      cfc_mul kf (fun t => t) a hkc.continuousOn (by fun_prop), cfc_id' ℝ a]
  have hfix : k * a * k * b = b := by
    rw [hkak, hb, ← cfc_mul (fun t => kf t * t * kf t) f a
      ((hkc.mul continuous_id).mul hkc).continuousOn hfc.continuousOn]
    apply cfc_congr
    intro t _
    simp only [hf, hkf]
    by_cases ht : t ≤ ε
    · simp [max_eq_right (sub_nonpos.2 ht)]
    · rw [not_le] at ht
      have h1 : max t ε = t := max_eq_left ht.le
      have htpos : 0 < t := hεpos.trans ht
      rw [h1]
      have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 htpos).ne'
      have : (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹ = 1 := by
        field_simp
        rw [Real.sq_sqrt htpos.le]
      rw [this, one_mul]
  have hbne : b ≠ 0 := by
    intro h0
    rw [hb, ← cfc_zero ℝ a] at h0
    have h1 := (cfc_eq_cfc_iff_eqOn (g := (0 : ℝ → ℝ)) hsa hfc.continuousOn
      continuous_zero.continuousOn).1 h0
    have hmem : ‖a‖ ∈ spectrum ℝ a := CStarAlgebra.norm_mem_spectrum_of_nonneg hpos
    have := h1 hmem
    simp only [hf, Pi.zero_apply] at this
    have h2 : ‖a‖ - ε = ε := by rw [hε]; ring
    rw [h2, max_eq_left hεpos.le] at this
    exact hεpos.ne' this
  set S : Submodule ℂ H := LinearMap.range (b : H →ₗ[ℂ] H) with hS
  refine ⟨S.topologicalClosure.starProjection, k, ?_, hkM, isStarProjection_closureProj S, ?_,
    IsSelfAdjoint.cfc, ?_, ?_⟩
  · apply closureProj_mem S M
    rintro y hy _ ⟨η, rfl⟩
    refine ⟨y η, ?_⟩
    have := (mem_iff_forall_commutant M).1 hbM y hy
    have h2 := congrArg (fun T : H →L[ℂ] H => T η) this
    simpa using h2.symm
  · intro h0
    have h1 : S.topologicalClosure.starProjection * b = b :=
      closureProj_mul_eq_self S (fun ξ => ⟨ξ, rfl⟩)
    rw [h0, zero_mul] at h1
    exact hbne h1.symm
  · exact (Commute.refl a).cfc_real kf
  · apply mul_closureProj_eq_self S
    rintro _ ⟨η, rfl⟩
    have h2 := congrArg (fun T : H →L[ℂ] H => T η) hfix
    simpa using h2

/-- Every nonzero element `x` of a von Neumann algebra `M` yields a nonzero partial isometry
`u = x * y` of `M` whose initial projection `star u * u` has the form `z * x`. -/
theorem exists_partialIsometry_of_ne_zero (M : VonNeumannAlgebra H) {x : H →L[ℂ] H}
    (hx : x ∈ M) (hne : x ≠ 0) :
    ∃ u y z : H →L[ℂ] H, u ∈ M ∧ y ∈ M ∧ z ∈ M ∧ u ≠ 0 ∧ u * star u * u = u ∧ u = x * y ∧
      star u * u = z * x := by
  have haM : star x * x ∈ M := mul_mem (star_mem hx) hx
  have hane : star x * x ≠ 0 := fun h => hne ((CStarRing.star_mul_self_eq_zero_iff x).1 h)
  obtain ⟨e, k, heM, hkM, he, hene, hk, hcomm, hfix⟩ :=
    exists_gap_projection M haM (star_mul_self_nonneg x) hane
  have hes : star e = e := he.isSelfAdjoint.star_eq
  have hee : e * e = e := he.isIdempotentElem.eq
  have hks : star k = k := hk.star_eq
  have huu : star (x * k * e) * (x * k * e) = e := by
    calc star (x * k * e) * (x * k * e) = e * (k * (star x * x) * k * e) := by
          simp only [star_mul, hes, hks, mul_assoc]
      _ = e := by rw [hfix, hee]
  refine ⟨x * k * e, k * e, e * k * k * star x, mul_mem (mul_mem hx hkM) heM, mul_mem hkM heM,
    mul_mem (mul_mem (mul_mem heM hkM) hkM) (star_mem hx), ?_, ?_, by simp only [mul_assoc], ?_⟩
  · intro h0
    rw [h0, mul_zero] at huu
    exact hene huu.symm
  · rw [mul_assoc (x * k * e), huu, mul_assoc, hee]
  · rw [huu]
    have h1 : k * (star x * x) * k * e = (star x * x) * k * k * e := by
      rw [hcomm.eq]
    have h2 : star ((star x * x) * k * k * e) = e * k * k * star x * x := by
      simp only [star_mul, hes, hks, star_star, mul_assoc]
    rw [← h2, ← h1, hfix, hes]

/-- In a factor `M`, two nonzero elements `p` and `q` are linked: `q * m * p ≠ 0` for some
`m` in `M`. -/
theorem exists_mul_mul_ne_zero (M : VonNeumannAlgebra H)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H))
    {p q : H →L[ℂ] H} (hp : p ∈ M) (hpne : p ≠ 0) (hqne : q ≠ 0) :
    ∃ m ∈ M, q * m * p ≠ 0 := by
  by_contra hcon
  have hzero : ∀ m ∈ M, q * m * p = 0 := by
    intro m hm
    by_contra h
    exact hcon ⟨m, hm, h⟩
  set S : Submodule ℂ H := Submodule.span ℂ {η | ∃ m ∈ M, ∃ ξ, η = m (p ξ)} with hS
  have hzM : S.topologicalClosure.starProjection ∈ M := by
    apply closureProj_mem S M
    intro y hy
    suffices h : S ≤ S.comap (y : H →ₗ[ℂ] H) from fun ξ hξ => h hξ
    rw [hS, Submodule.span_le]
    rintro _ ⟨m, hm, ξ, rfl⟩
    refine Submodule.subset_span ⟨m, hm, y ξ, ?_⟩
    have h1 := (mem_iff_forall_commutant M).1 (mul_mem hm hp) y hy
    have h2 := congrArg (fun T : H →L[ℂ] H => T ξ) h1
    simpa using h2
  have hzM' : S.topologicalClosure.starProjection ∈ M.commutant := by
    apply closureProj_mem S M.commutant
    intro y hy
    rw [commutant_commutant] at hy
    suffices h : S ≤ S.comap (y : H →ₗ[ℂ] H) from fun ξ hξ => h hξ
    rw [hS, Submodule.span_le]
    rintro _ ⟨m, hm, ξ, rfl⟩
    exact Submodule.subset_span ⟨y * m, mul_mem hy hm, ξ, rfl⟩
  have hqz : q * S.topologicalClosure.starProjection = 0 := by
    apply mul_closureProj_eq_zero S
    suffices h : S ≤ LinearMap.ker (q : H →ₗ[ℂ] H) from fun ξ hξ => h hξ
    rw [hS, Submodule.span_le]
    rintro _ ⟨m, hm, ξ, rfl⟩
    have h2 := congrArg (fun T : H →L[ℂ] H => T ξ) (hzero m hm)
    simpa using h2
  have hzp : S.topologicalClosure.starProjection * p = p :=
    closureProj_mul_eq_self S (fun ξ => Submodule.subset_span ⟨1, one_mem M, ξ, rfl⟩)
  obtain ⟨c, hc⟩ := hM _ hzM hzM'
  rw [hc] at hqz hzp
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_mul] at hzp
    exact hpne hzp.symm
  rw [mul_smul_comm, mul_one] at hqz
  exact hqne ((smul_eq_zero.1 hqz).resolve_left hc0)


section PartialIsometry

variable {v w : H →L[ℂ] H}

/-- The initial projection `star v * v` of a partial isometry `v` is a projection. -/
theorem isStarProjection_star_mul_self_of_partialIsometry (hv : v * star v * v = v) :
    IsStarProjection (star v * v) := by
  refine ⟨?_, IsSelfAdjoint.star_mul_self v⟩
  calc star v * v * (star v * v) = star v * (v * star v * v) := by simp only [mul_assoc]
    _ = star v * v := by rw [hv]

/-- A partial isometry has norm at most one. -/
theorem norm_le_one_of_partialIsometry (hv : v * star v * v = v) : ‖v‖ ≤ 1 := by
  have h1 := IsStarProjection.norm_le _ (isStarProjection_star_mul_self_of_partialIsometry hv)
  rw [CStarRing.norm_star_mul_self] at h1
  nlinarith [norm_nonneg v]

/-- If the partial isometry `w` extends the partial isometry `v`, the initial projection of `w`
dominates that of `v`. -/
theorem star_mul_self_mul_of_extends (hv : v * star v * v = v) (hw : w * star w * w = w)
    (h : w * (star v * v) = v) : star w * w * (star v * v) = star v * v := by
  have he := (isStarProjection_star_mul_self_of_partialIsometry hv).isIdempotentElem.eq
  have hf := (isStarProjection_star_mul_self_of_partialIsometry hw).isIdempotentElem.eq
  have h1 : star v * v * (star w * w) * (star v * v) = star v * v := by
    calc star v * v * (star w * w) * (star v * v)
        = star (w * (star v * v)) * (w * (star v * v)) := by
          simp only [star_mul, star_star, mul_assoc]
      _ = star v * v := by rw [h]
  have h2 : star (star w * w * (star v * v) - star v * v) *
      (star w * w * (star v * v) - star v * v) = 0 := by
    have e1 : star (star w * w * (star v * v) - star v * v) =
        star v * v * (star w * w) - star v * v := by
      simp only [star_sub, star_mul, star_star]
    rw [e1, mul_sub, sub_mul, sub_mul]
    have e2 : star v * v * (star w * w) * (star w * w * (star v * v)) = star v * v := by
      calc star v * v * (star w * w) * (star w * w * (star v * v))
          = star v * v * ((star w * w) * (star w * w)) * (star v * v) := by
            simp only [mul_assoc]
        _ = star v * v := by rw [hf, h1]
    have e3 : star v * v * (star w * w * (star v * v)) = star v * v := by
      rw [← mul_assoc, h1]
    rw [e2, he, e3, h1]
    simp
  have h3 := (CStarRing.star_mul_self_eq_zero_iff _).1 h2
  exact sub_eq_zero.1 h3

/-- If `w` extends `v` then `star v * w` is the initial projection of `v`. -/
theorem star_mul_of_extends (hv : v * star v * v = v) (hw : w * star w * w = w)
    (h : w * (star v * v) = v) : star v * w = star v * v := by
  have h1 := star_mul_self_mul_of_extends hv hw h
  have h2 : star v = star v * v * star w := by
    conv_lhs => rw [← h]
    simp only [star_mul, star_star]
  calc star v * w = star v * v * star w * w := congrArg (· * w) h2
    _ = star v * v * (star w * w) := by simp only [mul_assoc]
    _ = star (star w * w * (star v * v)) := by simp only [star_mul, star_star]
    _ = star v * v := by rw [h1]; simp only [star_mul, star_star]

/-- If `w` extends `v` then `w ξ - v ξ` is orthogonal to `v ξ`, so the squared norms
subtract. -/
theorem norm_sub_sq_of_extends (hv : v * star v * v = v) (hw : w * star w * w = w)
    (h : w * (star v * v) = v) (ξ : H) : ‖w ξ - v ξ‖ ^ 2 = ‖w ξ‖ ^ 2 - ‖v ξ‖ ^ 2 := by
  have h0 : inner ℂ (w ξ - v ξ) (v ξ) = 0 := by
    rw [inner_sub_left, ← adjoint_inner_left v ξ (w ξ), ← adjoint_inner_left v ξ (v ξ),
      ← star_eq_adjoint, ← mul_apply_eq_comp, ← mul_apply_eq_comp, star_mul_of_extends hv hw h,
      sub_self]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w ξ - v ξ) (v ξ) h0
  rw [sub_add_cancel] at h1
  rw [sq, sq, sq, h1]
  ring

/-- Extension of partial isometries is transitive. -/
theorem extends_trans {x : H →L[ℂ] H} (hv : v * star v * v = v) (hw : w * star w * w = w)
    (h : w * (star v * v) = v) (h' : x * (star w * w) = w) : x * (star v * v) = v := by
  calc x * (star v * v) = x * (star w * w * (star v * v)) := by
        rw [star_mul_self_mul_of_extends hv hw h]
    _ = x * (star w * w) * (star v * v) := by simp only [mul_assoc]
    _ = v := by rw [h', h]

end PartialIsometry

section Chain

/-- A nonempty chain of partial isometries of `M`, each with initial projection under `p` and
final projection under `q`, has an upper bound of the same kind: the strong limit along the
chain. -/
theorem exists_partialIsometry_extending_chain (M : VonNeumannAlgebra H) (p q : H →L[ℂ] H)
    (c : Set (H →L[ℂ] H)) (hcne : c.Nonempty) (hcM : ∀ v ∈ c, v ∈ M)
    (hcpi : ∀ v ∈ c, v * star v * v = v) (hcp : ∀ v ∈ c, v * p = v) (hcq : ∀ v ∈ c, q * v = v)
    (hchain : ∀ v ∈ c, ∀ w ∈ c, w * (star v * v) = v ∨ v * (star w * w) = w) :
    ∃ u ∈ M, u * star u * u = u ∧ u * p = u ∧ q * u = u ∧ ∀ v ∈ c, u * (star v * v) = v := by
  have : Nonempty c := hcne.to_subtype
  -- the tails of the chain
  set s : c → Set c := fun v =>
    {w | (w : H →L[ℂ] H) * (star (v : H →L[ℂ] H) * (v : H →L[ℂ] H)) = v} with hs
  have hself : ∀ v : c, v ∈ s v := fun v => by
    show (v : H →L[ℂ] H) * (star (v : H →L[ℂ] H) * (v : H →L[ℂ] H)) = v
    rw [← mul_assoc, hcpi v v.2]
  have hmono : ∀ v w : c, w ∈ s v → s w ⊆ s v := fun v w hw x hx =>
    extends_trans (hcpi v v.2) (hcpi w w.2) hw hx
  have hdir : Directed (· ≥ ·) s := by
    intro v w
    rcases hchain v v.2 w w.2 with h | h
    · exact ⟨w, hmono v w h, le_rfl⟩
    · exact ⟨v, le_rfl, hmono w v h⟩
  set l : Filter c := ⨅ v, 𝓟 (s v) with hl
  have hbasis : l.HasBasis (fun _ => True) s := hasBasis_iInf_principal hdir
  have : l.NeBot := hbasis.neBot_iff.2 (fun {v} _ => ⟨v, hself v⟩)
  have hsl : ∀ v : c, s v ∈ l := fun v => hbasis.mem_of_mem trivial
  -- pointwise limits along the chain
  have hlim : ∀ ξ : H, ∃ x, Tendsto (fun w : c => (w : H →L[ℂ] H) ξ) l (𝓝 x) := by
    intro ξ
    apply cauchy_map_iff_exists_tendsto.1
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hbdd : BddAbove (Set.range fun w : c => ‖(w : H →L[ℂ] H) ξ‖ ^ 2) := by
      refine ⟨‖ξ‖ ^ 2, ?_⟩
      rintro _ ⟨w, rfl⟩
      have h1 : ‖(w : H →L[ℂ] H) ξ‖ ≤ 1 * ‖ξ‖ :=
        (w : H →L[ℂ] H).le_of_opNorm_le (norm_le_one_of_partialIsometry (hcpi w w.2)) ξ
      rw [one_mul] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    obtain ⟨v₀, hv₀⟩ := exists_lt_of_lt_ciSup
      (show (⨆ w : c, ‖(w : H →L[ℂ] H) ξ‖ ^ 2) - ε ^ 2 < ⨆ w : c, ‖(w : H →L[ℂ] H) ξ‖ ^ 2 by
        have : 0 < ε ^ 2 := by positivity
        linarith)
    have key : ∀ x ∈ s v₀, ∀ y ∈ s v₀,
        (y : H →L[ℂ] H) * (star (x : H →L[ℂ] H) * (x : H →L[ℂ] H)) = x →
        dist ((x : H →L[ℂ] H) ξ) ((y : H →L[ℂ] H) ξ) < ε := by
      intro x hx y _ hxy
      have h1 := norm_sub_sq_of_extends (hcpi x x.2) (hcpi y y.2) hxy ξ
      have h2 := norm_sub_sq_of_extends (hcpi v₀ v₀.2) (hcpi x x.2) hx ξ
      have h3 : ‖(y : H →L[ℂ] H) ξ‖ ^ 2 ≤ ⨆ w : c, ‖(w : H →L[ℂ] H) ξ‖ ^ 2 :=
        le_ciSup hbdd y
      have h4 : 0 ≤ ‖(x : H →L[ℂ] H) ξ - (v₀ : H →L[ℂ] H) ξ‖ ^ 2 := by positivity
      have h5 : ‖(y : H →L[ℂ] H) ξ - (x : H →L[ℂ] H) ξ‖ ^ 2 < ε ^ 2 := by linarith
      rw [dist_comm, dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le h5
    refine ⟨(fun w : c => (w : H →L[ℂ] H) ξ) '' s v₀, image_mem_map (hsl v₀), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases hchain x x.2 y y.2 with h | h
    · exact key x hx y hy h
    · rw [dist_comm]
      exact key y hy x hx h
  choose L hL using hlim
  have htend : Tendsto (fun (w : c) (x : H) => (w : H →L[ℂ] H) x) l (𝓝 L) :=
    tendsto_pi_nhds.2 hL
  have hbdd : Bornology.IsBounded (Set.range fun w : c => (w : H →L[ℂ] H)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact norm_le_one_of_partialIsometry (hcpi w w.2)
  set u : H →L[ℂ] H := ofTendstoOfBoundedRange L (fun w : c => (w : H →L[ℂ] H)) htend hbdd
    with hu
  have hu_apply : ∀ ξ, u ξ = L ξ := fun ξ => rfl
  -- `u` extends every member of the chain
  have hext : ∀ v ∈ c, u * (star v * v) = v := by
    intro v hv
    ext ξ
    rw [mul_apply_eq_comp, hu_apply]
    refine tendsto_nhds_unique (hL _) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsl ⟨v, hv⟩] with w hw
    have := congrArg (fun T : H →L[ℂ] H => T ξ) hw
    simpa using this.symm
  have huM : u ∈ M := by
    rw [mem_iff_forall_commutant]
    intro y hy
    ext ξ
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hu_apply, hu_apply]
    refine tendsto_nhds_unique ((y.continuous.tendsto _).comp (hL ξ)) ?_
    refine (hL (y ξ)).congr (fun w => ?_)
    have h1 := (mem_iff_forall_commutant M).1 (hcM w w.2) y hy
    have := congrArg (fun T : H →L[ℂ] H => T ξ) h1
    simpa using this.symm
  have hup : u * p = u := by
    ext ξ
    rw [mul_apply_eq_comp, hu_apply, hu_apply]
    refine tendsto_nhds_unique (hL (p ξ)) ?_
    refine (hL ξ).congr (fun w => ?_)
    have := congrArg (fun T : H →L[ℂ] H => T ξ) (hcp w w.2)
    simpa using this.symm
  have huq : q * u = u := by
    ext ξ
    rw [mul_apply_eq_comp, hu_apply]
    refine tendsto_nhds_unique ((q.continuous.tendsto _).comp (hL ξ)) ?_
    refine (hL ξ).congr (fun w => ?_)
    have := congrArg (fun T : H →L[ℂ] H => T ξ) (hcq w w.2)
    simpa using this.symm
  refine ⟨u, huM, ?_, hup, huq, hext⟩
  -- `u` is a partial isometry: compare inner products along the chain
  ext ξ
  refine ext_inner_right ℂ (fun η => ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  have h1 : inner ℂ (u (star u (u ξ))) η = inner ℂ (u ξ) (u (star u η)) := by
    rw [← adjoint_inner_right u (star u (u ξ)) η, star_eq_adjoint,
      adjoint_inner_left u (adjoint u η) (u ξ)]
  rw [h1]
  have h2 : Tendsto (fun w : c => inner ℂ ((w : H →L[ℂ] H) ξ) ((w : H →L[ℂ] H) (star u η))) l
      (𝓝 (inner ℂ (u ξ) (u (star u η)))) := (hL ξ).inner (hL (star u η))
  have h3 : Tendsto (fun w : c => inner ℂ ((w : H →L[ℂ] H) ξ) η) l (𝓝 (inner ℂ (u ξ) η)) :=
    (hL ξ).inner tendsto_const_nhds
  refine tendsto_nhds_unique h2 (h3.congr (fun w => ?_))
  have h4 := hext w w.2
  have h5 : inner ℂ ((w : H →L[ℂ] H) ξ) ((w : H →L[ℂ] H) (star u η)) =
      inner ℂ (u ((star (w : H →L[ℂ] H) * (w : H →L[ℂ] H)) ξ)) η := by
    rw [← adjoint_inner_right u _ η, ← star_eq_adjoint, mul_apply_eq_comp,
      star_eq_adjoint (w : H →L[ℂ] H), adjoint_inner_left]
  rw [h5, ← mul_apply_eq_comp, h4]

end Chain

section Comparison

/-- Comparison of projections in a factor `M`: for projections `p` and `q` of `M` some partial
isometry `v` of `M` has initial projection under `p` and final projection under `q`, with
equality on at least one side. -/
theorem exists_partialIsometry_comparison (M : VonNeumannAlgebra H)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H))
    {p q : H →L[ℂ] H} (hp : p ∈ M) (hq : q ∈ M) (hpp : IsStarProjection p)
    (hqq : IsStarProjection q) :
    ∃ v ∈ M, v * star v * v = v ∧ v * p = v ∧ q * v = v ∧
      (star v * v = p ∨ v * star v = q) := by
  -- Zorn's lemma on the partial isometries from under `p` to under `q`
  set W : Set (H →L[ℂ] H) := {v | v ∈ M ∧ v * star v * v = v ∧ v * p = v ∧ q * v = v} with hW
  obtain ⟨m, hmax⟩ := exists_maximal_of_chains_bounded
    (r := fun a b : W => (b : H →L[ℂ] H) * (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) = a)
    (by
      intro c hc
      rcases c.eq_empty_or_nonempty with rfl | hne
      · exact ⟨⟨0, by simp [hW]⟩, by simp⟩
      · obtain ⟨u, huM, hu, hup, huq, hext⟩ := exists_partialIsometry_extending_chain M p q
          (Subtype.val '' c) (hne.image _)
          (by rintro _ ⟨a, -, rfl⟩; exact a.2.1)
          (by rintro _ ⟨a, -, rfl⟩; exact a.2.2.1)
          (by rintro _ ⟨a, -, rfl⟩; exact a.2.2.2.1)
          (by rintro _ ⟨a, -, rfl⟩; exact a.2.2.2.2)
          (by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
            by_cases hab : a = b
            · subst hab
              left
              rw [← mul_assoc, a.2.2.1]
            · exact hc ha hb hab)
        exact ⟨⟨u, huM, hu, hup, huq⟩, fun a ha => hext a ⟨a, ha, rfl⟩⟩)
    (by
      intro a b c hab hbc
      exact extends_trans a.2.2.1 b.2.2.1 hab hbc)
  obtain ⟨hmM, hmpi, hmp, hmq⟩ := m.2
  refine ⟨m.1, hmM, hmpi, hmp, hmq, ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hne1, hne2⟩ := hcon
  set v : H →L[ℂ] H := m.1 with hv
  have hps : star p = p := hpp.isSelfAdjoint.star_eq
  have hqs : star q = q := hqq.isSelfAdjoint.star_eq
  have hpi : p * p = p := hpp.isIdempotentElem.eq
  have hqi : q * q = q := hqq.isIdempotentElem.eq
  -- the initial and final projections of `v`
  have hee : star v * v * (star v * v) = star v * v :=
    (isStarProjection_star_mul_self_of_partialIsometry hmpi).isIdempotentElem.eq
  have hep : star v * v * p = star v * v := by rw [mul_assoc, hmp]
  have hpe : p * (star v * v) = star v * v := by
    have := congrArg star hep
    simpa [star_mul, hps, mul_assoc] using this
  have hfq : q * (v * star v) = v * star v := by rw [← mul_assoc, hmq]
  have hqf : v * star v * q = v * star v := by
    have := congrArg star hfq
    simpa [star_mul, hqs, mul_assoc] using this
  have hff : v * star v * (v * star v) = v * star v := by
    calc v * star v * (v * star v) = v * star v * v * star v := by simp only [mul_assoc]
      _ = v * star v := by rw [hmpi]
  have hsv : star v = star v * v * star v := by
    conv_lhs => rw [← hmpi]
    simp only [star_mul, star_star, mul_assoc]
  -- the complements
  have hp'M : p - star v * v ∈ M := sub_mem hp (mul_mem (star_mem hmM) hmM)
  have hp'ne : p - star v * v ≠ 0 := fun h => hne1 (sub_eq_zero.1 h).symm
  have hq'ne : q - v * star v ≠ 0 := fun h => hne2 (sub_eq_zero.1 h).symm
  have hp'p' : (p - star v * v) * (p - star v * v) = p - star v * v := by
    rw [mul_sub, sub_mul, sub_mul, hpi, hpe, hep, hee]; simp
  have hq'q' : (q - v * star v) * (q - v * star v) = q - v * star v := by
    rw [mul_sub, sub_mul, sub_mul, hqi, hfq, hqf, hff]; simp
  obtain ⟨x₀, hx₀M, hx₀⟩ := exists_mul_mul_ne_zero M hM hp'M hp'ne hq'ne
  have hq'M : q - v * star v ∈ M := sub_mem hq (mul_mem hmM (star_mem hmM))
  obtain ⟨u, y, z, huM, -, -, hune, hupi, huxy, huzx⟩ :=
    exists_partialIsometry_of_ne_zero M (mul_mem (mul_mem hq'M hx₀M) hp'M) hx₀
  -- `u` lives between the complements
  have hup' : u * (p - star v * v) = u := by
    calc u * (p - star v * v) = u * (star u * u) * (p - star v * v) := by
          rw [← mul_assoc, hupi]
      _ = u * (z * ((q - v * star v) * x₀ * ((p - star v * v) * (p - star v * v)))) := by
          rw [huzx]; simp only [mul_assoc]
      _ = u * (star u * u) := by rw [hp'p', huzx]
      _ = u := by rw [← mul_assoc, hupi]
  have hq'u : (q - v * star v) * u = u := by
    calc (q - v * star v) * u
        = (q - v * star v) * (q - v * star v) * x₀ * (p - star v * v) * y := by
          rw [huxy]; simp only [mul_assoc]
      _ = u := by rw [hq'q', huxy]
  have hue : u * (star v * v) = 0 := by
    rw [← hup', mul_assoc, sub_mul, hpe, hee, sub_self, mul_zero]
  have hfu : v * star v * u = 0 := by
    rw [← hq'u, ← mul_assoc, mul_sub, hqf, hff, sub_self, zero_mul]
  have hup : u * p = u := by
    rw [← hup', mul_assoc, sub_mul, hpi, hep]
  have hqu : q * u = u := by
    rw [← hq'u, ← mul_assoc, mul_sub, hqi, hfq]
  have hsvu : star v * u = 0 := by
    rw [hsv, mul_assoc, mul_assoc, ← mul_assoc v, hfu, mul_zero]
  have husv : u * star v = 0 := by
    rw [hsv, ← mul_assoc, ← mul_assoc, mul_assoc u, hue, zero_mul]
  have hsuv : star u * v = 0 := by
    have := congrArg star hsvu
    simpa [star_mul] using this
  have hvsu : v * star u = 0 := by
    have := congrArg star husv
    simpa [star_mul] using this
  -- `v + u` is a partial isometry extending `v`
  have hsum : (v + u) * star (v + u) * (v + u) = v + u := by
    rw [star_add]
    calc (v + u) * (star v + star u) * (v + u)
        = v * star v * v + v * (star v * u) + (v * star u) * v + (v * star u) * u
          + (u * star v) * v + (u * star v) * u + u * (star u * v) + u * star u * u := by
          simp only [mul_add, add_mul, mul_assoc]; abel
      _ = v + u := by rw [hsvu, hvsu, husv, hsuv, hmpi, hupi]; simp
  have hmem : v + u ∈ W := by
    refine ⟨add_mem hmM huM, hsum, ?_, ?_⟩
    · rw [add_mul, hmp, hup]
    · rw [mul_add, hmq, hqu]
  have hext : (v + u) * (star v * v) = v := by
    rw [add_mul, hue, add_zero, ← mul_assoc, hmpi]
  have hback := hmax ⟨v + u, hmem⟩ hext
  have hback' : v * (star (v + u) * (v + u)) = v + u := hback
  have : v * (star (v + u) * (v + u)) = v := by
    rw [star_add]
    calc v * ((star v + star u) * (v + u))
        = v * star v * v + v * (star v * u) + (v * star u) * v + (v * star u) * u := by
          simp only [mul_add, add_mul, mul_assoc]; abel
      _ = v := by rw [hsvu, hvsu, hmpi]; simp
  rw [this] at hback'
  exact hune (by simpa using hback'.symm)

end Comparison

section Simple

/-- A factor `M` that carries a faithful trace on its projections is algebraically simple: a set
`I` of operators that is closed under addition and under multiplication by `M` on both sides, and
that holds a nonzero element of `M`, contains the identity. The trace enters only through `τ`,
additive on `M`, with `τ (star x * x) = τ (x * star x)` and positive on nonzero projections. -/
theorem one_mem_of_isFactor_of_trace (M : VonNeumannAlgebra H)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H))
    (τ : (H →L[ℂ] H) → ℝ) (hadd : ∀ x ∈ M, ∀ y ∈ M, τ (x + y) = τ x + τ y)
    (htr : ∀ x ∈ M, τ (star x * x) = τ (x * star x))
    (hpos : ∀ e ∈ M, IsStarProjection e → e ≠ 0 → 0 < τ e)
    (I : Set (H →L[ℂ] H)) (hIadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I)
    (hIl : ∀ m ∈ M, ∀ x ∈ I, m * x ∈ I) (hIr : ∀ m ∈ M, ∀ x ∈ I, x * m ∈ I)
    (hIne : ∃ x ∈ I, x ∈ M ∧ x ≠ 0) : (1 : H →L[ℂ] H) ∈ I := by
  obtain ⟨x, hxI, hxM, hxne⟩ := hIne
  have h0I : (0 : H →L[ℂ] H) ∈ I := by
    have := hIl 0 (zero_mem M) x hxI
    rwa [zero_mul] at this
  -- a nonzero projection in `I`
  have haM : star x * x ∈ M := mul_mem (star_mem hxM) hxM
  have haI : star x * x ∈ I := hIl _ (star_mem hxM) x hxI
  have hane : star x * x ≠ 0 := fun h => hxne ((CStarRing.star_mul_self_eq_zero_iff x).1 h)
  obtain ⟨p₀, k, hp₀M, hkM, hp₀, hp₀ne, -, -, hfix⟩ :=
    exists_gap_projection M haM (star_mul_self_nonneg x) hane
  have hp₀I : p₀ ∈ I := by
    rw [← hfix]
    exact hIr _ hp₀M _ (hIr _ hkM _ (hIl _ hkM _ haI))
  have hδ : 0 < τ p₀ := hpos p₀ hp₀M hp₀ hp₀ne
  -- under every projection of `M` there is a projection of `I`, equal to it or of trace `τ p₀`
  have hA : ∀ q ∈ M, IsStarProjection q → ∃ f ∈ M, IsStarProjection f ∧ f ∈ I ∧ q * f = f ∧
      (f = q ∨ τ f = τ p₀) := by
    intro q hqM hq
    obtain ⟨v, hvM, hv, hvp, hqv, hcase⟩ :=
      exists_partialIsometry_comparison M hM hp₀M hqM hp₀ hq
    have hfI : v * star v ∈ I := by
      have := hIr _ (star_mem hvM) _ (hIl _ hvM _ hp₀I)
      rwa [hvp] at this
    have hf : IsStarProjection (v * star v) := by
      refine ⟨?_, IsSelfAdjoint.mul_star_self v⟩
      calc v * star v * (v * star v) = v * star v * v * star v := by simp only [mul_assoc]
        _ = v * star v := by rw [hv]
    refine ⟨v * star v, mul_mem hvM (star_mem hvM), hf, hfI, by rw [← mul_assoc, hqv], ?_⟩
    rcases hcase with h | h
    · right
      rw [← htr v hvM, h]
    · left
      exact h
  -- projections of small trace lie in `I`
  have hB : ∀ n : ℕ, ∀ q ∈ M, IsStarProjection q → τ q ≤ n * τ p₀ → q ∈ I := by
    intro n
    induction n with
    | zero =>
      intro q hqM hq hτ
      by_cases hq0 : q = 0
      · rw [hq0]; exact h0I
      · have := hpos q hqM hq hq0
        simp only [Nat.cast_zero, zero_mul] at hτ
        linarith
    | succ n ih =>
      intro q hqM hq hτ
      obtain ⟨f, hfM, hf, hfI, hqf, hcase⟩ := hA q hqM hq
      rcases hcase with h | h
      · rw [← h]; exact hfI
      · have hg : IsStarProjection (q - f) := hf.sub_of_mul_eq_right hq hqf
        have hgM : q - f ∈ M := sub_mem hqM hfM
        have hsum : τ q = τ (q - f) + τ f := by
          rw [← hadd _ hgM _ hfM, sub_add_cancel]
        have hgI : q - f ∈ I := by
          apply ih _ hgM hg
          rw [Nat.cast_succ, add_mul, one_mul] at hτ
          linarith
        have := hIadd _ hgI _ hfI
        rwa [sub_add_cancel] at this
  obtain ⟨n, hn⟩ := exists_nat_ge (τ 1 / τ p₀)
  exact hB n 1 (one_mem M) (IsStarProjection.one _) ((div_le_iff₀ hδ).1 hn)

end Simple

end VonNeumannAlgebra
