/-
The tracial state of a quasi-local algebra and its conditional expectations.
-/
import Canon.Lemmas.Quantum.Lattice.ProductState

/-!
# The tracial state

On a countable set of sites with `n ≥ 1` levels the quasi-local algebra has exactly one tracial
state, the normalised trace on every finite volume. Every element has exactly one image in a
finite volume with the same values against that volume.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.tracial_apply_local`: the values of a tracial state.
* `Quantum.Lattice.IsQuasiLocalAlgebra.existsUnique_tracial`: existence and uniqueness.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_tracial_image`,
  `Quantum.Lattice.IsQuasiLocalAlgebra.tracial_image_unique`: the image in a finite volume.
-/

open Filter Topology
open scoped ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {n : ℕ} [NeZero n]

/-- A unital trace on the operators of a volume is the normalised trace. -/
theorem trace_unique {X : Finset V} (f : VolumeOp (fun _ => n) X →ₗ[ℂ] ℂ) (h1 : f 1 = 1)
    (hc : ∀ a b, f (a * b) = f (b * a)) (a : VolumeOp (fun _ => n) X) :
    f a = (∑ u, opMatrix a u u) / Fintype.card (∀ _ : X, Fin n) := by
  classical
  set z : ∀ _ : X, Fin n := fun _ => 0
  have hoff : ∀ u v, u ≠ v → f (matrixUnit X u v) = 0 := fun u v huv => by
    have := hc (matrixUnit X u u) (matrixUnit X u v)
    rwa [matrixUnit_mul, matrixUnit_mul, if_pos rfl, if_neg (Ne.symm huv), map_zero] at this
  have hdiag : ∀ u, f (matrixUnit X u u) = f (matrixUnit X z z) := fun u => by
    have := hc (matrixUnit X u z) (matrixUnit X z u)
    rwa [matrixUnit_mul, matrixUnit_mul, if_pos rfl, if_pos rfl] at this
  have hz : (Fintype.card (∀ _ : X, Fin n) : ℂ) * f (matrixUnit X z z) = 1 := by
    have := congrArg f (sum_matrixUnit_self (d := fun _ => n) X)
    rw [map_sum, h1, Finset.sum_congr rfl fun u _ => hdiag u, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] at this
    exact this
  conv_lhs => rw [eq_sum_opMatrix_smul_matrixUnit a]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single u (fun v _ hv => by rw [hoff u v hv.symm, mul_zero]) (by simp), hdiag,
    eq_one_div_of_mul_eq_one_right hz]
  ring

omit [NeZero n] in
/-- The normalised trace is a trace. -/
theorem sum_opMatrix_mul_comm {X : Finset V} (a b : VolumeOp (fun _ => n) X) :
    ∑ u, opMatrix (a * b) u u = ∑ u, opMatrix (b * a) u u := by
  simp only [opMatrix, map_mul]
  exact Matrix.trace_mul_comm _ _

namespace IsQuasiLocalAlgebra

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- A tracial state is the normalised trace on every volume. -/
theorem tracial_apply_local {τ : A →ₗ[ℂ] ℂ} (hτ : CStarAlgebra.IsState τ)
    (hc : ∀ x y, τ (x * y) = τ (y * x)) (X : Finset V) (a : VolumeOp (fun _ => n) X) :
    τ (ι X a) = (∑ u, opMatrix a u u) / Fintype.card (∀ _ : X, Fin n) :=
  trace_unique (τ.comp (ι X).toAlgHom.toLinearMap) (by simp [hτ.apply_one])
    (fun a b => by simpa using hc (ι X a) (ι X b)) a

/-- There is exactly one tracial state. -/
theorem existsUnique_tracial [Countable V] (hι : IsQuasiLocalAlgebra (fun _ => n) ι) :
    ∃! τ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState τ ∧ ∀ x y, τ (x * y) = τ (y * x) := by
  classical
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  set z : ∀ Λ : Finset V, ∀ _ : Λ, Fin n := fun _ _ => 0
  let η : Finset V → A →ₗ[ℂ] ℂ := fun Λ => (Fintype.card (∀ _ : Λ, Fin n) : ℂ)⁻¹ •
    ∑ u : ∀ _ : Λ, Fin n, ω.comp ((LinearMap.mulLeft ℂ (ι Λ (matrixUnit Λ (z Λ) u))).comp
      (LinearMap.mulRight ℂ (ι Λ (matrixUnit Λ u (z Λ)))))
  have hη : ∀ Λ a, η Λ a = (Fintype.card (∀ _ : Λ, Fin n) : ℂ)⁻¹ *
      ∑ u : ∀ _ : Λ, Fin n, ω (ι Λ (matrixUnit Λ (z Λ) u) * (a * ι Λ (matrixUnit Λ u (z Λ)))) :=
    fun Λ a => by simp [η, LinearMap.sum_apply]
  have hloc : ∀ Λ b, η Λ (ι Λ b) = (∑ u, opMatrix b u u) / Fintype.card (∀ _ : Λ, Fin n) :=
    fun Λ b => by
      rw [hη, inv_mul_eq_div]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← map_mul, ← map_mul, hω.apply_local]
      simp only [opMatrix, map_mul]
      change (opMatrix (matrixUnit (d := fun _ => n) Λ (z Λ) u) *
        (opMatrix b * opMatrix (matrixUnit (d := fun _ => n) Λ u (z Λ))) :
          Matrix (∀ _ : Λ, Fin n) (∀ _ : Λ, Fin n) ℂ) (fun _ => 0) (fun _ => 0) = _
      rw [opMatrix_matrixUnit, opMatrix_matrixUnit, ← Matrix.mul_assoc,
        Matrix.single_mul_mul_single]
      simp [z, opMatrix]
  have hst : ∀ Λ, CStarAlgebra.IsState (η Λ) := fun Λ => by
    refine ⟨fun a => ?_, ?_⟩
    · rw [hη]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => ?_)
      have := hω.isState.apply_star_mul_self_nonneg (a * ι Λ (matrixUnit Λ u (z Λ)))
      rwa [star_mul, ← map_star, star_matrixUnit, mul_assoc, ← mul_assoc (star a)] at this
    · rw [← map_one (ι Λ), hloc]
      simp [opMatrix]
  have hstab : ∀ X Λ (h : X ⊆ Λ) b,
      η Λ (ι X b) = (∑ u, opMatrix b u u) / Fintype.card (∀ _ : X, Fin n) := fun X Λ h b =>
    trace_unique ((η Λ).comp (ι X).toAlgHom.toLinearMap) (by simp [(hst Λ).apply_one])
      (fun a b => by
      simp only [LinearMap.comp_apply]
      change η Λ (ι X (a * b)) = η Λ (ι X (b * a))
      rw [← hι.apply_includeOp h, ← hι.apply_includeOp h, hloc, hloc, ← includeHom_apply,
        ← includeHom_apply, map_mul, map_mul, sum_opMatrix_mul_comm]) b
  have hconv : ∀ a, ∃ L, Tendsto (fun Λ => η Λ a) atTop (𝓝 L) := fun a => by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 (hι.dense a) (ε / 2) (half_pos hε)
    simp only [Set.mem_iUnion, Set.mem_range] at hb
    obtain ⟨X, b, rfl⟩ := hb
    refine ⟨Metric.ball ((∑ u, opMatrix b u u) / Fintype.card (∀ _ : X, Fin n)) (ε / 2), ?_,
      fun p hp q hq => (dist_triangle_right p q _).trans_lt (by
        rw [Metric.mem_ball] at hp hq; linarith)⟩
    refine mem_map.2 ((eventually_ge_atTop X).mono fun Λ hΛ => ?_)
    show η Λ a ∈ _
    rw [Metric.mem_ball, ← hstab X Λ hΛ, dist_eq_norm, ← map_sub]
    exact ((hst Λ).norm_apply_le _).trans_lt (by rwa [← dist_eq_norm])
  choose L hL using hconv
  let τ : A →ₗ[ℂ] ℂ := linearMapOfTendsto (f := L) (g := η) (tendsto_pi_nhds.2 hL)
  have hτ : CStarAlgebra.IsState τ := ⟨fun a =>
      ge_of_tendsto' (hL _) fun Λ => (hst Λ).apply_star_mul_self_nonneg a,
    tendsto_nhds_unique (hL 1) (tendsto_const_nhds.congr fun Λ => (hst Λ).apply_one.symm)⟩
  have hval : ∀ X b, τ (ι X b) = (∑ u, opMatrix b u u) / Fintype.card (∀ _ : X, Fin n) :=
    fun X b => tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop X).mono fun Λ hΛ => (hstab X Λ hΛ b).symm))
  have hcont := IsVacuum.continuous_of_isState hτ
  have htr : ∀ X a y, τ (ι X a * y) = τ (y * ι X a) := fun X a => congrFun
    (Continuous.ext_on hι.dense (hcont.comp (continuous_const.mul continuous_id))
      (hcont.comp (continuous_id.mul continuous_const)) (by
        intro y hy
        simp only [Set.mem_iUnion, Set.mem_range] at hy
        obtain ⟨Y, y, rfl⟩ := hy
        show τ (ι X a * ι Y y) = τ (ι Y y * ι X a)
        rw [← hι.apply_includeOp (Finset.subset_union_left (s₂ := Y)),
          ← hι.apply_includeOp (Finset.subset_union_right (s₁ := X)) y, ← map_mul, ← map_mul, hval,
          hval, sum_opMatrix_mul_comm]))
  refine ⟨τ, ⟨hτ, fun x y => ?_⟩, fun φ ⟨hφ, hφc⟩ => ?_⟩
  · refine congrFun (Continuous.ext_on (f := fun x => τ (x * y)) (g := fun x => τ (y * x)) hι.dense
      (hcont.comp (continuous_id.mul continuous_const))
      (hcont.comp (continuous_const.mul continuous_id)) ?_) x
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨X, x, rfl⟩ := hx
    exact htr X x y
  · refine LinearMap.coe_injective (Continuous.ext_on hι.dense
      (IsVacuum.continuous_of_isState hφ) hcont ?_)
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨X, x, rfl⟩ := hx
    rw [hval, tracial_apply_local hφ hφc]

/-- Every element has an image in a finite volume with the same values against it. -/
theorem exists_tracial_image [Countable V] (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (X : Finset V) (a : A) :
    ∃ b : VolumeOp (fun _ => n) X, ∀ τ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState τ →
      (∀ x y, τ (x * y) = τ (y * x)) → ∀ c, τ (ι X b * ι X c) = τ (a * ι X c) := by
  classical
  obtain ⟨τ, ⟨hτ, hc⟩, huniq⟩ := hι.existsUnique_tracial
  set N : ℂ := ((Fintype.card (∀ _ : X, Fin n) : ℕ) : ℂ) with hN
  refine ⟨∑ u, ∑ v, (N * τ (a * ι X (matrixUnit X v u))) • matrixUnit X u v, fun φ hφ hφc c => ?_⟩
  rw [huniq φ ⟨hφ, hφc⟩]
  have hd : ∀ u v, ∑ k, opMatrix (matrixUnit X u v * c) k k = opMatrix c v u := fun u v => by
    simp only [opMatrix, map_mul]
    change ∑ k, (opMatrix (matrixUnit (d := fun _ => n) X u v) * opMatrix c :
      Matrix (∀ _ : X, Fin n) (∀ _ : X, Fin n) ℂ) k k = opMatrix c v u
    rw [opMatrix_matrixUnit]
    refine (Finset.sum_eq_single u (fun k _ hk => ?_) (by simp)).trans (by simp)
    simp [Matrix.single_mul_apply_of_ne, hk]
  have hN0 : N ≠ 0 := by rw [hN]; exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  conv_rhs => rw [eq_sum_opMatrix_smul_matrixUnit c]
  simp only [← map_mul, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_eq_mul, tracial_apply_local hτ hc, hd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  field_simp
  ring

/-- Only one element of the volume has these values. -/
theorem tracial_image_unique [Countable V] (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {X : Finset V}
    {b b' : VolumeOp (fun _ => n) X}
    (h : ∀ τ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState τ → (∀ x y, τ (x * y) = τ (y * x)) →
      ∀ c, τ (ι X b * ι X c) = τ (ι X b' * ι X c)) : b = b' := by
  classical
  obtain ⟨τ, ⟨hτ, hc⟩, -⟩ := hι.existsUnique_tracial
  rw [← sub_eq_zero]
  set x := b - b'
  have e := h τ hτ hc (star x)
  rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← map_sub, ← map_mul, tracial_apply_local hτ hc,
    div_eq_zero_iff] at e
  replace e := e.resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  have e' : ∑ u, ∑ v, (Complex.normSq (opMatrix x u v) : ℂ) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) e
    rw [show opMatrix (x * star x) = opMatrix x * star (opMatrix x) from
      by
        conv_lhs => rw [show x = Matrix.toEuclideanCLM (𝕜 := ℂ) (opMatrix x) from
          (StarAlgEquiv.apply_symm_apply _ x).symm, ← map_star, ← map_mul]
        exact StarAlgEquiv.symm_apply_apply _ _]
    simp only [Matrix.mul_apply, Matrix.star_apply]
    exact Finset.sum_congr rfl fun v _ => (Complex.mul_conj _).symm
  norm_cast at e'
  have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => Complex.normSq_nonneg (opMatrix x u v)).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      Complex.normSq_nonneg _).1 e' u (Finset.mem_univ _)) v (Finset.mem_univ _)
  simpa [opMatrix] using this

end IsQuasiLocalAlgebra

end Quantum.Lattice
