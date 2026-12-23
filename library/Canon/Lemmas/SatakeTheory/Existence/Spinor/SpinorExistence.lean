import Canon.Lemmas.SatakeTheory.Existence.Spinor.CliffordMaps
import Canon.Lemmas.SatakeTheory.Existence.Spinor.LagrangianMinors
import Canon.Lemmas.SatakeTheory.Existence.Spinor.LagrangianMoves

/-!
# Spinors between Lagrangian submodules exist locally

Near every prime of the scalars a product of vectors of invertible length moves one Lagrangian
submodule to another that meets it in enough vectors, and so it is for all images of the two under
semilinear isometries that invert one scalar outside the prime.

## Main results

* `SatakeTheory.exists_forall_isSpinor`
-/

open CliffordAlgebra QuadraticMap

namespace SatakeTheory

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}
  {L₀ L₁ : Submodule R V}

/-- Beside a dual system there is a vector of length one where some vector of the deep part is
dual to another. -/
theorem IsDualSystem.exists_orthogonal {n : ℕ} {e f : Fin n → V} (h : IsDualSystem Q L₀ e f)
    (h₀ : ∀ x ∈ L₀, Q x = 0) {x y : V} (hx : x ∈ deepPart Q L₀ f) (hxy : polar Q x y = 1) :
    ∃ w, Q w = 1 ∧ ∀ i, polar Q w (e i) = 0 ∧ polar Q w (f i) = 0 := by
  have hee (i j : Fin n) : polar Q (e i) (e j) = 0 :=
    polar_eq_zero_of_isotropic h₀ (h.mem i) (h.mem j)
  have hfe (i j : Fin n) : polar Q (f i) (e j) = if j = i then 1 else 0 := by
    rw [polar_comm, h.polar_eq]
  have hxe (i : Fin n) : polar Q x (e i) = 0 := polar_eq_zero_of_isotropic h₀ hx.1 (h.mem i)
  let z : V := y - (∑ i, polar Q y (f i) • e i + ∑ i, polar Q y (e i) • f i)
  have hz (v : V) : polar Q v z = polar Q v y -
      (∑ i, polar Q y (f i) * polar Q v (e i) + ∑ i, polar Q y (e i) * polar Q v (f i)) := by
    have hs (u v : V) (w : V) : polar Q u (v - w) = polar Q u v - polar Q u w :=
      map_sub (polarBilin Q u) v w
    rw [hs, polar_add_right, polar_sum_smul_right, polar_sum_smul_right]
  have hxz : polar Q x z = 1 := by
    rw [hz, hxy]
    simp [hxe, hx.2]
  refine ⟨(1 - Q z) • x + z, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, h₀ x hx.1, polar_smul_left, hxz]
    simp
  · rw [polar_add_left, polar_smul_left, hxe, polar_comm Q z, hz, polar_comm Q (e i) y]
    simp [hee, h.polar_eq]
  · rw [polar_add_left, polar_smul_left, hx.2, polar_comm Q z, hz, polar_comm Q (f i) y]
    simp [hfe, h.polar_eq_zero]

variable {R' V' : Type*} [CommRing R'] [AddCommGroup V'] [Module R' V'] {σ : R →+* R'}
  {Q' : QuadraticForm R' V'} {g : V →ₛₗ[σ] V'} {L₀' L₁' : Submodule R' V'}

/-- A semilinear isometry keeps the pairing. -/
theorem polar_map_map (hg : ∀ x, Q' (g x) = σ (Q x)) (x y : V) :
    polar Q' (g x) (g y) = σ (polar Q x y) := by
  rw [polar, polar, ← map_add, hg, hg, hg, map_sub, map_sub]

/-- The image of a dual system is one. -/
theorem IsDualSystem.map {n : ℕ} {e f : Fin n → V} (h : IsDualSystem Q L₀ e f)
    (hg : ∀ x, Q' (g x) = σ (Q x)) (h₀ : ∀ x ∈ L₀, g x ∈ L₀') :
    IsDualSystem Q' L₀' (fun i => g (e i)) fun i => g (f i) where
  mem i := h₀ _ (h.mem i)
  isotropic i := by rw [hg, h.isotropic, map_zero]
  polar_eq_zero i j := by rw [polar_map_map hg, h.polar_eq_zero, map_zero]
  polar_eq i j := by rw [polar_map_map hg, h.polar_eq, apply_ite σ, map_one, map_zero]

/-- The deep part of the image of a lattice lies in every lattice that comes from one around the
deep part. -/
theorem IsDualSystem.deepPart_map_le {n : ℕ} {e f : Fin n → V} (h : IsDualSystem Q L₀ e f)
    (hD : deepPart Q L₀ f ≤ L₁) (h₁ : ∀ x ∈ L₁, Q x = 0) (hg : ∀ x, Q' (g x) = σ (Q x))
    (H₀ : IsLatticeImage Q' g L₀ L₀') (H₁ : IsLatticeImage Q' g L₁ L₁')
    (h₁' : IsLagrangian Q' L₁') :
    deepPart Q' L₀' (fun i => g (f i)) ≤ L₁' := by
  classical
  intro x hx
  refine h₁'.mem_of_forall_polar fun l hl => ?_
  obtain ⟨y₁, hy₁, z₁, -, rfl, hz₁⟩ := H₁.exists_add {x} l hl
  rw [polar_add_left, hz₁ x (Finset.mem_singleton_self x), add_zero]
  suffices Submodule.span R' (g '' L₁) ≤ LinearMap.ker ((polarBilin Q').flip x) from this hy₁
  clear hz₁ hl z₁ hy₁ y₁
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, hl, rfl⟩
  change polar Q' (g l) x = 0
  -- up to the dual system, the image of the first lattice is that of its deep part
  have key (y : V') (hy : y ∈ Submodule.span R' (g '' L₀)) :
      y - ∑ i, polar Q' y (g (f i)) • g (e i) ∈ LinearMap.ker (polarBilin Q' (g l)) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      have : g v - ∑ i, polar Q' (g v) (g (f i)) • g (e i) =
          g (v - ∑ i, polar Q v (f i) • e i) := by
        simp [polar_map_map hg]
      rw [this]
      change polar Q' (g l) _ = 0
      rw [polar_map_map hg, polar_eq_zero_of_isotropic h₁ hl (hD (h.sub_sum_mem_deepPart hv)),
        map_zero]
    | zero => simp
    | add y z _ _ hy hz =>
      simp only [polar_add_left, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
      exact add_mem hy hz
    | smul r y _ hy =>
      simp only [polar_smul_left, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_sub]
      exact Submodule.smul_mem _ r hy
  obtain ⟨y, hy, z, -, rfl, hz⟩ :=
    H₀.exists_add (insert (g l) (Finset.univ.image fun i => g (f i))) x hx.1
  have hyf (i : Fin n) : polar Q' y (g (f i)) = 0 := by
    have := hx.2 i
    rwa [polar_add_left, hz _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ i))), add_zero] at this
  rw [polar_add_right, polar_comm Q' (g l) z, hz _ (Finset.mem_insert_self _ _), add_zero]
  simpa [hyf] using key y hy

/-- **Spinors exist locally**: near a prime a product of vectors of invertible length moves the
image of one Lagrangian submodule to that of the other. -/
theorem exists_forall_isSpinor (h₀ : IsLagrangian Q L₀) (h₁ : IsLagrangian Q L₁)
    (hF : ∃ F : Finset V, ∀ x ∈ L₀, (∀ y ∈ F, polar Q x y = 0) → x ∈ L₁)
    (hdeep : ∀ (n : ℕ) (e f : Fin n → V), IsDualSystem Q L₀ e f →
      ∃ x ∈ deepPart Q L₀ f, ∃ y, polar Q x y = 1) (p : Ideal R) [p.IsPrime] :
    ∃ r ∉ p, ∀ {R' V' : Type*} [CommRing R'] [Invertible (2 : R')] [AddCommGroup V'] [Module R' V']
      {σ : R →+* R'} {Q' : QuadraticForm R' V'} {g : V →ₛₗ[σ] V'} {L₀' L₁' : Submodule R' V'},
      IsUnit (σ r) → (∀ x, Q' (g x) = σ (Q x)) → IsLatticeImage Q' g L₀ L₀' →
      IsLatticeImage Q' g L₁ L₁' → IsLagrangian Q' L₀' → IsLagrangian Q' L₁' →
      ∃ c ∈ vectorGroup Q', ∃ ρ ν ε, IsSpinor Q' ρ ν ε c ∧
        L₀'.map (ρ : V' →ₗ[R'] V') = L₁' := by
  obtain ⟨n, e, f, h, hD, -, J, l, hl, hp⟩ := exists_det_notMem h₀ h₁ hF p ∅
  obtain ⟨x, hx, y, hxy⟩ := hdeep n e f h
  obtain ⟨w, hw, hw'⟩ := h.exists_orthogonal h₀.isotropic hx hxy
  refine ⟨_, hp, fun {R' V'} _ _ _ _ {σ Q' g L₀' L₁'} hu hg H₀ H₁ h₀' h₁' => ?_⟩
  refine exists_mem_vectorGroup_of_isUnit_det h₀' h₁'.isotropic (h.map hg H₀.map_mem)
    (h.deepPart_map_le hD h₁.isotropic hg H₀ H₁ h₁') ⟨g w, ?_, fun i => ⟨?_, ?_⟩⟩ J
    (fun a => H₁.map_mem _ (hl a)) ?_
  · rw [hg, hw, map_one]
    exact isUnit_one
  · rw [polar_map_map hg, (hw' i).1, map_zero]
  · rw [polar_map_map hg, (hw' i).2, map_zero]
  · rw [RingHom.map_det] at hu
    convert hu using 2
    refine Matrix.ext fun a i => ?_
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ← polar_map_map hg]
    rw [apply_ite g]

end SatakeTheory
