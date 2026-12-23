/-
The velocity of a moving Legendrian cone is Hamiltonian up to vectors tangent to the cone.
-/
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Canon.Lemmas.MicrolocalSheaf.Geometry.HamiltonianFlow

/-!
# The velocity of a moving Legendrian torus

A family `ψ` of Legendrian immersions in the unit cotangent bundle of a Euclidean space `E`, read on
the universal covering of the torus, moves with a velocity. The cone over each member is Lagrangian
in the cotangent bundle. If a homogeneous function takes on the cone the values of the form `ξ dx`
on the velocity, then its Hamiltonian field differs from the velocity by a tangent vector of the
cone.

## Main results

* `MicrolocalSheaf.IsLegendrianFamily`, `MicrolocalSheaf.contactVelocity`.
* `MicrolocalSheaf.IsLegendrianFamily.exists_gradFib_eq`.
-/

open Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- A smooth family of Legendrian embeddings of a torus in the unit cotangent bundle of `E`, read on
the universal covering `A` of the torus; the first variable is the time. -/
structure IsLegendrianFamily (ψ : ℝ × A → E × E) : Prop where
  /-- The family is smooth. -/
  smooth : ContDiff ℝ ∞ ψ
  /-- The covectors have norm one. -/
  norm_snd : ∀ s, ‖(ψ s).2‖ = 1
  /-- The form `ξ dx` vanishes on each member. -/
  inner_fderiv : ∀ s a, ⟪(ψ s).2, (fderiv ℝ ψ s (0, a)).1⟫ = 0
  /-- The members are immersions. -/
  eq_zero_of_fderiv : ∀ s a, fderiv ℝ ψ s (0, a) = 0 → a = 0
  /-- Points with the same image differ by a period. -/
  map_add_of_eq : ∀ t a b, ψ (t, a) = ψ (t, b) → ∀ s, ψ (s + (0, a - b)) = ψ s
  /-- A compact set meets every class modulo periods. -/
  exists_compact : ∃ K : Set A, IsCompact K ∧ ∀ a, ∃ b ∈ K, ∀ s, ψ (s + (0, a - b)) = ψ s

/-- The form `ξ dx` on the velocity of a family. -/
def contactVelocity (ψ : ℝ × A → E × E) (s : ℝ × A) : ℝ :=
  ⟪(ψ s).2, (fderiv ℝ ψ s (1, 0)).1⟫

variable (E) in
/-- The symplectic form `dξ ∧ dx` on the covectors of `E`. -/
private def symplecticPairing : LinearMap.BilinForm ℝ (E × E) :=
  LinearMap.mk₂ ℝ (fun u v => ⟪u.2, v.1⟫ - ⟪u.1, v.2⟫)
    (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring)
    (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]; ring)

private theorem symplecticPairing_apply (u v : E × E) :
    symplecticPairing E u v = ⟪u.2, v.1⟫ - ⟪u.1, v.2⟫ := rfl

private theorem symplecticPairing_isAlt : (symplecticPairing E).IsAlt := fun u => by
  rw [symplecticPairing_apply, real_inner_comm, sub_self]

private theorem symplecticPairing_nondegenerate : (symplecticPairing E).Nondegenerate := by
  refine (symplecticPairing_isAlt (E := E)).isRefl.nondegenerate_iff_separatingLeft.2 fun u hu => ?_
  have h1 := hu (u.2, 0)
  have h2 := hu (0, u.1)
  simp only [symplecticPairing_apply, inner_zero_right, sub_zero, zero_sub, neg_eq_zero,
    inner_self_eq_zero] at h1 h2
  exact Prod.ext h2 h1

namespace IsLegendrianFamily

variable {ψ : ℝ × A → E × E} (h : IsLegendrianFamily ψ)
include h

/-- The covectors are not zero. -/
theorem snd_ne_zero (s : ℝ × A) : (ψ s).2 ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [h.norm_snd]; exact one_ne_zero)

/-- The differential of the pairing of the covector with the base part of the differential. -/
private theorem hasFDerivAt_pairing (s u : ℝ × A) :
    ∃ K : ℝ × A →L[ℝ] ℝ,
      HasFDerivAt (fun w => ⟪(ψ w).2, (fderiv ℝ ψ w u).1⟫) K s ∧
      ∀ a, K a = ⟪(fderiv ℝ ψ s a).2, (fderiv ℝ ψ s u).1⟫ +
        ⟪(ψ s).2, (fderiv ℝ (fderiv ℝ ψ) s a u).1⟫ := by
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ s) s := (h.smooth.differentiable (by simp) s).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) s) s :=
    ((h.smooth.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      (by norm_num) s).hasFDerivAt
  refine ⟨_, (h1.snd).inner ℝ ((h2.clm_apply (hasFDerivAt_const u s)).fst), fun a => ?_⟩
  simp [fderivInnerCLM_apply, add_comm]

/-- The second differential is symmetric. -/
private theorem symmetric (s u v : ℝ × A) :
    fderiv ℝ (fderiv ℝ ψ) s u v = fderiv ℝ (fderiv ℝ ψ) s v u :=
  (h.smooth.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq u v

/-- Differentiating the vanishing of `ξ dx`. -/
private theorem inner_fderiv_add (s u : ℝ × A) (b : A) :
    ⟪(fderiv ℝ ψ s u).2, (fderiv ℝ ψ s (0, b)).1⟫ +
      ⟪(ψ s).2, (fderiv ℝ (fderiv ℝ ψ) s u (0, b)).1⟫ = 0 := by
  obtain ⟨K, hK, hKa⟩ := h.hasFDerivAt_pairing s (0, b)
  have h0 : (fun w => ⟪(ψ w).2, (fderiv ℝ ψ w (0, b)).1⟫) = fun _ => (0 : ℝ) :=
    funext fun w => h.inner_fderiv w b
  rw [h0] at hK
  rw [← hKa, hK.unique (hasFDerivAt_const 0 s)]
  rfl

/-- The covector is orthogonal to its differential. -/
private theorem inner_snd_fderiv (s u : ℝ × A) : ⟪(ψ s).2, (fderiv ℝ ψ s u).2⟫ = 0 := by
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ s) s := (h.smooth.differentiable (by simp) s).hasFDerivAt
  have h2 := h1.snd.norm_sq
  have h0 : (fun w => ‖(ψ w).2‖ ^ 2) = fun _ => (1 : ℝ) := funext fun w => by
    rw [h.norm_snd, one_pow]
  rw [h0] at h2
  have h3 := DFunLike.congr_fun (h2.unique (hasFDerivAt_const 1 s)) u
  simpa using h3

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ E]

/-- The tangent spaces of the cone over a Legendrian immersion are Lagrangian: a vector that pairs
to zero with them is one of their vectors. -/
private theorem exists_eq_of_pairing (hdim : finrank ℝ A + 1 = finrank ℝ E) (s : ℝ × A) {v : E × E}
    (hv : ∀ b : A, ⟪(fderiv ℝ ψ s (0, b)).2, v.1⟫ - ⟪(fderiv ℝ ψ s (0, b)).1, v.2⟫ = 0)
    (hv' : ⟪(ψ s).2, v.1⟫ = 0) :
    ∃ (b : A) (c : ℝ), v = fderiv ℝ ψ s (0, b) + c • ((0 : E), (ψ s).2) := by
  let T : A × ℝ →ₗ[ℝ] E × E :=
    ((fderiv ℝ ψ s : ℝ × A →ₗ[ℝ] E × E).comp (.inr ℝ ℝ A)).coprod
      (LinearMap.toSpanSingleton ℝ (E × E) (0, (ψ s).2))
  have hT : ∀ w, T w = fderiv ℝ ψ s (0, w.1) + w.2 • ((0 : E), (ψ s).2) := fun w => rfl
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun w hw => ?_
    rw [hT] at hw
    have h2 := congrArg (fun z : E × E => ⟪(ψ s).2, z.2⟫) hw
    simp only [Prod.snd_add, Prod.smul_snd, inner_add_right, h.inner_snd_fderiv, zero_add,
      real_inner_smul_right, real_inner_self_eq_norm_sq, h.norm_snd, one_pow, mul_one,
      Prod.snd_zero, inner_zero_right] at h2
    rw [h2, zero_smul, add_zero] at hw
    exact Prod.ext (h.eq_zero_of_fderiv s _ hw) h2
  have hL : (symplecticPairing E).IsLagrangianB (LinearMap.range T) := by
    refine LinearMap.BilinForm.isLagrangian_of_two_mul_finrank symplecticPairing_nondegenerate ?_ ?_
    · rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
      have e1 := h.inner_fderiv_add s (0, u.1) w.1
      have e2 := h.inner_fderiv_add s (0, w.1) u.1
      rw [h.symmetric s (0, w.1)] at e2
      have e3 := h.inner_fderiv s u.1
      have e4 := h.inner_fderiv s w.1
      rw [symplecticPairing_apply, hT, hT]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e4,
        real_inner_comm (ψ s).2 (fderiv ℝ ψ s (0, u.1)).1, e3, mul_zero]
      rw [real_inner_comm (fderiv ℝ ψ s (0, w.1)).2 (fderiv ℝ ψ s (0, u.1)).1]
      linarith
    · rw [LinearMap.finrank_range_of_inj hinj, finrank_prod, finrank_prod, finrank_self]
      omega
  obtain ⟨w, hw⟩ := hL.mem_of_forall_apply_eq_zero symplecticPairing_isAlt (a := v) (by
    rintro _ ⟨u, rfl⟩
    rw [← symplecticPairing_isAlt.neg_eq, neg_eq_zero, symplecticPairing_apply, hT]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
        inner_add_left, real_inner_smul_left, hv', mul_zero]
    exact hv u.1)
  exact ⟨w.1, w.2, by rw [← hw, hT]⟩

/-- **The velocity of the moving cone.** If a function `H` of the time and the covector is
homogeneous and takes on the moving cone the values of `ξ dx` on the velocity, then its Hamiltonian
field is the velocity of the cone up to a tangent vector of the cone. -/
theorem exists_gradFib_eq (hdim : finrank ℝ A + 1 = finrank ℝ E) {H : ℝ × E × E → ℝ}
    (hH : IsHomogeneousHamiltonian H) {s : ℝ × A}
    (hval : ∀ a, H (s.1, ψ (s.1, a)) = contactVelocity ψ (s.1, a)) :
    ∃ (b : A) (c : ℝ), (gradFib H (s.1, ψ s), -gradBase H (s.1, ψ s)) =
      fderiv ℝ ψ s (1, b) + c • ((0 : E), (ψ s).2) := by
  have hψ : HasFDerivAt ψ (fderiv ℝ ψ s) s := (h.smooth.differentiable (by simp) s).hasFDerivAt
  set D := fderiv ℝ ψ s with hD
  have hs : (s.1, ψ s) ∈ nonzeroSet ℝ E := h.snd_ne_zero s
  -- the value on the cone, differentiated along the member
  have h1 : ∀ b : A, ⟪gradBase H (s.1, ψ s), (D (0, b)).1⟫ + ⟪gradFib H (s.1, ψ s), (D (0, b)).2⟫ =
      ⟪(D (0, b)).2, (D (1, 0)).1⟫ - ⟪(D (1, 0)).2, (D (0, b)).1⟫ := by
    intro b
    obtain ⟨K, hK, hKa⟩ := h.hasFDerivAt_pairing s (1, 0)
    have hi : HasFDerivAt (fun a : A => (s.1, a)) (.inr ℝ ℝ A) s.2 :=
      hasFDerivAt_prodMk_right s.1 s.2
    have h2 : HasFDerivAt (fun a : A => H (s.1, ψ (s.1, a))) _ s.2 :=
      ((hH.contDiffAt hs).differentiableAt (by simp)).hasFDerivAt.comp s.2
        ((hasFDerivAt_const s.1 s.2).prodMk (hψ.comp s.2 hi))
    have h3 : HasFDerivAt (fun a : A => contactVelocity ψ (s.1, a)) (K.comp (.inr ℝ ℝ A)) s.2 :=
      HasFDerivAt.comp (g := contactVelocity ψ) s.2 hK hi
    rw [← funext hval] at h3
    have h4 := DFunLike.congr_fun (h2.unique h3) b
    have h5 := h.inner_fderiv_add s (1, 0) b
    rw [h.symmetric s (1, 0) (0, b)] at h5
    have h6 := hKa (0, b)
    have h7 := fderiv_eq_timeDeriv_add H (s.1, ψ s) 0 (D (0, b)).1 (D (0, b)).2
    simp only [map_zero, zero_add] at h7
    rw [← h7]
    have h8 : fderiv ℝ H (s.1, ψ s) (0, (D (0, b)).1, (D (0, b)).2) = K (0, b) := h4
    rw [h8, h6]
    linarith
  have h2 : ⟪(ψ s).2, gradFib H (s.1, ψ s)⟫ = ⟪(ψ s).2, (D (1, 0)).1⟫ := by
    rw [real_inner_comm, hH.inner_gradFib_covector hs]
    exact hval s.2
  obtain ⟨b, c, hbc⟩ := h.exists_eq_of_pairing hdim s
    (v := (gradFib H (s.1, ψ s), -gradBase H (s.1, ψ s)) - D (1, 0)) (fun b => by
      have := h1 b
      simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_right, inner_neg_right, ← hD]
      rw [real_inner_comm (gradFib H (s.1, ψ s)), real_inner_comm (gradBase H (s.1, ψ s)),
        real_inner_comm (D (1, 0)).2]
      linarith)
    (by simp only [Prod.fst_sub, inner_sub_right, h2, sub_self])
  refine ⟨b, c, ?_⟩
  have h3 : ((1 : ℝ), b) = (1, 0) + (0, b) := by simp
  rw [h3, map_add, add_assoc, ← hbc]
  abel

end IsLegendrianFamily

end MicrolocalSheaf
