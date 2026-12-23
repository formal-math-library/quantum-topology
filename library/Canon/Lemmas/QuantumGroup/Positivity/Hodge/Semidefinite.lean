/-
Semidefinite middle integrals from the Kähler calculus of global forms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Analytic.WeakHodge
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.L2

/-!
# The sign of middle integrals

The calculus of a Kähler form in the middle degree `n` is recorded in `HodgeStar.MiddleCalculus`:
the differential and its adjoint near degree `n`, the Lefschetz map, the isometry `J`, the
inverse `T` of the star, the Kähler identity, the equality of norms behind the equal Laplacians
and the primitive star.  If also every weakly harmonic square integrable form is a limit of smooth
forms with differential and codifferential tending to zero, a closed `J`-invariant middle form
`y` whose product with the Kähler form is exact has `0 ≤ ε_n ∫ y y`.

## Main definitions and results

* `HodgeRiemann.HodgeStar.MiddleCalculus`
* `HodgeRiemann.HodgeStar.MiddleCalculus.hodgeSign_mul_integral_nonneg`
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace HodgeRiemann

namespace HodgeStar

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} (S : HodgeStar X)

/-- The Kähler calculus around the middle degree `n`, with `m` the degree below it. -/
structure MiddleCalculus (m n : ℕ) where
  /-- The differential into the middle degree. -/
  dBelow : S.Smooth m →ₗ[ℝ] S.Smooth n
  /-- The differential out of the middle degree. -/
  dMid : S.Smooth n →ₗ[ℝ] S.Smooth (n + 1)
  /-- The differential out of the degree above. -/
  dAbove : S.Smooth (n + 1) →ₗ[ℝ] S.Smooth (n + 2)
  /-- The codifferential out of the middle degree. -/
  codiffMid : S.Smooth n →ₗ[ℝ] S.Smooth m
  /-- The codifferential into the middle degree. -/
  codiffAbove : S.Smooth (n + 1) →ₗ[ℝ] S.Smooth n
  /-- The codifferential out of the degree two above. -/
  codiffTop : S.Smooth (n + 2) →ₗ[ℝ] S.Smooth (n + 1)
  /-- The Lefschetz map. -/
  lef : S.Smooth n →ₗ[ℝ] S.Smooth (n + 2)
  /-- The Lefschetz map one degree below. -/
  lefBelow : S.Smooth m →ₗ[ℝ] S.Smooth (n + 1)
  /-- The pullback along `i`. -/
  rot : S.Smooth n →ₗ[ℝ] S.Smooth n
  /-- The twist of the Kähler identity. -/
  twist : S.Smooth (n + 1) →ₗ[ℝ] S.Smooth (n + 1)
  /-- The inverse of the star in the middle degree. -/
  starInv : S.Smooth n →ₗ[ℝ] S.Smooth n
  /-- A bound for the operators. -/
  bound : ℝ
  norm_lef : ∀ x, ‖lef x‖ ≤ bound * ‖x‖
  norm_lefBelow : ∀ x, ‖lefBelow x‖ ≤ bound * ‖x‖
  norm_twist : ∀ x, ‖twist x‖ ≤ bound * ‖x‖
  norm_rot : ∀ x, ‖rot x‖ = ‖x‖
  norm_starInv : ∀ x, ‖starInv x‖ ≤ bound * ‖x‖
  adjoint_below : ∀ a x, ⟪dBelow a, x⟫_ℝ = ⟪a, codiffMid x⟫_ℝ
  adjoint_mid : ∀ a x, ⟪dMid a, x⟫_ℝ = ⟪a, codiffAbove x⟫_ℝ
  adjoint_above : ∀ a x, ⟪dAbove a, x⟫_ℝ = ⟪a, codiffTop x⟫_ℝ
  dMid_dBelow : ∀ a, dMid (dBelow a) = 0
  lef_dBelow : ∀ a, ∃ b, lef (dBelow a) = dAbove b
  kahler_identity : ∀ x, codiffTop (lef x) = lefBelow (codiffMid x) + twist (dMid (rot x))
  norm_rot_d : ∀ x, ‖dMid (rot x)‖ ^ 2 + ‖codiffMid (rot x)‖ ^ 2 =
    ‖dMid x‖ ^ 2 + ‖codiffMid x‖ ^ 2
  starInv_dBelow : ∀ a, ∃ b, starInv (dBelow a) = codiffAbove b
  starInv_symm : ∀ x z, ⟪starInv x, z⟫_ℝ = ⟪x, starInv z⟫_ℝ
  integral_mul : ∀ x z, X.integral (S.toForm n x * S.toForm n z) =
    hodgeSign n * ⟪x, starInv z⟫_ℝ
  primitive : ∀ x, ‖starInv x - rot x‖ ≤ bound * ‖lef x‖

namespace MiddleCalculus

variable {S} {m n : ℕ} (K : S.MiddleCalculus m n)

/-- The exact forms among the square integrable ones of middle degree. -/
def exact : Submodule ℝ (S.L2 n) := LinearMap.range (S.incl n ∘ₗ K.dBelow)

/-- The coexact forms of middle degree. -/
def coexact : Submodule ℝ (S.L2 n) := LinearMap.range (S.incl n ∘ₗ K.codiffAbove)

/-- Smooth approximation of the weakly harmonic forms. -/
def HasApproximation : Prop :=
  ∀ h ∈ K.exactᗮ, h ∈ K.coexactᗮ → ∃ x : ℕ → S.Smooth n,
    Tendsto (fun k => S.incl n (x k)) atTop (𝓝 h) ∧
    Tendsto (fun k => S.incl (n + 1) (K.dMid (x k))) atTop (𝓝 0) ∧
    Tendsto (fun k => S.incl m (K.codiffMid (x k))) atTop (𝓝 0)

/-- A closed invariant middle form whose product with the Kähler form is exact has a middle
integral of the sign `ε_n`. -/
theorem hodgeSign_mul_integral_nonneg (happ : K.HasApproximation) {y : S.Smooth n}
    (hy : K.dMid y = 0) (hrot : K.rot y = y) (hlef : ∃ b, K.lef y = K.dAbove b) :
    0 ≤ hodgeSign n * X.integral (S.toForm n y * S.toForm n y) := by
  set J₀ := S.extend K.rot (fun x => by rw [K.norm_rot x, one_mul]) with hJ₀
  have hJnorm : ∀ x, ‖J₀ x‖ = ‖x‖ := fun x => by
    refine S.induction (isClosed_eq J₀.continuous.norm continuous_norm) (fun a => ?_) x
    rw [hJ₀, S.extend_incl, incl, ContinuousLinearMap.coe_coe,
      UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, K.norm_rot]
  set J : S.L2 n →ₗᵢ[ℝ] S.L2 n := ⟨J₀.toLinearMap, hJnorm⟩ with hJ
  set L := S.extend K.lef K.norm_lef with hL
  set T := S.extend K.starInv K.norm_starInv with hT
  set P : S.L2 n →L[ℝ] S.L2 n →L[ℝ] ℝ :=
    ((innerSL ℝ : S.L2 n →L[ℝ] S.L2 n →L[ℝ] ℝ).flip.comp (hodgeSign n • T)).flip with hP
  have hPapply : ∀ x z, P x z = hodgeSign n * ⟪x, T z⟫_ℝ := fun x z => by
    rw [hP, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    exact inner_smul_right x (T z) (hodgeSign n)
  have hTsymm : ∀ x z, ⟪T x, z⟫_ℝ = ⟪x, T z⟫_ℝ := fun x => by
    refine S.induction (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner T.continuous)) fun b => ?_
    refine S.induction (p := fun x => ⟪T x, S.incl n b⟫_ℝ = ⟪x, T (S.incl n b)⟫_ℝ)
      (isClosed_eq (T.continuous.inner continuous_const) (continuous_id.inner continuous_const))
      (fun a => ?_) x
    rw [hT, S.extend_incl, S.extend_incl, inner_incl, inner_incl, ← inner_eq, ← inner_eq,
      K.starInv_symm]
  have hPeq : ∀ a b : S.Smooth n,
      P (S.incl n a) (S.incl n b) = X.integral (S.toForm n a * S.toForm n b) := fun a b => by
    rw [hPapply, hT, S.extend_incl, inner_incl, ← inner_eq, K.integral_mul]
  have hclosed : S.incl n y ∈ K.coexactᗮ := by
    rintro _ ⟨b, rfl⟩
    rw [LinearMap.comp_apply, inner_incl, ← inner_eq, real_inner_comm, ← K.adjoint_mid, hy,
      inner_zero_left]
  have hexact : K.exact ≤ K.coexactᗮ := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    simp only [LinearMap.comp_apply]
    rw [inner_incl, ← inner_eq, real_inner_comm, ← K.adjoint_mid, K.dMid_dBelow, inner_zero_left]
  have hweak : ∀ h ∈ K.exactᗮ, h ∈ K.coexactᗮ →
      L h ∈ (LinearMap.range (S.incl (n + 2) ∘ₗ K.dAbove))ᗮ ∧ J₀ h ∈ K.exactᗮ := by
    intro h h₁ h₂
    obtain ⟨x, hx, hd, hδ⟩ := happ h h₁ h₂
    refine weakHarmonic_transfer (ι₀ := S.incl m) (ι₁ := S.incl (n + 1)) (ι := S.incl n)
      (ι' := S.incl (n + 2)) (δ := S.incl m ∘ₗ K.codiffMid)
      (δ' := S.incl (n + 1) ∘ₗ K.codiffTop) (d := S.incl (n + 1) ∘ₗ K.dMid) (JE := K.rot)
      (LE := K.lef) (L₀ := S.extend K.lefBelow K.norm_lefBelow)
      (J₁ := S.extend K.twist K.norm_twist) ?_ ?_ ?_ ?_ ?_ ?_ hx hd hδ
    · exact fun a z => by simp only [LinearMap.comp_apply, inner_incl, ← inner_eq, K.adjoint_below]
    · exact fun a z => by simp only [LinearMap.comp_apply, inner_incl, ← inner_eq, K.adjoint_above]
    · exact fun z => (S.extend_incl K.lef K.norm_lef z).symm
    · exact fun z => (S.extend_incl K.rot _ z).symm
    · intro z
      simp only [LinearMap.comp_apply, extend_incl, K.kahler_identity, map_add]
    · intro z
      simp only [LinearMap.comp_apply, incl, ContinuousLinearMap.coe_coe,
        UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe]
      exact K.norm_rot_d z
  have hprim : ∀ h, L h = 0 → T h = J₀ h := fun h hLh => by
    have : ‖T h - J₀ h‖ ≤ K.bound * ‖L h‖ :=
      S.induction (p := fun h => ‖T h - J₀ h‖ ≤ K.bound * ‖L h‖)
        (isClosed_le (T.continuous.sub J₀.continuous).norm (continuous_const.mul L.continuous.norm))
        (fun a => by
          rw [hT, hJ₀, hL, S.extend_incl, S.extend_incl, S.extend_incl, ← map_sub]
          simp only [incl, ContinuousLinearMap.coe_coe, UniformSpace.Completion.coe_toComplL,
            UniformSpace.Completion.norm_coe]
          exact K.primitive a) h
    rwa [hLh, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
  have key := mul_pairing_nonneg_of_weakHarmonic (D := K.exact) (D₂ := K.coexact)
    (D' := LinearMap.range (S.incl (n + 2) ∘ₗ K.dAbove)) (L := L) (J := J) (P := P)
    (s := hodgeSign n) hexact ?_ (fun h h₁ h₂ => (hweak h h₁ h₂).1)
    (fun h h₁ h₂ => (hweak h h₁ h₂).2) ?_
    (fun h hLh => by rw [hPapply, hprim h hLh, real_inner_comm]; rfl)
    hclosed (by change J₀ _ = _; rw [hJ₀, S.extend_incl, hrot]) ?_
  · rwa [hPeq] at key
  · rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := K.lef_dBelow a
    exact Submodule.le_topologicalClosure _ ⟨b, by
      simp only [hL, LinearMap.comp_apply, extend_incl, hb]⟩
  · rintro _ ⟨a, rfl⟩ z hz
    obtain ⟨b, hb⟩ := K.starInv_dBelow a
    have hTe : ⟪T (S.incl n (K.dBelow a)), z⟫_ℝ = 0 := by
      rw [hT, S.extend_incl, hb]
      exact hz _ ⟨b, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hPapply, LinearMap.comp_apply, ← hTsymm, hTe, mul_zero]
    · rw [hPapply, LinearMap.comp_apply, real_inner_comm, hTe, mul_zero]
  · obtain ⟨b, hb⟩ := hlef
    exact Submodule.le_topologicalClosure _ ⟨b, by
      simp only [hL, LinearMap.comp_apply, extend_incl, hb]⟩

end MiddleCalculus

end HodgeStar

end HodgeRiemann
