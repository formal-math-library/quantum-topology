import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Holonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Moduli
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.NearIdentity

/-!
# Representations near the holonomy of the complete structure

The small cocycles give representations near the inclusion, parametrised analytically by the
traces of the meridians, and every representation near the inclusion on a finite set of points is
conjugate to one of them.

## Main results

* `Canon.CoreCover.exists_finset_nearby_cocycle`
* `Canon.IsCuspData.exists_holonomy_family`
-/

noncomputable section

open Set Filter
open scoped MatrixGroups Matrix.Norms.Operator Topology

namespace Canon

open UpperHalfSpace3 CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

/-- A representation near the inclusion on finitely many points has a small cocycle, which
relates it to the inclusion on every meeting edge. -/
theorem CoreCover.exists_finset_nearby_cocycle [Fintype (baseTuples Γ g h c r 1)]
    [Fintype (baseTuples Γ g h c r 2)] :
    ∃ F : Finset (Γ × UpperHalfSpace3), ∀ W ∈ 𝓝 (0 : baseTuples Γ g h c r 1 → Sl2),
      ∃ ε > (0 : ℝ), ∀ ρ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
        (∀ y ∈ F, dist (ρ y.1 y.2) (y.1.1 y.2) < ε) →
        ∃ u ∈ W, (∀ s, Meets g h c r s → edgeHom u (triangleWord s) = 1) ∧
          ∀ p q : Γ × V, Meets g h c r ![p, q] →
            toIsometryEquiv (edgeHom u (FreeGroup.of (p, q))) =
              p.1.1 * (ρ p.1)⁻¹ * (ρ q.1 * q.1.1⁻¹) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_forall_exists_eq_toIsometryEquiv
  refine ⟨((Finset.univ : Finset (baseTuples Γ g h c r 1)) ×ˢ S).image
    fun y => ((y.1.1 1).1, (y.1.1 1).1⁻¹ • y.2), fun W hW => ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hW
    (eventually_edgeHom_triangleWord (g := g) (h := h) (c := c) (r := r) (Γ := Γ)))
  obtain ⟨ε, hε, hC⟩ := hS {M | ‖Sl2.ofMatrixL M‖ < δ ∧ 0 < M.trace.re}
    (inter_mem ((isOpen_lt Sl2.ofMatrixL.continuous.norm continuous_const).mem_nhds
        (by simp [Sl2.ofMatrixL_apply, Sl2.ofMatrix_one, hδ]))
      ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_id.matrix_trace)).mem_nhds
        (by simp [Matrix.trace_fin_two])))
  refine ⟨ε, hε, fun ρ hρ => ?_⟩
  choose C hCO hCe using fun s : baseTuples Γ g h c r 1 => hC (ρ (s.1 1).1 * (s.1 1).1.1⁻¹)
    fun p hp => by
      have h1 := hρ ((s.1 1).1, (s.1 1).1⁻¹ • p)
        (Finset.mem_image.2 ⟨(s, p), Finset.mem_product.2 ⟨Finset.mem_univ _, hp⟩, rfl⟩)
      have h2 : (s.1 1).1.1 ((s.1 1).1⁻¹ • p) = p := smul_inv_smul (s.1 1).1 p
      rwa [h2] at h1
  set u : baseTuples Γ g h c r 1 → Sl2 := fun s => Sl2.ofMatrix (C s).1
  have hun : ‖u‖ < δ := (pi_norm_lt_iff hδ).2 fun s => (hCO s).1
  obtain ⟨huW, hu, htri⟩ := hball (mem_ball_zero_iff.2 hun)
  have hedge : ∀ p q : Γ × V, Meets g h c r ![p, q] →
      toIsometryEquiv (edgeHom u (FreeGroup.of (p, q))) =
        p.1.1 * (ρ p.1)⁻¹ * (ρ q.1 * q.1.1⁻¹) := by
    intro p q hpq
    set b : baseTuples Γ g h c r 1 := baseOf hpq
    have hw : FreeGroup.of (p, q) = translateWord p.1 (FreeGroup.of (b.1 0, b.1 1)) := by
      rw [translateWord, FreeGroup.map.of]
      simp [b, baseOf, translate]
    have hb : edgeHom u (FreeGroup.of (b.1 0, b.1 1)) = C b := by
      rw [edgeHom_of, show ![b.1 0, b.1 1] = b.1 from funext fun j => by fin_cases j <;> rfl,
        spread_coe]
      exact Sl2.toSL_ofMatrix (hCO b).2
    have hb1 : (b.1 1).1 = p.1⁻¹ * q.1 := rfl
    rw [hw, edgeHom_translateWord hu, hb, toIsometryEquiv_twist, ← hCe b, hb1, map_mul, map_inv,
      Subgroup.coe_mul, Subgroup.coe_inv]
    group
  refine ⟨u, huW, fun s hs => ?_, hedge⟩
  have hp : ∀ i j : Fin 3, Meets g h c r ![s i, s j] := fun i j => by
    convert hs.comp ![i, j] using 1
    funext k
    fin_cases k <;> rfl
  have h1 : toIsometryEquiv (edgeHom u (triangleWord s)) = 1 := by
    simp only [triangleWord, map_mul, map_inv, hedge _ _ (hp 0 1), hedge _ _ (hp 1 2),
      hedge _ _ (hp 0 2)]
    group
  rcases eq_one_or_eq_neg_one_of_forall_smul_eq (a := edgeHom u (triangleWord s))
    (fun p => DFunLike.congr_fun h1 p) with h2 | h2
  · exact h2
  · exfalso
    have h3 : 0 ≤ (edgeHom u (triangleWord s)).1.trace.re := by
      rw [htri s hs, Sl2.trace_toSL, Complex.sqrt]
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.cpow_inv_two_re]
      positivity
    rw [h2] at h3
    simp at h3
    linarith

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [Module.Finite 𝕜 ℂ] [Fintype ι] [Finite V]
  {m l : ι → Γ} {τ : ι → ℂ}

/-- Near zero in the traces of the meridians, less two, there is an analytic family of
representations starting at the inclusion, with a compatible family on the indices, and every
representation near the inclusion on a finite set of points is conjugate to a member. -/
theorem IsCuspData.exists_holonomy_family (hD : IsCuspData Γ g h m l τ)
    (hlin : ActsLinearly Γ 𝕜) {x₀ : Γ × V} {x : ι → Γ × V} {P Q : ι → List (Γ × V)}
    {S : ι → Set (Fin 3 → Γ × V)}
    (hP : ∀ i, IsMeetingPath g h c r (x i) (m i * (x i).1, (x i).2) (P i))
    (hH : HasCuspCohomology g h c r m l P Q S) (hS : ∀ i, ∀ s ∈ S i, Meets g h c r s)
    (hloop : ∀ i, loopWord (m i) (l i) (P i) (Q i) ∈
      Subgroup.normalClosure (triangleWord '' S i))
    (hconn : ∀ y, ∃ R, IsMeetingPath g h c r x₀ y R)
    (hprim : ∀ a : Γ × V → Γ × V → SL(2, ℂ),
      (∀ x y z, Meets g h c r ![x, y, z] → a x y * a y z = a x z) →
        ∃ b : Γ × V → SL(2, ℂ), ∀ x y, Meets g h c r ![x, y] → a x y = b x * (b y)⁻¹) :
    ∃ (U : Set (ι → ℂ)) (b : (ι → ℂ) → Γ × V → SL(2, ℂ)) (K : (ι → ℂ) → Γ → SL(2, ℂ))
      (ρ : (ι → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)),
      IsOpen U ∧ 0 ∈ U ∧
      (∀ x p q, AnalyticOnNhd 𝕜 (fun z => b z x p q) U) ∧
      (∀ γ p q, AnalyticOnNhd 𝕜 (fun z => K z γ p q) U) ∧
      (∀ x, b 0 x = 1) ∧ (∀ γ, K 0 γ = 1) ∧
      (∀ z ∈ U, ∀ (γ : Γ) (x : Γ × V),
        K z γ = (b z (γ * x.1, x.2))⁻¹ * twist γ.1 (b z x)) ∧
      (∀ z ∈ U, ∀ (γ : Γ) q, ρ z γ q = K z γ • γ • q) ∧
      (∀ z ∈ U, ∀ (γ : Γ) (x : Γ × V) (q : UpperHalfSpace3),
        ρ z γ ((b z x)⁻¹ • q) = (b z (γ * x.1, x.2))⁻¹ • γ • q) ∧
      (∀ z ∈ U, ∀ i, (K z (m i) * (g i * translationMatrix 1 * (g i)⁻¹)).1.trace = 2 + z i) ∧
      ∃ F : Finset (Γ × UpperHalfSpace3), ∀ N ∈ 𝓝 (0 : ι → ℂ), ∃ ε > (0 : ℝ),
        ∀ ρ' : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
          (∀ y ∈ F, dist (ρ' y.1 y.2) (y.1.1 y.2) < ε) →
          ∃ z ∈ N, z ∈ U ∧ ∃ C : SL(2, ℂ), ∀ γ p, ρ' γ (C • p) = C • ρ z γ p := by
  classical
  have := (finite_setOf_meets (g := g) (h := h) (c := c) (r := r)
    hD.properlyDiscontinuous 0).fintype
  have := (finite_setOf_meets (g := g) (h := h) (c := c) (r := r)
    hD.properlyDiscontinuous 1).fintype
  have := (finite_setOf_meets (g := g) (h := h) (c := c) (r := r)
    hD.properlyDiscontinuous 2).fintype
  have := (finite_setOf_meets (g := g) (h := h) (c := c) (r := r)
    hD.properlyDiscontinuous 3).fintype
  choose R hR using hconn
  obtain ⟨U, a, hU, hU0, ha0, haa, hsol, hrig⟩ := exists_moduli 𝕜 hD hlin hH hS hloop
  set b : (ι → ℂ) → Γ × V → SL(2, ℂ) := fun z y => edgeHom (a z) (pathWord (R y))⁻¹
  set K : (ι → ℂ) → Γ → SL(2, ℂ) := fun z γ => edgeHom (a z) (pathWord (R (γ * x₀.1, x₀.2)))
  have hfl : ∀ z ∈ U, IsSmall (a z) ∧
      ∀ s, Meets g h c r s → edgeHom (a z) (triangleWord s) = 1 := fun z hz =>
    ⟨(hsol z hz).1, (hsol z hz).2.1⟩
  have hprimz : ∀ z ∈ U, (∀ p q, Meets g h c r ![p, q] →
      edgeHom (a z) (FreeGroup.of (p, q)) = b z p * (b z q)⁻¹) ∧
      edgeHom (a z) (pathWord (R x₀)) = 1 ∧ ∀ (γ : Γ) (x : Γ × V),
        K z γ = (b z (γ * x.1, x.2))⁻¹ * twist γ.1 (b z x) := fun z hz =>
    (hfl z hz).1.primitive (hfl z hz).2 hR hprim
  set ρ : (ι → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) := fun z =>
    if hz : z ∈ U then MonoidHom.mk' (fun γ => toIsometryEquiv (K z γ) * γ.1)
      fun γ δ => (hfl z hz).1.toIsometryEquiv_mul (hfl z hz).2 hR hprim γ δ
    else Γ.subtype
  have hρ : ∀ z ∈ U, ∀ γ : Γ, ρ z γ = toIsometryEquiv (K z γ) * γ.1 := fun z hz γ => by
    simp only [ρ, dif_pos hz]
    rfl
  have hmap : ∀ z ∈ U, ∀ (γ : Γ) (y : Γ × V),
      ρ z γ * (toIsometryEquiv (b z y))⁻¹ =
        (toIsometryEquiv (b z (γ * y.1, y.2)))⁻¹ * γ.1 := fun z hz γ y => by
    rw [hρ z hz, (hprimz z hz).2.2 γ y, map_mul, map_inv, toIsometryEquiv_twist]
    group
  have hzero : ∀ w : FreeGroup (Edge V Γ), edgeHom (a 0) w = 1 := fun w => by
    rw [ha0, edgeHom_zero]
  have han : ∀ (w : FreeGroup (Edge V Γ)) p q,
      AnalyticOnNhd 𝕜 (fun z => edgeHom (a z) w p q) U := fun w p q z hz =>
    (((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ p q)).restrictScalars
      𝕜).analyticAt _).comp ((analyticAt_edgeHom hlin w (hfl z hz).1).comp (haa z hz))
  obtain ⟨F, hF⟩ := exists_finset_nearby_cocycle (Γ := Γ) (g := g) (h := h) (c := c) (r := r)
  refine ⟨U, b, K, ρ, hU, hU0, fun y => han _, fun γ => han _, fun y => hzero _,
    fun γ => hzero _, fun z hz => (hprimz z hz).2.2, fun z hz γ q => ?_, fun z hz γ y q => ?_,
    fun z hz i => ?_, F, fun N hN => ?_⟩
  · rw [hρ z hz]
    rfl
  · have h1 := DFunLike.congr_fun (hmap z hz γ y) q
    simp only [← map_inv] at h1
    exact h1
  · have htr := congrFun (hsol z hz).2.2 i
    rw [meridianTrace, edgeHom_pathWord (hprimz z hz).1 (hP i)] at htr
    rw [(hprimz z hz).2.2 (m i) (x i), hD.meridian_eq_toIsometryEquiv, twist_toIsometryEquiv,
      ← htr]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [show (b z (m i * (x i).1, (x i).2))⁻¹ *
        (g i * translationMatrix 1 * (g i)⁻¹ * b z (x i) *
          (g i * translationMatrix 1 * (g i)⁻¹)⁻¹) * (g i * translationMatrix 1 * (g i)⁻¹) =
      ((b z (m i * (x i).1, (x i).2))⁻¹ * (g i * translationMatrix 1 * (g i)⁻¹)) * b z (x i) by
        group,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
    ring
  -- rigidity
  obtain ⟨ε, hε, hnear⟩ := hF _ (hrig N hN)
  refine ⟨ε, hε, fun ρ' hρ' => ?_⟩
  obtain ⟨u, hu, hflat, hedge⟩ := hnear ρ' hρ'
  obtain ⟨z, hzN, hzU, C, hC, hCe⟩ := hu hflat
  set f : Γ × V → (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) := fun y =>
    (y.1.1 * (ρ' y.1)⁻¹)⁻¹ * toIsometryEquiv (C y * b z y)
  have hf : ∀ p q, Meets g h c r ![p, q] → f p = f q := fun p q hpq => by
    have h1 := hedge p q hpq
    rw [hCe p q hpq, (hprimz z hzU).1 p q hpq] at h1
    simp only [map_mul, map_inv] at h1
    have h2 : toIsometryEquiv (C p) * toIsometryEquiv (b z p) =
        p.1.1 * (ρ' p.1)⁻¹ * (ρ' q.1 * q.1.1⁻¹) *
          (toIsometryEquiv (C q) * toIsometryEquiv (b z q)) := by
      rw [← h1]
      group
    simp only [f, map_mul, h2]
    group
  set y₁ : Γ × V := (1, x₀.2)
  refine ⟨z, hzN, hzU, C y₁ * b z y₁, fun γ p => ?_⟩
  have h1 : f (γ * y₁.1, y₁.2) = f y₁ :=
    (eq_of_isMeetingPath hf (hR _)).symm.trans (eq_of_isMeetingPath hf (hR y₁))
  simp only [f, y₁, mul_one, map_mul, Subgroup.coe_one, map_one, one_mul, inv_one] at h1
  have h2 : ρ' γ * (toIsometryEquiv (C y₁) * toIsometryEquiv (b z y₁)) =
      toIsometryEquiv (C y₁) * toIsometryEquiv (b z y₁) * ρ z γ := by
    have h3 := hmap z hzU γ y₁
    have h4 : ρ z γ = (toIsometryEquiv (b z (γ * y₁.1, y₁.2)))⁻¹ * γ.1 *
        toIsometryEquiv (b z y₁) := by
      rw [← h3]
      group
    have h5 : toIsometryEquiv (C (γ * y₁.1, y₁.2)) =
        γ.1 * toIsometryEquiv (C y₁) * γ.1⁻¹ := by rw [hC γ y₁, toIsometryEquiv_twist]
    simp only [y₁, mul_one] at h4 h5
    rw [h4]
    simp only [y₁]
    conv_rhs => rw [← h1, h5]
    group
  have h6 := DFunLike.congr_fun h2 p
  rw [← map_mul] at h6
  exact h6

end Canon

end
