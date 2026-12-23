/-
An elliptic family on a compact manifold as a system on the torus.
-/
import Canon.Lemmas.Parabolic.Manifold.Coefficients
import Canon.Lemmas.Parabolic.Torus.Quasilinear.System

/-!
# From a manifold to a linear system on the torus

A compact manifold is placed in the unit cube by `ι` with a retraction `r`; the vector fields are
the periodic extensions of the columns of the derivative `P` of `ι ∘ r`.  With the symbol of the
operator completed to a positive definite matrix by `(1 - P)(1 - P)ᵀ`, the drift and the zeroth
order term, this gives a linear system on the torus which induces the family on the manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Parabolic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A second partial derivative is the second derivative on two basis vectors. -/
theorem pd_pd_eq {d : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (c b : Fin d)
    (z : Fin d → ℝ) :
    pd c (pd b φ) z = fderiv ℝ (fderiv ℝ φ) z (Pi.single c 1) (Pi.single b 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  unfold pd
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- The entry `(c, a)` of the derivative of a map of tuples. -/
def jacobianEntry {d : ℕ} (ρ : (Fin d → ℝ) → Fin d → ℝ) (c a : Fin d) (z : Fin d → ℝ) : ℝ :=
  fderiv ℝ ρ z (Pi.single a 1) c

/-- A linear map of tuples in terms of the entries. -/
theorem fderiv_apply_eq_sum_jacobianEntry {d : ℕ} (ρ : (Fin d → ℝ) → Fin d → ℝ) (z v : Fin d → ℝ)
    (c : Fin d) : fderiv ℝ ρ z v c = ∑ a, v a * jacobianEntry ρ c a z :=
  apply_eq_sum_single
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) c).comp (fderiv ℝ ρ z)) v

/-- **Reduction to the torus.**  An elliptic family on a nonempty compact manifold is induced by
an admissible linear system on a torus. -/
theorem IsEllipticFamily.exists_system [CompactSpace M] [T2Space M] [Nonempty M] {τ : ℝ}
    (hτ : 0 < τ) {L : ℝ → (M → ℝ) → M → ℝ} (hL : IsEllipticFamily n τ L) :
    ∃ (N : ℕ) (ι : M → Fin N → ℝ) (S : QuasilinearSystem N 1 N),
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ ι ∧ S.IsAdmissible ∧
      (∀ (t c : ℝ) (U : Fin 1 → (Fin N → ℝ) → ℝ), (∀ i, ContDiff ℝ ∞ (U i)) →
        ∀ i z, S.rhs t (c • U) i z = c * S.rhs t U i z) ∧
      (∀ t ∈ Icc 0 τ, ∀ U : Fin 1 → (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ (U 0) →
        ∀ x, S.rhs t U 0 (ι x) = L t (U 0 ∘ ι) x) ∧
      (∀ u₀ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u₀ →
        ∃ φ : (Fin N → ℝ) → ℝ, IsPeriodic φ ∧ ContDiff ℝ ∞ φ ∧ ∀ x, φ (ι x) = u₀ x) := by
  obtain ⟨N, ι, U, r, χ, hι, hU, hUc, hr, hιU, hri, hχ, hχU, hχ1⟩ :=
    exists_cubeEmbedding (n := n) (M := M)
  set ρ : (Fin N → ℝ) → Fin N → ℝ := ι ∘ r with hρdef
  have hρ : ContDiffOn ℝ ∞ ρ U := (hι.comp_contMDiffOn hr).contDiffOn
  have hρι : ∀ x, ρ (ι x) = ι x := fun x => by simp [hρdef, hri]
  have hιk : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun z => ι z k := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) k).contMDiff.comp hι
  -- the entries of `P` on `M`
  set P : Fin N → Fin N → M → ℝ := fun c a x => jacobianEntry ρ c a (ι x) with hPdef
  have hJ : ∀ c a, ContDiffOn ℝ ∞ (jacobianEntry ρ c a) U := fun c a =>
    contDiffOn_pi.1 ((hρ.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const) c
  have hP : ∀ c a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (P c a) := fun c a =>
    (hJ c a).contMDiffOn.comp_contMDiff hι hιU
  -- the completed symbol
  set Q : Fin N → Fin N → M → ℝ := fun a b x =>
    ∑ k, ((if a = k then 1 else 0) - P a k x) * ((if b = k then 1 else 0) - P b k x) with hQdef
  have hQ : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (Q a b) := fun a b =>
    contMDiff_finsetSum fun k _ =>
      (contMDiff_const.sub (hP a k)).mul (contMDiff_const.sub (hP b k))
  set A : Fin N → Fin N → ℝ → M → ℝ := fun a b t x =>
    symbolCoeff L (fun z => ι z a) (fun z => ι z b) t x + Q a b x with hAdef
  have hext : ∀ {f : ℝ → M → ℝ}, (∀ x : M, ContDiffOn ℝ ∞ (fun p : ℝ × Model n =>
      f p.1 ((chartAt (Model n) x).symm p.2)) (Icc 0 τ ×ˢ (chartAt (Model n) x).target)) →
      ∃ F : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ F ∧
        (∀ t z i, F (t, z + Pi.single i 1) = F (t, z)) ∧
        ∀ t ∈ Icc 0 τ, ∀ x, F (t, ι x) = f t x := fun hf =>
    exists_periodic_extension hU hUc hr hri hιU hχ hχU (fun x => (hχ1 x).self_of_nhds) hτ hf
  choose FA hFA hFAp hFAe using fun a b => hext (f := A a b) fun x =>
    (hL.contDiffOn_symbolCoeff (hιk a) (hιk b) x).add
      ((contDiffOn_comp_chart_symm (hQ a b) (chart_mem_atlas _ x)).comp contDiffOn_snd
        fun _ hp => hp.2)
  choose FB hFB hFBp hFBe using fun a => hext (f := driftCoeff L (fun z => ι z a))
    (hL.contDiffOn_driftCoeff (hιk a))
  obtain ⟨FC, hFC, hFCp, hFCe⟩ := hext (f := fun t x => L t (fun _ => 1) x)
    (hL.contDiffOn_apply contMDiff_const)
  -- facts at a point of the manifold
  have hpt : ∀ x : M, (∀ c d, ∑ a, P c a x * P a d x = P c d x) ∧
      (∀ (ξ : Fin N → ℝ), (∀ i : Fin n, ∑ c, ξ c * fderiv ℝ
          (fun y => ι ((chartAt (Model n) x).symm y) c) (chartAt (Model n) x x)
          (EuclideanSpace.single i 1) = 0) → ∀ d, ∑ c, ξ c * P c d x = 0) ∧
      ∀ (i : Fin n) c, ∑ a, P c a x * fderiv ℝ (fun y => ι ((chartAt (Model n) x).symm y) a)
          (chartAt (Model n) x x) (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y => ι ((chartAt (Model n) x).symm y) c) (chartAt (Model n) x x)
          (EuclideanSpace.single i 1) := by
    intro x
    set e := chartAt (Model n) x with he
    set j : Model n → Fin N → ℝ := fun y => ι (e.symm y) with hjdef
    have hx : x ∈ e.source := mem_chart_source _ x
    have hex : e.symm (e x) = x := e.left_inv hx
    have hρd : DifferentiableAt ℝ ρ (ι x) :=
      (hρ.contDiffAt (hU.mem_nhds (hιU x))).differentiableAt (by simp)
    have hjd : DifferentiableAt ℝ j (e x) :=
      differentiableAt_pi.2 fun k => ((contDiffOn_comp_chart_symm (hιk k)
        (chart_mem_atlas _ x)).contDiffAt (e.open_target.mem_nhds (e.map_source hx))
          ).differentiableAt (by simp)
    have hjx : j (e x) = ι x := by simp [hjdef, hex]
    set W : Set (Fin N → ℝ) := U ∩ r ⁻¹' e.source
    have hW : IsOpen W := hr.continuousOn.isOpen_inter_preimage hU e.open_source
    have hxW : ι x ∈ W := ⟨hιU x, by simp [hri, hx]⟩
    have hKd : DifferentiableAt ℝ (e ∘ r) (ι x) :=
      ((contMDiffOn_chart.comp (hr.mono inter_subset_left) inter_subset_right
        ).contDiffOn.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)
    have hfac : ρ =ᶠ[𝓝 (ι x)] j ∘ (e ∘ r) := by
      filter_upwards [hW.mem_nhds hxW] with z hz
      simp only [hρdef, hjdef, Function.comp_apply, e.left_inv hz.2]
    have hidem : fderiv ℝ ρ (ι x) = (fderiv ℝ ρ (ι x)).comp (fderiv ℝ ρ (ι x)) := by
      conv_lhs => rw [(show ρ =ᶠ[𝓝 (ι x)] ρ ∘ ρ from Eventually.of_forall fun z => by
        simp [hρdef, hri]).fderiv_eq]
      rw [fderiv_comp (ι x) (by rw [hρι]; exact hρd) hρd, hρι]
    have hj : fderiv ℝ j (e x) = (fderiv ℝ ρ (ι x)).comp (fderiv ℝ j (e x)) := by
      conv_lhs => rw [(show j =ᶠ[𝓝 (e x)] ρ ∘ j from Eventually.of_forall fun z => by
        simp [hρdef, hjdef, hri]).fderiv_eq]
      rw [fderiv_comp (e x) (by rw [hjx]; exact hρd) hjd, hjx]
    refine ⟨fun c d => ?_, fun ξ hξ d => ?_, fun i c => ?_⟩
    · have h := congrFun (DFunLike.congr_fun hidem (Pi.single d 1)) c
      rw [ContinuousLinearMap.comp_apply] at h
      exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans
        ((fderiv_apply_eq_sum_jacobianEntry ρ (ι x) (fderiv ℝ ρ (ι x) (Pi.single d 1)) c
          ).symm.trans h.symm)
    · have hker : ∀ v, ∑ c, ξ c * fderiv ℝ j (e x) v c = 0 := by
        intro v
        set ℓ : Model n →L[ℝ] ℝ := (∑ c, ξ c • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin N => ℝ) c).comp (fderiv ℝ j (e x))
        have hℓ : ∀ w, ℓ w = ∑ c, ξ c * fderiv ℝ j (e x) w c := fun w => by simp [ℓ]
        have hb : ℓ = 0 := by
          ext w
          rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w, map_sum]
          simp only [zero_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [EuclideanSpace.basisFun_apply, map_smul, hℓ]
          simp_rw [fderiv_apply_component hjd]
          rw [hξ i, smul_zero]
        rw [← hℓ, hb]
        rfl
      have h : fderiv ℝ ρ (ι x) = (fderiv ℝ j (e x)).comp (fderiv ℝ (e ∘ r) (ι x)) := by
        rw [hfac.fderiv_eq, fderiv_comp (ι x) (by simpa [hri] using hjd) hKd]
        simp [hri]
      simp only [hPdef, jacobianEntry, h, ContinuousLinearMap.comp_apply]
      exact hker _
    · have h := congrFun (DFunLike.congr_fun hj (EuclideanSpace.single i 1)) c
      rw [ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_jacobianEntry] at h
      simp only [fderiv_apply_component hjd] at h
      exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans h.symm
  -- positivity of the completed symbol
  set K : Set (Fin N → Fin N → ℝ) :=
    (fun p : ℝ × M => fun a b => FA a b (p.1, ι p.2)) '' (Icc 0 τ ×ˢ univ)
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_univ).image
    (continuous_pi fun a => continuous_pi fun b =>
      (hFA a b).continuous.comp (continuous_fst.prodMk (hι.continuous.comp continuous_snd)))
  have hKs : ∀ S ∈ K, ∀ a b, S a b = S b a := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩ a b
    simp only [hFAe a b t ht, hFAe b a t ht, hAdef, hQdef, symbolCoeff]
    rw [show (fun z => ι z b * ι z a) = fun z => ι z a * ι z b from funext fun z => mul_comm _ _,
      Finset.sum_congr rfl fun k _ => mul_comm ((if b = k then (1 : ℝ) else 0) - P b k x) _]
    ring
  have hKp : ∀ S ∈ K, ∀ ξ : Fin N → ℝ, ξ ≠ 0 → 0 < ∑ a, ∑ b, S a b * ξ a * ξ b := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩ ξ hξ
    obtain ⟨-, a, hpos, ha⟩ := hL.exists_expansion hι ht x
    obtain ⟨-, hker, -⟩ := hpt x
    set J : Fin N → Fin n → ℝ := fun c i => fderiv ℝ
      (fun y => ι ((chartAt (Model n) x).symm y) c) (chartAt (Model n) x x)
      (EuclideanSpace.single i 1)
    set w : Fin n → ℝ := fun i => ∑ c, ξ c * J c i with hw
    set v : Fin N → ℝ := fun k => ∑ c, ξ c * ((if c = k then 1 else 0) - P c k x) with hv
    have hsplit : ∑ c, ∑ b, FA c b (t, ι x) * ξ c * ξ b =
        ∑ i, ∑ j, a i j * w i * w j + ∑ k, v k ^ 2 := by
      have h1 : ∑ i, ∑ j, a i j * w i * w j =
          ∑ c, ∑ b, ∑ i, ∑ j, a i j * (J c i * J b j) * (ξ c * ξ b) := by
        simp only [hw, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm_cycle]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
          (t := (Finset.univ : Finset (Fin N)))]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ k, v k ^ 2 = ∑ c, ∑ b, Q c b x * (ξ c * ξ b) := by
        simp only [hv, hQdef, sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hFAe c b t ht, hAdef, ha, ← Finset.sum_mul, J]
      ring
    simp only [hsplit]
    by_cases hw0 : w = 0
    · have hPv : ∀ d, ∑ c, ξ c * P c d x = 0 := hker ξ fun i => congrFun hw0 i
      have hvξ : v = ξ := funext fun k => by
        simp [hv, mul_sub, Finset.sum_sub_distrib, hPv]
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hξ
      rw [hw0, hvξ]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      exact Finset.sum_pos' (fun k _ => sq_nonneg _)
        ⟨k, Finset.mem_univ k, pow_two_pos_of_ne_zero hk⟩
    · exact add_pos_of_pos_of_nonneg (hpos w hw0) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  obtain ⟨Φ, hΦ, hΦs, hΦp, hΦK⟩ := exists_posDef_projection hKc hKs hKp
  set X : Fin N → (Fin N → ℝ) → Fin N → ℝ := fun a z c =>
    periodize (fun w => χ w * jacobianEntry ρ c a w) z with hXdef
  have hXsupp : ∀ c a, tsupport (fun w => χ w * jacobianEntry ρ c a w) ⊆ openCube N :=
    fun c a => tsupport_mul_subset_left.trans (hχU.trans hUc)
  have hXs : ∀ c a, ContDiff ℝ ∞ fun w => χ w * jacobianEntry ρ c a w := by
    refine fun c a => contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ U
    · exact hχ.contDiffAt.mul ((hJ c a).contDiffAt (hU.mem_nhds hz))
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hχU h)] with w hw
      simp [hw]
  set S : QuasilinearSystem N 1 N := ⟨X, fun t z _ a b => Φ (fun a b => FA a b (t, z)) a b,
    fun t z u q _ => (∑ a, FB a (t, z) * q a 0) + FC (t, z) * u 0⟩ with hS
  have hXd : ∀ a, ContDiff ℝ ∞ (X a) := fun a =>
    contDiff_pi.2 fun c => contDiff_periodize (hXsupp c a) (hXs c a)
  have hXat : ∀ a x, X a (ι x) = fderiv ℝ ρ (ι x) (Pi.single a 1) := fun a x => funext fun c => by
    simp only [hXdef, periodize_of_mem_openCube (hUc (hιU x)), (hχ1 x).self_of_nhds, Pi.one_apply,
      one_mul, jacobianEntry]
  refine ⟨N, ι, S, hι, ?_, fun t c V hV i z => ?_, fun t ht V hV x => ?_, fun u₀ hu₀ => ?_⟩
  · refine ⟨hXd, fun a z p => funext fun c =>
        isPeriodic_periodize (fun w => χ w * jacobianEntry ρ c a w) z p, fun a b => ?_,
      fun t z p u => ?_, fun t z u a b => hΦs _ a b, fun t z u ξ hξ => hΦp _ ξ hξ, fun i => ?_,
      fun t z p u q => ?_⟩
    · exact (contDiff_pi.1 (contDiff_pi.1 (hΦ.comp (contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
        (hFA a b).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))) a) b)
    · simp only [hS, hFAp]
    · have h1 : ∀ a, ContDiff ℝ ∞
          fun w : ℝ × (Fin N → ℝ) × (Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ) => w.2.2.2 a 0 :=
        fun a => contDiff_pi.1 (contDiff_pi.1 (contDiff_snd.comp (contDiff_snd.comp
          contDiff_snd)) a) 0
      have h0 : ContDiff ℝ ∞
          fun w : ℝ × (Fin N → ℝ) × (Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ) => w.2.2.1 0 :=
        contDiff_pi.1 (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)) 0
      exact (ContDiff.sum fun a _ => ((hFB a).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul (h1 a)).add
          ((hFC.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul h0)
    · simp only [hS, hFBp, hFCp]
  · have h1 : ∀ a (ψ : (Fin N → ℝ) → ℝ), ContDiff ℝ ∞ ψ →
        alongField (X a) (c • ψ) = c • alongField (X a) ψ := fun a ψ hψ => funext fun w => by
      simp [alongField, fderiv_const_smul ((hψ.differentiable (by simp)) w)]
    have hd : ∀ a j, ContDiff ℝ ∞ (alongField (X a) (V j)) := fun a j =>
      ((hV j).fderiv_right (m := ∞) (by simp)).clm_apply (hXd a)
    simp only [QuasilinearSystem.rhs, hS, alongFields, Pi.smul_apply, h1 _ _ (hV _), h1 _ _ (hd _ _),
      smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => by ring) (by ring)
  · set φ : (Fin N → ℝ) → ℝ := fun z => χ z * V 0 (ρ z) with hφdef
    have hφ : ContDiff ℝ ∞ φ := by
      refine contDiff_iff_contDiffAt.2 fun z => ?_
      by_cases hz : z ∈ U
      · exact hχ.contDiffAt.mul (hV.contDiffAt.comp z (hρ.contDiffAt (hU.mem_nhds hz)))
      · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hχU h)] with w hw
        simp [hφdef, hw]
    have hφev : ∀ x', φ =ᶠ[𝓝 (ι x')] V 0 ∘ ρ := fun x' => by
      filter_upwards [hχ1 x'] with z hz
      simp [hφdef, hz]
    have hφι : φ ∘ ι = V 0 ∘ ι := funext fun x' => by
      simp [Function.comp_apply, (hφev x').eq_of_nhds, hρι]
    have hρat : ∀ x', DifferentiableAt ℝ ρ (ι x') := fun x' =>
      (hρ.contDiffAt (hU.mem_nhds (hιU x'))).differentiableAt (by simp)
    have hstep : ∀ (ψ : (Fin N → ℝ) → ℝ), ContDiff ℝ ∞ ψ → ∀ a x',
        alongField (X a) ψ (ι x') = fderiv ℝ (ψ ∘ ρ) (ι x') (Pi.single a 1) := by
      intro ψ hψ a x'
      rw [fderiv_comp (ι x') ((hψ.differentiable (by simp)) _) (hρat x'), hρι,
        ContinuousLinearMap.comp_apply, alongField, hXat]
    have hfirst : ∀ a x', alongField (X a) (V 0) (ι x') = pd a φ (ι x') := fun a x' => by
      rw [hstep _ hV, pd, (hφev x').fderiv_eq]
    have hsecond : ∀ a b, alongFields (X a) (X b) (V 0) (ι x) =
        ∑ c, P c a x * fderiv ℝ (fderiv ℝ φ) (ι x) (Pi.single c 1) (Pi.single b 1) := by
      intro a b
      have hG : ContDiff ℝ ∞ (alongField (X b) (V 0)) :=
        (hV.fderiv_right (m := ∞) (by simp)).clm_apply (hXd b)
      have hev : alongField (X b) (V 0) ∘ ρ =ᶠ[𝓝 (ι x)] pd b φ ∘ ρ :=
        Eventually.of_forall fun z => hfirst b (r z)
      rw [alongFields, hstep _ hG, hev.fderiv_eq, fderiv_comp (ι x)
        ((contDiff_pd hφ b).differentiable (by simp) _) (hρat x), hρι,
        ContinuousLinearMap.comp_apply, apply_eq_sum_single (fderiv ℝ (pd b φ) (ι x))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show fderiv ℝ (pd b φ) (ι x) (Pi.single c 1) = pd c (pd b φ) (ι x) from rfl,
        pd_pd_eq hφ]
      rfl
    have hPA : ∀ c b, ∑ a, P c a x * A a b t x =
        symbolCoeff L (fun z => ι z c) (fun z => ι z b) t x := by
      obtain ⟨-, α, -, hα⟩ := hL.exists_expansion hι ht x
      obtain ⟨hPP, -, hPJ⟩ := hpt x
      intro c b
      have hzero : ∑ a, P c a x * Q a b x = 0 := by
        simp only [hQdef, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, hPP]
        simp
      simp only [hAdef, mul_add, Finset.sum_add_distrib, hzero, add_zero, hα, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hPJ i c, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    obtain ⟨hexp, -⟩ := hL.exists_expansion hι ht x
    rw [← hφι, hexp φ hφ]
    have hK' : Φ (fun a b => FA a b (t, ι x)) = fun a b => FA a b (t, ι x) :=
      hΦK _ ⟨(t, x), ⟨ht, mem_univ _⟩, rfl⟩
    simp only [QuasilinearSystem.rhs, hS]
    rw [hK']
    simp only [hFAe _ _ t ht, hFBe _ t ht, hFCe t ht, hfirst, hsecond,
      show φ (ι x) = V 0 (ι x) from congrFun hφι x]
    rw [← add_assoc]
    congr 2
    have key : ∀ b c, ∑ a, A a b t x *
        (P c a x * fderiv ℝ (fderiv ℝ φ) (ι x) (Pi.single c 1) (Pi.single b 1)) =
        symbolCoeff L (fun z => ι z c) (fun z => ι z b) t x *
          fderiv ℝ (fderiv ℝ φ) (ι x) (Pi.single c 1) (Pi.single b 1) := by
      intro b c
      rw [← hPA c b, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => key b c
  · obtain ⟨F, hF, hFp, hFe⟩ := hext (f := fun _ => u₀) fun x =>
      (contDiffOn_comp_chart_symm hu₀ (chart_mem_atlas _ x)).comp contDiffOn_snd fun _ hp => hp.2
    exact ⟨fun z => F (0, z), fun z i => hFp 0 z i, hF.comp (contDiff_const.prodMk contDiff_id),
      fun x => hFe 0 (left_mem_Icc.2 hτ.le) x⟩

end Parabolic
