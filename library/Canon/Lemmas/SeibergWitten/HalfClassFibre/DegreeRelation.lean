/-
Relations between the degrees of fields from relations between the transition factors of lifts.
-/
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.HalfClassFibre.PhaseForm
import Canon.SeibergWitten.TuraevClass

/-!
# Degrees and transition factors

Let a closed three-manifold be the union of two open sets, and let fields without zeros have
smooth lifts to spinors on both, with transition factors `g i`.  If `∏ g i ^ k i = A * B` on the
overlap for functions of modulus one which are smooth on the two sets, then the potentials of
the lifts glue to a one-form with exterior derivative `∑ k i` times the area forms, so by
Stokes' formula `∑ k i deg (θ, n i) = 0` for every map `θ` to the circle.

## Main definitions

* `SeibergWitten.IsSmoothLift`: a smooth lift of a direction to spinors of length one.

## Main results

* `SeibergWitten.phaseForm_zpow`, `SeibergWitten.phaseForm_prod_zpow`: monomials.
* `SeibergWitten.sum_zsmul_degree_eq_zero`: the relation of the degrees.
-/

open scoped Manifold ContDiff Topology
open Set Matrix Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The pair `s` of complex functions is on `U` a smooth lift of length one of the map `N` to the
sphere. -/
def IsSmoothLift (U : Set M) (N : M → Fin 3 → ℝ) (s : M → ℂ × ℂ) : Prop :=
  ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ s x ∧
    Complex.normSq (s x).1 + Complex.normSq (s x).2 = 1 ∧ spinorDirection (s x) = N x

/-- A function of modulus one does not vanish. -/
theorem ne_zero_of_normSq_eq_one {z : ℂ} (h : Complex.normSq z = 1) : z ≠ 0 :=
  fun h0 => by simp [h0] at h

variable {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The one-form of a power of a function of modulus one. -/
theorem phaseForm_zpow {f : M → ℂ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (h1 : ∀ᶠ y in 𝓝 x, Complex.normSq (f y) = 1) (n : ℤ) (l : Fin 3) :
    phaseForm e (fun y => f y ^ n) l x = n * phaseForm e f l x ∧
      MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => f y ^ n) x := by
  have hx := h1.self_of_nhds
  have hinv : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (f y)⁻¹) x :=
    ((differentiableAt_inv (𝕜 := ℂ) (ne_zero_of_normSq_eq_one hx)).restrictScalars ℝ
      ).comp_mdifferentiableAt hf
  have hkey : phaseForm e (fun y => (f y)⁻¹) l x = -phaseForm e f l x := by
    have h := phaseForm_mul (e := e) hf hinv l
    rw [map_inv₀, hx, inv_one, one_mul, one_mul] at h
    have h0 : (fun y => f y * (f y)⁻¹) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [h1] with y hy
      exact mul_inv_cancel₀ (ne_zero_of_normSq_eq_one hy)
    rw [(phaseForm_congr h0 l).self_of_nhds, phaseForm_const] at h
    linarith
  induction n using Int.induction_on with
  | zero =>
    simp only [zpow_zero, Int.cast_zero, zero_mul]
    exact ⟨phaseForm_const 1 l x, mdifferentiableAt_const⟩
  | succ m ih =>
    have hev : (fun y => f y ^ ((m : ℤ) + 1)) =ᶠ[𝓝 x] fun y => f y ^ (m : ℤ) * f y := by
      filter_upwards [h1] with y hy
      exact zpow_add_one₀ (ne_zero_of_normSq_eq_one hy) _
    refine ⟨?_, (ih.2.hasMFDerivAt.mul' hf.hasMFDerivAt).mdifferentiableAt.congr_of_eventuallyEq
      hev⟩
    rw [(phaseForm_congr hev l).self_of_nhds, phaseForm_mul ih.2 hf, hx, map_zpow₀, hx,
      one_zpow, ih.1]
    push_cast
    ring
  | pred m ih =>
    have hev : (fun y => f y ^ (-(m : ℤ) - 1)) =ᶠ[𝓝 x] fun y => f y ^ (-(m : ℤ)) * (f y)⁻¹ := by
      filter_upwards [h1] with y hy
      exact zpow_sub_one₀ (ne_zero_of_normSq_eq_one hy) _
    refine ⟨?_, (ih.2.hasMFDerivAt.mul' hinv.hasMFDerivAt).mdifferentiableAt.congr_of_eventuallyEq
      hev⟩
    rw [(phaseForm_congr hev l).self_of_nhds, phaseForm_mul ih.2 hinv, map_inv₀, hx, map_zpow₀,
      hx, one_zpow, inv_one, ih.1, hkey]
    push_cast
    ring

/-- The one-form of a monomial in functions of modulus one. -/
theorem phaseForm_prod_zpow {ι : Type*} (J : Finset ι) (k : ι → ℤ) {f : ι → M → ℂ} {x : M}
    (hf : ∀ i ∈ J, MDifferentiableAt I 𝓘(ℝ, ℂ) (f i) x)
    (h1 : ∀ i ∈ J, ∀ᶠ y in 𝓝 x, Complex.normSq (f i y) = 1) (l : Fin 3) :
    phaseForm e (fun y => ∏ i ∈ J, f i y ^ k i) l x = ∑ i ∈ J, k i * phaseForm e (f i) l x ∧
      MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => ∏ i ∈ J, f i y ^ k i) x ∧
      Complex.normSq (∏ i ∈ J, f i x ^ k i) = 1 := by
  classical
  induction J using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, map_one]
    exact ⟨phaseForm_const 1 l x, mdifferentiableAt_const, trivial⟩
  | insert a J ha ih =>
    obtain ⟨h2, h3, h4⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    obtain ⟨h5, h6⟩ := phaseForm_zpow (e := e) (hf a (Finset.mem_insert_self a J))
      (h1 a (Finset.mem_insert_self a J)) (k a) l
    have hne : Complex.normSq (f a x ^ k a) = 1 := by
      rw [map_zpow₀, (h1 a (Finset.mem_insert_self a J)).self_of_nhds, one_zpow]
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨?_, (h6.hasMFDerivAt.mul' h3.hasMFDerivAt).mdifferentiableAt, ?_⟩
    · rw [phaseForm_mul h6 h3, h4, hne, h5, h2, one_mul, one_mul]
    · rw [map_mul, hne, h4, one_mul]

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **Relations of transition factors give relations of degrees.** -/
theorem sum_zsmul_degree_eq_zero (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {ι : Type*} (J : Finset ι) (k : ι → ℤ) {u : ι → (x : M) → TangentSpace I x}
    (hu : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u i x⟩ : TangentBundle I M)))
    (hu0 : ∀ i x, u i x ≠ 0) {U₁ U₂ : Set M} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hU : U₁ ∪ U₂ = univ) {s₁ s₂ : ι → M → ℂ × ℂ}
    (hs₁ : ∀ i ∈ J, IsSmoothLift I U₁ (direction he (u i)) (s₁ i))
    (hs₂ : ∀ i ∈ J, IsSmoothLift I U₂ (direction he (u i)) (s₂ i)) {g : ι → M → ℂ}
    (hg : ∀ i ∈ J, ∀ x ∈ U₁ ∩ U₂, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g i) x ∧
      Complex.normSq (g i x) = 1 ∧ s₂ i x = (g i x * (s₁ i x).1, g i x * (s₁ i x).2))
    {A B : M → ℂ} (hA : ∀ x ∈ U₁, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ A x ∧ Complex.normSq (A x) = 1)
    (hB : ∀ x ∈ U₂, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ B x ∧ Complex.normSq (B x) = 1)
    (hAB : ∀ x ∈ U₁ ∩ U₂, ∏ i ∈ J, g i x ^ k i = A x * B x) :
    ∑ i ∈ J, (k i : ℝ) * IsTuraevClass.degree o he θ (u i) = 0 := by
  classical
  borelize M
  have h12 : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  -- the two one-forms
  let P₁ : Fin 3 → M → ℝ := fun l x =>
    ∑ i ∈ J, (k i : ℝ) * spinorPotential e (s₁ i) l x + phaseForm e A l x
  let P₂ : Fin 3 → M → ℝ := fun l x =>
    ∑ i ∈ J, (k i : ℝ) * spinorPotential e (s₂ i) l x + -phaseForm e B l x
  have hsmooth : ∀ {U : Set M} (hU : IsOpen U) {s : ι → M → ℂ × ℂ}
      (_ : ∀ i ∈ J, IsSmoothLift I U (direction he (u i)) (s i)) (i : ι) (_ : i ∈ J) (l : Fin 3)
      (x : M) (_ : x ∈ U), ContMDiffAt I 𝓘(ℝ) ∞ (spinorPotential e (s i) l) x := by
    intro U hU s hs i hi l x hx
    have h : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ (s i) y :=
      eventually_of_mem (hU.mem_nhds hx) fun y hy => (hs i hi y hy).1
    exact (contMDiffAt_phaseForm he (h.mono fun y hy =>
      (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contDiffAt.comp_contMDiffAt hy) l).add
      (contMDiffAt_phaseForm he (h.mono fun y hy =>
      (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contDiffAt.comp_contMDiffAt hy) l)
  have hP₁ : ∀ l, ∀ x ∈ U₁, ContMDiffAt I 𝓘(ℝ) ∞ (P₁ l) x := fun l x hx =>
    (ContMDiffAt.sum fun i hi => contMDiffAt_const.mul (hsmooth hU₁ hs₁ i hi l x hx)).add
      (contMDiffAt_phaseForm he (eventually_of_mem (hU₁.mem_nhds hx) fun y hy => (hA y hy).1) l)
  have hP₂ : ∀ l, ∀ x ∈ U₂, ContMDiffAt I 𝓘(ℝ) ∞ (P₂ l) x := fun l x hx =>
    (ContMDiffAt.sum fun i hi => contMDiffAt_const.mul (hsmooth hU₂ hs₂ i hi l x hx)).add
      (contMDiffAt_phaseForm he (eventually_of_mem (hU₂.mem_nhds hx) fun y hy => (hB y hy).1) l).neg
  have hagree : ∀ l, ∀ x ∈ U₁ ∩ U₂, P₁ l x = P₂ l x := by
    intro l x hx
    have hn := h12.mem_nhds hx
    have md : ∀ {f : M → ℂ}, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x → MDifferentiableAt I 𝓘(ℝ, ℂ) f x :=
      fun h => h.mdifferentiableAt (by simp)
    have h2 : ∀ i ∈ J, spinorPotential e (s₂ i) l x =
        phaseForm e (g i) l x + spinorPotential e (s₁ i) l x := fun i hi => by
      have hev : s₂ i =ᶠ[𝓝 x] fun y => (g i y * (s₁ i y).1, g i y * (s₁ i y).2) :=
        eventually_of_mem hn fun y hy => (hg i hi y hy).2.2
      rw [← spinorPotential_mul (md (hg i hi x hx).1)
        ((hs₁ i hi x hx.1).1.mdifferentiableAt (by simp)) (hg i hi x hx).2.1 (hs₁ i hi x hx.1).2.1]
      exact congrArg₂ (· + ·) (phaseForm_congr (hev.fun_comp Prod.fst) l).self_of_nhds
        (phaseForm_congr (hev.fun_comp Prod.snd) l).self_of_nhds
    have hmul : phaseForm e (fun y => A y * B y) l x = phaseForm e A l x + phaseForm e B l x := by
      rw [phaseForm_mul (md (hA x hx.1).1) (md (hB x hx.2).1), (hA x hx.1).2, (hB x hx.2).2,
        one_mul, one_mul]
    have hprod := (phaseForm_prod_zpow (e := e) J k (f := g) (x := x)
      (fun i hi => md (hg i hi x hx).1)
      (fun i hi => eventually_of_mem hn fun y hy => (hg i hi y hy).2.1) l).1
    have hev : (fun y => ∏ i ∈ J, g i y ^ k i) =ᶠ[𝓝 x] fun y => A y * B y :=
      eventually_of_mem hn hAB
    rw [(phaseForm_congr hev l).self_of_nhds, hmul] at hprod
    simp only [P₁, P₂]
    have hsum : ∑ i ∈ J, (k i : ℝ) * spinorPotential e (s₂ i) l x =
        ∑ i ∈ J, ((k i : ℝ) * phaseForm e (g i) l x + k i * spinorPotential e (s₁ i) l x) :=
      Finset.sum_congr rfl fun i hi => by rw [h2 i hi, mul_add]
    rw [hsum, Finset.sum_add_distrib, ← hprod]
    ring
  let P : Fin 3 → M → ℝ := fun l x => if x ∈ U₁ then P₁ l x else P₂ l x
  have hPev₁ : ∀ l, ∀ x ∈ U₁, P l =ᶠ[𝓝 x] P₁ l := fun l x hx =>
    eventually_of_mem (hU₁.mem_nhds hx) fun y hy => if_pos hy
  have hPev₂ : ∀ l, ∀ x ∈ U₂, P l =ᶠ[𝓝 x] P₂ l := fun l x hx =>
    eventually_of_mem (hU₂.mem_nhds hx) fun y hy => by
      by_cases h : y ∈ U₁
      · exact (if_pos h).trans (hagree l y ⟨h, hy⟩)
      · exact if_neg h
  have hcases : ∀ x, x ∈ U₁ ∨ x ∈ U₂ := fun x => hU.ge (mem_univ x)
  have hP : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (P l) := fun l x =>
    (hcases x).elim (fun hx => (hP₁ l x hx).congr_of_eventuallyEq (hPev₁ l x hx))
      fun hx => (hP₂ l x hx).congr_of_eventuallyEq (hPev₂ l x hx)
  -- the exterior derivative
  let area : ι → Fin 3 → M → ℝ := fun i j => areaComponent e (direction he (u i)) (j + 1) (j + 2)
  have hlin : ∀ {U : Set M} (hU : IsOpen U) {s : ι → M → ℂ × ℂ}
      (_ : ∀ i ∈ J, IsSmoothLift I U (direction he (u i)) (s i)) {p : Fin 3 → M → ℝ} (x : M)
      (_ : x ∈ U) (j : Fin 3), (∀ l, MDifferentiableAt I 𝓘(ℝ) (p l) x) →
      frameCurl he p j x = 0 →
      2 * frameCurl he (fun l y => ∑ i ∈ J, (k i : ℝ) * spinorPotential e (s i) l y + p l y) j x =
        ∑ i ∈ J, (k i : ℝ) * area i j x := by
    intro U hU s hs p x hx j hp hp0
    have hd := fun i hi l => (hsmooth hU hs i hi l x hx).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hadd : frameCurl he (fun l y => ∑ i ∈ J, (k i : ℝ) * spinorPotential e (s i) l y + p l y)
        j x = ∑ i ∈ J, (k i : ℝ) * frameCurl he (spinorPotential e (s i)) j x
          + frameCurl he p j x := by
      have hd' : ∀ i ∈ J, ∀ l, MDifferentiableAt I 𝓘(ℝ)
          (fun y => (k i : ℝ) * spinorPotential e (s i) l y) x := fun i hi l =>
        (mdifferentiableAt_const.hasMFDerivAt.mul' (hd i hi l).hasMFDerivAt).mdifferentiableAt
      have hc : ∀ i ∈ J, frameCurl he (fun l y => (k i : ℝ) * spinorPotential e (s i) l y) j x =
          (k i : ℝ) * frameCurl he (spinorPotential e (s i)) j x := fun i hi => by
        simp only [frameCurl]
        rw [frameDeriv_fun_mul e _ mdifferentiableAt_const (hd i hi _),
          frameDeriv_fun_mul e _ mdifferentiableAt_const (hd i hi _), frameDeriv_fun_const,
          frameDeriv_fun_const, mul_sub, mul_sub, Finset.mul_sum]
        simp only [zero_mul, add_zero]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
      have hS : ∀ l, MDifferentiableAt I 𝓘(ℝ)
          (fun y => ∑ i ∈ J, (k i : ℝ) * spinorPotential e (s i) l y) x := fun l =>
        (ContMDiffAt.sum fun i hi =>
          contMDiffAt_const.mul (hsmooth hU hs i hi l x hx)).mdifferentiableAt (n := ∞) (by simp)
      rw [← Finset.sum_congr rfl hc, ← frameCurl_finsetSum he J hd' j]
      simp only [frameCurl]
      rw [frameDeriv_fun_add e _ (hS _) (hp _), frameDeriv_fun_add e _ (hS _) (hp _)]
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    rw [hadd, hp0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hn := hU.mem_nhds hx
    rw [mul_left_comm, ← areaComponent_spinorDirection he
      (eventually_of_mem hn fun y hy => (hs i hi y hy).1)
      (eventually_of_mem hn fun y hy => (hs i hi y hy).2.1) j]
    exact congrArg _ (areaComponent_congr
      (eventually_of_mem hn fun y hy => (hs i hi y hy).2.2) _ _).self_of_nhds
  have hclosed : ∀ {f : M → ℂ} {U : Set M} (hU : IsOpen U)
      (_ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x ∧ Complex.normSq (f x) = 1) (j : Fin 3) (x : M)
      (_ : x ∈ U), frameCurl he (phaseForm e f) j x = 0 := by
    intro f U hU hf j x hx
    have hn := hU.mem_nhds hx
    rw [frameCurl_phaseForm he (eventually_of_mem hn fun y hy => (hf y hy).1) j]
    have m := (hf x hx).1.mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have ma : MDifferentiableAt I 𝓘(ℝ) (fun y => (f y).re) x :=
      Complex.reCLM.differentiableAt.comp_mdifferentiableAt m
    have mb : MDifferentiableAt I 𝓘(ℝ) (fun y => (f y).im) x :=
      Complex.imCLM.differentiableAt.comp_mdifferentiableAt m
    have hc : (fun y => (f y).re * (f y).re + (f y).im * (f y).im) =ᶠ[𝓝 x] fun _ => 1 :=
      eventually_of_mem hn fun y hy => by
        simpa [Complex.normSq_apply] using (hf y hy).2
    have h : ∀ i, (f x).re * frameDeriv e i (fun y => (f y).re) x
        + (f x).im * frameDeriv e i (fun y => (f y).im) x = 0 := fun i => by
      have h : frameDeriv e i (fun y => (f y).re * (f y).re + (f y).im * (f y).im) x =
          frameDeriv e i (fun _ : M => (1 : ℝ)) x :=
        congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) hc.mfderiv_eq
      have md : ∀ {a : M → ℝ}, MDifferentiableAt I 𝓘(ℝ) a x →
          MDifferentiableAt I 𝓘(ℝ) (fun y => a y * a y) x := fun ha =>
        (ha.hasMFDerivAt.mul' ha.hasMFDerivAt).mdifferentiableAt
      rw [frameDeriv_fun_const, frameDeriv_fun_add e i (md ma) (md mb),
        frameDeriv_fun_mul e i ma ma, frameDeriv_fun_mul e i mb mb] at h
      linarith
    have h1 : (f x).re * (f x).re + (f x).im * (f x).im = 1 := by
      simpa [Complex.normSq_apply] using (hf x hx).2
    have ha := h (j + 1)
    have hb := h (j + 2)
    linear_combination
      (-2 * (frameDeriv e (j + 1) (fun y => (f y).re) x * frameDeriv e (j + 2) (fun y => (f y).im) x
        - frameDeriv e (j + 1) (fun y => (f y).im) x
          * frameDeriv e (j + 2) (fun y => (f y).re) x)) * h1
      + 2 * ((f x).re * frameDeriv e (j + 2) (fun y => (f y).im) x
        - (f x).im * frameDeriv e (j + 2) (fun y => (f y).re) x) * ha
      - 2 * ((f x).re * frameDeriv e (j + 1) (fun y => (f y).im) x
        - (f x).im * frameDeriv e (j + 1) (fun y => (f y).re) x) * hb
  have hcurl : ∀ j x, 2 * frameCurl he P j x = ∑ i ∈ J, (k i : ℝ) * area i j x := by
    intro j x
    rcases hcases x with hx | hx
    · rw [frameCurl_congr he (fun l => hPev₁ l x hx) j]
      exact hlin hU₁ hs₁ x hx j (fun l => (contMDiffAt_phaseForm he
        (eventually_of_mem (hU₁.mem_nhds hx) fun y hy => (hA y hy).1) l).mdifferentiableAt
        (by simp)) (hclosed hU₁ hA j x hx)
    · rw [frameCurl_congr he (fun l => hPev₂ l x hx) j]
      have hB' : ∀ l, MDifferentiableAt I 𝓘(ℝ) (phaseForm e B l) x := fun l =>
        (contMDiffAt_phaseForm he (eventually_of_mem (hU₂.mem_nhds hx) fun y hy => (hB y hy).1) l
          ).mdifferentiableAt (by simp)
      refine hlin hU₂ hs₂ (p := fun l y => -phaseForm e B l y) x hx j (fun l => (hB' l).neg) ?_
      have hneg : ∀ i l, frameDeriv e i (fun y => -phaseForm e B l y) x =
          -frameDeriv e i (phaseForm e B l) x := fun i l =>
        congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x))
          (hB' l).hasMFDerivAt.neg.mfderiv
      have hz := hclosed hU₂ hB j x hx
      simp only [frameCurl, hneg, mul_neg, Finset.sum_neg_distrib] at hz ⊢
      linarith
  -- Stokes
  let η : Fin 3 → M → ℝ := fun l x => angularForm I θ x (fun _ => e l x)
  have hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l) := fun l => contMDiff_angularForm_frame he hθ l
  obtain ⟨-, hint⟩ := integral_sum_mul_frameCurl he hη hP
    fun j x => frameCurl_angularForm he hθ hθ1 j x
  have hA' : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (area i j) := fun i j =>
    contMDiff_areaComponent he (contMDiff_direction he (u i) (hu i) (hu0 i)) _ _
  have hI : ∀ i ∈ J, Integrable
      (fun x => (k i : ℝ) * ∑ j, η j x * area i j x) (frameVolume e) := fun i _ => by
    have := isLocallyFiniteMeasure_frameVolume he
    exact (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (hη j).continuous.mul (hA' i j).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∑ i ∈ J, (k i : ℝ) * IsTuraevClass.degree o he θ (u i)
      = (4 * Real.pi)⁻¹ * ∫ x, ∑ i ∈ J, (k i : ℝ) * ∑ j, η j x * area i j x ∂frameVolume e := by
        rw [integral_finsetSum J hI, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [IsTuraevClass.degree,
          integral_wedgeOne_angularForm_halfChernForm o he ho hθ he (u i) (hu i) (hu0 i),
          integral_const_mul]
        ring
    _ = (4 * Real.pi)⁻¹ * ∫ x, 2 * ∑ j, η j x * frameCurl he P j x ∂frameVolume e := by
        refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x => ?_))
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_left_comm 2, hcurl j x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [integral_const_mul, hint, mul_zero, mul_zero]

end SeibergWitten
