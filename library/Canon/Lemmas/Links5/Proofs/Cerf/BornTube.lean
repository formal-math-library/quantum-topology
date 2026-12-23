/-
Tubes about the oval in the level of a born pair of handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.TubeSystem
import Canon.Lemmas.Links5.Proofs.Cerf.ClosedTubes
import Canon.Lemmas.Links5.Proofs.Cerf.CoreFamily
import Canon.Lemmas.Links5.Proofs.Cerf.OvalSpace
import Canon.Lemmas.Manifold.RadialSqueeze

/-!
# The tube of a born pair

After the birth of a 1-handle and a 2-handle the new tube runs about an oval.  Tubes about the oval
with the normal coordinate `q₂ + i q₃`, up to a factor, are isotopic to such a tube of a fixed
width.

## Main results

* `Links5.Cerf.isTubeSystem_update`: one of the tubes is replaced.
* `Links5.Cerf.exists_born_tube`: the tube of fixed width.
-/

open Set Filter Function Metric Manifold HandleCalculus HandleCalculus.Cerf Kirby
open Kirby.Straightening
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {m : ℕ}
  {S : Set M} {T : Fin m → ℝ × ℂ → M} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
  {q : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)}

/-- One of the tubes is replaced by another one that misses the rest. -/
theorem isTubeSystem_update (hT : IsTubeSystem univ T) (i₀ : Fin m) {P : ℝ × ℂ → M}
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ P) (hper : ∀ t w, P (t + 2 * π, w) = P (t, w))
    (hd : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) P p))
    (hinj : ∀ s t w w', P (s, w) = P (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * π))
    (hdis : ∀ i, i ≠ i₀ → ∀ p p', T i p ≠ P p') (hTS : ∀ i, i ≠ i₀ → ∀ p, T i p ∈ S)
    (hPS : ∀ p, P p ∈ S) : IsTubeSystem S (update T i₀ P) where
  contMDiff i := by rcases eq_or_ne i i₀ with rfl | hi <;> simp [hT.contMDiff, *]
  periodic i t w := by rcases eq_or_ne i i₀ with rfl | hi <;> simp [hT.periodic, *]
  mfderiv_injective i p := by
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [update_self]
      exact hd p
    · rw [update_of_ne hi]
      exact hT.mfderiv_injective i p
  injective i j s t w w' he := by
    rcases eq_or_ne i i₀ with rfl | hi
    · rcases eq_or_ne j i with rfl | hj
      · rw [update_self] at he
        exact ⟨rfl, hinj s t w w' he⟩
      · rw [update_self, update_of_ne hj] at he
        exact absurd he.symm (hdis j hj _ _)
    · rcases eq_or_ne j i₀ with rfl | hj
      · rw [update_self, update_of_ne hi] at he
        exact absurd he (hdis i hi _ _)
      · rw [update_of_ne hi, update_of_ne hj] at he
        exact hT.injective i j s t w w' he
  mem i p := by rcases eq_or_ne i i₀ with rfl | hi <;> simp [*]

variable [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A smooth map of the cylinder into the target of a chart is smooth in the manifold. -/
theorem contMDiff_chart (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (hq : ContDiff ℝ ∞ q)
    (hm : ∀ p, q p ∈ φ.target) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ fun p => φ.symm (q p) :=
  (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp_contMDiff (contMDiff_cylinder hq) hm

omit [IsManifold (𝓡 4) ∞ M] in
/-- The differential of a map of the cylinder into space. -/
theorem mfderiv_cylinder (q : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℂ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) q p = fderiv ℝ q p := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A map of the cylinder into the target of a chart is immersed if and only if it is in the
manifold. -/
theorem injective_mfderiv_chart_iff (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {p : ℝ × ℂ}
    (hq : DifferentiableAt ℝ q p) (hm : q p ∈ φ.target) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (fun p => φ.symm (q p)) p) ↔
      Injective (fderiv ℝ q p) := by
  have hs := ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
    (φ.open_target.mem_nhds hm)).mdifferentiableAt (by simp)
  have hφd := ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
    (φ.open_source.mem_nhds (φ.map_target hm))).mdifferentiableAt (by simp)
  have hev : φ ∘ φ.symm =ᶠ[𝓝 (q p)] id :=
    eventually_of_mem (φ.open_target.mem_nhds hm) fun y hy => φ.right_inv hy
  have h1 : (mfderiv (𝓡 4) (𝓡 4) φ (φ.symm (q p))).comp (mfderiv (𝓡 4) (𝓡 4) φ.symm (q p)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← mfderiv_comp (q p) hφd hs, hev.mfderiv_eq, mfderiv_id]
    rfl
  have hinj : Injective (mfderiv (𝓡 4) (𝓡 4) φ.symm (q p)) := fun u v e => by
    have hu := DFunLike.congr_fun h1 u
    have hv := DFunLike.congr_fun h1 v
    simp only [ContinuousLinearMap.comp_apply] at hu hv
    exact hu.symm.trans ((congrArg _ e).trans hv)
  have hqm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) q p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hq.mdifferentiableAt
  rw [show (fun p => φ.symm (q p)) = φ.symm ∘ q from rfl, mfderiv_comp p hs hqm, mfderiv_cylinder]
  exact hinj.of_comp_iff _

/-- The solid torus about the oval depends on the angle only up to turns. -/
theorem ovalSpace_congr {x y : ℝ × ℂ} (hx : ‖x.2‖ ^ 2 < 1 / 8)
    (h : Circle.exp x.1 = Circle.exp y.1) (h2 : x.2 = y.2) : ovalSpace x = ovalSpace y := by
  obtain ⟨h3, -, h4, -⟩ := ovalSpace_spec hx
  have key := (eq_ovalSpace (q := ovalSpace x) (by rw [h3, secondCoord_ovalSpace]) (by linarith)
    (by rwa [secondCoord_ovalSpace])).2 y.1 (by
      refine Eq.trans ?_ (congrArg Prod.fst (ovalCoord_ovalSpace hx)).symm
      show _ = Complex.exp (x.1 * Complex.I)
      rw [← Circle.coe_exp, ← Circle.coe_exp, h])
  rw [key, secondCoord_ovalSpace, h2]

/-- Parts of the solid torus about the oval are widened or narrowed to the width `1 / 8`, with the
angles of the core. -/
theorem exists_oval_family {θ : ℝ × ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ}
    (hθper : ∀ t w, θ (t + 2 * π, w) = θ (t, w) + k * (2 * π))
    (hθd : ∀ t, fderiv ℝ θ (t, 0) (1, 0) ≠ 0) {κ : ℂ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ 0 = 0)
    {c : ℝ} (hc : 0 < c) (hκd : HasFDerivAt κ (c • ContinuousLinearMap.id ℝ ℂ) 0)
    (hκs : ∀ w, ‖κ w‖ ^ 2 < 1 / 8) :
    ∃ Q : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℂ => Q x.1 x.2) ∧
      (∀ u p, ‖Q u p‖ < 4 ∧ Q u p 0 < 1 / 2 ∧
        ovalQ (firstCoord (Q u p) + 1) = ‖secondCoord (Q u p)‖ ^ 2) ∧
      (∀ u t w, Q u (t + 2 * π, w) = Q u (t, w)) ∧ (∀ p, Q 0 p = ovalSpace (θ p, κ p.2)) ∧
      (∀ u t, Q u (t, 0) = ovalSpace (θ (t, 0), 0)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective (fderiv ℝ (Q u) (t, 0))) ∧
      (∀ p, Injective (fderiv ℝ (Q 1) p)) ∧
      (∀ s t w w', Q 1 (s, w) = Q 1 (t, w') →
        w = w' ∧ Circle.exp (θ (s, 0)) = Circle.exp (θ (t, 0))) ∧
      ∀ t w, ‖w‖ ≤ 1 → secondCoord (Q 1 (t, w)) = (1 / 8 : ℝ) • w := by
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) zero_le_one (b := 2) (by norm_num)
  have hψd : ∀ w, Injective (fderiv ℝ ψ w) := fun w => injective_fderiv_of_leftInverse
    ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb w)))).differentiableAt
      (by simp)) (hψ.differentiable (by simp) w) (Eventually.of_forall hσψ)
  have hψ0 : HasFDerivAt ψ (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
      exact hψ1 w (mem_closedBall_zero_iff.1 hw))
  let A : ℝ → ℝ × ℂ → ℝ := fun u p =>
    (1 - Real.smoothTransition u) * θ p + Real.smoothTransition u * θ (p.1, 0)
  let B : ℝ → ℂ → ℂ := fun u w =>
    (1 - Real.smoothTransition u) • κ w + Real.smoothTransition u • (1 / 8 : ℝ) • ψ w
  have hχI : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hχs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hB : ∀ u w, ‖B u w‖ ^ 2 < 1 / 8 := fun u w => by
    have hr : ∀ z : ℂ, ‖z‖ ^ 2 < 1 / 8 ↔ z ∈ ball (0 : ℂ) √(1 / 8) := fun z => by
      rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg z)]
    rw [hr]
    refine convex_ball (0 : ℂ) √(1 / 8) ((hr _).1 (hκs w)) ((hr _).1 ?_) (sub_nonneg.2 (hχI u).2)
      (hχI u).1 (sub_add_cancel 1 _)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [hψb w, norm_nonneg (ψ w)]
  have hAB : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => (A x.1 x.2, B x.1 x.2.2) :=
    (((contDiff_const.sub (hχs.comp contDiff_fst)).mul (hθ.comp contDiff_snd)).add
      ((hχs.comp contDiff_fst).mul (hθ.comp (contDiff_snd.fst.prodMk contDiff_const)))).prodMk
        (((contDiff_const.sub (hχs.comp contDiff_fst)).smul (hκ.comp contDiff_snd.snd)).add
          ((hχs.comp contDiff_fst).smul ((hψ.comp contDiff_snd.snd).const_smul (1 / 8 : ℝ))))
  have hB0 : ∀ u, B u 0 = 0 := fun u => by simp [B, hκ0, hψ1 0 (by simp)]
  have hB1 : ∀ w, B 1 w = (1 / 8 : ℝ) • ψ w := fun w => by simp [B]
  have hA1 : ∀ p : ℝ × ℂ, A 1 p = θ (p.1, 0) := fun p => by simp [A]
  -- the differentials
  have hθcore : ∀ p : ℝ × ℂ, HasFDerivAt (fun x : ℝ × ℂ => θ (x.1, 0))
      ((fderiv ℝ θ (p.1, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod 0)) p := fun p =>
    HasFDerivAt.comp p (hθ.differentiable (by simp) (p.1, (0 : ℂ))).hasFDerivAt
      (hasFDerivAt_fst.prodMk (hasFDerivAt_const 0 p))
  have hinj : ∀ u p (D : ℝ × ℂ →L[ℝ] ℝ × ℂ), HasFDerivAt (fun x : ℝ × ℂ => (A u x, B u x.2)) D p →
      Injective D → Injective (fderiv ℝ (fun x => ovalSpace (A u x, B u x.2)) p) :=
    fun u p D hD hDi => by
      have h1 := ((contDiffAt_ovalSpace (x := (A u p, B u p.2)) (hB u p.2)).differentiableAt
        (by simp)).hasFDerivAt.comp p hD
      rw [show (fun x => ovalSpace (A u x, B u x.2)) =
        ovalSpace ∘ fun x : ℝ × ℂ => (A u x, B u x.2) from rfl, h1.fderiv]
      exact (injective_fderiv_ovalSpace (x := (A u p, B u p.2)) (hB u p.2)).comp hDi
  have hline : ∀ t r, fderiv ℝ θ (t, 0) (r, 0) = 0 → r = 0 := fun t r h => by
    have h1 : ((r, (0 : ℂ)) : ℝ × ℂ) = r • ((1 : ℝ), (0 : ℂ)) := by simp
    rw [h1, map_smul, smul_eq_mul, mul_eq_zero] at h
    exact h.resolve_right (hθd t)
  refine ⟨fun u p => ovalSpace (A u p, B u p.2), ?_, fun u p => ?_, fun u t w => ?_, fun p => ?_,
    fun u t => ?_, fun u hu t => ?_, fun p => ?_, fun s t w w' h => ?_, fun t w hw => ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun x =>
      ContDiffAt.comp (g := ovalSpace) (f := fun x : ℝ × ℝ × ℂ => (A x.1 x.2, B x.1 x.2.2)) x
        (contDiffAt_ovalSpace (x := (A x.1 x.2, B x.1 x.2.2)) (hB x.1 x.2.2)) hAB.contDiffAt
  · obtain ⟨h1, h2, h3, -⟩ := ovalSpace_spec (x := (A u p, B u p.2)) (hB u p.2)
    exact ⟨h2, h3, by rw [h1, secondCoord_ovalSpace]⟩
  · refine ovalSpace_congr (hB u w) ?_ rfl
    have h1 : A u (t + 2 * π, w) = A u (t, w) + k * (2 * π) := by
      simp only [A, hθper]
      ring
    show Circle.exp (A u (t + 2 * π, w)) = Circle.exp (A u (t, w))
    rw [h1]
    exact Circle.exp_eq_exp.2 ⟨k, rfl⟩
  · simp [A, B]
  · refine congrArg ovalSpace (Prod.ext ?_ (hB0 u))
    show (1 - Real.smoothTransition u) * θ (t, 0) + Real.smoothTransition u * θ (t, 0) = θ (t, 0)
    ring
  · have hAd : HasFDerivAt (A u) ((1 - Real.smoothTransition u) • fderiv ℝ θ (t, 0) +
        Real.smoothTransition u • (fderiv ℝ θ (t, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod 0))
          (t, 0) :=
      ((hθ.differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.const_mul _).add
        ((hθcore (t, 0)).const_mul _)
    have hBd : HasFDerivAt (B u) ((1 - Real.smoothTransition u) • c • ContinuousLinearMap.id ℝ ℂ +
        Real.smoothTransition u • (1 / 8 : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hκd.fun_const_smul _).fun_add ((hψ0.fun_const_smul (1 / 8 : ℝ)).fun_const_smul _)
    refine hinj u (t, 0) _ (hAd.prodMk (HasFDerivAt.comp (g := B u) (f := Prod.snd) (t, (0 : ℂ)) hBd
      hasFDerivAt_snd)) ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have h2 : ((1 - Real.smoothTransition u) * c + Real.smoothTransition u * (1 / 8)) • v.2 =
        0 := by
      have := congrArg Prod.snd hv
      simpa [add_smul, smul_smul] using this
    have hpos : 0 < (1 - Real.smoothTransition u) * c + Real.smoothTransition u * (1 / 8) := by
      rcases (hχI u).1.eq_or_lt with h | h
      · simp [← h, hc]
      · nlinarith [mul_nonneg (sub_nonneg.2 (hχI u).2) hc.le]
    have h3 : v.2 = 0 := (smul_eq_zero.1 h2).resolve_left hpos.ne'
    have h4 : v = (v.1, 0) := Prod.ext rfl h3
    have h1 := congrArg Prod.fst hv
    rw [h4] at h1 ⊢
    refine Prod.ext (hline t v.1 ?_) rfl
    simp at h1
    linarith
  · have hBd : HasFDerivAt (B 1) ((1 / 8 : ℝ) • fderiv ℝ ψ p.2) p.2 := by
      rw [show B 1 = fun w => (1 / 8 : ℝ) • ψ w from funext hB1]
      exact (hψ.differentiable (by simp) p.2).hasFDerivAt.fun_const_smul _
    have hAd := hθcore p
    rw [← funext hA1] at hAd
    refine hinj 1 p _ (hAd.prodMk (HasFDerivAt.comp (g := B 1) (f := Prod.snd) p hBd
      hasFDerivAt_snd)) ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    refine Prod.ext (hline p.1 v.1 h1) (hψd p.2 ?_)
    simpa using h2
  · obtain ⟨h1, h2⟩ := ovalSpace_eq_imp (x := (A 1 (s, w), B 1 w)) (hB 1 w) h
    simp only [hA1, hB1] at h1 h2
    exact ⟨(hσψ w).symm.trans ((congrArg σ (smul_right_injective ℂ (by norm_num) h2)).trans
      (hσψ w')), h1⟩
  · rw [secondCoord_ovalSpace, hB1, hψ1 w hw]

variable [T2Space M] {h : M → ℝ}

/-- **The new tube can be given a fixed width.**  In a chart the level of `h` has the equation of
the level of a born pair, and the tube `i₀` runs there about the oval with a normal coordinate which
is a function of its own.  Then it is isotopic to a tube about the oval of the width `1 / 8`. -/
theorem exists_born_tube (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hT : IsTubeSystem {x | h x = 0} T) {i₀ : Fin m}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (hball : ball 0 4 ⊆ φ.target)
    (hlev : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 4,
      ovalQ (firstCoord y + 1) = ‖secondCoord y‖ ^ 2 → h (φ.symm y) = 0)
    (hq : ContDiff ℝ ∞ q) (hqφ : ∀ p, q p ∈ φ.target) (hTq : ∀ p, T i₀ p = φ.symm (q p))
    (hqo : ∀ p, ovalQ (firstCoord (q p) + 1) = ‖secondCoord (q p)‖ ^ 2) (hlt : ∀ p, q p 0 < 1)
    {κ : ℂ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ 0 = 0) {c : ℝ} (hc : 0 < c)
    (hκd : HasFDerivAt κ (c • ContinuousLinearMap.id ℝ ℂ) 0) (hκs : ∀ w, ‖κ w‖ ^ 2 < 1 / 8)
    (hqκ : ∀ p, secondCoord (q p) = κ p.2)
    (hdis : ∀ i, i ≠ i₀ → ∀ p, T i p ∉ φ.symm '' ball 0 4) :
    ∃ q' : ℝ × ℂ → EuclideanSpace ℝ (Fin 4), (∀ p, ‖q' p‖ < 4 ∧ q' p 0 < 1 / 2) ∧
      (∀ t w, ‖w‖ ≤ 1 → q' (t, w) 2 = w.re / 8 ∧ q' (t, w) 3 = w.im / 8) ∧
      AreIsotopicTubes {x | h x = 0} T (update T i₀ fun p => φ.symm (q' p)) := by
  have hper : ∀ t w, q (t + 2 * π, w) = q (t, w) := fun t w => φ.symm.injOn (hqφ _) (hqφ _) (by
    rw [← hTq, ← hTq, hT.periodic])
  obtain ⟨θ, k, hθ, hθper, hqθ⟩ := exists_oval_angle hq hper hqo hlt fun p => by
    rw [hqκ]
    exact hκs _
  simp only [hqκ] at hqθ
  -- along the core the angle never stops
  have hθd : ∀ t, fderiv ℝ θ (t, 0) (1, 0) ≠ 0 := fun t h0 => by
    have h1 := hT.mfderiv_injective i₀ (t, 0)
    rw [show T i₀ = fun p => φ.symm (q p) from funext hTq,
      injective_mfderiv_chart_iff hφ (hq.differentiable (by simp) _) (hqφ _)] at h1
    have h2 : HasFDerivAt (fun x : ℝ × ℂ => (θ x, κ x.2)) ((fderiv ℝ θ (t, 0)).prod
        ((fderiv ℝ κ 0).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, 0) :=
      (hθ.differentiable (by simp) _).hasFDerivAt.prodMk
        (HasFDerivAt.comp (t, (0 : ℂ)) (hκ.differentiable (by simp) (0 : ℂ)).hasFDerivAt
          hasFDerivAt_snd)
    have h3 := ((contDiffAt_ovalSpace (x := (θ (t, 0), κ 0)) (hκs 0)).differentiableAt
      (by simp)).hasFDerivAt.comp (t, (0 : ℂ)) h2
    rw [show q = ovalSpace ∘ fun x : ℝ × ℂ => (θ x, κ x.2) from funext hqθ, h3.fderiv] at h1
    have := h1 (a₁ := ((1 : ℝ), (0 : ℂ))) (a₂ := 0) (by simp [h0])
    simp at this
  obtain ⟨Q, hQ, hQs, hQper, hQ0, hQcore, hQd, hQ1d, hQ1i, hQ1s⟩ :=
    exists_oval_family hθ hθper hθd hκ hκ0 hc hκd hκs
  have hQb : ∀ u p, Q u p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 4 := fun u p =>
    mem_ball_zero_iff.2 (hQs u p).1
  have hQt : ∀ u p, Q u p ∈ φ.target := fun u p => hball (hQb u p)
  have hQu : ∀ u, ContDiff ℝ ∞ (Q u) := fun u => hQ.comp (contDiff_const.prodMk contDiff_id)
  have hQlev : ∀ u p, h (φ.symm (Q u p)) = 0 := fun u p => hlev _ (hQb u p) (hQs u p).2.2
  have hcore : ∀ u t, φ.symm (Q u (t, 0)) = T i₀ (t, 0) := fun u t => by
    rw [hTq, hQcore, hqθ, hκ0]
  have h0 : update T i₀ (fun p => φ.symm (Q 0 p)) = T := by
    rw [show (fun p => φ.symm (Q 0 p)) = T i₀ from funext fun p => by rw [hTq, hQ0, hqθ],
      update_eq_self]
  have hcores : ∀ u i t, update T i₀ (fun p => φ.symm (Q u p)) i (t, 0) = T i (t, 0) :=
    fun u i t => by
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [update_self, hcore]
      · rw [update_of_ne hi]
  have h1 : IsTubeSystem {x | h x = 0} (update T i₀ fun p => φ.symm (Q 1 p)) :=
    isTubeSystem_update (hT.mono (subset_univ _)) i₀ (contMDiff_chart hφ (hQu 1) (hQt 1))
      (fun t w => by rw [hQper])
      (fun p => (injective_mfderiv_chart_iff hφ ((hQu 1).differentiable (by simp) p) (hQt 1 p)).2
        (hQ1d p))
      (fun s t w w' e => by
        obtain ⟨hw, he⟩ := hQ1i s t w w' (φ.symm.injOn (hQt 1 _) (hQt 1 _) e)
        refine ⟨hw, (hT.injective i₀ i₀ s t 0 0 ?_).2.2⟩
        rw [← hcore 1, ← hcore 1, hQcore, hQcore]
        exact congrArg φ.symm (ovalSpace_congr (by norm_num) he rfl))
      (fun i hi p p' e => hdis i hi p (e ▸ ⟨_, hQb 1 p', rfl⟩)) (fun i _ p => hT.mem i p)
      (hQlev 1)
  refine ⟨Q 1, fun p => ⟨(hQs 1 p).1, (hQs 1 p).2.1⟩, fun t w hw => ?_, ?_⟩
  · have := hQ1s t w hw
    exact ⟨by simpa [secondCoord, div_eq_inv_mul] using congrArg Complex.re this,
      by simpa [secondCoord, div_eq_inv_mul] using congrArg Complex.im this⟩
  have key := areIsotopicTubes_of_family hh hreg (K := fun u => update T i₀ fun p => φ.symm (Q u p))
    (fun i => ?_) (fun u i t w => ?_) (fun u i p => ?_) (fun u hu i t => ?_)
    (fun u hu i j s t e => ?_) (h0.symm ▸ hT) h1
  · rwa [h0] at key
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [update_self]
      rw [contMDiff_family_iff]
      exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp_contMDiff hQ.contMDiff fun x => hQt _ _
    · simp only [update_of_ne hi]
      exact (hT.contMDiff i).comp contMDiff_snd
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [update_self, hQper]
    · simp only [update_of_ne hi, hT.periodic]
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [update_self, hQlev]
    · simp only [update_of_ne hi]
      exact hT.mem i p
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [update_self]
      exact (injective_mfderiv_chart_iff hφ ((hQu u).differentiable (by simp) _) (hQt u _)).2
        (hQd u hu t)
    · rw [update_of_ne hi]
      exact hT.mfderiv_injective i _
  · rw [hcores, hcores] at e
    exact ⟨(hT.injective i j s t 0 0 e).1, (hT.injective i j s t 0 0 e).2.2⟩

end Links5.Cerf
