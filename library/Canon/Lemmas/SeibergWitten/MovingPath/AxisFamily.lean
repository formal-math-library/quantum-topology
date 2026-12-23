/-
Coordinates along families of holomorphic curves in a complex plane.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Boxes
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.Disc
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.CurveCrossings

/-!
# Families of holomorphic curves in a complex plane

Let `f` be a complex function on `ℂ × ℂ` and `J` an almost complex structure, which depend on a
parameter. If the tangent spaces of the zeros of `f` are complex lines, then the zeros are
holomorphic curves, and there are coordinates along them that depend smoothly on the parameter.

## Main results

* `SeibergWitten.MovingPath.exists_surfaceFamily`: the zeros as a family of surfaces.
* `SeibergWitten.MovingPath.exists_axisFamily`: the coordinates.
-/

open Complex EmbeddedContact Function Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.MovingPath

/-- The inverse function theorem for maps with an injective differential. -/
private theorem exists_diffeomorph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {P : X → X} {O : Set X} (hO : IsOpen O) {x₀ : X} (h0 : x₀ ∈ O)
    (hP : ContDiffOn ℝ ∞ P O) (hi : Injective (fderiv ℝ P x₀)) :
    ∃ Γ : OpenPartialHomeomorph X X, x₀ ∈ Γ.source ∧ Γ.source ⊆ O ∧ ⇑Γ = P ∧
      ContDiffOn ℝ ∞ Γ.symm Γ.target ∧ ∀ x ∈ Γ.source, Injective (fderiv ℝ P x) := by
  have := FiniteDimensional.complete ℝ X
  have hd {x : X} (hx : x ∈ O) : HasFDerivAt P (fderiv ℝ P x) x :=
    ((hP.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Γ, h0Γ, hΓO, hΓ, -, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hO h0 hP
    (A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ P x₀ : X →ₗ[ℝ] X) hi).toContinuousLinearEquiv)
    (hd h0)
  have hΓ' : ⇑Γ = P := funext hΓ
  refine ⟨Γ, h0Γ, hΓO, hΓ', hΓs, fun x hx => ?_⟩
  have h1 := ((hΓs.contDiffAt (Γ.open_target.mem_nhds (Γ.map_source hx))).differentiableAt
    (by simp)).hasFDerivAt
  rw [hΓ'] at h1
  have h2 := (h1.comp x (hd (hΓO hx))).congr_of_eventuallyEq (f₁ := id) (by
    filter_upwards [Γ.open_source.mem_nhds hx] with y hy
    have h3 := Γ.left_inv hy
    rw [hΓ'] at h3
    exact h3.symm)
  have h3 := DFunLike.congr_fun (h2.unique (hasFDerivAt_id _))
  exact fun y z hyz => (h3 y).symm.trans ((congrArg (fderiv ℝ Γ.symm _) hyz).trans (h3 z))

variable {f : ℝ × ℂ × ℂ → ℂ} {O : Set (ℝ × ℂ × ℂ)} (hO : IsOpen O) (h0 : 0 ∈ O)
  (hf : ContDiffOn ℝ ∞ f O) (hf0 : f 0 = 0)

include hO h0 hf hf0

/-- **The zeros** of a function that depends on a parameter are a family of surfaces. -/
theorem exists_surfaceFamily {π : ℂ × ℂ →L[ℝ] ℂ}
    (hπ : ∀ v, fderiv ℝ f 0 (0, v) = 0 → π v = 0 → v = 0) :
    ∃ (W : Set (ℝ × ℂ)) (S : ℝ × ℂ → ℂ × ℂ), IsOpen W ∧ 0 ∈ W ∧ ContDiffOn ℝ ∞ S W ∧ S 0 = 0 ∧
      ∀ q ∈ W, (q.1, S q) ∈ O ∧ f (q.1, S q) = 0 ∧ (∀ v, π (fderiv ℝ S q (0, v)) = v) ∧
        (∀ v, fderiv ℝ f (q.1, S q) (0, fderiv ℝ S q (0, v)) = 0) ∧
        ∀ v, fderiv ℝ f (q.1, S q) (0, v) = 0 → fderiv ℝ S q (0, π v) = v := by
  let P (x : ℝ × ℂ × ℂ) : ℝ × ℂ × ℂ := (x.1, π x.2, f x)
  have hfd {x : ℝ × ℂ × ℂ} (hx : x ∈ O) : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hP {x : ℝ × ℂ × ℂ} (hx : x ∈ O) (v : ℝ × ℂ × ℂ) :
      fderiv ℝ P x v = (v.1, π v.2, fderiv ℝ f x v) :=
    DFunLike.congr_fun (hasFDerivAt_fst.prodMk
      ((π.hasFDerivAt.comp x hasFDerivAt_snd).prodMk (hfd hx))).fderiv v
  obtain ⟨Γ, h0Γ, hΓO, hΓ, hΓs, hΓi⟩ := exists_diffeomorph (P := P) hO h0
    (contDiff_fst.contDiffOn.prodMk ((π.contDiff.comp contDiff_snd).contDiffOn.prodMk hf)) (by
      refine (injective_iff_map_eq_zero _).2 fun ⟨a, v⟩ h => ?_
      rw [hP h0] at h
      obtain rfl : a = 0 := congrArg Prod.fst h
      rw [hπ v (congrArg (fun x : ℝ × ℂ × ℂ => x.2.2) h)
        (congrArg (fun x : ℝ × ℂ × ℂ => x.2.1) h), Prod.mk_zero_zero])
  have hP0 : P 0 = 0 := Prod.ext rfl (Prod.ext (map_zero π) hf0)
  let c (q : ℝ × ℂ) : ℝ × ℂ × ℂ := (q.1, q.2, 0)
  have hc : ContDiff ℝ ∞ c := by fun_prop
  have hW : IsOpen (c ⁻¹' Γ.target) := Γ.open_target.preimage hc.continuous
  have hS : ContDiffOn ℝ ∞ (fun q => (Γ.symm (c q)).2) (c ⁻¹' Γ.target) :=
    contDiff_snd.comp_contDiffOn (hΓs.comp hc.contDiffOn fun q hq => hq)
  have hq {q : ℝ × ℂ} (hq : c q ∈ Γ.target) : Γ.symm (c q) = (q.1, (Γ.symm (c q)).2) ∧
      π (Γ.symm (c q)).2 = q.2 ∧ f (Γ.symm (c q)) = 0 := by
    have h1 := Γ.right_inv hq
    rw [hΓ] at h1
    have h2 : (Γ.symm (c q)).1 = q.1 := congrArg Prod.fst h1
    exact ⟨Prod.ext h2 rfl, congrArg (fun x : ℝ × ℂ × ℂ => x.2.1) h1,
      congrArg (fun x : ℝ × ℂ × ℂ => x.2.2) h1⟩
  have h00 := Γ.left_inv h0Γ
  have h0t := Γ.map_source h0Γ
  rw [hΓ, hP0] at h00 h0t
  refine ⟨c ⁻¹' Γ.target, fun q => (Γ.symm (c q)).2, hW, h0t, hS, congrArg Prod.snd h00,
    fun q hqW => ?_⟩
  have hqΓ := Γ.map_target hqW
  have hq0 := (hq hqW).2.2
  rw [(hq hqW).1] at hqΓ hq0
  have hd := ((hS.contDiffAt (hW.mem_nhds hqW)).differentiableAt (by simp)).hasFDerivAt
  have h1 (v : ℂ) : π (fderiv ℝ (fun q => (Γ.symm (c q)).2) q (0, v)) = v :=
    DFunLike.congr_fun (((π.hasFDerivAt.comp q hd).congr_of_eventuallyEq (f₁ := Prod.snd) (by
      filter_upwards [hW.mem_nhds hqW] with q' hq' using (hq hq').2.1.symm)).unique
        hasFDerivAt_snd) (0, v)
  have h2 (v : ℂ) : fderiv ℝ f (q.1, (Γ.symm (c q)).2)
      (0, fderiv ℝ (fun q => (Γ.symm (c q)).2) q (0, v)) = 0 := by
    have h3 := ((hfd (hΓO hqΓ)).comp q (hasFDerivAt_fst.prodMk hd)).congr_of_eventuallyEq
      (f₁ := fun _ => 0) (by
        filter_upwards [hW.mem_nhds hqW] with q' hq'
        have h3 := (hq hq').2.2
        rw [(hq hq').1] at h3
        exact h3.symm)
    exact DFunLike.congr_fun (h3.unique (hasFDerivAt_const 0 q)) (0, v)
  refine ⟨hΓO hqΓ, hq0, h1, h2, fun v hv => congrArg Prod.snd (hΓi _ hqΓ
    (a₁ := (0, fderiv ℝ (fun q => (Γ.symm (c q)).2) q (0, π v))) (a₂ := (0, v)) ?_)⟩
  rw [hP (hΓO hqΓ), hP (hΓO hqΓ), h1, h2, hv]

/-- **Coordinates along a family of holomorphic curves**, the zeros of the function `f`. -/
theorem exists_axisFamily {J : ℝ × ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hJ : ContDiffOn ℝ ∞ J O)
    (hJ2 : ∀ q ∈ O, ∀ v, J q (J q v) = -v)
    (hfJ : ∀ q ∈ O, f q = 0 → ∀ v, fderiv ℝ f q (0, v) = 0 → fderiv ℝ f q (0, J q v) = 0)
    {v₀ : ℂ × ℂ} (hv₀ : fderiv ℝ f 0 (0, v₀) ≠ 0) :
    ∃ (W : Set (ℝ × ℂ × ℂ)) (G : ℝ × ℂ × ℂ → ℂ × ℂ), IsOpen W ∧ 0 ∈ W ∧ ContDiffOn ℝ ∞ G W ∧
      G 0 = 0 ∧ InjOn (fun x => (x.1, G x)) W ∧ ∀ x ∈ W, (x.1, G x) ∈ O ∧
        (f (x.1, G x) = 0 ↔ x.2.2 = 0) ∧ Injective (fun v => fderiv ℝ G x (0, v)) ∧
          (x.2.2 = 0 → ∀ v, fderiv ℝ G x (0, I • v) = J (x.1, G x) (fderiv ℝ G x (0, v))) := by
  -- the complex plane as a product with the tangent space of the curve
  obtain ⟨N, π, hN, hπ, hπJ⟩ : ∃ (N : ℂ × ℂ) (π : ℂ × ℂ →L[ℝ] ℂ),
      (∀ z, fderiv ℝ f 0 (0, complexSpan (J 0) N z) = 0 → z = 0) ∧
        (∀ v, fderiv ℝ f 0 (0, v) = 0 → π v = 0 → v = 0) ∧ ∀ v, π (J 0 v) = I * π v := by
    let A : ℂ × ℂ →L[ℝ] ℂ := (fderiv ℝ f 0).comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ))
    have hA (v : ℂ × ℂ) (hv : A v = 0) : A (J 0 v) = 0 := hfJ 0 h0 hf0 v hv
    obtain ⟨k, hk, hk0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := A.toLinearMap) (by simp [Module.finrank_prod]))
    obtain ⟨N, L, hL⟩ := exists_equiv_coprod (J := J 0) (D := complexSpan (J 0) k)
      (by simp [Module.finrank_prod]) (hJ2 0 h0)
      (fun h => hk0 (by simpa [complexSpan_apply] using DFunLike.congr_fun h 1))
      (complexSpan_I_mul (hJ2 0 h0) k)
    have hL' (x : ℂ × ℂ) : L x = complexSpan (J 0) k x.1 + complexSpan (J 0) N x.2 :=
      DFunLike.congr_fun hL x
    have h1 (z : ℂ) (hz : A (complexSpan (J 0) N z) = 0) : z = 0 := by
      by_contra hz0
      have h2 := hA _ hz
      simp only [complexSpan_apply, map_add, map_smul, hJ2 0 h0, smul_neg, map_neg,
        real_smul] at hz h2
      have h3 : (normSq z : ℂ) * A N = 0 := by
        rw [normSq_apply]
        push_cast
        linear_combination (z.re : ℂ) * hz - (z.im : ℂ) * h2
      have h4 : A N = 0 := (mul_eq_zero.1 h3).resolve_left
        (ofReal_ne_zero.2 fun h => hz0 (normSq_eq_zero.1 h))
      refine hv₀ ?_
      change A v₀ = 0
      rw [← L.apply_symm_apply v₀, hL', map_add]
      simp only [complexSpan_apply, map_add, map_smul, h4, hA N h4, show A k = 0 from hk,
        hA k hk, smul_zero, add_zero]
    refine ⟨N, (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (L.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ), h1,
      fun v hv hv1 => ?_, fun v => ?_⟩
    · have h2 : v = complexSpan (J 0) N (L.symm v).2 := by
        have h2 : (L.symm v).1 = 0 := hv1
        nth_rewrite 1 [← L.apply_symm_apply v]
        rw [hL', h2, map_zero, zero_add]
      have h3 : (L.symm v).2 = 0 := h1 _ (by rw [← h2]; exact hv)
      rw [h2, h3, map_zero]
    · have h2 : L.symm (J 0 v) = I • L.symm v := by
        rw [L.symm_apply_eq, hL', Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
          complexSpan_I_mul (hJ2 0 h0), complexSpan_I_mul (hJ2 0 h0), ← map_add, ← hL',
          L.apply_symm_apply]
      exact congrArg Prod.fst h2
  obtain ⟨W₁, S, hW₁, h0W₁, hS, hS0, h⟩ := exists_surfaceFamily hO h0 hf hf0 hπ
  -- the complex structure of the surfaces
  let j (q : ℝ × ℂ) : ℂ →L[ℝ] ℂ :=
    π ∘L J (q.1, S q) ∘L fderiv ℝ S q ∘L ContinuousLinearMap.inr ℝ ℝ ℂ
  have hj {q : ℝ × ℂ} (hq : q ∈ W₁) (v : ℂ) :
      fderiv ℝ S q (0, j q v) = J (q.1, S q) (fderiv ℝ S q (0, v)) :=
    (h q hq).2.2.2.2 _ (hfJ _ (h q hq).1 (h q hq).2.1 _ ((h q hq).2.2.2.1 v))
  have hjs : ContDiffOn ℝ ∞ j W₁ := contDiffOn_const.clm_comp
    ((hJ.comp (contDiff_fst.contDiffOn.prodMk hS) fun q hq => (h q hq).1).clm_comp
      ((hS.fderiv_of_isOpen hW₁ (m := ∞) (by simp)).clm_comp contDiffOn_const))
  have hj0 : j 0 1 = I := by
    change π (J (0, S 0) (fderiv ℝ S 0 (0, 1))) = I
    rw [hS0]
    exact (hπJ _).trans (by rw [(h 0 h0W₁).2.2.1, mul_one])
  obtain ⟨W₂, b, hW₂, h0W₂, hb, hb0, hb'⟩ := FloerAnalysis.Beltrami.exists_holomorphic_discs
    (O := W₁ ∩ j ⁻¹' {L | 0 < (L 1).im}) (p₀ := 0) (hjs.continuousOn.isOpen_inter_preimage hW₁
      (isOpen_lt continuous_const (by fun_prop))) (hjs.mono inter_subset_left)
    (fun q hq v => by
      change π (J (q.1, S q) (fderiv ℝ S q (0, j q v))) = -v
      rw [hj hq.1, hJ2 _ (h q hq.1).1, map_neg, (h q hq.1).2.2.1]) (fun q hq => hq.2)
    ⟨h0W₁, by simp [hj0]⟩
  change (0 : ℝ × ℂ) ∈ W₂ at h0W₂
  change b 0 = 0 at hb0
  -- holomorphic discs
  let F (q : ℝ × ℂ) : ℂ × ℂ := S (q.1, b q)
  have hF : ContDiffOn ℝ ∞ F W₂ := hS.comp (contDiff_fst.contDiffOn.prodMk hb)
    fun q hq => (hb' q hq).1.1
  have hFd {q : ℝ × ℂ} (hq : q ∈ W₂) (v : ℂ) :
      fderiv ℝ F q (0, v) = fderiv ℝ S (q.1, b q) (0, fderiv ℝ b q (0, v)) :=
    DFunLike.congr_fun ((((hS.contDiffAt (hW₁.mem_nhds (hb' q hq).1.1)).differentiableAt
      (by simp)).hasFDerivAt.comp q (hasFDerivAt_fst.prodMk ((hb.contDiffAt
        (hW₂.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt)).fderiv) (0, v)
  have hFJ {q : ℝ × ℂ} (hq : q ∈ W₂) (v : ℂ) :
      fderiv ℝ F q (0, I * v) = J (q.1, F q) (fderiv ℝ F q (0, v)) := by
    rw [hFd hq, hFd hq, (hb' q hq).2.2, hj (hb' q hq).1.1]
  -- the coordinates
  let r (x : ℝ × ℂ × ℂ) : ℝ × ℂ := (x.1, x.2.1)
  have hr : ContDiff ℝ ∞ r := by fun_prop
  have hV : IsOpen (r ⁻¹' W₂) := hW₂.preimage hr.continuous
  have hFr : ContDiffOn ℝ ∞ (fun x => F (r x)) (r ⁻¹' W₂) := hF.comp hr.contDiffOn fun x hx => hx
  let j' (x : ℝ × ℂ × ℂ) : ℂ × ℂ := J (x.1, F (r x)) N
  have hj' : ContDiffOn ℝ ∞ j' (r ⁻¹' W₂) := (hJ.comp (contDiff_fst.contDiffOn.prodMk hFr)
    fun x hx => (h _ (hb' _ hx).1.1).1).clm_apply contDiffOn_const
  let G (x : ℝ × ℂ × ℂ) : ℂ × ℂ := F (r x) + (x.2.2.re • N + x.2.2.im • j' x)
  have hre : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => x.2.2.re := reCLM.contDiff.comp (by fun_prop)
  have him : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => x.2.2.im := imCLM.contDiff.comp (by fun_prop)
  have hG : ContDiffOn ℝ ∞ G (r ⁻¹' W₂) :=
    hFr.add ((hre.contDiffOn.smul contDiffOn_const).add (him.contDiffOn.smul hj'))
  have hG0 {x : ℝ × ℂ × ℂ} (hx : x.2.2 = 0) : G x = F (r x) := by simp [G, hx]
  have hGd {x : ℝ × ℂ × ℂ} (hx : r x ∈ W₂) (hx0 : x.2.2 = 0) (v : ℂ × ℂ) :
      fderiv ℝ G x (0, v) = fderiv ℝ F (r x) (0, v.1) + complexSpan (J (x.1, G x)) N v.2 := by
    let p₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))
    let p₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))
    have h1 := (((hF.contDiffAt (hW₂.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_fst.prodMk p₁.hasFDerivAt)).add
        (((reCLM.comp p₂).hasFDerivAt.smul_const N).add ((imCLM.comp p₂).hasFDerivAt.smul
          ((hj'.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt))
    rw [hG0 hx0]
    refine (DFunLike.congr_fun h1.fderiv (0, v)).trans ?_
    simp [complexSpan_apply, hx0, j', p₁, p₂]
  have hb00 : ((0 : ℝ × ℂ).1, b 0) = 0 := by rw [hb0, Prod.fst_zero, Prod.mk_zero_zero]
  have hG00 : G 0 = 0 := (hG0 rfl).trans ((congrArg S hb00).trans hS0)
  have hGJ {x : ℝ × ℂ × ℂ} (hx : r x ∈ W₂) (hx0 : x.2.2 = 0) (v : ℂ × ℂ) :
      fderiv ℝ G x (0, I • v) = J (x.1, G x) (fderiv ℝ G x (0, v)) := by
    rw [hGd hx hx0, hGd hx hx0, map_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
      hFJ hx, hG0 hx0, complexSpan_I_mul (hJ2 _ (h _ (hb' _ hx).1.1).1)]
  have hF0 (v : ℂ) : fderiv ℝ F 0 (0, v) = fderiv ℝ S 0 (0, fderiv ℝ b 0 (0, v)) := by
    rw [hFd h0W₂, hb00]
  have hGd0 (v : ℂ × ℂ) : fderiv ℝ G 0 (0, v) =
      fderiv ℝ F 0 (0, v.1) + complexSpan (J 0) N v.2 := by
    have h1 := hGd (x := 0) h0W₂ rfl v
    rwa [hG00] at h1
  have hf' (v : ℂ × ℂ) : fderiv ℝ f 0 (0, fderiv ℝ G 0 (0, v)) =
      fderiv ℝ f 0 (0, complexSpan (J 0) N v.2) := by
    have h1 := (h 0 h0W₁).2.2.2.1 (fderiv ℝ b 0 (0, v.1))
    rw [hS0, ← hF0] at h1
    rw [hGd0, ← zero_add (0 : ℝ), ← Prod.mk_add_mk, map_add, zero_add]
    exact (congrArg (· + _) h1).trans (zero_add _)
  have hi0 (v : ℂ × ℂ) (hv : fderiv ℝ G 0 (0, v) = 0) : v = 0 := by
    have h1 : v.2 = 0 := hN _ ((hf' v).symm.trans (by rw [hv, Prod.mk_zero_zero, map_zero]))
    rw [hGd0, h1, map_zero, add_zero, hF0] at hv
    have h2 := (h 0 h0W₁).2.2.1 (fderiv ℝ b 0 (0, v.1))
    rw [hv, map_zero] at h2
    exact Prod.ext ((hb' 0 h0W₂).2.1 (h2.symm.trans (map_zero (fderiv ℝ b 0)).symm)) h1
  -- injectivity near the centre
  let c (x : ℝ × ℂ × ℂ) : ℝ × ℂ × ℂ := (x.1, G x)
  have hc : ContDiffOn ℝ ∞ c (r ⁻¹' W₂) := contDiff_fst.contDiffOn.prodMk hG
  have hO₂ : IsOpen (r ⁻¹' W₂ ∩ c ⁻¹' O) := hc.continuousOn.isOpen_inter_preimage hV hO
  have h0O₂ : 0 ∈ r ⁻¹' W₂ ∩ c ⁻¹' O := ⟨h0W₂, by
    change (0, G 0) ∈ O
    rwa [hG00]⟩
  have hcd {x : ℝ × ℂ × ℂ} (hx : r x ∈ W₂) (v : ℝ × ℂ × ℂ) :
      fderiv ℝ c x v = (v.1, fderiv ℝ G x v) :=
    DFunLike.congr_fun (hasFDerivAt_fst.prodMk ((hG.contDiffAt (hV.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt).fderiv v
  obtain ⟨Γ₁, h0Γ₁, hΓ₁O, hΓ₁, -, hΓ₁i⟩ := exists_diffeomorph hO₂ h0O₂ (hc.mono inter_subset_left)
    ((injective_iff_map_eq_zero _).2 fun ⟨a, v⟩ hv => by
      rw [hcd h0W₂] at hv
      obtain rfl : a = 0 := congrArg Prod.fst hv
      rw [hi0 v (congrArg Prod.snd hv), Prod.mk_zero_zero])
  have hφ : ContDiffOn ℝ ∞ (fun x => f (c x)) (r ⁻¹' W₂ ∩ c ⁻¹' O) :=
    hf.comp (hc.mono inter_subset_left) fun x hx => hx.2
  obtain ⟨Γ₂, h0Γ₂, -, hΓ₂, -⟩ := exists_diffeomorph (P := fun x => (x.1, x.2.1, f (c x))) hO₂ h0O₂
    (contDiff_fst.contDiffOn.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hφ))
    ((injective_iff_map_eq_zero _).2 fun ⟨a, v, w⟩ hv => by
      have hc0 : c 0 = 0 := Prod.ext rfl hG00
      have h1 := (hasFDerivAt_fst.prodMk (((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))).hasFDerivAt.prodMk (((hf.contDiffAt (hO.mem_nhds
          (x := c 0) (by rwa [hc0]))).differentiableAt (by simp)).hasFDerivAt.comp (0 : ℝ × ℂ × ℂ)
            ((hc.contDiffAt (hV.mem_nhds h0W₂)).differentiableAt (by simp)).hasFDerivAt))).fderiv
      replace hv := (DFunLike.congr_fun h1 (a, v, w)).symm.trans hv
      obtain rfl : a = 0 := congrArg Prod.fst hv
      obtain rfl : v = 0 := congrArg (fun x : ℝ × ℂ × ℂ => x.2.1) hv
      have h2 : fderiv ℝ f (c 0) (fderiv ℝ c 0 (0, 0, w)) = 0 :=
        congrArg (fun x : ℝ × ℂ × ℂ => x.2.2) hv
      rw [hc0, hcd h0W₂, hf'] at h2
      rw [hN w h2, Prod.mk_zero_zero, Prod.mk_zero_zero])
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Γ₁.open_source.mem_nhds h0Γ₁)
    (Γ₂.open_source.mem_nhds h0Γ₂))
  refine ⟨Metric.ball 0 ρ, G, Metric.isOpen_ball, Metric.mem_ball_self hρ,
    hG.mono fun x hx => (hΓ₁O (hρW hx).1).1, hG00, ?_, fun x hx => ?_⟩
  · have h1 := Γ₁.injOn
    rw [hΓ₁] at h1
    exact h1.mono fun x hx => (hρW hx).1
  have hx1 := hΓ₁O (hρW hx).1
  have hf0 {x : ℝ × ℂ × ℂ} (hx : r x ∈ W₂) (hx0 : x.2.2 = 0) : f (x.1, G x) = 0 := by
    rw [hG0 hx0]
    exact (h _ (hb' _ hx).1.1).2.1
  refine ⟨hx1.2, ⟨fun h1 => ?_, hf0 hx1.1⟩, fun v w hvw => ?_, hGJ hx1.1⟩
  · have h2 : (x.1, x.2.1, 0) ∈ Metric.ball (0 : ℝ × ℂ × ℂ) ρ := by
      rw [mem_ball_zero_iff] at hx ⊢
      refine lt_of_le_of_lt ?_ hx
      simp only [Prod.norm_def, norm_zero]
      gcongr
      exact norm_nonneg _
    have h3 := Γ₂.injOn
    rw [hΓ₂] at h3
    refine congrArg (fun x : ℝ × ℂ × ℂ => x.2.2) (h3 (hρW hx).2 (hρW h2).2 ?_)
    exact Prod.ext rfl (Prod.ext rfl (h1.trans (hf0 (x := (x.1, x.2.1, 0)) hx1.1 rfl).symm))
  · refine congrArg Prod.snd (hΓ₁i x (hρW hx).1 (a₁ := (0, v)) (a₂ := (0, w)) ?_)
    rw [hcd hx1.1, hcd hx1.1]
    exact Prod.ext rfl hvw

end SeibergWitten.MovingPath
