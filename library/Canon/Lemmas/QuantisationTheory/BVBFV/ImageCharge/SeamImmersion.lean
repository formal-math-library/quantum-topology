/-
An immersion of a glued manifold with a normal coordinate at the seam.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamFrame
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Image
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An immersion with a normal coordinate at a seam

A glued manifold has an immersion into a Euclidean space which near the seam is `es + t ν` for a
fixed unit vector `ν`, a horizontal part `es` orthogonal to it and a height `t` that the reflection
at the seam sends to `-t`.  With a radial bump it is the data of an angular form whose image
charges at the seam are pull-backs by the reflection.

## Main results

* `QuantisationTheory.BVBFV.exists_radialBump`: a radial bump of integral one.
* `QuantisationTheory.BVBFV.exists_seamImmersion`: the immersion.
-/

open Set Filter Function Module MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- There is a smooth radial function of total integral one on a Euclidean space, supported in a
ball. -/
theorem exists_radialBump (N : ℕ) :
    ∃ (g : EuclideanSpace ℝ (Fin N) → ℝ) (ε : ℝ), ContDiff ℝ ∞ g ∧
      (∀ x, g x ≠ 0 → ‖x‖ ≤ ε) ∧ ∫ x, g x = 1 ∧ ∀ x y, ‖x‖ = ‖y‖ → g x = g y := by
  set g₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.smoothTransition (2 - ‖x‖ ^ 2)
  have hg : ContDiff ℝ ∞ g₀ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  have hsupp : ∀ x, g₀ x ≠ 0 → ‖x‖ ≤ 2 := fun x hx => by
    by_contra h
    exact hx (Real.smoothTransition.zero_of_nonpos (by nlinarith [not_le.1 h]))
  have hc : HasCompactSupport g₀ :=
    HasCompactSupport.intro (isCompact_closedBall 0 2) fun x hx => by
      by_contra h
      exact hx (mem_closedBall_zero_iff.2 (hsupp x h))
  have hpos : 0 < ∫ x, g₀ x :=
    hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) hc
      (fun x => Real.smoothTransition.nonneg _)
      (by simp [g₀, Real.smoothTransition.one_of_one_le])
  refine ⟨fun x => (∫ y, g₀ y)⁻¹ * g₀ x, 2, contDiff_const.mul hg,
    fun x hx => hsupp x (right_ne_zero_of_mul hx), ?_, fun x y hxy => by simp only [g₀, hxy]⟩
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}

/-- **The immersion with a normal coordinate at the seam.** -/
theorem exists_seamImmersion (G : BoundaryGluing P₁ P₂ P) :
    ∃ (N : ℕ) (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N) (es : P.M → EuclideanSpace ℝ (Fin N))
      (t : P.M → ℝ) (ν : EuclideanSpace ℝ (Fin N)) (r : P.M → P.M) (W : Set P.M),
      A.orientation = P.orientation ∧ (∀ x, A.s x = 0) ∧
      (∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b) ∧
      SeamRegularisation.IsSeamFrame A es t ν W ∧ range G.seam ⊆ W ∧
      (∀ x ∈ W, A.e x = es x + t x • ν) ∧
      (ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r W ∧
        ∀ x ∈ W, r x ∈ W ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x) ∧
      (∀ x ∈ W, (t x = 0 ↔ x ∈ range G.seam) ∧ (t x = 0 → r x = x)) ∧
      (Nonempty G.S → ∃ p : P.M → G.S, ContMDiffOn (𝓡∂ (n + 1)) (𝓡 n) ∞ p W ∧
        (∀ s, p (G.seam s) = s) ∧ ∀ x ∈ W, es x = es (G.seam (p x))) ∧
      (∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
        (EuclideanSpace.single 0 1)) ∧
      ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
        (EuclideanSpace.single 0 1) < 0 := by
  set I := 𝓡∂ (n + 1)
  obtain ⟨m, es₀, t, r, U, ⟨hUo, hsU, hUi⟩, hes₀, hts, ⟨hrs, hr⟩, ⟨hinj, hUd⟩, ht0,
      hretr, hp, hm⟩ :=
    exists_seamFrame G.isCutAlong
  obtain ⟨-, ⟨hseam, -, -, -⟩, -⟩ := G.isCutAlong
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞))
    hUo.isClosed_compl (isCompact_range hseam.continuous).isClosed
    (disjoint_compl_left_iff_subset.2 hsU)
  obtain ⟨N', ι, hι, -, hdι⟩ := exists_embedding_euclidean_of_compact (I := I) (M := P.M)
  let F := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin N') × ℝ
  let Φ : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) := toEuclidean
  set N := finrank ℝ F + 1
  let L : EuclideanSpace ℝ (Fin (finrank ℝ F)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun b => WithLp.toLp 2 (Fin.cons 0 b.ofLp)
        map_add' := fun a b => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_smul' := fun c b => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  set ν : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single 0 1 with hν
  have hνL : ∀ b, ⟪ν, L b⟫ = 0 := fun b => by
    rw [hν, EuclideanSpace.inner_single_left]
    simp [L]
  have hνν : ‖ν‖ = 1 := by rw [hν, PiLp.norm_single, norm_one]
  have hL : Injective L := fun a b hab => by
    ext j
    simpa [L] using congrArg (fun x : EuclideanSpace ℝ (Fin N) => x j.succ) hab
  let J : F →L[ℝ] EuclideanSpace ℝ (Fin N) := L ∘L (Φ : F →L[ℝ] _)
  let q : P.M → F := fun x => (es₀ x, (1 - χ x) • ι x, 1 - χ x)
  have hχs : ContMDiff I 𝓘(ℝ) ∞ fun x => 1 - χ x := contMDiff_const.sub χ.contMDiff
  have hq : ContMDiff I 𝓘(ℝ, F) ∞ q :=
    hes₀.prodMk_space ((hχs.smul hι).prodMk_space hχs)
  have he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ fun x => J (q x) + t x • ν :=
    (J.contMDiff.comp hq).add (hts.smul contMDiff_const)
  have hde : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      mvfderiv I (fun x => J (q x) + t x • ν) x v =
      J (mvfderiv I q x v) + mvfderiv I t x v • ν := fun x v => by
    have h1 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (fun x => J (q x)) x :=
      (J.contMDiff.comp hq).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (fun x => t x • ν) x :=
      (hts.smul contMDiff_const).mdifferentiableAt (by simp)
    refine (DFunLike.congr_fun (mvfderiv_add (I := I) h1 h2) v).trans ?_
    refine congrArg₂ (fun a b : EuclideanSpace ℝ (Fin N) => a + b) ?_ ?_
    · refine (DFunLike.congr_fun (mfderiv_comp x (J.contMDiff.mdifferentiableAt (n := ∞) (by simp))
        (hq.mdifferentiableAt (by simp))) v).trans ?_
      rw [mfderiv_eq_fderiv, J.fderiv]
      rfl
    · refine (DFunLike.congr_fun (mvfderiv_smul (hts.mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := ν))) v).trans ?_
      rw [mvfderiv_const]
      simp
      rfl
  have hdq : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))), mvfderiv I q x v = (mvfderiv I es₀ x v,
      mvfderiv I (fun x => (1 - χ x) • ι x) x v, mvfderiv I (fun x => 1 - χ x) x v) := fun x v => by
    have h2 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N') × ℝ)
        (fun x => ((1 - χ x) • ι x, 1 - χ x)) x :=
      ((hχs.smul hι).prodMk_space hχs).mdifferentiableAt (by simp)
    refine (DFunLike.congr_fun (hasMFDerivAt_prodMk_space (hes₀.mdifferentiableAt (by simp))
      h2).mfderiv v).trans ?_
    refine Prod.ext rfl ?_
    exact DFunLike.congr_fun (hasMFDerivAt_prodMk_space
      ((hχs.smul hι).mdifferentiableAt (by simp)) (hχs.mdifferentiableAt (by simp))).mfderiv v
  have hinjd : ∀ x, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (fun x => J (q x) + t x • ν) x) := fun x => by
    refine (injective_iff_map_eq_zero (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin N) from mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (fun x => J (q x) + t x • ν) x)).2 fun v hv => ?_
    have h1 : J (mvfderiv I q x v) + mvfderiv I t x v • ν = 0 := (hde x v).symm.trans hv
    have h2 : mvfderiv I t x v = 0 := by
      have h3 := congrArg (fun w => ⟪ν, w⟫) h1
      simpa only [J, ContinuousLinearMap.coe_comp, comp_apply, inner_add_right, hνL,
        inner_smul_right, real_inner_self_eq_norm_sq, hνν, one_pow, mul_one, zero_add,
        inner_zero_right] using h3
    rw [h2, zero_smul, add_zero] at h1
    have h4 : mvfderiv I q x v = 0 :=
      Φ.injective ((hL (h1.trans (map_zero L).symm)).trans (map_zero Φ).symm)
    rw [hdq] at h4
    obtain ⟨h5, h6⟩ := Prod.mk_eq_zero.1 h4
    obtain ⟨h6, h7⟩ := Prod.mk_eq_zero.1 h6
    by_cases hx : χ x = 1
    · have hxU : x ∈ U := by
        by_contra hxU
        have : χ x = 0 := (hχ0.filter_mono (nhds_le_nhdsSet hxU)).self_of_nhds
        exact one_ne_zero (hx.symm.trans this)
      refine (hUd x hxU).1 (Eq.trans ?_ (map_zero _).symm)
      refine (DFunLike.congr_fun (hasMFDerivAt_prodMk_space (hes₀.mdifferentiableAt (by simp))
        (hts.mdifferentiableAt (by simp))).mfderiv v).trans ?_
      exact Prod.ext h5 h2
    · have h8 := (DFunLike.congr_fun (mvfderiv_smul (hχs.mdifferentiableAt (by simp))
        (hι.mdifferentiableAt (by simp))) v).symm.trans h6
      have h8 : (1 - χ x) • mvfderiv I ι x v +
          mvfderiv I (fun x => 1 - χ x) x v • ι x = 0 := h8
      rw [show mvfderiv I (fun x => 1 - χ x) x v = 0 from h7, zero_smul, add_zero] at h8
      exact hdι x (((smul_eq_zero.1 h8).resolve_left (sub_ne_zero.2 (Ne.symm hx))).trans
        (map_zero (mfderiv I (𝓡 N') ι x)).symm)
  obtain ⟨g, ε, hg, hgs, hgi, hgr⟩ := exists_radialBump N
  set C := U ∩ interior {x | χ x = 1} with hC
  have hCo : IsOpen C := hUo.inter isOpen_interior
  set W := C ∩ r ⁻¹' C with hW
  have hWo : IsOpen W :=
    (hrs.continuousOn.mono inter_subset_left).isOpen_inter_preimage hCo hCo
  have hsC : range G.seam ⊆ C := fun x hx =>
    ⟨hsU hx, mem_interior_iff_mem_nhds.2 (hχ1.filter_mono (nhds_le_nhdsSet hx))⟩
  have hsW : range G.seam ⊆ W := fun x hx => by
    refine ⟨hsC hx, ?_⟩
    have hfix : r x = x := by
      obtain ⟨h1, -, h3, h4⟩ := hr x (hsU hx)
      refine hinj h1 (hsU hx) (Prod.ext h3 ?_)
      show t (r x) = t x
      rw [h4, (ht0 x (hsU hx)).2 hx, neg_zero]
    show r x ∈ C
    rw [hfix]
    exact hsC hx
  let es : P.M → EuclideanSpace ℝ (Fin N) := fun x => J (es₀ x, 0, 0)
  have hess : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ es :=
    J.contMDiff.comp (hes₀.prodMk_space (contMDiff_const.prodMk_space contMDiff_const))
  have heW : ∀ x ∈ W, J (q x) + t x • ν = es x + t x • ν := fun x hx => by
    have : χ x = 1 := interior_subset (s := {x | χ x = 1}) hx.1.2
    simp [q, es, this]
  refine ⟨N, ⟨fun x => J (q x) + t x • ν, fun _ => 0, he, contMDiff_const, hinjd, P.orientation,
      g, hg, ε, hgs, hgi⟩, es, t, ν, r, W, rfl, fun _ => rfl, hgr,
    ⟨hWo, fun x hx => hUi x hx.1.1, hess, hts, hνν, fun x _ => hνL _, fun y hy => ?_⟩, hsW, heW,
    ⟨hrs.mono fun x hx => hx.1.1, fun x hx => ?_⟩, fun x hx => ⟨ht0 x hx.1.1, fun h0 => ?_⟩,
    fun hne => ?_, ?_, ?_⟩
  · obtain ⟨-, u, hu1, hu2⟩ := hUd y hy.1.1
    refine ⟨u, ?_⟩
    show mvfderiv I (fun x => J (q x) + t x • ν) y u = ν
    have hq0 : mvfderiv I q y u = 0 := by
      have hev : ∀ᶠ x in 𝓝 y, χ x = 1 := mem_interior_iff_mem_nhds.1 hy.1.2
      have hc : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : P.M → V),
          f =ᶠ[𝓝 y] (fun _ => 0) → mvfderiv I f y u = 0 := fun {V} _ _ f hf => by
        simp only [mvfderiv]
        rw [hf.mfderiv_eq, mfderiv_const]
        rfl
      rw [(hdq y u :), hu1, hc _ (hev.mono fun x hx => by simp [hx]), hc _ (hev.mono fun x hx =>
          by simp [hx])]
      rfl
    rw [(hde y u :), hq0, hu2, map_zero, zero_add, one_smul]
  · obtain ⟨h1, h2, h3, h4⟩ := hr x hx.1.1
    exact ⟨⟨hx.2, show r (r x) ∈ C by rw [h2]; exact hx.1⟩, h2, by simp only [es, h3], h4⟩
  · obtain ⟨h1, -, h3, h4⟩ := hr x hx.1.1
    refine hinj h1 hx.1.1 (Prod.ext h3 ?_)
    show t (r x) = t x
    rw [h4, h0, neg_zero]
  · obtain ⟨p, hps, hpe, hpc⟩ := hretr hne
    exact ⟨p, hps.mono fun x hx => hx.1.1, hpe, fun x hx => by
      simp only [es]; rw [← hpc x hx.1.1]⟩
  · intro s
    rw [show mvfderiv I (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s)) =
      mvfderiv I (t ∘ G.fold) (Sum.inl (P₁.incl (G.seam₁ s))) from
        Manifold.mfderiv_comp_inl (t ∘ G.fold) _]
    exact hp s
  · intro s
    rw [show mvfderiv I (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s)) =
      mvfderiv I (t ∘ G.fold) (Sum.inr (P₂.incl (G.seam₂ s))) from
        Manifold.mfderiv_comp_inr (t ∘ G.fold) _]
    exact hm s

end QuantisationTheory.BVBFV
