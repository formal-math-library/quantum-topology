import Canon.Other.Proofs.Lemmas.Knot.Tube.BoundarySlopeTransport
import Canon.Other.Proofs.Lemmas.Knot.Tube.CoreTwist
import Canon.Other.Proofs.Lemmas.Knot.ShrunkTube
import Canon.Other.Proofs.Lemmas.Knot.Tube.Comparison
import Canon.Other.Proofs.Manifold.SmoothTube
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniqueness of smooth tubes

Two smooth tubes about one core in the three-sphere differ by a homeomorphism of the sphere, up to
a twist of the solid torus, so their exteriors are homeomorphic. When both preserve orientation and
are Seifert framed the twist is at most the reversal of both factors, so the homeomorphism of
exteriors keeps every slope of the boundary torus.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon

/-- The model of the cylinder `S¹ × ℂ`. -/
private abbrev cylinderModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- The covering of the cylinder by `ℝ × ℂ`. -/
private def cylinderCover (a : ℝ × ℂ) : Circle × ℂ := (Circle.exp a.1, a.2)

/-- The covering of the cylinder is smooth. -/
private theorem contMDiff_cylinderCover :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) cylinderModel ∞ cylinderCover :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

/-- The covering of the cylinder has injective differential. -/
private theorem injective_mfderiv_cylinderCover (a : ℝ × ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) cylinderModel cylinderCover a) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let ι : Circle × ℂ → ℂ × ℂ := fun p => ((p.1 : ℂ), p.2)
  have hι : ContMDiff cylinderModel 𝓘(ℝ, ℂ × ℂ) ∞ ι :=
    ((contMDiff_coe_sphere : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ)).comp
      (contMDiff_fst (M := Circle) (N := ℂ))).prodMk_space contMDiff_snd
  have hd : HasFDerivAt (ι ∘ cylinderCover)
      ((((1 : ℝ →L[ℝ] ℝ).smulRight (Complex.exp (a.1 * Complex.I) * Complex.I)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℂ)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) a := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
        (Complex.exp (a.1 * Complex.I) * Complex.I) a.1 := by
      simpa using (((hasDerivAt_id a.1).ofReal_comp).mul_const Complex.I).cexp
    exact ((h1.hasFDerivAt.comp a hasFDerivAt_fst).prodMk hasFDerivAt_snd).congr_of_eventuallyEq
      (.of_eq (funext fun b => by simp [ι, cylinderCover]))
  have hc := mfderiv_comp a (hι.mdifferentiableAt (by simp) (x := cylinderCover a))
    (contMDiff_cylinderCover.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, hd.fderiv] at hc
  intro u v h
  have h' : (((1 : ℝ →L[ℝ] ℝ).smulRight (Complex.exp (a.1 * Complex.I) * Complex.I)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℂ)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ) u =
        (((1 : ℝ →L[ℝ] ℝ).smulRight (Complex.exp (a.1 * Complex.I) * Complex.I)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℂ)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ) v :=
    (congrArg (fun T => T u) hc).trans ((congrArg _ h).trans (congrArg (fun T => T v) hc).symm)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h'
  exact Prod.ext (smul_left_injective ℝ
    (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) e1) e2

/-- The covering of the cylinder carries neighbourhoods to neighbourhoods. -/
private theorem map_nhds_cylinderCover (a : ℝ × ℂ) :
    map cylinderCover (𝓝 a) = 𝓝 (cylinderCover a) := by
  change map (Prod.map Circle.exp id) (𝓝 (a.1, a.2)) = 𝓝 (Circle.exp a.1, a.2)
  rw [nhds_prod_eq, nhds_prod_eq, ← prod_map_map_eq', isLocalHomeomorph_circleExp.map_nhds_eq,
    map_id]

/-- In lifted coordinates the transition between two smooth tubes about one core is smooth with
injective differential along the core. -/
private theorem exists_smooth_lift {f f' : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hfs : ContMDiff cylinderModel (𝓡 3) ∞ f)
    (hfd : ∀ p, Injective (mfderiv cylinderModel (𝓡 3) f p))
    (hfs' : ContMDiff cylinderModel (𝓡 3) ∞ f')
    (hfd' : ∀ p, Injective (mfderiv cylinderModel (𝓡 3) f' p)) {ε : ℝ} (hε : 0 < ε)
    {G : C(Circle × ℂ, Circle × ℂ)} (hfG : ∀ z w, ‖w‖ ≤ ε → f (G (z, w)) = f' (z, w))
    (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) (t : ℝ) :
    ∃ L : ℝ × ℂ → ℝ × ℂ, ContDiffAt ℝ 1 L (t, 0) ∧ Injective (fderiv ℝ L (t, 0)) ∧
      ∀ᶠ a in 𝓝 (t, (0 : ℂ)), G (cylinderCover a) = cylinderCover (L a) := by
  let a₀ : ℝ × ℂ := (t, 0)
  obtain ⟨s, hs⟩ : ∃ s, Circle.exp s = (G (cylinderCover a₀)).1 := ⟨_, Circle.exp_arg _⟩
  let b₀ : ℝ × ℂ := (s, 0)
  have hb₀ : cylinderCover b₀ = G (cylinderCover a₀) :=
    Prod.ext hs ((hG _ _).2 rfl).symm
  have hP : f (cylinderCover b₀) = f' (cylinderCover a₀) := by
    rw [hb₀]; exact hfG _ _ (by simpa [a₀, cylinderCover] using hε.le)
  set P := f' (cylinderCover a₀)
  let φ := extChartAt (𝓡 3) P
  have key : ∀ (g : Circle × ℂ → SphereThree), ContMDiff cylinderModel (𝓡 3) ∞ g →
      (∀ p, Injective (mfderiv cylinderModel (𝓡 3) g p)) → ∀ b, g (cylinderCover b) = P →
        ContDiffAt ℝ ∞ (φ ∘ g ∘ cylinderCover) b ∧
          Injective (fderiv ℝ (φ ∘ g ∘ cylinderCover) b) := by
    intro g hgs hgd b hb
    have h0 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (g ∘ cylinderCover) :=
      hgs.comp contMDiff_cylinderCover
    have hφ : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ ((g ∘ cylinderCover) b) := by
      rw [comp_apply, hb]; exact contMDiffAt_extChartAt
    refine ⟨(hφ.comp b (h0 b)).contDiffAt, ?_⟩
    rw [← mfderiv_eq_fderiv, mfderiv_comp b (hφ.mdifferentiableAt (by simp))
      (h0.mdifferentiableAt (by simp)), mfderiv_comp b (hgs.mdifferentiableAt (by simp))
      (contMDiff_cylinderCover.mdifferentiableAt (by simp))]
    have hid : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ ((g ∘ cylinderCover) b) =
        ContinuousLinearMap.id ℝ _ := by
      rw [comp_apply, hb]; exact mfderiv_extChartAt_self
    rw [hid]
    exact fun u v h => injective_mfderiv_cylinderCover b (hgd _ h)
  obtain ⟨hF, hFd⟩ := key f hfs hfd b₀ hP
  obtain ⟨hF', hFd'⟩ := key f' hfs' hfd' a₀ rfl
  set F := φ ∘ f ∘ cylinderCover with hFdef
  let D : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearMap.linearEquivOfInjective (fderiv ℝ F b₀).toLinearMap hFd
      (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hD : HasFDerivAt F (D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) b₀ :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let I := hF.localInverse hD hn
  let F' := φ ∘ f' ∘ cylinderCover
  let L : ℝ × ℂ → ℝ × ℂ := I ∘ F'
  have hFF' : F' a₀ = F b₀ := (congrArg φ hP).symm
  have hI : ContDiffAt ℝ ∞ I (F' a₀) := by rw [hFF']; exact hF.to_localInverse hD hn
  have hLa : L a₀ = b₀ := by
    show I (F' a₀) = b₀
    rw [hFF']; exact hF.localInverse_apply_image hD hn
  have hright : ∀ᶠ a in 𝓝 a₀, F (L a) = F' a := by
    have := (hF.hasStrictFDerivAt' hD hn).eventually_right_inverse
    rw [← hFF'] at this
    exact hF'.continuousAt.eventually this
  have hL : ContDiffAt ℝ ∞ L a₀ := hI.comp a₀ hF'
  have hsrc₁ : ∀ᶠ a in 𝓝 a₀, f' (cylinderCover a) ∈ φ.source :=
    (hfs'.continuous.comp contMDiff_cylinderCover.continuous).continuousAt.eventually
      ((isOpen_extChartAt_source P).mem_nhds (mem_extChartAt_source P))
  have hsrc₂ : ∀ᶠ a in 𝓝 a₀, f (cylinderCover (L a)) ∈ φ.source := by
    refine ((hfs.continuous.comp contMDiff_cylinderCover.continuous).continuousAt.comp
      hL.continuousAt).eventually ((isOpen_extChartAt_source P).mem_nhds ?_)
    show f (cylinderCover (L a₀)) ∈ φ.source
    rw [hLa, hP]; exact mem_extChartAt_source P
  have hsmall : ∀ᶠ a in 𝓝 a₀, ‖a.2‖ ≤ ε :=
    ((continuous_snd.norm).continuousAt.eventually (Iio_mem_nhds (by simpa [a₀] using hε))).mono
      fun _ h => le_of_lt h
  refine ⟨L, hL.of_le (by simp), fun u v h => hFd' ?_, ?_⟩
  · have heq : F' =ᶠ[𝓝 a₀] F ∘ L := hright.mono fun _ h => h.symm
    rw [heq.fderiv_eq, fderiv_comp a₀ (by rw [hLa]; exact hD.differentiableAt)
      (hL.differentiableAt (by simp))]
    exact congrArg (fderiv ℝ F (L a₀)) h
  · filter_upwards [hright, hsrc₁, hsrc₂, hsmall] with a h h₁ h₂ hw
    exact hf.injective ((hfG _ _ hw).trans (φ.injOn h₁ h₂ h.symm))

/-- The transition between two smooth tubes about one core is differentiable in each fibre, with
differential along the core invertible and continuous, and approximates it uniformly. -/
private theorem exists_fibre_derivative {f f' : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hfs : ContMDiff cylinderModel (𝓡 3) ∞ f)
    (hfd : ∀ p, Injective (mfderiv cylinderModel (𝓡 3) f p))
    (hfs' : ContMDiff cylinderModel (𝓡 3) ∞ f')
    (hfd' : ∀ p, Injective (mfderiv cylinderModel (𝓡 3) f' p)) {ε : ℝ} (hε : 0 < ε)
    {G : C(Circle × ℂ, Circle × ℂ)} (hfG : ∀ z w, ‖w‖ ≤ ε → f (G (z, w)) = f' (z, w))
    (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) :
    ∃ A : Circle → ℂ →L[ℝ] ℂ, Continuous A ∧ (∀ z, Injective (A z)) ∧
      ∀ c : ℝ, 0 < c → ∃ δ > 0, ∀ z w w', ‖w‖ ≤ δ → ‖w'‖ ≤ δ →
        ‖(G (z, w)).2 - (G (z, w')).2 - A z (w - w')‖ ≤ c * ‖w - w'‖ := by
  let D : Circle × ℂ → ℂ →L[ℝ] ℂ := fun p => fderiv ℝ (fun v => (G (p.1, v)).2) p.2
  let h : ℝ × ℂ → ℂ := fun a => (G (cylinderCover a)).2
  have hloc : ∀ t : ℝ, ContDiffAt ℝ 1 h (t, 0) ∧
      ∀ v : ℂ, fderiv ℝ h (t, 0) (0, v) = 0 → v = 0 := by
    intro t
    obtain ⟨L, hL, hLd, hLG⟩ := exists_smooth_lift hf hfs hfd hfs' hfd' hε hfG hG t
    have heq : h =ᶠ[𝓝 (t, 0)] fun a => (L a).2 := hLG.mono fun a ha => congrArg Prod.snd ha
    refine ⟨hL.snd.congr_of_eventuallyEq heq, fun v hv => ?_⟩
    have hder : ∀ u, fderiv ℝ h (t, 0) u = (fderiv ℝ L (t, 0) u).2 := fun u => by
      rw [heq.fderiv_eq, ((hL.differentiableAt one_ne_zero).hasFDerivAt.snd).fderiv]; rfl
    have h1 : fderiv ℝ h (t, 0) (1, 0) = 0 := by
      have hd := ((hL.snd.congr_of_eventuallyEq heq).differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun x : ℝ => ((x, 0) : ℝ × ℂ)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
      have hcomp := hd.comp_hasDerivAt t hline
      have hzero : (h ∘ fun x : ℝ => ((x, 0) : ℝ × ℂ)) = fun _ => 0 :=
        funext fun x => (hG _ _).2 rfl
      rw [hzero] at hcomp
      exact hcomp.unique (hasDerivAt_const t (0 : ℂ))
    rw [hder] at h1 hv
    set c := (fderiv ℝ L (t, 0) (1, 0)).1 with hc
    set c' := (fderiv ℝ L (t, 0) (0, v)).1 with hc'
    have hc0 : c ≠ 0 := fun h0 => by
      have : ((1 : ℝ), (0 : ℂ)) = 0 := hLd (by rw [map_zero]; exact Prod.ext h0 h1)
      simpa using congrArg Prod.fst this
    have : ((0 : ℝ), v) = (c' / c) • ((1 : ℝ), (0 : ℂ)) := hLd (by
      rw [map_smul]
      exact Prod.ext (by simp [← hc, ← hc', hc0]) (by simp [hv, h1]))
    simpa using congrArg Prod.snd this
  have hev : ∀ t : ℝ, ∀ᶠ a in 𝓝 (t, (0 : ℂ)),
      DifferentiableAt ℝ (fun v => (G ((cylinderCover a).1, v)).2) a.2 ∧
        D (cylinderCover a) = (fderiv ℝ h a).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) := fun t => by
    filter_upwards [((hloc t).1.eventually (by simp))] with a ha
    have hd : HasFDerivAt (fun v : ℂ => h (a.1, v))
        ((fderiv ℝ h a).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) a.2 :=
      HasFDerivAt.comp (f := fun v : ℂ => (a.1, v)) a.2
        (ha.differentiableAt one_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_right a.1 a.2)
    exact ⟨hd.differentiableAt, hd.fderiv⟩
  have hcont : ∀ z, ContinuousAt D (z, 0) := fun z => by
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    unfold ContinuousAt
    rw [show (Circle.exp t, (0 : ℂ)) = cylinderCover (t, 0) from rfl, ← map_nhds_cylinderCover,
      tendsto_map'_iff]
    refine Tendsto.congr' ((hev t).mono fun a ha => ha.2.symm) ?_
    rw [(hev t).self_of_nhds.2]
    exact (((hloc t).1.fderiv_right (m := 0) le_rfl).continuousAt.clm_comp continuousAt_const)
  have hA : Continuous fun z => D (z, 0) :=
    continuous_iff_continuousAt.2 fun z => (hcont z).comp
      (f := fun z : Circle => ((z, 0) : Circle × ℂ))
      (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨fun z => D (z, 0), hA, fun z => ?_, fun c hc => ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    refine (injective_iff_map_eq_zero _).2 fun v hv => (hloc t).2 v ?_
    have := (hev t).self_of_nhds.2
    exact (congrArg (fun T => T v) this).symm.trans hv
  let W := {p : Circle × ℂ | DifferentiableAt ℝ (fun v => (G (p.1, v)).2) p.2 ∧
    ‖D p - D (p.1, 0)‖ < c}
  have hW : ∀ z, W ∈ 𝓝 (z, (0 : ℂ)) := fun z => by
    refine inter_mem ?_ ?_
    · obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      rw [show (Circle.exp t, (0 : ℂ)) = cylinderCover (t, 0) from rfl, ← map_nhds_cylinderCover]
      exact mem_map.2 ((hev t).mono fun a ha => ha.1)
    · have : ContinuousAt (fun p : Circle × ℂ => ‖D p - D (p.1, 0)‖) (z, 0) :=
        ((hcont z).sub (hA.comp continuous_fst).continuousAt).norm
      exact this.eventually_lt continuousAt_const (by simpa using hc)
  obtain ⟨δ, hδ, hδ'⟩ := SolidTorus.exists_fibre_subset isOpen_interior
    fun z => mem_interior_iff_mem_nhds.2 (hW z)
  refine ⟨δ, hδ, fun z w w' hw hw' => ?_⟩
  have hmem : ∀ v ∈ closedBall (0 : ℂ) δ,
      DifferentiableAt ℝ (fun u => (G (z, u)).2) v ∧
        ‖fderiv ℝ (fun u => (G (z, u)).2) v - D (z, 0)‖ ≤ c := fun v hv => by
    have h := interior_subset (hδ' z v (mem_closedBall_zero_iff.1 hv))
    exact ⟨h.1, h.2.le⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le' (f := fun u => (G (z, u)).2) (φ := D (z, 0))
    (fun v hv => (hmem v hv).1) (fun v hv => (hmem v hv).2) (convex_closedBall (0 : ℂ) δ)
    (mem_closedBall_zero_iff.2 hw') (mem_closedBall_zero_iff.2 hw)

/-- The reversal of both factors of the cylinder. -/
private def cylinderFlip : Circle × ℂ ≃ₜ Circle × ℂ :=
  (Homeomorph.inv Circle).prodCongr Complex.conjLIE.toHomeomorph

open Manifold.CollaredDisc in
/-- On a small torus the direction of a map is homotopic to that of the linear maps which
approximate it in each fibre near the core. -/
private theorem exists_homotopic_direction {G : C(Circle × ℂ, Circle × ℂ)}
    (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) {A : Circle → ℂ →L[ℝ] ℂ} (hA : Continuous A)
    (hAinj : ∀ z, Injective (A z))
    (hest : ∀ c : ℝ, 0 < c → ∃ δ > 0, ∀ z w w', ‖w‖ ≤ δ → ‖w'‖ ≤ δ →
      ‖(G (z, w)).2 - (G (z, w')).2 - A z (w - w')‖ ≤ c * ‖w - w'‖) :
    ∃ (Ψ : C(Torus, Circle)) (δ : ℝ), 0 < δ ∧ (∀ p, Ψ p = direction (A p.1 p.2)) ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
        (ContinuousMap.snd.comp (transitionTorusMap G hε.ne' hG)).Homotopic Ψ := by
  have hne : ∀ p : Torus, A p.1 p.2 ≠ 0 := fun p h =>
    Circle.coe_ne_zero p.2 (hAinj p.1 (h.trans (A p.1).map_zero.symm))
  have hAc : Continuous fun p : Torus => A p.1 p.2 := by fun_prop
  obtain ⟨p₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hAc.norm.continuousOn
  have hm : 0 < ‖A p₀.1 p₀.2‖ := norm_pos_iff.2 (hne p₀)
  obtain ⟨δ₁, hδ₁, hest₁⟩ := hest (‖A p₀.1 p₀.2‖ / 2) (half_pos hm)
  let Ψ : C(Torus, Circle) := ⟨fun p => direction (A p.1 p.2),
    contMDiffOn_direction.continuousOn.comp_continuous hAc hne⟩
  refine ⟨Ψ, δ₁, hδ₁, fun _ => rfl, fun ε₁ hε₁ hle => ?_⟩
  have hclose : ∀ p : Torus,
      ‖ε₁⁻¹ • (G (p.1, ε₁ • (p.2 : ℂ))).2 - A p.1 p.2‖ ≤ ‖A p₀.1 p₀.2‖ / 2 := fun p => by
    have hn : ‖ε₁ • (p.2 : ℂ)‖ = ε₁ := by
      simp [abs_of_pos hε₁, Circle.norm_coe]
    have h := hest₁ p.1 (ε₁ • (p.2 : ℂ)) 0 (hn.le.trans hle) (by simpa using hδ₁.le)
    rw [(hG _ _).2 rfl, sub_zero, sub_zero, hn, (A p.1).map_smul] at h
    have e : ε₁⁻¹ • (G (p.1, ε₁ • (p.2 : ℂ))).2 - A p.1 p.2 =
        ε₁⁻¹ • ((G (p.1, ε₁ • (p.2 : ℂ))).2 - ε₁ • A p.1 p.2) := by
      rw [smul_sub, inv_smul_smul₀ hε₁.ne']
    rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε₁, inv_mul_le_iff₀ hε₁]
    linarith
  have hseg : ∀ (x : unitInterval × Torus),
      (1 - (x.1 : ℝ)) • ε₁⁻¹ • (G (x.2.1, ε₁ • (x.2.2 : ℂ))).2 + (x.1 : ℝ) • A x.2.1 x.2.2 ≠ 0 := by
    intro x h
    have e : A x.2.1 x.2.2 =
        -((1 - (x.1 : ℝ)) • (ε₁⁻¹ • (G (x.2.1, ε₁ • (x.2.2 : ℂ))).2 - A x.2.1 x.2.2)) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at h ⊢
      linear_combination h
    have h1 := congrArg norm e
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 x.1.2.2)] at h1
    have h2 := mul_le_mul (sub_le_self (1 : ℝ) x.1.2.1) (hclose x.2) (norm_nonneg _) zero_le_one
    have h3 : ‖A p₀.1 p₀.2‖ ≤ ‖A x.2.1 x.2.2‖ := hmin (mem_univ x.2)
    linarith
  refine ⟨⟨⟨fun x => direction ((1 - (x.1 : ℝ)) • ε₁⁻¹ • (G (x.2.1, ε₁ • (x.2.2 : ℂ))).2 +
    (x.1 : ℝ) • A x.2.1 x.2.2), contMDiffOn_direction.continuousOn.comp_continuous
      (by fun_prop) hseg⟩, fun p => ?_, fun p => by simp [Ψ]⟩⟩
  have hx : (G (p.1, ε₁ • (p.2 : ℂ))).2 ≠ 0 := by simp [hG, hε₁.ne', Circle.coe_ne_zero]
  refine Circle.coe_injective ?_
  show (direction ((1 - (0 : ℝ)) • _ + (0 : ℝ) • _) : ℂ) = direction _
  rw [sub_zero, one_smul, zero_smul, add_zero,
    coe_direction (smul_ne_zero (inv_ne_zero hε₁.ne') hx), coe_direction hx, norm_smul,
    norm_inv, Real.norm_eq_abs, abs_of_pos hε₁, smul_smul, mul_inv, inv_inv]
  congr 1
  field_simp

/-- Near the core a transition with given degrees between two smooth tubes about one core is a
compactly supported homeomorphism after a twist of the cylinder. -/
private theorem exists_homeomorph_transition_of_degrees {f f' : Circle × ℂ → SphereThree}
    (hf' : IsOpenEmbedding f') {G : C(Circle × ℂ, Circle × ℂ)} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfG : ∀ z w, ‖w‖ ≤ ε → f (G (z, w)) = f' (z, w)) (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0)
    {A : Circle → ℂ →L[ℝ] ℂ} (hA : Continuous A) (hAinj : ∀ z, Injective (A z))
    (hest : ∀ c : ℝ, 0 < c → ∃ δ > 0, ∀ z w w', ‖w‖ ≤ δ → ‖w'‖ ≤ δ →
      ‖(G (z, w)).2 - (G (z, w')).2 - A z (w - w')‖ ≤ c * ‖w - w'‖)
    (θ : C(Circle, ℝ)) {a : ℤ} (ha : a = 1 ∨ a = -1)
    (hθ : ∀ z, (G (z, 0)).1 = Circle.exp (θ z) * z ^ a) (η : C(Torus, ℝ)) {b d : ℤ}
    (hd : d = 1 ∨ d = -1)
    (hη : ∀ z (u : Circle),
      Manifold.CollaredDisc.direction (A z u) = Circle.exp (η (z, u)) * (z ^ b * u ^ d)) :
    ∃ (j r : Circle × ℂ ≃ₜ Circle × ℂ) (B δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      (∀ p : Circle × ℂ, B < ‖p.2‖ → r p = p) ∧
      (∀ z w, j (z, w) = (z ^ a, ((z ^ b : Circle) : ℂ) *
        (if d = 1 then w else starRingEnd ℂ w))) ∧
      ∀ z w, ‖w‖ ≤ δ → f (r (j (z, w))) = f' (z, w) := by
  have hinj : InjOn G {p | ‖p.2‖ ≤ ε} := fun p hp q hq e =>
    hf'.injective ((hfG p.1 p.2 hp).symm.trans ((congrArg f e).trans (hfG q.1 q.2 hq)))
  obtain ⟨j, r, B, δ, hδ, hr, hj, hrj⟩ := SolidTorus.exists_homeomorph_eq_near_core_twist G
    (fun z => (hG z 0).2 rfl) hε hinj θ ha hθ hA hAinj hest η hd hη
  refine ⟨j, r, B, min δ ε, lt_min hδ hε, (min_le_right _ _).trans hε1, hr, hj, fun z w hw => ?_⟩
  rw [hrj z w (hw.trans (min_le_left _ _)), hfG z w (hw.trans (min_le_right _ _))]

/-- Near the core the transition between two smooth oriented Seifert-framed tubes is a compactly
supported homeomorphism, after reversing both factors if it reverses the core. -/
private theorem exists_homeomorph_transition {f f' : Circle × ℂ → SphereThree}
    (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f')
    (hfs : ContMDiff cylinderModel (𝓡 3) ∞ f)
    (hfd : ∀ p, Injective (mfderiv cylinderModel (𝓡 3) f p))
    (hfs' : ContMDiff cylinderModel (𝓡 3) ∞ f')
    (hfd' : ∀ p, Injective (mfderiv cylinderModel (𝓡 3) f' p)) {τ τ' : SolidTorus → SphereThree}
    (hτ : IsTube τ) (hτ' : IsTube τ') (ho : IsOrientationPreservingTube τ)
    (ho' : IsOrientationPreservingTube τ') (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ')
    (hK : tubeCore τ' = tubeCore τ) (hfτ : ∀ p, τ p = f (p.1, p.2))
    (hfτ' : ∀ p, τ' p = f' (p.1, p.2)) :
    ∃ (j r : Circle × ℂ ≃ₜ Circle × ℂ) (B δ : ℝ), (j = Homeomorph.refl _ ∨ j = cylinderFlip) ∧
      0 < δ ∧ δ ≤ 1 ∧ (∀ p : Circle × ℂ, B < ‖p.2‖ → r p = p) ∧
      ∀ z w, ‖w‖ ≤ δ → f (r (j (z, w))) = f' (z, w) := by
  open Manifold.CollaredDisc in
  have hcore : range (fun z => f' (z, 0)) = range (fun z => f (z, 0)) := by
    convert hK using 1 <;> simp [tubeCore, SolidTorus.core, Function.comp_def, hfτ, hfτ']
  obtain ⟨ε₀, hε₀, G, hfG₀, hG⟩ := exists_tubeTransition hf hf' hcore
  obtain ⟨A, hA, hAinj, hest⟩ :=
    exists_fibre_derivative hf hfs hfd hfs' hfd' hε₀ hfG₀ hG
  obtain ⟨Ψ, δ₁, hδ₁, hΨe, hΨh⟩ := exists_homotopic_direction hG hA hAinj hest
  obtain ⟨ε₁, hε₁, hε₁'⟩ := SolidTorus.exists_fibre_subset
    (U := {p : Circle × ℂ | ‖p.2‖ < ε₀ ∧ ‖p.2‖ < 1 ∧ ‖(G p).2‖ < 1 ∧ ‖p.2‖ < δ₁})
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      ((isOpen_lt continuous_snd.norm continuous_const).inter
        ((isOpen_lt (continuous_snd.comp G.continuous).norm continuous_const).inter
          (isOpen_lt continuous_snd.norm continuous_const))))
    fun z => by simp [hε₀, hδ₁, (hG z 0).2 rfl]
  have hsmall := hε₁' 1 (ε₁ : ℂ) (by simp [abs_of_pos hε₁])
  simp only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε₁] at hsmall
  have hfG : ∀ z w, ‖w‖ ≤ ε₁ → f (G (z, w)) = f' (z, w) := fun z w hw =>
    hfG₀ z w (hw.trans hsmall.1.le)
  obtain ⟨a, ha, ⟨θ, hθ⟩, hhom⟩ := transition_degrees hτ hτ' ho ho' hS hS' hK hfτ hfτ' hε₁
    hsmall.2.1.le hfG (fun z w hw => (hε₁' z w hw).2.2.1.le) hG
  -- the linear maps turn as often as the transition on a small torus
  have hΨ := hΨh ε₁ hε₁ hsmall.2.2.2.le
  obtain ⟨η, b, d, hη⟩ := exists_eq_exp_mul_torusCharacter Ψ
  have hbd : b = 0 ∧ d = a := torusCharacter_inj <| by
    have h1 : Ψ.Homotopic (torusCharacter b d) :=
      ⟨⟨⟨fun x => Circle.exp ((1 - (x.1 : ℝ)) * η x.2) * torusCharacter b d x.2, by fun_prop⟩,
        fun p => by simp [hη], fun p => by simp⟩⟩
    exact (h1.symm.trans hΨ.symm).trans ((ContinuousMap.Homotopic.refl _).comp hhom)
  obtain ⟨rfl, rfl⟩ := hbd
  obtain ⟨j, r, B, δ, hδ, hδ1, hr, hj, hrj⟩ := exists_homeomorph_transition_of_degrees (b := 0)
    hf' hε₁ hsmall.2.1.le hfG hG hA hAinj hest θ ha hθ η ha
    fun z u => by simpa [torusCharacter, hΨe] using hη (z, u)
  refine ⟨j, r, B, δ, ?_, hδ, hδ1, hr, hrj⟩
  rcases ha with rfl | rfl
  · exact Or.inl (Homeomorph.ext fun p => by rw [← p.eta, hj]; simp)
  · exact Or.inr (Homeomorph.ext fun p => by rw [← p.eta, hj]; simp [cylinderFlip, Prod.map])

/-- Near the core the transition between two smooth tubes about one core is, after a twist of the
cylinder that keeps radii, a compactly supported homeomorphism. -/
private theorem exists_homeomorph_transition_twist {f f' : Circle × ℂ → SphereThree}
    (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f')
    (hfs : ContMDiff cylinderModel (𝓡 3) ∞ f)
    (hfd : ∀ p, Injective (mfderiv cylinderModel (𝓡 3) f p))
    (hfs' : ContMDiff cylinderModel (𝓡 3) ∞ f')
    (hfd' : ∀ p, Injective (mfderiv cylinderModel (𝓡 3) f' p))
    (hcore : range (fun z => f' (z, 0)) = range (fun z => f (z, 0))) :
    ∃ (j r : Circle × ℂ ≃ₜ Circle × ℂ) (B δ : ℝ), (∀ p, ‖(j p).2‖ = ‖p.2‖) ∧
      (∀ z w (c : ℝ), j (z, (c : ℂ) * w) = ((j (z, w)).1, (c : ℂ) * (j (z, w)).2)) ∧
      0 < δ ∧ δ ≤ 1 ∧ (∀ p : Circle × ℂ, B < ‖p.2‖ → r p = p) ∧
      ∀ z w, ‖w‖ ≤ δ → f (r (j (z, w))) = f' (z, w) := by
  obtain ⟨ε₀, hε₀, G, hfG₀, hG⟩ := exists_tubeTransition hf hf' hcore
  obtain ⟨A, hA, hAinj, hest⟩ :=
    exists_fibre_derivative hf hfs hfd hfs' hfd' hε₀ hfG₀ hG
  obtain ⟨Ψ, -, -, hΨe, -⟩ := exists_homotopic_direction hG hA hAinj hest
  let k : C(Circle, Circle) := ⟨fun z => (G (z, 0)).1, by fun_prop⟩
  obtain ⟨θ, a, hθ⟩ := exists_eq_exp_mul_zpow k
  have ha : a = 1 ∨ a = -1 := by
    refine SolidTorus.eq_one_or_neg_one_of_injective_exp_mul_zpow θ fun z z' e => ?_
    have e' : G (z, 0) = G (z', 0) :=
      Prod.ext ((hθ z).trans (e.trans (hθ z').symm))
        (((hG z 0).2 rfl).trans ((hG z' 0).2 rfl).symm)
    exact congrArg Prod.fst (hf'.injective ((hfG₀ z 0 (by simp [hε₀.le])).symm.trans
      ((congrArg f e').trans (hfG₀ z' 0 (by simp [hε₀.le])))))
  obtain ⟨η, b, d, hη⟩ := exists_eq_exp_mul_torusCharacter Ψ
  have hη' : ∀ z (u : Circle), Manifold.CollaredDisc.direction (A z u) =
      Circle.exp (η (z, u)) * (z ^ b * u ^ d) := fun z u => by
    simpa [torusCharacter, hΨe] using hη (z, u)
  have hd : d = 1 ∨ d = -1 := by
    refine SolidTorus.eq_one_or_neg_one_of_injective_exp_mul_zpow
      ⟨fun u => η (1, u), by fun_prop⟩ fun u u' e => ?_
    refine SolidTorus.injective_direction_apply (hAinj 1) ?_
    simp only [hη', one_zpow, one_mul]
    exact e
  obtain ⟨j, r, B, δ, hδ, hδ1, hr, hj, hrj⟩ := exists_homeomorph_transition_of_degrees hf'
    (lt_min hε₀ one_pos) (min_le_right _ _)
    (fun z w hw => hfG₀ z w (hw.trans (min_le_left _ _))) hG hA hAinj hest θ ha hθ η hd hη'
  refine ⟨j, r, B, δ, fun p => ?_, fun z w c => ?_, hδ, hδ1, hr, hrj⟩
  · rw [← p.eta, hj]
    split <;> rw [norm_mul, Circle.norm_coe, one_mul]
    exact Complex.norm_conj _
  · rw [hj, hj]
    refine Prod.ext rfl ?_
    split <;> simp <;> ring

/-- A homeomorphism of the cylinder that keeps the radii restricts to the solid torus. -/
private def restrictSolidTorus (j : Circle × ℂ ≃ₜ Circle × ℂ) (hj : ∀ p, ‖(j p).2‖ = ‖p.2‖) :
    SolidTorus ≃ₜ SolidTorus where
  toFun p := ((j (p.1, p.2)).1, ⟨(j (p.1, p.2)).2,
    mem_closedBall_zero_iff.2 ((hj _).trans_le (mem_closedBall_zero_iff.1 p.2.2))⟩)
  invFun p := ((j.symm (p.1, p.2)).1, ⟨(j.symm (p.1, p.2)).2, mem_closedBall_zero_iff.2 (by
    rw [← hj, j.apply_symm_apply]; exact mem_closedBall_zero_iff.1 p.2.2)⟩)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A transition near the core that follows a twist keeping radii gives a homeomorphism of the
sphere between the tubes. -/
private theorem exists_homeomorph_tube_of_transition {τ τ' : SolidTorus → SphereThree}
    (hτ : IsTube τ) (hτ' : IsTube τ') {f f' : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hfτ : ∀ p, τ p = f (p.1, p.2)) (hfτ' : ∀ p, τ' p = f' (p.1, p.2))
    {j r : Circle × ℂ ≃ₜ Circle × ℂ} {B δ : ℝ} (hjn : ∀ p, ‖(j p).2‖ = ‖p.2‖)
    (hjc : ∀ z w (c : ℝ), j (z, (c : ℂ) * w) = ((j (z, w)).1, (c : ℂ) * (j (z, w)).2))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : ∀ p : Circle × ℂ, B < ‖p.2‖ → r p = p)
    (hrj : ∀ z w, ‖w‖ ≤ δ → f (r (j (z, w))) = f' (z, w)) :
    ∃ H : SphereThree ≃ₜ SphereThree, ∀ p, H (τ (restrictSolidTorus j hjn p)) = τ' p := by
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_extend hf r
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) B))
    fun p hp => hr p (by simpa using hp)
  obtain ⟨S, hSτ⟩ := hτ.exists_homeomorph_shrink hδ hδ1
  obtain ⟨S', hSτ'⟩ := hτ'.exists_homeomorph_shrink hδ hδ1
  refine ⟨(S.trans Φ).trans S'.symm, fun p => ?_⟩
  have hmem : ∀ q : SolidTorus, (δ : ℂ) * (q.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun q => by
    have := mul_le_mul hδ1 (mem_closedBall_zero_iff.1 q.2.2) (norm_nonneg _) zero_le_one
    simpa [abs_of_pos hδ] using this
  set σ := restrictSolidTorus j hjn
  show S'.symm (Φ (S (τ (σ p)))) = τ' p
  rw [S'.symm_apply_eq, hSτ (σ p) ((σ p).1, ⟨_, hmem (σ p)⟩) rfl rfl,
    hSτ' p (p.1, ⟨_, hmem p⟩) rfl rfl, hfτ, hfτ', hΦ,
    ← hrj p.1 ((δ : ℂ) * p.2) ?_, hjc]
  · rfl
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  exact mul_le_of_le_one_right hδ.le (mem_closedBall_zero_iff.1 p.2.2)

/-- A homeomorphism of the cylinder that keeps the radii keeps the open solid torus. -/
private theorem restrictSolidTorus_mem_openPart (j : Circle × ℂ ≃ₜ Circle × ℂ)
    (hj : ∀ p, ‖(j p).2‖ = ‖p.2‖) (p : SolidTorus) :
    restrictSolidTorus j hj p ∈ SolidTorus.openPart ↔ p ∈ SolidTorus.openPart := by
  show ‖(j (p.1, (p.2 : ℂ))).2‖ < 1 ↔ ‖(p.2 : ℂ)‖ < 1
  rw [hj]

/-- Two smooth, orientation-preserving, Seifert-framed tubes about one core differ by a
homeomorphism of the sphere, up to reversing both factors. -/
theorem exists_homeomorph_tube_of_smooth {τ τ' : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hτ' : IsTube τ') (ho : IsOrientationPreservingTube τ)
    (ho' : IsOrientationPreservingTube τ') (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ')
    (hK : tubeCore τ' = tubeCore τ)
    (hs : IsSmoothTube τ) (hs' : IsSmoothTube τ') :
    ∃ (H : SphereThree ≃ₜ SphereThree) (σ : SolidTorus ≃ₜ SolidTorus) (ψ : Torus ≃ₜ Torus),
      (ψ = Homeomorph.refl _ ∨ ψ = Homeomorph.inv Torus) ∧
        (∀ p, σ p ∈ SolidTorus.openPart ↔ p ∈ SolidTorus.openPart) ∧
        (∀ t, σ (SolidTorus.boundaryMap t) = SolidTorus.boundaryMap (ψ t)) ∧
        ∀ p, H (τ p) = τ' (σ p) := by
  obtain ⟨f, hf, hfs, hfd, hfτ⟩ := hs
  obtain ⟨f', hf', hfs', hfd', hfτ'⟩ := hs'
  obtain ⟨j, r, B, δ, hj, hδ, hδ1, hr, hrj⟩ := exists_homeomorph_transition hf hf' hfs hfd hfs'
    hfd' hτ hτ' ho ho' hS hS' hK hfτ hfτ'
  have hjn : ∀ p, ‖(j p).2‖ = ‖p.2‖ := by
    rcases hj with rfl | rfl <;> intro p <;> simp [cylinderFlip]
  have hjc : ∀ z w (c : ℝ), j (z, (c : ℂ) * w) = ((j (z, w)).1, (c : ℂ) * (j (z, w)).2) := by
    rcases hj with rfl | rfl <;> intro z w c <;> simp [cylinderFlip]
  obtain ⟨H, hH⟩ := exists_homeomorph_tube_of_transition hτ hτ' hf hfτ hfτ' hjn hjc hδ hδ1 hr hrj
  obtain ⟨ψ, hψ, hψj⟩ : ∃ ψ : Torus ≃ₜ Torus,
      (ψ = Homeomorph.refl _ ∨ ψ = Homeomorph.inv Torus) ∧ ∀ t, restrictSolidTorus j hjn
        (SolidTorus.boundaryMap (ψ t)) = SolidTorus.boundaryMap t := by
    rcases hj with rfl | rfl
    · exact ⟨Homeomorph.refl _, Or.inl rfl, fun _ => rfl⟩
    · refine ⟨Homeomorph.inv Torus, Or.inr rfl, fun t => Prod.ext (inv_inv _) (Subtype.ext ?_)⟩
      show starRingEnd ℂ ((t.2⁻¹ : Circle) : ℂ) = ((t.2 : Circle) : ℂ)
      rw [← Circle.coe_inv_eq_conj, inv_inv]
  refine ⟨H, (restrictSolidTorus j hjn).symm, ψ, hψ, fun p => ?_, fun t => ?_, fun p => ?_⟩
  · rw [← restrictSolidTorus_mem_openPart j hjn, Homeomorph.apply_symm_apply]
  · rw [Homeomorph.symm_apply_eq, hψj]
  · rw [← hH, Homeomorph.apply_symm_apply]

/-- A homeomorphism of the sphere that carries one tube to another, up to a homeomorphism of the
solid torus keeping its open part, carries exterior to exterior. -/
private theorem mem_knotExterior_iff_of_tube {τ τ' : SolidTorus → SphereThree}
    (H : SphereThree ≃ₜ SphereThree) (σ : SolidTorus ≃ₜ SolidTorus)
    (hσo : ∀ p, σ p ∈ SolidTorus.openPart ↔ p ∈ SolidTorus.openPart)
    (hH : ∀ p, H (τ p) = τ' (σ p)) (x : SphereThree) :
    x ∈ knotExterior τ ↔ H x ∈ knotExterior τ' := by
  simp only [tubeExterior, mem_compl_iff, mem_iUnion, exists_const]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨σ p, (hσo p).2 hp, (hH p).symm⟩
  · rintro ⟨q, hq, e⟩
    refine ⟨σ.symm q, (hσo _).1 (by rwa [σ.apply_symm_apply]), H.injective ?_⟩
    rw [hH, σ.apply_symm_apply, e]

/-- Two smooth tubes about one core have homeomorphic exteriors. -/
theorem nonempty_homeomorph_knotExterior_of_smooth {τ τ' : SolidTorus → SphereThree}
    (hs : IsSmoothTube τ) (hs' : IsSmoothTube τ') (hK : tubeCore τ' = tubeCore τ) :
    Nonempty (knotExterior τ ≃ₜ knotExterior τ') := by
  obtain ⟨f, hf, hfs, hfd, hfτ⟩ := hs
  obtain ⟨f', hf', hfs', hfd', hfτ'⟩ := hs'
  have hcore : range (fun z => f' (z, 0)) = range (fun z => f (z, 0)) := by
    convert hK using 1 <;> simp [tubeCore, SolidTorus.core, Function.comp_def, hfτ, hfτ']
  obtain ⟨j, r, B, δ, hjn, hjc, hδ, hδ1, hr, hrj⟩ :=
    exists_homeomorph_transition_twist hf hf' hfs hfd hfs' hfd' hcore
  obtain ⟨H, hH⟩ := exists_homeomorph_tube_of_transition ⟨f, hf, hfτ⟩ ⟨f', hf', hfτ'⟩ hf hfτ hfτ'
    hjn hjc hδ hδ1 hr hrj
  exact ⟨H.subtype (mem_knotExterior_iff_of_tube H (restrictSolidTorus j hjn).symm
    (fun p => by rw [← restrictSolidTorus_mem_openPart j hjn, Homeomorph.apply_symm_apply])
    fun p => by rw [← hH, Homeomorph.apply_symm_apply])⟩

/-- Two smooth, orientation-preserving, Seifert-framed tubes about one core have exteriors which
are homeomorphic by a map that is the identity or the reversal of both factors in the coordinates
of the boundary tori. -/
theorem exists_homeomorph_knotExterior_eq_of_smooth {τ τ' : SolidTorus → SphereThree}
    (hτ : IsTube τ) (hτ' : IsTube τ') (ho : IsOrientationPreservingTube τ)
    (ho' : IsOrientationPreservingTube τ') (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ')
    (hK : tubeCore τ' = tubeCore τ) (hs : IsSmoothTube τ) (hs' : IsSmoothTube τ') :
    ∃ (e : knotExterior τ ≃ₜ knotExterior τ') (ψ : Torus ≃ₜ Torus),
      (ψ = Homeomorph.refl _ ∨ ψ = Homeomorph.inv Torus) ∧
      ∀ t, hτ'.isTubeFamily.boundaryTorus () (ψ t) =
        e (hτ.isTubeFamily.boundaryTorus () t) := by
  obtain ⟨H, σ, ψ, hψ, hσo, hσb, hH⟩ :=
    exists_homeomorph_tube_of_smooth hτ hτ' ho ho' hS hS' hK hs hs'
  have hext := mem_knotExterior_iff_of_tube H σ hσo hH
  refine ⟨H.subtype hext, ψ, hψ, fun t => Subtype.ext ?_⟩
  show τ' (SolidTorus.boundaryMap (ψ t)) = H (τ (SolidTorus.boundaryMap t))
  rw [hH, hσb]

/-- Two smooth, orientation-preserving, Seifert-framed tubes about one core have exteriors which
are homeomorphic by a map that keeps every slope of the boundary torus. -/
theorem exists_homeomorph_knotExterior_of_smooth {τ τ' : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hτ' : IsTube τ') (ho : IsOrientationPreservingTube τ)
    (ho' : IsOrientationPreservingTube τ') (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ')
    (hK : tubeCore τ' = tubeCore τ) (hs : IsSmoothTube τ) (hs' : IsSmoothTube τ') :
    ∃ (e : knotExterior τ ≃ₜ knotExterior τ') (ψ : Torus ≃ₜ Torus),
      (∀ (r : OnePoint ℚ) C, (Slope.ofRat r).IsRepresentedBy C →
        (Slope.ofRat r).IsRepresentedBy (ψ '' C)) ∧
      ∀ t, hτ'.isTubeFamily.boundaryTorus () (ψ t) =
        e (hτ.isTubeFamily.boundaryTorus () t) := by
  obtain ⟨e, ψ, hψ, he⟩ :=
    exists_homeomorph_knotExterior_eq_of_smooth hτ hτ' ho ho' hS hS' hK hs hs'
  refine ⟨e, ψ, fun r C hC => ?_, he⟩
  rcases hψ with rfl | rfl
  · simpa using hC
  · exact hC.inv

end Canon

end
