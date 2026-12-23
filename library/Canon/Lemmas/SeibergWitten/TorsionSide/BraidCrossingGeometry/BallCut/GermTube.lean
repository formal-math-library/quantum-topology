/-
A tube matching given coordinates near finitely many points of a link.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Surface.PlaneIsotopy
import Mathlib.Analysis.Complex.Basic

/-!
# Tubes with prescribed germs

Near finitely many points of a link let oriented coordinates be given, each carrying its axis onto
the link at constant positive speed.  A push supported in small balls about the points, which
fixes the link, moves any oriented tube to one in whose coordinates the given ones are homotheties
about the points: round balls of the given coordinates are round balls of the new tube.

A germ at the origin of `ℝ × ℂ` which fixes the axis is joined to the identity through such germs
by the affine family of its first coordinate and its displacement, and a linear path of the block
of its differential across the axis.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_supportedFamily_germ`: an orientation-preserving germ
  fixing the axis is the end of a family with small support fixing the axis.
* `SeibergWitten.TorsionSide.BallCut.exists_germTube`: the tube.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Knot Module

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The determinant of an endomorphism of `ℝ × ℂ` which fixes the axis is that of the block
across the axis. -/
theorem det_block_eq (D : ℝ × ℂ →L[ℝ] ℝ × ℂ) (hD : D (1, 0) = (1, 0)) :
    LinearMap.det (((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
      (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.det (D : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) := by
  rw [Manifold3.det_eq_det_matrix, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
    Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, hD]

/-- **Germs fixing the axis.**  A map which is smooth near the origin, fixes the axis there and
has positive Jacobian at the origin is near it the end of a family which is supported in a given
ball and fixes the axis. -/
theorem exists_supportedFamily_germ {f : ℝ × ℂ → ℝ × ℂ} {W : Set (ℝ × ℂ)} (hW : IsOpen W)
    (hW0 : (0 : ℝ × ℂ) ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (haxis : ∀ᶠ x : ℝ in 𝓝 0, f (x, 0) = (x, 0)) (hdet : 0 < (fderiv ℝ f 0).det) {R : ℝ}
    (hR : 0 < R) :
    ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ, Manifold.IsSupportedFamily (ball 0 R) Θ ∧
      (∀ x : ℝ, Θ 1 (x, 0) = (x, 0)) ∧ Θ 1 =ᶠ[𝓝 0] f := by
  obtain ⟨η, hη, hfix⟩ := Metric.eventually_nhds_iff_ball.1 haxis
  have hf0 : f 0 = 0 := hfix 0 (mem_ball_self hη)
  set W' := W ∩ ball (0 : ℝ × ℂ) η with hW'
  have hW'o : IsOpen W' := hW.inter isOpen_ball
  set D := fderiv ℝ f 0 with hDdef
  have hfd : HasFDerivAt f D 0 :=
    ((hf.contDiffAt (hW.mem_nhds hW0)).differentiableAt (by simp)).hasFDerivAt
  -- the differential fixes the axis
  have hDl : ∀ x : ℝ, D (x, 0) = (x, 0) := by
    have h1 : HasFDerivAt (fun x : ℝ => f (x, 0))
        (D.comp (ContinuousLinearMap.inl ℝ ℝ ℂ)) 0 :=
      HasFDerivAt.comp (f := ContinuousLinearMap.inl ℝ ℝ ℂ) 0 (by rwa [map_zero])
        (ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt
    have h2 : HasFDerivAt (fun x : ℝ => f (x, 0)) (ContinuousLinearMap.inl ℝ ℝ ℂ) 0 :=
      (ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt.congr_of_eventuallyEq
        (by filter_upwards [haxis] with x hx using hx)
    exact fun x => congrArg (fun T : ℝ →L[ℝ] ℝ × ℂ => T x) (h1.unique h2)
  set A₁ : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) with hA₁
  have hA₁det : 0 < LinearMap.det (A₁ : ℂ →ₗ[ℝ] ℂ) := by
    rw [hA₁, det_block_eq D (hDl 1)]
    exact hdet
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family A₁ hA₁det
  let F : ℝ → ℝ × ℂ → ℝ × ℂ := fun s y =>
    (s * (f y).1 + (1 - s) * y.1, A (1 - s) y.2 + s • ((f y).2 - A₁ y.2))
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ W') := by
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => p.1) (univ ×ˢ W') := contDiff_fst.contDiffOn
    have hy : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => p.2) (univ ×ˢ W') := contDiff_snd.contDiffOn
    have hfy : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => f p.2) (univ ×ˢ W') :=
      hf.comp hy fun p hp => hp.2.1
    exact ((hs.mul hfy.fst).add ((contDiffOn_const.sub hs).mul hy.fst)).prodMk
      ((hAs.comp_contDiffOn ((contDiffOn_const.sub hs).prodMk hy.snd)).add
        (hs.smul (hfy.snd.sub (A₁.contDiff.comp_contDiffOn hy.snd))))
  have hF0 : ∀ y ∈ W', F 0 y = y := fun y _ => by
    simp [F, hA1]
  have hFaxis : ∀ (s : ℝ), ∀ y ∈ {y : ℝ × ℂ | y.2 = 0} ∩ W', F s y = y := fun s y hy => by
    obtain ⟨x, w⟩ := y
    obtain ⟨(rfl : w = 0), -, hx⟩ := hy
    have e : f (x, 0) = (x, 0) := hfix x (by
      simpa [mem_ball_zero_iff, Prod.norm_def] using hx)
    simp only [F, e, map_zero, sub_zero, smul_zero, add_zero, Prod.mk.injEq, and_true]
    ring
  have hFd : ∀ s : ℝ, Function.Bijective (fderiv ℝ (F s) 0) := fun s => by
    have hsnd : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) 0 :=
      hasFDerivAt_snd
    have h : HasFDerivAt (F s)
        ((s • ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp D) +
          (1 - s) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((A (1 - s)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
            s • ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp D -
              A₁.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) 0 :=
      ((hfd.fst.const_smul s).add (hasFDerivAt_fst.const_smul (1 - s))).prodMk
        (((A (1 - s)).hasFDerivAt.comp 0 hsnd).add
          ((hfd.snd.sub (A₁.hasFDerivAt.comp 0 hsnd)).const_smul s))
    rw [h.fderiv]
    have hinj : ∀ v : ℝ × ℂ, ((s • ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp D) +
          (1 - s) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((A (1 - s)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
            s • ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp D -
              A₁.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) v = 0 → v = 0 := by
      rintro ⟨x, w⟩ hv
      simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, add_apply,
        smul_apply, ContinuousLinearMap.comp_apply,
        sub_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] at hv
      have e : D (x, w) = (x, 0) + D (0, w) := by
        rw [← hDl x, ← map_add]
        simp
      have ew : (D (x, w)).2 = A₁ w := by
        rw [e]
        simp [A₁]
      have hw : w = 0 := by
        have h2 := hv.2
        rw [ew, sub_self, smul_zero, add_zero] at h2
        have hb := (((A (1 - s)).toContinuousLinearEquivOfDetNeZero (hA _).ne')).injective
        exact hb (h2.trans (map_zero _).symm)
      subst hw
      have h1 := hv.1
      rw [hDl] at h1
      simp only [smul_eq_mul] at h1
      exact Prod.ext (show x = 0 by linear_combination h1) rfl
    have hi := (injective_iff_map_eq_zero _).2 hinj
    exact ⟨hi, LinearMap.surjective_of_injective hi⟩
  have h0s : ∀ s, F s 0 = 0 := fun s => hFaxis s 0 ⟨rfl, hW0, mem_ball_self hη⟩
  obtain ⟨Θ, τ, hΘ, -, -, hΘA, -, -, hτ, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (K := {(0 : ℝ × ℂ)}) (V := ∅)
      isCompact_singleton hW'o (singleton_subset_iff.2 ⟨hW0, mem_ball_self hη⟩) hF hF0
      (isOpen_ball (x := (0 : ℝ × ℂ)) (ε := R)) isOpen_empty (fun _ _ hy => hy.1.elim)
      (fun _ _ => injOn_singleton _ _) (fun s _ y hy => (mem_singleton_iff.1 hy) ▸ hFd s)
      (fun s _ y hy => Or.inl (by
        rw [mem_singleton_iff.1 hy, h0s]
        exact mem_ball_self hR))
      (A₀ := {y : ℝ × ℂ | y.2 = 0}) (isClosed_eq continuous_snd continuous_const)
      (fun s _ => hFaxis s) (fun s _ y hy _ => by rw [mem_singleton_iff.1 hy]; rfl)
  refine ⟨Θ, hΘ, fun x => hΘA 1 _ rfl, ?_⟩
  rw [nhdsSet_singleton] at hag
  filter_upwards [hag] with y hy
  rw [hy 1, hτ]
  simp [F, hA0]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M}

/-- **One point.**  Coordinates at a point of a link are, up to a homothety, those of a tube
followed by a push which is supported in a small ball and fixes the link. -/
theorem exists_isPush_germ (T₀ : Tube L) (hT₀ : T₀.PreservesOrientation o) {e : ℝ × ℂ → M}
    {i : Fin n} {a s : ℝ} (hs : 0 < s) (he : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ e 0)
    (hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o e 0)
    (haxis : ∀ᶠ x : ℝ in 𝓝 0, e (x, 0) = L i (a + s * x)) {R : ℝ} (hR : 0 < R)
    (hRπ : R ≤ Real.pi) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Manifold.IsPush o ((fun y : ℝ × ℂ => T₀ i ((a, 0) + y)) '' ball 0 R) Φ ∧
      (∀ j t, Φ (L j t) = L j t) ∧
      ∀ᶠ y in 𝓝 (0 : ℝ × ℂ), Φ (T₀ i ((a, 0) + y)) = e (s⁻¹ • y) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  set oE := Manifold3.stdOrientationRealComplex with hoE
  set q : ℝ × ℂ → M := fun y => T₀ i ((a, 0) + y) with hqdef
  have hqs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q :=
    (T₀.contMDiff_self i).comp (contDiff_const.add contDiff_id).contMDiff
  have hqor : ∀ y, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) oE).PreservesAt o q y := fun y =>
    Manifold.Orientation.PreservesAt.comp (g := T₀ i) (f := fun y => ((a, 0) : ℝ × ℂ) + y)
      (hT₀ i _) (Manifold.Orientation.preservesAt_ofModel_of_det_pos oE (by
        rw [fderiv_const_add, fderiv_fun_id]
        simp [ContinuousLinearMap.det]))
      (((T₀.contMDiff_self i) _).mdifferentiableAt (by simp))
      ((contDiff_const.add contDiff_id).contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
  have hqld : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q 0 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hqs.contMDiffAt) (by
        obtain ⟨A, hA, -⟩ := hqor 0
        rw [show (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) q 0 : _ → _) = A from funext fun v => (hA v).symm]
        exact A.bijective)
  obtain ⟨Φq, h0q, hΦq⟩ := hqld
  obtain ⟨Φe, h0e, hΦe⟩ := he
  have hq0 : q 0 = L i a := by
    simp [q, T₀.core]
  have he0 : e 0 = L i a := by
    simpa [Prod.mk_zero_zero] using haxis.self_of_nhds
  -- the germ
  set h : ℝ × ℂ → M := fun y => e (s⁻¹ • y) with hhdef
  have hsc : Continuous fun y : ℝ × ℂ => s⁻¹ • y := continuous_const_smul _
  set W : Set (ℝ × ℂ) := (fun y : ℝ × ℂ => s⁻¹ • y) ⁻¹' (Φe.source ∩ Φe ⁻¹' Φq.target) with hWdef
  have hWo : IsOpen W :=
    (Φe.toOpenPartialHomeomorph.isOpen_inter_preimage Φq.open_target).preimage hsc
  have hW0 : (0 : ℝ × ℂ) ∈ W := by
    show s⁻¹ • (0 : ℝ × ℂ) ∈ Φe.source ∩ Φe ⁻¹' Φq.target
    rw [smul_zero]
    refine ⟨h0e, ?_⟩
    show Φe 0 ∈ Φq.target
    rw [← hΦe h0e, he0, ← hq0, hΦq h0q]
    exact Φq.map_source h0q
  set f : ℝ × ℂ → ℝ × ℂ := fun y => Φq.symm (Φe (s⁻¹ • y)) with hfdef
  have hf : ContDiffOn ℝ ∞ f W := by
    refine contMDiffOn_iff_contDiffOn.1 (Φq.symm.contMDiffOn.comp (Φe.contMDiffOn.comp
      (contDiff_id.const_smul s⁻¹).contMDiff.contMDiffOn fun y hy => hy.1) fun y hy => hy.2)
  have hqf : ∀ y ∈ W, q (f y) = h y := fun y hy => by
    have h1 : Φe (s⁻¹ • y) ∈ Φq.target := hy.2
    show q (Φq.symm (Φe (s⁻¹ • y))) = e (s⁻¹ • y)
    refine (hΦq (Φq.toPartialEquiv.map_target h1)).trans ?_
    exact (Φq.toPartialEquiv.right_inv h1).trans (hΦe hy.1).symm
  have hfq : ∀ᶠ y in 𝓝 (0 : ℝ × ℂ), Φq.symm (q y) = y := by
    filter_upwards [Φq.open_source.mem_nhds h0q] with y hy
    rw [hΦq hy]
    exact Φq.toPartialEquiv.left_inv hy
  have haxis' : ∀ᶠ x : ℝ in 𝓝 0, f (x, 0) = (x, 0) := by
    have t1 : Tendsto (fun x : ℝ => s⁻¹ * x) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)
    have t2 : Tendsto (fun x : ℝ => ((x, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto' 0 0 rfl
    filter_upwards [t1.eventually haxis, t2.eventually (hWo.mem_nhds hW0), t2.eventually hfq]
      with x hx hxW hxq
    have e1 : q (x, 0) = e (s⁻¹ • ((x, 0) : ℝ × ℂ)) := by
      rw [Prod.smul_mk, smul_eq_mul, smul_zero, hx, mul_inv_cancel_left₀ hs.ne']
      simp [q, T₀.core]
    show Φq.symm (Φe (s⁻¹ • ((x, 0) : ℝ × ℂ))) = (x, 0)
    rw [← hΦe hxW.1, ← e1]
    exact hxq
  have hf0 : f 0 = 0 := haxis'.self_of_nhds
  have hdet : 0 < (fderiv ℝ f 0).det := by
    have hlin : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) oE).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) oE) (fun y : ℝ × ℂ => s⁻¹ • y) 0 :=
      Manifold.Orientation.preservesAt_ofModel_of_det_pos oE (by
        rw [show (fun y : ℝ × ℂ => s⁻¹ • y) = ⇑(s⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℂ)) from rfl,
          ContinuousLinearMap.fderiv]
        simp [ContinuousLinearMap.det, LinearMap.det_smul, hs])
    have hh : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) oE).PreservesAt o h 0 :=
      Manifold.Orientation.PreservesAt.comp (g := e) (f := fun y : ℝ × ℂ => s⁻¹ • y)
        (by rwa [smul_zero]) hlin
        (by
          rw [smul_zero]
          exact (IsLocalDiffeomorphAt.mdifferentiableAt ⟨Φe, h0e, hΦe⟩ (by simp)))
        ((contDiff_id.const_smul s⁻¹).contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    have hqf' : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) oE).PreservesAt o (q ∘ f) 0 :=
      hh.congr_of_eventuallyEq (by
        filter_upwards [hWo.mem_nhds hW0] with y hy using (hqf y hy).symm)
    have hpres : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) oE).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) oE) f 0 :=
      (hqor (f 0)).of_comp_left hqf' (hqs.mdifferentiableAt (by simp))
        (((hf.contDiffAt (hWo.mem_nhds hW0)).differentiableAt (by simp)).mdifferentiableAt)
    rcases (Manifold.exists_linearEquiv_mfderiv_map_eq_iff f 0 oE oE).1 hpres with hd | hd
    · exact hd.1
    · exact absurd hd.2 (Module.Ray.ne_neg_self oE)
  obtain ⟨Θ, hΘ, hΘaxis, hΘf⟩ := exists_supportedFamily_germ hWo hW0 hf haxis' hdet hR
  have hinjq : InjOn q (ball 0 R) := by
    intro y hy y' hy' hyy
    have h1 : ∀ z ∈ ball (0 : ℝ × ℂ) R,
        ((a, 0) : ℝ × ℂ) + z ∈ Ioo (a - Real.pi) (a + Real.pi) ×ˢ (univ : Set ℂ) := fun z hz => by
      have hz1 : |z.1| < R :=
        (norm_fst_le z).trans_lt (mem_ball_zero_iff.1 hz)
      obtain ⟨ha, hb⟩ := abs_lt.1 hz1
      exact ⟨⟨show a - Real.pi < a + z.1 by linarith, show a + z.1 < a + Real.pi by linarith⟩,
        mem_univ _⟩
    exact add_left_cancel (T₀.injOn_Ioo_prod_univ i (by linarith) (h1 y hy) (h1 y' hy') hyy)
  obtain ⟨Φ, hΦ, hΦq'⟩ := hΘ.exists_isPush oE isOpen_ball hqs.contMDiffOn
    (fun z _ => hqor z) hinjq
  refine ⟨Φ, hΦ, fun j t => ?_, ?_⟩
  · by_cases hjt : L j t ∈ q '' ball 0 R
    · obtain ⟨⟨x, w⟩, hy, hyL⟩ := hjt
      rw [← T₀.core j t] at hyL
      obtain ⟨-, hw, -⟩ := T₀.injective (s := a + x) (w := 0 + w) hyL
      have hw' : w = 0 := by simpa using hw
      subst hw'
      rw [← T₀.core j t, ← hyL]
      show Φ (q (x, 0)) = q (x, 0)
      rw [hΦq' _ hy, hΘaxis x]
    · exact hΦ.eq_of_notMem hjt
  · filter_upwards [hWo.mem_nhds hW0, hΘf, isOpen_ball.mem_nhds (mem_ball_self hR)]
      with y hyW hy hyR
    rw [show T₀ i ((a, 0) + y) = q y from rfl, hΦq' y hyR, hy, hqf y hyW]

/-- A number which is no multiple of a positive period keeps a distance from all of them. -/
theorem eventually_le_abs_sub {c P : ℝ} (hP : 0 < P) (h : ∀ z : ℤ, c ≠ z * P) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z : ℤ, 2 * ρ ≤ |c - z * P| := by
  have h1 : (⌊c / P⌋ : ℝ) * P < c :=
    lt_of_le_of_ne ((le_div_iff₀ hP).1 (Int.floor_le _)) (Ne.symm (h _))
  have h2 : c < ((⌊c / P⌋ : ℝ) + 1) * P := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one _)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) <
      min (c - ⌊c / P⌋ * P) (((⌊c / P⌋ : ℝ) + 1) * P - c) / 2 from
    half_pos (lt_min (sub_pos.2 h1) (sub_pos.2 h2)))] with ρ hρ z
  have hρ' : 2 * ρ < min (c - ⌊c / P⌋ * P) (((⌊c / P⌋ : ℝ) + 1) * P - c) := by
    linarith [hρ.2]
  obtain ⟨hρ1, hρ2⟩ := lt_min_iff.1 hρ'
  rcases le_or_gt z ⌊c / P⌋ with hz | hz
  · have : (z : ℝ) * P ≤ ⌊c / P⌋ * P :=
      mul_le_mul_of_nonneg_right (Int.cast_le.2 hz) hP.le
    exact le_abs.2 (Or.inl (by linarith))
  · have hz' : (⌊c / P⌋ : ℝ) + 1 ≤ z := by exact_mod_cast hz
    have : ((⌊c / P⌋ : ℝ) + 1) * P ≤ z * P := mul_le_mul_of_nonneg_right hz' hP.le
    exact le_abs.2 (Or.inr (by linarith))

/-- **A tube with prescribed germs.**  Oriented coordinates at finitely many separated points of
a link, each carrying the axis onto the link at constant positive speed `s k`, agree on small
balls, after the homothety of factor `s k`, with the coordinates of one oriented tube. -/
theorem exists_germTube (T₀ : Tube L) (hT₀ : T₀.PreservesOrientation o) {r : ℕ}
    (e : Fin r → ℝ × ℂ → M) (comp : Fin r → Fin n) (base s : Fin r → ℝ) (hs : ∀ k, 0 < s k)
    (he : ∀ k, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (e k) 0)
    (hor : ∀ k, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (e k) 0)
    (hsep : ∀ j k, j ≠ k → comp j ≠ comp k ∨ ∀ z : ℤ, base j - base k ≠ z * (2 * Real.pi))
    (haxis : ∀ k, ∀ᶠ x : ℝ in 𝓝 0, e k (x, 0) = L (comp k) (base k + s k * x)) :
    ∃ T : Tube L, T.PreservesOrientation o ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ k, ∀ X : ℝ × ℂ,
      ‖X‖ ≤ 4 → e k (δ • X) = T (comp k) (base k + s k * δ * X.1, (s k * δ) • X.2) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  -- separated balls
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < Real.pi ∧ ∀ j k, j ≠ k → comp j = comp k →
      ∀ z : ℤ, 2 * ρ ≤ |base j - base k - z * (2 * Real.pi)| := by
    refine (eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun ρ hρ => hρ.2).and
      (eventually_all.2 fun j => eventually_all.2 fun k => ?_)
    by_cases h : j ≠ k ∧ comp j = comp k
    · filter_upwards [eventually_le_abs_sub Real.two_pi_pos
        ((hsep j k h.1).resolve_left (not_not.2 h.2))] with ρ hρ _ _ using hρ
    · exact Eventually.of_forall fun ρ h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨ρ, ⟨hρπ, hρsep⟩, hρ⟩ := (hev.and self_mem_nhdsWithin).exists
  choose Φ hΦ hΦL hΦe using fun k => exists_isPush_germ T₀ hT₀ (hs k) (he k) (hor k) (haxis k)
    (show (0 : ℝ) < ρ from hρ) hρπ.le
  have hdisj : Pairwise fun j k =>
      Disjoint ((fun y : ℝ × ℂ => T₀ (comp j) ((base j, 0) + y)) '' ball 0 ρ)
        ((fun y : ℝ × ℂ => T₀ (comp k) ((base k, 0) + y)) '' ball 0 ρ) := fun j k hjk => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨x, w⟩, hy, rfl⟩ ⟨⟨x', w'⟩, hy', hyy⟩
    obtain ⟨hc, -, z, hz⟩ := T₀.injective hyy
    have hx : |x| < ρ := (norm_fst_le ((x, w) : ℝ × ℂ)).trans_lt (mem_ball_zero_iff.1 hy)
    have hx' : |x'| < ρ := (norm_fst_le ((x', w') : ℝ × ℂ)).trans_lt (mem_ball_zero_iff.1 hy')
    have := hρsep j k hjk hc.symm (-z)
    have e1 : base j - base k - ((-z : ℤ) : ℝ) * (2 * Real.pi) = x' - x := by
      push_cast
      linarith
    rw [e1] at this
    linarith [abs_sub x' x]
  obtain ⟨Ψ, hΨ, hΨon, hΨoff⟩ := Manifold.exists_isPush_pieces hΦ hdisj
  have hΨL : ∀ i t, L i t = L.mapDiffeo Ψ i t := fun i t => by
    show L i t = Ψ (L i t)
    by_cases h : ∃ k, L i t ∈ (fun y : ℝ × ℂ => T₀ (comp k) ((base k, 0) + y)) '' ball 0 ρ
    · obtain ⟨k, hk⟩ := h
      rw [hΨon k _ hk, hΦL]
    · push Not at h
      rw [hΨoff _ h]
  refine ⟨(T₀.mapDiffeo Ψ).copy L hΨL, hT₀.mapDiffeo hΨ.preserves, ?_⟩
  have hgerm : ∀ k, ∀ᶠ y in 𝓝 (0 : ℝ × ℂ),
      Ψ (T₀ (comp k) ((base k, 0) + y)) = e k ((s k)⁻¹ • y) := fun k => by
    filter_upwards [hΦe k, ball_mem_nhds 0 (show (0 : ℝ) < ρ from hρ)] with y hy hyρ
    rw [hΨon k _ (mem_image_of_mem _ hyρ), hy]
  have hδ : ∀ k, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ δ ∈ Ioc 0 d, ∀ X : ℝ × ℂ, ‖X‖ ≤ 4 →
      e k (δ • X) = Ψ (T₀ (comp k) (base k + s k * δ * X.1, (s k * δ) • X.2)) := fun k => by
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.1 (hgerm k)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / (5 * s k) from
      div_pos hε (mul_pos (by norm_num) (hs k)))] with d hd δ hδ X hX
    have hsd : 0 ≤ s k * δ := mul_nonneg (hs k).le hδ.1.le
    have h1 : s k * δ * 5 < ε := by
      have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 5) (hs k))).1 (hδ.2.trans_lt hd.2)
      linarith
    have h2 : (s k * δ) • X ∈ ball (0 : ℝ × ℂ) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hsd]
      nlinarith
    have h3 := hε' _ h2
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (hs k).ne', one_mul] at h3
    rw [← h3]
    congr 2
    ext <;> simp
  obtain ⟨δ₀, hδ₀, hpos⟩ := ((eventually_all.2 hδ).and self_mem_nhdsWithin).exists
  exact ⟨δ₀, hpos, fun δ hδ' k X hX => hδ₀ k δ hδ' X hX⟩

end SeibergWitten.TorsionSide.BallCut

end
