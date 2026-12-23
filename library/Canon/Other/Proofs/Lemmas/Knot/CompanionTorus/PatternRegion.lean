import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The region between a pattern tube and the boundary of its solid torus

A tube smoothly embedded in the open solid torus cuts out of the closed solid torus a compact
3-manifold with boundary: the closed solid torus without the open tube of radius one, whose
boundary consists of the two tori. Half-space charts are made from polar coordinates.

## Main definitions

* `Canon.CompanionTorus.patternRegion`: the region.

## Main results

* `Canon.CompanionTorus.IsPatternTube.exists_isManifold_patternRegion`:
  its manifold structure and boundary.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon

namespace CompanionTorus

/-- The model of the open solid torus `S¹ × ℂ`. -/
abbrev tubeModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- A smooth pattern tube: a smooth embedding of `S¹ × ℂ` with injective differentials in the open
solid torus. -/
structure IsPatternTube (f : Circle × ℂ → Circle × ℂ) : Prop where
  isOpenEmbedding : IsOpenEmbedding f
  contMDiff : ContMDiff tubeModel tubeModel ∞ f
  injective_mfderiv : ∀ p, Injective (mfderiv tubeModel tubeModel f p)
  norm_lt : ∀ p, ‖(f p).2‖ < 1

/-- The closed solid torus without the open tube of radius one. -/
def patternRegion (f : Circle × ℂ → Circle × ℂ) : Set (Circle × ℂ) :=
  {p | ‖p.2‖ ≤ 1} \ f '' (univ ×ˢ ball 0 1)

variable {f : Circle × ℂ → Circle × ℂ}

theorem IsPatternTube.isLocalDiffeomorph (hf : IsPatternTube f) :
    IsLocalDiffeomorph tubeModel tubeModel ∞ f :=
  isLocalDiffeomorph_of_bijective_mfderiv hf.contMDiff fun p => by
    let L : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv tubeModel tubeModel f p
    exact ⟨hf.injective_mfderiv p,
      (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (hf.injective_mfderiv p)⟩

theorem IsPatternTube.isClosed_image_closedBall (hf : IsPatternTube f) (r : ℝ) :
    IsClosed (f '' (univ ×ˢ closedBall 0 r)) :=
  ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.isOpenEmbedding.continuous).isClosed

theorem IsPatternTube.isCompact_patternRegion (hf : IsPatternTube f) :
    IsCompact (patternRegion f) := by
  have hV : IsCompact {p : Circle × ℂ | ‖p.2‖ ≤ 1} := by
    convert (isCompact_univ (X := Circle)).prod (isCompact_closedBall (0 : ℂ) 1) using 1
    ext p
    simp
  exact hV.diff (hf.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball))

/-- The complex exponential is a local diffeomorphism of the plane. -/
theorem isLocalDiffeomorph_cexp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.exp :=
  isLocalDiffeomorph_of_bijective_mfderiv Complex.contDiff_exp.contMDiff fun z => by
    rw [mfderiv_eq_fderiv]
    have e : ⇑(fderiv ℝ Complex.exp z) = fun a => Complex.exp z * a := by
      rw [((Complex.hasDerivAt_exp z).complexToReal_fderiv).fderiv]
      rfl
    show Bijective ⇑(fderiv ℝ Complex.exp z)
    rw [e]
    exact (Equiv.mulLeft₀ _ (Complex.exp_ne_zero z)).bijective

/-- Three coordinates as an angle and a complex number, the first coordinate moved by `a` and
scaled by `ε`. -/
def tubeCoordinate (ε : ℝ) (hε : ε ≠ 0) (a : ℂ) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℂ)⟯ ℝ × ℂ where
  toFun v := (v 1, a + (((ε * v 0 : ℝ) : ℂ) + ((v 2 : ℝ) : ℂ) * Complex.I))
  invFun q := !₂[(q.2 - a).re / ε, q.1, (q.2 - a).im]
  left_inv v := by
    ext i
    fin_cases i <;> simp [hε]
  right_inv q := by
    refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp [mul_div_cancel₀ _ hε]
  contMDiff_toFun := by
    refine ContMDiff.prodMk ?_ ?_
    · exact (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
    · have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
          a + (((ε * v 0 : ℝ) : ℂ) + ((v 2 : ℝ) : ℂ) * Complex.I) :=
        contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
          (by fun_prop : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 0))).add
          ((Complex.ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const))
      exact h.contMDiff
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
        (!₂[(q.2 - a).re / ε, q.1, (q.2 - a).im] : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_euclidean.2 fun i => ?_
    exact h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
    fin_cases i
    · simpa using (Complex.reCLM.contDiff.comp (contDiff_snd.sub contDiff_const)).div_const ε
    · simpa using contDiff_fst
    · simpa [comp_def] using Complex.imCLM.contDiff.comp
        ((contDiff_snd (E := ℝ) (F := ℂ)).sub (contDiff_const (c := a)))

@[simp] theorem tubeCoordinate_apply (ε : ℝ) (hε : ε ≠ 0) (a : ℂ) (v : EuclideanSpace ℝ (Fin 3)) :
    tubeCoordinate ε hε a v = (v 1, a + (((ε * v 0 : ℝ) : ℂ) + ((v 2 : ℝ) : ℂ) * Complex.I)) :=
  rfl

/-- Coordinates of a piece of `S¹ × ℂ`: the first is radial. -/
theorem exists_halfChart_of_localDiffeomorph {P : EuclideanSpace ℝ (Fin 3) → Circle × ℂ}
    (hP : IsLocalDiffeomorph (𝓡 3) tubeModel ∞ P) (v : EuclideanSpace ℝ (Fin 3))
    {O : Set (Circle × ℂ)} (hO : IsOpen O) (hv : P v ∈ O) {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : IsOpen V) (hvV : v ∈ V) {L : Set (Circle × ℂ)}
    (hiff : ∀ w ∈ V, P w ∈ O → (P w ∈ L ↔ 0 ≤ w 0)) :
    ∃ e : OpenPartialHomeomorph (Circle × ℂ) (EuclideanSpace ℝ (Fin 3)), P v ∈ e.source ∧
      ContMDiffOn tubeModel (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) tubeModel ∞ e.symm e.target ∧
      ∀ y ∈ e.source, y ∈ L ↔ 0 ≤ e y 0 := by
  set φ := (hP v).localInverse
  set e₀ := φ.toOpenPartialHomeomorph
  have hW : IsOpen (e₀.source ∩ e₀ ⁻¹' V) :=
    e₀.continuousOn.isOpen_inter_preimage e₀.open_source hV
  refine ⟨e₀.restrOpen _ (hW.inter hO), ⟨(hP v).localInverse_mem_source,
    ⟨(hP v).localInverse_mem_source, ?_⟩, hv⟩, φ.contMDiffOn_toFun.mono fun y hy => hy.1,
    φ.contMDiffOn_invFun.mono fun y hy => hy.1, fun y hy => ?_⟩
  · show φ (P v) ∈ V
    rw [(hP v).localInverse_left_inv (hP v).localInverse_mem_target]
    exact hvV
  · obtain ⟨hy₁, ⟨-, hyV⟩, hyO⟩ := hy
    have hPy : P (φ y) = y := (hP v).localInverse_right_inv hy₁
    have h := hiff (φ y) hyV (hPy.symm ▸ hyO)
    rwa [hPy] at h

/-- Polar coordinates about a circle, the first coordinate times `ε` being the logarithm of the
radius. -/
def polarPoint (ε : ℝ) (hε : ε ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) : Circle × ℂ :=
  Prod.map Circle.exp Complex.exp (tubeCoordinate ε hε 0 v)

theorem isLocalDiffeomorph_polarPoint (ε : ℝ) (hε : ε ≠ 0) :
    IsLocalDiffeomorph (𝓡 3) tubeModel ∞ (polarPoint ε hε) :=
  (TQFT.isLocalDiffeomorph_circleExp.prodMap isLocalDiffeomorph_cexp).comp
    (tubeCoordinate ε hε 0).isLocalDiffeomorph

theorem norm_polarPoint (ε : ℝ) (hε : ε ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(polarPoint ε hε v).2‖ = Real.exp (ε * v 0) := by
  simp [polarPoint, Complex.norm_exp]

theorem exists_polarPoint_eq (ε : ℝ) (hε : ε ≠ 0) {p : Circle × ℂ} (hp : ‖p.2‖ = 1) :
    ∃ v, v 0 = 0 ∧ polarPoint ε hε v = p := by
  refine ⟨!₂[0, Complex.arg p.1, Complex.arg p.2], by simp, Prod.ext ?_ ?_⟩
  · simp [polarPoint, Circle.exp_arg]
  · have h := Complex.norm_mul_exp_arg_mul_I p.2
    rw [hp, Complex.ofReal_one, one_mul] at h
    simpa [polarPoint] using h

/-- The two tori bound the region. -/
theorem IsPatternTube.interior_patternRegion (hf : IsPatternTube f) :
    interior (patternRegion f) =
      {p | ‖p.2‖ < 1} \ f '' (univ ×ˢ closedBall 0 1) := by
  refine Subset.antisymm (fun p hp => ?_) (interior_maximal
    (fun p hp => ⟨(le_of_lt hp.1 : ‖p.2‖ ≤ 1),
    fun h => hp.2 (image_mono (prod_mono subset_rfl ball_subset_closedBall) h)⟩)
    ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).sdiff
      (hf.isClosed_image_closedBall 1)))
  have hp' := interior_subset hp
  have hp1 : ‖p.2‖ ≤ 1 := hp'.1
  refine ⟨show ‖p.2‖ < 1 from hp1.lt_of_ne fun h1 => ?_, fun ⟨⟨φ, w⟩, ⟨_, hw⟩, hfw⟩ => ?_⟩
  · have hc : Continuous fun t : ℝ => ((p.1, (t : ℂ) * p.2) : Circle × ℂ) := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) 1
      (show (p.1, ((1 : ℝ) : ℂ) * p.2) ∈ interior (patternRegion f) by simpa using hp)
    have h2 := (interior_subset (hball (show 1 + δ / 2 ∈ ball (1 : ℝ) δ by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith))).1
    simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, h1, mul_one] at h2
    linarith [le_abs_self (1 + δ / 2)]
  · rw [mem_closedBall_zero_iff] at hw
    have hc : Continuous fun t : ℝ => f (φ, (t : ℂ) * w) :=
      hf.isOpenEmbedding.continuous.comp (by fun_prop)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) 1
      (show f (φ, ((1 : ℝ) : ℂ) * w) ∈ interior (patternRegion f) by simpa [hfw] using hp)
    set t := max (1 / 2) (1 - δ / 2) with ht
    have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine (interior_subset (hball (show t ∈ ball (1 : ℝ) δ by
      rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]))).2 ⟨_, ⟨trivial, ?_⟩, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact (mul_le_of_le_one_right ht0.le hw).trans_lt ht1

/-- **The region is a manifold with boundary**, smoothly included, and its boundary is the outer
torus and the boundary of the tube. -/
theorem IsPatternTube.exists_isManifold_patternRegion (hf : IsPatternTube f) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) (patternRegion f),
      IsManifold (𝓡∂ 3) ∞ (patternRegion f) ∧
      ContMDiff (𝓡∂ 3) tubeModel ∞ (Subtype.val : patternRegion f → Circle × ℂ) ∧
      manifoldBoundary 3 (patternRegion f) = {x : patternRegion f |
        ‖(x : Circle × ℂ).2‖ = 1 ∨ (x : Circle × ℂ) ∈ f '' (univ ×ˢ sphere 0 1)} := by
  obtain ⟨cs, hM, hval, hint, -⟩ := exists_isManifold_of_halfCharts (I := tubeModel)
      (L := patternRegion f) (n := 3) fun x hx => by
    have hx1 : ‖x.2‖ ≤ 1 := hx.1
    rcases hx1.eq_or_lt with h1 | h1
    · obtain ⟨v, hv0, rfl⟩ := exists_polarPoint_eq (-1) (by norm_num) h1
      refine exists_halfChart_of_localDiffeomorph (isLocalDiffeomorph_polarPoint _ _) v
        (hf.isClosed_image_closedBall 1).isOpen_compl ?_ isOpen_univ trivial fun w _ hw => ?_
      · rintro ⟨p, -, hp⟩
        have := hf.norm_lt p
        rw [hp] at this
        exact this.ne h1
      · show (_ ∧ _) ↔ _
        rw [mem_ofPred_eq, norm_polarPoint, Real.exp_le_one_iff]
        refine ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, fun h' =>
          hw (image_mono (prod_mono subset_rfl ball_subset_closedBall) h')⟩⟩
    by_cases hK : x ∈ f '' (univ ×ˢ closedBall 0 1)
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hK
      have hp1 : ‖p.2‖ = 1 := by
        refine le_antisymm (mem_closedBall_zero_iff.1 hp) (not_lt.1 fun h => hx.2 ?_)
        exact ⟨p, ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩
      obtain ⟨v, hv0, rfl⟩ := exists_polarPoint_eq 1 one_ne_zero hp1
      refine exists_halfChart_of_localDiffeomorph
        (hf.isLocalDiffeomorph.comp (isLocalDiffeomorph_polarPoint _ _)) v isOpen_univ trivial
        isOpen_univ trivial fun w _ _ => ?_
      show (_ ∧ _) ↔ _
      rw [mem_ofPred_eq, comp_apply, hf.isOpenEmbedding.injective.mem_set_image]
      simp only [mem_prod, mem_univ, true_and, mem_ball_zero_iff, norm_polarPoint, one_mul,
        Real.exp_lt_one_iff, not_lt]
      exact ⟨And.right, fun h => ⟨(hf.norm_lt _).le, h⟩⟩
    · set O := {p : Circle × ℂ | ‖p.2‖ < 1} \ f '' (univ ×ˢ closedBall 0 1)
      have hO : IsOpen O :=
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).sdiff
          (hf.isClosed_image_closedBall 1)
      set P : EuclideanSpace ℝ (Fin 3) → Circle × ℂ :=
        Prod.map Circle.exp id ∘ tubeCoordinate 1 one_ne_zero (x.2 - 1)
      have hP : IsLocalDiffeomorph (𝓡 3) tubeModel ∞ P :=
        (TQFT.isLocalDiffeomorph_circleExp.prodMap
          (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph).comp
          (tubeCoordinate 1 one_ne_zero _).isLocalDiffeomorph
      have hPx : P !₂[1, Complex.arg x.1, 0] = x :=
        Prod.ext (by simp [P, Circle.exp_arg]) (by simp [P])
      have hP' := exists_halfChart_of_localDiffeomorph hP !₂[1, Complex.arg x.1, 0] hO
        (by rw [hPx]; exact ⟨h1, hK⟩) (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
        (show (0 : ℝ) < (!₂[1, Complex.arg x.1, 0] : EuclideanSpace ℝ (Fin 3)) 0 by simp)
        (L := patternRegion f) fun w (hw : 0 < w 0) hwO => iff_of_true
          ⟨(le_of_lt hwO.1 : ‖(P w).2‖ ≤ 1), fun h =>
            hwO.2 (image_mono (prod_mono subset_rfl ball_subset_closedBall) h)⟩
          hw.le
      rwa [hPx] at hP'
  refine ⟨cs, hM, hval, ?_⟩
  rw [manifoldBoundary_eq_boundary, ← ModelWithCorners.compl_interior]
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq]
  rw [show x ∈ (𝓡∂ 3).interior (patternRegion f) ↔ (x : Circle × ℂ) ∈ interior (patternRegion f)
    from hint x, hf.interior_patternRegion, Set.mem_sdiff, not_and, not_not, mem_ofPred_eq]
  constructor
  · intro h
    rcases (show ‖(x : Circle × ℂ).2‖ ≤ 1 from x.2.1).lt_or_eq with h1 | h1
    · obtain ⟨p, ⟨-, hp⟩, hpx⟩ := h h1
      refine Or.inr ⟨p, ⟨trivial, mem_sphere_zero_iff_norm.2 (le_antisymm
        (mem_closedBall_zero_iff.1 hp) (not_lt.1 fun h' => x.2.2 ?_))⟩, hpx⟩
      exact ⟨p, ⟨trivial, mem_ball_zero_iff.2 h'⟩, hpx⟩
    · exact Or.inl h1
  · rintro (h1 | h1) h2
    · exact absurd h1 h2.ne
    · exact image_mono (prod_mono subset_rfl sphere_subset_closedBall) h1

end CompanionTorus

end Canon

end
