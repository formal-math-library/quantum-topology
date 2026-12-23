/-
An embedded circle of a regular level that is null in a side bounds a proper disc there.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.RegularBand
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.DehnSurgeryManifold
import Mathlib.Analysis.Calculus.Implicit
import Canon.Manifold3.DehnLemma.Proofs

/-!
# Discs of the sides of a regular level

A side of a regular level of a smooth function on a three-manifold is a manifold bounded by the
level. So, by Dehn's lemma, an embedded circle of the level that is null-homotopic in the side
bounds an embedded disc there, and this becomes proper when it is pushed off the level along a
flow and joined to the circle by the flow lines.

## Main results

* `Manifold3.SeifertIsotopy.exists_chartedSpace_side`: the side is a manifold, the level its
  boundary.
* `Manifold3.SeifertIsotopy.exists_isProperDiscRel_of_nullhomotopic`: the disc.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The closed half-space as a plane times a half-line. -/
def halfSpaceSplit : ℂ × Ici (0 : ℝ) ≃ₜ EuclideanHalfSpace 3 where
  toFun p := ⟨!₂[(p.2 : ℝ), p.1.re, p.1.im], show (0 : ℝ) ≤ (p.2 : ℝ) from p.2.2⟩
  invFun x := (⟨x.1 1, x.1 2⟩, ⟨x.1 0, x.2⟩)
  left_inv p := by ext <;> simp
  right_inv x := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val))
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val

theorem halfSpaceSplit_apply_zero (p : ℂ × Ici (0 : ℝ)) : (halfSpaceSplit p).1 0 = p.2 := by
  simp [halfSpaceSplit]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {h : M → ℝ} {t : ℝ}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A point below the level has a chart of the side into the half-space. -/
theorem exists_chart_side_of_lt (hh : Continuous h) (x : ↥(h ⁻¹' Iic t)) (hx : h x < t) :
    ∃ e : OpenPartialHomeomorph ↥(h ⁻¹' Iic t) (EuclideanHalfSpace 3), x ∈ e.source := by
  let O : Set ↥(h ⁻¹' Iic t) := {y | h y < t}
  have hO : IsOpen O := isOpen_Iio.preimage (hh.comp continuous_subtype_val)
  let j : O → M := fun y => (y : ↥(h ⁻¹' Iic t))
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have : range j = h ⁻¹' Iio t := by
      ext y
      exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨⟨y, le_of_lt (show h y < t from hy)⟩, hy⟩, rfl⟩⟩
    rw [this]
    exact isOpen_Iio.preimage hh
  let P : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 3 := fun v =>
    halfSpaceSplit (⟨v 1, v 2⟩, ⟨Real.exp (v 0), (Real.exp_pos _).le⟩)
  have hP : IsOpenEmbedding P := by
    let i : EuclideanSpace ℝ (Fin 3) → ℂ × Ici (0 : ℝ) := fun v =>
      (⟨v 1, v 2⟩, ⟨Real.exp (v 0), (Real.exp_pos _).le⟩)
    refine halfSpaceSplit.isOpenEmbedding.comp (g := halfSpaceSplit) (f := i) ?_
    have hc : ∀ k : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v k :=
      fun k => PiLp.continuous_apply 2 (fun _ => ℝ) k
    have hi : Continuous i := ((Complex.equivRealProdCLM.symm.continuous.comp
      ((hc 1).prodMk (hc 2)))).prodMk ((Real.continuous_exp.comp (hc 0)).subtype_mk _)
    let T : Set (ℂ × Ici (0 : ℝ)) := {p | 0 < (p.2 : ℝ)}
    have hT : IsOpen T := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    let E : EuclideanSpace ℝ (Fin 3) ≃ₜ T :=
      { toFun := fun v => ⟨i v, Real.exp_pos _⟩
        invFun := fun p => !₂[Real.log (p.1.2 : ℝ), p.1.1.re, p.1.1.im]
        left_inv := fun v => by
          refine PiLp.ext fun k => ?_
          fin_cases k <;> simp [i]
        right_inv := fun p => by
          refine Subtype.ext ?_
          ext <;> simp [i, Real.exp_log p.2]
        continuous_toFun := hi.subtype_mk _
        continuous_invFun := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
          fin_cases k <;> simp
          · exact (continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val)).log fun p => p.2.ne'
          all_goals fun_prop }
    exact hT.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding
  have : Nonempty O := ⟨⟨x, hx⟩⟩
  refine ⟨((hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : O → _)).symm.trans
    (hj.toOpenPartialHomeomorph j)).trans ((chartAt (EuclideanSpace ℝ (Fin 3)) (x : M)).trans
      (hP.toOpenPartialHomeomorph P)), ?_⟩
  have h1 : (hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : O → _)).symm x = ⟨x, hx⟩ :=
    hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (x := (⟨x, hx⟩ : O))
  simp [j, O, hx]
  erw [h1]
  exact mem_chart_source _ _

omit [T2Space M] [CompactSpace M] in
/-- A point of the level has a chart of the side that sends it to the bounding plane. -/
theorem exists_chart_side_of_eq (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (x : ↥(h ⁻¹' Iic t))
    (hx : h x = t) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (x : M) ≠ 0) :
    ∃ e : OpenPartialHomeomorph ↥(h ⁻¹' Iic t) (EuclideanHalfSpace 3),
      x ∈ e.source ∧ (e x).1 0 = 0 := by
  classical
  set φ := extChartAt (𝓡 3) (x : M)
  set z₀ := φ x
  set F : EuclideanSpace ℝ (Fin 3) → ℝ := h ∘ φ.symm
  set dF : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (x : M)
  have hF : HasStrictFDerivAt F dF z₀ := by
    have hsm : ContDiffAt ℝ ∞ F z₀ := contMDiffAt_iff_contDiffAt.1
      ((hh _).comp z₀ ((contMDiffOn_extChartAt_symm (x : M)).contMDiffAt
        (extChartAt_target_mem_nhds (x : M))))
    have h4 := ((hh.mdifferentiable (by simp)) (x : M)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      ModelWithCorners.range_eq_univ] at h4
    have h5 : HasFDerivWithinAt F dF univ z₀ := h4
    exact (hasFDerivWithinAt_univ.1 h5).fderiv ▸ hsm.hasStrictFDerivAt (by simp)
  have hsurj : dF.range = ⊤ := LinearMap.range_eq_top.2
    (dF.toLinearMap.surjective fun h0 => hreg (ContinuousLinearMap.coe_injective h0))
  set P := hF.implicitToOpenPartialHomeomorph F dF hsurj
  let Λ : dF.ker ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by
    have h1 := dF.toLinearMap.finrank_range_add_finrank_ker
    rw [show dF.toLinearMap.range = ⊤ from hsurj, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at h1
    rw [Complex.finrank_real_complex]
    show Module.finrank ℝ dF.toLinearMap.ker = 2
    omega)
  let C : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    { toPartialEquiv := φ
      open_source := isOpen_extChartAt_source _
      open_target := isOpen_extChartAt_target _
      continuousOn_toFun := continuousOn_extChartAt _
      continuousOn_invFun := continuousOn_extChartAt_symm _ }
  set G := C.trans P
  have hG1 : ∀ y ∈ G.source, (G y).1 = h y := fun y hy => by
    show (P (φ y)).1 = h y
    rw [hF.implicitToOpenPartialHomeomorph_fst hsurj]
    exact congrArg h (φ.left_inv hy.1)
  have hback : ∀ p ∈ G.target, h (G.symm p) = p.1 := fun p hp => by
    rw [← hG1 _ (G.map_target hp), G.right_inv hp]
  have hxG : (x : M) ∈ G.source :=
    ⟨mem_extChartAt_source _, hF.mem_implicitToOpenPartialHomeomorph_source hsurj⟩
  let up : ℂ × Ici (0 : ℝ) → ℝ × dF.ker := fun q => (t - (q.2 : ℝ), Λ.symm q.1)
  have hup : Continuous up := (continuous_const.sub
    (continuous_subtype_val.comp continuous_snd)).prodMk (Λ.symm.continuous.comp continuous_fst)
  have hle : ∀ q : ℂ × Ici (0 : ℝ), up q ∈ G.target → h (G.symm (up q)) ≤ t := fun q hq => by
    rw [hback _ hq]
    have := q.2.2
    simp only [up]
    linarith [show (0 : ℝ) ≤ q.2 from q.2.2]
  let fwd : ↥(h ⁻¹' Iic t) → ℂ × Ici (0 : ℝ) := fun y =>
    (Λ (G y).2, ⟨t - h y, sub_nonneg.2 (show h y ≤ t from y.2)⟩)
  let bwd : ℂ × Ici (0 : ℝ) → ↥(h ⁻¹' Iic t) := fun q =>
    if hq : h (G.symm (up q)) ≤ t then ⟨G.symm (up q), hq⟩ else x
  have hbwd : ∀ q, up q ∈ G.target → (bwd q : M) = G.symm (up q) := fun q hq => by
    simp [bwd, hle q hq]
  have hupfwd : ∀ y : ↥(h ⁻¹' Iic t), (y : M) ∈ G.source → up (fwd y) = G y := fun y hy => by
    refine Prod.ext ?_ (Λ.symm_apply_apply _)
    show t - (t - h y) = _
    rw [hG1 _ hy, sub_sub_cancel]
  let e : OpenPartialHomeomorph ↥(h ⁻¹' Iic t) (ℂ × Ici (0 : ℝ)) :=
    { toFun := fwd
      invFun := bwd
      source := Subtype.val ⁻¹' G.source
      target := up ⁻¹' G.target
      map_source' := fun y hy => by
        show up (fwd y) ∈ G.target
        rw [hupfwd y hy]
        exact G.map_source hy
      map_target' := fun q hq => by
        show (bwd q : M) ∈ G.source
        rw [hbwd q hq]
        exact G.map_target hq
      left_inv' := fun y hy => Subtype.ext (by
        rw [hbwd _ (by rw [hupfwd y hy]; exact G.map_source hy), hupfwd y hy, G.left_inv hy])
      right_inv' := fun q hq => by
        have h1 : G (bwd q) = up q := by rw [hbwd q hq, G.right_inv hq]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · show Λ (G (bwd q)).2 = q.1
          rw [h1]
          exact Λ.apply_symm_apply _
        · show t - h (bwd q) = q.2
          rw [hbwd q hq, hback _ hq]
          exact sub_sub_cancel _ _
      open_source := G.open_source.preimage continuous_subtype_val
      open_target := G.open_target.preimage hup
      continuousOn_toFun := ContinuousOn.prodMk
        (Λ.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
          (G.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy)))
        ((continuous_const.sub (hh.continuous.comp continuous_subtype_val)).subtype_mk
          _).continuousOn
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        ((G.continuousOn_symm.comp hup.continuousOn fun _ hq => hq).congr hbwd) }
  refine ⟨e.trans halfSpaceSplit.toOpenPartialHomeomorph, by simp [e, hxG], ?_⟩
  simp only [OpenPartialHomeomorph.coe_trans, comp_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, halfSpaceSplit_apply_zero]
  show t - h x = 0
  linarith

omit [T2Space M] [CompactSpace M] in
/-- **A side of a regular level is a manifold with the level in its boundary.** -/
theorem exists_chartedSpace_side (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) ↥(h ⁻¹' Iic t),
      ∀ x : ↥(h ⁻¹' Iic t), h x = t → x ∈ TopManifold.boundary 3 ↥(h ⁻¹' Iic t) := by
  have key : ∀ x : ↥(h ⁻¹' Iic t), ∃ e : OpenPartialHomeomorph ↥(h ⁻¹' Iic t)
      (EuclideanHalfSpace 3), x ∈ e.source ∧ (h x = t → (e x).1 0 = 0) := by
    intro x
    rcases (show h x ≤ t from x.2).lt_or_eq with hlt | heq
    · obtain ⟨e, he⟩ := exists_chart_side_of_lt hh.continuous x hlt
      exact ⟨e, he, fun h' => absurd h' hlt.ne⟩
    · obtain ⟨e, he, he0⟩ := exists_chart_side_of_eq hh x heq (hreg _ heq)
      exact ⟨e, he, fun _ => he0⟩
  obtain ⟨inst⟩ := Manifold3.nonempty_chartedSpace_of_forall_exists (H := EuclideanHalfSpace 3)
    fun x : ↥(h ⁻¹' Iic t) => ⟨(key x).choose, (key x).choose_spec.1⟩
  exact ⟨inst, fun x hx =>
    ⟨(key x).choose, (key x).choose_spec.1, (key x).choose_spec.2 hx⟩⟩

/-- **An embedded circle of a regular level that is null in the side below bounds a proper disc
there**, meeting the level in that circle alone. -/
theorem exists_isProperDiscRel_of_nullhomotopic (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (g : C(Circle, ↥(h ⁻¹' Iic t)))
    (hg : Injective g) (hgL : ∀ z, h (g z) = t) (hnull : g.Nullhomotopic) :
    ∃ D ⊆ h ⁻¹' Iic t, IsProperDiscRel (h ⁻¹' {t}) D ∧
      D ∩ h ⁻¹' {t} = range (Subtype.val ∘ g) := by
  obtain ⟨inst, hbd⟩ := exists_chartedSpace_side hh hreg
  have hge : IsEmbedding g := (g.continuous.isClosedEmbedding hg).isEmbedding
  let σ : Circle ≃ₜ range g := hge.toHomeomorph
  obtain ⟨d, hd, hdγ⟩ := dehn_lemma_proved.2 (range g) ⟨g, hge, rfl⟩
    (by rintro _ ⟨z, rfl⟩; exact hbd _ (hgL z)) (by
      have hcomp : (ContinuousMap.id ↥(h ⁻¹' Iic t)).restrict (range g) =
          g.comp (σ.symm : C(range g, Circle)) := by
        ext ⟨_, z, rfl⟩
        show (g z : M) = g (σ.symm (σ z))
        rw [σ.symm_apply_apply]
      rw [hcomp]
      exact hnull.comp_left _)
  set ρ := Complex.orthonormalBasisOneI.repr
  obtain ⟨δ, hδ, -, hδreg⟩ := Manifold.exists_pos_forall_abs_sub_le_mfderiv_ne_zero hh
    (δ₀ := 1) one_pos ((isClosed_Icc.preimage hh.continuous).isCompact) hreg
  obtain ⟨Θ, hΘ, h0, hadd, hmono, hlev, -⟩ := Manifold.exists_flow_of_regular_band hh
    (a := t - δ) (b := t) (by linarith) fun x hx => hδreg x (by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  have hinv : ∀ r, Injective (Θ r) := fun r x y e => by
    simpa [← hadd, h0] using congrArg (Θ (-r)) e
  -- the push below the band
  have hlow : ∀ x, h x ≤ t → h (Θ (-δ) x) ≤ t - δ := by
    intro x hx
    by_contra! hlt
    have hle : h (Θ (-δ) x) ≤ t := by
      have := hmono x (show -δ ≤ 0 by linarith)
      simp only [h0] at this
      linarith
    set r := t - h (Θ (-δ) x)
    have h1 : h (Θ r (Θ (-δ) x)) = t := by
      rw [hlev _ _ ⟨hlt.le, hle⟩ ⟨by simp [r]; linarith, by simp [r]⟩]
      simp [r]
    rw [← hadd] at h1
    -- the flow line reaches the band by the time zero
    have h4 := hmono x (show r + -δ ≤ 0 by simp [r]; linarith)
    simp only [h0] at h4
    rw [h1] at h4
    have hxt : h x = t := le_antisymm hx h4
    have h5 := hlev x (-δ) (by rw [hxt]; exact ⟨by linarith, le_rfl⟩)
      (by rw [hxt]; exact ⟨by linarith, by linarith⟩)
    linarith
  -- the disc on the plane
  let retr : ℂ → ℂ := fun z => (max 1 ‖z‖)⁻¹ • z
  have hretr_mem : ∀ z, ρ (retr z) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    rw [mem_closedBall_zero_iff, ρ.norm_map, norm_smul, norm_inv,
      Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _
  let q : ℂ → M := fun z => (d ⟨ρ (retr (2 * z)), hretr_mem _⟩ : M)
  have hqc : Continuous q := by
    refine continuous_subtype_val.comp (hd.continuous.comp (Continuous.subtype_mk ?_ _))
    exact ρ.continuous.comp ((((continuous_const (y := (1 : ℝ))).max continuous_norm).inv₀
      fun u : ℂ => (lt_max_of_lt_left one_pos).ne').smul continuous_id |>.comp
        (continuous_const.mul continuous_id))
  let τ : ℂ → ℝ := fun z => min 1 (2 * (1 - ‖z‖))
  let G : closedBall (0 : ℂ) 1 → M := fun z => Θ (-(δ * τ z)) (q z)
  have hGc : Continuous G :=
    hΘ.continuous.comp (((show Continuous fun z : ℂ => -(δ * τ z) by fun_prop).prodMk hqc).comp
      continuous_subtype_val)
  have hout : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖retr (2 * z)‖ = 1 ∧ retr (2 * z) = ‖z‖⁻¹ • z := by
    intro z hz
    have h2 : ‖2 * z‖ = 2 * ‖z‖ := by simp
    have e : retr (2 * z) = ‖z‖⁻¹ • z := by
      simp only [retr, h2, max_eq_right (show 1 ≤ 2 * ‖z‖ by linarith), Complex.real_smul]
      push_cast
      field_simp
    refine ⟨?_, e⟩
    rw [e, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
  have hqL : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → h (q z) = t := by
    intro z hz
    have : d ⟨ρ (retr (2 * z)), hretr_mem _⟩ ∈ range g := hdγ ▸ ⟨_, by
      show ‖ρ (retr (2 * z))‖ = 1
      rw [ρ.norm_map, (hout z hz).1], rfl⟩
    obtain ⟨u, hu⟩ := this
    show h (d _ : M) = t
    rw [← hu, hgL]
  have hh1 : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(z : ℂ)‖ →
      h (G z) = t - 2 * δ * (1 - ‖(z : ℂ)‖) := by
    intro z hz
    have h1 := mem_closedBall_zero_iff.1 z.2
    have hτ : τ z = 2 * (1 - ‖(z : ℂ)‖) := min_eq_right (by linarith)
    show h (Θ _ _) = _
    rw [hlev _ _ (by rw [hqL z hz]; exact ⟨by linarith, le_rfl⟩)
      (by rw [hqL z hz, hτ]; constructor <;> nlinarith), hqL z hz, hτ]
    ring
  have hh2 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → h (G z) ≤ t - δ := by
    intro z hz
    have hτ : τ z = 1 := min_eq_left (by linarith)
    show h (Θ _ _) ≤ _
    rw [hτ, mul_one]
    exact hlow _ (d ⟨ρ (retr (2 * (z : ℂ))), hretr_mem _⟩).2
  have hGinj : Injective G := by
    intro z w e
    have hz1 := mem_closedBall_zero_iff.1 z.2
    have hw1 := mem_closedBall_zero_iff.1 w.2
    have hτeq : τ z = τ w := by
      rcases le_total ‖(z : ℂ)‖ (1 / 2) with hz | hz <;>
        rcases le_total ‖(w : ℂ)‖ (1 / 2) with hw | hw
      · simp only [τ]
        rw [min_eq_left (by linarith), min_eq_left (by linarith)]
      · have a := hh2 z hz; rw [e, hh1 w hw] at a
        simp only [τ]
        rw [min_eq_left (by linarith), min_eq_right (by linarith)]
        nlinarith
      · have a := hh2 w hw; rw [← e, hh1 z hz] at a
        simp only [τ]
        rw [min_eq_right (by linarith), min_eq_left (by linarith)]
        nlinarith
      · have a := hh1 z hz; rw [e, hh1 w hw] at a
        simp only [τ]
        rw [min_eq_right (by linarith), min_eq_right (by linarith)]
        nlinarith
    have hq : q z = q w := hinv _ (by simpa [G, hτeq] using e)
    have hret : retr (2 * (z : ℂ)) = retr (2 * (w : ℂ)) := ρ.injective (congrArg Subtype.val
      (hd.injective (Subtype.ext hq)))
    apply Subtype.ext
    rcases lt_or_ge ‖(z : ℂ)‖ (1 / 2) with hz | hz
    · have hw : ‖(w : ℂ)‖ ≤ 1 / 2 := by
        by_contra! hw
        have : τ z = 1 := min_eq_left (by linarith)
        have h' : τ w < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        linarith
      have hin : ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → retr (2 * u) = 2 * u := fun u hu => by
        have : ‖2 * u‖ ≤ 1 := by simp; linarith
        simp only [retr, max_eq_left this, inv_one, one_smul]
      rw [hin _ hz.le, hin _ hw] at hret
      exact mul_left_cancel₀ two_ne_zero hret
    · have hw : 1 / 2 ≤ ‖(w : ℂ)‖ := by
        by_contra! hw
        have : τ w = 1 := min_eq_left (by linarith)
        rcases hz.eq_or_lt with hz' | hz'
        · have hin : retr (2 * (w : ℂ)) = 2 * w := by
            have : ‖2 * (w : ℂ)‖ ≤ 1 := by simp; linarith
            simp only [retr, max_eq_left this, inv_one, one_smul]
          have := congrArg (‖·‖) hret
          simp only [hin, (hout z hz).1, norm_mul, Complex.norm_two] at this
          linarith
        · have h' : τ z < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
          linarith
      have hn : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by
        simp only [τ] at hτeq
        rw [min_eq_right (by linarith), min_eq_right (by linarith)] at hτeq
        linarith
      rw [(hout z hz).2, (hout w hw).2, hn] at hret
      exact smul_right_injective ℂ (inv_ne_zero (by linarith)) hret
  have hpre : G ⁻¹' (h ⁻¹' {t}) = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    ext z
    show h (G z) = t ↔ _
    rcases le_total ‖(z : ℂ)‖ (1 / 2) with hz | hz
    · exact iff_of_false (by linarith [hh2 z hz]) (fun e : ‖(z : ℂ)‖ = 1 => by linarith)
    · rw [hh1 z hz]
      show _ ↔ ‖(z : ℂ)‖ = 1
      constructor <;> intro e <;> nlinarith [mem_closedBall_zero_iff.1 z.2]
  refine ⟨range G, ?_, ⟨G, (hGc.isClosedEmbedding hGinj).isEmbedding, rfl, hpre⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩
    show h (G z) ≤ t
    rcases le_total ‖(z : ℂ)‖ (1 / 2) with hz | hz
    · linarith [hh2 z hz]
    · rw [hh1 z hz]
      nlinarith [mem_closedBall_zero_iff.1 z.2]
  · rw [inter_comm, ← image_preimage_eq_inter_range, hpre]
    have hG1 : ∀ z : closedBall (0 : ℂ) 1, ∀ hz : ‖(z : ℂ)‖ = 1,
        G z = d ⟨ρ z, by simp [ρ.norm_map, hz]⟩ := by
      intro z hz
      show Θ _ _ = _
      have hτ : τ z = 0 := by simp [τ, hz]
      rw [hτ, mul_zero, neg_zero, h0]
      show (d _ : M) = _
      congr 2
      apply Subtype.ext
      show ρ (retr _) = ρ _
      rw [(hout z (by linarith)).2, hz, inv_one, one_smul]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have : d ⟨ρ z, by simp [ρ.norm_map, hz.le]⟩ ∈ range g := hdγ ▸ ⟨_, by
        show ‖ρ (z : ℂ)‖ = 1
        rw [ρ.norm_map]; exact hz, rfl⟩
      obtain ⟨u, hu⟩ := this
      exact ⟨u, by rw [hG1 z hz, comp_apply, hu]⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨p, hp, hpu⟩ : g u ∈ d '' _ := hdγ.symm ▸ mem_range_self u
      have hp1 : ‖ρ.symm (p : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [ρ.symm.norm_map]; exact hp
      refine ⟨⟨ρ.symm p, mem_closedBall_zero_iff.2 hp1.le⟩, hp1, ?_⟩
      rw [hG1 _ hp1, comp_apply, ← hpu]
      simp

end Manifold3.SeifertIsotopy

end
