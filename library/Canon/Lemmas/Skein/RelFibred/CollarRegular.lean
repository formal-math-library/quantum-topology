/-
Over the zone of its collars a clean relative band germ is regular and nowhere vertical.
-/
import Canon.Lemmas.Skein.RelFibred.CollarShadow
import Canon.Lemmas.Skein.RelFibred.ShadowLocal

/-!
# Collars are regular and nowhere vertical

Let `p : W → F` be a smoothly fibred map with a section `s` from an oriented three-manifold to a
surface with boundary.  A collar band lies flat in the section over a half-plane chart of the
surface, so its shadow is the chart itself: along a collar the shadow of the centre line of a
rectangle has nonzero velocity, and the twist function does not vanish.  Hence a relative band
germ which is clean over the zone of its collars is regular there, whatever it is elsewhere.

## Main results

* `Skein.RelFibred.deriv_ne_zero_and_twistDet_ne_zero_of_flat`: a map of a system whose shadow
  is an immersion of the plane run through with other parameters has nonzero velocity and
  nonzero twist function; the centre line may be known on one side of the parameter only.
* `Skein.RelFibred.IsRelBandGerm.window_mem_nhds_of_mem_source`: no fibre chart sees the end of
  an arc.
* `Skein.RelFibred.IsRelBandGerm.deriv_ne_zero_and_twistDet_ne_zero_of_mem_collar`,
  `Skein.RelFibred.IsRelBandGerm.not_isVerticalAt_of_mem_collar`: the collars of a relative band
  germ, up to their edges, have regular shadows and no vertical points.
* `Skein.RelFibred.IsRelBandGerm.mem_collar_of_mem_zone`: over the zone a clean germ has only
  its collars.
* `Skein.RelFibred.IsRelBandGerm.isRegularGermOnOver_zone`: a clean relative band germ is
  regular over the zone.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F]

/-! ### Flat germs -/

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- **A flat germ is nowhere vertical.**  Let the shadow of a map `g x` of a system, read in the
chart `e`, be a map `Φ` of the plane with injective differential, run through with other
parameters: along the centre line, on a set `S` of parameters which determines derivatives at
`σ`, and along the transverse line at `σ`.  Then at `σ` the shadow of the centre line has nonzero
velocity and the twist function does not vanish. -/
theorem deriv_ne_zero_and_twistDet_ne_zero_of_flat {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {g : Fin N → ℝ × ℝ → M}
    {x : Fin N} {Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {θ κ : ℝ → ℝ} {θ' κ' : ℝ} {S : Set ℝ}
    {σ : ℝ} (hΦ : DifferentiableAt ℝ Φ (θ σ, 0)) (hinj : Injective (fderiv ℝ Φ (θ σ, 0)))
    (hθ : HasDerivAt θ θ' σ) (hθ' : θ' ≠ 0) (hκ : HasDerivAt κ κ' 0) (hκ' : κ' ≠ 0)
    (hκ0 : κ 0 = 0) (hcore : DifferentiableAt ℝ (fun t => e (p (g x (t, 0)))) σ)
    (hS : UniqueDiffWithinAt ℝ S σ) (hσ : σ ∈ S)
    (hs : ∀ t ∈ S, e (p (g x (t, 0))) = Φ (θ t, 0))
    (ht : ∀ᶠ t in 𝓝 (0 : ℝ), e (p (g x (σ, t))) = Φ (θ σ, κ t)) :
    deriv (fun t => e (p (g x (t, 0)))) σ ≠ 0 ∧ twistDet p e g x σ ≠ 0 := by
  set A := fderiv ℝ Φ (θ σ, 0) with hA
  have hΦ' : HasFDerivAt Φ A (θ σ, 0) := hΦ.hasFDerivAt
  have h1 : HasDerivAt (fun t => Φ (θ t, 0)) (A (θ', 0)) σ :=
    hΦ'.comp_hasDerivAt σ (hθ.prodMk (hasDerivAt_const σ (0 : ℝ)))
  have h1' : deriv (fun t => e (p (g x (t, 0)))) σ = A (θ', 0) :=
    hS.eq_deriv _ hcore.hasDerivAt.hasDerivWithinAt (h1.hasDerivWithinAt.congr hs (hs σ hσ))
  have h2 : HasDerivAt (fun t => Φ (θ σ, κ t)) (A (0, κ')) 0 := by
    have hΦ'' : HasFDerivAt Φ A (θ σ, κ 0) := by rwa [hκ0]
    exact hΦ''.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) (θ σ)).prodMk hκ)
  have h2' : deriv (fun t => e (p (g x (σ, t)))) 0 = A (0, κ') := by
    rw [EventuallyEq.deriv_eq ht]
    exact h2.deriv
  have hzero : ∀ u v : ℝ, A (u, v) = 0 → u = 0 ∧ v = 0 := fun u v h =>
    Prod.mk.inj (hinj (h.trans (map_zero A).symm))
  refine ⟨?_, ?_⟩
  · rw [h1']
    exact fun h0 => hθ' (hzero _ _ h0).1
  · rw [twistDet, h1', h2']
    refine planeDet_ne_zero_of_linearIndependent (LinearIndependent.pair_iff.2 fun u v huv => ?_)
    have h3 : A (u * θ', v * κ') = 0 := by
      rw [← huv, ← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    obtain ⟨hu, hv⟩ := hzero _ _ h3
    exact ⟨(mul_eq_zero.1 hu).resolve_right hθ', (mul_eq_zero.1 hv).resolve_right hκ'⟩

/-! ### Collars -/

variable {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] {o : Manifold.Orientation I W} {p : W → F} {s : F → W}
  {k : ℕ} {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {δ ζ : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → W} {x : Fin (n + m)} {σ : ℝ}

namespace IsRelBandGerm

/-- **No fibre chart sees the ends.**  A parameter of a centre line of a relative band germ with
ends in standard position whose shadow lies in the domain of the base chart of a fibre chart is
in the interior of its window: the shadows of the ends are boundary points of the surface. -/
theorem window_mem_nhds_of_mem_source (hba : IsRelBandGerm I s χ δ b a)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) (h : IsFibreChart o p e ψ)
    (hσ : σ ∈ window (relPer n m) x) (hsrc : p (relGerm b a x (σ, 0)) ∈ e.source) :
    window (relPer n m) x ∈ 𝓝 σ := by
  by_contra hcon
  obtain ⟨i, hi, -⟩ := hba.exists_collar_of_window_notMem_nhds hσ hcon
  rw [hi, proj_collarBand hps.proj_section] at hsrc
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (h.isInteriorPoint_of_mem_source hps hsrc)
    ((hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one (by simp)).2 le_rfl)

/-- **Collars are regular and nowhere vertical.**  At a parameter of a collar of a rectangle of
a relative band germ with ends in standard position, whose shadow lies in the domain of the base
chart of a fibre chart, the shadow of the centre line has nonzero velocity and the twist
function does not vanish. -/
theorem deriv_ne_zero_and_twistDet_ne_zero_of_mem_collar (hba : IsRelBandGerm I s χ δ b a)
    (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : IsFibreChart o p e ψ) (hx : relPer n m x = false)
    (hσ : σ ∈ Icc 0 δ ∪ Icc (1 - δ) 1) (hsrc : p (relGerm b a x (σ, 0)) ∈ e.source) :
    deriv (fun t => e (p (relGerm b a x (t, 0)))) σ ≠ 0 ∧
      twistDet p e (relGerm b a) x σ ≠ 0 := by
  have hδ := hba.isCollared.1
  have hδ' := hba.isCollared.2.1
  have hwin : σ ∈ window (relPer n m) x := by
    rw [window_eq_Icc hx]
    rcases hσ with hσ | hσ
    · exact ⟨hσ.1, by linarith [hσ.2]⟩
    · exact ⟨by linarith [hσ.1], hσ.2⟩
  have hint := hba.window_mem_nhds_of_mem_source hps hst h hwin hsrc
  have hps' := hps.proj_section
  have hσ01 : σ ∈ Ioo (0 : ℝ) 1 := by
    rcases window_mem_nhds_iff.1 hint with h' | h'
    · rw [hx] at h'
      exact absurd h' (by simp)
    · exact h'
  have hcore : DifferentiableAt ℝ (fun t => e (p (relGerm b a x (t, 0)))) σ :=
    (h.eventually_contDiffAt_comp (hba.eventually_contMDiffAt_core hint)
      (h.mem_range _ (hba.isInteriorPoint_relGerm hint) hsrc)).self_of_nhds.differentiableAt
        (by simp)
  obtain ⟨i, i', hcol⟩ := hba.exists_collar hx
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hI : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  rcases hσ with hσ | hσ
  · -- the collar of the end `0`
    have hpt : relGerm b a x (σ, 0) = collarBand s (χ i) (σ, 0) := by
      simpa using (hcol σ hσ 0 h0).1
    have htar : halfPoint σ 0 ∈ (χ i).target := hst.halfPoint_mem_target i hσ01.2.le (by simp)
    have hsrc' : (χ i).symm (halfPoint σ 0) ∈ e.source := by
      rw [← proj_collarBand hps' (χ i) (σ, 0), ← hpt]
      exact hsrc
    have hΦ := contDiffAt_chart_collarBand hps' (hst.isSmoothChart i) (hp.2 e ψ h)
      (q := (σ, 0)) hσ01.1 htar hsrc'
    have hinj := injective_fderiv_chart_collarBand hps' (hst.isSmoothChart i) (hp.2 e ψ h)
      (q := (σ, 0)) hσ01.1 htar hsrc'
    refine deriv_ne_zero_and_twistDet_ne_zero_of_flat
      (Φ := fun r => e (p (collarBand s (χ i) r))) (θ := fun t => t) (κ := fun t => -t)
      (θ' := 1) (κ' := -1) (S := Icc 0 δ) (hΦ.differentiableAt (by simp)) hinj
      (hasDerivAt_id σ) one_ne_zero (hasDerivAt_neg' 0) (by norm_num) (by simp) hcore
      (uniqueDiffOn_Icc hδ σ hσ) hσ (fun t ht => ?_) ?_
    · simpa using congrArg (fun w => e (p w)) (hcol t ht 0 h0).1
    · filter_upwards [hI] with t ht
      exact congrArg (fun w => e (p w)) (hcol σ hσ t ht).1
  · -- the collar of the end `1`
    have hσ' : 1 - σ ∈ Icc 0 δ := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hpt : relGerm b a x (σ, 0) = collarBand s (χ i') (1 - σ, 0) := by
      simpa using (hcol (1 - σ) hσ' 0 h0).2
    have hpos : (0 : ℝ) < 1 - σ := by linarith [hσ01.2]
    have htar : halfPoint (1 - σ) 0 ∈ (χ i').target :=
      hst.halfPoint_mem_target i' (by linarith [hσ01.1]) (by simp)
    have hsrc' : (χ i').symm (halfPoint (1 - σ) 0) ∈ e.source := by
      rw [← proj_collarBand hps' (χ i') (1 - σ, 0), ← hpt]
      exact hsrc
    have hΦ := contDiffAt_chart_collarBand hps' (hst.isSmoothChart i') (hp.2 e ψ h)
      (q := (1 - σ, 0)) hpos htar hsrc'
    have hinj := injective_fderiv_chart_collarBand hps' (hst.isSmoothChart i') (hp.2 e ψ h)
      (q := (1 - σ, 0)) hpos htar hsrc'
    refine deriv_ne_zero_and_twistDet_ne_zero_of_flat
      (Φ := fun r => e (p (collarBand s (χ i') r))) (θ := fun t => 1 - t) (κ := fun t => t)
      (θ' := -1) (κ' := 1) (S := Icc (1 - δ) 1) (hΦ.differentiableAt (by simp)) hinj
      ((hasDerivAt_id σ).const_sub 1) (by norm_num) (hasDerivAt_id 0) one_ne_zero rfl hcore
      (uniqueDiffOn_Icc (by linarith) σ hσ) hσ (fun t ht => ?_) ?_
    · have ht' : 1 - t ∈ Icc 0 δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa using congrArg (fun w => e (p w)) (hcol (1 - t) ht' 0 h0).2
    · filter_upwards [hI] with t ht
      simpa using congrArg (fun w => e (p w)) (hcol (1 - σ) hσ' t ht).2

/-- **The collars are nowhere vertical.**  A relative band germ with ends in standard position
is not vertical at the parameters of the collars of its rectangles, the edges of the collars and
the ends of the rectangles included. -/
theorem not_isVerticalAt_of_mem_collar (hba : IsRelBandGerm I s χ δ b a)
    (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hx : relPer n m x = false) (hσ : σ ∈ Icc 0 δ ∪ Icc (1 - δ) 1) :
    ¬ IsVerticalAt o p (relGerm b a) x σ := by
  rintro ⟨e, ψ, h, hsrc, h0⟩
  exact (hba.deriv_ne_zero_and_twistDet_ne_zero_of_mem_collar hp hps hst h hx hσ hsrc).2 h0

end IsRelBandGerm

/-! ### Clean germs over the zone -/

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Over the zone a point of a centre line of a clean relative band germ lies in the section. -/
theorem IsClean.eq_section_of_mem_zone (hclean : IsClean p s χ ζ b a) (hps : ∀ y, p (s y) = y)
    (hσ : σ ∈ window (relPer n m) x) (hz : p (relGerm b a x (σ, 0)) ∈ zone χ ζ) :
    relGerm b a x (σ, 0) = s (p (relGerm b a x (σ, 0))) := by
  obtain ⟨i, τ, -, hpt⟩ := hclean x σ hσ hz
  rw [hpt, proj_collarBand hps]
  rfl

namespace IsRelBandGerm

omit [IsManifold I ∞ W] in
/-- **Over the zone there are only the collars.**  A parameter of a centre line of a clean
relative band germ with ends in standard position whose shadow lies in the zone is a parameter
of a collar of a rectangle. -/
theorem mem_collar_of_mem_zone (hba : IsRelBandGerm I s χ δ b a) (hps : ∀ y, p (s y) = y)
    (hst : IsStandardEnds s ξ χ) (hclean : IsClean p s χ ζ b a) (hζ : ζ ≤ δ)
    (hσ : σ ∈ window (relPer n m) x) (hz : p (relGerm b a x (σ, 0)) ∈ zone χ ζ) :
    relPer n m x = false ∧ σ ∈ Icc 0 δ ∪ Icc (1 - δ) 1 := by
  have hδ := hba.isCollared.1
  have hδ' := hba.isCollared.2.1
  obtain ⟨i, τ, hτ, hpt⟩ := hclean x σ hσ hz
  have hτδ : τ ∈ Icc 0 δ := ⟨hτ.1, hτ.2.trans hζ⟩
  obtain ⟨j, hj⟩ := hba.surjective i
  obtain ⟨i₁, i₁', hcol⟩ := hba.isCollared.2.2 j
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h00 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have h0' : |(0 : ℝ)| ≤ 1 := by simp
  have hmem := fun i => hst.symm_halfPoint_mem_source (σ := 0) (t := 0) i zero_le_one h0'
  have hper : relPer n m (Fin.natAdd n j) = false := relPer_natAdd j
  rcases hj with hj | hj
  · -- the chart carries the end `0` of the rectangle `j`
    have h1 : collarBand s (χ i) (0, 0) = collarBand s (χ i₁) (0, 0) := by
      rw [← hj]
      simpa using (hcol 0 h00 0 h0).1
    have h2 := congrArg p h1
    rw [proj_collarBand hps, proj_collarBand hps] at h2
    obtain rfl : i = i₁ := hst.eq_of_mem_source (hmem i) (h2 ▸ hmem i₁)
    have h3 : relGerm b a x (σ, 0) = relGerm b a (Fin.natAdd n j) (τ, 0) := by
      rw [hpt, relGerm_natAdd]
      simpa using (hcol τ hτδ 0 h0).1.symm
    have hτw : τ ∈ window (relPer n m) (Fin.natAdd n j) := by
      rw [window_eq_Icc hper]
      exact ⟨hτ.1, by linarith [hτδ.2]⟩
    obtain ⟨rfl, h4 | ⟨h4, -⟩⟩ := hba.sameParam hσ hτw h3
    · exact ⟨hper, Or.inl (h4 ▸ hτδ)⟩
    · rw [hper] at h4
      exact absurd h4 (by simp)
  · -- the chart carries the end `1` of the rectangle `j`
    have h1 : collarBand s (χ i) (0, 0) = collarBand s (χ i₁') (0, 0) := by
      rw [← hj]
      simpa using (hcol 0 h00 0 h0).2
    have h2 := congrArg p h1
    rw [proj_collarBand hps, proj_collarBand hps] at h2
    obtain rfl : i = i₁' := hst.eq_of_mem_source (hmem i) (h2 ▸ hmem i₁')
    have h3 : relGerm b a x (σ, 0) = relGerm b a (Fin.natAdd n j) (1 - τ, 0) := by
      rw [hpt, relGerm_natAdd]
      exact (hcol τ hτδ 0 h0).2.symm
    have hτw : 1 - τ ∈ window (relPer n m) (Fin.natAdd n j) := by
      rw [window_eq_Icc hper]
      exact ⟨by linarith [hτδ.2], by linarith [hτ.1]⟩
    obtain ⟨rfl, h4 | ⟨h4, -⟩⟩ := hba.sameParam hσ hτw h3
    · refine ⟨hper, Or.inr ?_⟩
      rw [← h4]
      exact ⟨by linarith [hτδ.2], by linarith [hτ.1]⟩
    · rw [hper] at h4
      exact absurd h4 (by simp)

/-- **Over the zone of its collars a clean relative band germ is regular.**  Let `p : W → F` be
smoothly fibred with a section `s`, let the framed points be in standard position, and let a
relative band germ with collars of size `δ` be clean over the zone of a size `ζ ≤ δ`.  Then it is
regular over this zone: there the shadow of the centre lines has nonzero velocity and no double
points, and the twist function has no zeros. -/
theorem isRegularGermOnOver_zone (hba : IsRelBandGerm I s χ δ b a)
    (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hclean : IsClean p s χ ζ b a) (hζ : ζ ≤ δ) :
    IsRegularGermOnOver o p (relGerm b a) (relPer n m) (zone χ ζ) := by
  have hps' := hps.proj_section
  have hsame : ∀ x y, ∀ σ ∈ window (relPer n m) x, ∀ σ' ∈ window (relPer n m) y,
      p (relGerm b a x (σ, 0)) ∈ zone χ ζ →
      p (relGerm b a x (σ, 0)) = p (relGerm b a y (σ', 0)) →
      SameParam (relPer n m) x y σ σ' := by
    intro x y σ hσ σ' hσ' hz hxy
    refine hba.sameParam hσ hσ' ?_
    rw [hclean.eq_section_of_mem_zone hps' hσ hz,
      hclean.eq_section_of_mem_zone hps' hσ' (hxy ▸ hz), hxy]
  refine ⟨⟨fun e ψ h x σ hσ hz hsrc => ?_, fun e ψ h x y σ hσ σ' hσ' hz _ hxy hne => ?_,
    fun x y z σ hσ σ' hσ' σ'' _ hz hxy _ => Or.inl (hsame x y σ hσ σ' hσ' hz hxy)⟩,
    fun e ψ h x σ hσ hz hsrc h0 => ?_⟩
  · obtain ⟨hx, hcol⟩ := hba.mem_collar_of_mem_zone hps' hst hclean hζ hσ hz
    exact (hba.deriv_ne_zero_and_twistDet_ne_zero_of_mem_collar hp hps hst h hx hcol hsrc).1
  · exact absurd (hsame x y σ hσ σ' hσ' hz hxy) hne
  · obtain ⟨hx, hcol⟩ := hba.mem_collar_of_mem_zone hps' hst hclean hζ hσ hz
    exact absurd h0
      (hba.deriv_ne_zero_and_twistDet_ne_zero_of_mem_collar hp hps hst h hx hcol hsrc).2

end IsRelBandGerm

end Skein.RelFibred
