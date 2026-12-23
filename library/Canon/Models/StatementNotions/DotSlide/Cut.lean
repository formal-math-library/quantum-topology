/-
The surface left by a ball which meets a surface in the flat disc, and small dotted diagrams.
-/
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.Cutting.Ball
import Canon.Lemmas.Lasagna.Cutting.Surface
import Canon.Models.StatementNotions.DotSlide.Slide

/-!
# Dotting a diagram

A ball in the free region which meets the surface of a diagram in its flat disc cuts it regularly,
so the rest is a surface.  In a squeezed sheet chart the ball is as small as we like and carries
`e₂` exactly to the framing along the disc; this dots the diagram at any interior point.

## Main results

* `Lasagna.DotSlide.exists_dotCut`: the cut surface.
* `Lasagna.Diagram.exists_isDottedOn_of_crosses`: dots with a given ball.
* `Lasagna.Diagram.exists_isDottedOn`: dotted diagrams near a point.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric

noncomputable section

namespace Lasagna

namespace DotSlide

/-- A map which carries points of the plane near `x` to the surface carries its vectors at `x` to
tangent vectors. -/
theorem mem_tangentPlane_of_mapsTo {S : SurfaceInSpace} {f : Space → Space} {x a : Space}
    (hf : DifferentiableAt ℝ f x) (hxP : x ∈ flatPlane)
    (hS : ∀ᶠ y in 𝓝 x, y ∈ flatPlane → f y ∈ S.carrier) (hb : f x ∉ S.boundary)
    (ha : a ∈ flatPlane) : fderiv ℝ f x a ∈ tangentPlane S (f x) := by
  obtain ⟨Ψ, V, hΨ, h0V, hΨ0, -⟩ :=
    exists_sheetChart S isOpen_univ (hS.self_of_nhds hxP) (mem_univ _) hb
  obtain ⟨hVo, hinv⟩ :=
    Manifold.contDiffOn_invFunOn_of_bijective_fderiv hΨ.isOpen hΨ.contDiffOn hΨ.injOn
      hΨ.bijective_fderiv
  have hmem : f x ∈ Ψ '' V := ⟨0, h0V, hΨ0⟩
  set H : Space → Space := fun y => invFunOn Ψ V (f y)
  have hH : DifferentiableAt ℝ H x :=
    ((hinv.contDiffAt (hVo.mem_nhds hmem)).differentiableAt (by simp)).comp x hf
  have hev : ∀ᶠ y in 𝓝 x, f y ∈ Ψ '' V := hf.continuousAt.eventually_mem (hVo.mem_nhds hmem)
  have hxV : H x ∈ V := invFunOn_mem hmem
  have hΨH : Ψ (H x) = f x := invFunOn_eq hmem
  have hev' : ∀ᶠ y in 𝓝 x, y ∈ flatPlane → H y ∈ flatPlane := by
    filter_upwards [hS, hev] with y hy hyV hyP
    rw [← hΨ.mem_iff _ (invFunOn_mem hyV), show Ψ (H y) = f y from invFunOn_eq hyV]
    exact hy hyP
  have hd : fderiv ℝ f x = (fderiv ℝ Ψ (H x)).comp (fderiv ℝ H x) := by
    rw [← fderiv_comp x (hΨ.differentiableAt hxV) hH]
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [hev] with y hy using (invFunOn_eq hy).symm
  rw [← hΨH, hd]
  exact hΨ.mem_tangentPlane hxV (hev'.self_of_nhds hxP) (fderiv_mem_of_mapsTo hH hxP hev' ha)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {E₀ : Diagram L T}

/-- **The cut.**  What a ball which meets the surface in the flat disc leaves of it is a
surface, with the great circle as new boundary. -/
theorem exists_dotCut {U : Set Space} {φ : Space → Space} (hU : IsOpen U)
    (hUb : closedBall (0 : Space) 1 ⊆ U) (hsm : ContDiffOn ℝ ∞ φ U) (hinj : InjOn φ U)
    (hdet : ∀ x ∈ U, 0 < (fderiv ℝ φ x).det) (hφO : φ '' closedBall 0 1 ⊆ freeRegion E₀)
    (hmem : ∀ x ∈ closedBall (0 : Space) 1, φ x ∈ E₀.surface.carrier ↔ x ∈ flatPlane) :
    ∃ S' : SurfaceInSpace, S'.carrier = E₀.surface.carrier \ φ '' ball 0 1 ∧
      S'.boundary = E₀.surface.boundary ∪ φ '' (sphere 0 1 ∩ flatPlane) ∧
      S'.frames = {q ∈ E₀.surface.frames | q.1.proj ∉ φ '' ball 0 1} ∧
      S'.normal = {v ∈ E₀.surface.normal | v.proj ∉ φ '' ball 0 1} := by
  have hbij : ∀ x ∈ U, Bijective (fderiv ℝ φ x) := fun x hx => by
    have hi : Injective (fderiv ℝ φ x) :=
      (LinearMap.equivOfDetNeZero (fderiv ℝ φ x : Space →ₗ[ℝ] Space) (hdet x hx).ne').injective
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  obtain ⟨hVo, hf⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hU hsm hinj hbij
  set f : Space → Space := invFunOn φ U
  have hfφ : ∀ p ∈ U, f (φ p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  have hopen : IsOpen (φ '' ball 0 1) :=
    (Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_ball
      (hsm.mono (ball_subset_closedBall.trans hUb)) (hinj.mono (ball_subset_closedBall.trans hUb))
      fun x hx => hbij x (hUb (ball_subset_closedBall hx))).1
  have hclosed : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn (hsm.continuousOn.mono hUb)).isClosed
  have hbd : ∀ y ∈ φ '' closedBall 0 1, y ∉ E₀.surface.boundary :=
    fun y hy => notMem_boundary (hφO hy)
  have hcut : ∀ p ∈ sphere (0 : Space) 1, p ∈ flatPlane →
      E₀.surface.IsCutAt (φ '' ball 0 1)ᶜ (φ p) := by
    intro p hp hpP
    have hpc := sphere_subset_closedBall hp
    have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
    refine ⟨hbd _ (mem_image_of_mem φ hpc), fun y => ‖f y‖ ^ 2 - 1, φ '' U,
      hVo.mem_nhds (mem_image_of_mem φ (hUb hpc)),
      (((contDiff_norm_sq ℝ).comp_contDiffOn hf).sub contDiffOn_const).contMDiffOn,
      by simp [hfφ p (hUb hpc), hp1], ?_, ?_⟩
    · rintro _ ⟨-, z, hz, rfl⟩
      show φ z ∈ _ ↔ 0 ≤ ‖f (φ z)‖ ^ 2 - 1
      rw [hfφ z hz, mem_compl_iff, sub_nonneg, one_le_sq_iff₀ (norm_nonneg _), ← not_lt,
        ← mem_ball_zero_iff]
      refine not_congr ⟨fun ⟨u, hu, e⟩ => ?_, mem_image_of_mem φ⟩
      exact hinj (hUb (ball_subset_closedBall hu)) hz e ▸ hu
    · have hS := (hmem p hpc).2 hpP
      obtain ⟨q, hq, hqx, -⟩ := GlTwo.exists_frame_at E₀.surface hS
      refine ⟨q, hq, hqx, ?_⟩
      obtain ⟨Φ, ρ, hρ, hΦφ, hΦ, -, -, -, -, hΦm⟩ := exists_flattened (isOpen_freeRegion E₀)
        (fun y hy => notMem_boundary hy) hU hUb hsm hinj hdet hφO hmem
      have hpρ : p ∈ ball (0 : Space) ρ := mem_ball_zero_iff.2 (hp1 ▸ hρ)
      have hΦd : DifferentiableAt ℝ Φ p :=
        (hΦ.contDiffAt (isOpen_ball.mem_nhds hpρ)).differentiableAt (by simp)
      have hφd : DifferentiableAt ℝ φ p :=
        (hsm.contDiffAt (hU.mem_nhds (hUb hpc))).differentiableAt (by simp)
      have htan : fderiv ℝ φ p p ∈ tangentPlane E₀.surface (φ p) := by
        rw [← fderiv_eq_of_eqOn_closedBall hpc hΦd hφd hΦφ, ← hΦφ hpc]
        refine mem_tangentPlane_of_mapsTo hΦd hpP ?_ (hΦφ hpc ▸ hbd _ (mem_image_of_mem φ hpc)) hpP
        filter_upwards [isOpen_ball.mem_nhds hpρ] with z hz hzP using (hΦm z hz).2 hzP
      set g : Space → ℝ := fun y => ‖f y‖ ^ 2 - 1
      have hgd : DifferentiableAt ℝ g (φ p) :=
        ((((contDiff_norm_sq ℝ).comp_contDiffOn hf).sub contDiffOn_const).contDiffAt
          (hVo.mem_nhds (mem_image_of_mem φ (hUb hpc)))).differentiableAt (by simp)
      have hne : fderiv ℝ g (φ p) (fderiv ℝ φ p p) = 2 := by
        have h1 : (g ∘ φ) =ᶠ[𝓝 p] fun z => ‖z‖ ^ 2 - 1 := by
          filter_upwards [hU.mem_nhds (hUb hpc)] with z hz
          simp [g, hfφ z hz]
        have h2 := fderiv_comp p hgd hφd
        rw [h1.fderiv_eq,
          ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const (1 : ℝ)).fderiv] at h2
        rw [← ContinuousLinearMap.comp_apply, ← h2]
        simp [hp1]
      have hspan := tangentPlane_eq_span hq
      rw [hqx] at hspan
      rw [hspan] at htan
      obtain ⟨a, b, hab⟩ := (Submodule.mem_span_pair (R := ℝ) (M := Space)).1 htan
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, hqx,
        show q.2.proj = φ p from (proj_snd_of_mem_frames hq).trans hqx]
      by_contra hh
      push Not at hh
      let u₁ : Space := q.1.2
      let u₂ : Space := q.2.2
      rw [show fderiv ℝ φ p p = a • u₁ + b • u₂ from hab.symm, map_add, map_smul, map_smul] at hne
      simp [u₁, u₂, show fderiv ℝ g (φ p) q.1.2 = 0 from hh.1,
        show fderiv ℝ g (φ p) q.2.2 = 0 from hh.2] at hne
  have hcases : ∀ y ∈ E₀.surface.carrier ∩ (φ '' ball 0 1)ᶜ,
      E₀.surface.LiesInAt (φ '' ball 0 1)ᶜ y ∨
        ∃ p ∈ sphere (0 : Space) 1, p ∈ flatPlane ∧ φ p = y := by
    rintro y ⟨hyS, hy⟩
    by_cases hyc : y ∈ φ '' closedBall 0 1
    · obtain ⟨p, hp, rfl⟩ := hyc
      exact Or.inr ⟨p, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hp).eq_of_not_lt
        fun h => hy (mem_image_of_mem φ (mem_ball_zero_iff.2 h))), (hmem p hp).1 hyS, rfl⟩
    · exact Or.inl ⟨_, hclosed.isOpen_compl.mem_nhds hyc,
        fun z hz h => hz.2 (image_mono ball_subset_closedBall h)⟩
  obtain ⟨S', hc, hb, hfr, hn⟩ := E₀.surface.exists_cut hopen.isClosed_compl fun y hy =>
    (hcases y hy).imp id fun ⟨p, hp, hpP, e⟩ => e ▸ hcut p hp hpP
  refine ⟨S', hc, ?_, hfr, hn⟩
  rw [hb]
  ext y
  constructor
  · rintro (⟨hy, -⟩ | ⟨hy, hyl⟩)
    · exact Or.inl hy
    · obtain h | ⟨p, hp, hpP, rfl⟩ := hcases y hy
      · exact absurd h hyl
      · exact Or.inr ⟨p, ⟨hp, hpP⟩, rfl⟩
  · rintro (hy | ⟨p, ⟨hp, hpP⟩, rfl⟩)
    · exact Or.inl ⟨hy, fun h => hbd y (image_mono ball_subset_closedBall h) hy⟩
    · refine Or.inr ⟨⟨(hmem p (sphere_subset_closedBall hp)).2 hpP, ?_⟩,
        (hcut p hp hpP).not_liesInAt⟩
      rintro ⟨u, hu, e⟩
      rw [hinj (hUb (ball_subset_closedBall hu)) (hUb (sphere_subset_closedBall hp)) e,
        mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hp] at hu
      exact lt_irrefl _ hu

/-- A small box about the origin, with the third coordinate bounded by an arctangent. -/
def squeeze (r : ℝ) (x : Space) : Space := !₂[r * x 0, r * x 1, r * Real.arctan (x 2 / r), r * x 3]

theorem contDiff_squeeze (r : ℝ) : ContDiff ℝ ∞ (squeeze r) := by
  have hx : ∀ i, ContDiff ℝ ∞ fun x : Space => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [squeeze] using contDiff_const.mul (hx 0)
  · simpa [squeeze] using contDiff_const.mul (hx 1)
  · simpa [squeeze] using contDiff_const.mul (Real.contDiff_arctan.comp ((hx 2).div_const r))
  · simpa [squeeze] using contDiff_const.mul (hx 3)

theorem fderiv_squeeze {r : ℝ} (hr : r ≠ 0) (x v : Space) :
    fderiv ℝ (squeeze r) x v = !₂[r * v 0, r * v 1, (1 + (x 2 / r) ^ 2)⁻¹ * v 2, r * v 3] := by
  have hd : DifferentiableAt ℝ (squeeze r) x := (contDiff_squeeze r).differentiable (by simp) x
  have hi : ∀ i, fderiv ℝ (squeeze r) x v i = fderiv ℝ (fun y => squeeze r y i) x v := fun i => by
    have e := ((EuclideanSpace.proj i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    exact (congrArg (fun L : Space →L[ℝ] ℝ => L v) e).symm
  have hp : ∀ i, HasFDerivAt (fun y : Space => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  ext i
  rw [hi]
  fin_cases i <;> simp only [squeeze]
  · simp [((hp 0).const_mul r).fderiv]
  · simp [((hp 1).const_mul r).fderiv]
  · simp [((((hp 2).mul_const r⁻¹).arctan).const_mul r).fderiv, div_eq_mul_inv]
    field_simp
  · simp [((hp 3).const_mul r).fderiv]

theorem injective_squeeze {r : ℝ} (hr : r ≠ 0) : Injective (squeeze r) := fun a b h => by
  have hi : ∀ i, squeeze r a i = squeeze r b i := fun i => by rw [h]
  ext i
  fin_cases i
  · simpa [squeeze, hr] using hi 0
  · simpa [squeeze, hr] using hi 1
  · have := hi 2
    simp [squeeze, hr] at this
    exact this
  · simpa [squeeze, hr] using hi 3

theorem squeeze_mem_iff {r : ℝ} (hr : r ≠ 0) (x : Space) :
    squeeze r x ∈ flatPlane ↔ x ∈ flatPlane := by
  simp [mem_flatPlane, squeeze, hr]

theorem norm_squeeze_le {r : ℝ} (hr : 0 < r) {x : Space} (hx : x ∈ closedBall (0 : Space) 1) :
    ‖squeeze r x‖ ≤ 5 * r := by
  have hxi : ∀ i, |x i| ≤ 1 := fun i =>
    (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.1 hx)
  have ha : |Real.arctan (x 2 / r)| ≤ 2 := abs_le.2
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan (x 2 / r), Real.pi_le_four],
      by linarith [Real.arctan_lt_pi_div_two (x 2 / r), Real.pi_le_four]⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  simp [Fin.sum_univ_four, squeeze, mul_pow]
  nlinarith [sq_le_sq' (abs_le.1 (hxi 0)).1 (abs_le.1 (hxi 0)).2,
    sq_le_sq' (abs_le.1 (hxi 1)).1 (abs_le.1 (hxi 1)).2,
    sq_le_sq' (abs_le.1 (hxi 3)).1 (abs_le.1 (hxi 3)).2,
    sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2, sq_nonneg r]

/-- The points of the round unknot are those of the great circle in the plane. -/
theorem image_roundUnknot_carrier :
    (Subtype.val : sphere (0 : Space) 1 → Space) '' roundUnknot.carrier =
      sphere 0 1 ∩ (flatPlane : Set Space) := by
  have e : ∀ t, ((Knot.SphereTube.greatCircle 0 t : sphere (0 : Space) 1) : Space) =
      circlePoint t := fun t => by
    rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
    simp [circlePoint]
  rw [CapDiagram.carrier_roundUnknot, ← range_comp]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    rw [comp_apply, e]
    exact circlePoint_mem t
  · rintro ⟨hx, hxP⟩
    obtain ⟨t, rfl⟩ := exists_circlePoint_eq hx hxP
    exact ⟨t, e t⟩

/-- The surface cut by a ball away from the free region crosses the same spheres. -/
theorem crosses_of_cut {S' : SurfaceInSpace} {c : Set Space}
    (hc : S'.carrier = E₀.surface.carrier \ c) (hfr : S'.frames = {q ∈ E₀.surface.frames | q.1.proj ∉ c})
    (hn : S'.normal = {v ∈ E₀.surface.normal | v.proj ∉ c}) {b b' : Ball (Manifold.Orientation.euclidean 4)}
    {K : SphereLink} (hb : EqOn b'.toFun b.toFun (closedBall 0 1))
    (hd : ∀ p : sphere (0 : Space) 1, b.sphereMap p ∉ c) (h : E₀.surface.Crosses b K) :
    S'.Crosses b' K := by
  have hs : b'.sphereMap = b.sphereMap := funext fun p => hb (sphere_subset_closedBall p.2)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · rw [hs, hc, ← h1]
    ext y
    exact ⟨fun ⟨⟨hy, _⟩, hy'⟩ => ⟨hy, hy'⟩,
      fun ⟨hy, hy'⟩ => ⟨⟨hy, (by obtain ⟨p, rfl⟩ := hy'; exact hd p)⟩, hy'⟩⟩
  · obtain ⟨a, ha, hq⟩ := h2 v hv
    refine ⟨a, ha, hfr ▸ ?_⟩
    have e : mfderiv (𝓡 4) (𝓡 4) b'.toFun v.proj = mfderiv (𝓡 4) (𝓡 4) b.toFun v.proj := by
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      exact fderiv_eq_of_eqOn_closedBall (sphere_subset_closedBall v.proj.2)
        (mdifferentiableAt_iff_differentiableAt.1
          (b'.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2)))
        (mdifferentiableAt_iff_differentiableAt.1
          (b.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))) hb
    rw [e, hs, hb (sphere_subset_closedBall v.proj.2)]
    exact ⟨hq, hd v.proj⟩
  · rw [hs, hn]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨h3 (mem_image_of_mem _ hv), hd v.proj⟩

end DotSlide

open DotSlide in
/-- **Dots with a given ball.**  A ball off the other balls which meets the surface in its flat
disc, and which the surface crosses along the round unknot, dots the diagram. -/
theorem Diagram.exists_isDottedOn_of_crosses {ι : Type} [Finite ι] {L : ι → SphereLink}
    {T : SphereLink} {E₀ : Diagram L T} (dot : Ball (Manifold.Orientation.euclidean 4))
    (hdot : dot.image ⊆ DotSlide.freeRegion E₀)
    (hinter : dot.image ∩ E₀.surface.carrier = dot.toFun '' flatDisc)
    (hcross : E₀.surface.Crosses dot roundUnknot) :
    ∃ D : Diagram (fun b : Option ι => b.elim roundUnknot L) T,
      E₀.IsDottedOn D ∧ D.ball none = dot ∧ ∀ i, D.ball (some i) = E₀.ball i := by
  obtain ⟨U, hU, hUb, hsm, hinj, hpres, -⟩ := dot.exists_open'
  set φ := dot.toFun
  have hmem : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      φ x ∈ E₀.surface.carrier ↔ x ∈ flatPlane := fun x hx => DotSlide.dot_mem_iff hinter hx
  obtain ⟨S', hc, hbd, hfr, hn⟩ := DotSlide.exists_dotCut hU hUb
    (contMDiffOn_iff_contDiffOn.1 hsm) hinj
    (fun x hx => Manifold.Orientation.det_pos_of_preservesAt_euclidean (hpres x hx)) hdot hmem
  have hball : ∀ i, Disjoint dot.image (E₀.ball i).image := fun i =>
    disjoint_left.2 fun y hy hy' => (hdot hy).2 (mem_iUnion.2 ⟨i, hy'⟩)
  have hfree : ∀ i (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (E₀.ball i).sphereMap q ∉ φ '' Metric.ball 0 1 := fun i q h =>
    (hdot (image_mono ball_subset_closedBall h)).2
      (mem_iUnion.2 ⟨i, mem_image_of_mem _ (sphere_subset_closedBall q.2)⟩)
  have hstd : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Ball.standard.sphereMap q ∉ φ '' Metric.ball 0 1 := fun q h => by
    have := mem_ball_zero_iff.1 (hdot (image_mono ball_subset_closedBall h)).1
    rw [show ‖Ball.standard.sphereMap q‖ = 1 from mem_sphere_zero_iff_norm.1 q.2] at this
    exact lt_irrefl _ this
  have hK : dot.sphereMap '' roundUnknot.carrier =
      φ '' (sphere 0 1 ∩ (flatPlane : Set (EuclideanSpace ℝ (Fin 4)))) := by
    rw [← DotSlide.image_roundUnknot_carrier, ← image_comp]
    rfl
  refine ⟨{
    ball := fun b => b.elim dot E₀.ball
    surface := S'
    disjoint' := ?_
    inter_image' := ?_
    crosses' := ?_
    image_subset' := ?_
    carrier_subset' := hc.le.trans (sdiff_subset.trans E₀.carrier_subset')
    crosses_standard' :=
      DotSlide.crosses_of_cut hc hfr hn (fun _ _ => rfl) hstd E₀.crosses_standard'
    boundary_eq' := ?_ }, ⟨fun i _ _ => rfl, hinter, hc, hfr, hn⟩, rfl, fun _ => rfl⟩
  · rintro (_ | i) (_ | j) h
    · exact absurd rfl h
    · exact hball j
    · exact (hball i).symm
    · exact E₀.disjoint' fun e => h (congrArg some e)
  · rintro (_ | i)
    · show S'.carrier ∩ dot.image = dot.sphereMap '' roundUnknot.carrier
      rw [hK, hc]
      ext y
      constructor
      · rintro ⟨⟨hy, hyb⟩, x, hx, rfl⟩
        refine ⟨x, ⟨mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hx).eq_of_not_lt
          fun h => hyb (mem_image_of_mem φ (mem_ball_zero_iff.2 h))), (hmem x hx).1 hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxP⟩, rfl⟩
        have hxc := sphere_subset_closedBall hx
        exact ⟨⟨(hmem x hxc).2 hxP, dot.sphereMap_notMem_image_ball ⟨x, hx⟩⟩,
          mem_image_of_mem φ hxc⟩
    · show S'.carrier ∩ (E₀.ball i).image = _
      refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
      · exact (E₀.inter_image' i).subset ⟨(hc.subset hy.1).1, hy.2⟩
      · obtain ⟨q, -, rfl⟩ := id hy
        exact ⟨hc.superset ⟨((E₀.inter_image' i).superset hy).1, hfree i q⟩,
          ((E₀.inter_image' i).superset hy).2⟩
  · rintro (_ | i)
    · exact DotSlide.crosses_of_cut hc hfr hn (fun _ _ => rfl) dot.sphereMap_notMem_image_ball hcross
    · exact DotSlide.crosses_of_cut hc hfr hn (fun _ _ => rfl) (hfree i) (E₀.crosses' i)
  · rintro (_ | i)
    · exact fun y hy => (hdot hy).1
    · exact E₀.image_subset' i
  · rw [hbd, E₀.boundary_eq', ← hK, iUnion_option, union_assoc]
    exact congrArg (_ ∪ ·) (union_comm _ _)

open DotSlide in
/-- **Dots exist.**  In every neighbourhood of an interior point of the surface there is a dotted
diagram with the centre of its dot there and with `e₂` carried to the framing along the disc. -/
theorem Diagram.exists_isDottedOn {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (E₀ : Diagram L T) {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ E₀.surface.carrier)
    (hpb : p ∉ E₀.surface.boundary) {O : Set (EuclideanSpace ℝ (Fin 4))} (hO : IsOpen O)
    (hpO : p ∈ O) :
    ∃ D : Diagram (fun b : Option ι => b.elim roundUnknot L) T,
      E₀.IsDottedOn D ∧ (D.ball none).image ⊆ O ∧ (D.ball none).toFun 0 = p ∧
      ∀ x ∈ flatDisc, (⟨(D.ball none).toFun x,
        fderiv ℝ (D.ball none).toFun x (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ E₀.surface.normal := by
  have hpF := mem_freeRegion hp hpb
  obtain ⟨Ψ, W, hΨ, h0W, hΨ0, hΨn⟩ :=
    exists_sheetChart E₀.surface ((isOpen_freeRegion E₀).inter hO) hp ⟨hpF, hpO⟩ hpb
  obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΨ.isOpen.mem_nhds h0W)
  set r := δ / 5
  have hr : 0 < r := by positivity
  set φ : Space → Space := fun x => Ψ (squeeze r x)
  set U : Set Space := squeeze r ⁻¹' W
  have hU : IsOpen U := hΨ.isOpen.preimage (contDiff_squeeze r).continuous
  have hUb : closedBall (0 : Space) 1 ⊆ U := fun x hx => hδW (mem_closedBall_zero_iff.2
    ((norm_squeeze_le hr hx).trans (by simp [r]; linarith)))
  have hsm : ContDiffOn ℝ ∞ φ U :=
    hΨ.contDiffOn.comp (contDiff_squeeze r).contDiffOn fun x hx => hx
  have hinj : InjOn φ U := fun a ha b hb e => injective_squeeze hr.ne' (hΨ.injOn ha hb e)
  have hd : ∀ x ∈ U, fderiv ℝ φ x =
      (fderiv ℝ Ψ (squeeze r x)).comp (fderiv ℝ (squeeze r) x) := fun x hx =>
    fderiv_comp x (hΨ.differentiableAt hx) ((contDiff_squeeze r).differentiable (by simp) x)
  have hdet : ∀ x ∈ U, 0 < (fderiv ℝ φ x).det := fun x hx => by
    show 0 < LinearMap.det _
    rw [hd x hx, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos (hΨ.det_pos _ hx) ?_
    show 0 < (fderiv ℝ (squeeze r) x).det
    rw [det_eq_planeDet_mul _ (fun a ha => by
      rw [fderiv_squeeze hr.ne']
      simp [mem_flatPlane, ha.1, ha.2]) (by simp [fderiv_squeeze hr.ne', planeNormal])]
    simp [fderiv_squeeze hr.ne', planeDet, planeNormal]
    positivity
  have hφ0 : φ 0 = p := by
    show Ψ (squeeze r 0) = p
    rw [show squeeze r 0 = 0 by ext i; fin_cases i <;> simp [squeeze], hΨ0]
  have hφim : φ '' closedBall 0 1 ⊆ freeRegion E₀ ∩ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact hΨ.mapsTo (hUb hx)
  have hmem : ∀ x ∈ closedBall (0 : Space) 1, φ x ∈ E₀.surface.carrier ↔ x ∈ flatPlane :=
    fun x hx => (hΨ.mem_iff _ (hUb hx)).trans (squeeze_mem_iff hr.ne' x)
  have hnor : ∀ x ∈ closedBall (0 : Space) 1, x ∈ flatPlane →
      (⟨φ x, fderiv ℝ φ x planeNormal⟩ : TangentBundle (𝓡 4) Space) ∈ E₀.surface.normal := by
    intro x hx hxP
    rw [hd x (hUb hx), ContinuousLinearMap.comp_apply,
      show fderiv ℝ (squeeze r) x planeNormal = planeNormal by
        rw [fderiv_squeeze hr.ne']
        ext i
        fin_cases i <;> simp [planeNormal, hxP.1]]
    exact hΨn _ (hUb hx) ((squeeze_mem_iff hr.ne' x).2 hxP)
  let dot : Ball (Manifold.Orientation.euclidean 4) :=
    { toFun := φ
      exists_open' := ⟨U, hU, hUb, hsm.contMDiffOn, hinj,
        fun x hx => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hdet x hx),
        fun _ _ => BoundarylessManifold.isInteriorPoint⟩ }
  have hinter : dot.image ∩ E₀.surface.carrier = φ '' flatDisc := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact mem_image_of_mem φ (mem_flatDisc_iff.2 ⟨hx, (hmem x hx).1 hy⟩)
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxc, hxP⟩ := mem_flatDisc_iff.1 hx
      exact ⟨mem_image_of_mem φ hxc, (hmem x hxc).2 hxP⟩
  have : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hK : dot.sphereMap '' roundUnknot.carrier = φ '' (sphere 0 1 ∩ (flatPlane : Set Space)) := by
    rw [← image_roundUnknot_carrier, ← image_comp]
    rfl
  have hcross : E₀.surface.Crosses dot roundUnknot := by
    have htm : ∀ v : TangentBundle (𝓡 3) (sphere (0 : Space) 1),
        tangentMap (𝓡 3) (𝓡 4) dot.sphereMap v = tangentMap (𝓡 4) (𝓡 4) φ
          (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space) v) := fun v =>
      tangentMap_comp_at v (dot.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
        (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · rw [hK]
      ext y
      constructor
      · rintro ⟨hy, q, rfl⟩
        exact mem_image_of_mem φ ⟨q.2, (hmem q (sphere_subset_closedBall q.2)).1 hy⟩
      · rintro ⟨x, ⟨hx, hxP⟩, rfl⟩
        exact ⟨(hmem x (sphere_subset_closedBall hx)).2 hxP, ⟨x, hx⟩, rfl⟩
    · obtain ⟨t, c, hc0, rfl⟩ := hv
      have hcp : ((Knot.SphereTube.greatCircle 0 t : sphere (0 : Space) 1) : Space) =
          circlePoint t := by
        rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
        simp [circlePoint]
      refine ⟨circlePoint t, ?_, ?_⟩
      · rw [hcp, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (circlePoint_mem t).1]
        norm_num
      · have e : tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space)
            (⟨Knot.SphereTube.greatCircle 0 t,
              c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) t (1 : ℝ)⟩ :
                TangentBundle (𝓡 3) (sphere (0 : Space) 1)) =
            ⟨circlePoint t, c • !₂[-circlePoint t 1, circlePoint t 0, 0, 0]⟩ := by
          refine Bundle.TotalSpace.ext hcp (heq_of_eq ?_)
          refine (FlatDisc.mfderiv_coe_greatCircle t c).trans ?_
          rw [FlatDisc.plane_apply]
          refine PiLp.ext fun i => ?_
          fin_cases i <;> simp [circlePoint]
        rw [htm, e, tangentMap_space, mfderiv_eq_fderiv, show dot.toFun = φ from rfl, hcp]
        have hxc := sphere_subset_closedBall (circlePoint_mem t).1
        dsimp only
        rw [hd _ (hUb hxc)]
        have hs : ∀ a ∈ flatPlane, fderiv ℝ (squeeze r) (circlePoint t) a = r • a := fun a ha => by
          rw [fderiv_squeeze hr.ne']
          ext i
          fin_cases i <;> simp [ha.1, ha.2]
        have h2 : c • (!₂[-circlePoint t 1, circlePoint t 0, 0, 0] : Space) ∈ flatPlane :=
          flatPlane.smul_mem _ (by simp [mem_flatPlane])
        refine (hΨ.frames_iff _ (hUb hxc)
          ((squeeze_mem_iff hr.ne' _).2 (circlePoint_mem t).2) _ _).2
          ⟨r • circlePoint t, flatPlane.smul_mem _ (circlePoint_mem t).2,
            r • c • !₂[-circlePoint t 1, circlePoint t 0, 0, 0], flatPlane.smul_mem _ h2,
            (congrArg (fderiv ℝ Ψ (squeeze r (circlePoint t))) (hs _ (circlePoint_mem t).2)).symm,
            (congrArg (fderiv ℝ Ψ (squeeze r (circlePoint t))) (hs _ h2)).symm, ?_⟩
        simp [planeDet, circlePoint]
        nlinarith [mul_pos (mul_pos hr hr) hc0, Real.cos_sq_add_sin_sq t]
    · rintro _ ⟨v, ⟨t, rfl⟩, rfl⟩
      rw [htm, FlatDisc.tangentMap_coe_coreField, tangentMap_space]
      have e : FlatDisc.plane !₂[Real.cos t, Real.sin t] = circlePoint t := by
        rw [FlatDisc.plane_apply]
        simp [circlePoint]
      rw [e]
      exact hnor _ (sphere_subset_closedBall (circlePoint_mem t).1) (circlePoint_mem t).2
  obtain ⟨D, hD, hDb, -⟩ :=
    Diagram.exists_isDottedOn_of_crosses dot (hφim.trans inter_subset_left) hinter hcross
  refine ⟨D, hD, hDb ▸ fun y hy => (hφim hy).2, hDb ▸ hφ0, fun x hx => ?_⟩
  obtain ⟨hxc, hxP⟩ := mem_flatDisc_iff.1 hx
  rw [hDb]
  exact hnor x hxc hxP

end Lasagna

end
