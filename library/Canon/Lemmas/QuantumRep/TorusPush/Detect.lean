/-
A band that the push along the longitude moves to another class of the operator space.
-/
import Canon.Lemmas.QuantumRep.TorusPush.Isotopy
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.AnnulusCore
import Canon.Lemmas.QuantumRep.Induced

/-!
# The push along the longitude moves a band to minus itself

Let `L` be the vertical band over the meridian `coreCurve` of the holed torus.  Its image in the
shell does not link the thin unknot, while the image of its turn by the end of the push along
the longitude links it an odd number of times; the framings agree.  So the functional of the
colour `1` takes opposite, non-zero values on the two (`exists_turned_bands`).
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep.TorusPush

/-- The meridian `s ↦ (exp (2 π i s), -1)`. -/
def coreCurve (s : ℝ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * s), Circle.exp Real.pi)

/-- The meridian lies in the holed torus. -/
theorem coreCurve_mem (s : ℝ) : coreCurve s ∈ holedTorus := fun h => by
  have h1 : 0 ≤ ((coreCurve s).2 : ℂ).re := h.1.2.2
  simp [coreCurve, Circle.coe_exp] at h1
  linarith

/-- The meridian in the punctured holed torus. -/
def puncturedCurve (s : ℝ) : punctured ({basePoint} : Set holedTorus) :=
  ⟨⟨coreCurve s, coreCurve_mem s⟩, by
    rw [mem_punctured, closure_singleton, mem_singleton_iff]
    intro h
    have h' : (Circle.exp Real.pi : ℂ) = 1 :=
      congrArg (fun x : holedTorus => ((x : Circle × Circle).2 : ℂ)) h
    norm_num [Circle.coe_exp] at h'⟩

/-- The vertical band over the meridian. -/
def meridianBand : Fin 1 → ℝ × ℝ → punctured ({basePoint} : Set holedTorus) × ℝ :=
  fun _ => Skein.verticalBand puncturedCurve (fun _ => 0) 1

/-- The band over the meridian turned by `u`, in space. -/
def spaceBand (u : ℝ) : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun i p => shell (turn u (((meridianBand i p).1 : holedTorus) : Circle × Circle),
    (meridianBand i p).2)

/-- The band over the meridian is a band of the thickened punctured holed torus. -/
theorem isBandFamily_meridianBand :
    Skein.IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) meridianBand := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
    contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).contMDiff
      (f := fun t : ℝ => 2 * Real.pi * t))
  have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ coreCurve := h1.prodMk contMDiff_const
  have hs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ puncturedCurve :=
    (ContMDiff.subtypeVal_comp_iff (punctured ({basePoint} : Set holedTorus)) _).1
      ((ContMDiff.subtypeVal_comp_iff holedTorus _).1 hc)
  refine Skein.isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => puncturedCurve)
    (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos) (fun _ => hs) (fun _ t => ?_)
    (fun _ t h0 => ?_) (fun _ t t' e => ?_)
    (fun i j hij _ => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  · refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    show Circle.exp (2 * Real.pi * (t + 1)) = Circle.exp (2 * Real.pi * t)
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · set f : punctured ({basePoint} : Set holedTorus) → Circle :=
      fun q => ((q : holedTorus) : Circle × Circle).1 with hf
    have hfd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 1) f (puncturedCurve t) :=
      (contMDiff_fst.comp ((contMDiff_subtype_val (n := 1)).comp
        contMDiff_subtype_val)).mdifferentiableAt one_ne_zero
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * Real.pi * t)) t =
        (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) f (puncturedCurve t)).comp
          (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) puncturedCurve t) :=
      mfderiv_comp t hfd (hs.mdifferentiableAt (by simp))
    rw [h0, ContinuousLinearMap.comp_zero] at hcomp
    have h2 := Torus.mfderiv_circleExp_comp_mul (2 * Real.pi) t
    have h3 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * Real.pi * t)) t (1 : ℝ) :
        EuclideanSpace ℝ (Fin 1)) = 0 := by
      rw [hcomp]
      rfl
    rw [h3] at h2
    exact smul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Manifold.circleExpVelocity_ne_zero _) h2.symm
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * Real.pi * t = 2 * Real.pi * t' + m * (2 * Real.pi) :=
      Circle.exp_eq_exp.1 (congrArg (fun q : punctured ({basePoint} : Set holedTorus) =>
        ((q : holedTorus) : Circle × Circle).1) e)
    refine ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    push_cast
    linarith

/-- The turned band is a band of space. -/
theorem isBandFamily_spaceBand (u : ℝ) : Skein.IsBandFamily (𝓡 3) (spaceBand u) := by
  set w : punctured ({basePoint} : Set holedTorus) → Circle × Circle :=
    fun q => turn u ((q : holedTorus) : Circle × Circle) with hw
  have hwc : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ w :=
    (contMDiff_turn_apply u).comp (contMDiff_subtype_val.comp contMDiff_subtype_val)
  have hwo : ((Surface.torusOrientation.restrictOpens holedTorus).restrictOpens
      (punctured ({basePoint} : Set holedTorus))).Preserves Surface.torusOrientation w := by
    intro q
    have hval : ∀ U : TopologicalSpace.Opens (Circle × Circle), ∀ x : U,
        MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
          (Subtype.val : U → Circle × Circle) x := fun U x =>
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have h1 : ((Surface.torusOrientation.restrictOpens holedTorus).restrictOpens
        (punctured ({basePoint} : Set holedTorus))).PreservesAt Surface.torusOrientation
        (fun q => ((q : holedTorus) : Circle × Circle)) q :=
      Manifold.Orientation.PreservesAt.comp
        (Surface.torusOrientation.restrictOpens_preserves holedTorus (q : holedTorus))
        ((Surface.torusOrientation.restrictOpens holedTorus).restrictOpens_preserves
          (punctured ({basePoint} : Set holedTorus)) q)
        (hval holedTorus q) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    exact Manifold.Orientation.PreservesAt.comp (g := turn u) (preserves_turn u _) h1
      ((contMDiff_turn_apply u).mdifferentiableAt (by simp))
      (((contMDiff_subtype_val (n := 1)).comp contMDiff_subtype_val).mdifferentiableAt
        one_ne_zero)
  have hg : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map w id) := hwc.prodMap (contMDiff_id : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ))
  have hgo := Manifold.Orientation.Preserves.prodMap hwo
    (Manifold.Orientation.Preserves.id Manifold3.realLine) (hwc.mdifferentiable (by simp))
    mdifferentiable_id
  refine isBandFamily_meridianBand.comp_of_preserves (o := shellOrientation)
    (o' := Manifold.Orientation.euclidean 3) (j := shell ∘ Prod.map w id)
    (contMDiff_shell.comp hg) ?_ fun q => (preserves_shell _).comp (hgo q)
      (contMDiff_shell.mdifferentiableAt (by simp)) ((hg q).mdifferentiableAt (by simp))
  exact injective_shell.comp ((((turnDiffeomorph u).injective).comp
    (Subtype.val_injective.comp Subtype.val_injective)).prodMap injective_id)

/-- The turned meridian is a swept loop. -/
theorem turn_coreCurve (u s : ℝ) :
    turn u (coreCurve s) =
      sweptLoop (⟨fun x => u * profile x, continuous_const.mul contDiff_profile.continuous⟩)
        (Circle.exp (2 * Real.pi * s)) := by
  simp [turn, coreCurve, sweptLoop, Circle.exp_add]

/-- The meridian and its full turn are fixed by `openPoint`. -/
theorem openPoint_turn_coreCurve {u : ℝ} (hu : u = 0 ∨ u = 1) (s : ℝ) :
    openPoint (turn u (coreCurve s)) = turn u (coreCurve s) := by
  refine openPoint_of_notMem_moved ?_
  rintro ⟨z, hz, hze⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  obtain ⟨-, eb, ec, -⟩ := re_im_cover z
  have hzi := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  have hzr := (Complex.abs_re_le_norm z).trans hz
  have hpos : 0 < ((cover z).2 : ℂ).re := by
    rw [ec]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, hzi.1],
      by linarith [Real.pi_gt_three, hzi.2]⟩
  have him : 3 / 5 ≤ ((cover z).1 : ℂ).im := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := z.re)
    have h2 : z.re ^ 2 ≤ 16 / 25 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg z.re]
    rw [eb]
    linarith
  rw [hze] at hpos him
  simp only [turn] at hpos him
  rcases hu with rfl | rfl
  · simp [coreCurve, Circle.coe_exp] at hpos
    linarith
  · rw [one_mul, profile_of_ge him, mul_one, Circle.exp_two_pi, mul_one] at hpos
    simp [coreCurve, Circle.coe_exp] at hpos
    linarith

/-- The turns `0` and `1` of the meridian avoid the window. -/
theorem turn_coreCurve_notMem_window {u : ℝ} (hu : u = 0 ∨ u = 1) (s : ℝ) :
    turn u (coreCurve s) ∉ window := by
  rcases hu with rfl | rfl
  · rw [turn_zero]
    intro h
    have h1 : 0 ≤ ((coreCurve s).2 : ℂ).re := h.2.2
    simp [coreCurve, Circle.coe_exp] at h1
    linarith
  · rw [turn_coreCurve]
    refine sweptLoop_notMem_window (fun x hx => ?_) (fun x hx => ?_) _
    · simp [profile_of_le (show x ≤ 1 / 5 by linarith [hx.2])]
    · simp [profile_of_ge (show 3 / 5 ≤ x by linarith [hx.1])]

/-- The turns `0` and `1` of the band miss the thin band. -/
theorem disjoint_spaceBand_thinBand {u : ℝ} (hu : u = 0 ∨ u = 1) :
    Disjoint (Skein.bandSet (spaceBand u)) (Skein.bandSet thinBand) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, s, t, -, rfl⟩
  exact shell_notMem_thinBand (turn_coreCurve_notMem_window hu s) _

/-- **The linking of a turned band with the thin unknot.**  For `u = 0` the core linking of the
two bands is zero, for `u = 1` an odd multiple of `4π`. -/
theorem exists_core_linking {u : ℝ} (hu : u = 0 ∨ u = 1)
    (hb : Skein.IsBandFamily (𝓡 3) (Fin.append (spaceBand u) thinBand)) :
    ∃ m : ℤ, GaussLinking.gaussLinking 1
        (Skein.edgeCurve (Fin.append (spaceBand u) thinBand) (Fin.castAdd 1 0) 0)
        (Skein.edgeCurve (Fin.append (spaceBand u) thinBand) (Fin.natAdd 1 0) 0) =
      4 * Real.pi * m ∧ (u = 0 → m = 0) ∧ (u = 1 → Odd m) := by
  set φ : C(ℝ, ℝ) := ⟨fun x => u * profile x, continuous_const.mul contDiff_profile.continuous⟩
    with hφ
  have hwin : ∀ ζ : Circle, sweptLoop φ ζ ∉ window := by
    intro ζ
    obtain ⟨x, rfl⟩ := Circle.exp_surjective ζ
    have h := turn_coreCurve_notMem_window hu (x / (2 * Real.pi))
    rwa [turn_coreCurve, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h
  set β : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => shell (sweptLoop φ p.1, p.2), contMDiff_shell.continuous.comp
      (((sweptLoop φ).continuous.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩ with hβ
  have hβi : Injective β := fun p q h => by
    have h' := Prod.mk.injEq .. ▸ injective_shell h
    exact Prod.ext (congrArg Prod.fst h'.1 :) (Subtype.ext h'.2)
  have hband : ∀ s t : ℝ, spaceBand u 0 (s, t) =
      shell (sweptLoop φ (Circle.exp (2 * Real.pi * s)), t) := fun s t => by
    show shell (turn u (coreCurve s), 0 + 1 * t) = _
    rw [turn_coreCurve, zero_add, one_mul]
  have hr : range β = Skein.band (Fin.append (spaceBand u) thinBand) (Fin.castAdd 1 0) := by
    ext x
    constructor
    · rintro ⟨⟨ζ, t⟩, rfl⟩
      obtain ⟨y, rfl⟩ := Circle.exp_surjective ζ
      refine ⟨(y / (2 * Real.pi), t), ⟨mem_univ _, t.2⟩, ?_⟩
      rw [Fin.append_left, hband, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      rfl
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨(Circle.exp (2 * Real.pi * s), ⟨t, ht⟩), ?_⟩
      rw [Fin.append_left, hband]
      rfl
  have hZ : Skein.band thinBand 0 =
      Skein.band (Fin.append (spaceBand u) thinBand) (Fin.natAdd 1 0) := by
    simp only [Skein.band, Fin.append_right]
  set ℓ : C(Circle, ↥(range thinEdge)ᶜ) :=
    ⟨fun ζ => ⟨shell (sweptLoop φ ζ, 1), shell_notMem_thinEdge (hwin ζ) 1⟩,
      (contMDiff_shell.continuous.comp
        ((sweptLoop φ).continuous.prodMk continuous_const)).subtype_mk _⟩ with hℓ
  obtain ⟨ε, hε, h⟩ := hb.exists_gaussLinking_core_eq_loopLinking
    (show (Fin.castAdd 1 0 : Fin (1 + 1)) ≠ Fin.natAdd 1 0 by decide) isBandFamily_thinBand hZ
    β hβi hr ℓ fun ζ => rfl
  refine ⟨ε * edgeLinking ℓ, ?_, fun h0 => ?_, fun h1 => ?_⟩
  · rw [Int.cast_mul, ← mul_assoc]
    exact h
  · subst h0
    have h0' : φ = 0 := by ext; simp [hφ]
    rw [edgeLinking_sweptLoop_zero ℓ
      (fun ζ => congrArg (fun ψ => shell (sweptLoop ψ ζ, (1 : ℝ))) h0'), mul_zero]
  · subst h1
    have hodd : Odd (edgeLinking ℓ) := by
      refine odd_edgeLinking_sweptLoop (φ := φ) (fun x hx => ?_) (fun x hx => ?_) ℓ fun ζ => rfl
      · simp [hφ, profile_of_le (show x ≤ 1 / 5 by linarith [hx.2])]
      · simp [hφ, profile_of_ge (show 3 / 5 ≤ x by linarith [hx.1])]
    rcases hε with rfl | rfl
    · simpa using hodd
    · simpa using hodd

/-- The turned band has the framing of the band. -/
theorem framingIntegral_spaceBand :
    Skein.framingIntegral (spaceBand 0) = Skein.framingIntegral (spaceBand 1) := by
  refine Skein.framingIntegral_eq_of_family (F := spaceBand) (fun i => ?_)
    fun u _ => isBandFamily_spaceBand u
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ =>
        (turn p.1 (((meridianBand i p.2).1 : holedTorus) : Circle × Circle),
          (meridianBand i p.2).2) := by
    have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × ℝ × ℝ => meridianBand i p.2 :=
      (isBandFamily_meridianBand.1 i).comp contDiff_snd.contMDiff
    exact (contMDiff_turn.comp (contDiff_fst.contMDiff.prodMk
      ((contMDiff_subtype_val.comp contMDiff_subtype_val).comp (contMDiff_fst.comp hb)))).prodMk
      (contMDiff_snd.comp hb)
  exact contMDiff_shell.comp h

/-- The total linking integral of a turned band and the thin band. -/
theorem totalLinkingIntegral_append_spaceBand (u : ℝ)
    (hb : Skein.IsBandFamily (𝓡 3) (Fin.append (spaceBand u) thinBand)) :
    Skein.totalLinkingIntegral (Fin.append (spaceBand u) thinBand) =
      Skein.framingIntegral (spaceBand u) + Skein.framingIntegral thinBand +
        2 * GaussLinking.gaussLinking 1
          (Skein.edgeCurve (Fin.append (spaceBand u) thinBand) (Fin.castAdd 1 0) 0)
          (Skein.edgeCurve (Fin.append (spaceBand u) thinBand) (Fin.natAdd 1 0) 0) := by
  set b := Fin.append (spaceBand u) thinBand with hbdef
  have hne : (Fin.castAdd 1 0 : Fin (1 + 1)) ≠ Fin.natAdd 1 0 := by decide
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have h2 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hl : ∀ t, Skein.edgeCurve b (Fin.castAdd 1 0) t = Skein.edgeCurve (spaceBand u) 0 t :=
    fun t => by unfold Skein.edgeCurve; rw [hbdef, Fin.append_left]
  have hr : ∀ t, Skein.edgeCurve b (Fin.natAdd 1 0) t = Skein.edgeCurve thinBand 0 t :=
    fun t => by unfold Skein.edgeCurve; rw [hbdef, Fin.append_right]
  have hlr := hb.gaussLinking_edgeCurve_eq hne h1 h2
  have hrl := (hb.gaussLinking_edgeCurve_eq hne.symm h1 h2).trans
    (GaussLinking.gaussLinking_symm zero_le_one
      (hb.contDiff_edgeCurve_apply (Fin.natAdd 1 0) 0 ENat.LEInfty.out)
      (hb.contDiff_edgeCurve_apply (Fin.castAdd 1 0) 0 ENat.LEInfty.out)
      (fun s t => hb.edgeCurve_ne (by simp) (by simp) (Or.inl hne.symm) s t))
  simp only [Skein.totalLinkingIntegral, Skein.framingIntegral, Fin.sum_univ_add,
    Fin.sum_univ_one]
  rw [hlr, hrl, ← hl 1, ← hl (-1), ← hr 1, ← hr (-1)]
  ring

/-- The image in space of a band of the meridian, turned by `0` or `1`, with the thin unknot. -/
theorem coe_map_union_thinUnknot {u : ℝ} (hu : u = 0 ∨ u = 1)
    {L : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured ({basePoint} : Set holedTorus) × ℝ)}
    (hL : shadow L = Prod.map (turnHomeo u) id '' (Prod.map Subtype.val id ''
      Skein.bandSet meridianBand)) :
    (((L.map (puncturedShell (x₀ := basePoint))).union thinUnknot :
        Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      Skein.bandSet (Fin.append (spaceBand u) thinBand) := by
  have h : puncturedShell (x₀ := basePoint) ''
      (L : Set (punctured ({basePoint} : Set holedTorus) × ℝ)) =
      (fun q : holedTorus × ℝ => shell (openPoint (q.1 : Circle × Circle), q.2)) '' shadow L := by
    rw [shadow, image_image]
    rfl
  rw [Skein.FramedLink.coe_map_union (contMDiff_puncturedShell rfl) (injective_puncturedShell rfl)
    (preserves_puncturedShell rfl) L disjoint_range_thinUnknot, Skein.bandSet_append,
    coe_thinUnknot, h, hL, image_image, image_image, ← Skein.bandSet_comp]
  congr 2
  funext i p
  exact congrArg (fun x => shell (x, (meridianBand i p).2)) (openPoint_turn_coreCurve hu p.1)

/-- **The push changes a class of the colour `1`.**  At a parameter with `A ^ 6 = -1` there are
framed links `L` and `L'`, the second over the image of the shadow of the first under the full
turn, with different classes in the operator space of the holed torus with `basePoint` of
colour `1`. -/
theorem exists_turned_bands {A : ℂˣ} (hA : (A : ℂ) ^ 6 = -1) :
    ∃ L L' : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (punctured ({basePoint} : Set holedTorus) × ℝ),
      shadow L' = Prod.map (turnHomeo 1) id '' shadow L ∧
        OperatorSpace.mk (Surface.torusOrientation.restrictOpens holedTorus) {basePoint} A 0
            (fun _ => 1) L' ≠
          OperatorSpace.mk (Surface.torusOrientation.restrictOpens holedTorus) {basePoint} A 0
            (fun _ => 1) L := by
  have hA12 : A ^ 12 = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, show 12 = 6 * 2 from rfl, pow_mul, hA]
    norm_num
  set L : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured ({basePoint} : Set holedTorus) × ℝ) :=
    ⟨Skein.bandSet meridianBand, 1, meridianBand, isBandFamily_meridianBand, rfl⟩ with hLdef
  obtain ⟨L', hL'⟩ := exists_shadow_eq_image
    (o := Surface.torusOrientation.restrictOpens holedTorus)
    (Surface.mem_diffeoGroup_singleton_iff.2
      ⟨turnHomeo_mem_diffeoGroup 1, turnHomeo_one_basePoint⟩) L
  refine ⟨L, L', hL', fun heq => ?_⟩
  have hb : ∀ {u : ℝ}, (u = 0 ∨ u = 1) →
      Skein.IsBandFamily (𝓡 3) (Fin.append (spaceBand u) thinBand) := fun {u} hu =>
    (isBandFamily_spaceBand u).append isBandFamily_thinBand (disjoint_spaceBand_thinBand hu)
  have h0 := coe_map_union_thinUnknot (u := 0) (Or.inl rfl) (L := L) (by
    rw [turnHomeo_zero]
    exact (image_id' _).symm)
  have h1 := coe_map_union_thinUnknot (u := 1) (Or.inr rfl) (L := L') hL'
  set X := (L.map (puncturedShell (x₀ := basePoint))).union thinUnknot
  set X' := (L'.map (puncturedShell (x₀ := basePoint))).union thinUnknot
  -- the components and the self-linking numbers
  have hn : X'.numComponentsB = X.numComponentsB := by
    rw [Skein.FramedLink.numComponents_eq (hb (Or.inr rfl)) h1,
      Skein.FramedLink.numComponents_eq (hb (Or.inl rfl)) h0]
  obtain ⟨z, hz⟩ := (hb (u := 0) (Or.inl rfl)).exists_int_totalLinkingIntegral
  obtain ⟨m₀, hm₀, hzero, -⟩ := exists_core_linking (u := 0) (Or.inl rfl) (hb (Or.inl rfl))
  obtain ⟨m₁, hm₁, -, hodd⟩ := exists_core_linking (u := 1) (Or.inr rfl) (hb (Or.inr rfl))
  obtain ⟨k, hk⟩ := hodd rfl
  have hz' : Skein.totalLinkingIntegral (Fin.append (spaceBand 1) thinBand) =
      4 * Real.pi * ((z + 2 + 4 * k : ℤ) : ℝ) := by
    rw [totalLinkingIntegral_append_spaceBand 0 (hb (Or.inl rfl)), hm₀, hzero rfl] at hz
    rw [totalLinkingIntegral_append_spaceBand 1 (hb (Or.inr rfl)), ← framingIntegral_spaceBand,
      hm₁, hk]
    push_cast at hz ⊢
    linarith
  have hs : X'.selfLinking = X.selfLinking + ((2 : ℤ) : ZMod 4) := by
    rw [X.selfLinking_eq (hb (Or.inl rfl)) h0 hz, X'.selfLinking_eq (hb (Or.inr rfl)) h1 hz']
    push_cast
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, add_zero]
  have hval : Skein.linkingValue ℂ A 1 X' = -Skein.linkingValue ℂ A 1 X := by
    have hk2 : ((Skein.linkingUnit ℂ A 1 ^ (2 : ℤ) : ℂˣ) : ℂ) = -1 := by
      rw [Skein.linkingUnit, mul_one, zpow_ofNat, neg_sq, ← zpow_natCast, ← zpow_mul,
        show (3 : ℤ) * ((2 : ℕ) : ℤ) = ((6 : ℕ) : ℤ) by norm_num, zpow_natCast,
        Units.val_pow_eq_pow_val, hA]
    unfold Skein.linkingValue
    rw [hn, Skein.linkingUnit_pow_val hA12 1 hs, hk2]
    ring
  -- the functional separates the two classes
  have hmem : Skein.SkeinModule.mk shellOrientation ℂ A L' -
      Skein.SkeinModule.mk shellOrientation ℂ A L ∈
      relations shellOrientation A 0 (fun _ => 1) :=
    (Submodule.Quotient.eq _).1 heq
  have h := relations_le_ker_shellFunctional hA hA12 0 hmem
  rw [LinearMap.mem_ker, map_sub, shellFunctional_mk, shellFunctional_mk, hval] at h
  have h' : Skein.linkingValue ℂ A 1 X = 0 := by linear_combination (-(1 : ℂ) / 2) * h
  rw [Skein.linkingValue] at h'
  refine mul_ne_zero (pow_ne_zero _ fun hδ => ?_) (pow_ne_zero _ (Units.ne_zero _)) h'
  have hab : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
  have h4 : (A : ℂ) ^ 4 = -1 := by
    linear_combination (-(A : ℂ) ^ 2) * hδ + (-(A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) - 1) * hab
  have h12 : (A : ℂ) ^ 12 = -1 := by
    rw [show 12 = 4 * 3 from rfl, pow_mul, h4]
    norm_num
  rw [show 12 = 6 * 2 from rfl, pow_mul, hA] at h12
  norm_num at h12

end QuantumRep.TorusPush
