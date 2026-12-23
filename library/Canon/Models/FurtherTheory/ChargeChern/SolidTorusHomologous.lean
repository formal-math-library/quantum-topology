/-
Vector fields of the solid torus with the same degree are homologous.
-/
import Canon.Models.FurtherTheory.ChargeChern.SolidTorusDegree

/-!
# Homologous vector fields of the solid torus

Two fields of the solid torus with the same degree are homotopic off any given point, through
fields directed outwards on the boundary.

## Main results

* `FurtherTheory.SolidTorusModel.exists_push`: the complement of a point is pushed off another one.
* `FurtherTheory.SolidTorusModel.exists_homologous_eqOn_boundary`: the values of a field on the
  boundary may be prescribed.
* `FurtherTheory.SolidTorusModel.homologous_of_hasDegree`: the degree determines the structure.
-/

open scoped Manifold ContDiff Topology ComplexConjugate unitInterval Real
open Set Metric AlgebraicTopology SmoothEulerStructure Manifold PoleDegree

noncomputable section

namespace FurtherTheory.SolidTorusModel

open Manifold3.ChargeDetermined Manifold3.UnknotSurgery Knot.SphereTube ChargeChern
  IsEulerChernClass

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {u v : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x}

/-- A point of the closed disc is not pushed through the centre away from another one. -/
theorem add_push_ne_zero {ζ ζ₀ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hζ₀ : ‖ζ₀‖ ≤ 1) (hne : ζ ≠ ζ₀) :
    ζ + ((1 - ‖ζ‖ ^ 2) / ‖ζ - ζ₀‖ ^ 2 : ℝ) * (ζ - ζ₀) ≠ 0 := by
  intro h
  have hD : 0 < ‖ζ - ζ₀‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  have h1 := (congrArg (fun z : ℂ => inner ℝ z (ζ - ζ₀)) h).trans (inner_zero_left _)
  rw [inner_add_left, ← Complex.real_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hD.ne', inner_sub_right, real_inner_self_eq_norm_sq] at h1
  have h2 := norm_sub_sq_real ζ ζ₀
  nlinarith [norm_nonneg ζ, norm_nonneg ζ₀]

/-- **Moving a puncture.**  The complement of any point of the solid torus is pushed off the point
`(-1, 0)`, and the boundary stays fixed. -/
theorem exists_push (x₀ : Circle × ClosedBall 2) :
    ∃ R : ℝ × (Circle × ClosedBall 2) → Circle × ClosedBall 2,
      ContinuousOn R (univ ×ˢ {x₀}ᶜ) ∧ (∀ x, R (0, x) = x) ∧
      (∀ s x, ‖x.2.val‖ = 1 → R (s, x) = x) ∧
      ∀ x ≠ x₀, R (1, x) ≠ (Circle.exp π, cap 0) := by
  set p : Circle × ClosedBall 2 → ℂ := fun x => plane.symm x.2.val with hp
  have hpc : Continuous p :=
    plane.symm.continuous.comp (ClosedBall.continuous_val.comp continuous_snd)
  have hpn : ∀ x, ‖p x‖ = ‖x.2.val‖ := fun x => plane.symm.norm_map _
  have hcap : ∀ x, cap (p x) = x.2 := fun x => cap_plane_symm x.2
  clear_value p
  set g : Circle × ClosedBall 2 → ℝ := fun x =>
    (1 - ‖p x‖ ^ 2) / (‖p x - p x₀‖ ^ 2 + ‖(x.1 : ℂ) - x₀.1‖ ^ 2) with hg
  set Z : ℝ × (Circle × ClosedBall 2) → ℂ := fun q =>
    p q.2 + (q.1 * g q.2 : ℝ) * (p q.2 - p x₀) with hZ
  set θ : ℝ := π - Complex.arg x₀.1 with hθ
  refine ⟨fun q => (q.2.1 * Circle.exp (q.1 * θ * (1 - ‖(cap (Z q)).val‖)), cap (Z q)), ?_,
    fun x => ?_, fun s x hx => ?_, fun x hx h => ?_⟩
  · have hgc : ContinuousOn g {x₀}ᶜ := by
      refine (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn ?_)
        fun x hx h => hx ?_
      · exact ((hpc.sub continuous_const).norm.pow 2).add (((continuous_subtype_val.comp
          continuous_fst).sub continuous_const).norm.pow 2)
      · have h1 : ‖p x - p x₀‖ ^ 2 = 0 := by
          nlinarith [sq_nonneg ‖p x - p x₀‖, sq_nonneg ‖(x.1 : ℂ) - x₀.1‖]
        have h2 : ‖(x.1 : ℂ) - x₀.1‖ ^ 2 = 0 := by linarith
        rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h1 h2
        exact Prod.ext (Circle.ext h2) (by rw [← hcap, h1, hcap])
    have hZc : ContinuousOn Z (univ ×ˢ {x₀}ᶜ) :=
      ((hpc.comp continuous_snd).continuousOn).add
        ((Complex.continuous_ofReal.comp_continuousOn (continuous_fst.continuousOn.mul
          (hgc.comp continuousOn_snd fun q hq => hq.2))).mul
            ((hpc.comp continuous_snd).sub continuous_const).continuousOn)
    have hC := continuous_cap.comp_continuousOn hZc
    exact ((continuous_fst.comp continuous_snd).continuousOn.mul
      (Circle.exp.continuous.comp_continuousOn ((continuous_fst.mul
        continuous_const).continuousOn.mul (continuousOn_const.sub
          (ClosedBall.continuous_val.comp_continuousOn hC).norm)))).prodMk hC
  · have h0 : Z (0, x) = p x := by simp [hZ]
    dsimp only
    rw [h0, hcap]
    simp
  · have h0 : Z (s, x) = p x := by simp [hZ, hg, hpn, hx]
    dsimp only
    rw [h0, hcap, hx]
    simp
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    dsimp only at h1 h2
    have hZ0 : Z (1, x) = 0 := by
      have h3 := plane.injective (congrArg ClosedBall.val h2)
      simpa [CircleLog.retract, (lt_of_lt_of_le one_pos (le_max_left 1 ‖Z (1, x)‖)).ne'] using h3
    have hx1 : x.1 = x₀.1 := by
      have h4 : (cap (Z (1, x))).val = 0 := by
        rw [hZ0]
        simp [cap, CircleLog.retract]
      rw [h4, norm_zero, sub_zero, mul_one, one_mul, hθ, Circle.exp_sub, Circle.exp_arg,
        mul_div_assoc'] at h1
      simpa [div_eq_iff_eq_mul, mul_comm] using h1
    refine add_push_ne_zero (ζ := p x) (ζ₀ := p x₀) ((hpn x).trans_le x.2.norm_val_le)
      ((hpn x₀).trans_le x₀.2.norm_val_le) (fun e => hx (Prod.ext hx1 ?_)) ?_
    · rw [← hcap, e, hcap]
    · simpa [hZ, hg, hx1] using hZ0

/-- The closed solid torus of the tube of the second great circle. -/
theorem mem_closedTube_dualCoreTube (x : Circle × ClosedBall 2) :
    toSphere x ∈ Manifold3.ZeroSurgery.dualCoreTube.closedTube := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective x.1
  have hn : ‖plane.symm x.2.val‖ ≤ 1 := (plane.symm.norm_map _).trans_le x.2.norm_val_le
  refine mem_iUnion.2 ⟨0, (t, plane.symm x.2.val), ⟨mem_univ _, mem_closedBall_zero_iff.2 hn⟩, ?_⟩
  rw [dualCoreTube_eq t hn, ht, cap_plane_symm]

/-- Every point of the closed solid torus of the tube is that of a point of the solid torus. -/
theorem exists_toSphere_eq {y : S3} (hy : y ∈ Manifold3.ZeroSurgery.dualCoreTube.closedTube) :
    ∃ x, toSphere x = y ∧ (y ∉ Manifold3.ZeroSurgery.dualCoreTube.openTube → ‖x.2.val‖ = 1) := by
  obtain ⟨i, ⟨t, z⟩, ⟨-, hz⟩, rfl⟩ := mem_iUnion.1 hy
  obtain rfl := Subsingleton.elim i 0
  rw [mem_closedBall_zero_iff] at hz
  refine ⟨(Circle.exp t, cap z), (dualCoreTube_eq t hz).symm, fun hn => ?_⟩
  rw [norm_cap hz]
  exact le_antisymm hz (not_lt.1 fun h => hn (mem_iUnion.2 ⟨0, (t, z),
    ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, rfl⟩))

/-- The boundary is outside the open solid torus of the tube. -/
theorem notMem_openTube_dualCoreTube {x : Circle × ClosedBall 2} (hx : ‖x.2.val‖ = 1) :
    toSphere x ∉ Manifold3.ZeroSurgery.dualCoreTube.openTube := by
  intro h
  obtain ⟨i, ⟨t, z⟩, ⟨-, hz⟩, e⟩ := mem_iUnion.1 h
  obtain rfl := Subsingleton.elim i 0
  rw [mem_ball_zero_iff] at hz
  rw [dualCoreTube_eq t hz.le] at e
  have e' := congrArg (fun y => ‖(ofSphere y).2.val‖) e
  simp only [ofSphere_toSphere] at e'
  rw [hx, norm_cap hz.le] at e'
  exact hz.ne e'

/-- **Fields with the same degree which agree on the boundary** have homotopic coordinates off the
point `(-1, 0)`, relative to the boundary. -/
theorem exists_reading_homotopy (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u)
    (hv : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) v)
    (hb : ∀ x : Circle × ClosedBall 2, ‖x.2.val‖ = 1 → v x = u x) {n : ℤ} (hdu : HasDegree u n)
    (hdv : HasDegree v n) :
    ∃ H : ℝ × (Circle × ClosedBall 2) → ℝ × ℂ,
      ContinuousOn H (Icc 0 1 ×ˢ {(Circle.exp π, cap 0)}ᶜ) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ {(Circle.exp π, cap 0)}ᶜ, H q ≠ 0) ∧
      (∀ x ≠ (Circle.exp π, cap 0), H (0, x) = reading u x ∧ H (1, x) = reading v x) ∧
      ∀ s, ∀ x : Circle × ClosedBall 2, ‖x.2.val‖ = 1 → H (s, x) = reading u x := by
  have hbr : ∀ x : Circle × ClosedBall 2, ‖x.2.val‖ = 1 → reading v x = reading u x :=
    fun x hx => by simp only [reading, hb x hx]
  have hdc : Continuous fun ζ : ℂ => ((1 : Circle), cap ζ) := continuous_const.prodMk continuous_cap
  obtain ⟨K, hK, hK0, hKe, hKr⟩ := exists_homotopy_rel_rim
    ((continuous_reading hu).comp hdc).continuousOn ((continuous_reading hv).comp hdc).continuousOn
    (fun _ _ => reading_ne_zero hu _) (fun _ _ => reading_ne_zero hv _)
    (fun θ => not_south_of_snd_ne_zero (reading_rim_snd_ne_zero hu 1 θ))
    (fun θ => hbr _ (norm_cap_rim θ)) hdu hdv
  have hA : ∀ y ∈ Manifold3.ZeroSurgery.dualCoreTube.closedTube,
      wCoord (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun y hy => by
    obtain ⟨x, rfl, -⟩ := exists_toSphere_eq hy
    exact wCoord_toSphere_ne_zero x
  obtain ⟨H, hH, hH0, hHe, hHb⟩ :=
    Manifold3.ZeroSurgery.dualCoreTube.exists_homotopy_off_point_of_disc subset_rfl
      (f := fun y => reading u (ofSphere y)) (f' := fun y => reading v (ofSphere y))
      ((continuous_reading hu).comp_continuousOn (continuousOn_ofSphere.mono hA))
      ((continuous_reading hv).comp_continuousOn (continuousOn_ofSphere.mono hA))
      (fun _ _ => reading_ne_zero hu _) (fun _ _ => reading_ne_zero hv _)
      (fun y hy hn => by
        obtain ⟨x, rfl, hx⟩ := exists_toSphere_eq hy
        rw [ofSphere_toSphere]
        exact hbr x (hx hn)) hK hK0
      (fun z hz => by
        rw [dualCoreTube_eq 0 (mem_closedBall_zero_iff.1 hz), ofSphere_toSphere, Circle.exp_zero]
        exact hKe z hz)
      (fun s hs z hz => by
        obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
        rw [dualCoreTube_eq 0 hz.le, ofSphere_toSphere, Circle.exp_zero]
        exact hKr s hs θ)
  have hpt : Manifold3.ZeroSurgery.dualCoreTube 0 (π, 0) = toSphere (Circle.exp π, cap 0) :=
    dualCoreTube_eq π (by simp)
  have hm : ∀ x ≠ (Circle.exp π, cap 0),
      toSphere x ∈ Manifold3.ZeroSurgery.dualCoreTube.closedTube \
        {Manifold3.ZeroSurgery.dualCoreTube 0 (π, 0)} :=
    fun x hx => ⟨mem_closedTube_dualCoreTube x, fun e => hx (by
      rw [mem_singleton_iff, hpt] at e
      rw [← ofSphere_toSphere x, e, ofSphere_toSphere])⟩
  refine ⟨fun q => H (q.1, toSphere q.2), hH.comp (continuous_fst.prodMk
    (contMDiff_toSphere.continuous.comp continuous_snd)).continuousOn fun q hq => ⟨hq.1, hm _ hq.2⟩,
    fun q hq => hH0 _ ⟨hq.1, hm _ hq.2⟩, fun x hx => ?_, fun s x hx => ?_⟩
  · have h := hHe _ (hm x hx)
    rwa [ofSphere_toSphere] at h
  · have h := hHb s _ (mem_closedTube_dualCoreTube x) (notMem_openTube_dualCoreTube hx)
    rwa [ofSphere_toSphere] at h

/-- The solid torus without a point. -/
private abbrev Off (x₀ : Circle × ClosedBall 2) : Type := {x : Circle × ClosedBall 2 // x ≠ x₀}

/-- The vectors of `ℝ × ℂ` which are not zero. -/
private abbrev NonZero : Type := {h : ℝ × ℂ // h ≠ 0}

/-- **Fields with the same degree which agree on the boundary** have homotopic coordinates off
every point, relative to the boundary. -/
theorem exists_reading_homotopy_off (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u)
    (hv : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) v)
    (hb : ∀ x : Circle × ClosedBall 2, ‖x.2.val‖ = 1 → v x = u x) {n : ℤ} (hdu : HasDegree u n)
    (hdv : HasDegree v n) (x₀ : Circle × ClosedBall 2) :
    ∃ L : ℝ × (Circle × ClosedBall 2) → ℝ × ℂ, ContinuousOn L (univ ×ˢ {x₀}ᶜ) ∧
      (∀ t, ∀ x ≠ x₀, L (t, x) ≠ 0 ∧ (‖x.2.val‖ = 1 → L (t, x) = reading u x)) ∧
      ∀ x ≠ x₀, L (0, x) = reading u x ∧ L (1, x) = reading v x := by
  obtain ⟨H, hH, hH0, hHe, hHb⟩ := exists_reading_homotopy hu hv hb hdu hdv
  obtain ⟨R, hR, hR0, hRb, hR1⟩ := exists_push x₀
  let S : Set (Off x₀) := {x | ‖x.1.2.val‖ = 1}
  have hRc : Continuous fun p : I × Off x₀ => R ((p.1 : ℝ), p.2.1) :=
    hR.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, p.2.2⟩
  have hR1c : Continuous fun x : Off x₀ => R (1, x.1) :=
    hR.comp_continuous (by fun_prop) fun x => ⟨mem_univ _, x.2⟩
  -- the coordinates of a field are homotopic to those pushed off the point
  have key : ∀ {w : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x}
      (hw : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) w),
      ContinuousMap.HomotopicRel (Y := NonZero)
        ⟨fun x : Off x₀ => ⟨reading w x.1, reading_ne_zero hw _⟩,
          ((continuous_reading hw).comp continuous_subtype_val).subtype_mk _⟩
        ⟨fun x : Off x₀ => ⟨reading w (R (1, x.1)), reading_ne_zero hw _⟩,
          ((continuous_reading hw).comp hR1c).subtype_mk _⟩ S := fun {w} hw =>
    ⟨{  toFun := fun p => ⟨reading w (R ((p.1 : ℝ), p.2.1)), reading_ne_zero hw _⟩
        continuous_toFun := ((continuous_reading hw).comp hRc).subtype_mk _
        map_zero_left := fun x => Subtype.ext (by simp [hR0])
        map_one_left := fun x => Subtype.ext (by simp)
        prop' := fun t x hx => Subtype.ext (by simp [hRb t x.1 hx]) }⟩
  have hmid : ContinuousMap.HomotopicRel (Y := NonZero)
      ⟨fun x : Off x₀ => ⟨reading u (R (1, x.1)), reading_ne_zero hu _⟩,
        ((continuous_reading hu).comp hR1c).subtype_mk _⟩
      ⟨fun x : Off x₀ => ⟨reading v (R (1, x.1)), reading_ne_zero hv _⟩,
        ((continuous_reading hv).comp hR1c).subtype_mk _⟩ S :=
    ⟨{  toFun := fun p => ⟨H ((p.1 : ℝ), R (1, p.2.1)), hH0 _ ⟨p.1.2, hR1 _ p.2.2⟩⟩
        continuous_toFun := (hH.comp_continuous
          (f := fun p : I × Off x₀ => ((p.1 : ℝ), R (1, p.2.1)))
          ((continuous_subtype_val.comp continuous_fst).prodMk (hR1c.comp continuous_snd))
          fun p => ⟨p.1.2, hR1 _ p.2.2⟩).subtype_mk _
        map_zero_left := fun x => Subtype.ext (hHe _ (hR1 _ x.2)).1
        map_one_left := fun x => Subtype.ext (hHe _ (hR1 _ x.2)).2
        prop' := fun t x hx => Subtype.ext (hHb t _ (by rwa [hRb 1 x.1 hx])) }⟩
  obtain ⟨G⟩ := ((key hu).trans hmid).trans (key hv).symm
  classical
  let L : ℝ × (Circle × ClosedBall 2) → ℝ × ℂ := fun p =>
    if hp : p.2 ≠ x₀ then (G (projIcc 0 1 zero_le_one p.1, ⟨p.2, hp⟩)).1 else 0
  have hL : ∀ t, ∀ x (hx : x ≠ x₀), L (t, x) = (G (projIcc 0 1 zero_le_one t, ⟨x, hx⟩)).1 :=
    fun t x hx => dif_pos hx
  refine ⟨L, ?_, fun t x hx => ⟨?_, fun hx1 => ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun p : (univ ×ˢ {x₀}ᶜ : Set (ℝ × (Circle × ClosedBall 2))) =>
        (G (projIcc 0 1 zero_le_one p.1.1, ⟨p.1.2, p.2.2⟩)).1 :=
      continuous_subtype_val.comp (G.continuous.comp ((continuous_projIcc.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
    exact h.congr fun p => (hL _ _ p.2.2).symm
  · rw [hL t x hx]
    exact (G _).2
  · rw [hL t x hx, G.eq_fst _ (show (⟨x, hx⟩ : Off x₀) ∈ S from hx1)]
    rfl
  · rw [hL 0 x hx, projIcc_left]
    exact congrArg Subtype.val (G.apply_zero ⟨x, hx⟩)
  · rw [hL 1 x hx, projIcc_right]
    exact congrArg Subtype.val (G.apply_one ⟨x, hx⟩)

/-- **Fields with the same degree which agree on the boundary are homologous.** -/
theorem homologous_of_eqOn_boundary (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u)
    (hv : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) v)
    (hb : ∀ x : Circle × ClosedBall 2, ‖x.2.val‖ = 1 → v x = u x) {n : ℤ} (hdu : HasDegree u n)
    (hdv : HasDegree v n) : Homologous ((𝓡 1).prod (𝓡∂ 2)) u v := by
  intro x₀
  obtain ⟨L, hL, hL0, hLe⟩ := exists_reading_homotopy_off hu hv hb hdu hdv x₀
  have hback : ∀ {w : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x} {t x},
      L (t, x) = reading w x → unread (L (t, x)) x = w x := fun h => by rw [h, unread_reading]
  refine ⟨fun t x => unread (L (t, x)) x, (continuousOn_unread continuous_snd.continuousOn hL).mono
    fun p hp => ⟨mem_univ _, hp.2.2⟩, fun t ht x hx => ⟨fun h0 => ?_, fun hxb => ?_⟩,
    fun x hx => ⟨?_, ?_⟩⟩
  · have h1 := reading_unread (L (t, x)) x
    rw [reading_eq_zero_iff.2 h0] at h1
    exact (hL0 t x hx.2).1 h1.symm
  · exact (congrArg (IsOutward ((𝓡 1).prod (𝓡∂ 2)) x)
      (hback ((hL0 t x hx.2).2 (mem_boundary_iff.1 hxb)))).mpr (hu.2.2 x hxb)
  · exact hback (hLe x hx.2).1
  · exact hback (hLe x hx.2).2

/-- A field is homologous to one with the values of any other field on the boundary. -/
theorem exists_homologous_eqOn_boundary (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u)
    (hv : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) v) :
    ∃ w : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x,
      IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) w ∧ Homologous ((𝓡 1).prod (𝓡∂ 2)) u w ∧
        ∀ x : Circle × ClosedBall 2, ‖x.2.val‖ = 1 → w x = v x := by
  let Q : ℝ → ℝ → ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x :=
    fun r τ x => (1 - τ * r) • u x + (τ * r) • v x
  have hQ : ∀ {X : Type} [TopologicalSpace X] {r τ : X → ℝ} {p : X → Circle × ClosedBall 2},
      Continuous r → Continuous τ → Continuous p → Continuous fun z => (⟨p z, Q (r z) (τ z) (p z)⟩ :
        TangentBundle ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2)) := fun hr hτ hp =>
    Manifold.continuous_tangent_smul_add_smul (hu.1.comp hp) (hv.1.comp hp)
      (continuous_const.sub (hτ.mul hr)) (hτ.mul hr)
  have hout : ∀ r ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : Circle × ClosedBall 2,
      ‖x.2.val‖ = 1 → IsOutward ((𝓡 1).prod (𝓡∂ 2)) x (Q r τ x) := fun r hr τ hτ x hx => by
    have h1 := (isOutward_iff hx _).1 (hu.2.2 x (mem_boundary_iff.2 hx))
    have h2 := (isOutward_iff hx _).1 (hv.2.2 x (mem_boundary_iff.2 hx))
    refine (isOutward_iff hx _).2 ?_
    have e : ClosedBall.derivEquiv x.2 (Q r τ x).2 =
        (1 - τ * r) • ClosedBall.derivEquiv x.2 (u x).2 +
          (τ * r) • ClosedBall.derivEquiv x.2 (v x).2 :=
      ((ClosedBall.derivEquiv x.2).map_add _ _).trans (congrArg₂ (· + ·)
        ((ClosedBall.derivEquiv x.2).map_smul _ _) ((ClosedBall.derivEquiv x.2).map_smul _ _))
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h3 : τ * r ≤ 1 := mul_le_one₀ hτ.2 hr.1 hr.2
    have h4 : 0 ≤ τ * r := mul_nonneg hτ.1 hr.1
    rcases h4.eq_or_lt with h | h
    · rw [← h]
      simpa using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h3) h1.le) (mul_pos h h2)
  have hne : ∀ {x : Circle × ClosedBall 2} {w : TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x},
      ‖x.2.val‖ = 1 → IsOutward ((𝓡 1).prod (𝓡∂ 2)) x w → w ≠ 0 := fun {x w} hx h h0 => by
    have h1 := (isOutward_iff hx _).1 h
    rw [h0, show ClosedBall.derivEquiv x.2 (0 : TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x).2 = 0 from
      (ClosedBall.derivEquiv x.2).map_zero, inner_zero_left] at h1
    exact h1.ne rfl
  obtain ⟨ρ, hρ, hρI, hρ1, hρ0⟩ := Manifold.exists_cutoff_tangent_ne_zero (p := id)
    (A := {x : Circle × ClosedBall 2 | ‖x.2.val‖ = 1}) (Q := Q)
    (isClosed_eq (ClosedBall.continuous_val.comp continuous_snd).norm continuous_const)
    (hQ continuous_fst (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
    (fun τ _ x => by simpa [Q] using hu.2.1 x)
    fun r hr τ hτ x hx => hne hx (hout r hr τ hτ x hx)
  refine ⟨fun x => Q (ρ x) 1 x, ⟨hQ hρ continuous_const continuous_id, hρ0 1 (by simp), fun x hx =>
    hout _ (hρI x) 1 (by simp) x (mem_boundary_iff.1 hx)⟩, fun x₀ => ⟨fun t x => Q (ρ x) t x,
      (hQ (hρ.comp continuous_snd) continuous_fst continuous_snd).continuousOn, fun t ht x _ =>
        ⟨hρ0 t ht x, fun hx => hout _ (hρI x) t ht x (mem_boundary_iff.1 hx)⟩,
          fun x _ => ⟨?_, rfl⟩⟩, fun x hx => ?_⟩
  · simp [Q]
  · simp [Q, hρ1 x hx]

/-- **Fields with the same degree are homologous.** -/
theorem homologous_of_hasDegree (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u)
    (hv : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) v) {n : ℤ} (hdu : HasDegree u n)
    (hdv : HasDegree v n) : Homologous ((𝓡 1).prod (𝓡∂ 2)) u v := by
  obtain ⟨w, hw, huw, hwv⟩ := exists_homologous_eqOn_boundary hu hv
  exact huw.trans (homologous_of_eqOn_boundary hw hv (fun x hx => (hwv x hx).symm)
    (hdu.congr huw) hdv)

end FurtherTheory.SolidTorusModel
