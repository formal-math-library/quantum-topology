/-
A radial arc of the closed annulus `[0, 1] × Circle` and the stated tangle over it.
-/
import Canon.Lemmas.Skein.BoundaryOrder
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A radial arc of the annulus

The closed annulus `[0, 1] × Circle` is a compact surface with boundary; its boundary consists
of the two circles `{0} × Circle` and `{1} × Circle`.  The radial path `t ↦ (t, 1)` joins the two
boundary circles.  The vertical band over it is a stated tangle of the annulus, and its
projection, the radial segment `[0, 1] × {1}`, is a properly embedded arc that does not cut off a
half-disc: a continuous map of the half-plane to the annulus that sends the boundary line to the
boundary sends it into one of the two boundary circles.

## Main definitions and statements

* `Skein.AnnulusArc.radialPath`, `Skein.AnnulusArc.radialSegment`: the path and its image.
* `Skein.AnnulusArc.radialTangle h₀ h₁ r hr ε₀ ε₁`: the stated tangle of the vertical band over
  the radial path, from the height `h₀` with the label `ε₀` on the circle `{0} × Circle` to the
  height `h₁` with the label `ε₁` on the circle `{1} × Circle`.
* `Skein.AnnulusArc.fst_eq_of_boundary_iff`: a chart of the annulus at its boundary maps the
  boundary line into one boundary circle.
* `Skein.AnnulusArc.image_cornerCurve_ne_radialSegment`: the radial segment cuts off no half-disc.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.AnnulusArc

open Skein.HalfPlaneBoundary

/-! ### The annulus and its boundary -/

/-- A point of the annulus `[0, 1] × Circle` is a boundary point exactly when its first
coordinate is `0` or `1`. -/
theorem mem_boundary_iff (z : Icc (0 : ℝ) 1 × Circle) :
    z ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle) ↔
      (z.1 : ℝ) = 0 ∨ (z.1 : ℝ) = 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  have h1 : z ∈ Set.prod ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) univ ↔ z.1 = ⊥ ∨ z.1 = ⊤ := by
    simp [Set.prod]
  rw [h1]
  constructor
  · rintro (h | h)
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h

/-! ### The radial path -/

/-- The radial path of the annulus `[0, 1] × Circle`: the curve `t ↦ (t, 1)`, which for
`t ∈ [0, 1]` runs from the boundary circle `{0} × Circle` to the boundary circle
`{1} × Circle`.  Outside `[0, 1]` the parameter is first projected to `[0, 1]`. -/
def radialPath (t : ℝ) : Icc (0 : ℝ) 1 × Circle :=
  (projIcc 0 1 zero_le_one t, 1)

/-- The first coordinate of the radial path at time `t ∈ [0, 1]` is `t`. -/
theorem radialPath_fst_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((radialPath t).1 : ℝ) = t := by
  simp [radialPath, projIcc_of_mem zero_le_one ht]

/-- The radial path is smooth on `[0, 1]`. -/
theorem contMDiffOn_radialPath :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ radialPath (Icc 0 1) :=
  contMDiffOn_projIcc.prodMk contMDiffOn_const

/-- The radial path has nonzero velocity on `[0, 1]`. -/
theorem mfderivWithin_radialPath_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) radialPath (Icc 0 1) t ≠ 0 := by
  have hπ : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × Circle => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1) ((hπ.mdifferentiable (by simp)) _)
    ((contMDiffOn_radialPath.mdifferentiableOn (by simp)) t ht)
    (uniqueDiffOn_Icc zero_lt_one t ht) ?_ one_ne_zero
  exact (hasDerivWithinAt_id t _).congr (fun s hs => radialPath_fst_coe hs)
    (radialPath_fst_coe ht)

/-- The radial path is injective on `[0, 1]`. -/
theorem injOn_radialPath : InjOn radialPath (Icc 0 1) := by
  intro t ht t' ht' h
  rw [← radialPath_fst_coe ht, ← radialPath_fst_coe ht', h]

/-- The radial path meets the boundary exactly at its two end points. -/
theorem radialPath_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialPath t ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle) ↔ t = 0 ∨ t = 1 := by
  rw [mem_boundary_iff, radialPath_fst_coe ht]

/-- The two end points of the radial path lie on different connected components of the boundary
of the annulus, its two boundary circles. -/
theorem connectedComponentIn_boundary_ne :
    connectedComponentIn (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle))
        (radialPath 0) ≠
      connectedComponentIn (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle))
        (radialPath 1) := by
  intro h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 := (radialPath_mem_boundary_iff z0).2 (Or.inl rfl)
  have h1 := (radialPath_mem_boundary_iff z1).2 (Or.inr rfl)
  have hmem : radialPath 1 ∈ connectedComponentIn
      (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) (radialPath 0) := by
    rw [h]
    exact mem_connectedComponentIn h1
  have hf : Continuous (fun z : Icc (0 : ℝ) 1 × Circle => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have himg := (isPreconnected_connectedComponentIn (F := ((𝓡∂ 1).prod (𝓡 1)).boundary
    (Icc (0 : ℝ) 1 × Circle)) (x := radialPath 0)).image _ hf.continuousOn
  have hsub := himg.Icc_subset ⟨radialPath 0, mem_connectedComponentIn h0, radialPath_fst_coe z0⟩
    ⟨radialPath 1, hmem, radialPath_fst_coe z1⟩
  obtain ⟨z, hz, e⟩ := hsub (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hb := (mem_boundary_iff z).1 (connectedComponentIn_subset _ _ hz)
  simp only at e
  rw [e] at hb
  norm_num at hb

/-! ### The tangle over the radial path -/

/-- The vertical band over the radial path of the annulus, with heights going linearly from
`h₀` to `h₁` and half-width `r > 0`, is a boundary tangle with ends anywhere on the boundary.
Its two ends lie over different boundary circles, so any two heights are allowed. -/
theorem isTangleParam_radialPath {h₀ h₁ r : ℝ} (hr : 0 < r)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × Circle) × ℝ) :
    IsTangleParam ((𝓡∂ 1).prod (𝓡 1))
      (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) c
      (fun _ : Fin 1 => verticalBand radialPath (fun t => h₀ + (h₁ - h₀) * t) r) := by
  refine isTangleParam_verticalArc c contMDiffOn_radialPath
    (fun t ht => mfderivWithin_radialPath_ne_zero ht) (by fun_prop) hr injOn_radialPath
    (fun t ht => radialPath_mem_boundary_iff ht) ?_ ?_ ?_
  · exact (radialPath_mem_boundary_iff (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)
  · exact (radialPath_mem_boundary_iff (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  · intro h
    exact absurd h connectedComponentIn_boundary_ne

/-- The radial tangle of the thickened annulus: the vertical arc over the radial path
`t ↦ (t, 1)`, of half-width `r`, which goes from the boundary point `(0, 1)` at the height `h₀`,
with the label `ε₀`, to the boundary point `(1, 1)` at the height `h₁`, with the label `ε₁`. -/
def radialTangle {L : Type*} (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : L) :
    StatedTangle ((𝓡∂ 1).prod (𝓡 1))
      (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) L :=
  arcTangle (isTangleParam_radialPath (h₀ := h₀) (h₁ := h₁) hr _) ε₀ ε₁

section RadialTangle

variable {L : Type*} {h₀ h₁ r : ℝ} (hr : 0 < r) (ε₀ ε₁ : L)

/-- The points of the radial tangle: those over a point `(x, 1)` of the annulus whose height
differs from `h₀ + (h₁ - h₀) x` by at most `r`. -/
theorem mem_radialTangle_bands (q : (Icc (0 : ℝ) 1 × Circle) × ℝ) :
    q ∈ (radialTangle h₀ h₁ r hr ε₀ ε₁).1.1 ↔
      q.1.2 = 1 ∧ |q.2 - (h₀ + (h₁ - h₀) * (q.1.1 : ℝ))| ≤ r := by
  rw [radialTangle, arcTangle_bands, image_verticalBand_bandRect _ _ hr]
  constructor
  · rintro ⟨t, ht, e, hq⟩
    rw [e]
    exact ⟨rfl, by rw [radialPath_fst_coe ht]; exact hq⟩
  · rintro ⟨e, hq⟩
    refine ⟨(q.1.1 : ℝ), q.1.1.2, Prod.ext ?_ e, hq⟩
    simp [radialPath]

/-- An end of the radial tangle whose two ends carry the same label has this label. -/
theorem eq_of_mem_radialTangle_ends (ε : L) {l : L} {p : (Icc (0 : ℝ) 1 × Circle) × ℝ}
    (hp : p ∈ (radialTangle h₀ h₁ r hr ε ε).1.2 l) : l = ε := by
  obtain ⟨s, -, h | h⟩ :=
    (mem_arcTangle_ends (isTangleParam_radialPath (h₀ := h₀) (h₁ := h₁) hr _) ε ε l p).1 hp
  · exact h.1.symm
  · exact h.1.symm

/-- The end of the radial tangle over the point `(0, 1)` of the annulus, at the height `h₀`,
with the label `ε₀`. -/
theorem left_mem_radialTangle_ends :
    ((radialPath 0, h₀) : (Icc (0 : ℝ) 1 × Circle) × ℝ) ∈
      (radialTangle h₀ h₁ r hr ε₀ ε₁).1.2 ε₀ :=
  (mem_arcTangle_ends (isTangleParam_radialPath (h₀ := h₀) (h₁ := h₁) hr _) ε₀ ε₁ ε₀ _).2
    ⟨0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, by simp [verticalBand]⟩⟩

end RadialTangle

/-! ### The radial segment -/

/-- The radial segment `[0, 1] × {1}` of the annulus, which joins its two boundary circles. -/
def radialSegment : Set (Icc (0 : ℝ) 1 × Circle) :=
  {z | z.2 = 1}

/-- The radial segment is connected. -/
theorem isPreconnected_radialSegment : IsPreconnected radialSegment := by
  have h : radialSegment = (univ : Set (Icc (0 : ℝ) 1)) ×ˢ ({1} : Set Circle) := by
    ext z
    simp [radialSegment]
  rw [h]
  exact isPreconnected_univ.prod isPreconnected_singleton

/-- The radial tangle stands over the radial segment. -/
theorem fst_image_radialTangle {L : Type*} {h₀ h₁ r : ℝ} (hr : 0 < r) (ε₀ ε₁ : L) :
    Prod.fst '' (radialTangle h₀ h₁ r hr ε₀ ε₁).1.1 = radialSegment := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ((mem_radialTangle_bands hr ε₀ ε₁ p).1 hp).1
  · intro hz
    refine ⟨(z, h₀ + (h₁ - h₀) * (z.1 : ℝ)), (mem_radialTangle_bands hr ε₀ ε₁ _).2 ⟨hz, ?_⟩, rfl⟩
    rw [sub_self, abs_zero]
    exact hr.le

/-- The points of the radial tangle over one point of the annulus form an interval of the
vertical line. -/
theorem ordConnected_radialTangle {L : Type*} {h₀ h₁ r : ℝ} (hr : 0 < r) (ε₀ ε₁ : L)
    (z : Icc (0 : ℝ) 1 × Circle) :
    {h : ℝ | (z, h) ∈ (radialTangle h₀ h₁ r hr ε₀ ε₁).1.1}.OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  obtain ⟨hz, ha'⟩ := (mem_radialTangle_bands hr ε₀ ε₁ _).1 ha
  obtain ⟨-, hb'⟩ := (mem_radialTangle_bands hr ε₀ ε₁ _).1 hb
  refine (mem_radialTangle_bands hr ε₀ ε₁ _).2 ⟨hz, ?_⟩
  rw [abs_le] at ha' hb' ⊢
  exact ⟨by linarith [ha'.1, hc.1], by linarith [hb'.2, hc.2]⟩

/-- Two points of the radial tangle whose first coordinates in the annulus agree lie over the
same point of the annulus. -/
theorem fst_eq_of_mem_radialTangle {L : Type*} {h₀ h₁ r : ℝ} (hr : 0 < r) (ε₀ ε₁ : L)
    {p q : (Icc (0 : ℝ) 1 × Circle) × ℝ} (hp : p ∈ (radialTangle h₀ h₁ r hr ε₀ ε₁).1.1)
    (hq : q ∈ (radialTangle h₀ h₁ r hr ε₀ ε₁).1.1) (h : (p.1.1 : ℝ) = (q.1.1 : ℝ)) :
    p.1 = q.1 :=
  Prod.ext (Subtype.ext h) (((mem_radialTangle_bands hr ε₀ ε₁ p).1 hp).1.trans
    ((mem_radialTangle_bands hr ε₀ ε₁ q).1 hq).1.symm)

/-- The radial segment is a properly embedded arc of the annulus. -/
theorem exists_isRelMulticurve_radialSegment :
    ∃ P : Set (Icc (0 : ℝ) 1 × Circle),
      Surface.IsRelMulticurve ((𝓡∂ 1).prod (𝓡 1)) P radialSegment := by
  set γ : unitInterval → Icc (0 : ℝ) 1 × Circle := fun t => (t, 1) with hγdef
  have hcont : Continuous γ := continuous_id.prodMk continuous_const
  have hinj : Function.Injective γ := fun t t' h => congrArg Prod.fst h
  have hemb : Topology.IsEmbedding γ := (hcont.isClosedEmbedding hinj).isEmbedding
  have hb : ∀ t, γ t ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle) ↔ t = 0 ∨ t = 1 :=
    fun t => by
      rw [mem_boundary_iff]
      exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
        (Subtype.ext_iff (a1 := t) (a2 := 1)).symm
  have hrange : range γ = radialSegment := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      rfl
    · intro hz
      exact ⟨z.1, Prod.ext rfl (show (1 : Circle) = z.2 from hz.symm)⟩
  refine ⟨{x | ∃ _ : Fin 1, γ 0 = x ∨ γ 1 = x}, 0, 1, Fin.elim0, fun _ => γ, fun i => i.elim0,
    fun _ => ⟨hemb, hb⟩, fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i => i.elim0, ?_, rfl⟩
  rw [iUnion_of_empty, empty_union, iUnion_const, hrange]

/-! ### Charts of the annulus at its boundary -/

section Chart

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × Circle}

/-- A continuous map from the half-plane to the annulus that sends the boundary line to boundary
points maps it into one of the two boundary circles: the first coordinate of the image of a
boundary point does not depend on the point. -/
theorem fst_eq_of_boundary_iff (hc : Continuous ψ)
    (hb : ∀ x, ψ x ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle) ↔ x.1 0 = 0)
    {x y : EuclideanHalfSpace 2} (hx : x.1 0 = 0) (hy : y.1 0 = 0) :
    ((ψ x).1 : ℝ) = ((ψ y).1 : ℝ) := by
  have hf : Continuous fun u : ℝ => ((ψ (bpt u)).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp (hc.comp continuous_bpt))
  have hv : ∀ u : ℝ, ((ψ (bpt u)).1 : ℝ) = 0 ∨ ((ψ (bpt u)).1 : ℝ) = 1 := fun u =>
    (mem_boundary_iff _).1 ((hb (bpt u)).2 (bpt_val_zero u))
  have key : ∀ u u' : ℝ, ((ψ (bpt u)).1 : ℝ) = 0 → ((ψ (bpt u')).1 : ℝ) = 1 → False := by
    intro u u' h0 h1
    have hpre := isPreconnected_range hf
    obtain ⟨c, hc⟩ := hpre.Icc_subset ⟨u, h0⟩ ⟨u', h1⟩
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
    have hc' : ((ψ (bpt c)).1 : ℝ) = 1 / 2 := hc
    rcases hv c with h | h <;> rw [hc'] at h <;> norm_num at h
  rw [eq_bpt hx, eq_bpt hy]
  rcases hv (x.1 1) with h | h <;> rcases hv (y.1 1) with h' | h'
  · rw [h, h']
  · exact (key _ _ h h').elim
  · exact (key _ _ h' h).elim
  · rw [h, h']

/-- The radial segment does not cut off a half-disc: it is not the image of the standard curve
under a chart of the annulus at its boundary, smooth or not, because its two end points lie on
different boundary circles. -/
theorem image_cornerCurve_ne_radialSegment (hψ : Continuous ψ) (hinj : InjOn ψ standardHalfDisc)
    (hbd : ∀ x, ψ x ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle) ↔ x.1 0 = 0) :
    ψ '' cornerCurve ≠ radialSegment := by
  intro h
  have hc : ∀ u : ℝ, u ^ 2 = 1 → bpt u ∈ cornerCurve := fun u hu => by
    change 4 * (bpt u).1 0 = 1 - (bpt u).1 1 ^ 2
    rw [bpt_val_zero, bpt_val_one, hu]
    ring
  have ha : (ψ (bpt (-1))).2 = 1 := by
    have h1 : ψ (bpt (-1)) ∈ ψ '' cornerCurve := mem_image_of_mem ψ (hc (-1) (by norm_num))
    rw [h] at h1
    exact h1
  have hb : (ψ (bpt 1)).2 = 1 := by
    have h1 : ψ (bpt 1) ∈ ψ '' cornerCurve := mem_image_of_mem ψ (hc 1 (by norm_num))
    rw [h] at h1
    exact h1
  have hfst := fst_eq_of_boundary_iff hψ hbd (bpt_val_zero (-1)) (bpt_val_zero 1)
  have heq : ψ (bpt (-1)) = ψ (bpt 1) := Prod.ext (Subtype.ext hfst) (ha.trans hb.symm)
  have h2 := hinj (bpt_mem_standardHalfDisc (by norm_num))
    (bpt_mem_standardHalfDisc (by norm_num)) heq
  have h3 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h2
  simp only [bpt_val_one] at h3
  norm_num at h3

end Chart

end Skein.AnnulusArc
