/-
The round diagram of the shell as a surface diagram.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.PushedDisc
import Canon.Lemmas.FloerAnalysis.OneHandle.MappedDisc
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherNotions.InducedSystem.Existence
import Canon.Lemmas.FurtherNotions.SuturedFloer.StripCorners
import Canon.Models.FurtherNotions.SuturedFloer.RoundDiagram
import Canon.Sutured.Floer.DecomposedDiagram

/-!
# The round diagram cut along a disc

In the annulus of the round diagram the strip `1 / 2 ≤ Re w ≤ 5` is a bigon with both vertices on
the outer boundary.  The lower circle crosses its edge `Re w = 1 / 2`, the upper circle lies left of
it.  The strip describes a disc in the shell that splits off a ball.  The decomposed diagram has two
components, each with a copy of the strip: the part of the annulus left of the other edge, with the
two circles, and the part right of the first.  One of the two rigid disks crosses the strip.

## Main definitions and results

* `FurtherNotions.StripDiagram.decomposed`: the decomposed diagram.
* `FurtherNotions.StripDiagram.nonempty_surfaceFloerData`: it has Floer data.
* `FurtherNotions.StripDiagram.exists_lift`: the two rigid disks lift to it.
* `FurtherNotions.StripDiagram.exists_induced`: for every system of orientations of the round diagram
  the decomposed diagram has one with equal signs on matching disks.
* `FurtherNotions.StripDiagram.exists_not_induced`: another one differs on the disk across the strip.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Function TopologicalSpace HeegaardFloer HeegaardFloer.CurveFamily Sutured
  Sutured.Shell SymmetricProductSpace

noncomputable section

namespace FurtherNotions.StripDiagram

open RoundDiagram FloerTheory.SuturedShellSigns FloerAnalysis

/-! ### Curves on one component -/

section Sum

variable {S₁ S₂ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [TopologicalSpace S₂]
  [ChartedSpace ℂ S₂] {d : ℕ}

/-- On a component a curve has the velocity that it has on the sum. -/
theorem velocity_inl (c : Circle → S₁) (t : Circle) :
    velocity (fun t => (Sum.inl (c t) : S₁ ⊕ S₂)) t = velocity c t := by
  simp [velocity]

/-- The curves of a family on one component form a family on the sum. -/
theorem isCurveFamily_inl {c : Fin d → Circle → S₁} (hc : IsCurveFamily c) :
    IsCurveFamily fun k t => (Sum.inl (c k t) : S₁ ⊕ S₂) where
  injective k := Sum.inl_injective.comp (hc.injective k)
  disjoint i j hij := Set.disjoint_left.2 fun p ⟨s, hs⟩ ⟨t, ht⟩ =>
    Set.disjoint_left.1 (hc.disjoint hij) ⟨s, rfl⟩ ⟨t, Sum.inl_injective (ht.trans hs.symm)⟩
  contMDiff k := ContMDiff.inl.comp (hc.contMDiff k)
  velocity_ne_zero k s := by
    rw [velocity_inl]
    exact hc.velocity_ne_zero k s

/-- Families that cross on one component cross on the sum. -/
theorem crosses_inl {a b : Fin d → Circle → S₁} (h : Crosses a b) :
    Crosses (fun k t => (Sum.inl (a k t) : S₁ ⊕ S₂)) fun k t => (Sum.inl (b k t) : S₁ ⊕ S₂) :=
  fun i j s t e => by
    rw [velocity_inl, velocity_inl]
    exact h i j s t (Sum.inl_injective e)

end Sum

/-! ### Curves on an open piece -/

section Piece

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {U : Opens S}

/-- A smooth map into an open piece of a surface is smooth as a map to the piece. -/
theorem contMDiff_codRestrict {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : WithTop ℕ∞} {f : M → S} (hf : ContMDiff I 𝓘(ℝ, ℂ) n f) (h : ∀ x, f x ∈ U) :
    ContMDiff I 𝓘(ℝ, ℂ) n fun x => (⟨f x, h x⟩ : U) := fun x =>
  contMDiffAt_iff.2 ⟨(hf.continuous.subtype_mk h).continuousAt, (contMDiffAt_iff.1 (hf x)).2⟩

/-- On an open piece a curve has the velocity that it has on the surface. -/
theorem velocity_codRestrict (c : Circle → S) (h : ∀ t, c t ∈ U) (t : Circle) :
    velocity (fun t => (⟨c t, h t⟩ : U)) t = velocity c t :=
  rfl

/-- The curves of a family in an open piece form a family on the piece. -/
theorem isCurveFamily_codRestrict {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (h : ∀ k t, c k t ∈ U) : IsCurveFamily fun k t => (⟨c k t, h k t⟩ : U) where
  injective k := fun _ _ e => hc.injective k (congrArg Subtype.val e)
  disjoint i j hij := Set.disjoint_left.2 fun p ⟨s, hs⟩ ⟨t, ht⟩ =>
    Set.disjoint_left.1 (hc.disjoint hij) ⟨s, rfl⟩ ⟨t, congrArg Subtype.val (ht.trans hs.symm)⟩
  contMDiff k := contMDiff_codRestrict (hc.contMDiff k) fun _ => h k _
  velocity_ne_zero k s := by
    rw [velocity_codRestrict]
    exact hc.velocity_ne_zero k s

/-- Families in an open piece that cross on the surface cross on the piece. -/
theorem crosses_codRestrict {a b : Fin d → Circle → S} (hab : Crosses a b)
    (ha : ∀ k t, a k t ∈ U) (hb : ∀ k t, b k t ∈ U) :
    Crosses (fun k t => (⟨a k t, ha k t⟩ : U)) fun k t => (⟨b k t, hb k t⟩ : U) :=
  fun i j s t e => by
    rw [velocity_codRestrict, velocity_codRestrict]
    exact hab i j s t (congrArg Subtype.val e)

end Piece

/-! ### The strip -/

/-- The part of the annulus where the real part lies in `s`. -/
def part (s : Set ℝ) : Set Equator := {w | (w : ℂ).re ∈ s}

/-- The boundary of a part. -/
theorem frontier_part (s : Set ℝ) : frontier (part s) = part (frontier s) := by
  refine (equatorOpens.isOpen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
    continuous_subtype_val (Complex.re ⁻¹' s)).symm.trans ?_
  rw [Complex.frontier_preimage_re]
  rfl

/-- A part over a closed set is closed. -/
theorem isClosed_part {s : Set ℝ} (hs : IsClosed s) : IsClosed (part s) :=
  hs.preimage (Complex.continuous_re.comp continuous_subtype_val)

/-- A part over an open set is open. -/
theorem isOpen_part {s : Set ℝ} (hs : IsOpen s) : IsOpen (part s) :=
  hs.preimage (Complex.continuous_re.comp continuous_subtype_val)

/-- The strip is a subsurface. -/
theorem isSubsurface_strip : IsSubsurface (part (Icc (1 / 2) 5)) := by
  refine ⟨isClosed_part isClosed_Icc, fun q hq => ?_⟩
  rw [frontier_part, frontier_Icc (by norm_num)] at hq
  obtain ⟨a, b, ha, h⟩ : ∃ a b : ℝ, a ≠ 0 ∧
      ∀ᶠ r in 𝓝 (q : ℂ).re, r ∈ Icc (1 / 2 : ℝ) 5 ↔ 0 ≤ a * r + b := by
    rcases hq with hq | hq <;> rw [show (q : ℂ).re = _ from hq]
    · refine ⟨1, -(1 / 2), one_ne_zero, ?_⟩
      filter_upwards [Iio_mem_nhds (show (1 / 2 : ℝ) < 5 by norm_num)] with r hr
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, le_of_lt hr⟩⟩
    · refine ⟨-1, 5, by norm_num, ?_⟩
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 5 by norm_num)] with r hr
      exact ⟨fun h => by linarith [h.2], fun h => ⟨le_of_lt hr, by linarith⟩⟩
  have hc : ContDiff ℝ ∞ fun z : ℂ => a * z.re + b :=
    (contDiff_const.mul Complex.reCLM.contDiff).add contDiff_const
  refine ⟨fun z => a * (z : ℂ).re + b, (hc.contMDiff.comp contMDiff_subtype_val) q,
    fun h0 => ha ?_, (Complex.continuous_re.comp continuous_subtype_val).continuousAt.eventually h⟩
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℝ)) q
    (g := fun z : ℂ => a * z.re + b) (f := (Subtype.val : Equator → ℂ))
    ((hc.contMDiff _).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1) q).mdifferentiableAt one_ne_zero)
  rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h1
  have h2 := congrArg (fun L => L (1 : ℂ)) (h1.symm.trans h0)
  have h3 : HasFDerivAt (fun z : ℂ => a * z.re + b) (a • Complex.reCLM) (q : ℂ) :=
    (Complex.reCLM.hasFDerivAt.const_mul a).add_const b
  rw [h3.fderiv] at h2
  have h4 : a * (1 : ℂ).re = 0 := h2
  simpa using h4

/-! ### The surface -/

/-- The annulus left of the strip with one copy of the strip. -/
def left : Opens Equator := ⟨part (Iio 5), isOpen_part isOpen_Iio⟩

/-- The annulus right of the strip with the other copy. -/
def right : Opens Equator := ⟨part (Ioi (1 / 2)), isOpen_part isOpen_Ioi⟩

/-- The surface of the decomposed diagram. -/
abbrev Surface : Type := left ⊕ right

/-- The lower circle lies left of the line `Re w = 5`. -/
theorem re_lt_of_mem_lower {q : Equator} (hq : q ∈ lower 0) : (q : ℂ).re < 5 := by
  have h := mem_lower.1 hq
  rw [Complex.normSq_apply] at h
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h
  nlinarith [mul_self_nonneg (q : ℂ).im]

/-- The upper circle lies left of the strip. -/
theorem re_lt_of_mem_upper {q : Equator} (hq : q ∈ upper 0) : (q : ℂ).re < 1 / 2 := by
  have h := mem_upper.1 hq
  rw [Complex.normSq_apply] at h
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h
  nlinarith [mul_self_nonneg (q : ℂ).im]

/-- The lower circle lies in the left component. -/
theorem lower_mem_left (k : Fin 1) (t : Circle) : diagram.lower k t ∈ left := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact re_lt_of_mem_lower (mem_range_self t)

/-- The upper circle lies in the left component. -/
theorem upper_mem_left (k : Fin 1) (t : Circle) : diagram.upper k t ∈ left := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact (re_lt_of_mem_upper (mem_range_self t)).trans (by norm_num)

/-- The lower circle on the left component. -/
def lowerCurve : Fin 1 → Circle → Surface := fun k t =>
  Sum.inl ⟨diagram.lower k t, lower_mem_left k t⟩

/-- The upper circle on the left component. -/
def upperCurve : Fin 1 → Circle → Surface := fun k t =>
  Sum.inl ⟨diagram.upper k t, upper_mem_left k t⟩

/-- The projection of the surface of the decomposed diagram. -/
def proj : Surface → Equator := Sum.elim Subtype.val Subtype.val

/-- **The decomposed diagram** of the round diagram with the strip as its region. -/
def decomposed :
    DecomposedDiagram lower upper (range ∘ lowerCurve) (range ∘ upperCurve) where
  region := part (Icc (1 / 2) 5)
  edgeA := part {1 / 2}
  edgeB := part {5}
  copyA := Sum.inl '' (Subtype.val ⁻¹' part (Icc (1 / 2) 5))
  copyB := Sum.inr '' (Subtype.val ⁻¹' part (Icc (1 / 2) 5))
  proj := proj
  isSubsurface := isSubsurface_strip
  frontier_region := by
    rw [frontier_part, frontier_Icc (by norm_num)]
    rfl
  isClosed_edges := ⟨isClosed_part isClosed_singleton, isClosed_part isClosed_singleton⟩
  disjoint_edges := Set.disjoint_left.2 fun z hz hz' => by
    have h : (1 / 2 : ℝ) = 5 := Eq.trans (Eq.symm hz) hz'
    norm_num at h
  hasCorners := exists_halfStrips Topology.IsEmbedding.subtypeVal (by norm_num) fun z hz =>
    ⟨⟨z, by
      rintro rfl
      norm_num at hz⟩, rfl⟩
  disjoint_lower k := Set.disjoint_left.2 fun z hz hz' => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    have h := re_lt_of_mem_lower hz
    rw [show (z : ℂ).re = 5 from hz'] at h
    norm_num at h
  disjoint_upper k := Set.disjoint_left.2 fun z hz hz' => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact (re_lt_of_mem_upper hz).ne hz'
  isLocalDiffeomorph := isLocalDiffeomorph_sum_iff.2
    ⟨Manifold.isLocalDiffeomorph_subtype_val _, Manifold.isLocalDiffeomorph_subtype_val _⟩
  bijOn_outside := by
    have hne : ∀ (z : left) (w : right), (z : Equator) ∉ part (Icc (1 / 2) 5) → (z : Equator) ≠ w :=
      fun z w hz h => hz ⟨(show (1 / 2 : ℝ) < ((z : Equator) : ℂ).re from h ▸ w.2).le, le_of_lt z.2⟩
    refine ⟨fun z hz => hz, ?_, fun q hq => ?_⟩
    · rintro (z | z) hz (w | w) hw h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd h (hne z w hz)
      · exact absurd h.symm (hne w z hw)
      · exact congrArg Sum.inr (Subtype.ext h)
    · by_cases h : (q : ℂ).re < 5
      · exact ⟨Sum.inl ⟨q, h⟩, hq, rfl⟩
      · exact ⟨Sum.inr ⟨q, lt_of_lt_of_le (by norm_num) (not_lt.1 h)⟩, hq, rfl⟩
  preimage_region := by
    ext (z | z)
    · simp [proj]
    · simp [proj]
  isClosed_copies := ⟨Topology.IsClosedEmbedding.inl.isClosedMap _
      ((isClosed_part isClosed_Icc).preimage continuous_subtype_val),
    Topology.IsClosedEmbedding.inr.isClosedMap _
      ((isClosed_part isClosed_Icc).preimage continuous_subtype_val)⟩
  disjoint_copies := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, -, rfl⟩ ⟨w, -, h⟩
    exact Sum.inr_ne_inl h
  bijOn_copyA := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hz, fun h => (show ((z : Equator) : ℂ).re < 5 from z.2).ne h⟩
    · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
      exact congrArg Sum.inl (Subtype.ext h)
    · rintro q ⟨hq, hq'⟩
      exact ⟨Sum.inl ⟨q, lt_of_le_of_ne hq.2 hq'⟩, ⟨_, hq, rfl⟩, rfl⟩
  bijOn_copyB := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hz, fun h => (show 1 / 2 < ((z : Equator) : ℂ).re from z.2).ne' h⟩
    · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
      exact congrArg Sum.inr (Subtype.ext h)
    · rintro q ⟨hq, hq'⟩
      exact ⟨Sum.inr ⟨q, lt_of_le_of_ne hq.1 (Ne.symm hq')⟩, ⟨_, hq, rfl⟩, rfl⟩
  range_lower := by
    refine congrArg range (funext fun k => Set.ext ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rintro (z | z)
    · refine ⟨?_, fun ⟨⟨t, ht⟩, _⟩ => ⟨t, congrArg Sum.inl (Subtype.ext ht)⟩⟩
      rintro ⟨t, ht⟩
      exact ⟨⟨t, congrArg Subtype.val (Sum.inl_injective ht)⟩, fun ⟨_, _, h⟩ => Sum.inr_ne_inl h⟩
    · refine iff_of_false (fun ⟨_, h⟩ => Sum.inl_ne_inr h) fun ⟨h, hz⟩ => hz ⟨z, ?_, rfl⟩
      exact ⟨le_of_lt z.2, (re_lt_of_mem_lower h).le⟩
  range_upper := by
    refine congrArg range (funext fun k => Set.ext ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rintro (z | z)
    · refine ⟨?_, fun ⟨⟨t, ht⟩, h⟩ => ⟨t, congrArg Sum.inl (Subtype.ext ht)⟩⟩
      rintro ⟨t, ht⟩
      obtain rfl : _ = z := Sum.inl_injective ht
      refine ⟨⟨t, rfl⟩, ?_⟩
      rintro ⟨w, hw, h⟩
      obtain rfl := Sum.inl_injective h
      exact (re_lt_of_mem_upper (mem_range_self t)).not_ge hw.1
    · refine iff_of_false (fun ⟨_, h⟩ => Sum.inl_ne_inr h) fun ⟨h, _⟩ => ?_
      exact lt_asymm (re_lt_of_mem_upper h) z.2

/-- The strip has interior points. -/
theorem nonempty_interior_region : (interior decomposed.region).Nonempty := by
  have h : (value (9 / 2) : ℂ).re ∈ Ioo (1 / 2 : ℝ) 5 := by
    rw [coe_value (by norm_num)]
    norm_num
  exact ⟨value (9 / 2), mem_interior.2 ⟨part (Ioo (1 / 2) 5), fun w hw => Ioo_subset_Icc_self hw,
    isOpen_part isOpen_Ioo, h⟩⟩

/-- Over them the projection is not injective. -/
theorem not_injective_proj : ¬ Injective proj := fun h => by
  have hv : (value (9 / 2) : ℂ).re = 9 / 2 := by
    rw [coe_value (by norm_num)]
    norm_num
  have hl : value (9 / 2) ∈ left := hv.trans_lt (by norm_num)
  have hr : value (9 / 2) ∈ right := lt_of_lt_of_eq (by norm_num) hv.symm
  exact Sum.inl_ne_inr (h (show proj (Sum.inl ⟨_, hl⟩) = proj (Sum.inr ⟨_, hr⟩) from rfl))

/-! ### Families of curves -/

/-- The lower circle is a family of curves. -/
theorem isCurveFamily_lowerCurve : IsCurveFamily lowerCurve :=
  isCurveFamily_inl (isCurveFamily_codRestrict diagram.isCurveFamily_lower lower_mem_left)

/-- The upper circle is a family of curves. -/
theorem isCurveFamily_upperCurve : IsCurveFamily upperCurve :=
  isCurveFamily_inl (isCurveFamily_codRestrict diagram.isCurveFamily_upper upper_mem_left)

/-- The circles cross. -/
theorem crosses_curves : Crosses lowerCurve upperCurve :=
  crosses_inl (crosses_codRestrict diagram.crosses lower_mem_left upper_mem_left)

/-- The lower circle is smooth. -/
theorem contMDiff_lowerCurve (k : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => lowerCurve k (Circle.exp θ) :=
  ContMDiff.inl.comp (contMDiff_codRestrict
    ((diagram.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    fun θ => lower_mem_left k (Circle.exp θ))

/-- The upper circle is smooth. -/
theorem contMDiff_upperCurve (k : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => upperCurve k (Circle.exp θ) :=
  ContMDiff.inl.comp (contMDiff_codRestrict
    ((diagram.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    fun θ => upper_mem_left k (Circle.exp θ))

/-! ### Floer data -/

/-- A convex set without the origin is connected in the annulus. -/
theorem isPreconnected_of_convex {C : Set ℂ} (hC : Convex ℝ C) (h0 : (0 : ℂ) ∉ C) :
    IsPreconnected ((Subtype.val : Equator → ℂ) ⁻¹' C) := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h : (Subtype.val : Equator → ℂ) '' (Subtype.val ⁻¹' C) = C :=
    image_preimage_eq_of_subset fun z hz => ⟨⟨z, fun h => h0 (h ▸ hz)⟩, rfl⟩
  exact h.symm ▸ hC.isPreconnected

/-- The left component is connected. -/
theorem isPreconnected_left : IsPreconnected (left : Set Equator) := by
  have hre : ∀ s : Set ℝ, Convex ℝ s → Convex ℝ (Complex.re ⁻¹' s) := fun s hs =>
    hs.linear_preimage Complex.reLm
  have him : ∀ s : Set ℝ, Convex ℝ s → Convex ℝ (Complex.im ⁻¹' s) := fun s hs =>
    hs.linear_preimage Complex.imLm
  have h1 := isPreconnected_of_convex ((hre _ (convex_Iio 5)).inter (him _ (convex_Ioi 0)))
    fun h => lt_irrefl (0 : ℝ) h.2
  have h2 := isPreconnected_of_convex (hre _ (convex_Iio 0)) fun h => lt_irrefl (0 : ℝ) h
  have h3 := isPreconnected_of_convex ((hre _ (convex_Iio 5)).inter (him _ (convex_Iio 0)))
    fun h => lt_irrefl (0 : ℝ) h.2
  have h4 := isPreconnected_of_convex (hre _ (convex_Ioo 0 5)) fun h => lt_irrefl (0 : ℝ) h.1
  have ha : (⟨-1, 1⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hb : (⟨-1, -1⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hc : (⟨1, 1⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have key := IsPreconnected.union (value ⟨1, 1⟩)
    (Or.inl (Or.inl (by simp only [mem_preimage, coe_value hc]; norm_num)))
    (by simp only [mem_preimage, coe_value hc]; norm_num)
    (IsPreconnected.union (value ⟨-1, -1⟩)
      (Or.inr (by simp only [mem_preimage, coe_value hb]; norm_num))
      (by simp only [mem_preimage, coe_value hb]; norm_num)
      (IsPreconnected.union (value ⟨-1, 1⟩) (by simp only [mem_preimage, coe_value ha]; norm_num)
        (by simp only [mem_preimage, coe_value ha]; norm_num) h1 h2) h3) h4
  convert key using 1
  ext w
  refine ⟨fun hw => ?_, ?_⟩
  · have hw : (w : ℂ).re < 5 := hw
    rcases lt_trichotomy (w : ℂ).im 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hw, h⟩)
    · rcases lt_trichotomy (w : ℂ).re 0 with h' | h' | h'
      · exact Or.inl (Or.inl (Or.inr h'))
      · exact absurd (Complex.ext h' h) w.ne_zero
      · exact Or.inr ⟨h', hw⟩
    · exact Or.inl (Or.inl (Or.inl ⟨hw, h⟩))
  · rintro (((h | h) | h) | h)
    exacts [h.1, lt_trans (show (w : ℂ).re < 0 from h) (by norm_num), h.1, h.2]

instance : Nonempty Surface := ⟨lowerCurve 0 1⟩

/-- The points of the two circles. -/
abbrev circles : Set Surface := ⋃ k, (range ∘ lowerCurve) k ∪ (range ∘ upperCurve) k

/-- The circles are compact. -/
theorem isCompact_circles : IsCompact circles :=
  isCompact_iUnion fun k => (isCompact_range (isCurveFamily_lowerCurve.continuous k)).union
    (isCompact_range (isCurveFamily_upperCurve.continuous k))

/-- The circles lie on the left component. -/
theorem circles_subset : circles ⊆ range Sum.inl := by
  refine iUnion_subset fun k => union_subset ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩

/-- Finitely many points off the circles meet every region. -/
theorem exists_finite_meetsEveryRegion : ∃ B : Set Surface, B.Finite ∧ Disjoint B circles ∧
    MeetsEveryRegion (range ∘ lowerCurve) (range ∘ upperCurve) B := by
  classical
  have : LocallyConnectedSpace Surface := ChartedSpace.locallyConnectedSpace ℂ Surface
  choose U hU P hP hcov using FloerAnalysis.Diag.exists_preconnected_cover
    isCurveFamily_lowerCurve isCurveFamily_upperCurve crosses_curves
  simp only [← iUnion_union_distrib] at hP hcov
  obtain ⟨s, -, hs⟩ := isCompact_circles.elim_nhds_subcover (fun q => interior (U q))
    fun q _ => interior_mem_nhds.2 (hU q)
  set pick : Surface × (Bool × Bool) → Set Surface := fun x =>
    if h : (P x.1 x.2).Nonempty then {h.some} else ∅ with hpick
  have hsub : ∀ x, pick x ⊆ P x.1 x.2 := fun x => by
    simp only [hpick]
    split_ifs with h
    · exact singleton_subset_iff.2 h.some_mem
    · exact empty_subset _
  set far : right := ⟨value 5, by
    show (value 5 : ℂ).re ∈ Ioi (1 / 2 : ℝ)
    rw [coe_value (by norm_num)]
    norm_num⟩
  refine ⟨insert (Sum.inr far)
    (⋃ x ∈ (s ×ˢ (Finset.univ : Finset (Bool × Bool)) : Finset _), pick x), ?_, ?_, fun x hx => ?_⟩
  · refine ((Finset.finite_toSet _).biUnion fun x _ => ?_).insert _
    simp only [hpick]
    split_ifs <;> simp
  · refine disjoint_insert_left.2 ⟨fun h => ?_, disjoint_iUnion₂_left.2 fun x _ =>
      Set.disjoint_left.2 fun y hy => (hP x.1 x.2).2 (hsub x hy)⟩
    obtain ⟨_, h⟩ := circles_subset h
    exact Sum.inl_ne_inr h
  · rcases x with w | w
    · -- the region of a point of the left component comes near the circles
      set R := connectedComponentIn circlesᶜ (Sum.inl w : Surface)
      have hR : IsOpen R := isCompact_circles.isClosed.isOpen_compl.connectedComponentIn
      obtain ⟨z, hzR, hz⟩ : (R ∩ ⋃ q ∈ s, interior (U q)).Nonempty := by
        by_contra hne
        have hcl : IsClosed R := by
          refine isClosed_of_closure_subset fun y hy => ?_
          have hyC : y ∉ circles := fun h => by
            obtain ⟨z, hz⟩ := mem_closure_iff.1 hy _ (isOpen_biUnion fun q _ => isOpen_interior)
              (hs h)
            exact hne ⟨z, hz.2, hz.1⟩
          refine (isPreconnected_connectedComponentIn.subset_closure (subset_insert y R)
            (insert_subset hy subset_closure)).subset_connectedComponentIn
            (mem_insert_of_mem _ (mem_connectedComponentIn hx))
            (insert_subset hyC (connectedComponentIn_subset _ _)) (mem_insert _ _)
        have hl : IsPreconnected (range (Sum.inl : left → Surface)) := by
          rw [← image_univ]
          exact (Subtype.preconnectedSpace isPreconnected_left).isPreconnected_univ.image _
            continuous_inl.continuousOn
        have h := hl.subset_isClopen ⟨hcl, hR⟩ ⟨_, mem_range_self w, mem_connectedComponentIn hx⟩
          (show lowerCurve 0 1 ∈ range Sum.inl from ⟨_, rfl⟩)
        exact connectedComponentIn_subset _ _ h (mem_iUnion.2 ⟨0, Or.inl (mem_range_self 1)⟩)
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
      have hzC : z ∉ circles := connectedComponentIn_subset _ _ hzR
      obtain ⟨σ, hσ⟩ := mem_iUnion.1 (hcov q ⟨interior_subset hzq, hzC⟩)
      have hne : (P q σ).Nonempty := ⟨z, hσ⟩
      refine ⟨hne.some, mem_insert_of_mem _ (mem_iUnion₂.2 ⟨(q, σ), by simp [hq], by
        simp [hpick, hne]⟩), ?_⟩
      exact (connectedComponentIn_eq hzR).superset
        ((hP q σ).1.subset_connectedComponentIn hσ (hP q σ).2 hne.some_mem)
    · refine ⟨_, mem_insert _ _, ?_⟩
      have hr : IsPreconnected (right : Set Equator) := isPreconnected_of_convex
        ((convex_Ioi (1 / 2 : ℝ)).linear_preimage Complex.reLm) fun h => by
          have h' : (1 / 2 : ℝ) < 0 := h
          norm_num at h'
      refine IsPreconnected.subset_connectedComponentIn (s := range Sum.inr) ?_ ⟨w, rfl⟩ ?_ ⟨_, rfl⟩
      · rw [← image_univ]
        exact (Subtype.preconnectedSpace hr).isPreconnected_univ.image _
          continuous_inr.continuousOn
      · rintro _ ⟨v, rfl⟩ h
        obtain ⟨_, h⟩ := circles_subset h
        exact Sum.inl_ne_inr h

/-- **The decomposed diagram has Floer data.** -/
theorem nonempty_surfaceFloerData :
    Nonempty (SurfaceFloerData (range ∘ lowerCurve) (range ∘ upperCurve)) := by
  have : SecondCountableTopology Equator :=
    inferInstanceAs (SecondCountableTopology ↥({0}ᶜ : Set ℂ))
  have : LocallyCompactSpace Surface := ChartedSpace.locallyCompactSpace ℂ Surface
  obtain ⟨B, hB, hBd, hmeet⟩ := exists_finite_meetsEveryRegion
  obtain ⟨g, hg⟩ := FloerAnalysis.Diag.exists_hermitianMetric (S := Surface)
  obtain ⟨N, hN, hCN, hNB, hNc⟩ := exists_open_between_and_isCompact_closure isCompact_circles
    hB.isClosed.isOpen_compl (disjoint_right.1 hBd)
  set V : Set (SymmetricProductSpace Surface 1) := {x | ∀ p ∈ points x, p ∈ (closure N)ᶜ}
  have hmem : ∀ (W : Set Surface) (p : Fin 1 → Surface),
      SymmetricProductSpace.mk p ∈ {x | ∀ q ∈ points x, q ∈ W} ↔ p 0 ∈ W := fun W p => by
    refine ⟨fun h => h _ (mem_points_mk.2 ⟨0, rfl⟩), fun h q hq => ?_⟩
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
    rwa [Subsingleton.elim k 0]
  have h0 : Continuous fun p : Fin 1 → Surface => p 0 := continuous_apply 0
  have hV : IsOpen V := isQuotientMap_mk.isOpen_preimage.1 <| by
    rw [show SymmetricProductSpace.mk ⁻¹' V = (fun p => p 0) ⁻¹' (closure N)ᶜ from
      Set.ext fun p => hmem _ p]
    exact isClosed_closure.isOpen_compl.preimage h0
  have hW : IsClosed {x : SymmetricProductSpace Surface 1 | ∀ p ∈ points x, p ∈ Nᶜ} :=
    isQuotientMap_mk.isClosed_preimage.1 <| by
      rw [show SymmetricProductSpace.mk ⁻¹' {x : SymmetricProductSpace Surface 1 |
        ∀ p ∈ points x, p ∈ Nᶜ} = (fun p => p 0) ⁻¹' Nᶜ from Set.ext fun p => hmem _ p]
      exact hN.isClosed_compl.preimage h0
  have hdis : Disjoint (closure V) (torus (range ∘ lowerCurve) ∪ torus (range ∘ upperCurve)) := by
    refine Set.disjoint_left.2 fun x hx hxT => ?_
    have hx' := closure_minimal (s := V)
      (fun x hx p hp h => (show ∀ q ∈ points x, q ∈ (closure N)ᶜ from hx) p hp (subset_closure h))
      hW hx
    rcases hxT with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (hmem _ p).1 hx' (hCN (mem_iUnion.2 ⟨0, Or.inl (hp 0)⟩))
    · exact (hmem _ p).1 hx' (hCN (mem_iUnion.2 ⟨0, Or.inr (hp 0)⟩))
  have hinj : SymmetricProductSpace.mk '' {p : Fin 1 → Surface | ¬ Injective p} ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact absurd (injective_of_subsingleton p) hp
  refine ⟨⟨B, V, g, ⟨_, ⟨⟨hB, hBd, hV, hinj, ?_, hdis.mono_left subset_closure, hg⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hinj g⟩⟩, hmeet,
    ⟨closure N, hNc, fun p ⟨k, hk⟩ => (hmem _ p).2 (Subsingleton.elim k 0 ▸ hk)⟩, hdis⟩⟩
  rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
  exact (hmem _ p).2 fun h => hNB h (Subsingleton.elim k 0 ▸ hk)

/-! ### Systems of orientations -/

/-- The complex structure is a path of every choice of data. -/
theorem complexStructurePath_mem_paths {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} (T : SurfaceFloerData a b) :
    complexStructurePath (d := d) (SymmetricProductSpace S d) ∈ T.paths := by
  obtain ⟨F, ⟨⟨hfin, hdis, hV, hdiag, hB, htor, hg⟩, -⟩⟩ := T.exists_isNearlySymmetric
  have hI := ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag T.metric
  exact ⟨⟨hI, fun _ _ => ⟨⟨hfin, hdis, hV, hdiag, hB, htor, hg⟩, hI⟩⟩, fun _ => rfl⟩

/-- The paths of the data are tamed. -/
theorem isTamedPath {T : SurfaceFloerData (range ∘ lowerCurve) (range ∘ upperCurve)}
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace Surface 1)} (hJ : J ∈ T.paths) :
    Orientation.IsTamedPath (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      J := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := T.exists_isNearlySymmetric
  exact Orientation.isTamedPath_of_isNearlySymmetricPathFor hdiag hg
    isCurveFamily_lowerCurve isCurveFamily_upperCurve contMDiff_lowerCurve contMDiff_upperCurve hVT
    hJ.1.1

/-- Whether a disk has a sign does not depend on the system. -/
theorem exists_hasDiskSign_of {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set C(closedBall (0 : ℂ) 1, X)} {ε : ℤ}
    (h : o.HasDiskSign J φ O ε) (o' : CoherentOrientation 𝒥 Tα Tβ) :
    ∃ δ, o'.HasDiskSign J φ O δ := by
  obtain ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, -⟩ := h
  exact ⟨_, hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩

/-- The points of the tuples of a disk form a compact set. -/
theorem exists_compact_points {S : Type*} [TopologicalSpace S] [T2Space S] {d : ℕ}
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    ∃ K : Set S, IsCompact K ∧ ∀ z, ∀ p ∈ points (u z), p ∈ K := by
  have hproper : IsProperMap (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) :=
    isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨SymmetricProductSpace.mk.continuous, isClosedMap_mk, fun s => by
        refine Set.Finite.isCompact ?_
        obtain ⟨p, rfl⟩ := mk_surjective s
        refine (finite_range fun σ : Equiv.Perm (Fin d) => p ∘ σ).subset fun q hq => ?_
        obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff p q).1 (Eq.symm hq)
        exact ⟨σ, hσ.symm⟩⟩
  have hA := hproper.isCompact_preimage (isCompact_range u.continuous)
  refine ⟨_, isCompact_iUnion fun k => hA.image (continuous_apply k), fun z p hp => ?_⟩
  obtain ⟨P, hP⟩ := mk_surjective (u z)
  obtain ⟨k, hk⟩ := mem_points_mk.1 (hP.symm ▸ hp)
  exact mem_iUnion.2 ⟨k, P, ⟨z, hP.symm⟩, hk⟩

/-- The section of the projection over the left component. -/
def section₁ (w : Equator) : Surface :=
  open Classical in if h : w ∈ left then Sum.inl ⟨w, h⟩ else lowerCurve 0 1

/-- The section is the inverse of the projection of the left component. -/
theorem section₁_apply (w : left) : section₁ w = Sum.inl w := dif_pos w.2

/-- The section is a local biholomorphism of the left component. -/
theorem isLocalDiffeomorphOn_section₁ :
    IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω section₁ (left : Set Equator) := by
  rintro ⟨w, hw⟩
  have h := decomposed.isLocalDiffeomorph (Sum.inl ⟨w, hw⟩)
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h.localInverse_isLocalDiffeomorphAt ?_
  have hc := h.localInverse_contMDiffAt.continuousAt
  have h0 : h.localInverse w = Sum.inl ⟨w, hw⟩ := h.localInverse_left_inv h.localInverse_mem_target
  filter_upwards [hc.preimage_mem_nhds (isOpen_range_inl.mem_nhds ⟨_, h0.symm⟩),
    h.localInverse_eventuallyEq_right] with v ⟨a, ha⟩ hv
  obtain rfl : (a : Equator) = v := (congrArg decomposed.proj ha).trans hv
  rw [← ha, section₁_apply]

/-- The points of a disk of the decomposed diagram lie on the left component. -/
theorem mem_range_inl_of_mem_points {x y : SymmetricProductSpace Surface 1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Surface 1)}
    (hu : IsWhitneyDisk (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) x y u)
    (z : closedBall (0 : ℂ) 1) : ∀ p ∈ points (u z), p ∈ range Sum.inl := by
  have hc : IsClopen {x : SymmetricProductSpace Surface 1 | ∀ p ∈ points x, p ∈ range Sum.inl} := by
    have h : SymmetricProductSpace.mk ⁻¹'
        {x : SymmetricProductSpace Surface 1 | ∀ p ∈ points x, p ∈ range Sum.inl} =
          (fun p : Fin 1 → Surface => p 0) ⁻¹' range Sum.inl := by
      refine Set.ext fun p => ⟨fun h => h _ (mem_points_mk.2 ⟨0, rfl⟩), fun h q hq => ?_⟩
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
      rwa [Subsingleton.elim k 0]
    have h0 : Continuous fun p : Fin 1 → Surface => p 0 := continuous_apply 0
    exact ⟨isQuotientMap_mk.isClosed_preimage.1 (h ▸ isClosed_range_inl.preimage h0),
      isQuotientMap_mk.isOpen_preimage.1 (h ▸ isOpen_range_inl.preimage h0)⟩
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  have h1 : u ⟨1, by simp⟩ ∈
      {x : SymmetricProductSpace Surface 1 | ∀ p ∈ points x, p ∈ range Sum.inl} := by
    obtain ⟨P, hP, he⟩ := hu.2.2.1 ⟨1, by simp⟩ (by simp) (by simp)
    rw [← he]
    intro p hp
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    exact circles_subset (mem_iUnion.2 ⟨k, Or.inl (hP k)⟩)
  exact ((hc.preimage u.continuous).eq_univ ⟨_, h1⟩).superset (mem_univ z)

/-- **Every system of the round diagram induces one** of the decomposed diagram. -/
theorem exists_induced {T : SurfaceFloerData lower upper}
    (T' : SurfaceFloerData (range ∘ lowerCurve) (range ∘ upperCurve))
    (or : CoherentOrientation T.paths (torus lower) (torus upper)) :
    ∃ or' : CoherentOrientation T'.paths (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)),
      ∀ (x y : ↥(torus lower ∩ torus upper))
        (x' y' : ↥(torus (range ∘ lowerCurve) ∩ torus (range ∘ upperCurve)))
        (φ : WhitneyClass (torus lower) (torus upper) x.1 y.1)
        (φ' : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) x'.1 y'.1),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) _) _ _ _ _ φ,
      ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) _) _ _ _ _ φ',
        (∀ z, points (u z) = (points (u' z)).map proj) → ∀ ε,
          or'.HasDiskSign (x := x') (y := y') (complexStructurePath (d := 1) _) φ'
              {v | IsTranslate u' v} ε ↔
            or.HasDiskSign (x := x) (y := y) (complexStructurePath (d := 1) _) φ
              {v | IsTranslate u v} ε := by
  have hinj : InjOn proj (range Sum.inl) := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ h
    exact congrArg Sum.inl (Subtype.ext h)
  have hA : (⋃ k, range (lowerCurve k)) ⊆ range Sum.inl := iUnion_subset fun k =>
    subset_union_left.trans ((subset_iUnion _ k).trans circles_subset)
  have hB : (⋃ k, range (upperCurve k)) ⊆ range Sum.inl := iUnion_subset fun k =>
    subset_union_right.trans ((subset_iUnion _ k).trans circles_subset)
  have ha : ∀ k, proj '' range (lowerCurve k) = range (diagram.lower k) := fun k =>
    (range_comp proj (lowerCurve k)).symm
  have hb : ∀ k, proj '' range (upperCurve k) = range (diagram.upper k) := fun k =>
    (range_comp proj (upperCurve k)).symm
  have hl : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => diagram.lower k (Circle.exp θ) :=
    fun k => (diagram.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  have hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => diagram.upper k (Circle.exp θ) :=
    fun k => (diagram.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  -- two systems that agree along the projection
  obtain ⟨o'₀, o₀, hpush⟩ := FarFloer.Sutured.exists_systems_push
    isCurveFamily_lowerCurve.continuous isCurveFamily_upperCurve.continuous
    diagram.isCurveFamily_lower diagram.isCurveFamily_upper diagram.crosses hl hu isOpen_univ
    (fun p => decomposed.isLocalDiffeomorph p.1) (fun _ => subset_univ _) (fun _ => subset_univ _)
    (hinj.mono hA) (hinj.mono hB) ha hb (𝒥' := T'.paths) (𝒥 := T.paths) (fun _ => isTamedPath)
    (fun _ => SurfaceFloerData.isTamedPath) (complexStructurePath_mem_paths T')
    (complexStructurePath_mem_paths T)
  obtain ⟨χ, hχ, hmul, hone⟩ := InducedSystem.exists_character o₀ or
  obtain ⟨or', hor'⟩ := InducedSystem.exists_ratio (d' := 1) (d := 1) rfl
    ⟨proj, decomposed.isLocalDiffeomorph.isLocalHomeomorph.continuous⟩
    (fun k => mapsTo_iff_image_subset.2 (ha k).subset)
    (fun k => mapsTo_iff_image_subset.2 (hb k).subset) o'₀ hmul hone
  -- two systems that agree along the section
  have hs : ∀ {c : Fin 1 → Circle → Equator} {c' : Fin 1 → Circle → Surface},
      (∀ k t, ∃ w : left, c k t = w ∧ c' k t = Sum.inl w) →
      (∀ k, range (c k) ⊆ (left : Set Equator)) ∧ ∀ k, section₁ '' range (c k) = range (c' k) :=
    fun h => ⟨fun k => range_subset_iff.2 fun t => by
      obtain ⟨w, hw, -⟩ := h k t
      exact hw ▸ w.2, fun k => by
        rw [← range_comp]
        refine congrArg range (funext fun t => ?_)
        obtain ⟨w, hw, hw'⟩ := h k t
        rw [comp_apply, hw, hw', section₁_apply]⟩
  have hsa := hs (c := diagram.lower) (c' := lowerCurve) fun k t => ⟨⟨_, _⟩, rfl, rfl⟩
  have hsb := hs (c := diagram.upper) (c' := upperCurve) fun k t => ⟨⟨_, _⟩, rfl, rfl⟩
  have hsinj : InjOn section₁ (left : Set Equator) := fun v hv w hw h => by
    have h' : section₁ (⟨v, hv⟩ : left) = section₁ (⟨w, hw⟩ : left) := h
    rw [section₁_apply, section₁_apply] at h'
    exact congrArg Subtype.val (Sum.inl_injective h')
  obtain ⟨p₀, p'₀, hpull⟩ := FarFloer.Sutured.exists_systems_push
    diagram.isCurveFamily_lower.continuous diagram.isCurveFamily_upper.continuous
    isCurveFamily_lowerCurve isCurveFamily_upperCurve crosses_curves contMDiff_lowerCurve
    contMDiff_upperCurve left.isOpen isLocalDiffeomorphOn_section₁ hsa.1 hsb.1
    (hsinj.mono (iUnion_subset hsa.1)) (hsinj.mono (iUnion_subset hsb.1)) hsa.2 hsb.2
    (𝒥' := T.paths) (𝒥 := T'.paths) (fun _ => SurfaceFloerData.isTamedPath) (fun _ => isTamedPath)
    (complexStructurePath_mem_paths T) (complexStructurePath_mem_paths T')
  refine ⟨or', fun x y x' y' φ φ' u hum u' hum' huu' => ?_⟩
  obtain ⟨-, huW, rfl, -⟩ := id hum
  obtain ⟨-, huW', rfl, -⟩ := id hum'
  have hleft := mem_range_inl_of_mem_points huW'
  have hx : points x.1 = (points x'.1).map proj := by
    rw [← huW.1 ⟨-Complex.I, by simp⟩ rfl, ← huW'.1 ⟨-Complex.I, by simp⟩ rfl, huu']
  have hy : points y.1 = (points y'.1).map proj := by
    rw [← huW.2.1 ⟨Complex.I, by simp⟩ rfl, ← huW'.2.1 ⟨Complex.I, by simp⟩ rfl, huu']
  obtain ⟨K, hK, hKu⟩ := exists_compact_points u'
  have hK' : IsCompact (K ∩ range Sum.inl) := hK.inter_right isClosed_range_inl
  have fwd : ∀ ε, or'.HasDiskSign (x := x') (y := y') (complexStructurePath (d := 1) _)
      (Quot.mk _ ⟨u', huW'⟩) {v | IsTranslate u' v} ε →
        or.HasDiskSign (x := x) (y := y) (complexStructurePath (d := 1) _) (Quot.mk _ ⟨u, huW⟩)
          {v | IsTranslate u v} ε := fun ε hε => by
    obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℤˣ,
        Orientation.HasSignRatio (x := x') (y := y') o'₀ or' (Quot.mk _ ⟨u', huW'⟩) σ ∧
        Orientation.HasSignRatio (x := x) (y := y) o₀ or (Quot.mk _ ⟨u, huW⟩) σ :=
      ⟨_, hor' x' y' x y hx hy u' huW' u huW huu', hχ _⟩
    have hε₀ :=
      InducedSystem.hasDiskSign_of_hasSignRatio (InducedSystem.hasSignRatio_symm hσ) hε
    have h := InducedSystem.hasDiskSign_of_hasSignRatio hσ' (hpush x' y' x y hx hy _ _ u' _ hK'
      (subset_univ _) (hinj.mono inter_subset_right) (fun z p hp => ⟨hKu z p hp, hleft z p hp⟩) u
      huu' hum _ hε₀)
    rwa [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul] at h
  refine fun ε => ⟨fwd ε, fun hε => ?_⟩
  have hsec : ∀ {s : Multiset Equator} {t : Multiset Surface}, (∀ p ∈ t, p ∈ range Sum.inl) →
      s = t.map proj → t = s.map section₁ := fun ht hs => by
    rw [hs, Multiset.map_map]
    refine (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun p hp => ?_)
    obtain ⟨w, rfl⟩ := ht p hp
    exact (section₁_apply w).symm
  have hx' := hsec (huW'.1 ⟨-Complex.I, by simp⟩ rfl ▸ hleft _) hx
  have hy' := hsec (huW'.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hleft _) hy
  have hKl : proj '' (K ∩ range Sum.inl) ⊆ (left : Set Equator) := by
    rintro _ ⟨_, ⟨-, w, rfl⟩, rfl⟩
    exact w.2
  obtain ⟨δ, hδ⟩ := exists_hasDiskSign_of hε p₀
  obtain ⟨ε', hε'⟩ := exists_hasDiskSign_of (hpull x y x' y' hx' hy' _ _ u _
    (hK'.image decomposed.isLocalDiffeomorph.isLocalHomeomorph.continuous) hKl (hsinj.mono hKl)
    (fun z p hp => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 ((congrArg (p ∈ ·) (huu' z)).mp hp)
      exact mem_image_of_mem _ ⟨hKu z q hq, hleft z q hq⟩)
    u' (fun z => hsec (hleft z) (huu' z)) hum' δ hδ) or'
  rwa [Orientation.hasDiskSign_unique or hε (fwd ε' hε')]

/-! ### Rigid disks -/

/-- The left component as a piece of the surface. -/
def piece : OpenPartialHomeomorph Equator Surface where
  toFun := section₁
  invFun := proj
  source := left
  target := range Sum.inl
  map_source' w hw := ⟨⟨w, hw⟩, (section₁_apply ⟨w, hw⟩).symm⟩
  map_target' := by
    rintro _ ⟨w, rfl⟩
    exact w.2
  left_inv' w hw := congrArg proj (section₁_apply ⟨w, hw⟩)
  right_inv' := by
    rintro _ ⟨w, rfl⟩
    exact section₁_apply w
  open_source := left.isOpen
  open_target := isOpen_range_inl
  continuousOn_toFun := isLocalDiffeomorphOn_section₁.contMDiffOn.continuousOn
  continuousOn_invFun := decomposed.isLocalDiffeomorph.isLocalHomeomorph.continuous.continuousOn

/-- The two disks of the round diagram lie left of the strip. -/
theorem mem_left_of_mem_points {s : Bool} {z : closedBall (0 : ℂ) 1} {p : Equator}
    (hp : p ∈ points (disk s z)) : p ∈ left := by
  have h := diskExtension_disk s z.2
  rw [diskExtension, dif_pos z.2] at h
  obtain ⟨k, rfl⟩ := mem_points_mk.1 ((congrArg (p ∈ points ·) h).mp hp)
  obtain ⟨h1, h2⟩ := disk_bounds s z.2
  show (chart s (bigonMap z) : ℂ).re < 5
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at h1 h2
  cases s
  · have hs : (RoundBigons.side false).re = 1 := by simp [RoundBigons.side]
    rw [hs, one_mul] at h1
    nlinarith [mul_self_nonneg (chart false (bigonMap z) : ℂ).im]
  · have hs : (RoundBigons.side true).re = -1 := by simp [RoundBigons.side]
    rw [hs] at h2
    nlinarith [mul_self_nonneg (chart true (bigonMap z) : ℂ).im]

/-- **The two disks lift** to rigid disks of the decomposed diagram. -/
theorem exists_lift (s : Bool) :
    ∃ (x' y' : ↥(torus (range ∘ lowerCurve) ∩ torus (range ∘ upperCurve)))
      (φ' : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) x'.1 y'.1),
      IsMaslovIndex (range ∘ lowerCurve) (range ∘ upperCurve) φ' 1 ∧
      ∃ u' ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) _) _ _ _ _ φ',
        ∀ z, points (disk s z) = (points (u' z)).map proj := by
  have he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω piece piece.source := isLocalDiffeomorphOn_section₁.contMDiffOn
  have hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω piece.symm piece.target :=
    decomposed.isLocalDiffeomorph.contMDiff.contMDiffOn
  have hl : ∀ k, MapsTo piece (lower k) (range (lowerCurve k)) := by
    rintro k _ ⟨t, rfl⟩
    exact ⟨t, (section₁_apply ⟨_, lower_mem_left k t⟩).symm⟩
  have hu : ∀ k, MapsTo piece (upper k) (range (upperCurve k)) := by
    rintro k _ ⟨t, rfl⟩
    exact ⟨t, (section₁_apply ⟨_, upper_mem_left k t⟩).symm⟩
  have hm : ∀ {c : Fin 1 → Set Equator} {c' : Fin 1 → Set Surface},
      (∀ k, MapsTo piece (c k) (c' k)) → MapsTo (Stab.mapPoints 1 piece) (torus c) (torus c') := by
    rintro c c' hc _ ⟨p, hp, rfl⟩
    exact ⟨piece ∘ p, fun k => hc k (hp k), (map_mk piece p).symm⟩
  obtain ⟨f, hf⟩ := exists_isDomain (diskClass s)
  obtain ⟨v, φ, hv, hvu, -⟩ := FarFloer.Sutured.exists_pushed_disc (a := range ∘ lowerCurve)
    (b := range ∘ upperCurve) (x := Stab.mapPoints 1 piece (start s))
    (y := Stab.mapPoints 1 piece (finish s)) he hes (fun k p hp _ => hl k hp)
    (fun k p hp _ => hu k hp) (points_map _ _) (points_map _ _) (disk_mem s)
    (fun z p => mem_left_of_mem_points) hf
  refine ⟨⟨_, hm hl (start s).2.1, hm hu (start s).2.2⟩,
    ⟨_, hm hl (finish s).2.1, hm hu (finish s).2.2⟩, φ, ?_, v, hv, fun z => ?_⟩
  · obtain ⟨-, hW, rfl, -⟩ := hv
    obtain ⟨-, hW', hc, -⟩ := disk_mem s
    exact (OneHandle.hasClassMaslovIndex_mapped_iff he hes (fun z p => mem_left_of_mem_points)
      (fun z => SymmetricProductSpace.ext ((hvu z).trans (points_map _ _).symm))
      diagram.isCurveFamily_lower diagram.isCurveFamily_upper diagram.crosses
      isCurveFamily_lowerCurve isCurveFamily_upperCurve crosses_curves
      (fun k => range_subset_iff.2 (lower_mem_left k))
      (fun k => range_subset_iff.2 (upper_mem_left k)) hl hu hW' hW 1).2
        (hc ▸ isMaslovIndex_diskClass s)
  · rw [hvu, Multiset.map_map]
    refine (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun p hp => ?_)
    exact (piece.left_inv (mem_left_of_mem_points hp)).symm

/-- The point `inner` lies in the strip. -/
theorem re_inner : (RoundDiagram.inner : ℂ).re ∈ Icc (1 / 2 : ℝ) 5 := by
  have hz := half_mem_source false
  have h1 := normSq_chart_sub hz
  have h2 := normSq_chart_add hz
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hN : Complex.normSq (RoundBigons.denom false (Complex.I / 2)) = 5 + √2 / 2 := by
    simp [RoundBigons.denom, RoundBigons.coeffP, RoundBigons.coeffQ, RoundBigons.side,
      Complex.normSq_apply]
    linear_combination (5 / 4 + 0 : ℝ) * hs
  have hside : (RoundBigons.side false).re = 1 := by simp [RoundBigons.side]
  have hre : 4 * (RoundDiagram.inner : ℂ).re = 14 * √2 / (5 + √2 / 2) := by
    rw [hN, hside, show (Complex.I / 2).im = 1 / 2 by simp] at h1
    rw [hN, hside, show Complex.normSq (Complex.I / 2) = 1 / 4 by norm_num] at h2
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero] at h1 h2
    change 4 * (chart false (Complex.I / 2) : ℂ).re = _
    linear_combination h2 - h1
  have h3 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h4 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
  have h5 : 2 ≤ 14 * √2 / (5 + √2 / 2) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have h6 : 14 * √2 / (5 + √2 / 2) ≤ 20 := (div_le_iff₀ (by positivity)).2 (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **A second system** of the round diagram: it gives the disks that miss the strip the signs that
they had, but not the disk that crosses the strip. -/
theorem exists_twisted_strip {T : SurfaceFloerData lower upper}
    (or : CoherentOrientation T.paths (torus lower) (torus upper)) :
    ∃ or' : CoherentOrientation T.paths (torus lower) (torus upper),
      (∀ (x y : ↥(torus lower ∩ torus upper))
        (φ : WhitneyClass (torus lower) (torus upper) x.1 y.1),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) complexPath _ _ _ _ φ,
          (∀ z, ∀ p ∈ points (u z), p ∉ part (Icc (1 / 2) 5)) → ∀ ε,
            or'.HasDiskSign (x := x) (y := y) complexPath φ {v | IsTranslate u v} ε ↔
              or.HasDiskSign (x := x) (y := y) complexPath φ {v | IsTranslate u v} ε) ∧
      ∃ ε, or.HasDiskSign (x := start false) (y := finish false) complexPath (diskClass false)
          {v | IsTranslate (disk false) v} ε ∧
        ¬ or'.HasDiskSign (x := start false) (y := finish false) complexPath (diskClass false)
          {v | IsTranslate (disk false) v} ε := by
  have : PreconnectedSpace Equator := Subtype.preconnectedSpace
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  -- a point of the strip off the curves and off the two disks
  have hre : (value 5 : ℂ).re = 5 := by
    simp [coe_value (show (5 : ℂ) ≠ 0 by norm_num)]
  have h5 : (value 5 : ℂ).re ∈ Icc (1 / 2 : ℝ) 5 := ⟨by linarith, hre.le⟩
  have hl : ∀ k, value 5 ∉ lower k := fun k hk => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact (re_lt_of_mem_lower hk).ne hre
  have hu : ∀ k, value 5 ∉ upper k := fun k hk => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact (re_lt_of_mem_upper hk).not_ge h5.1
  have hfar := (fun {s : Set Equator} (_ : RoundDiagram.inner ∈ s) (h : value 5 ∈ s) => h)
    inner_mem_offCurves (by
      first
        | exact fun k => ⟨hl k, hu k⟩
        | exact fun h => (mem_iUnion.1 h).elim fun k h => Or.elim h (hl k) (hu k)
        | exact fun h => Or.elim h (fun h => (mem_iUnion.1 h).elim hl)
            fun h => (mem_iUnion.1 h).elim hu
        | exact ⟨hl, hu⟩
        | exact ⟨fun h => (mem_iUnion.1 h).elim hl, fun h => (mem_iUnion.1 h).elim hu⟩
        | exact fun k h => Or.elim h (hl k) (hu k))
  have hpar : ∀ (x y : ↥(torus lower ∩ torus upper))
      (φ : WhitneyClass (torus lower) (torus upper) x.1 y.1),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) complexPath _ _ _ _ φ,
        (∀ z, value 5 ∉ points (u z)) → (∀ z, outer ∉ points (u z)) →
          FloerTheory.PointTwist.parity RoundDiagram.inner (value 5) φ =
            FloerTheory.PointTwist.parity RoundDiagram.inner outer φ := by
    intro x y φ u hum hv ho
    obtain ⟨-, hW, rfl, -⟩ := hum
    obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨u, hW⟩ :
      WhitneyClass (torus lower) (torus upper) x.1 y.1)
    have h0 : f (value 5) = 0 := ((hf _ hfar 0).1
      (Stab.hasClassMultiplicity_zero_of_notMem_points hW fun z hz => hv z hz)).symm
    have h1 : f outer = 0 := ((hf _ outer_mem_offCurves 0).1
      (Stab.hasClassMultiplicity_zero_of_notMem_points hW fun z hz => ho z hz)).symm
    rw [FloerTheory.PointTwist.parity_eq inner_mem_offCurves hfar hf,
      FloerTheory.PointTwist.parity_eq inner_mem_offCurves outer_mem_offCurves hf, h0, h1]
  have hout : ∀ z, outer ∉ points (disk false z) := fun z hp => by
    have h := diskExtension_disk false z.2
    rw [diskExtension, dif_pos z.2] at h
    obtain ⟨k, hk⟩ := mem_points_mk.1 ((congrArg (outer ∈ points ·) h).mp hp)
    have hk' : chart false (bigonMap z) = outer := hk
    obtain ⟨h1, -⟩ := disk_bounds false z.2
    have hs : (RoundBigons.side false).re = 1 := by simp [RoundBigons.side]
    rw [hs, one_mul, hk'] at h1
    norm_num [outer, coe_value, Complex.normSq_apply] at h1
  set or' := FloerTheory.PointTwist.twist diagram.isCurveFamily_lower diagram.isCurveFamily_upper
    diagram.transverse inner_mem_offCurves hfar or
  have key : ∀ {x y : ↥(torus lower ∩ torus upper)}
      {φ : WhitneyClass (torus lower) (torus upper) x.1 y.1}
      {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1)} {ε : ℤ},
      or.HasDiskSign (x := x) (y := y) complexPath φ O ε →
        or'.HasDiskSign (x := x) (y := y) complexPath φ O
          (FloerTheory.PointTwist.parity RoundDiagram.inner (value 5) φ * ε) := fun h =>
    FloerTheory.PointTwist.hasDiskSign_twist diagram.isCurveFamily_lower diagram.isCurveFamily_upper
      diagram.transverse inner_mem_offCurves hfar h
  refine ⟨or', fun x y φ u hu hus => ?_, ?_⟩
  · have hφ : FloerTheory.PointTwist.parity RoundDiagram.inner (value 5) φ = 1 := by
      obtain ⟨-, hW, rfl, -⟩ := hu
      obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨u, hW⟩ :
        WhitneyClass (torus lower) (torus upper) x.1 y.1)
      have h0 : f RoundDiagram.inner = 0 := ((hf _ inner_mem_offCurves 0).1
        (Stab.hasClassMultiplicity_zero_of_notMem_points hW fun z hz => hus z _ hz re_inner)).symm
      have h1 : f (value 5) = 0 := ((hf _ hfar 0).1
        (Stab.hasClassMultiplicity_zero_of_notMem_points hW fun z hz => hus z _ hz h5)).symm
      rw [FloerTheory.PointTwist.parity_eq inner_mem_offCurves hfar hf, h0, h1]
      simp
    have fwd : ∀ ε, or.HasDiskSign (x := x) (y := y) complexPath φ {v | IsTranslate u v} ε →
        or'.HasDiskSign (x := x) (y := y) complexPath φ {v | IsTranslate u v} ε := fun ε hε => by
      have h := key hε
      rwa [hφ, Units.val_one, one_mul] at h
    refine fun ε => ⟨fun hε => ?_, fwd ε⟩
    obtain ⟨δ, hδ⟩ := exists_hasDiskSign_of hε or
    rwa [Orientation.hasDiskSign_unique _ hε (fwd δ hδ)]
  · obtain ⟨ε, hε, hs⟩ := exists_hasDiskSign false (complexPath_mem_paths T) or
    refine ⟨ε, hs, fun hn => ?_⟩
    have := Orientation.hasDiskSign_unique _ hn (key hs)
    rw [hpar (start false) (finish false) (diskClass false) (disk false) (disk_mem false)
      (fun z hz => (show (value 5 : ℂ).re < 5 from mem_left_of_mem_points hz).ne hre) hout,
      parity_diskClass] at this
    rcases hε with rfl | rfl <;> norm_num at this

/-- **A system that is not induced**: some system of the decomposed diagram agrees with a given
system of the round diagram on the disks that miss the strip, but gives the rigid disk that crosses
it another sign than its image has. -/
theorem exists_not_induced {T : SurfaceFloerData lower upper}
    (T' : SurfaceFloerData (range ∘ lowerCurve) (range ∘ upperCurve))
    (or : CoherentOrientation T.paths (torus lower) (torus upper)) :
    ∃ or' : CoherentOrientation T'.paths (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)),
      (∀ (x y : ↥(torus lower ∩ torus upper))
        (x' y' : ↥(torus (range ∘ lowerCurve) ∩ torus (range ∘ upperCurve)))
        (φ : WhitneyClass (torus lower) (torus upper) x.1 y.1)
        (φ' : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) x'.1 y'.1),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) _) _ _ _ _ φ,
        ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) _) _ _ _ _ φ',
          (∀ z, ∀ p ∈ points (u z), p ∉ part (Icc (1 / 2) 5)) →
          (∀ z, points (u z) = (points (u' z)).map proj) → ∀ ε,
            or'.HasDiskSign (x := x') (y := y') (complexStructurePath (d := 1) _) φ'
                {v | IsTranslate u' v} ε ↔
              or.HasDiskSign (x := x) (y := y) (complexStructurePath (d := 1) _) φ
                {v | IsTranslate u v} ε) ∧
      ∃ (x y : ↥(torus lower ∩ torus upper))
        (x' y' : ↥(torus (range ∘ lowerCurve) ∩ torus (range ∘ upperCurve)))
        (φ : WhitneyClass (torus lower) (torus upper) x.1 y.1)
        (φ' : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) x'.1 y'.1),
        IsMaslovIndex (range ∘ lowerCurve) (range ∘ upperCurve) φ' 1 ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) _) _ _ _ _ φ,
        ∃ u' ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) _) _ _ _ _ φ',
          (∀ z, points (u z) = (points (u' z)).map proj) ∧ ∃ ε,
            ¬ (or'.HasDiskSign (x := x') (y := y') (complexStructurePath (d := 1) _) φ'
                {v | IsTranslate u' v} ε ↔
              or.HasDiskSign (x := x) (y := y) (complexStructurePath (d := 1) _) φ
                {v | IsTranslate u v} ε) := by
  obtain ⟨orₜ, hₜ, ε, hε, hn⟩ := exists_twisted_strip or
  obtain ⟨or', h⟩ := exists_induced T' orₜ
  obtain ⟨x', y', φ', hφ', u', hu', huu'⟩ := exists_lift false
  exact ⟨or', fun x y x' y' φ φ' u hu u' hu' hus huu' ε =>
      (h x y x' y' φ φ' u hu u' hu' huu' ε).trans (hₜ x y φ u hu hus ε),
    start false, finish false, x', y', diskClass false, φ', hφ', disk false, disk_mem false, u',
    hu', huu', ε, fun hi => hn ((h _ _ x' y' _ φ' _ (disk_mem false) u' hu' huu' ε).1 (hi.2 hε))⟩

end FurtherNotions.StripDiagram

end
