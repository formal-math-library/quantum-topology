/-
Bands of horizontal segments between marked vertical pieces, and their images under a stretch.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Marked
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Complex.Convex

/-!
# Bands

A band is a natural strip whose two sides are marked and whose interior is not.  A crossing is a
horizontal segment with marked ends off the short set and no marked interior point; it is a line
of a band.  Two crossings are linked when up to deck transformations and reversal they are lines
of one band.  The image of a band under a stretch meets the marked set in whole vertical lines,
none of which touches the short set, so it is cut into bands.

* `StandardForms.CurveGraph.IsBand`, `SameLine`, `Linked`.
* `StandardForms.CurveGraph.linked_trans`, `linked_of_segment`, `band_image_marked_iff`,
  `band_image_sub`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {f f' : ℂ → X} {g g' g'' : ℝ → X} {a b : ℝ} {J J' : Set ℝ}

/-- A natural strip with marked sides and unmarked interior. -/
def IsBand (D : FlatCover G X) (f : ℂ → X) (a : ℝ) (J : Set ℝ) : Prop :=
  0 < a ∧ IsOpen J ∧ IsPreconnected J ∧ IsNatural D.charts f (Icc 0 a ×ℂ J) ∧
    ∀ y ∈ J, f ⟨0, y⟩ ∈ marked D ∧ f ⟨a, y⟩ ∈ marked D ∧ ∀ x ∈ Ioo 0 a, f ⟨x, y⟩ ∉ marked D

/-- Two segments of length `a` are translates of each other, perhaps reversed. -/
def SameLine (G : Type*) {X : Type*} [Group G] [MulAction G X] (g g' : ℝ → X) (a : ℝ) : Prop :=
  ∃ γ : G, (∀ x ∈ Icc 0 a, g x = γ • g' x) ∨ ∀ x ∈ Icc 0 a, g x = γ • g' (a - x)

/-- Two segments of length `a` are lines of one band up to deck transformations and reversal. -/
def Linked (D : FlatCover G X) (g g' : ℝ → X) (a : ℝ) : Prop :=
  ∃ f J, IsBand D f a J ∧ (∃ y ∈ J, SameLine G (fun x => f ⟨x, y⟩) g a) ∧
    ∃ y ∈ J, SameLine G (fun x => f ⟨x, y⟩) g' a

omit [TopologicalSpace X] in
/-- A segment is the same line as itself. -/
theorem sameLine_refl (g : ℝ → X) (a : ℝ) : SameLine G g g a :=
  ⟨1, Or.inl fun _ _ => (one_smul _ _).symm⟩

omit [TopologicalSpace X] in
/-- Being the same line is symmetric. -/
theorem sameLine_symm (h : SameLine G g g' a) : SameLine G g' g a := by
  obtain ⟨γ, h | h⟩ := h
  · exact ⟨γ⁻¹, Or.inl fun x hx => by rw [h x hx, inv_smul_smul]⟩
  · refine ⟨γ⁻¹, Or.inr fun x hx => ?_⟩
    rw [h (a - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, sub_sub_cancel, inv_smul_smul]

omit [TopologicalSpace X] in
/-- Being the same line is transitive. -/
theorem sameLine_trans (h : SameLine G g g' a) (h' : SameLine G g' g'' a) :
    SameLine G g g'' a := by
  have hm : ∀ x ∈ Icc 0 a, a - x ∈ Icc 0 a := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨γ, h | h⟩ := h <;> obtain ⟨δ, h' | h'⟩ := h'
  · exact ⟨γ * δ, Or.inl fun x hx => by rw [h x hx, h' x hx, mul_smul]⟩
  · exact ⟨γ * δ, Or.inr fun x hx => by rw [h x hx, h' x hx, mul_smul]⟩
  · exact ⟨γ * δ, Or.inr fun x hx => by rw [h x hx, h' _ (hm x hx), mul_smul]⟩
  · exact ⟨γ * δ, Or.inl fun x hx => by rw [h x hx, h' _ (hm x hx), sub_sub_cancel, mul_smul]⟩

/-- A translate of a band is a band. -/
theorem isBand_smul (h : IsBand D f a J) (γ : G) : IsBand D (fun z => γ • f z) a J :=
  ⟨h.1, h.2.1, h.2.2.1, D.natural_smul h.2.2.2.1 γ, fun y hy => by
    simpa only [smul_mem_marked] using h.2.2.2.2 y hy⟩

/-- A band with shifted heights is a band. -/
theorem isBand_shift (h : IsBand D f a J) (b : ℝ) :
    IsBand D (fun z => f (z + ⟨0, b⟩)) a ((· + b) ⁻¹' J) := by
  obtain ⟨ha, hJ, hJc, hf, hm⟩ := h
  have hc := hJc.ordConnected
  refine ⟨ha, hJ.preimage (by fun_prop), Set.OrdConnected.isPreconnected ⟨fun x hx y hy z hz => ?_⟩,
    ?_, fun y hy => ?_⟩
  · exact hc.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · simpa using hf.comp_affine 1 (⟨0, b⟩ : ℂ) (U := Icc 0 a ×ℂ ((· + b) ⁻¹' J)) fun z hz =>
      ⟨by simpa using hz.1, by simpa using hz.2⟩
  · have e : ∀ x : ℝ, (⟨x, y⟩ : ℂ) + ⟨0, b⟩ = ⟨x, y + b⟩ := fun x => Complex.ext (by simp) (by simp)
    simpa only [e] using hm _ hy

/-- A band turned by a half turn is a band. -/
theorem isBand_flip (h : IsBand D f a J) :
    IsBand D (fun z => f (⟨a, 0⟩ - z)) a (-J) := by
  obtain ⟨ha, hJ, hJc, hf, hm⟩ := h
  have hc := hJc.ordConnected
  refine ⟨ha, hJ.neg, Set.OrdConnected.isPreconnected ⟨fun x hx y hy z hz => ?_⟩, ?_,
    fun y hy => ?_⟩
  · exact hc.out hy hx ⟨by linarith [hz.2], by linarith [hz.1]⟩
  · refine (hf.comp_affine (-1) (⟨a, 0⟩ : ℂ) (U := Icc 0 a ×ℂ (-J)) fun z hz => ?_).congr
      fun z _ => ?_
    · exact ⟨⟨by simpa using hz.1.2, by simpa using hz.1.1⟩, by simpa using hz.2⟩
    · simp [neg_add_eq_sub]
  · obtain ⟨h0, ha', hi⟩ := hm (-y) hy
    have e : ∀ x : ℝ, (⟨a, 0⟩ : ℂ) - ⟨x, y⟩ = ⟨a - x, -y⟩ := fun x =>
      Complex.ext (by simp) (by simp)
    simp only [e, sub_zero, sub_self]
    exact ⟨ha', h0, fun x hx => hi (a - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩

/-- The lines of a band are horizontal segments. -/
theorem band_line (hf : IsNatural D.charts f (Icc 0 a ×ℂ J)) {y : ℝ} (hy : y ∈ J) :
    D.IsHSeg (fun x => f ⟨x, y⟩) (Icc 0 a) := by
  refine (isHSeg_line hf ⟨0, y⟩ fun x hx => ⟨by simpa using hx, by simpa using hy⟩).congr
    fun x _ => ?_
  show f _ = f _
  congr 1
  exact Complex.ext (by simp) (by simp)

/-- The vertical lines of a natural strip are vertical segments. -/
theorem band_vline (hf : IsNatural D.charts f (Icc 0 a ×ℂ J)) {x : ℝ} (hx : x ∈ Icc 0 a) :
    D.IsVSeg (fun y => f ⟨x, y⟩) J := by
  refine (isVSeg_comp hf 1 (x : ℂ) fun y hy => ⟨by simpa using hx, by simpa using hy⟩).congr
    fun y _ => ?_
  show f _ = f _
  congr 1
  exact Complex.ext (by simp) (by simp)

variable [T2Space X]

/-- Natural maps of two strips with a common line glue. -/
theorem exists_rect_glue (hab : a < b) (hJ : IsOpen J) (hJ' : IsOpen J') (hJc : IsPreconnected J)
    (hJc' : IsPreconnected J') (hf : IsNatural D.charts f (Icc a b ×ℂ J))
    (hf' : IsNatural D.charts f' (Icc a b ×ℂ J')) {y : ℝ} (hy : y ∈ J) (hy' : y ∈ J')
    (he : ∀ x ∈ Icc a b, f ⟨x, y⟩ = f' ⟨x, y⟩) :
    ∃ F : ℂ → X, IsNatural D.charts F (Icc a b ×ℂ (J ∪ J')) ∧
      EqOn F f (Icc a b ×ℂ J) ∧ EqOn F f' (Icc a b ×ℂ J') := by
  classical
  have hS : IsPreconnected (Icc a b ×ℂ (J ∩ J')) :=
    (((convex_Icc a b).linear_preimage reLm).inter
      ((hJc.ordConnected.inter hJc'.ordConnected).convex.linear_preimage imLm)).isPreconnected
  have heq : EqOn f f' (Icc a b ×ℂ (J ∩ J')) := by
    refine eqOn_of_line (hf.mono fun z hz => ⟨hz.1, hz.2.1⟩) (hf'.mono fun z hz => ⟨hz.1, hz.2.2⟩)
      hS (z := ⟨a, y⟩) ⟨⟨le_rfl, hab.le⟩, hy, hy'⟩ ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with x hx
    have e : (⟨a, y⟩ : ℂ) + x = ⟨a + x, y⟩ := Complex.ext (by simp) (by simp)
    have hx' : a + x ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [e]
    exact ⟨⟨hx', hy, hy'⟩, he _ hx'⟩
  refine ⟨fun z => if z.im ∈ J then f z else f' z, IsNatural.of_nhdsWithin fun z hz => ?_,
    fun z hz => if_pos hz.2, fun z hz => ?_⟩
  · rcases hz.2 with h | h
    · exact ⟨Icc a b ×ℂ J, ⟨hz.1, h⟩,
        mem_nhdsWithin.2 ⟨im ⁻¹' J, hJ.preimage continuous_im, h, fun u hu => ⟨hu.2.1, hu.1⟩⟩,
        hf.congr fun u hu => (if_pos hu.2).symm⟩
    · refine ⟨Icc a b ×ℂ J', ⟨hz.1, h⟩,
        mem_nhdsWithin.2 ⟨im ⁻¹' J', hJ'.preimage continuous_im, h, fun u hu => ⟨hu.2.1, hu.1⟩⟩,
        hf'.congr fun u hu => ?_⟩
      show f' u = if u.im ∈ J then f u else f' u
      split_ifs with hu'
      · exact (heq ⟨hu.1, hu', hu.2⟩).symm
      · rfl
  · show (if z.im ∈ J then f z else f' z) = f' z
    split_ifs with hz'
    · exact heq ⟨hz.1, hz', hz.2⟩
    · rfl

/-- Bands with a common line at one height glue to a band. -/
theorem exists_band_glue (h : IsBand D f a J) (h' : IsBand D f' a J') {y y' : ℝ} (hy : y ∈ J)
    (hy' : y' ∈ J') (he : ∀ x ∈ Icc 0 a, f ⟨x, y⟩ = f' ⟨x, y'⟩) :
    ∃ F K, IsBand D F a K ∧
      (∀ y₁ ∈ J, ∃ y₂ ∈ K, ∀ x ∈ Icc 0 a, F ⟨x, y₂⟩ = f ⟨x, y₁⟩) ∧
      ∀ y₁ ∈ J', ∃ y₂ ∈ K, ∀ x ∈ Icc 0 a, F ⟨x, y₂⟩ = f' ⟨x, y₁⟩ := by
  have h₁ := isBand_shift h' (y' - y)
  have e : ∀ x w : ℝ, (⟨x, w⟩ : ℂ) + ⟨0, y' - y⟩ = ⟨x, w + (y' - y)⟩ := fun x w =>
    Complex.ext (by simp) (by simp)
  have hy₁ : y ∈ (· + (y' - y)) ⁻¹' J' := by simpa using hy'
  obtain ⟨F, hF, hFf, hFf'⟩ := exists_rect_glue h.1 h.2.1 h₁.2.1 h.2.2.1 h₁.2.2.1 h.2.2.2.1
    h₁.2.2.2.1 hy hy₁ fun x hx => by rw [e, add_sub_cancel]; exact he x hx
  have h0 := left_mem_Icc.2 h.1.le
  have ha := right_mem_Icc.2 h.1.le
  refine ⟨F, _, ⟨h.1, h.2.1.union h₁.2.1, h.2.2.1.union y hy hy₁ h₁.2.2.1, hF, ?_⟩,
    fun y₁ hy₁ => ⟨y₁, Or.inl hy₁, fun x hx => hFf ⟨hx, hy₁⟩⟩, fun y₁ hy₂ => ?_⟩
  · rintro w (hw | hw)
    · rw [hFf ⟨h0, hw⟩, hFf ⟨ha, hw⟩]
      refine ⟨(h.2.2.2.2 w hw).1, (h.2.2.2.2 w hw).2.1, fun x hx => ?_⟩
      rw [hFf ⟨Ioo_subset_Icc_self hx, hw⟩]
      exact (h.2.2.2.2 w hw).2.2 x hx
    · rw [hFf' ⟨h0, hw⟩, hFf' ⟨ha, hw⟩]
      refine ⟨(h₁.2.2.2.2 w hw).1, (h₁.2.2.2.2 w hw).2.1, fun x hx => ?_⟩
      rw [hFf' ⟨Ioo_subset_Icc_self hx, hw⟩]
      exact (h₁.2.2.2.2 w hw).2.2 x hx
  · have hm : y₁ - (y' - y) ∈ (· + (y' - y)) ⁻¹' J' := by simpa using hy₂
    refine ⟨_, Or.inr hm, fun x hx => ?_⟩
    rw [hFf' ⟨hx, hm⟩]
    show f' _ = _
    rw [e, sub_add_cancel]

omit [T2Space X] in
/-- A band can be moved to have a given line exactly. -/
theorem exists_band_align (h : IsBand D f a J) {y : ℝ} (hy : y ∈ J)
    (hl : SameLine G (fun x => f ⟨x, y⟩) g a) :
    ∃ F K, IsBand D F a K ∧ (∃ y' ∈ K, ∀ x ∈ Icc 0 a, F ⟨x, y'⟩ = g x) ∧
      ∀ y₁ ∈ J, ∃ y₂ ∈ K, SameLine G (fun x => F ⟨x, y₂⟩) (fun x => f ⟨x, y₁⟩) a := by
  obtain ⟨γ, h1 | h1⟩ := hl
  · exact ⟨_, J, isBand_smul h γ⁻¹, ⟨y, hy, fun x hx => by simp [h1 x hx]⟩,
      fun y₁ hy₁ => ⟨y₁, hy₁, γ⁻¹, Or.inl fun x _ => rfl⟩⟩
  · have e : ∀ x w : ℝ, (⟨a, 0⟩ : ℂ) - ⟨x, -w⟩ = ⟨a - x, w⟩ := fun x w =>
      Complex.ext (by simp) (by simp)
    refine ⟨_, -J, isBand_smul (isBand_flip h) γ⁻¹, ⟨-y, by simpa using hy, fun x hx => ?_⟩,
      fun y₁ hy₁ => ⟨-y₁, by simpa using hy₁, γ⁻¹, Or.inr fun x _ => by simp only [e]⟩⟩
    have := h1 (a - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [e, this, sub_sub_cancel, inv_smul_smul]

omit [T2Space X] in
/-- Linking is symmetric. -/
theorem linked_symm (h : Linked D g g' a) : Linked D g' g a :=
  let ⟨f, J, hf, hg, hg'⟩ := h
  ⟨f, J, hf, hg', hg⟩

/-- **Linking is transitive.** -/
theorem linked_trans (h : Linked D g g' a) (h' : Linked D g' g'' a) : Linked D g g'' a := by
  obtain ⟨f, J, hf, ⟨y, hy, hyg⟩, y', hy', hyg'⟩ := h
  obtain ⟨f₁, J₁, hf₁, ⟨z, hz, hzg'⟩, z', hz', hzg''⟩ := h'
  obtain ⟨F, K, hF, ⟨w, hw, hwe⟩, hFl⟩ := exists_band_align hf hy' hyg'
  obtain ⟨F₁, K₁, hF₁, ⟨w₁, hw₁, hwe₁⟩, hFl₁⟩ := exists_band_align hf₁ hz hzg'
  obtain ⟨H, L, hH, hHl, hHl₁⟩ := exists_band_glue hF hF₁ hw hw₁ fun x hx =>
    (hwe x hx).trans (hwe₁ x hx).symm
  refine ⟨H, L, hH, ?_, ?_⟩
  · obtain ⟨u, hu, hus⟩ := hFl y hy
    obtain ⟨u', hu', hue⟩ := hHl u hu
    exact ⟨u', hu', sameLine_trans ⟨1, Or.inl fun x hx => by simp [hue x hx]⟩
      (sameLine_trans hus hyg)⟩
  · obtain ⟨u, hu, hus⟩ := hFl₁ z' hz'
    obtain ⟨u', hu', hue⟩ := hHl₁ u hu
    exact ⟨u', hu', sameLine_trans ⟨1, Or.inl fun x hx => by simp [hue x hx]⟩
      (sameLine_trans hus hzg'')⟩

omit [T2Space X] in
/-- A band links any two of its lines. -/
theorem linked_band (h : IsBand D f a J) {y y' : ℝ} (hy : y ∈ J) (hy' : y' ∈ J) :
    Linked D (fun x => f ⟨x, y⟩) (fun x => f ⟨x, y'⟩) a :=
  ⟨f, J, h, ⟨y, hy, sameLine_refl _ _⟩, y', hy', sameLine_refl _ _⟩

omit [T2Space X] in
/-- Linking does not see translates and reversal. -/
theorem linked_sameLine (h : Linked D g g' a) (hs : SameLine G g' g'' a) : Linked D g g'' a :=
  let ⟨f, J, hf, hg, y, hy, hl⟩ := h
  ⟨f, J, hf, hg, y, hy, sameLine_trans hl hs⟩

/-- The sides of a band avoid the short set. -/
theorem band_side (hns : D.rotate.NoSaddle) (h : IsBand D f a J) {y : ℝ} (hy : y ∈ J) :
    f ⟨0, y⟩ ∉ shortSet D ∧ f ⟨a, y⟩ ∉ shortSet D := by
  suffices key : ∀ (f : ℂ → X) J, IsBand D f a J → ∀ y ∈ J, f ⟨0, y⟩ ∉ shortSet D by
    refine ⟨key f J h y hy, ?_⟩
    have := key _ _ (isBand_flip h) (-y) (by simpa using hy)
    rwa [show (⟨a, 0⟩ : ℂ) - ⟨0, -y⟩ = ⟨a, y⟩ from Complex.ext (by simp) (by simp)] at this
  intro f J h y hy hsh
  obtain ⟨v, hv, r, hr, e, hfirst⟩ := (h.2.2.2.2 y hy).1
  obtain ⟨σ, hσ⟩ := vprong_reparam hv (band_vline h.2.2.2.1 (left_mem_Icc.2 h.1.le)) h.2.2.1 hy hr
    e.symm
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 h.2.1 y hy
  set y' := y + ((σ : ℤ) : ℝ) * (δ / 2)
  have hy' : y' ∈ J := hball (by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simpa [y', Real.dist_eq, abs_of_pos hδ] using half_lt_self hδ)
  have hpar : ((σ : ℤ) : ℝ) * (y' - y) + r = r + δ / 2 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [y'] <;> ring
  have hm := (h.2.2.2.2 y' hy').1
  rw [(hσ y' hy').2, hpar, vprong_mem_marked hns hv (by linarith)] at hm
  exact hm r ⟨hr, by linarith⟩ (e ▸ hsh)

/-- A linked segment is a horizontal segment with marked ends off the short set and unmarked
interior. -/
theorem linked_spec (hns : D.rotate.NoSaddle) (h : Linked D g g' a) :
    0 < a ∧ D.IsHSeg g (Icc 0 a) ∧ g 0 ∈ marked D ∧ g a ∈ marked D ∧ g 0 ∉ shortSet D ∧
      g a ∉ shortSet D ∧ ∀ x ∈ Ioo 0 a, g x ∉ marked D := by
  obtain ⟨f, J, hf, ⟨y, hy, hl⟩, -⟩ := h
  obtain ⟨F, K, hF, ⟨w, hw, he⟩, -⟩ := exists_band_align hf hy hl
  obtain ⟨h1, h2, h3⟩ := hF.2.2.2.2 w hw
  have h0 := he 0 (left_mem_Icc.2 hF.1.le)
  have ha := he a (right_mem_Icc.2 hF.1.le)
  obtain ⟨s0, sa⟩ := band_side hns hF hw
  rw [h0] at h1 s0
  rw [ha] at h2 sa
  exact ⟨hF.1, (band_line hF.2.2.2.1 hw).congr he, h1, h2, s0, sa,
    fun x hx => he x (Ioo_subset_Icc_self hx) ▸ h3 x hx⟩

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty D.Special]
  {κ κ' : Type*} [Finite κ] [Finite κ'] {r : κ → ℝ → X} {w : κ' → ℝ → X}

/-- **A segment between marked points off the short set, with no marked point inside, is a line of
a band.** -/
theorem linked_of_segment (P : D.IsIrreducible) (hr : IsProngBasis D r)
    (hw : IsProngBasis D.rotate w) (ha : 0 < a) (hg : D.IsHSeg g (Icc 0 a))
    (h0 : g 0 ∈ marked D) (hga : g a ∈ marked D) (h0' : g 0 ∉ shortSet D)
    (hga' : g a ∉ shortSet D) (hi : ∀ x ∈ Ioo 0 a, g x ∉ marked D) : Linked D g g a := by
  obtain ⟨δ, hδ, F, hF, hFg⟩ := hg.exists_strip ha.le
  set U := {z : ℂ | z.re ∈ Ioo (-δ) (a + δ) ∧ |z.im| < δ}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_re).inter
    (isOpen_lt continuous_im.abs continuous_const)
  have hF' : IsNatural D.charts F U := by simpa [U] using hF
  have hzU : ∀ x ∈ Icc 0 a, (⟨x, 0⟩ : ℂ) ∈ U := fun x hx =>
    ⟨⟨show -δ < x by linarith [hx.1], show x < a + δ by linarith [hx.2]⟩, by simpa using hδ⟩
  have e0 : ∀ x : ℝ, (⟨x, 0⟩ : ℂ) = (x : ℂ) := fun x => rfl
  have hloc : ∀ x ∈ Icc 0 a, ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), x),
      F ⟨p.2, p.1⟩ ∈ marked D → p.2 = 0 ∨ p.2 = a ∨ p.2 < 0 ∨ a < p.2 := fun x hx => by
    have hlim : Tendsto (fun p : ℝ × ℝ => (⟨p.2, p.1⟩ : ℂ)) (𝓝 (0, x)) (𝓝 ⟨x, 0⟩) :=
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_snd.prodMk continuous_fst)).tendsto (0, x)
    filter_upwards [hlim.eventually (eventually_marked_vertical P hw hU hF' (hzU x hx))]
      with p hp hm
    obtain ⟨e1, e2⟩ := hp hm
    rw [e0, hFg x hx] at e2
    rw [e1]
    rcases hx.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases hx.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact absurd e2 (hi x ⟨h, h'⟩)
  have hside : ∀ x, x ∈ Icc 0 a → g x ∈ marked D → g x ∉ shortSet D →
      ∀ᶠ y : ℝ in 𝓝 0, F ⟨x, y⟩ ∈ marked D := fun x hx hm hs => by
    have := eventually_marked_vert P hr hU hF' (hzU x hx) (by rwa [e0, hFg x hx])
      (by rwa [e0, hFg x hx])
    filter_upwards [this] with y hy
    convert hy.1 using 2
    exact Complex.ext (by simp) (by simp)
  obtain ⟨η, hη, hball⟩ :=
    Metric.eventually_nhds_iff.1 (((hside 0 (left_mem_Icc.2 ha.le) h0 h0').and
    (hside a (right_mem_Icc.2 ha.le) hga hga')).and
      ((isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun (y x : ℝ) => F ⟨x, y⟩ ∈ marked D → x = 0 ∨ x = a ∨ x < 0 ∨ a < x) hloc).and
        (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)))
  have h0J : (0 : ℝ) ∈ Metric.ball (0 : ℝ) η := Metric.mem_ball_self hη
  refine ⟨F, Metric.ball 0 η, ⟨ha, Metric.isOpen_ball, (convex_ball _ _).isPreconnected,
    hF'.mono fun z hz => ?_, fun y hy => ?_⟩, ?_, ?_⟩
  · exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      abs_lt.2 ⟨(hball hz.2).2.2.1, (hball hz.2).2.2.2⟩⟩
  · refine ⟨(hball hy).1.1, (hball hy).1.2, fun x hx hm => ?_⟩
    rcases (hball hy).2.1 x (Ioo_subset_Icc_self hx) hm with h | h | h | h <;>
      linarith [hx.1, hx.2]
  all_goals exact ⟨0, h0J, 1, Or.inl fun x hx => by simp [e0, hFg x hx]⟩

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty D.Special] [T2Space X] in
/-- The image of a natural strip under a stretch map is a natural strip. -/
theorem isNatural_stretch_rect {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} (hc : 0 < c)
    (hΦ : D.IsStretch Φ θ c) (hf : IsNatural D.charts f (Icc b a ×ℂ J)) :
    IsNatural D.charts (fun z => Φ (f ⟨z.re / c, z.im * c⟩))
      (Icc (c * b) (c * a) ×ℂ ((· * c) ⁻¹' J)) :=
  (hΦ.2 f _ hf).mono fun z hz => ⟨⟨z.re / c, z.im * c⟩,
    ⟨⟨(le_div_iff₀ hc).2 (by linarith [hz.1.1]), (div_le_iff₀ hc).2 (by linarith [hz.1.2])⟩, hz.2⟩,
    Complex.ext (by simp [mul_div_cancel₀ _ hc.ne']) (by simp [hc.ne'])⟩

variable {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ}

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty D.Special] in
/-- A marked point of the image of a band is not short. -/
theorem band_image_not_short (hns : D.rotate.NoSaddle) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (h : IsBand D f a J) {x y : ℝ}
    (hx : x ∈ Icc 0 (c * a)) (hy : y * c ∈ J) :
    Φ (f ⟨x / c, y * c⟩) ∉ shortSet D := by
  rintro ⟨k, hk, t, ht, e⟩
  have hc0 : 0 < c := one_pos.trans hc
  have hk' := isHProng_stretch (inv_pos.2 hc0) hΦ' (by simpa using hΦ) hk
  have hx' : x / c ∈ Icc 0 a := ⟨div_nonneg hx.1 hc0.le, (div_le_iff₀ hc0).2 (by linarith [hx.2])⟩
  have e' : (fun u => f ⟨u, y * c⟩) (x / c) = (fun u => Φ.symm (k (u / c⁻¹))) (t / c) := by
    simp [hc0.ne', e]
  obtain ⟨σ, hσ⟩ := hprong_reparam hk' (band_line h.2.2.2.1 hy) isPreconnected_Icc hx'
    (div_pos ht.1 hc0) e'
  have htc : t / c ≤ 1 := (div_le_one hc0).2 (ht.2.trans hc.le)
  obtain ⟨hs0, hsa⟩ := band_side hns h hy
  rcases Int.units_eq_one_or σ with rfl | rfl
  · obtain ⟨h1, h2⟩ := hσ 0 (left_mem_Icc.2 h.1.le)
    exact hs0 ⟨_, hk', _, ⟨h1, by simp; linarith [hx'.1]⟩, h2.symm⟩
  · obtain ⟨h1, h2⟩ := hσ a (right_mem_Icc.2 h.1.le)
    exact hsa ⟨_, hk', _, ⟨h1, by simp; linarith [hx'.2]⟩, h2.symm⟩

/-- **The marked points of the image of a band fill whole vertical lines.** -/
theorem band_image_marked_iff (P : D.IsIrreducible) (hr : IsProngBasis D r)
    (hw : IsProngBasis D.rotate w) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (h : IsBand D f a J) {x y y' : ℝ}
    (hx : x ∈ Icc 0 (c * a)) (hy : y * c ∈ J) (hy' : y' * c ∈ J) :
    Φ (f ⟨x / c, y * c⟩) ∈ marked D ↔ Φ (f ⟨x / c, y' * c⟩) ∈ marked D := by
  have hc0 : 0 < c := one_pos.trans hc
  set F : ℂ → X := fun z => Φ (f ⟨z.re / c, z.im * c⟩)
  set K := (· * c) ⁻¹' J with hKdef
  have hF : IsNatural D.charts F (Icc 0 (c * a) ×ℂ K) := by
    simpa using isNatural_stretch_rect hc0 hΦ h.2.2.2.1
  have hKc : IsPreconnected K := Set.OrdConnected.isPreconnected ⟨fun p hp q hq u hu =>
    h.2.2.1.ordConnected.out hp hq ⟨mul_le_mul_of_nonneg_right hu.1 hc0.le,
      mul_le_mul_of_nonneg_right hu.2 hc0.le⟩⟩
  refine hKc.induction₂ (fun u u' => F ⟨x, u⟩ ∈ marked D ↔ F ⟨x, u'⟩ ∈ marked D) (fun u hu => ?_)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) hy hy'
  obtain ⟨H, ρ, hρ, hH, heq⟩ := D.exists_natural_nhds hF (z := ⟨x, u⟩) ⟨hx, hu⟩
  have hz : (⟨x, u⟩ : ℂ) ∈ Metric.ball (⟨x, u⟩ : ℂ) ρ := Metric.mem_ball_self hρ
  have hHF : H ⟨x, u⟩ = F ⟨x, u⟩ := heq _ ⟨⟨hx, hu⟩, hz⟩
  have hlim : Tendsto (fun u' : ℝ => (⟨x, u'⟩ : ℂ)) (𝓝[K] u) (𝓝 ⟨x, u⟩) :=
    ((Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)).tendsto u).mono_left nhdsWithin_le_nhds
  have hEq : ∀ᶠ u' in 𝓝[K] u, H ⟨x, u'⟩ = F ⟨x, u'⟩ := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ hρ), self_mem_nhdsWithin] with u' h1 h2
    exact heq _ ⟨⟨hx, h2⟩, h1⟩
  by_cases hm : F ⟨x, u⟩ ∈ marked D
  · have hline := eventually_marked_vert P hr Metric.isOpen_ball hH hz (hHF.symm ▸ hm)
      (hHF.symm ▸ band_image_not_short P.noSaddle_rotate hc hΦ hΦ' h hx hu)
    have hlim' : Tendsto (fun u' : ℝ => u' - u) (𝓝[K] u) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) u 0 (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim'.eventually hline, hEq] with u' h1 h2
    have e : (⟨x, u⟩ : ℂ) + ((u' - u : ℝ) : ℂ) * I = ⟨x, u'⟩ :=
      Complex.ext (by simp) (by simp)
    rw [e, h2] at h1
    exact iff_of_true hm h1.1
  · filter_upwards [hlim.eventually (eventually_marked_vertical P hw Metric.isOpen_ball hH hz),
      hEq] with u' h1 h2
    exact iff_of_false hm fun hm' => hm (hHF ▸ (h1 (h2.symm ▸ hm')).2)

/-- **The image of a band between two consecutive marked lines is a band.** -/
theorem band_image_sub (P : D.IsIrreducible) (hr : IsProngBasis D r)
    (hw : IsProngBasis D.rotate w) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (h : IsBand D f a J) {u₁ u₂ y : ℝ}
    (h1 : 0 ≤ u₁) (h12 : u₁ < u₂) (h2 : u₂ ≤ c * a) (hy : y * c ∈ J)
    (hm₁ : Φ (f ⟨u₁ / c, y * c⟩) ∈ marked D) (hm₂ : Φ (f ⟨u₂ / c, y * c⟩) ∈ marked D)
    (hi : ∀ x ∈ Ioo u₁ u₂, Φ (f ⟨x / c, y * c⟩) ∉ marked D) :
    IsBand D (fun z => Φ (f ⟨(z.re + u₁) / c, z.im * c⟩)) (u₂ - u₁) ((· * c) ⁻¹' J) := by
  have hc0 : 0 < c := one_pos.trans hc
  refine ⟨sub_pos.2 h12, h.2.1.preimage (by fun_prop), Set.OrdConnected.isPreconnected
    ⟨fun p hp q hq u hu => h.2.2.1.ordConnected.out hp hq ⟨mul_le_mul_of_nonneg_right hu.1 hc0.le,
      mul_le_mul_of_nonneg_right hu.2 hc0.le⟩⟩, ?_, fun y' hy' => ?_⟩
  · refine ((isNatural_stretch_rect hc0 hΦ h.2.2.2.1).comp_affine 1 (u₁ : ℂ)
      (U := Icc 0 (u₂ - u₁) ×ℂ ((· * c) ⁻¹' J)) fun z hz => ?_).congr fun z _ => by simp
    exact ⟨⟨by simp; linarith [hz.1.1], by simp; linarith [hz.1.2]⟩, by simpa using hz.2⟩
  have hiff : ∀ x ∈ Icc u₁ u₂,
      (Φ (f ⟨x / c, y * c⟩) ∈ marked D ↔ Φ (f ⟨x / c, y' * c⟩) ∈ marked D) := fun x hx =>
    band_image_marked_iff P hr hw hc hΦ hΦ' h ⟨h1.trans hx.1, hx.2.trans h2⟩ hy hy'
  simp only [zero_add, sub_add_cancel]
  refine ⟨(hiff _ ⟨le_rfl, h12.le⟩).1 hm₁, (hiff _ ⟨h12.le, le_rfl⟩).1 hm₂, fun x hx hm => ?_⟩
  have hx' : x + u₁ ∈ Ioo u₁ u₂ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact hi _ hx' ((hiff _ (Ioo_subset_Icc_self hx')).2 hm)

end StandardForms.CurveGraph
