import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Crossing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerLines

/-!
# Slabs of the window and pushing along the band

The slab of a set of reals is the part of the window over it. A set in a region that the lines of
the band keep, closed upwards along them, above `-margin / 4` and holding all points of the region
from `margin / 4` on, has the Euler characteristic of these points.

## Main definitions

* `Canon.Sutured.CutCollar.slab`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- The part of the window whose scaled imaginary part is in `J`. -/
def slab (J : Set ℝ) : Set P.edge := {x | 0 < (φ x.1).re ∧ (φ x.1).im / C.width ∈ J}

/-- A window point is in the slab when its parameter is. -/
theorem window_mem_slab_iff {J : Set ℝ} {l : P.rim φ} {s : Ioo (-1 : ℝ) 1} :
    C.window (l, s) ∈ C.slab J ↔ s.1 ∈ J := by
  simp only [slab, mem_ofPred_eq, C.re_window_pos l s, C.im_window, true_and,
    mul_div_cancel_left₀ _ C.width_pos.ne']

/-- A slab of a set within the unit interval lies in the window. -/
theorem exists_eq_window_of_mem_slab {J : Set ℝ} (hJ : J ⊆ Ioo (-1) 1) {x : P.edge}
    (hx : x ∈ C.slab J) : ∃ l s, C.window (l, s) = x ∧ s.1 ∈ J := by
  have h := hJ hx.2
  obtain ⟨⟨l, s⟩, rfl⟩ := C.mem_range_window x (by
    rw [← abs_of_pos C.width_pos, ← div_lt_one (abs_pos.2 C.width_pos.ne'), ← abs_div]
    exact abs_lt.2 ⟨h.1, h.2⟩) hx.1
  exact ⟨l, s, rfl, C.window_mem_slab_iff.1 hx⟩

/-- The slab of a set within the unit interval, as an image. -/
theorem slab_eq_image {J : Set ℝ} (hJ : J ⊆ Ioo (-1) 1) :
    C.slab J = C.window '' univ ×ˢ (Subtype.val ⁻¹' J) := by
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨l, s, rfl, hs⟩ := C.exists_eq_window_of_mem_slab hJ hx
    exact ⟨(l, s), ⟨mem_univ _, hs⟩, rfl⟩
  · rintro ⟨⟨l, s⟩, hs, rfl⟩
    exact C.window_mem_slab_iff.2 hs.2

/-- The rim is compact. -/
theorem compactSpace_rim [T2Space N] (hφ : P.IsSheet φ) : CompactSpace (P.rim φ) :=
  isCompact_iff_compactSpace.1 <| P.isCompact_edge.of_isClosed_subset
    ((isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const)) fun _ h => h.1

/-- The slab of an open set is open. -/
theorem isOpen_slab (hφ : P.IsSheet φ) {J : Set ℝ} (hJ : IsOpen J) : IsOpen (C.slab J) := by
  have hc : Continuous fun x : P.edge => φ x.1 :=
    hφ.contMDiff.continuous.comp continuous_subtype_val
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp hc)).inter
    (hJ.preimage ((Complex.continuous_im.comp hc).div_const _))

/-- The slab of a closed interval inside the unit interval is closed. -/
theorem isClosed_slab [T2Space N] (hφ : P.IsSheet φ) {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    IsClosed (C.slab (Icc a b)) := by
  have := compactSpace_rim hφ
  have hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1 := Icc_subset_Ioo ha hb
  rw [C.slab_eq_image hsub]
  refine ((isCompact_univ.prod ?_).image C.isOpenEmbedding_window.continuous).isClosed
  refine Subtype.isCompact_iff.2 ?_
  rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  exact isCompact_Icc

/-- Along a line of the band that meets the window the sheet map is constant. -/
theorem apply_band_eq {a : P.sutures} {s s' : Ioo (-1 : ℝ) 1} (h : C.band (a, s) ∈ range C.window) :
    φ (C.band (a, s')).1 = φ (C.band (a, s)).1 := by
  have e := C.apply_band a s (Or.inr h)
  obtain ⟨h1, h2⟩ := (C.mem_range_window_iff _).1 h
  rw [C.apply_band a s' (Or.inl (by rw [← e]; exact ⟨h1, h2⟩)), e]

/-- The lines of the band keep each slab in the window. -/
theorem band_mem_slab {J : Set ℝ} (hJ : J ⊆ Ioo (-1) 1) {a : P.sutures} {s : Ioo (-1 : ℝ) 1}
    (s' : Ioo (-1 : ℝ) 1) (h : C.band (a, s) ∈ C.slab J) : C.band (a, s') ∈ C.slab J := by
  obtain ⟨l, r, e, hr⟩ := C.exists_eq_window_of_mem_slab hJ h
  have := C.apply_band_eq (s' := s') ⟨_, e⟩
  exact ⟨this ▸ h.1, this ▸ h.2⟩

/-- A set of a region closed upwards along the band has the Euler
characteristic of the points of the region with suture function at least a quarter of the
margin. -/
theorem hasEulerChar_iff_of_band [T2Space N] {Y Z : Set P.edge} (hYZ : Y ⊆ Z)
    (hlow : ∀ x ∈ Y, -(C.margin / 4) ≤ P.sign x.1)
    (hhigh : ∀ x ∈ Z, C.margin / 4 ≤ P.sign x.1 → x ∈ Y)
    (hup : ∀ a (s s' : Ioo (-1 : ℝ) 1), C.band (a, s) ∈ Y → s.1 ≤ s'.1 →
      C.band (a, s') ∈ Y) {χ : ℤ} :
    HasEulerChar ↥Y χ ↔ HasEulerChar ↥(Z ∩ {x | C.margin / 4 ≤ P.sign x.1}) χ := by
  have : CompactSpace P.sutures := isCompact_iff_compactSpace.1 P.isCompact_sutures
  have hm := C.margin_pos
  rw [← hasEulerChar_push_iff C.isOpenEmbedding_band (X := Y) ⟨1 / 4, by norm_num⟩
    ⟨-(1 / 2), by norm_num⟩
    (fun p hp _ => by
      show -(1 / 2) ≤ p.2.1
      have := hlow _ hp
      rw [show p = (p.1, p.2) from rfl, C.sign_band] at this
      nlinarith)
    (fun a s s' hs _ hss _ => hup a s s' hs hss),
    show Y \ C.band '' {p | p.2 < (⟨1 / 4, by norm_num⟩ : Ioo (-1 : ℝ) 1)} =
      Z ∩ {x | C.margin / 4 ≤ P.sign x.1} from Set.ext fun x => ⟨fun hx => ⟨hYZ hx.1, ?_⟩,
        fun hx => ⟨hhigh x hx.1 hx.2, ?_⟩⟩]
  · show C.margin / 4 ≤ P.sign x.1
    by_contra hlt
    obtain ⟨⟨a, s⟩, rfl⟩ := C.mem_range_band x (abs_lt.2
      ⟨by linarith [hlow x hx.1], by linarith⟩)
    refine hx.2 ⟨(a, s), ?_, rfl⟩
    show s.1 < 1 / 4
    rw [C.sign_band] at hlt
    nlinarith
  · rintro ⟨⟨a, s⟩, hs, rfl⟩
    have h2 : C.margin / 4 ≤ P.sign (C.band (a, s)).1 := hx.2
    have hs' : s.1 < 1 / 4 := hs
    rw [C.sign_band] at h2
    nlinarith

/-- The part of `R₊` in such a region. -/
theorem hasEulerChar_rPlus_inter_iff [T2Space N] {Z : Set P.edge}
    (hZ : ∀ a s s', C.band (a, s) ∈ Z → C.band (a, s') ∈ Z) {χ : ℤ} :
    HasEulerChar ↥(Z ∩ {x | 0 ≤ P.sign x.1}) χ ↔
      HasEulerChar ↥(Z ∩ {x | C.margin / 4 ≤ P.sign x.1}) χ :=
  C.hasEulerChar_iff_of_band inter_subset_left
    (fun x hx => le_trans (by linarith [C.margin_pos]) hx.2)
    (fun x hx h => ⟨hx, le_trans (by linarith [C.margin_pos]) h⟩)
    fun a s s' h (hss : s.1 ≤ s'.1) => ⟨hZ a s s' h.1, by
      have h2 : 0 ≤ P.sign (C.band (a, s)).1 := h.2
      show 0 ≤ P.sign (C.band (a, s')).1
      rw [C.sign_band] at h2 ⊢
      nlinarith [C.margin_pos]⟩

/-- The upper part of a slab of an interval is a product. -/
theorem hasEulerChar_slab_inter {J : Set ℝ} (hJ : J ⊆ Ioo (-1) 1) (hJo : OrdConnected J)
    (hne : J.Nonempty) {χ : ℤ}
    (hL : HasEulerChar ↥{l : P.rim φ | C.margin / 4 ≤ P.sign l.1} χ) :
    HasEulerChar ↥(C.slab J ∩ {x | C.margin / 4 ≤ P.sign x.1}) χ := by
  obtain ⟨r, hr⟩ := hne
  have h := hL.image_prod (J := Subtype.val ⁻¹' J) C.isOpenEmbedding_window.isEmbedding
    ⟨fun a ha b hb c hc => hJo.out ha hb ⟨hc.1, hc.2⟩⟩ ⟨⟨r, hJ hr⟩, hr⟩
  have hv : |C.margin / 4| < C.margin / 2 := by
    rw [abs_of_pos (by linarith [C.margin_pos])]; linarith [C.margin_pos]
  rwa [show C.window '' {l : P.rim φ | C.margin / 4 ≤ P.sign l.1} ×ˢ (Subtype.val ⁻¹' J) =
      C.slab J ∩ {x | C.margin / 4 ≤ P.sign x.1} from Set.ext fun x => ⟨?_, fun hx => ?_⟩] at h
  · rintro ⟨⟨l, s⟩, ⟨hl, hs⟩, rfl⟩
    exact ⟨C.window_mem_slab_iff.2 hs, (C.le_sign_window_iff hv l s).2 hl⟩
  · obtain ⟨l, s, rfl, hs⟩ := C.exists_eq_window_of_mem_slab hJ hx.1
    exact ⟨(l, s), ⟨(C.le_sign_window_iff hv l s).1 hx.2, hs⟩, rfl⟩

end Canon.Sutured.CutCollar

end
