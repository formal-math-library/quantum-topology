/-
Plane graphs that are drawings of webs.
-/
import Canon.Lemmas.Skein.Spider.LayerSweep

/-!
# Plane graphs that are drawings of webs

A plane graph with given vertices and upper ends is drawn when a homeomorphism of the plane that
fixes the upper half plane carries it onto the drawing of a web. A graph whose part under the axis
is a layer is drawn when the part below that layer is.

## Main definitions

* `Skein.PlanarWebSignature.IsDrawn`: plane pictures of webs.

## Main results

* `Skein.PlanarWebSignature.IsDrawn.of_layer`

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex PresentedBicategory

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {s : List S.Colour} {V G : Set ℂ}

/-- A drawing is compact. -/
theorem isCompact_drawing (d : List S.Layer) : IsCompact (drawing d) := by
  have hseg : ∀ (n : ℕ) (p q : ℕ → ℂ), IsCompact (⋃ i < n, segment ℝ (p i) (q i)) := fun n p q =>
    (finite_lt_nat n).isCompact_biUnion fun i _ => by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
  induction d using List.reverseRecOn with
  | nil => exact isCompact_empty
  | append_singleton d x ih =>
    rw [drawing_concat]
    refine (ih.image (by fun_prop)).union ?_
    exact ((((hseg _ _ _).union (hseg _ _ _)).union (hseg _ _ _)).union (hseg _ _ _)).union
      isCompact_singleton

/-- The vertices are part of the drawing. -/
theorem nodes_subset_drawing (d : List S.Layer) : nodes d ⊆ drawing d := by
  induction d using List.reverseRecOn with
  | nil => exact empty_subset _
  | append_singleton d x ih =>
    rw [nodes_concat, drawing_concat]
    refine union_subset_union (image_mono ih) ?_
    rintro z ⟨-, rfl⟩
    exact .inr rfl

/-- A homeomorphism of the plane that fixes the upper half plane carries the graph `G` with the
vertices `V` onto the drawing of a web without lower ends and with the upper ends `s`. -/
def IsDrawn (s : List S.Colour) (V G : Set ℂ) : Prop :=
  ∃ d, S.IsWeb [] s d ∧ ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧ φ '' G = drawing d ∧
    φ '' V = nodes d

/-- The empty graph is drawn without ends. -/
theorem isDrawn_empty : IsDrawn ([] : List S.Colour) ∅ ∅ :=
  ⟨[], isDiag_nil _ _, Homeomorph.refl ℂ, fun _ _ => rfl, image_empty _, image_empty _⟩

/-- The graph may be moved under the axis. -/
theorem IsDrawn.of_image {ψ : ℂ ≃ₜ ℂ} (hψ : ∀ z, 0 ≤ z.im → ψ z = z)
    (h : IsDrawn s (ψ '' V) (ψ '' G)) : IsDrawn s V G := by
  obtain ⟨d, hd, φ, hφ, hG, hV⟩ := h
  refine ⟨d, hd, ψ.trans φ, fun z hz => ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hψ z hz, hφ z hz]
  · rw [← hG, image_image]
    rfl
  · rw [← hV, image_image]
    rfl

/-- A layer is drawn above the height `-2`. -/
theorem le_im_of_mem_drawLayer {x : S.Layer} {z : ℂ} (hz : z ∈ drawLayer x) : -2 ≤ z.im := by
  have key : ∀ p q : ℂ, -2 ≤ p.im → -2 ≤ q.im → ∀ z ∈ segment ℝ p q, -2 ≤ z.im :=
    fun p q hp hq => (convex_halfSpace_im_ge (-2)).segment_subset hp hq
  have hP : -2 ≤ (piecePoint x).im := by simp [piecePoint]
  simp only [drawLayer, mem_union, mem_iUnion, mem_singleton_iff] at hz
  rcases hz with (((⟨i, -, hz⟩ | ⟨i, -, hz⟩) | ⟨i, -, hz⟩) | ⟨i, -, hz⟩) | rfl
  · exact key _ _ (by simp) (by simp) z hz
  · exact key _ _ (by simp) (by simp) z hz
  · exact key _ _ (by simp) hP z hz
  · exact key _ _ hP (by simp) z hz
  · exact hP

/-- **A layer on top.** If the graph between the real axis and the graph of `g` is a layer with the
centre `c`, and the part below is drawn, then the whole graph is drawn. -/
theorem IsDrawn.of_layer {x : S.Layer} {f g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, g t < 0)
    (hf : Continuous f) (hm : StrictMono f) (hs : Function.Surjective f)
    (hfl : ∀ t : ℝ, t ≤ x.1.length - 1 → f t = t)
    (hfr : ∀ t : ℝ, x.1.length + x.2.1.cod.length ≤ t →
      f t = t + (x.2.1.dom.length - x.2.1.cod.length))
    {c : ℂ} (hc : (x.1.length - 1 < c.re ∧ c.re < x.1.length + x.2.1.cod.length) ∧
      g c.re < c.im ∧ c.im < 0) {q : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → ℂ}
    {b : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → Set ℂ}
    (hql : ∀ i, (q (.inl i)).im = g (q (.inl i)).re ∧ f (q (.inl i)).re = x.1.length + (i : ℕ))
    (hqr : ∀ i, q (.inr i) = ⟨x.1.length + (i : ℕ), 0⟩) (hb : ∀ j, Jordan.IsArc (b j) c (q j))
    (hsub : ∀ j, ∀ z ∈ b j, z ≠ q j → (x.1.length - 1 < z.re ∧
      z.re < x.1.length + x.2.1.cod.length) ∧ g z.re < z.im ∧ z.im < 0)
    (hd : ∀ i j, i ≠ j → b i ∩ b j = {c}) (hG : ∀ z ∈ G, z.im ≤ g z.re)
    (hV : ∀ z ∈ V, z.im ≤ g z.re)
    (h : IsDrawn (x.1 ++ x.2.1.dom ++ x.2.2) ((fun z => ⟨f z.re, z.im - g z.re⟩) '' V)
      ((fun z => ⟨f z.re, z.im - g z.re⟩) '' G)) :
    IsDrawn (x.1 ++ x.2.1.cod ++ x.2.2) (V ∪ {z | (∃ v, x.2.1 = .vertex v) ∧ z = c})
      ((⋃ j, b j) ∪ strandsAbove x g ∪ {c} ∪ G) := by
  obtain ⟨Ψ, hΨ, hΨ2, hΨc, hΨG⟩ :=
    exists_homeomorph_layer hg hg0 hf hm hs hfl hfr hc hql hqr hb hsub hd
  obtain ⟨d, hd, φ, hφ, hφG, hφV⟩ := h
  have hlow : ∀ A : Set ℂ, (∀ z ∈ A, z.im ≤ g z.re) →
      Ψ '' A = (fun z => z - 2 * I) '' ((fun z => ⟨f z.re, z.im - g z.re⟩) '' A) := fun A hA => by
    rw [image_image]
    refine image_congr fun z hz => ?_
    have := hΨ2 z.re (z.im - g z.re) (sub_nonpos.2 (hA z hz))
    rw [add_sub_cancel] at this
    rw [show Ψ z = _ from this]
    exact Complex.ext (by simp) (by simp)
  set τ : ℂ ≃ₜ ℂ := Homeomorph.subRight (2 * I)
  have hfix : ∀ z : ℂ, -2 ≤ z.im → (τ.symm.trans φ).trans τ z = z := fun z hz => by
    have h2 : (0 : ℝ) ≤ (z + 2 * I).im := by simpa [← neg_le_iff_add_nonneg] using hz
    simp only [Homeomorph.trans_apply, τ]
    rw [show (Homeomorph.subRight (2 * I)).symm z = z + 2 * I from rfl, hφ _ h2]
    simp
  have hdown : ∀ A : Set ℂ, (∀ z ∈ A, z.im ≤ g z.re) → (τ.symm.trans φ).trans τ '' (Ψ '' A) =
      (fun z => z - 2 * I) '' (φ '' ((fun z => ⟨f z.re, z.im - g z.re⟩) '' A)) := fun A hA => by
    rw [hlow A hA, image_image, image_image _ _ ((fun z : ℂ => (⟨f z.re, z.im - g z.re⟩ : ℂ)) '' A)]
    refine image_congr fun z _ => ?_
    simp only [Homeomorph.trans_apply, τ]
    rw [show (Homeomorph.subRight (2 * I)).symm (z - 2 * I) = z - 2 * I + 2 * I from rfl,
      sub_add_cancel]
    rfl
  refine ⟨d ++ [x], hd.append (isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_nil _ _⟩),
    Ψ.trans ((τ.symm.trans φ).trans τ), fun z hz => ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hΨ z hz, hfix z (by linarith)]
  · rw [drawing_concat, ← hφG, ← hdown G hG, show ⇑(Ψ.trans ((τ.symm.trans φ).trans τ)) =
      (τ.symm.trans φ).trans τ ∘ Ψ from rfl, image_comp, image_union, hΨG, image_union, union_comm]
    exact congrArg _ ((image_congr fun z hz => hfix z (le_im_of_mem_drawLayer hz)).trans
      (image_id' _))
  · rw [nodes_concat, ← hφV, ← hdown V hV, show ⇑(Ψ.trans ((τ.symm.trans φ).trans τ)) =
      (τ.symm.trans φ).trans τ ∘ Ψ from rfl, image_comp, image_union, image_union]
    refine congrArg _ ?_
    have hP : (τ.symm.trans φ).trans τ (Ψ c) = piecePoint x := by
      rw [hΨc, hfix _ (by simp [piecePoint])]
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨hv, rfl⟩, rfl⟩, rfl⟩
      exact ⟨hv, hP⟩
    · rintro ⟨hv, rfl⟩
      exact ⟨Ψ c, ⟨c, ⟨hv, rfl⟩, rfl⟩, hP⟩

end Skein.PlanarWebSignature
