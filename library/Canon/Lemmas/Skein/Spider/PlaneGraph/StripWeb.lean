/-
Labelled plane graphs with lower and upper ends are drawn by layers.
-/
import Canon.Lemmas.Jordan.LineShift
import Canon.Lemmas.Skein.Spider.PlaneGraph.Append
import Canon.Lemmas.Skein.Spider.PlaneGraph.Bending
import Canon.Lemmas.Skein.Spider.PlaneGraph.BentGraph
import Canon.Lemmas.Skein.Spider.PlaneGraph.PlaneDrawing
import Canon.Lemmas.Skein.Spider.PlaneGraph.Uprights

/-!
# Labelled plane graphs in a strip are drawn by layers

A labelled plane graph in a strip has upright ends, which go on for ever below and above. Its lower
ends are bent up in the plane. Then it has upper ends only, and it is drawn by layers. A web with
bent ends comes from a web in a strip, so the plane graph is one too.

## Main definitions

* `Skein.PlanarWebSignature.IsSqueeze`: the heights between `-h` and `0` are squeezed between `-2`
  and `0`.
* `Skein.PlanarWebSignature.unbendMap`: a homeomorphism between bent pictures gives one between the
  pictures.

## Main results

* `Skein.PlanarWebSignature.IsStripGraph.exists_web`: every labelled plane graph in a strip is drawn
  by layers.
-/

open Set Complex Topology Filter

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {s t : List S.Colour} {G : Set ℂ}
  {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)} {β : ℂ ≃ₜ ℂ} {f : ℝ ≃o ℝ} {h : ℝ} {z : ℂ}

/-- A drawing begins at the lowest layer. -/
theorem neg_le_im_of_mem_drawing {d : List S.Layer} (hz : z ∈ drawing d) :
    -(2 * d.length : ℝ) ≤ z.im := by
  induction d using List.reverseRecOn generalizing z with
  | nil => simp at hz
  | append_singleton d x ih =>
    rw [drawing_concat, mem_union, mem_shift_iff] at hz
    rw [List.length_append, List.length_singleton]
    push_cast
    obtain hz | hz := hz
    · have := ih hz
      simp at this
      linarith
    · linarith [(im_mem_of_mem_drawLayer hz).1, (d.length.cast_nonneg : (0 : ℝ) ≤ d.length)]

/-- The heights of the points of the plane are changed. -/
noncomputable def moveHeights (f : ℝ ≃o ℝ) : ℂ ≃ₜ ℂ :=
  (equivRealProdCLM.toHomeomorph.trans ((Homeomorph.refl ℝ).prodCongr f.toHomeomorph)).trans
    equivRealProdCLM.toHomeomorph.symm

theorem moveHeights_apply (f : ℝ ≃o ℝ) (z : ℂ) : moveHeights f z = ⟨z.re, f z.im⟩ := rfl

theorem moveHeights_symm_apply (f : ℝ ≃o ℝ) (z : ℂ) :
    (moveHeights f).symm z = ⟨z.re, f.symm z.im⟩ := rfl

/-- The heights between `-h` and `0` are squeezed between `-2` and `0`. -/
structure IsSqueeze (h : ℝ) (f : ℝ ≃o ℝ) : Prop where
  of_nonneg : ∀ y, 0 ≤ y → f y = y
  of_le : ∀ y, y ≤ -h → f y = y + h - 2

/-- The height `-h` is squeezed to `-2`. -/
theorem IsSqueeze.apply_neg (hf : IsSqueeze h f) : f (-h) = -2 := by
  rw [hf.of_le _ le_rfl, neg_add_cancel, zero_sub]

/-- Heights can be squeezed. -/
theorem exists_isSqueeze (hh : 0 < h) : ∃ f, IsSqueeze h f := by
  obtain ⟨u, -, hm, hs, h₁, h₂⟩ := exists_strictMono_shift (α := -h) (β := 0) (δ := 2 - h)
    (by linarith) (by linarith)
  refine ⟨(hm.orderIsoOfSurjective u hs).trans (OrderIso.addRight (h - 2)), fun y hy => ?_,
    fun y hy => ?_⟩
  · change u y + (h - 2) = y
    rw [h₂ y hy]
    ring
  · change u y + (h - 2) = y + h - 2
    rw [h₁ y hy]
    ring

/-- A drawn web after squeezing and bending. -/
theorem IsSqueeze.mem_bent_iff {d : List S.Layer} (hf : IsSqueeze (2 * d.length) f)
    (hd : S.IsWeb s t d) (hne : d ≠ []) (hβ : IsBending s β) (hz : z.im ≤ 0) :
    (moveHeights f).symm (β.symm (moveHeights f z)) ∈ planeDrawing s t d ↔
      z ∈ drawing (arcs s ++ whiskLayers (s.map S.dual).reverse [] d) := by
  have h₀ (y : ℝ) : f y ≤ 0 ↔ y ≤ 0 := by
    rw [← f.le_iff_le (x := y), hf.of_nonneg 0 le_rfl]
  have h₁ (y : ℝ) : -2 ≤ f y ↔ -(2 * d.length : ℝ) ≤ y := by
    rw [← f.le_iff_le (y := y), hf.apply_neg]
  have hl : (whiskLayers (s.map S.dual).reverse [] d).length = d.length := by simp [whiskLayers]
  rw [drawing_append, hl, drawing_whiskLayers _ hne, mem_union, mem_union, mem_ofPred_eq,
    mem_ofPred_eq, mem_ofPred_eq, List.length_reverse, List.length_map, or_comm, or_assoc]
  have h₄ := hβ.symm_mem_iff (G := {z | (moveHeights f).symm z ∈ planeDrawing s t d})
    (z := moveHeights f z) (fun w hw => re_of_mem_planeDrawing (z := (moveHeights f).symm w) hw)
    (fun w hw => ?_) ((h₀ _).2 hz)
  · rw [mem_ofPred_eq] at h₄
    rw [h₄, bentEnds, mem_union, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq]
    refine or_congr ?_ (or_congr ?_ ?_)
    · have h₅ : (moveHeights f).symm (moveHeights f z - s.length) = z - s.length := by
        rw [moveHeights_symm_apply, moveHeights_apply]
        apply Complex.ext <;> simp
      rw [h₅, moveHeights_apply, h₁]
      refine ⟨fun h => (mem_planeDrawing_iff hd hne ⟨by simpa using h.1, by simpa using hz⟩).1 h.2,
        fun h => ⟨by simpa using neg_le_im_of_mem_drawing h, .inl h⟩⟩
    · rw [moveHeights_apply, mem_Icc, mem_Icc, h₀, h₁]
    · rcases le_or_gt z.im (-(2 * d.length)) with h₅ | h₅
      · refine iff_of_eq (congrArg (· ∈ drawing (arcs s)) (Complex.ext ?_ ?_)) <;>
          simp [moveHeights_apply, hf.of_le _ h₅]
      · refine iff_of_false (fun h => ?_) fun h => ?_ <;> have := im_nonpos_of_mem_drawing h
        · have h₆ := hf.apply_neg ▸ f.lt_iff_lt.2 h₅
          simp [moveHeights_apply] at this
          linarith
        · simp at this
          linarith
  · rw [mem_ofPred_eq, mem_planeDrawing_of_le hd]
    · rfl
    · exact f.symm_apply_le.2 (hf.apply_neg ▸ hw)

/-- A homeomorphism that carries the bent graphs onto each other gives one of the graphs. -/
noncomputable def unbendMap (β : ℂ ≃ₜ ℂ) (f : ℝ ≃o ℝ) (ψ : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ :=
  ((β.trans ψ).trans (moveHeights f)).trans (β.symm.trans (moveHeights f).symm)

variable {ψ : ℂ ≃ₜ ℂ}

/-- The homeomorphism after bending. -/
theorem apply_unbendMap (z : ℂ) :
    β (moveHeights f (unbendMap β f ψ z)) = moveHeights f (ψ (β z)) := by
  simp [unbendMap]

/-- What is above the real line after bending only changes its height. -/
theorem IsSqueeze.moveHeights_unbendMap (hf : IsSqueeze h f) (hψ : ∀ z, 0 ≤ z.im → ψ z = z)
    (hz : 0 ≤ (β z).im) : moveHeights f (unbendMap β f ψ z) = z := by
  apply β.injective
  rw [apply_unbendMap, hψ _ hz, moveHeights_apply, hf.of_nonneg _ hz]

/-- The vertices beside the bent ends. -/
theorem re_of_mem_nodes {l : List S.Colour} {d : List S.Layer}
    (hz : z ∈ nodes (arcs s ++ whiskLayers l [] d)) :
    l.length - 1 / 2 ≤ z.re ∧ -(2 * d.length : ℝ) < z.im := by
  induction d using List.reverseRecOn generalizing z with
  | nil => simp [whiskLayers] at hz
  | append_singleton d x ih =>
    rw [whiskLayers, List.map_append, List.map_singleton, ← whiskLayers, ← List.append_assoc,
      nodes_concat] at hz
    rw [List.length_append, List.length_singleton]
    push_cast
    obtain ⟨w, hw, rfl⟩ | ⟨-, rfl⟩ := hz
    · have := ih hw
      simp
      constructor <;> linarith
    · have h₁ : (0 : ℝ) ≤ x.1.length + (x.2.1.dom.length + x.2.1.cod.length) / 2 := by positivity
      have h₂ : (0 : ℝ) ≤ d.length := d.length.cast_nonneg
      rw [piecePoint_whisk]
      simp [piecePoint]
      constructor <;> linarith

/-- What is far below only moves up or down. -/
theorem IsSqueeze.unbendMap_of_le (hf : IsSqueeze h f) (hψ : ∀ z, 0 ≤ z.im → ψ z = z)
    (hβ : IsBending s β) (hz : z.im ≤ -4) :
    unbendMap β f ψ z = ⟨z.re, z.im + (2 - h)⟩ := by
  apply (moveHeights f).injective
  rw [hf.moveHeights_unbendMap hψ (hβ.nonneg z (.inr hz)), moveHeights_apply,
    hf.of_le _ (by simp only; linarith)]
  apply Complex.ext <;> simp only
  ring

section

variable {d : S.Web s t} (hG : IsStripGraph s t G ν) (hβ : IsBending s β) (hne : d.1 ≠ [])
  (hf : IsSqueeze (2 * d.1.length) f) (hψ : ∀ z, 0 ≤ z.im → ψ z = z)
  (hX : ψ '' bent β G = drawing (arcs s ++ whiskLayers (s.map S.dual).reverse [] d.1))

include hG hβ hne hf hψ hX

/-- The graph is carried onto the drawing. -/
theorem unbendMap_mem_iff (z : ℂ) : unbendMap β f ψ z ∈ planeDrawing s t d.1 ↔ z ∈ G := by
  rcases le_or_gt (β z).im 0 with h | h
  · have h₁ : (ψ (β z)).im ≤ 0 := by
      by_contra! h₁
      rw [ψ.injective (hψ _ h₁.le)] at h₁
      exact h₁.not_ge h
    rw [unbendMap, Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply,
      Homeomorph.trans_apply, hf.mem_bent_iff d.2 hne hβ h₁, ← hX, ψ.injective.mem_set_image, bent,
      mem_ofPred_eq, β.symm_apply_apply, and_iff_right h]
  · obtain ⟨u, hu⟩ : ∃ u, u = unbendMap β f ψ z := ⟨_, rfl⟩
    have h₁ : moveHeights f u = z := hu ▸ hf.moveHeights_unbendMap hψ h.le
    have h₂ : u.re = z.re ∧ f u.im = z.im := by
      rw [← h₁]
      exact ⟨rfl, rfl⟩
    rw [← hu]
    rcases le_total 0 z.im with h₃ | h₃
    · have h₄ : 0 ≤ u.im := by
        rwa [← f.le_iff_le, hf.of_nonneg 0 le_rfl, h₂.2]
      rw [mem_planeDrawing_of_ge d.2 h₄, hG.upper.mem_iff _ (mem_Ici.2 (by linarith)), h₂.1]
    rcases le_total (-2) z.im with h₄ | h₄
    · have h₅ (h₅ : -1 / 2 ≤ z.re) : False := by
        rw [hβ.shift z h₅ h₄] at h
        simp at h
        linarith
      exact iff_of_false (fun h => h₅ (h₂.1 ▸ re_of_mem_planeDrawing h))
        fun h => h₅ (hG.le_re z h)
    · have h₅ : u.im ≤ -(2 * d.1.length) := by
        rwa [← f.le_iff_le, h₂.2, hf.apply_neg]
      rw [mem_planeDrawing_of_le d.2 h₅, hG.lower.mem_iff _ (mem_Iic.2 (by linarith)), h₂.1]

variable (hV : ∀ z ∈ bent β G, ∀ᶠ w in 𝓝[bent β G] z, bentView β ν z w =
  view (arcs s ++ whiskLayers (s.map S.dual).reverse [] d.1) (ψ z) (ψ w))

include hV

/-- The labels between the ends are carried onto those of the drawing. -/
theorem eventually_eq_view_unbendMap (hz : z ∈ G)
    (hz' : (unbendMap β f ψ z).im ∈ Ioo (-(2 * d.1.length : ℝ)) 0) :
    ∀ᶠ w in 𝓝[G] z, ν z w = view d.1 (unbendMap β f ψ z) (unbendMap β f ψ w) := by
  have key {w : ℂ} (hw : w ∈ G)
      (hw' : (unbendMap β f ψ w).im ∈ Ioo (-(2 * d.1.length : ℝ)) 0) :
      ψ (β w) = unbendMap β f ψ w + s.length ∧ β w ∈ bent β G := by
    have h₁ := re_of_mem_planeDrawing ((unbendMap_mem_iff hG hβ hne hf hψ hX w).2 hw)
    have h₂ : -2 ≤ f (unbendMap β f ψ w).im := hf.apply_neg ▸ f.le_iff_le.2 hw'.1.le
    have h₃ := hβ.shift (moveHeights f (unbendMap β f ψ w)) h₁ h₂
    rw [apply_unbendMap] at h₃
    have h₄ : ψ (β w) = unbendMap β f ψ w + s.length := by
      apply (moveHeights f).injective
      rw [h₃, moveHeights_apply, moveHeights_apply]
      apply Complex.ext <;> simp
    refine ⟨h₄, not_lt.1 fun h₅ => ?_, by rwa [β.symm_apply_apply]⟩
    have h₆ := congrArg im h₄
    rw [hψ _ h₅.le] at h₆
    simp at h₆
    linarith [hw'.2]
  have h₁ : ∀ᶠ w in 𝓝[G] z, w ∈ G ∧ (unbendMap β f ψ w).im ∈ Ioo (-(2 * d.1.length : ℝ)) 0 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
      ((continuous_im.comp (unbendMap β f ψ).continuous).continuousAt.eventually
        (isOpen_Ioo.mem_nhds hz')))
  have h₂ : Tendsto β (𝓝[G] z) (𝓝[bent β G] (β z)) :=
    tendsto_nhdsWithin_iff.2 ⟨β.continuous.continuousWithinAt, h₁.mono fun w h => (key h.1 h.2).2⟩
  filter_upwards [h₁, h₂.eventually (hV _ (key hz hz').2)] with w h₃ h₄
  rw [bentView, β.symm_apply_apply, β.symm_apply_apply, (key hz hz').1, (key h₃.1 h₃.2).1] at h₄
  have h₅ := re_of_mem_planeDrawing ((unbendMap_mem_iff hG hβ hne hf hψ hX z).2 hz)
  have h₆ := view_whiskLayers (s.map S.dual).reverse d.1 (unbendMap β f ψ w)
    (z := unbendMap β f ψ z) (by linarith)
  rw [List.length_reverse, List.length_map] at h₆
  rw [h₄, view_append_of_gt _ (by simpa [whiskLayers] using hz'.1), h₆]

/-- The lower ends belong to edges. -/
theorem isEdgePoint_symm_unbendMap {k : ℕ} {c : S.Colour} (hc : s[k]? = some c) {u : ℂ}
    (hu : u.re = k) (hu' : u.im < -(2 * d.1.length : ℝ)) :
    IsEdgePoint S.dual G ν ((unbendMap β f ψ).symm u) := by
  obtain ⟨z, rfl⟩ := (unbendMap β f ψ).surjective u
  rw [Homeomorph.symm_apply_apply]
  have hk := (List.getElem?_eq_some_iff.1 hc).1
  have hz := (unbendMap_mem_iff hG hβ hne hf hψ hX z).1
    ((mem_planeDrawing_of_le d.2 hu'.le).2 ⟨k, hk, hu⟩)
  have h₂ : f (unbendMap β f ψ z).im < -2 := hf.apply_neg ▸ f.lt_iff_lt.2 hu'
  rcases le_or_gt 0 (β z).im with h | h
  · have h₁ := hf.moveHeights_unbendMap hψ h
    refine hG.lower.isEdgePoint hc (h₁ ▸ hu) (Iic_mem_nhds ?_)
    rw [← h₁]
    exact h₂.trans (by norm_num)
  · have hb : β z ∈ bent β G := ⟨h.le, by rwa [β.symm_apply_apply]⟩
    obtain ⟨e, he⟩ := exists_equiv_bend_all s (t := t) rfl
    obtain ⟨hD, -⟩ := he d
    have h₃ := (hV _ hb).self_of_nhdsWithin hb
    rw [view_self ⟨_, hD⟩ fun hn => ?_] at h₃
    · refine (((hG.isPlaneGraph_bent hβ).isWebPoint _ hb).isEdgePoint hb h₃).comap ?_
      filter_upwards [(continuous_im.comp β.continuous).continuousAt.eventually_lt_const h]
        with w hw
      have hw : (β w).im ≤ 0 := le_of_lt hw
      exact ⟨by simp [bent, hw], fun _ => .of_forall fun _ => by simp [bentView]⟩
    · have h₄ := re_of_mem_nodes hn
      rw [List.length_reverse, List.length_map] at h₄
      have h₅ : (β ⟨k, f (unbendMap β f ψ z).im⟩) = moveHeights f (ψ (β z)) := by
        rw [← apply_unbendMap, moveHeights_apply, hu]
      have h₆ : (moveHeights f (ψ (β z))).im ≤ 0 := by
        rw [moveHeights_apply, ← hf.of_nonneg 0 le_rfl]
        exact f.le_iff_le.2 (im_nonpos_of_mem_drawing (nodes_subset_drawing _ hn))
      have h₇ : moveHeights f (ψ (β z)) ∈ bentEnds s := by
        rw [← hβ.image, ← h₅]
        refine ⟨_, ⟨⟨?_, h₂.le⟩, k, hk, rfl⟩, rfl⟩
        exact (hβ.im_nonpos_iff hk (h₂.le.trans (by norm_num))).1 (h₅ ▸ h₆)
      obtain ⟨-, i, hi, e⟩ | h₈ := h₇
      · have h₉ : (i + 1 : ℝ) ≤ s.length := by exact_mod_cast hi
        rw [moveHeights_apply] at e
        simp only at e
        linarith
      · have h₉ := im_nonpos_of_mem_drawing h₈
        have := hf.apply_neg ▸ f.lt_iff_lt.2 h₄.2
        simp [moveHeights_apply] at h₉
        linarith

/-- The labels along the lower ends. -/
theorem eventually_eq_unbendMap {k : ℕ} {c : S.Colour} (hc : s[k]? = some c)
    (hz : (unbendMap β f ψ z).re = k) (hz' : (unbendMap β f ψ z).im < -(2 * d.1.length : ℝ)) :
    ∀ᶠ w in 𝓝[G] z, ν z w =
      {a | (unbendMap β f ψ z).im < (unbendMap β f ψ w).im ∧ a = .inl c ∨
        (unbendMap β f ψ w).im < (unbendMap β f ψ z).im ∧ a = .inl (S.dual c)} := by
  have hk := (List.getElem?_eq_some_iff.1 hc).1
  have hd : (0 : ℝ) ≤ d.1.length := d.1.length.cast_nonneg
  refine eventually_eq_of_upright (b := -(2 * d.1.length + 2)) (fun u hu hu' => ?_)
    (fun u hu hu' => isEdgePoint_symm_unbendMap hG hβ hne hf hψ hX hV hc hu hu')
    (fun u hu hu' => ?_) hz hz'
  · filter_upwards [continuous_im.continuousAt.eventually_lt_const hu',
      eventually_exists_re_eq_iff hk hu] with w h h'
    rw [← unbendMap_mem_iff hG hβ hne hf hψ hX, Homeomorph.apply_symm_apply,
      mem_planeDrawing_of_le d.2 h.le, h']
  · have key {w : ℂ} (hw : w.im < -4) :
        (unbendMap β f ψ w).im = w.im + (2 - 2 * d.1.length) := by
      rw [hf.unbendMap_of_le hψ hβ hw.le]
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨u.re, u.im + (2 * d.1.length - 2)⟩ := ⟨_, rfl⟩
    have h₁ : z.im < -4 := by
      rw [hz]
      simp only
      linarith
    have e : (unbendMap β f ψ).symm u = z := by
      rw [Homeomorph.symm_apply_eq, hf.unbendMap_of_le hψ hβ h₁.le, hz]
      apply Complex.ext <;> simp only
      ring
    have h₂ : u.im = z.im + (2 - 2 * d.1.length) := by
      rw [← key h₁, ← e, Homeomorph.apply_symm_apply]
    rw [e, h₂]
    filter_upwards [hG.lower.colour k c hc z (by rw [hz, hu]) (mem_Iic.2 (by linarith)),
      nhdsWithin_le_nhds (continuous_im.continuousAt.eventually_lt_const h₁)] with w h₃ h₄
    rw [h₃, key h₄]
    simp

end

/-- Every web is isotopic to one with at least one layer, unless nothing is drawn. -/
theorem exists_rep_ne_nil (x : S.WebClass s t) :
    ∃ d : S.Web s t, Quot.mk _ d = x ∧ (d.1 = [] → s = [] ∧ t = []) := by
  obtain ⟨d⟩ := x
  by_cases hd : d.1 = []
  · obtain rfl : s = t := (hd ▸ d.2 : S.IsWeb s t [])
    rcases s with - | ⟨c, u⟩
    · exact ⟨d, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨unbend (bend d), mk_unbend_bend d, by simp [unbend]⟩
  · exact ⟨d, rfl, fun h => absurd h hd⟩

/-- **Every labelled plane graph in a strip is drawn by layers.** -/
theorem IsStripGraph.exists_web (hG : IsStripGraph s t G ν) : ∃ (d : S.Web s t) (φ : ℂ ≃ₜ ℂ),
    (∀ z, 0 ≤ z.im → φ z = z) ∧ (∃ b c : ℝ, ∀ z, z.im ≤ b → φ z = ⟨z.re, z.im + c⟩) ∧
    φ '' G = planeDrawing s t d.1 ∧
    (∀ z ∈ G, (φ z).im ∈ Ioo (-(2 * d.1.length : ℝ)) 0 →
      ∀ᶠ w in 𝓝[G] z, ν z w = view d.1 (φ z) (φ w)) ∧
    ∀ z ∈ G, (φ z).im < -(2 * d.1.length : ℝ) →
      ∀ (k : ℕ) (c : S.Colour), s[k]? = some c → (φ z).re = k → ∀ᶠ w in 𝓝[G] z, ν z w =
        {a | (φ z).im < (φ w).im ∧ a = .inl c ∨ (φ w).im < (φ z).im ∧ a = .inl (S.dual c)} := by
  obtain ⟨β, h₁, h₂, h₃, h₄⟩ := exists_bending s
  have hβ : IsBending s β := ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨d', ψ, h₁, h₂, h₃⟩ := (hG.isPlaneGraph_bent hβ).exists_web
  obtain ⟨e, he⟩ := exists_equiv_bend_all s (t := t) rfl
  obtain ⟨d, hde, hd⟩ := exists_rep_ne_nil (e.symm (Quot.mk _ d'))
  obtain ⟨hD, hd'⟩ := he d
  obtain ⟨ψ', hψ'⟩ := isotopic_iff.1 (Quot.eqvGen_exact ((e.symm_apply_eq.1 hde.symm).trans hd'))
  have hX : ψ.trans ψ' '' bent β G =
      drawing (arcs s ++ whiskLayers (s.map S.dual).reverse [] d.1) := by
    rw [← hψ'.image_drawing, ← h₂, image_image]
    rfl
  rcases eq_or_ne d.1 [] with h₄ | hne
  · obtain ⟨rfl, rfl⟩ := hd h₄
    have h₅ : G = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have h₅ : z.im < -1 / 2 := not_le.1 fun h => by simpa using (hG.upper.mem_iff z h).1 hz
      have h₆ : -3 / 2 < z.im := not_le.1 fun h => by simpa using (hG.lower.mem_iff z h).1 hz
      have h₇ := hβ.shift z (hG.le_re z hz) (by linarith)
      have h₈ : z ∈ bent β G := ⟨by linarith, by
        rwa [β.symm_apply_eq.2 (h₇.trans (by simp)).symm]⟩
      have := mem_image_of_mem (ψ.trans ψ') h₈
      rw [hX, h₄] at this
      simp [arcs, whiskLayers] at this
    refine ⟨d, .refl ℂ, fun _ _ => rfl, ⟨0, 0, fun z _ => by simp⟩, ?_, by simp [h₅], by simp [h₅]⟩
    ext z
    simp [h₅, h₄, planeDrawing]
  obtain ⟨f, hf⟩ := exists_isSqueeze (h := 2 * d.1.length) (by
    have := List.length_pos_iff.2 hne
    positivity)
  have hψ (z : ℂ) (hz : 0 ≤ z.im) : ψ.trans ψ' z = z := by
    rw [Homeomorph.trans_apply, h₁ z hz, hψ'.fix z hz]
  have hV (z : ℂ) (hz : z ∈ bent β G) : ∀ᶠ w in 𝓝[bent β G] z, bentView β ν z w =
      view (arcs s ++ whiskLayers (s.map S.dual).reverse [] d.1)
        (ψ.trans ψ' z) (ψ.trans ψ' w) := by
    have := hψ'.view_eq (ψ z) (h₂ ▸ mem_image_of_mem ψ hz)
    rw [← h₂, ← map_nhdsWithin, eventually_map] at this
    filter_upwards [h₃ z hz, this] with w h h' using h.trans h'
  refine ⟨d, unbendMap β f (ψ.trans ψ'), fun z hz => ?_, ⟨-4, _, fun z hz =>
    hf.unbendMap_of_le hψ hβ hz⟩, ?_, fun z hz hz' =>
      eventually_eq_view_unbendMap hG hβ hne hf hψ hX hV hz hz', fun z _ hz' k c hc hz =>
      eventually_eq_unbendMap hG hβ hne hf hψ hX hV hc hz hz'⟩
  · apply (moveHeights f).injective
    rw [hf.moveHeights_unbendMap hψ (hβ.nonneg z (.inl hz)), moveHeights_apply, hf.of_nonneg _ hz]
  · ext z
    obtain ⟨w, rfl⟩ := (unbendMap β f (ψ.trans ψ')).surjective z
    rw [(unbendMap β f (ψ.trans ψ')).injective.mem_set_image,
      unbendMap_mem_iff hG hβ hne hf hψ hX]

end Skein.PlanarWebSignature
