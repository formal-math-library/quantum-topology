/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Frame
import Canon.Lemmas.Skein.RelKauffman.GatedTransfer
import Canon.Lemmas.Skein.Kauffman.CrossingChangeBands
import Canon.Lemmas.Skein.Kauffman.SmoothingBands
import Canon.Lemmas.Skein.Kauffman.ColumnSmoothing
import Canon.Lemmas.Diagram.ColumnCrossing
import Canon.Lemmas.Diagram.MarkingCrossingChange

/-!
# The crossing change and the smoothings of a gated family in standard position

Let a gated family of bands be in standard position at a crossing, seen through the lift of a
diffeomorphism of the plane, the box of the crossing lying in the arena over the disc of radius
`5/8`.  Changing the crossing gives a gated family with the same window data, whose cores
project onto the diagram with that crossing changed; a smoothing of the crossing gives a gated
family, with new window data, whose cores project onto a diagram with fewer crossings.

## Main results

* `Skein.RelKauffmanCylinder.exists_isGated_crossingChange`: the crossing change.
* `Skein.RelKauffmanCylinder.exists_isGated_smoothing`: the smoothings.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink boxChart crossBox IsStandardCrossing FaceUp zeroArcs inftyArcs)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- **The crossing change of a gated family in standard position.**  Let the gated
family `Ψp`, whose cores project onto the plane diagram `D`, be in standard position at a
crossing, seen through the lift of the diffeomorphism `g` of the plane, with the chart
`boxChart q₀ ε η`, and let the box of the chart be carried back by the lift into the arena, over
the disc of radius `5/8`.  Then there is a gated family `Ψm` with the same window data, which
is `Ψp` with the box refilled by the crossing with the other strand on top, the two bands of
that crossing being lengthwise pieces of bands of `Ψm`; its cores project onto the diagram with
the curves of `D` in which the crossing under the centre of the box is changed.

Route: `Skein.KauffmanSphere.exists_bands_of_crossingChange_of_windows` for the family
`liftPlane g ∘ Ψp` gives bands `bm`; `Ψm = liftPlane g.symm ∘ bm` (bands by
`Skein.KauffmanSphere.isBandFamily_liftPlane`), gated by
`Skein.RelKauffmanCylinder.IsGated.of_eq_off` with `B` the image of the box.  The diagram:
`Diagram.PlaneDiagram.exists_isOver_switch` at the point `g.symm (vertProj q₀)`; the heights of
the cores of `Ψm` are those of `bm`, whose order over a double point is given by
`Skein.KauffmanSphere.IsStandardCrossing.lt_crossingChange_iff`. -/
theorem exists_isGated_crossingChange (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψp : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hgp : IsGated σ Ψp iW tW cW eW) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink Ψp hgp.band))
    {g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)}
    {q₀ : E3} {ε η : ℝ} {hb : IsBandFamily 𝓘(ℝ, E3) fun i p => liftPlane g (Ψp i p)}
    (hs : IsStandardCrossing (fun i p => liftPlane g (Ψp i p)) hb (D.mapDiffeo g) q₀ ε η)
    (hroom : ∀ p ∈ crossBox, liftPlane g.symm (boxChart q₀ ε η p) ∈ arena ∧
      liftPlane g.symm (boxChart q₀ ε η p) 0 ^ 2 + liftPlane g.symm (boxChart q₀ ε η p) 1 ^ 2 <
        (5 / 8) ^ 2) :
    ∃ (Ψm : Fin k → ℝ × ℝ → E3) (hgm : IsGated σ Ψm iW tW cW eW) (Dm : PlaneDiagram k),
      Dm.IsProjectionOf (coreLink Ψm hgm.band) ∧ (∀ i t, Dm i t = D i t) ∧
      (∀ i t, Dm.IsOver i t ↔ (D.IsOver i t ↔ g (D i t) ≠ vertProj q₀)) ∧
      IsCrossStrip Ψm (fun p => liftPlane g.symm (boxChart q₀ ε η p)) oppositeOverStrip ∧
      IsCrossStrip Ψm (fun p => liftPlane g.symm (boxChart q₀ ε η p)) oppositeUnderStrip ∧
      bandSet Ψm = (bandSet Ψp \ (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' crossBox) ∪
        (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' (oppositeCrossingTangle ∩ crossBox) := by
  -- the bands of the changed crossing, in the straightened picture
  obtain ⟨bm, hbm, hset, hover, hunder, hproj, hout, hin, -, hoff⟩ :=
    KauffmanSphere.exists_bands_of_crossingChange_of_windows hs
  have hΨm : IsBandFamily 𝓘(ℝ, E3) fun i p => liftPlane g.symm (bm i p) :=
    KauffmanSphere.isBandFamily_liftPlane hbm g.symm
  -- the image of the box, carried back
  have hmemB : ∀ x : E3, x ∈ (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' crossBox ↔
      liftPlane g x ∈ boxChart q₀ ε η '' crossBox := by
    intro x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (KauffmanSphere.liftPlane_liftPlane_symm g _).symm⟩
    · rintro ⟨p, hp, h⟩
      refine ⟨p, hp, ?_⟩
      show liftPlane g.symm (boxChart q₀ ε η p) = x
      rw [h, KauffmanSphere.liftPlane_symm_liftPlane]
  have hinjL : Function.Injective (liftPlane g.symm) :=
    Function.LeftInverse.injective (g := liftPlane g)
      (KauffmanSphere.liftPlane_liftPlane_symm g)
  have himg : ∀ (b : Fin k → ℝ × ℝ → E3) (f : E3 → E3),
      bandSet (fun i p => f (b i p)) = f '' bandSet b := by
    intro b f
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨b i (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, rfl⟩
  have hbΨ : bandSet Ψp = liftPlane g.symm '' bandSet fun i p => liftPlane g (Ψp i p) := by
    rw [← himg]
    congr 1
    funext i p
    exact (KauffmanSphere.liftPlane_symm_liftPlane g _).symm
  have hsetΨ : bandSet (fun i p => liftPlane g.symm (bm i p)) =
      (bandSet Ψp \ (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' crossBox) ∪
        (fun p => liftPlane g.symm (boxChart q₀ ε η p)) ''
          (oppositeCrossingTangle ∩ crossBox) := by
    rw [himg, hset, image_union, image_sdiff hinjL, ← hbΨ, image_image, image_image]
  have hprojΨ : ∀ i s, vertProj (liftPlane g.symm (bm i (s, 0))) = vertProj (Ψp i (s, 0)) := by
    intro i s
    rw [vertProj_liftPlane, hproj, vertProj_liftPlane]
    exact g.symm_apply_apply _
  -- the new family is gated, with the same window data
  have hgm : IsGated σ (fun i p => liftPlane g.symm (bm i p)) iW tW cW eW :=
    hgp.of_eq_off hσ hΨm (B := (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' crossBox)
      (by
        rintro _ ⟨p, hp, rfl⟩
        exact hroom p hp)
      (fun i s t ht hn => by
        show liftPlane g.symm (bm i (s, t)) = Ψp i (s, t)
        rw [hoff i s t ht fun h => hn ((hmemB _).2 h)]
        exact KauffmanSphere.liftPlane_symm_liftPlane g _)
      (by
        rw [hsetΨ]
        exact union_subset (sdiff_subset.trans subset_union_left)
          ((image_mono inter_subset_right).trans subset_union_right))
      hprojΨ
  -- the diagram with the crossing changed
  obtain ⟨i₁, i₂, θ₁, θ₂, h₁, h₂, hne, -⟩ := hs.exists_crossing
  have hsymm : ∀ i t, g (D i t) = vertProj q₀ → D i t = g.symm (vertProj q₀) := fun i t h => by
    rw [← h]
    exact (g.symm_apply_apply _).symm
  obtain ⟨Dm, hfun, hsw⟩ := D.exists_isOver_switch (p := g.symm (vertProj q₀))
    ⟨i₁, i₂, θ₁, θ₂, hsymm _ _ h₁, hsymm _ _ h₂, hne⟩
  have hDm : ∀ i t, Dm i t = D i t := fun i t => congrFun (congrFun hfun i) t
  have hiff : ∀ i t, D i t ≠ g.symm (vertProj q₀) ↔ g (D i t) ≠ vertProj q₀ := fun i t =>
    not_congr ⟨fun h => by rw [h]; exact g.apply_symm_apply _, hsymm i t⟩
  have hsw' : ∀ i t, Dm.IsOver i t ↔ (D.IsOver i t ↔ g (D i t) ≠ vertProj q₀) := fun i t =>
    (hsw i t).trans (iff_congr Iff.rfl (hiff i t))
  refine ⟨_, hgm, Dm, ⟨fun i t => ?_, fun i j s t hst hne' => ?_⟩, hDm, hsw', ?_, ?_, hsetΨ⟩
  · rw [hDm, hD.1]
    exact (hprojΨ i _).symm
  · have hst' : D i s = D j t := by rw [← hDm, ← hDm, hst]
    have e1 : ∀ j t, coreLink (fun i p => liftPlane g.symm (bm i p)) hgm.band j t 2 =
        coreLink bm hbm j t 2 := fun j t => liftPlane_apply_two _ _
    have e2 : ∀ j t, coreLink (fun i p => liftPlane g (Ψp i p)) hb j t 2 =
        coreLink Ψp hgp.band j t 2 := fun j t => liftPlane_apply_two _ _
    have h := hs.lt_crossingChange_iff hbm hout hin (i := i) (j := j) (s := s) (t := t)
      (congrArg g hst') hne'
    rw [e2, e2, ← hD.2 i j s t hst' hne'] at h
    rw [e1, e1, h]
    exact hsw' i s
  · obtain ⟨i, t₀, c, e, hc, he, h⟩ := hover
    exact ⟨i, t₀, c, e, hc, he, fun t ht s hs' => congrArg (liftPlane g.symm) (h t ht s hs')⟩
  · obtain ⟨i, t₀, c, e, hc, he, h⟩ := hunder
    exact ⟨i, t₀, c, e, hc, he, fun t ht s hs' => congrArg (liftPlane g.symm) (h t ht s hs')⟩

/-- The images of the bands of a family under a map sweep out the image of the set swept out by
the family. -/
theorem bandSet_comp_eq_image {k : ℕ} (b : Fin k → ℝ × ℝ → E3) (f : E3 → E3) :
    bandSet (fun i p => f (b i p)) = f '' bandSet b := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨b i (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩

/-- **The box of a standard crossing meets the bands in full cross-sections.**  If a point of a
cross-section of a band of a family in standard position at a crossing lies in the box of the
crossing, the whole cross-section lies in the box: it is a cross-section of one of the two
strips of the crossing. -/
theorem crossSection_mem_image_crossBox {k : ℕ} {b : Fin k → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram k} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) {i : Fin k} {s t t' : ℝ} (ht : |t| ≤ 1)
    (ht' : |t'| ≤ 1) (h : b i (s, t) ∈ boxChart q₀ ε η '' crossBox) :
    b i (s, t') ∈ boxChart q₀ ε η '' crossBox := by
  have hmem : b i (s, t) ∈ bandSet b ∩ boxChart q₀ ε η '' crossBox := ⟨⟨i, s, t, ht, rfl⟩, h⟩
  rw [hs.inter] at hmem
  obtain ⟨p, ⟨hp, hbox⟩, hpe⟩ := hmem
  have hinj := hb.2.2.2.1
  have hb0 := hbox 0
  have hb1 := hbox 1
  have hsq : ∀ {e : ℝ}, |e| = 1 → e * e = 1 := fun {e} he => by
    rcases (abs_eq zero_le_one).1 he with h1 | h1 <;> rw [h1] <;> norm_num
  have hq : |t' / 4| ≤ 5 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp0, hp2⟩
  · obtain ⟨i₁, t₁, c₁, e₁, -, he₁, h₁⟩ := hs.cross_over
    have hu : 4 * p 1 ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hp1
      constructor <;> linarith [hp1.1, hp1.2]
    have hx : p 0 ∈ Icc (-3 : ℝ) 3 := by
      rw [abs_le] at hb0
      constructor <;> linarith [hb0.1, hb0.2]
    have hstrip : overStrip (p 0, 4 * p 1) = p :=
      KauffmanSphere.ext3 (by simp [overStrip]) (by simp [overStrip]) (by simp [overStrip, hp2])
    have h0 := h₁ (p 0) hx (4 * p 1) hu
    rw [hstrip, hpe] at h0
    have he : |e₁ * (4 * p 1)| ≤ 1 := by
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hu
    obtain ⟨rfl, -, m, hm⟩ := hinj i₁ i _ _ _ _ he ht h0
    have hu' : e₁ * t' ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by rwa [abs_mul, he₁, one_mul])
    have h2 := h₁ (p 0) hx (e₁ * t') hu'
    rw [← mul_assoc, hsq he₁, one_mul] at h2
    have h3 : b i₁ (s, t') = b i₁ (t₁ + c₁ * p 0, t') := by
      rw [hm]
      exact apply_add_int_of_periodic (hb.2.1 i₁) m _ _
    rw [h3, h2]
    refine mem_image_of_mem _ fun j => ?_
    fin_cases j
    · simpa [overStrip] using hb0
    · have e : e₁ * t' / 4 = e₁ * (t' / 4) := by ring
      simpa [overStrip, e, abs_mul, he₁] using hq
    · simpa [overStrip] using (KauffmanSphere.abs_hill_le (p 0)).trans (by norm_num)
  · obtain ⟨i₂, t₂, c₂, e₂, -, he₂, h₂⟩ := hs.cross_under
    have hu : 4 * p 0 ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hp0
      constructor <;> linarith [hp0.1, hp0.2]
    have hx : p 1 ∈ Icc (-3 : ℝ) 3 := by
      rw [abs_le] at hb1
      constructor <;> linarith [hb1.1, hb1.2]
    have hstrip : underStrip (p 1, 4 * p 0) = p :=
      KauffmanSphere.ext3 (by simp [underStrip]) (by simp [underStrip])
        (by simp [underStrip, hp2])
    have h0 := h₂ (p 1) hx (4 * p 0) hu
    rw [hstrip, hpe] at h0
    have he : |e₂ * (4 * p 0)| ≤ 1 := by
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hu
    obtain ⟨rfl, -, m, hm⟩ := hinj i₂ i _ _ _ _ he ht h0
    have hu' : e₂ * t' ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by rwa [abs_mul, he₂, one_mul])
    have h2 := h₂ (p 1) hx (e₂ * t') hu'
    rw [← mul_assoc, hsq he₂, one_mul] at h2
    have h3 : b i₂ (s, t') = b i₂ (t₂ + c₂ * p 1, t') := by
      rw [hm]
      exact apply_add_int_of_periodic (hb.2.1 i₂) m _ _
    rw [h3, h2]
    refine mem_image_of_mem _ fun j => ?_
    fin_cases j
    · have e : e₂ * t' / 4 = e₂ * (t' / 4) := by ring
      simpa [underStrip, e, abs_mul, he₂] using hq
    · simpa [underStrip] using hb1
    · simpa [underStrip] using (KauffmanSphere.abs_hill_le (p 1)).trans (by norm_num)

/-- **A smoothing of a gated family in standard position.**  Let the gated family
`Ψp`, whose cores project onto the plane diagram `D`, be in standard position at a crossing,
seen through the lift of the diffeomorphism `g` of the plane, with the chart `boxChart q₀ ε η`,
both bands of the crossing having their upper side up, and let the box of the chart be carried
back by the lift into the arena, over the disc of radius `5/8`.  Then `Ψp` with the box refilled
by the `0`-smoothing, or by the `∞`-smoothing, is swept out by a gated family, for some window
data, whose cores project onto a plane diagram with fewer crossings than `D`.

Route: `Skein.KauffmanSphere.exists_bands_of_smoothing_of_faceUp` for the family
`liftPlane g ∘ Ψp` gives bands `b'` whose last clause is the window hypothesis of
`Skein.RelKauffmanCylinder.IsGated.exists_of_windows_off` for `Ψ' = liftPlane g.symm ∘ b'` and
`B` the image of the box (it meets the bands of `Ψp` in full cross-sections, those of the two
strips of the crossing).  The diagram:
`Skein.KauffmanSphere.exists_presents_resolve_of_column_aux` with a marking of the diagram
`D.mapDiffeo g` (`Skein.KauffmanSphere.IsStandardCrossing.exists_isMarking`,
`carrier_inter_column`) gives a projection of the cores of `b'` which presents a resolution of
the code, with one crossing less (`Diagram.PD.Presents.numCrossings_eq`,
`Diagram.PD.numCrossings_resolve_add_one`); carry it back by `g.symm`
(`Skein.KauffmanSphere.isProjectionOf_liftPlane`,
`Diagram.PlaneDiagram.crossingNumber_mapDiffeo`). -/
theorem exists_isGated_smoothing (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψp : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hgp : IsGated σ Ψp iW tW cW eW) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink Ψp hgp.band))
    {g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)}
    {q₀ : E3} {ε η : ℝ} {hb : IsBandFamily 𝓘(ℝ, E3) fun i p => liftPlane g (Ψp i p)}
    (hs : IsStandardCrossing (fun i p => liftPlane g (Ψp i p)) hb (D.mapDiffeo g) q₀ ε η)
    (hup : FaceUp (fun i p => liftPlane g (Ψp i p)) (boxChart q₀ ε η))
    (hroom : ∀ p ∈ crossBox, liftPlane g.symm (boxChart q₀ ε η p) ∈ arena ∧
      liftPlane g.symm (boxChart q₀ ε η p) 0 ^ 2 + liftPlane g.symm (boxChart q₀ ε η p) 1 ^ 2 <
        (5 / 8) ^ 2)
    {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (k' : ℕ) (Ψ' : Fin k' → ℝ × ℝ → E3) (iW' : Fin n → Fin k') (tW' cW' eW' : Fin n → ℝ)
      (hg' : IsGated σ Ψ' iW' tW' cW' eW') (D' : PlaneDiagram k'),
      D'.IsProjectionOf (coreLink Ψ' hg'.band) ∧ D'.crossingNumber < D.crossingNumber ∧
      bandSet Ψ' = (bandSet Ψp \ (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' crossBox) ∪
        (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' (T ∩ crossBox) := by
  -- the bands of the smoothing, in the straightened picture
  obtain ⟨k', b', hb', hset, hcar, -, hwin⟩ :=
    KauffmanSphere.exists_bands_of_smoothing_of_faceUp hs hup hT
  have hΨ' : IsBandFamily 𝓘(ℝ, E3) fun i p => liftPlane g.symm (b' i p) :=
    KauffmanSphere.isBandFamily_liftPlane hb' g.symm
  -- the image of the box, carried back
  have hmemB : ∀ x : E3, x ∈ (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' crossBox ↔
      liftPlane g x ∈ boxChart q₀ ε η '' crossBox := by
    intro x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (KauffmanSphere.liftPlane_liftPlane_symm g _).symm⟩
    · rintro ⟨p, hp, h⟩
      refine ⟨p, hp, ?_⟩
      show liftPlane g.symm (boxChart q₀ ε η p) = x
      rw [h, KauffmanSphere.liftPlane_symm_liftPlane]
  have hinjL : Function.Injective (liftPlane g.symm) :=
    Function.LeftInverse.injective (g := liftPlane g)
      (KauffmanSphere.liftPlane_liftPlane_symm g)
  have hbΨ : bandSet Ψp = liftPlane g.symm '' bandSet fun i p => liftPlane g (Ψp i p) := by
    rw [← bandSet_comp_eq_image]
    congr 1
    funext i p
    exact (KauffmanSphere.liftPlane_symm_liftPlane g _).symm
  have hsetΨ : bandSet (fun i p => liftPlane g.symm (b' i p)) =
      (bandSet Ψp \ (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' crossBox) ∪
        (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' (T ∩ crossBox) := by
    rw [bandSet_comp_eq_image, hset, image_union, image_sdiff hinjL, ← hbΨ, image_image,
      image_image]
  -- the new family is gated
  obtain ⟨iW', tW', cW', eW', hg'⟩ := hgp.exists_of_windows_off hσ hΨ'
    (B := (fun p => liftPlane g.symm (boxChart q₀ ε η p)) '' crossBox)
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact hroom p hp)
    (fun i s t t' ht ht' h =>
      (hmemB _).2 (crossSection_mem_image_crossBox hs ht ht' ((hmemB _).1 h)))
    (fun i α β hαβ hmiss => by
      obtain ⟨i', a, w', e, hpos, he, h⟩ := hwin i α β hαβ
        fun s hs t ht hin => hmiss s hs t ht ((hmemB _).2 hin)
      refine ⟨i', a, w', e, hpos, he, fun s hs t ht => ?_⟩
      show liftPlane g.symm (b' i' (a + w' * s, e * t)) = Ψp i (s, t)
      rw [h s hs t ht]
      exact KauffmanSphere.liftPlane_symm_liftPlane g _)
    (by
      rw [hsetΨ]
      exact union_subset (sdiff_subset.trans subset_union_left)
        ((image_mono inter_subset_right).trans subset_union_right))
  -- the diagram of the smoothing
  obtain ⟨P, o, comp, par, c, hm, hc⟩ := hs.exists_isMarking
  obtain ⟨β, hS⟩ : ∃ β : Bool, (C = zeroArcs ∧ β = false) ∨ (C = inftyArcs ∧ β = true) := by
    rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨false, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨true, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨E, o', hE, hpres⟩ := KauffmanSphere.exists_presents_resolve_of_column_aux
    (KauffmanSphere.isProjectionOf_liftPlane hgp.band hD g) hm c hs.pos_fst hs.pos_snd hc
    hs.carrier_inter_column hS hcar
  refine ⟨k', _, iW', tW', cW', eW', hg', E.mapDiffeo g.symm,
    KauffmanSphere.isProjectionOf_liftPlane hb' hE g.symm, ?_, hsetΨ⟩
  rw [PlaneDiagram.crossingNumber_mapDiffeo, ← hpres.numCrossings_eq,
    ← PlaneDiagram.crossingNumber_mapDiffeo D g, ← hm.numCrossings_eq]
  have := P.numCrossings_resolve_add_one c β
  omega

end RelKauffmanCylinder

end Skein
