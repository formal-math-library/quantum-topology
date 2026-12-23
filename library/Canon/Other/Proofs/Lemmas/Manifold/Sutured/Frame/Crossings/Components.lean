import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Arcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SmallWidths
import Canon.Other.Proofs.Lemmas.Topology.ComponentsPartition
import Canon.Other.Proofs.Lemmas.Topology.CutComponents
import Canon.Other.Proofs.Lemmas.Topology.SuperlevelComponents

/-!
# The pieces of a disc under a thin cut

A disc of a frame falls, under a cut of small width, into as many pieces as regions into which the
arcs of the sheet cut it, which are one more than the arcs.

## Main results

* `Canon.Sutured.Frame.eventually_ncard_pieces`
* `Canon.Sutured.Frame.eventually_ncard_pieces_side`
* `Canon.Sutured.Frame.eventually_isPreconnected_region`
* `Canon.Sutured.Frame.exists_function_arc`
* `Canon.Sutured.Frame.exists_preconnected_side`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

section Subspace

variable {X : Type*} [TopologicalSpace X] {D S : Set X}

/-- A preconnected part of a subspace is preconnected there. -/
private theorem isPreconnected_preimage_val (hS : S ⊆ D) (h : IsPreconnected S) :
    IsPreconnected ((↑) ⁻¹' S : Set D) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hS]
  exact h

/-- The components of a trace on a subspace are those of the trace. -/
private theorem image_connectedComponentIn_val {T : Set X} {z : D} (hz : (z : X) ∈ T) :
    (↑) '' connectedComponentIn ((↑) ⁻¹' T : Set D) z = connectedComponentIn (D ∩ T) z := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · refine (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.2, (connectedComponentIn_subset ((↑) ⁻¹' T : Set D) z hw :)⟩
  · have hs := connectedComponentIn_subset (D ∩ T) (z : X)
    exact ⟨⟨y, (hs hy).1⟩, (isPreconnected_preimage_val (hs.trans inter_subset_left)
      isPreconnected_connectedComponentIn).subset_connectedComponentIn
        (show (z : X) ∈ connectedComponentIn (D ∩ T) z from mem_connectedComponentIn ⟨z.2, hz⟩)
        (fun w hw => (hs hw).2) hy, rfl⟩

/-- The set of components of a trace on a subspace. -/
private theorem image_components_val (T : Set X) :
    image (↑) '' (connectedComponentIn ((↑) ⁻¹' T : Set D) '' ((↑) ⁻¹' T : Set D)) =
      connectedComponentIn (D ∩ T) '' (D ∩ T) := by
  ext C
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, ⟨z.2, hz⟩, (image_connectedComponentIn_val hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, mem_image_of_mem _ (show (⟨z, hz.1⟩ : D) ∈ (↑) ⁻¹' T from hz.2),
      image_connectedComponentIn_val (z := ⟨z, hz.1⟩) hz.2⟩

/-- A box that reads a part of a subspace as a convex set. -/
private theorem trace_of_box {V : Type*} [TopologicalSpace V] {G : X → V} {W : Set X} {C : Set V}
    {p : X → Prop} {x : D} (hpre : IsPreconnected (W ∩ G ⁻¹' C))
    (hcl : (x : X) ∈ closure (W ∩ G ⁻¹' C)) (hiff : ∀ y ∈ W, y ∈ D ∧ p y ↔ G y ∈ C) :
    IsPreconnected ((↑) ⁻¹' W ∩ {z : D | p z}) ∧ x ∈ closure {z : D | p z} := by
  have h : W ∩ G ⁻¹' C ⊆ D := fun y hy => ((hiff y hy.1).2 hy.2).1
  have heq : ((↑) ⁻¹' (W ∩ G ⁻¹' C) : Set D) = (↑) ⁻¹' W ∩ {z : D | p z} := by
    ext z
    exact ⟨fun hz => ⟨hz.1, ((hiff _ hz.1).2 hz.2).2⟩,
      fun hz => ⟨hz.1, (hiff _ hz.1).1 ⟨z.2, hz.2⟩⟩⟩
  refine ⟨heq ▸ isPreconnected_preimage_val h hpre, closure_mono
    (inter_subset_right (s := ((↑) ⁻¹' W : Set D))) ?_⟩
  rw [closure_subtype, ← heq, Subtype.image_preimage_coe, inter_eq_right.2 h]
  exact hcl

end Subspace

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {O : Set N} {P : Piece N} (F : Frame O P) {φ : N → ℂ} {D : Set N}
  (hφ : P.IsSheet φ) (hD : D ∈ F.discs)

omit [T2Space N] in
include hD in
/-- Off the sheet the open part of a disc is connected near each point and comes near it. -/
private theorem exists_nhds_off (hφc : Continuous φ) (x : D) (hx : φ x ≠ 1) :
    ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ {z : D | 0 < P.height z ∧ φ z ≠ 1}) ∧
      x ∈ closure {z : D | 0 < P.height z ∧ φ z ≠ 1} := by
  have hh := P.isCompactSide.contMDiff
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hxs := F.subset_discSet hD x.2
  have hne : ∀ᶠ y in 𝓝 (x : N), φ y ≠ 1 := hφc.continuousAt.eventually_ne hx
  have hdx : (F.disc x).im = 0 := by simp [show F.disc x = 1 from hxs.2]
  rcases hxs.1.1.eq_or_lt with h0 | hpos
  swap
  · obtain ⟨W, hW, hxW, hWU, hconn, -⟩ := F.exists_disc_box hxs
      ((continuousAt_const.eventually_lt hh.continuous.continuousAt hpos).and hne)
    refine ⟨(↑) ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW),
      ?_, subset_closure ⟨hpos, hx⟩⟩
    have heq : W ∩ discSet P F.core F.disc = W ∩ D := by
      refine Subset.antisymm (fun y hy => ⟨hy.1, ?_⟩)
        (inter_subset_inter_right _ (F.subset_discSet hD))
      rw [← F.eq_of_mem_discs hD x.2]
      exact hconn.subset_connectedComponentIn ⟨hxW, hxs⟩ inter_subset_right hy
    convert isPreconnected_preimage_val (D := D) inter_subset_right (heq ▸ hconn) using 1
    ext z
    exact ⟨fun h => ⟨h.1, z.2⟩, fun h => ⟨h.1, hWU h.1⟩⟩
  have hev := (F.eventually_mem_iff hD x.2).and hne
  by_cases hk : ∃ i, F.core i x = 0
  · obtain ⟨i, hi⟩ := hk
    have huniq : ∀ j, F.core j x = 0 → j = i := fun j hj => by
      by_contra h
      exact (F.disjoint h).le_bot ⟨hj.ge, hi.ge⟩
    obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
      (hh.prodMk_space ((F.isStage i).isCompactSide.contMDiff.prodMk_space hd))
      (F.transverse_mouth i x hxs h0.symm hi) hev
    have hC : Convex ℝ (Ioi (0 : ℝ) ×ˢ Iic (0 : ℝ) ×ˢ ({0} : Set ℝ)) :=
      (convex_Ioi 0).prod ((convex_Iic 0).prod (convex_singleton 0))
    obtain ⟨hpre, hcl⟩ := hbox _ hC
    refine ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW),
      trace_of_box (p := fun y => 0 < P.height y ∧ φ y ≠ 1) hpre (hcl x hxW ?_) fun y hy => ?_⟩
    · simp [closure_prod_eq, ← h0, hi, hdx]
    · rw [(hWU hy).1]
      simp only [mem_prod, mem_Ioi, mem_Iic, mem_singleton_iff]
      exact ⟨fun h => ⟨h.2.1, h.1.2.1 i hi, h.1.2.2⟩,
        fun h => ⟨⟨h.1.le, fun j hj => huniq j hj ▸ h.2.1, h.2.2⟩, h.1, (hWU hy).2⟩⟩
  · push Not at hk
    obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box (hh.prodMk_space hd)
      (F.transverse_edge x hxs h0.symm) hev
    have hC : Convex ℝ (Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ)) := (convex_Ioi 0).prod (convex_singleton 0)
    obtain ⟨hpre, hcl⟩ := hbox _ hC
    refine ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW),
      trace_of_box (p := fun y => 0 < P.height y ∧ φ y ≠ 1) hpre (hcl x hxW ?_) fun y hy => ?_⟩
    · simp [closure_prod_eq, ← h0, hdx]
    · rw [(hWU hy).1]
      simp only [mem_prod, mem_Ioi, mem_singleton_iff]
      exact ⟨fun h => ⟨h.2.1, h.1.2.2⟩,
        fun h => ⟨⟨h.1.le, fun j hj => absurd hj (hk j), h.2⟩, h.1, (hWU hy).2⟩⟩

variable (hcores : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1)
  (htr : ∀ x ∈ D, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
    (fun y => ((φ y).im, (F.disc y).im)) x))
  (hedge : ∀ x ∈ D, P.height x = 0 → φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
include hφ hD hcores htr hedge

omit [T2Space N] in
/-- At the sheet the open part of a disc has one side of each sign. -/
private theorem exists_nhds_on (x : D) (hx : φ x = 1) :
    ∃ W ∈ 𝓝 x, W ⊆ {z : D | 0 < (φ z).re} ∧ ∀ s : ℝ, s ≠ 0 →
      IsPreconnected (W ∩ {z : D | 0 < P.height z ∧ φ z ≠ 1} ∩ {z | 0 < s * (φ z).im}) ∧
      x ∈ closure ({z : D | 0 < P.height z ∧ φ z ≠ 1} ∩ {z | 0 < s * (φ z).im}) := by
  have hh := P.isCompactSide.contMDiff
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hxs := F.subset_discSet hD x.2
  have hdx : (F.disc x).im = 0 := by simp [show F.disc x = 1 from hxs.2]
  have hev : ∀ᶠ y in 𝓝 (x : N),
      (y ∈ D ↔ 0 ≤ P.height y ∧ (F.disc y).im = 0) ∧ 0 < (φ y).re :=
    (F.eventually_mem_iff_of_core_neg hD x.2 fun i =>
      F.core_neg_of_eq_one hD x.2 hx hcores i).and
      (continuousAt_const.eventually_lt
        (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt (by simp [hx]))
  have hside : ∀ s : ℝ, s ≠ 0 →
      Convex ℝ {a : ℝ | 0 < s * a} ∧ (0 : ℝ) ∈ closure {a : ℝ | 0 < s * a} := fun s hs => by
    refine ⟨(convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s), ?_⟩
    refine mem_closure_of_tendsto (f := fun t => t * s) (b := 𝓝[>] (0 : ℝ))
      (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul s)).mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show 0 < s * (t * s)
    nlinarith [mul_pos ht (mul_self_pos.2 hs)]
  have hv : ∀ {s : ℝ} {y : N}, 0 < s * (φ y).im → φ y ≠ 1 := fun h e => by simp [e] at h
  rcases hxs.1.1.eq_or_lt with h0 | hpos
  · obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
      (hh.prodMk_space (hφ.contMDiff_im.prodMk_space hd)) (hedge x x.2 h0.symm hx) hev
    refine ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW),
      fun z hz => (hWU hz).2, fun s hs => ?_⟩
    have hC : Convex ℝ (Ioi (0 : ℝ) ×ˢ {a : ℝ | 0 < s * a} ×ˢ ({0} : Set ℝ)) :=
      (convex_Ioi 0).prod ((hside s hs).1.prod (convex_singleton 0))
    obtain ⟨hpre, hcl⟩ := hbox _ hC
    rw [inter_assoc]
    refine trace_of_box (p := fun y => (0 < P.height y ∧ φ y ≠ 1) ∧ 0 < s * (φ y).im) hpre
      (hcl x hxW ?_) fun y hy => ?_
    · simp [closure_prod_eq, ← h0, hdx, hx, (hside s hs).2]
    · rw [(hWU hy).1]
      simp only [mem_prod, mem_Ioi, mem_singleton_iff]
      exact ⟨fun h => ⟨h.2.1.1, h.2.2, h.1.2⟩,
        fun h => ⟨⟨h.1.le, h.2.2⟩, ⟨h.1, hv h.2.1⟩, h.2.1⟩⟩
  · obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
      (hφ.contMDiff_im.prodMk_space hd) (htr x x.2 hx)
      (hev.and (continuousAt_const.eventually_lt hh.continuous.continuousAt hpos))
    refine ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW),
      fun z hz => (hWU hz).1.2, fun s hs => ?_⟩
    obtain ⟨hpre, hcl⟩ := hbox _ ((hside s hs).1.prod (convex_singleton (0 : ℝ)))
    rw [inter_assoc]
    refine trace_of_box (p := fun y => (0 < P.height y ∧ φ y ≠ 1) ∧ 0 < s * (φ y).im) hpre
      (hcl x hxW ?_) fun y hy => ?_
    · simp [closure_prod_eq, hdx, hx, (hside s hs).2]
    · rw [(hWU hy).1.1]
      simp only [mem_prod, mem_singleton_iff]
      exact ⟨fun h => ⟨h.2.2, h.1.2⟩,
        fun h => ⟨⟨(hWU hy).2.le, h.2⟩, ⟨(hWU hy).2, hv h.1⟩, h.1⟩⟩

omit [T2Space N] in
/-- Near the edge and the sheet the product of gauge and height grows along the discs. -/
private theorem exists_increasing :
    ∃ ε > 0, ∀ x : D, 0 < Piece.cutGauge φ x * P.height x → Piece.cutGauge φ x * P.height x < ε →
      ∃ t : Set D, IsPreconnected t ∧ x ∈ t ∧
        (∀ z ∈ t, Piece.cutGauge φ x * P.height x ≤ Piece.cutGauge φ z * P.height z) ∧
        ∃ z ∈ t, Piece.cutGauge φ x * P.height x < Piece.cutGauge φ z * P.height z := by
  set u : N → ℝ := fun y => Piece.cutGauge φ y * P.height y
  have hh := P.isCompactSide.contMDiff
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := by
    have : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq (z - 1) := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact (this.contMDiff.comp hφ.contMDiff).mul hh
  have hDc := F.isCompact_of_mem_discs hD
  have hDs := F.subset_discSet hD
  have h₁ := eventually_surjective_cutGauge_mul hφ.contMDiff hφ.norm_eq_one hd hDc
    (fun x hx => (hDs hx).1.1) (fun x hx h _ => F.transverse_edge x (hDs hx) h)
    (fun x hx _ h => htr x hx h) (fun x hx h h' => hedge x hx h h')
  have h₂ : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ D ∩ {y | F.core i y = 0}, u x = δ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (u y, F.core i y, (F.disc y).im)) x) := fun i =>
    eventually_surjective_cutGauge_mul hφ.contMDiff hφ.norm_eq_one
      ((F.isStage i).isCompactSide.contMDiff.prodMk_space hd)
      (hDc.inter_right (isClosed_eq (F.continuous_core i) continuous_const))
      (fun x hx => (hDs hx.1).1.1) (fun x hx h _ => F.transverse_mouth i x (hDs hx.1) h hx.2)
      (fun x hx _ h => absurd h (hcores i x (hDs hx.1).1.1 hx.2.ge))
      (fun x hx _ h => absurd h (hcores i x (hDs hx.1).1.1 hx.2.ge))
  obtain ⟨ε, hε, hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h₁.and (eventually_all.2 h₂))
  refine ⟨ε, hε, fun x hx0 hxε => ?_⟩
  obtain ⟨hs₁, hs₂⟩ := hgood ⟨hx0, hxε⟩
  have hdx : (F.disc x).im = 0 := by simp [show F.disc x = 1 from (hDs x.2).2]
  have hpos : 0 < P.height x := pos_of_mul_pos_right hx0 (Complex.normSq_nonneg _)
  have hev := (F.eventually_mem_iff hD x.2).and
    (continuousAt_const.eventually_lt hh.continuous.continuousAt hpos)
  -- a box with a product of the levels from `u x` upwards
  suffices key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (H : N → V) (B : Set V),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × V) ∞ (fun y => (u y, H y)) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (u y, H y)) x) →
      Convex ℝ B → H x ∈ B →
      (∀ᶠ y in 𝓝 (x : N), y ∈ D ↔ H y ∈ B) →
      ∃ t : Set D, IsPreconnected t ∧ x ∈ t ∧ (∀ z ∈ t, u x ≤ u z) ∧ ∃ z ∈ t, u x < u z by
    by_cases hk : ∃ i, F.core i x = 0
    · obtain ⟨i, hi⟩ := hk
      have huniq : ∀ j, F.core j x = 0 → j = i := fun j hj => by
        by_contra h
        exact (F.disjoint h).le_bot ⟨hj.ge, hi.ge⟩
      refine key (fun y => (F.core i y, (F.disc y).im)) (Iic 0 ×ˢ {0})
        (hu.prodMk_space ((F.isStage i).isCompactSide.contMDiff.prodMk_space hd))
        (hs₂ i x ⟨x.2, hi⟩ rfl) ((convex_Iic 0).prod (convex_singleton 0))
        (by simp [hi, hdx]) (hev.mono fun y hy => hy.1.trans ?_)
      simp only [mem_prod, mem_Iic, mem_singleton_iff]
      exact ⟨fun h => ⟨h.2.1 i hi, h.2.2⟩,
        fun h => ⟨hy.2.le, fun j hj => huniq j hj ▸ h.1, h.2⟩⟩
    · push Not at hk
      refine key (fun y => (F.disc y).im) {0} (hu.prodMk_space hd) (hs₁ x x.2 rfl)
        (convex_singleton 0) hdx (hev.mono fun y hy => hy.1.trans ?_)
      exact ⟨fun h => h.2.2, fun h => ⟨hy.2.le, fun j hj => absurd hj (hk j), h⟩⟩
  intro V _ _ H B hG hsurj hB hxB hiff
  obtain ⟨W, -, hxW, hWU, himg, -, hbox⟩ := exists_submersion_box hG hsurj hiff
  refine ⟨(↑) ⁻¹' (W ∩ (fun y => (u y, H y)) ⁻¹' (Ici (u x) ×ˢ B)),
    isPreconnected_preimage_val (fun y hy => (hWU hy.1).2 hy.2.2)
      (hbox _ ((convex_Ici _).prod hB)).1,
    ⟨hxW, mem_Ici.2 le_rfl, hxB⟩, fun z hz => hz.2.1, ?_⟩
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), (u x + r, H x) ∈ (fun y => (u y, H y)) '' W :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((((continuous_const (y := u x)).add continuous_id).prodMk continuous_const).tendsto' 0
        (u x, H x) (by simp) |>.eventually (himg.mem_nhds ⟨x, hxW, rfl⟩))
  obtain ⟨r, ⟨z, hzW, hz⟩, hr⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hzu : u z = u x + r := congrArg Prod.fst hz
  have hzB : H z ∈ B := (show H z = H x from congrArg Prod.snd hz) ▸ hxB
  exact ⟨⟨z, (hWU hzW).2 hzB⟩, ⟨hzW, mem_Ici.2 (by linarith [show (0 : ℝ) < r from hr]), hzB⟩,
    show u x < u z by linarith [show (0 : ℝ) < r from hr]⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] hφ hcores htr hedge in
include hD in
/-- A disc is compact, simply connected and locally path connected. -/
private theorem disc_spaces :
    CompactSpace D ∧ SimplyConnectedSpace D ∧ LocallyPathConnectedSpace D := by
  obtain ⟨z₀, hz₀, hDz⟩ := id hD
  obtain ⟨e⟩ : Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) := hDz ▸ F.isDisc z₀ hz₀
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := by
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    infer_instance
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  exact ⟨isCompact_iff_compactSpace.1 (F.isCompact_of_mem_discs hD),
    e.toHomotopyEquiv.simplyConnectedSpace, e.isOpenEmbedding.locallyPathConnectedSpace⟩

/-- The arcs cut a disc as two-sided sets with the open part of the disc off them beside. -/
private theorem cut_data :
    let A : ↥(connectedComponentIn (D ∩ φ ⁻¹' {1}) '' (D ∩ φ ⁻¹' {1})) → Set D :=
      fun C => (↑) ⁻¹' (C : Set N)
    let M : Set D := {z | 0 < P.height z ∧ φ z ≠ 1}
    (∀ C, IsConnected (A C)) ∧ (∀ C, IsClosed (A C)) ∧ Pairwise (Disjoint on A) ∧
      {z : D | 0 < (φ z).re} ∩ {z | (φ z).im = 0} = ⋃ C, A C ∧ Disjoint M (⋃ C, A C) ∧
      (∀ x ∉ ⋃ C, A C, ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ M) ∧ x ∈ closure M) ∧
      (∀ x ∈ ⋃ C, A C, ∃ W ∈ 𝓝 x, W ⊆ {z : D | 0 < (φ z).re} ∧ ∀ s : ℝ, s ≠ 0 →
        IsPreconnected (W ∩ M ∩ {z | 0 < s * (φ z).im}) ∧
          x ∈ closure (M ∩ {z | 0 < s * (φ z).im})) ∧
      M = {z : D | 0 < Piece.cutGauge φ z * P.height z} := by
  intro A M
  have hA : ∀ z : D, z ∈ ⋃ C, A C ↔ φ z = 1 := by
    intro z
    simp only [mem_iUnion, A, mem_preimage]
    refine ⟨fun ⟨⟨_, w, hw, rfl⟩, h⟩ => (connectedComponentIn_subset _ _ h).2,
      fun h => ⟨⟨_, mem_image_of_mem _ (⟨z.2, h⟩ : (z : N) ∈ D ∩ φ ⁻¹' {1})⟩,
        mem_connectedComponentIn ⟨z.2, h⟩⟩⟩
  have hZc : IsClosed (D ∩ φ ⁻¹' {1}) :=
    (F.isCompact_of_mem_discs hD).isClosed.inter
      (isClosed_singleton.preimage hφ.contMDiff.continuous)
  refine ⟨fun C => ?_, fun C => ?_, fun C C' hne => disjoint_left.2 fun z h h' => hne ?_, ?_,
    disjoint_left.2 fun z hz hzA => hz.2 ((hA z).1 hzA),
    fun x hx => exists_nhds_off F hD hφ.contMDiff.continuous x fun e => hx ((hA x).2 e),
    fun x hx => exists_nhds_on F hφ hD hcores htr hedge x ((hA x).1 hx), ?_⟩
  · obtain ⟨_, w, hw, rfl⟩ := C
    exact ⟨⟨⟨w, hw.1⟩, mem_connectedComponentIn hw⟩, isPreconnected_preimage_val
      ((connectedComponentIn_subset _ _).trans inter_subset_left)
      isPreconnected_connectedComponentIn⟩
  · obtain ⟨_, w, hw, rfl⟩ := C
    refine IsClosed.preimage continuous_subtype_val ?_
    show IsClosed (connectedComponentIn (D ∩ φ ⁻¹' {1}) w)
    rw [connectedComponentIn_eq_image hw]
    exact hZc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · obtain ⟨_, w, hw, rfl⟩ := C
    obtain ⟨_, w', hw', rfl⟩ := C'
    exact Subtype.ext ((connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm)
  · ext z
    rw [hA]
    refine ⟨fun h => hφ.eq_one_of_im_eq_zero (F.subset_discSet hD z.2).1.1 h.2 ?_,
      fun h => ⟨by simp [h], by simp [h]⟩⟩
    exact h.1.out.le
  · ext z
    simp only [M, mem_ofPred_eq, Piece.cutGauge]
    exact ⟨fun h => mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 h.2)) h.1, fun h =>
      ⟨pos_of_mul_pos_right h (Complex.normSq_nonneg _), fun e => by simp [e] at h⟩⟩

/-- A cut of small width leaves one piece of a disc more than the sheet has arcs on it. -/
theorem eventually_ncard_pieces :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (connectedComponentIn (D ∩ {y | 0 ≤ P.cutHeight φ δ y}) ''
        (D ∩ {y | 0 ≤ P.cutHeight φ δ y})).Finite ∧
      (connectedComponentIn (D ∩ {y | 0 ≤ P.cutHeight φ δ y}) ''
        (D ∩ {y | 0 ≤ P.cutHeight φ δ y})).ncard =
        (connectedComponentIn (D ∩ φ ⁻¹' {1}) '' (D ∩ φ ⁻¹' {1})).ncard + 1 := by
  obtain ⟨_, _, _⟩ := disc_spaces F hD
  have := (finite_arcs F hφ hD hcores htr hedge).fintype
  have hu : Continuous fun z : D => Piece.cutGauge φ z * P.height z :=
    (((Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).mul
      P.isCompactSide.contMDiff.continuous).comp continuous_subtype_val :)
  obtain ⟨hconn, hclosed, hdisj, hzero, hMd, hoff, hon, hMu⟩ :=
    cut_data F hφ hD hcores htr hedge
  have hcount := ncard_components_cut hconn hclosed hdisj
    ((Complex.continuous_im.comp hφ.contMDiff.continuous).comp continuous_subtype_val)
    (isOpen_lt continuous_const
      ((Complex.continuous_re.comp hφ.contMDiff.continuous).comp continuous_subtype_val))
    hzero hMd hoff hon
  obtain ⟨ε, hε, hinc⟩ := exists_increasing F hφ hD hcores htr hedge
  filter_upwards [eventually_ncard_superlevel_components hu
    (hMu ▸ finite_components_cut hzero hMd hoff hon) hε hinc] with δ hδ
  rw [← hMu, hcount] at hδ
  have hset : ((↑) ⁻¹' {y | 0 ≤ P.cutHeight φ δ y} : Set D) =
      {z : D | δ ≤ Piece.cutGauge φ z * P.height z} := by
    ext z
    simp [Piece.cutHeight]
  rw [← image_components_val {y | 0 ≤ P.cutHeight φ δ y}, hset]
  refine ⟨hδ.1.image _, ?_⟩
  rw [(image_injective.2 Subtype.val_injective).injOn.ncard_image, hδ.2,
    Fintype.card_eq_nat_card, Nat.card_coe_set_eq]

/-- On either side of an arc of the sheet a cut of small width leaves one piece of a disc more
than there are arcs. -/
theorem eventually_ncard_pieces_side {a y : N} (ha : a ∈ D ∩ φ ⁻¹' {1})
    (hy : y ∈ D \ connectedComponentIn (D ∩ φ ⁻¹' {1}) a) :
    let Y := connectedComponentIn (D \ connectedComponentIn (D ∩ φ ⁻¹' {1}) a) y
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      {E ∈ connectedComponentIn (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) ''
        (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) | E ⊆ Y}.Finite ∧
      {E ∈ connectedComponentIn (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) ''
        (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) | E ⊆ Y}.ncard =
        {C ∈ connectedComponentIn (D ∩ φ ⁻¹' {1}) '' (D ∩ φ ⁻¹' {1}) | C ⊆ Y}.ncard + 1 := by
  classical
  intro Y
  obtain ⟨_, _, _⟩ := disc_spaces F hD
  set Z := D ∩ φ ⁻¹' {1}
  have := (finite_arcs F hφ hD hcores htr hedge).fintype
  have hu : Continuous fun z : D => Piece.cutGauge φ z * P.height z :=
    (((Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).mul
      P.isCompactSide.contMDiff.continuous).comp continuous_subtype_val :)
  obtain ⟨hconn, hclosed, hdisj, hzero, hMd, hoff, hon, hMu⟩ :=
    cut_data F hφ hD hcores htr hedge
  set i : ↥(connectedComponentIn Z '' Z) := ⟨_, mem_image_of_mem _ ha⟩
  set B : Set D := ((↑) ⁻¹' (i : Set N))ᶜ
  set Ys := connectedComponentIn B ⟨y, hy.1⟩
  have hYs : (↑) '' Ys = Y := image_connectedComponentIn_val (D := D) (T := (i : Set N)ᶜ) hy.2
  have hBo : IsOpen B := (hclosed i).isOpen_compl
  have hMB : {z : D | 0 < Piece.cutGauge φ z * P.height z} ⊆ B := fun z hz hzA =>
    disjoint_left.1 hMd (hMu.symm.subset hz) (mem_iUnion.2 ⟨i, hzA⟩)
  have hpart : ∀ {S : Set D}, IsPreconnected S → S ⊆ B → ∀ x ∈ S, x ∈ Ys → S ⊆ Ys := by
    intro S hS hSB x hxS hx
    rw [show Ys = connectedComponentIn B x from connectedComponentIn_eq hx]
    exact hS.subset_connectedComponentIn hxS hSB
  have hcount := ncard_components_cut_side hconn hclosed hdisj
    ((Complex.continuous_im.comp hφ.contMDiff.continuous).comp continuous_subtype_val)
    (isOpen_lt continuous_const
      ((Complex.continuous_re.comp hφ.contMDiff.continuous).comp continuous_subtype_val))
    hzero hMd hoff hon i (y := ⟨y, hy.1⟩) hy.2
  -- the gauged height on the side of `y` alone
  set u : D → ℝ := fun z => if z ∈ Ys then Piece.cutGauge φ z * P.height z else 0
  have huc : Continuous u := by
    refine Continuous.if (fun z hz => ?_) hu continuous_const
    have hzB : z ∉ B := fun hzB => by
      have hzY : z ∉ Ys := (hBo.connectedComponentIn.frontier_eq.subset hz).2
      obtain ⟨w, hw, hwY⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _
        hBo.connectedComponentIn (mem_connectedComponentIn hzB)
      exact hzY (((connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwY).symm).subset
        (mem_connectedComponentIn hzB))
    have hzi : (z : N) ∈ (i : Set N) := not_not.1 hzB
    simp [Piece.cutGauge, show φ z = 1 from (connectedComponentIn_subset _ _ hzi).2]
  have hlevel : ∀ {r : ℝ}, 0 < r → {z | r ≤ u z} =
      {z : D | r ≤ Piece.cutGauge φ z * P.height z} ∩ Ys := fun {r} hr => by
    ext z
    by_cases hz : z ∈ Ys <;> simp [u, hz, hr.not_ge]
  have hposset : {z | 0 < u z} = {z : D | 0 < Piece.cutGauge φ z * P.height z} ∩ Ys := by
    ext z
    by_cases hz : z ∈ Ys <;> simp [u, hz]
  have hcomps : ∀ {C : Set D}, C ⊆ B → connectedComponentIn (C ∩ Ys) '' (C ∩ Ys) =
      {E ∈ connectedComponentIn C '' C | E ⊆ Ys} := fun hC =>
    image_connectedComponentIn_inter_component fun z _ =>
      (connectedComponentIn_subset _ _).trans hC
  rw [← hMu] at hposset
  have hfin : (connectedComponentIn {z | 0 < u z} '' {z | 0 < u z}).Finite := by
    rw [hposset, hcomps (hMu ▸ hMB)]
    exact (finite_components_cut hzero hMd hoff hon).subset fun E hE => hE.1
  obtain ⟨ε, hε, hinc⟩ := exists_increasing F hφ hD hcores htr hedge
  have hinc' : ∀ x, 0 < u x → u x < ε → ∃ t, IsPreconnected t ∧ x ∈ t ∧
      (∀ z ∈ t, u x ≤ u z) ∧ ∃ z ∈ t, u x < u z := fun x hx hxε => by
    have hxY : x ∈ Ys := by_contra fun h => by simp [u, h] at hx
    simp only [u, if_pos hxY] at hx hxε ⊢
    obtain ⟨t, ht, hxt, hge, z, hz, hgt⟩ := hinc x hx hxε
    have htY := hpart ht (fun w hw => hMB (hx.trans_le (hge w hw))) x hxt hxY
    exact ⟨t, ht, hxt, fun w hw => by rw [if_pos (htY hw)]; exact hge w hw,
      z, hz, by rw [if_pos (htY hz)]; exact hgt⟩
  have himage : ∀ S : Set (Set D), (image (↑)) '' {E ∈ S | E ⊆ Ys} =
      {E ∈ (image (↑)) '' S | E ⊆ Y} := fun S => by
    ext E
    constructor
    · rintro ⟨E, ⟨hE, hEY⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hE, hYs ▸ image_mono hEY⟩
    · rintro ⟨⟨E, hE, rfl⟩, hEY⟩
      exact ⟨E, ⟨hE, (image_subset_image_iff Subtype.val_injective).1 (hYs.symm ▸ hEY)⟩, rfl⟩
  filter_upwards [eventually_ncard_superlevel_components huc hfin hε hinc',
    self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
  rw [hposset, hcomps (hMu ▸ hMB), hcount, hlevel hδ0,
    hcomps (C := {z : D | δ ≤ Piece.cutGauge φ z * P.height z})
      fun z hz => hMB (hδ0.trans_le hz)] at hδ
  have hset : ((↑) ⁻¹' {z | 0 ≤ P.cutHeight φ δ z} : Set D) =
      {z : D | δ ≤ Piece.cutGauge φ z * P.height z} := by
    ext z
    simp [Piece.cutHeight]
  rw [← image_components_val {z | 0 ≤ P.cutHeight φ δ z}, hset, ← himage]
  refine ⟨hδ.1.image _, ?_⟩
  rw [(image_injective.2 Subtype.val_injective).injOn.ncard_image, hδ.2, add_left_inj,
    ← ncard_image_of_injective _ Subtype.val_injective]
  refine congrArg Set.ncard (Subset.antisymm ?_ fun C hC => ?_)
  · rintro _ ⟨C, hC, rfl⟩
    refine ⟨C.2, fun z hz => ?_⟩
    obtain ⟨w, hw, hwC⟩ := C.2
    have hzD : z ∈ D := (connectedComponentIn_subset Z w (hwC.symm.subset hz)).1
    exact hYs.subset ⟨⟨z, hzD⟩, hC hz, rfl⟩
  · exact ⟨⟨C, hC.1⟩, fun z hz => by
      obtain ⟨w, hw, hwz⟩ := hYs.symm.subset (hC.2 hz)
      exact Subtype.ext hwz ▸ hw, rfl⟩

/-- At small width the part of a cut in a region of a disc off the sheet is connected, and these
regions are finitely many. -/
theorem eventually_isPreconnected_region :
    (connectedComponentIn (D \ φ ⁻¹' {1}) '' (D \ φ ⁻¹' {1})).Finite ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ D \ φ ⁻¹' {1},
      IsPreconnected (connectedComponentIn (D \ φ ⁻¹' {1}) y ∩ {z | 0 ≤ P.cutHeight φ δ z}) := by
  classical
  obtain ⟨_, _, _⟩ := disc_spaces F hD
  have := (finite_arcs F hφ hD hcores htr hedge).fintype
  have hu : Continuous fun z : D => Piece.cutGauge φ z * P.height z :=
    (((Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).mul
      P.isCompactSide.contMDiff.continuous).comp continuous_subtype_val :)
  obtain ⟨-, -, -, hzero, hMd, hoff, hon, hMu⟩ := cut_data F hφ hD hcores htr hedge
  set M : Set D := {z | 0 < P.height z ∧ φ z ≠ 1}
  set B : Set D := (↑) ⁻¹' (φ ⁻¹' {1})ᶜ
  have hBo : IsOpen B := (isClosed_singleton.preimage
    hφ.contMDiff.continuous).isOpen_compl.preimage continuous_subtype_val
  have hMB : M ⊆ B := fun z hz => hz.2
  have hnear : ∀ x ∈ B, ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ M) ∧ x ∈ closure M := fun x hx =>
    exists_nhds_off F hD hφ.contMDiff.continuous x hx
  -- each region is one component of the cut of width zero
  have hconn : ∀ y ∈ B, IsPreconnected (connectedComponentIn B y ∩ M) := by
    intro y _
    set Y := connectedComponentIn B y
    have hYo : IsOpen Y := hBo.connectedComponentIn
    intro U V hU hV hcov ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
    by_contra hno
    have hclos : Y ⊆ closure (Y ∩ M ∩ U) ∪ closure (Y ∩ M ∩ V) := by
      intro x hx
      rw [← closure_union]
      refine closure_mono ?_ (hYo.inter_closure ⟨hx,
        (hnear x (connectedComponentIn_subset _ _ hx)).elim fun _ h => h.2.2⟩)
      exact fun z hz => (hcov hz).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
    obtain ⟨x, hx, hxU, hxV⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
      isClosed_closure isClosed_closure hclos ⟨a, ha.1, subset_closure ⟨ha, haU⟩⟩
      ⟨b, hb.1, subset_closure ⟨hb, hbV⟩⟩
    obtain ⟨W, hW, hWM, -⟩ := hnear x (connectedComponentIn_subset _ _ hx)
    obtain ⟨c, hcW, hc, hcU⟩ := mem_closure_iff_nhds.1 hxU W hW
    obtain ⟨e, heW, he, heV⟩ := mem_closure_iff_nhds.1 hxV W hW
    have hWY : W ∩ M ⊆ Y := by
      rw [show Y = connectedComponentIn B c from connectedComponentIn_eq hc.1]
      exact hWM.subset_connectedComponentIn ⟨hcW, hc.2⟩ (inter_subset_right.trans hMB)
    obtain ⟨z, hz, hzUV⟩ := hWM U V hU hV (fun z hz => hcov ⟨hWY hz, hz.2⟩)
      ⟨c, ⟨hcW, hc.2⟩, hcU⟩ ⟨e, ⟨heW, he.2⟩, heV⟩
    exact hno ⟨z, ⟨hWY hz, hz.2⟩, hzUV⟩
  have hfinM : (connectedComponentIn M '' M).Finite := finite_components_cut hzero hMd hoff hon
  have hfinB : (connectedComponentIn B '' B).Finite := by
    choose! p _ hp using fun C (hC : C ∈ connectedComponentIn M '' M) => hC
    refine (hfinM.image fun C => connectedComponentIn B (p C)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hzY, hzM⟩ := mem_closure_iff.1 ((hnear y hy).elim fun _ h => h.2.2) _
      hBo.connectedComponentIn (mem_connectedComponentIn hy)
    have hC := mem_image_of_mem (connectedComponentIn M) hzM
    refine ⟨_, hC, ?_⟩
    have hpz : z ∈ connectedComponentIn M (p (connectedComponentIn M z)) :=
      (hp _ hC).symm ▸ mem_connectedComponentIn hzM
    exact (connectedComponentIn_eq (connectedComponentIn_mono _ hMB hpz)).trans
      (connectedComponentIn_eq hzY).symm
  have hval : ∀ y (hy : y ∈ D \ φ ⁻¹' {1}), (↑) '' connectedComponentIn B ⟨y, hy.1⟩ =
      connectedComponentIn (D \ φ ⁻¹' {1}) y := fun y hy =>
    image_connectedComponentIn_val (D := D) (T := (φ ⁻¹' {1})ᶜ) (z := ⟨y, hy.1⟩) hy.2
  refine ⟨(hfinB.image fun C => (↑) '' C).subset ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, mem_image_of_mem _ (show (⟨y, hy.1⟩ : D) ∈ B from hy.2), hval y hy⟩
  obtain ⟨ε, hε, hinc⟩ := exists_increasing F hφ hD hcores htr hedge
  have key : ∀ C ∈ connectedComponentIn B '' B, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsPreconnected (C ∩ {z : D | δ ≤ Piece.cutGauge φ z * P.height z}) := by
    rintro _ ⟨y, hy, rfl⟩
    set Y := connectedComponentIn B y
    set u : D → ℝ := fun z => if z ∈ Y then Piece.cutGauge φ z * P.height z else 0
    have huc : Continuous u := by
      refine Continuous.if (fun z hz => ?_) hu continuous_const
      have hzB : z ∉ B := fun hzB => by
        have hzY : z ∉ Y := (hBo.connectedComponentIn.frontier_eq.subset hz).2
        obtain ⟨w, hw, hwY⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _
          hBo.connectedComponentIn (mem_connectedComponentIn hzB)
        exact hzY (((connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwY).symm).subset
          (mem_connectedComponentIn hzB))
      simp [Piece.cutGauge, show φ z = 1 from not_not.1 hzB]
    have hlevel : ∀ {r : ℝ}, 0 < r → {z | r ≤ u z} =
        Y ∩ {z : D | r ≤ Piece.cutGauge φ z * P.height z} := fun {r} hr => by
      ext z
      by_cases hz : z ∈ Y <;> simp [u, hz, hr.not_ge]
    have hpos : {z | 0 < u z} = Y ∩ M := by
      rw [hMu]
      ext z
      by_cases hz : z ∈ Y <;> simp [u, hz]
    have hsub : (connectedComponentIn (Y ∩ M) '' (Y ∩ M)).Subsingleton := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact connectedComponentIn_eq ((hconn y hy).subset_connectedComponentIn ha subset_rfl hb)
    have hinc' : ∀ x, 0 < u x → u x < ε → ∃ t, IsPreconnected t ∧ x ∈ t ∧
        (∀ z ∈ t, u x ≤ u z) ∧ ∃ z ∈ t, u x < u z := fun x hx hxε => by
      have hxY : x ∈ Y := by_contra fun h => by simp [u, h] at hx
      simp only [u, if_pos hxY] at hx hxε ⊢
      obtain ⟨t, ht, hxt, hge, z, hz, hgt⟩ := hinc x hx hxε
      have htY : t ⊆ Y := by
        rw [show Y = connectedComponentIn B x from connectedComponentIn_eq hxY]
        exact ht.subset_connectedComponentIn hxt fun w hw =>
          hMB (hMu.symm.subset (hx.trans_le (hge w hw)))
      exact ⟨t, ht, hxt, fun w hw => by rw [if_pos (htY hw)]; exact hge w hw,
        z, hz, by rw [if_pos (htY hz)]; exact hgt⟩
    filter_upwards [eventually_ncard_superlevel_components huc (hpos ▸ hsub.finite) hε hinc',
      self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
    rw [hlevel hδ0, hpos] at hδ
    refine isPreconnected_of_forall_pair fun a ha b hb => ?_
    refine ⟨_, connectedComponentIn_subset _ a, mem_connectedComponentIn ha, ?_,
      isPreconnected_connectedComponentIn⟩
    have h1 := (ncard_le_one hδ.1).1 (hδ.2.le.trans ((ncard_le_one hsub.finite).2 fun _ h _ h' =>
      hsub h h')) _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
    exact h1.symm ▸ mem_connectedComponentIn hb
  filter_upwards [(eventually_all_finite hfinB).2 key] with δ hδ y hy
  rw [← hval y hy]
  have h := (hδ _ (mem_image_of_mem _ (show (⟨y, hy.1⟩ : D) ∈ B from hy.2))).image _
    continuous_subtype_val.continuousOn
  convert h using 1
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    exact ⟨w, ⟨hw, show δ ≤ Piece.cutGauge φ w * P.height w from sub_nonneg.1 hz⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hw, show 0 ≤ P.cutHeight φ δ w from sub_nonneg.2 hz⟩

/-- An arc of the sheet on a disc is alone the zero set of a function on the disc with the germ of
`Im φ` along it. -/
theorem exists_function_arc {a : N} (ha : a ∈ D ∩ φ ⁻¹' {1}) :
    ∃ H : N → ℝ, ContinuousOn H D ∧
      (∀ z ∈ D, H z = 0 ↔ z ∈ connectedComponentIn (D ∩ φ ⁻¹' {1}) a) ∧
      ∀ z ∈ connectedComponentIn (D ∩ φ ⁻¹' {1}) a, ∀ᶠ y in 𝓝[D] z, H y = (φ y).im := by
  classical
  obtain ⟨_, _, _⟩ := disc_spaces F hD
  have := (finite_arcs F hφ hD hcores htr hedge).fintype
  obtain ⟨hconn, hclosed, hdisj, hzero, -, -, -, -⟩ := cut_data F hφ hD hcores htr hedge
  obtain ⟨H, hH, hHzero, hgerm⟩ := exists_function_of_cut hconn hclosed hdisj
    ((Complex.continuous_im.comp hφ.contMDiff.continuous).comp continuous_subtype_val)
    (isOpen_lt continuous_const
      ((Complex.continuous_re.comp hφ.contMDiff.continuous).comp continuous_subtype_val))
    hzero ⟨_, mem_image_of_mem _ ha⟩
  let H' : N → ℝ := fun z => if h : z ∈ D then H ⟨z, h⟩ else 0
  have he : ∀ z : D, H' z = H z := fun z => dif_pos z.2
  refine ⟨H', continuousOn_iff_continuous_domRestrict.2 (hH.congr fun z => (he z).symm),
    fun z hz => by rw [he ⟨z, hz⟩]; exact Set.ext_iff.1 hHzero ⟨z, hz⟩, fun z hz => ?_⟩
  have hzD : z ∈ D := (connectedComponentIn_subset _ _ hz).1
  rw [nhdsWithin_eq_map_subtype_coe hzD, Filter.eventually_map]
  exact (hgerm ⟨z, hzD⟩ hz).mono fun y hy => (he y).trans hy

omit [T2Space N] in
/-- At a point of the sheet either side of it in a disc is connected near the point. -/
theorem exists_preconnected_side {p : N} (hp : p ∈ D) (hp1 : φ p = 1) {s : ℝ} (hs : s ≠ 0) :
    ∃ S : Set N, IsPreconnected S ∧ S ⊆ D ∩ {z | 0 < s * (φ z).im} ∧
      (∀ᶠ z in 𝓝 p, z ∈ D → 0 < s * (φ z).im → z ∈ S) ∧
      ∃ᶠ z in 𝓝 p, z ∈ D ∧ 0 < s * (φ z).im := by
  set M : Set D := {z | 0 < P.height z ∧ φ z ≠ 1}
  set J : Set D := {z | 0 < s * (φ z).im}
  have hdense : ∀ x : D, x ∈ closure M := fun x => by
    by_cases hx : φ x = 1
    · obtain ⟨W, -, -, h⟩ := exists_nhds_on F hφ hD hcores htr hedge x hx
      exact closure_mono inter_subset_left (h 1 one_ne_zero).2
    · obtain ⟨W, -, -, h⟩ := exists_nhds_off F hD hφ.contMDiff.continuous x hx
      exact h
  obtain ⟨W, hW, -, hside⟩ := exists_nhds_on F hφ hD hcores htr hedge ⟨p, hp⟩ hp1
  obtain ⟨hpre, hcl⟩ := hside s hs
  have hJ : IsOpen J := isOpen_lt continuous_const (continuous_const.mul
    ((Complex.continuous_im.comp hφ.contMDiff.continuous).comp continuous_subtype_val))
  refine ⟨(↑) '' ((interior W ∪ W ∩ M) ∩ J), IsPreconnected.image ?_ _
    continuous_subtype_val.continuousOn, ?_, ?_, ?_⟩
  · refine hpre.subset_closure (fun z hz => ⟨.inr hz.1, hz.2⟩) fun z ⟨hz, hzJ⟩ => ?_
    rcases hz with hz | hz
    swap
    · exact subset_closure ⟨hz, hzJ⟩
    have hz' := (isOpen_interior.inter hJ).inter_closure (t := M) ⟨⟨hz, hzJ⟩, hdense z⟩
    exact closure_mono (fun w hw => by
      exact ⟨⟨interior_subset hw.1.1, hw.2⟩, hw.1.2⟩) hz'
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.2, hz.2⟩
  · obtain ⟨U, hU, hUW⟩ := (mem_nhds_subtype _ _ _).1 (interior_mem_nhds.2 hW)
    filter_upwards [hU] with z hz hzD hzs
    exact ⟨⟨z, hzD⟩, ⟨.inl (hUW hz), hzs⟩, rfl⟩
  · refine frequently_iff.2 fun {U} hU => ?_
    obtain ⟨z, hzU, -, hzs⟩ := mem_closure_iff_nhds.1 hcl _
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
    exact ⟨z, hzU, z.2, hzs⟩

end Canon.Sutured.Frame

end
