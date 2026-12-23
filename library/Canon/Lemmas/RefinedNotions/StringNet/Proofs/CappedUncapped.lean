import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowFrame
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegRun
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameMark
import Canon.Lemmas.RefinedNotions.StringNet.ColumnStrand
import Canon.Lemmas.RefinedNotions.StringNet.FillingShift
import Canon.Lemmas.RefinedNotions.StringNet.MapCongr
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.CappedStrand
import Canon.Lemmas.RefinedNotions.StringNet.SeveralDiscs

/-!
# Graphs that leave marked points come from graphs with one leg at every boundary circle

A graph that leaves marked points is made a graph with one leg at every boundary circle, and the
legs are continued to the marked points again. The result has the class of the graph.

## Main results

* `RefinedNotions.StringNet.IsFilling.markedMk_capped_uncapped`
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe w s t v u

/-! ### A change of the height -/

/-- The change of the height that squeezes the part above `-1` upwards and keeps the part below
`-2`. -/
noncomputable def liftUp : ℝ ≃o ℝ :=
  minIso squeezeUp (maxIso (.refl ℝ) (affineIso (show (0 : ℝ) < 5 / 2 by norm_num) 3))

theorem liftUp_apply (y : ℝ) : liftUp y = min (squeezeUp y) (max y (5 / 2 * y + 3)) :=
  rfl

theorem hasPieces_liftUp : HasPieces (0 < ·) liftUp :=
  isCollarChange_squeezeUp.hasPieces.min (hasPieces_refl.max (hasPieces_affineIso _ _))

theorem liftUp_of_le {y : ℝ} (hy : -1 ≤ y) : liftUp y = squeezeUp y := by
  rw [liftUp_apply, squeezeUp_apply]
  grind

theorem liftUp_of_notMem {y : ℝ} (hy : y ∉ Icc (-2 : ℝ) 1) : liftUp y = y := by
  rw [liftUp_apply, squeezeUp_apply]
  grind

theorem liftUp_zero : liftUp 0 = 3 / 4 := by
  rw [liftUp_apply, squeezeUp_apply]
  norm_num

namespace IsFilling

/-! ### The part below a height -/

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {T : Type t}
  {σ : SurfaceOrientation S} {A : Type} {c : Collars σ A} {ι : S → T}

/-- The vertical line in a rectangle. -/
theorem mem_column_of_half {a : A} {x : Cylinder} (hx : x = proj ⟨1 / 2, x.2⟩)
    (h1 : x.2 ∈ Icc (-3 : ℝ) (3 / 4)) : ι (c.map a x) ∈ ⋃ a, column c ι a '' unitSquare := by
  rw [hx, ← column_half (c := c) (ι := ι) (a := a)]
  exact mem_iUnion.2 ⟨a, mem_image_of_mem _ (mem_unitSquare_half
    ⟨by linarith [h1.1], by linarith [h1.2]⟩)⟩

variable (c ι) in
/-- The marked points and the points of the collars below the height `3 / 4`. -/
def lowPart : Set T :=
  (ι '' (⋃ a, c.map a '' {x | x.2 ≤ 3 / 4})ᶜ)ᶜ

variable [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {τ : SurfaceOrientation T} {h : A → ℂ → T} (H : IsFilling c τ ι h)
include H

theorem mem_lowPart_iff {x : T} : x ∈ lowPart c ι ↔
    (∃ a, x = h a squareCentre) ∨ ∃ a, ∃ y : Cylinder, y.2 ≤ 3 / 4 ∧ x = ι (c.map a y) := by
  by_cases hx : x ∈ range ι
  · obtain ⟨y, rfl⟩ := hx
    rw [lowPart, mem_compl_iff, H.isSurfaceEmbedding.injective.mem_set_image, mem_compl_iff,
      not_not, mem_iUnion]
    refine ⟨fun ⟨a, z, hz, e⟩ => .inr ⟨a, z, hz, congrArg ι e.symm⟩, ?_⟩
    rintro (⟨a, e⟩ | ⟨a, z, hz, e⟩)
    · exact (H.apply_ne y a e).elim
    · exact ⟨a, z, hz, (H.isSurfaceEmbedding.injective e).symm⟩
  · refine ⟨fun _ => .inl ?_, fun _ => fun ⟨y, _, e⟩ => hx ⟨y, e⟩⟩
    rw [H.range_eq, mem_compl_iff, not_not] at hx
    exact hx.imp fun a => Eq.symm

/-- The points that a change of the height moves to a place on a collar. -/
theorem fill_shift_eq_iff {f : ℝ ≃o ℝ} {z : T} {a : A} {x : Cylinder} :
    fill ι (c.shift f) z = ι (c.map a x) ↔ z = ι (c.map a (heightMap f.symm x)) := by
  by_cases hz : z ∈ range ι
  · obtain ⟨y, rfl⟩ := hz
    rw [fill_apply H.isSurfaceEmbedding.injective, H.isSurfaceEmbedding.injective.eq_iff,
      c.shift_eq_map_iff, H.isSurfaceEmbedding.injective.eq_iff]
  · rw [fill_of_notMem _ hz]
    exact ⟨fun e => (hz ⟨_, e.symm⟩).elim, fun e => (hz ⟨_, e.symm⟩).elim⟩

/-! ### Clean graphs in the discs -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Clean

variable {G G' : ColouredGraph C τ (univ : Set T)} (hG : IsClean h G.toGraphData)
  (e : G'.toGraphData = mapData (fill ι (c.shift liftUp)) G.toGraphData) {P : Set T} {V : A → C}
  {a : A} {x : Cylinder}
include hG

/-- Below the boundary circles a graph that runs straight up in the discs has no vertex. -/
theorem notMem_vertex_of_isClean (hx : x.2 ≤ 0) : ι (c.map a x) ∉ range G.vertex := by
  rintro ⟨w, hw⟩
  have := hG.vertex a w (hw ▸ H.collar a x hx ▸ mem_image_of_mem _ (polar_mem hx))
  exact H.apply_ne _ a (hw.symm.trans this)

include e in
/-- Below the height `3 / 4` the lifted graph has no vertex. -/
theorem notMem_vertex_lifted (hx : x.2 ≤ 3 / 4) : ι (c.map a x) ∉ range G'.vertex := by
  have hx' : liftUp.symm x.2 ≤ 0 := liftUp.symm_apply_le.2 (liftUp_zero.symm ▸ hx)
  rw [e]
  rintro ⟨w, hw⟩
  exact H.notMem_vertex_of_isClean hG (x := heightMap liftUp.symm x) hx'
    ⟨w, H.fill_shift_eq_iff.1 hw⟩

variable [Preadditive C] (hV : IsMarkedGraph P (ray h) V G.toGraphData)
include hV

/-- Below the boundary circles a graph that runs straight up in the discs is the vertical line. -/
theorem mem_support_iff_of_isClean (hx : x.2 ≤ 0) :
    ι (c.map a x) ∈ G.support ↔ x = proj ⟨1 / 2, x.2⟩ := by
  have := τ.t2Space
  have hseg : segment ℝ squareCentre ⟨1 / 2, 1⟩ ⊆ unitSquare :=
    isPiece_unitSquare.convex.segment_subset (openUnitSquare_subset squareCentre_mem)
      (mem_unitSquare_half ⟨zero_le_one, le_rfl⟩)
  constructor
  · intro h'
    rw [H.collar a x hx] at h'
    obtain ⟨h1, h2⟩ := hG.straight a _ (polar_mem hx) h'
    have h3 : 1 / 2 < (polar x).im := h2.lt_of_ne fun h3 => polar_ne x (Complex.ext h1 h3.symm)
    obtain ⟨y, hy⟩ := exists_radius_eq (r := 2 * ((polar x).im - 1 / 2)) (by linarith)
    obtain rfl : x = proj ⟨1 / 2, y⟩ := injective_polar (by
      rw [polar_half, hy, lineMap_rim]
      exact Complex.ext h1 (by ring))
    rfl
  · intro h'
    have hr := hV.isRun_leg (H.disc a) (ray_zero h a).symm isClosed_empty (empty_subset _)
      (empty_disjoint _) (fun w hw => (hG.vertex a w hw).trans (ray_zero h a).symm) (by
        rintro _ ⟨hx, z, hz, rfl⟩
        obtain ⟨h1, h2⟩ := hG.straight a z hz hx
        refine mem_image_of_mem _ (.inl ?_)
        rw [show z = ⟨1 / 2, z.im⟩ from Complex.ext h1 rfl]
        exact mem_segment_line (Icc_subset_uIcc ⟨h2, hz.2.2⟩))
    rw [h', H.map_half a hx, ray_apply]
    refine IsRun.image_segment_subset (H.disc a) G hr hseg (mem_image_of_mem _ ?_)
    have h1 : radius x.2 ≤ 1 := (strictMono_radius.monotone hx).trans_eq
      (by simpa using radius_intCast 0)
    exact mem_segment_line (Icc_subset_uIcc ⟨by linarith [radius_pos x.2], by linarith⟩)

include e in
/-- Below the height `3 / 4` the lifted graph is the vertical line. -/
theorem mem_support_lifted_iff (hx : x.2 ≤ 3 / 4) :
    ι (c.map a x) ∈ G'.support ↔ x = proj ⟨1 / 2, x.2⟩ := by
  have hx' : liftUp.symm x.2 ≤ 0 := liftUp.symm_apply_le.2 (liftUp_zero.symm ▸ hx)
  have key := H.mem_support_iff_of_isClean hG hV (a := a) (x := heightMap liftUp.symm x) hx'
  rw [e, support_mapData]
  refine ⟨fun ⟨z, hz, hzx⟩ => ?_, fun h' => ⟨_, key.2 ?_, H.fill_shift_eq_iff.2 rfl⟩⟩
  · exact Prod.ext (congrArg Prod.fst (key.1 (H.fill_shift_eq_iff.1 hzx ▸ hz)) :) rfl
  · exact Prod.ext (congrArg Prod.fst h' :) rfl

end Clean

/-! ### The graphs above this height -/

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

theorem isClosed_lowPart [Finite A] : IsClosed (lowPart c ι) := by
  have := σ.t2Space
  refine (H.isSurfaceEmbedding.isOpenMap _ (isOpen_compl_iff.2 ?_)).isClosed_compl
  convert c.isClosed.union (isCompact_iUnion fun a => (isCompact_annulus 0 (3 / 4)).image
    (c.isSurfaceEmbedding a).continuous).isClosed using 1
  rw [← iUnion_union_distrib]
  refine iUnion_congr fun a => ?_
  rw [← image_union]
  congr 1
  ext x
  change x.2 ≤ 3 / 4 ↔ x.2 ≤ 0 ∨ x.2 ∈ Icc (0 : ℝ) (3 / 4)
  grind

variable [Preadditive C] [Fintype A] {Y : A → C} {W : A → CircleValue C}
  (hW : ∀ a, (W a).points = [(1 / 2, Y a)])
  (G : MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ)
  (hG : IsClean h G.1.toGraphData)

/-- Above the height `3 / 4` the lifted graph is the trimmed graph pushed upwards. -/
theorem lifted_agreeOutside : (mapData (fill ι (c.shift liftUp)) G.1.toGraphData).AgreeOutside
    (mapData ι (pushed c (H.trim hG)).toGraphData) (lowPart c ι) := by
  have := τ.t2Space
  have hB : IsClosed (⋃ a, h a '' unitSquare) := isClosed_iUnion_of_finite fun a =>
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (H.disc a))).isClosed
  have h₁ : G.1.AgreeOutside (mapData ι (H.trim hG).toGraphData) (⋃ a, h a '' unitSquare) :=
    AgreeOutside.trans (BordismPresentation.StringNets.agreeOutside_mapData G.1 hB
      (fun x hx => H.pull_eq fun a ha => hx (mem_iUnion.2 ⟨a, image_mono openUnitSquare_subset ha⟩))
      fun x => by simp only [mem_iUnion, H.pull_mem_iff])
      (agreeOutside_mono (empty_subset _) (H.agreeOutside_image_trim hG))
  refine AgreeOutside.trans (agreeOutside_mono ?_ (agreeOutside_image h₁)) ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 hx
    rw [H.mem_lowPart_iff]
    rcases H.eq_or_exists a hz with rfl | ⟨y, hy, e⟩
    · refine .inl ⟨a, fill_of_notMem _ ?_⟩
      rintro ⟨y, e⟩
      exact H.apply_ne y a e
    · rw [← e, fill_apply H.isSurfaceEmbedding.injective, c.shift_map]
      exact .inr ⟨a, _, (liftUp.monotone hy).trans_eq liftUp_zero, rfl⟩
  · refine agreeOutside_mapData_congr (H.trim hG).toGraphData
      (φ := fill ι (c.shift liftUp) ∘ ι) (ψ := ι ∘ c.shift squeezeUp) (fun x hx => ?_) _
    rw [Function.comp_apply, fill_apply H.isSurfaceEmbedding.injective, Function.comp_apply]
    rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h'
    · rw [c.shift_map, c.shift_map]
      refine congrArg (ι ∘ c.map a) (Prod.ext rfl (liftUp_of_le ?_))
      rcases le_total y.2 0 with h0 | h0
      · obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_trim hG h0 hx
        exact hs.1
      · linarith
    · rw [c.shift_of_forall _ h', c.shift_of_forall _ h']

variable [PivotalCategoryB C]

/-- Above the height `3 / 4` the graph with the legs that are turned twice is the trimmed graph
pushed upwards. -/
theorem capped_uncapped_agreeOutside : (H.capped hW (H.uncapped hW G hG)).1.AgreeOutside
    (mapData ι (pushed c (H.trim hG)).toGraphData) (lowPart c ι) := by
  refine AgreeOutside.trans (agreeOutside_mono ?_ (H.meetAtLegs hW _).join_agreeOutside_left)
    (agreeOutside_mono ?_ (agreeOutside_image
      (H.isInward_trim hW hG G.2).meetAtLegs.join_agreeOutside_right))
  · intro x hx
    rw [H.mem_lowPart_iff]
    obtain ⟨a, e⟩ | ⟨a, y, hy, e⟩ := H.exists_of_mem_caps hx
    · exact .inl ⟨a, e⟩
    · exact .inr ⟨a, _, hy.trans (by norm_num), e⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [H.mem_lowPart_iff]
    obtain ⟨a, p, -, y, hy, rfl⟩ := exists_of_mem_turnPieces hx
    exact .inr ⟨a, _, hy.2.trans (by norm_num), rfl⟩

/-- Far below the boundary circles the vertical lines are on the graph. -/
theorem mem_support_capped (Γ : GraphWithLegs σ c.interior (c.value W)) {a : A} {y : ℝ}
    (hy : y < -3) : ι (c.map a (proj ⟨1 / 2, y⟩)) ∈ (H.capped hW Γ).1.support := by
  have := τ.t2Space
  refine support_sdiff_subset (isClosed_support (H.imageOf Γ))
    (H.meetAtLegs hW Γ).join_agreeOutside_right.2 ⟨?_, fun h' => ?_⟩
  · obtain ⟨e, -, -, he, -⟩ := exists_edge_capGraph H.disc H.disjoint_disc Y a false
    have h8 : radius (-3) = 1 / 8 := by
      have := radius_intCast (-3)
      norm_num at this ⊢
      exact this
    have h1 := strictMono_radius hy
    refine .inr (mem_iUnion.2 ⟨e, 4 * radius y, ⟨by linarith [radius_pos y], by linarith⟩, ?_⟩)
    rw [he, H.map_half a (by linarith), ray_apply]
    simp only [capHeight, cond_false]
    congr 2
    ring
  · rw [support_mapData] at h'
    obtain ⟨z, hz, e⟩ := h'
    obtain rfl := H.isSurfaceEmbedding.injective e
    have : (-1 : ℝ) ≤ y := (c.height_of_map_mem Γ hz).1
    linarith

/-- **A graph that leaves marked points and runs straight up in the discs** has the class of the
graph with one leg at every boundary circle that is made of it, with its legs continued. -/
theorem markedMk_capped_uncapped {k : Type w} [Field k] [Linear k C] (hC : IsUnitCentral C) :
    markedMk k (H.capped hW (H.uncapped hW G hG)) = markedMk k G := by
  have := τ.t2Space
  have key : ∀ {P : Set T}, (range fun a => ray h a 0) = P →
      ∀ G : MarkedGraph τ P (ray h) fun a => (Y a)ᘁ,
        ∃ G' : MarkedGraph τ P (ray h) fun a => (Y a)ᘁ,
          G'.1.toGraphData = mapData (fill ι (c.shift liftUp)) G.1.toGraphData ∧
            markedMk k G' = markedMk k G := by
    rintro _ rfl G
    exact H.exists_markedMk_eq hC (fun _ => hasPieces_liftUp) (fun _ _ => liftUp_of_notMem)
      (ray_zero h) G
  obtain ⟨G', e, hG'⟩ := key (by simp_rw [ray_zero]) G
  have hloc := isLocalIn_markedClass (k := k) (σ := τ) (V := fun a => (Y a)ᘁ)
    (finite_range fun a => h a squareCentre) fun a => ⟨a, (ray_zero h a).symm⟩
  have ha : (H.capped hW (H.uncapped hW G hG)).1.AgreeOutside G'.1.toGraphData (lowPart c ι) := by
    have h₁ := H.lifted_agreeOutside G hG
    rw [← e] at h₁
    exact AgreeOutside.trans (H.capped_uncapped_agreeOutside hW G hG) ⟨h₁.2, h₁.1⟩
  -- the points and vertices outside the rectangles
  have hmark : ∀ (K : MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ) a,
      h a squareCentre ∈ range K.1.vertex := fun K a =>
    let ⟨p, _, hp, _⟩ := K.2.leg a
    ⟨p, hp.trans (ray_zero h a)⟩
  have hvF : ∀ a, ∀ x : Cylinder, x.2 ≤ 3 / 4 → ι (c.map a x) ∉ ⋃ a, column c ι a '' unitSquare →
      ι (c.map a x) ∉ range (H.capped hW (H.uncapped hW G hG)).1.vertex := fun a x hx hn hv => by
    refine hn (mem_column_of_half (H.exists_of_mem_capped_uncapped hW G hG hx (.inl hv)) ?_)
    rcases H.vertex_capped_uncapped hW G hG hx hv with h' | h' <;> rw [h'] <;>
      constructor <;> norm_num
  have hsF : ∀ a, ∀ x : Cylinder, x.2 ≤ 3 / 4 → ι (c.map a x) ∉ ⋃ a, column c ι a '' unitSquare →
      (ι (c.map a x) ∈ (H.capped hW (H.uncapped hW G hG)).1.support ↔
        ι (c.map a x) ∈ G'.1.support) := fun a x hx hn => by
    rw [H.mem_support_lifted_iff hG e G.2 hx]
    refine ⟨H.exists_of_mem_capped_uncapped hW G hG hx, fun h' => ?_⟩
    have h3 : x.2 < -3 := by
      by_contra h3
      exact hn (mem_column_of_half h' ⟨not_lt.1 h3, hx⟩)
    rw [h']
    exact H.mem_support_capped hW _ h3
  rw [← hG', ← markedClass_of_isMarkedGraph, ← markedClass_of_isMarkedGraph]
  refine rel_of_forall_sameStar (R := fun G G' => markedClass k _ (ray h) (fun a => (Y a)ᘁ) G =
      markedClass k _ (ray h) (fun a => (Y a)ᘁ) G')
    (fun a => (H.isEmbeddedDisc_column a).mono (subset_univ _)) H.disjoint_column
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun _ _ h => hloc.congr h)
    (fun a _ _ L y hy hy' ha => hloc.eq_of_hasValue (H.isEmbeddedDisc_column a) hy hy' ha)
    ?_ ?_ (fun v v' hvv hv => ?_) fun a => ⟨_, _, H.hasValue_capped_uncapped hW G hG a,
      H.hasValue_column G'.2 (fun x hx => H.notMem_vertex_lifted hG e hx)
        fun x hx => H.mem_support_lifted_iff hG e G.2 hx⟩
  · ext x
    refine and_congr_left fun hn => ?_
    by_cases hx : x ∈ lowPart c ι
    · obtain ⟨a, rfl⟩ | ⟨a, y, hy, rfl⟩ := H.mem_lowPart_iff.1 hx
      · exact iff_of_true (.inl (hmark _ a)) (.inl (hmark _ a))
      · exact hsF a y hy hn
    · have := Set.ext_iff.1 (support_sdiff_eq H.isClosed_lowPart ha) x
      simpa [hx] using this
  · ext x
    refine and_congr_left fun hn => ?_
    by_cases hx : x ∈ lowPart c ι
    · obtain ⟨a, rfl⟩ | ⟨a, y, hy, rfl⟩ := H.mem_lowPart_iff.1 hx
      · exact iff_of_true (hmark _ a) (hmark _ a)
      · exact iff_of_false (hvF a y hy hn) (H.notMem_vertex_lifted hG e hy)
    · have := Set.ext_iff.1 (range_vertex_sdiff_eq ha) x
      simpa [hx] using this
  · by_cases hx : (H.capped hW (H.uncapped hW G hG)).1.vertex v ∈ lowPart c ι
    · obtain ⟨a, h'⟩ | ⟨a, y, hy, h'⟩ := H.mem_lowPart_iff.1 hx
      · have h' := h'.trans (ray_zero h a).symm
        exact (H.capped hW (H.uncapped hW G hG)).2.sameStar G'.2 a h' (hvv.symm.trans h')
      · exact (hvF a y hy (h' ▸ hv) ⟨v, h'⟩).elim
    · exact SameStar.of_agreeOutside G'.1 ha hvv hx

end IsFilling

end RefinedNotions.StringNet
