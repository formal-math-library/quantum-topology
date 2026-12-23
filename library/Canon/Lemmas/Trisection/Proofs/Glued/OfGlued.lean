/-
A manifold glued from a diagram has the diagram.
-/
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Trisection.Proofs.Glued.Plane

/-!
# The pieces of a glued manifold

* `HandleCalculus.gluedPiece`: the pieces.
* `HandleCalculus.IsGluedFrom.exists_isSpread`: they have thickened faces.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Trisection (polar sector halfDisc model)
open Manifold3 (smoothHandlebody)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private theorem fin_three_cases : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by decide

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {h : Fin 3 → E3 × ℝ → X.carrier}
  {f : Fin 3 → E4 → X.carrier} {κ : Fin 3 → T.surface.carrier × ℝ → E3}
  {e : Fin 3 → T.surface.carrier × E2 → E4}

/-- The piece `c` of a glued manifold: the 1-handlebody, the halves of the two thickened
handlebodies at its sides, and the sector of the triangle. -/
def gluedPiece (T : Trisection.Diagram) {X : Type*} (Φ : T.surface.carrier × E2 → X)
    (h : Fin 3 → E3 × ℝ → X) (f : Fin 3 → E4 → X) (c : Fin 3) : Set X :=
  f c '' model (T.k c) ∪ h c '' (smoothHandlebody T.genus ×ˢ Icc 0 1) ∪
    h (c + 1) '' (smoothHandlebody T.genus ×ˢ Icc (-1) 0) ∪ Φ '' (univ ×ˢ (triangle ∩ sector c))

namespace IsGluedFrom

/-- A point of a thickened handlebody over the triangle is on the side of the triangle. -/
theorem exists_of_handle_mem (G : IsGluedFrom T X Φ h f κ e) {c : Fin 3} {y : E3} {t : ℝ}
    (hy : y ∈ smoothHandlebody T.genus) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hA : h c (y, t) ∈ Φ '' (univ ×ˢ triangle)) :
    ∃ x, κ c (x, 0) = y ∧ h c (y, t) = Φ (x, stripPoint c 0 t) := by
  obtain ⟨⟨y', t'⟩, ⟨hy', ht'⟩, he⟩ := (G.inter_surface c).subset ⟨⟨_, ⟨hy, ht⟩, rfl⟩, hA⟩
  have hcl := (Manifold3.isClosed_smoothHandlebody T.genus).frontier_subset
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (G.injOn_handle c ⟨hcl hy', ht'⟩ ⟨hy, ht⟩ he)
  obtain ⟨x, rfl⟩ := (G.range_collar c).ge hy'
  exact ⟨x, rfl, G.attach c x 0 t' le_rfl zero_lt_one (abs_le.2 ht')⟩

/-- Two thickened handlebodies meet at the vertices of the triangle only. -/
theorem handle_eq_handle (G : IsGluedFrom T X Φ h f κ e) {c d : Fin 3} {y y' : E3} {t t' : ℝ}
    (hy : y ∈ smoothHandlebody T.genus) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hy' : y' ∈ smoothHandlebody T.genus) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (he : h c (y, t) = h d (y', t')) :
    (d = c ∧ t' = t) ∨ (d = c + 1 ∧ t = 1 ∧ t' = -1) ∨ (d = c + 2 ∧ t = -1 ∧ t' = 1) := by
  rcases eq_or_ne c d with rfl | hcd
  · exact .inl ⟨rfl, (Prod.mk.inj (G.injOn_handle c ⟨hy, ht⟩ ⟨hy', ht'⟩ he)).2.symm⟩
  have hA := G.inter_handle c d hcd ⟨⟨_, ⟨hy, ht⟩, rfl⟩, ⟨_, ⟨hy', ht'⟩, he.symm⟩⟩
  obtain ⟨x, -, hx⟩ := G.exists_of_handle_mem hy ht hA
  obtain ⟨x', -, hx'⟩ := G.exists_of_handle_mem hy' ht' (he ▸ hA)
  have hw := congrArg Prod.snd (G.isOpenEmbedding.injective (hx.symm.trans (he.trans hx')))
  simp only at hw
  have h1 := above_stripPoint c 0 t
  have h2 := along_stripPoint c 0 t
  have h3 := above_stripPoint d 0 t'
  have h4 := along_stripPoint d 0 t'
  rw [← hw] at h3 h4
  set w := stripPoint c 0 t
  have a1 := above_add_one c w
  have a2 := above_succ_add_one c w
  have a3 := above_add_two_add_one c w
  have a4 := along_sum c w
  rcases fin_three_cases c d with rfl | rfl | rfl
  · exact absurd rfl hcd
  · exact .inr (.inl ⟨rfl, by linarith, by linarith⟩)
  · exact .inr (.inr ⟨rfl, by linarith, by linarith⟩)

/-- A point of a 1-handlebody that is in the rest is at one of its two sides. -/
theorem exists_of_model_mem (G : IsGluedFrom T X Φ h f κ e) {c : Fin 3} {p : X.carrier}
    (hp : p ∈ f c '' model (T.k c)) (hR : p ∈ Φ '' (univ ×ˢ triangle) ∪
      ⋃ d, h d '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1)) :
    (∃ y ∈ smoothHandlebody T.genus, h c (y, 1) = p) ∨
      ∃ y ∈ smoothHandlebody T.genus, h (c + 1) (y, -1) = p := by
  rcases (G.image_frontier c).subset ((G.inter_rest c).subset ⟨hp, hR⟩) with
    ⟨⟨y, t⟩, ⟨hy, rfl : t = 1⟩, rfl⟩ | ⟨⟨y, t⟩, ⟨hy, rfl : t = -1⟩, rfl⟩
  exacts [.inl ⟨y, hy, rfl⟩, .inr ⟨y, hy, rfl⟩]

/-- A thickened handlebody is cut by its middle level into parts of two pieces. -/
theorem handle_mem_gluedPiece_iff (G : IsGluedFrom T X Φ h f κ e) {c d : Fin 3} {y : E3} {t : ℝ}
    (hy : y ∈ smoothHandlebody T.genus) (ht : t ∈ Icc (-1 : ℝ) 1) :
    h c (y, t) ∈ gluedPiece T Φ h f d ↔ (d = c ∧ 0 ≤ t) ∨ (d = c + 2 ∧ t ≤ 0) := by
  have hB : h c (y, t) ∈ Φ '' (univ ×ˢ triangle) ∪
      ⋃ d, h d '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1) :=
    .inr (mem_iUnion.2 ⟨c, _, ⟨hy, ht⟩, rfl⟩)
  have key : ∀ {d' : Fin 3} {y' : E3} {t' : ℝ}, y' ∈ smoothHandlebody T.genus →
      t' ∈ Icc (-1 : ℝ) 1 → h d' (y', t') = h c (y, t) →
      (d' = c ∧ t' = t) ∨ (d' = c + 1 ∧ t = 1 ∧ t' = -1) ∨ (d' = c + 2 ∧ t = -1 ∧ t' = 1) :=
    fun hy' ht' he => G.handle_eq_handle hy ht hy' ht' he.symm
  have fin1 : ∀ {d'}, d' + 1 = c → d' = c + 2 := by
    clear hB key
    revert c
    decide
  constructor
  · rintro (((hZ | ⟨⟨y', t'⟩, ⟨hy', ht'⟩, he⟩) | ⟨⟨y', t'⟩, ⟨hy', ht'⟩, he⟩) |
      ⟨⟨x, w⟩, ⟨-, hw, hs⟩, he⟩)
    · rcases G.exists_of_model_mem hZ hB with ⟨y', hy', he⟩ | ⟨y', hy', he⟩
      · rcases key hy' ⟨by norm_num, le_rfl⟩ he with ⟨h1, h2⟩ | ⟨-, -, h3⟩ | ⟨h1, h2, -⟩
        · exact .inl ⟨h1, by linarith⟩
        · norm_num at h3
        · exact .inr ⟨h1, by linarith⟩
      · rcases key hy' ⟨le_rfl, by norm_num⟩ he with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨-, -, h3⟩
        · exact .inr ⟨fin1 h1, by linarith⟩
        · exact .inl ⟨add_right_cancel h1, by linarith⟩
        · norm_num at h3
    · obtain ⟨h0, h1'⟩ : 0 ≤ t' ∧ t' ≤ 1 := ht'
      rcases key hy' ⟨by linarith, h1'⟩ he with ⟨h1, h2⟩ | ⟨-, -, h3⟩ | ⟨h1, h2, -⟩
      · exact .inl ⟨h1, by linarith⟩
      · linarith
      · exact .inr ⟨h1, by linarith⟩
    · obtain ⟨h0, h1'⟩ : -1 ≤ t' ∧ t' ≤ 0 := ht'
      rcases key hy' ⟨h0, by linarith⟩ he with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨-, -, h3⟩
      · exact .inr ⟨fin1 h1, by linarith⟩
      · exact .inl ⟨add_right_cancel h1, by linarith⟩
      · linarith
    · obtain ⟨x', -, hx'⟩ := G.exists_of_handle_mem hy ht ⟨(x, w), ⟨mem_univ _, hw⟩, he⟩
      obtain rfl : w = stripPoint c 0 t :=
        congrArg Prod.snd (G.isOpenEmbedding.injective (he.trans hx'))
      exact (stripPoint_mem_sector_iff_eq le_rfl ht).1 hs
  · rintro (⟨rfl, h0⟩ | ⟨rfl, h0⟩)
    · exact .inl (.inl (.inr ⟨_, ⟨hy, h0, ht.2⟩, rfl⟩))
    · refine .inl (.inr ?_)
      rw [show c + 2 + 1 = c by clear * -; revert c; decide]
      exact ⟨_, ⟨hy, ht.1, h0⟩, rfl⟩

/-- In the triangle the pieces are the sectors. -/
theorem surface_mem_gluedPiece_iff (G : IsGluedFrom T X Φ h f κ e) {d : Fin 3}
    {x : T.surface.carrier} {w : E2} (hw : w ∈ triangle) :
    Φ (x, w) ∈ gluedPiece T Φ h f d ↔ w ∈ sector d := by
  have hA : Φ (x, w) ∈ Φ '' (univ ×ˢ triangle) := ⟨_, ⟨mem_univ _, hw⟩, rfl⟩
  -- a point of a thickened handlebody
  have key : ∀ {c : Fin 3} {y : E3} {t : ℝ}, y ∈ smoothHandlebody T.genus → t ∈ Icc (-1 : ℝ) 1 →
      h c (y, t) = Φ (x, w) → (Φ (x, w) ∈ gluedPiece T Φ h f d ↔ w ∈ sector d) := by
    intro c y t hy ht he
    obtain ⟨x', -, hx'⟩ := G.exists_of_handle_mem hy ht (he ▸ hA)
    obtain rfl : w = stripPoint c 0 t :=
      congrArg Prod.snd (G.isOpenEmbedding.injective (he.symm.trans hx'))
    rw [← he, G.handle_mem_gluedPiece_iff hy ht, stripPoint_mem_sector_iff_eq le_rfl ht]
  constructor
  · rintro hp
    rcases hp with ((hZ | ⟨⟨y, t⟩, ⟨hy, ht⟩, he⟩) | ⟨⟨y, t⟩, ⟨hy, ht⟩, he⟩) |
      ⟨⟨x', w'⟩, ⟨-, -, hs⟩, he⟩
    · rcases G.exists_of_model_mem hZ (.inl hA) with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
      · exact (key hy ⟨by norm_num, le_rfl⟩ he).1 (.inl (.inl (.inl hZ)))
      · exact (key hy ⟨le_rfl, by norm_num⟩ he).1 (.inl (.inl (.inl hZ)))
    · exact (key hy ⟨neg_one_lt_zero.le.trans ht.1, ht.2⟩ he).1
        (.inl (.inl (.inr ⟨_, ⟨hy, ht⟩, he⟩)))
    · exact (key hy ⟨ht.1, ht.2.trans zero_le_one⟩ he).1 (.inl (.inr ⟨_, ⟨hy, ht⟩, he⟩))
    · obtain rfl : w' = w := congrArg Prod.snd (G.isOpenEmbedding.injective he)
      exact hs
  · exact fun hs => .inr ⟨_, ⟨mem_univ _, hw, hs⟩, rfl⟩

/-- A 1-handlebody is in one piece only. -/
theorem model_mem_gluedPiece_iff (G : IsGluedFrom T X Φ h f κ e) {c d : Fin 3} {p : X.carrier}
    (hp : p ∈ f c '' model (T.k c)) : p ∈ gluedPiece T Φ h f d ↔ d = c := by
  by_cases hR : p ∈ Φ '' (univ ×ˢ triangle) ∪
      ⋃ d, h d '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1)
  · rcases G.exists_of_model_mem hp hR with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [G.handle_mem_gluedPiece_iff hy ⟨by norm_num, le_rfl⟩]
      norm_num
    · rw [G.handle_mem_gluedPiece_iff hy ⟨le_rfl, by norm_num⟩,
        show c + 1 + 2 = c by clear * -; revert c; decide]
      norm_num
  · refine ⟨fun hd => ?_, fun hd => hd ▸ .inl (.inl (.inl hp))⟩
    rcases hd with ((hZ | ⟨q, ⟨hy, ht⟩, he⟩) | ⟨q, ⟨hy, ht⟩, he⟩) | ⟨q, ⟨-, hw, -⟩, he⟩
    · by_contra hdc
      exact disjoint_left.1 (G.disjoint_model d c hdc) hZ hp
    · exact absurd (.inr (mem_iUnion.2 ⟨d, q, ⟨hy, neg_one_lt_zero.le.trans ht.1, ht.2⟩, he⟩)) hR
    · exact absurd (.inr (mem_iUnion.2 ⟨_, q, ⟨hy, ht.1, ht.2.trans zero_le_one⟩, he⟩)) hR
    · exact absurd (.inl ⟨q, ⟨mem_univ _, hw⟩, he⟩) hR

/-- The tube over a half strip is in the thickened handlebody. -/
theorem tube_stripPoint (G : IsGluedFrom T X Φ h f κ e) {c : Fin 3} {s t : ℝ} (hs : 0 ≤ s)
    (hs1 : s < 1) (ht : t ∈ Icc (-1 : ℝ) 1) (x : T.surface.carrier) :
    κ c (x, s) ∈ smoothHandlebody T.genus ∧ h c (κ c (x, s), t) = Φ (x, stripPoint c s t) :=
  ⟨(G.collar_mem_iff c x s).2 hs, G.attach c x s t hs hs1 (abs_le.2 ht)⟩

/-- **Near the triangle the pieces are the sectors.** -/
theorem tube_mem_gluedPiece_iff (G : IsGluedFrom T X Φ h f κ e) {ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    (hcor : ∀ c x r θ, 0 ≤ r → r < ρ → 0 ≤ θ → θ ≤ π → f c (e c (x, polar r θ)) =
      Φ (x, vertex c + polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)))
    {d : Fin 3} {x : T.surface.carrier} {w : E2} (hw : w ∈ nearTriangle ρ) :
    Φ (x, w) ∈ gluedPiece T Φ h f d ↔ w ∈ sector d := by
  rcases hw with hw | hw
  · exact G.surface_mem_gluedPiece_iff hw
  obtain ⟨c, hcρ⟩ := mem_iUnion.1 hw
  have hc := ball_subset_ball hρ hcρ
  rcases cases_near_vertex hc with hw | ⟨s, t, hs, hs1, ht, ht1, rfl⟩ |
    ⟨s, t, hs, hs1, ht, ht1, rfl⟩ | ⟨r, θ, hr, hr1, hθ, hθπ, rfl⟩
  · exact G.surface_mem_gluedPiece_iff hw
  · obtain ⟨hy, he⟩ := G.tube_stripPoint hs hs1 ⟨by linarith, ht1⟩ x
    rw [← he, G.handle_mem_gluedPiece_iff hy ⟨by linarith, ht1⟩,
      stripPoint_mem_sector_iff_eq hs ⟨by linarith, ht1⟩]
  · obtain ⟨hy, he⟩ := G.tube_stripPoint hs hs1 ⟨ht, by linarith⟩ x
    rw [← he, G.handle_mem_gluedPiece_iff hy ⟨ht, by linarith⟩,
      stripPoint_mem_sector_iff_eq hs ⟨ht, by linarith⟩]
  · have hrρ : r < ρ := by
      rwa [mem_ball_iff_norm, add_sub_cancel_left, norm_polar hr] at hcρ
    rw [mem_sector_iff_eq_of_near_vertex hc, ← hcor c x r θ hr hrρ hθ hθπ]
    refine G.model_mem_gluedPiece_iff ⟨_, (G.corner_mem c x _ ⟨?_, ?_⟩).1, rfl⟩
    · rwa [norm_polar hr]
    · simpa [polar] using mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hθ hθπ)

/-- **Near the triangle the thickened handlebodies are the half strips.** -/
theorem tube_mem_handle_iff (G : IsGluedFrom T X Φ h f κ e) {ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    (hcor : ∀ c x r θ, 0 ≤ r → r < ρ → 0 ≤ θ → θ ≤ π → f c (e c (x, polar r θ)) =
      Φ (x, vertex c + polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)))
    {d : Fin 3} {x : T.surface.carrier} {w : E2} (hw : w ∈ nearTriangle ρ) :
    Φ (x, w) ∈ h d '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1) ↔ w ∈ halfStrip d := by
  constructor
  · intro hB
    have htri : ∀ v ∈ triangle, Φ (x, v) ∈ h d '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1) →
        v ∈ halfStrip d := by
      rintro v hv ⟨⟨y, t⟩, ⟨hy, ht⟩, he⟩
      obtain ⟨x', -, hx'⟩ := G.exists_of_handle_mem hy ht ⟨(x, v), ⟨mem_univ _, hv⟩, he.symm⟩
      obtain rfl : v = stripPoint d 0 t :=
        congrArg Prod.snd (G.isOpenEmbedding.injective (he.symm.trans hx'))
      rw [mem_halfStrip_iff_above, above_stripPoint, along_stripPoint]
      exact ⟨le_rfl, abs_le.2 ht⟩
    have hstrip : ∀ {c : Fin 3} {s t : ℝ}, 0 ≤ s → s < 1 → t ∈ Icc (-1 : ℝ) 1 →
        Φ (x, stripPoint c s t) ∈ h d '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1) →
        stripPoint c s t ∈ halfStrip d := by
      intro c s t hs hs1 ht hB
      obtain ⟨hy, he⟩ := G.tube_stripPoint hs hs1 ht x
      rcases eq_or_ne c d with rfl | hcd
      · rw [mem_halfStrip_iff_above, above_stripPoint, along_stripPoint]
        exact ⟨hs, abs_le.2 ht⟩
      · obtain ⟨⟨x', v⟩, ⟨-, hv⟩, he'⟩ := G.inter_handle c d hcd ⟨⟨_, ⟨hy, ht⟩, he⟩, hB⟩
        obtain rfl : v = stripPoint c s t :=
          congrArg Prod.snd (G.isOpenEmbedding.injective he')
        exact htri _ hv hB
    rcases hw with hw | hw
    · exact htri w hw hB
    obtain ⟨c, hcρ⟩ := mem_iUnion.1 hw
    have hc := ball_subset_ball hρ hcρ
    rcases cases_near_vertex hc with hw | ⟨s, t, hs, hs1, ht, ht1, rfl⟩ |
      ⟨s, t, hs, hs1, ht, ht1, rfl⟩ | ⟨r, θ, hr, hr1, hθ, hθπ, rfl⟩
    · exact htri w hw hB
    · exact hstrip hs hs1 ⟨by linarith, ht1⟩ hB
    · exact hstrip hs hs1 ⟨ht, by linarith⟩ hB
    · have hrρ : r < ρ := by
        rwa [mem_ball_iff_norm, add_sub_cancel_left, norm_polar hr] at hcρ
      have hhalf : polar r θ ∈ halfDisc := ⟨by rwa [norm_polar hr],
        by simpa [polar] using mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hθ hθπ)⟩
      obtain ⟨hm, hfr⟩ := G.corner_mem c x _ hhalf
      have hmem : f c (e c (x, polar r θ)) ∈ f c '' frontier (model (T.k c)) := by
        rw [← G.inter_rest c]
        refine ⟨⟨_, hm, rfl⟩, .inr (mem_iUnion.2 ⟨d, ?_⟩)⟩
        rwa [hcor c x r θ hr hrρ hθ hθπ]
      obtain ⟨q, hq, hqe⟩ := hmem
      obtain rfl := G.injOn_model c ((Model.isClosed_model _).frontier_subset hq) hm hqe
      have h0 : r * Real.sin θ = 0 := by simpa [polar] using hfr.1 hq
      have hcase : r = 0 ∨ θ = 0 ∨ θ = π := by
        refine (mul_eq_zero.1 h0).imp_right fun h1 => ?_
        by_contra hne
        rw [not_or] at hne
        exact (Real.sin_pos_of_pos_of_lt_pi (hθ.lt_of_ne' hne.1) (hθπ.lt_of_ne hne.2)).ne' h1
      rcases hcase with rfl | rfl | rfl
      · refine htri _ ?_ hB
        have hp : vertex c + polar 0 (2 * π * (c : ℝ) / 3 + 2 * θ / 3) = vertex c := by
          rw [add_eq_left]
          ext i
          fin_cases i <;> simp [polar]
        rw [hp, mem_triangle_iff_above]
        obtain ⟨h1, h2⟩ := above_vertex c
        have a1 := above_add_one c (vertex c)
        have a2 := above_succ_add_one c (vertex c)
        have a3 := above_add_two_add_one c (vertex c)
        intro d'
        rcases fin_three_cases c d' with rfl | rfl | rfl <;> linarith
      · rw [(vertex_add_polar c r).1] at hB ⊢
        exact hstrip hr hr1 ⟨by norm_num, le_rfl⟩ hB
      · rw [(vertex_add_polar c r).2] at hB ⊢
        exact hstrip hr hr1 ⟨le_rfl, by norm_num⟩ hB
  · intro hs
    rw [mem_halfStrip_iff_above] at hs
    have h1 : above d w < 1 := by
      rcases hw with hw | hw
      · exact ((mem_triangle_iff_above w).1 hw d).trans_lt one_pos
      obtain ⟨c, hc⟩ := mem_iUnion.1 hw
      obtain ⟨n1, n2, n3, n4⟩ := near_vertex (ball_subset_ball hρ hc)
      have a3 := above_add_two_add_one c w
      have n5 := (abs_lt.1 n1).2
      have n6 := (abs_lt.1 n2).2
      rcases fin_three_cases c d with rfl | rfl | rfl <;> linarith
    obtain ⟨hy, he⟩ := G.tube_stripPoint hs.1 h1 (abs_le.1 hs.2) x
    rw [stripPoint_above_along] at he
    exact ⟨_, ⟨hy, abs_le.1 hs.2⟩, he⟩

/-- The surface is compact. -/
theorem compactSpace_surface (G : IsGluedFrom T X Φ h f κ e) : CompactSpace T.surface.carrier := by
  have hemb : IsEmbedding fun x => κ 0 (x, 0) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (G.isLocalDiffeomorph_collar 0).isLocalHomeomorph.continuous (G.injective_collar 0)
      (G.isLocalDiffeomorph_collar 0).isLocalHomeomorph.isOpenMap).isEmbedding.comp
        (isEmbedding_prodMkLeft 0)
  refine isCompact_univ_iff.1 (hemb.isCompact_iff.2 ?_)
  rw [image_univ, G.range_collar 0]
  exact (Manifold3.isCompact_smoothHandlebody _).of_isClosed_subset isClosed_frontier
    (Manifold3.isClosed_smoothHandlebody _).frontier_subset

/-- The pieces are compact. -/
theorem isCompact_gluedPiece (G : IsGluedFrom T X Φ h f κ e) (c : Fin 3) :
    IsCompact (gluedPiece T Φ h f c) := by
  have := G.compactSpace_surface
  have hH := Manifold3.isCompact_smoothHandlebody T.genus
  refine ((((Model.isCompact_model _).image_of_continuousOn (G.continuousOn_model c)).union
    ((hH.prod isCompact_Icc).image_of_continuousOn ((G.isLocalDiffeomorphOn_handle
      c).contMDiffOn.continuousOn.mono ?_))).union
    ((hH.prod isCompact_Icc).image_of_continuousOn ((G.isLocalDiffeomorphOn_handle
      (c + 1)).contMDiffOn.continuousOn.mono ?_))).union
    ((isCompact_univ.prod (isCompact_triangle.inter_right (isClosed_sector c))).image
      G.isOpenEmbedding.continuous)
  · exact prod_mono_right (Icc_subset_Icc_left (by norm_num))
  · exact prod_mono_right (Icc_subset_Icc_right (by norm_num))

/-- The pieces have thickened faces, seen in discs in which the corners are known. -/
theorem isSpread_of (G : IsGluedFrom T X Φ h f κ e) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    (hcor : ∀ c x r θ, 0 ≤ r → r < ρ → 0 ≤ θ → θ ≤ π → f c (e c (x, polar r θ)) =
      Φ (x, vertex c + polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3))) :
    IsSpread T X Φ h κ (gluedPiece T Φ h f) ρ where
  rho_pos := hρ
  rho_le := hρ'
  isOpenEmbedding := G.isOpenEmbedding
  isLocalDiffeomorph := G.isLocalDiffeomorph
  isLocalDiffeomorphOn_handle := G.isLocalDiffeomorphOn_handle
  injOn_handle := G.injOn_handle
  isLocalDiffeomorph_collar := G.isLocalDiffeomorph_collar
  injective_collar := G.injective_collar
  collar_mem_iff := G.collar_mem_iff
  range_collar := G.range_collar
  attach := G.attach
  isClosed_piece c := (G.isCompact_gluedPiece c).isClosed
  iUnion_piece := by
    refine eq_univ_of_forall fun p => ?_
    rcases G.iUnion_eq.ge (mem_univ p) with ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩ | hp
    · obtain ⟨c, hc⟩ := Trisection.SphereTrisection.exists_mem_sector w
      exact mem_iUnion.2 ⟨c, (G.surface_mem_gluedPiece_iff hw).2 hc⟩
    obtain ⟨c, ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ | hp⟩ := mem_iUnion.1 hp
    · rcases le_total 0 t with h0 | h0
      · exact mem_iUnion.2 ⟨c, (G.handle_mem_gluedPiece_iff hy ht).2 (.inl ⟨rfl, h0⟩)⟩
      · exact mem_iUnion.2 ⟨c + 2, (G.handle_mem_gluedPiece_iff hy ht).2 (.inr ⟨rfl, h0⟩)⟩
    · exact mem_iUnion.2 ⟨c, (G.model_mem_gluedPiece_iff hp).2 rfl⟩
  mem_piece_iff _ _ _ hw := G.tube_mem_gluedPiece_iff hρ' hcor hw
  handle_mem_piece c y hy t ht := by
    rw [G.handle_mem_gluedPiece_iff hy ht, G.handle_mem_gluedPiece_iff hy ht,
      G.handle_mem_gluedPiece_iff hy ht]
    clear * -
    revert c
    simp
  mem_handle_iff _ _ _ hw := G.tube_mem_handle_iff hρ' hcor hw
  inter_handle := G.inter_handle
  inter_piece c := by
    have n1 : c + 2 ≠ c + 1 ∧ c + 2 ≠ c ∧ c + 1 + 2 = c := by
      revert c
      decide
    rintro p ⟨hp2, hp⟩
    rcases hp with ((hZ | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩) | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩) |
      ⟨⟨x, w⟩, ⟨-, hw, -⟩, rfl⟩
    · exact absurd ((G.model_mem_gluedPiece_iff hZ).1 hp2) n1.2.1
    · exact .inl ⟨_, ⟨hy, neg_one_lt_zero.le.trans ht.1, ht.2⟩, rfl⟩
    · rw [G.handle_mem_gluedPiece_iff hy ⟨ht.1, ht.2.trans zero_le_one⟩, n1.2.2] at hp2
      exact (hp2.elim (fun h => n1.1 h.1) fun h => n1.2.1 h.1).elim
    · exact .inr ⟨_, ⟨mem_univ _, hw⟩, rfl⟩

/-- **The pieces of a glued manifold have thickened faces.** -/
theorem exists_isSpread (G : IsGluedFrom T X Φ h f κ e) :
    ∃ ρ, IsSpread T X Φ h κ (gluedPiece T Φ h f) ρ := by
  obtain ⟨ρ, hρ, hcor⟩ := G.apply_corner
  have hcor' : ∀ c x r θ, 0 ≤ r → r < min ρ (1 / 2) → 0 ≤ θ → θ ≤ π → f c (e c (x, polar r θ)) =
      Φ (x, vertex c + polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)) :=
    fun c x r θ h0 h1 => hcor c x r θ h0 (h1.trans_le (min_le_left _ _))
  exact ⟨_, G.isSpread_of (lt_min hρ one_half_pos) (min_le_right _ _) hcor'⟩

end IsGluedFrom

end HandleCalculus

end
