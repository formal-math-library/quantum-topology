/-
Pushing a piece of a trisection off its thickened faces.
-/
import Canon.Bridge.Proofs.Trisection.Glued.CornerPush
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Trisection.Proofs.Glued.Plane

/-!
# Pushing a piece off its thickened faces

A piece with thickened faces has a corner with thickened faces in the sense of
`Manifold.IsThickCorner`, so a diffeomorphism carries it onto what is left without the thickened
surface and the thickened faces.

## Main results

* `HandleCalculus.IsSpread.exists_push`: the diffeomorphism.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Trisection (polar sector)
open Manifold (IsThickCorner cornerMargin cornerHeight)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The places along the two sides of a sector, counted from its rays, are linear coordinates. -/
theorem exists_sideCoordinates (c : Fin 3) : ∃ L : E2 ≃L[ℝ] (Bool → ℝ),
    ∀ w, L w false = along c w ∧ L w true = -along (c + 1) w := by
  let f : E2 →ₗ[ℝ] (Bool → ℝ) := LinearMap.pi fun b => bif b
    then -((√3)⁻¹ • innerₗ E2 (polar 1 (2 * π * ((c + 1 : Fin 3) : ℝ) / 3 + π / 2)))
    else (√3)⁻¹ • innerₗ E2 (polar 1 (2 * π * (c : ℝ) / 3 + π / 2))
  have hf : ∀ w, f w false = along c w ∧ f w true = -along (c + 1) w := fun w => by
    simp [f, along, div_eq_inv_mul, real_inner_comm w]
  have hi : Injective f := fun v w h => by
    refine eq_of_along_eq (c := c) ?_ ?_
    · rw [← (hf v).1, ← (hf w).1, h]
    · rw [← neg_inj, ← (hf v).2, ← (hf w).2, h]
  exact ⟨(LinearMap.linearEquivOfInjective f hi (by simp)).toContinuousLinearEquiv, hf⟩

/-- In these coordinates the heights over the sides are those of the corner. -/
theorem cornerHeight_eq {c : Fin 3} {L : E2 ≃L[ℝ] (Bool → ℝ)}
    (hL : ∀ w, L w false = along c w ∧ L w true = -along (c + 1) w) (w : E2) :
    cornerHeight L false w = above c w ∧ cornerHeight L true w = above (c + 1) w := by
  simp only [cornerHeight, Bool.not_false, Bool.not_true, (hL w).1, (hL w).2]
  constructor <;> linarith [above_add_one c w, above_succ_add_one c w]

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {h : Fin 3 → E3 × ℝ → X.carrier}
  {κ : Fin 3 → T.surface.carrier × ℝ → E3} {piece : Fin 3 → Set X.carrier} {ρ : ℝ}

/-- The thickened face on the side `b` of the piece `c`, its interval pointing into the piece. -/
def sideFace (h : Fin 3 → E3 × ℝ → X.carrier) (c : Fin 3) (b : Bool) (k : E3 × ℝ) : X.carrier :=
  bif b then h (c + 1) (k.1, -k.2) else h c k

theorem mem_nearTriangle_of_abs {ρ : ℝ} (hρ : 0 < ρ) {c : Fin 3} {w : E2}
    (h : |above c w| ≤ ρ / 5) (h' : |along c w - 1| ≤ ρ / 5) : w ∈ nearTriangle ρ := by
  have hv : stripPoint c 0 1 = vertex c := by
    have h1 := above_add_smul_vertex c 0 1
    have h2 := along_add_smul_vertex c 0 1
    rw [zero_add, one_smul] at h1 h2
    have h3 := stripPoint_above_along c (vertex c)
    rw [h1, h2] at h3
    simpa [above, along] using h3
  have e : w - vertex c = above c w • polar 1 (2 * π * (c : ℝ) / 3) +
      (√3 * (along c w - 1)) • polar 1 (2 * π * (c : ℝ) / 3 + π / 2) := by
    conv_lhs => rw [← hv, ← stripPoint_above_along c w]
    ext i
    fin_cases i <;> simp [stripPoint, polar] <;> ring
  refine Or.inr (mem_iUnion.2 ⟨c, mem_ball_iff_norm.2 ?_⟩)
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  calc ‖w - vertex c‖ ≤ |above c w| + √3 * |along c w - 1| := by
        rw [e]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, norm_polar_one, norm_polar_one, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
    _ ≤ ρ / 5 + 2 * (ρ / 5) := by gcongr
    _ < ρ := by linarith

/-- Near a sector of the triangle a point is near the triangle or over one of its two sides. -/
theorem mem_nearTriangle_or_exists {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) {c : Fin 3} {w : E2}
    (h0 : -(ρ / 5) < along c w) (h1 : along (c + 1) w < ρ / 5) (h2 : above c w ≤ ρ / 5)
    (h3 : above (c + 1) w ≤ ρ / 5) :
    w ∈ nearTriangle ρ ∨ ∃ b : Bool, 0 < above (bif b then c + 1 else c) w ∧
      |along (bif b then c + 1 else c) w| ≤ 1 := by
  have e1 := above_add_one c w
  have e2 := above_succ_add_one c w
  have e3 := above_add_two_add_one c w
  refine or_iff_not_imp_left.2 fun hn => ?_
  by_cases hp : 0 < above c w
  · refine ⟨false, hp, abs_le.2 ⟨?_, ?_⟩⟩
    · show -1 ≤ along c w
      linarith
    · refine not_lt.1 fun h => hn (mem_nearTriangle_of_abs hρ (c := c) ?_ ?_) <;> rw [abs_le] <;>
        change 1 < along c w at h <;> constructor <;> linarith
  by_cases hq : 0 < above (c + 1) w
  · refine ⟨true, hq, abs_le.2 ⟨?_, ?_⟩⟩
    · refine not_lt.1 fun h => hn (mem_nearTriangle_of_abs hρ (c := c) ?_ ?_) <;> rw [abs_le] <;>
        change along (c + 1) w < -1 at h <;> constructor <;> linarith
    · show along (c + 1) w ≤ 1
      linarith
  · refine (hn (Or.inl ((mem_triangle_iff_above w).2 fun d => ?_))).elim
    obtain rfl | rfl | rfl : d = c ∨ d = c + 1 ∨ d = c + 2 := by
      fin_cases c <;> fin_cases d <;> simp
    · exact not_lt.1 hp
    · exact not_lt.1 hq
    · linarith

/-- Over the strip along a side the tube is the thickened face. -/
theorem IsSpread.exists_eq_handle (hs : IsSpread T X Φ h κ piece ρ) {c : Fin 3}
    (x : T.surface.carrier) {w : E2} (h0 : 0 ≤ above c w) (h1 : above c w < 1)
    (ht : |along c w| ≤ 1) :
    ∃ y ∈ Manifold3.smoothHandlebody T.genus, h c (y, along c w) = Φ (x, w) := by
  have := hs.attach c x _ _ h0 h1 ht
  rw [stripPoint_above_along] at this
  exact ⟨_, (hs.collar_mem_iff c x _).2 h0, this⟩

/-- A piece with thickened faces has a corner with thickened faces. -/
theorem IsSpread.isThickCorner (hs : IsSpread T X Φ h κ piece ρ) (c : Fin 3)
    {L : E2 ≃L[ℝ] (Bool → ℝ)} (hL : ∀ w, L w false = along c w ∧ L w true = -along (c + 1) w) :
    IsThickCorner (𝓡 2) (𝓡 3) (𝓡 4) L (vertex c) Φ (sideFace h c)
      (fun b => bif b then κ (c + 1) else κ c) (Manifold3.smoothHandlebody T.genus) (piece c)
      (ρ / 5) := by
  have hh := cornerHeight_eq hL
  have hc2 : c + 1 + 2 = c := by fin_cases c <;> rfl
  have hneg : MapsTo (fun k : E3 × ℝ => (k.1, -k.2))
      (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1)
      (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) := fun k hk =>
    ⟨hk.1, by linarith [hk.2.2], by linarith [hk.2.1]⟩
  have himg : ∀ b, sideFace h c b '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) =
      h (bif b then c + 1 else c) '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) := by
    rintro (_ | _)
    · rfl
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨k, hk, rfl⟩
        exact ⟨_, hneg hk, rfl⟩
      · rintro _ ⟨k, hk, rfl⟩
        exact ⟨_, hneg hk, by simp [sideFace]⟩
  have hapex : along c (vertex c) = 1 ∧ along (c + 1) (vertex c) = -1 := by
    have h1 := along_add_smul_vertex c 0 1
    have h2 := along_succ_add_smul_vertex c 0 1
    rw [zero_add, one_smul] at h1 h2
    exact ⟨by simpa [along] using h1, by simpa [along] using h2⟩
  exact
  { pos := div_pos hs.rho_pos (by norm_num)
    lt_one := by linarith [hs.rho_le]
    map_apex := by
      rintro (_ | _)
      · rw [(hL _).1, hapex.1]
      · rw [(hL _).2, hapex.2, neg_neg]
    isOpenEmbedding := hs.isOpenEmbedding
    isLocalDiffeomorph := hs.isLocalDiffeomorph
    isCompact := Manifold3.isCompact_smoothHandlebody _
    isLocalDiffeomorphOn_face := by
      rintro (_ | _)
      · exact hs.isLocalDiffeomorphOn_handle c
      · intro k
        let n : (E3 × ℝ) ≃ₘ⟮(𝓡 3).prod 𝓘(ℝ), (𝓡 3).prod 𝓘(ℝ)⟯ (E3 × ℝ) :=
          (Diffeomorph.refl (𝓡 3) E3 ∞).prodCongr (ContinuousLinearEquiv.neg ℝ).toDiffeomorph
        exact (n.isLocalDiffeomorph (k : E3 × ℝ)).comp (𝓡 4) X.carrier
          (hs.isLocalDiffeomorphOn_handle (c + 1) ⟨_, hneg k.2⟩)
    injOn_face := by
      rintro (_ | _)
      · exact hs.injOn_handle c
      · intro k hk k' hk' e
        have := hs.injOn_handle (c + 1) (hneg hk) (hneg hk') e
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
        exact Prod.ext h1 (neg_injective h2)
    isLocalDiffeomorph_collar := by
      rintro (_ | _) <;> exact hs.isLocalDiffeomorph_collar _
    injective_collar := by
      rintro (_ | _) <;> exact hs.injective_collar _
    collar_mem_iff := by
      rintro (_ | _) <;> exact hs.collar_mem_iff _
    frontier_subset_range := by
      rintro (_ | _) <;> exact (hs.range_collar _).ge
    attach := by
      rintro (_ | _) x w h0 h1 ht
      · rw [(hL w).1] at ht ⊢
        rw [(hh w).1] at h0 h1 ⊢
        have := hs.attach c x _ _ h0 h1 ht
        rwa [stripPoint_above_along] at this
      · rw [(hL w).2, abs_neg] at ht
        rw [(hL w).2]
        rw [(hh w).2] at h0 h1 ⊢
        have := hs.attach (c + 1) x _ _ h0 h1 ht
        rw [stripPoint_above_along] at this
        simpa [sideFace] using this
    mem_of_mem_face := by
      intro b x w hw hz
      rw [himg] at hz
      have hwf := hw false
      have hwt := hw true
      rw [(hL w).1, (hh w).1] at hwf
      rw [(hL w).2, (hh w).2] at hwt
      have hstrip : w ∈ halfStrip (bif b then c + 1 else c) := by
        rcases mem_nearTriangle_or_exists hs.rho_pos hs.rho_le (c := c) (w := w)
          (by linarith [hwf.1, hs.rho_pos]) (by linarith [hwt.1, hs.rho_pos]) hwf.2 hwt.2 with
          hn | ⟨b', h0, h1⟩
        · exact (hs.mem_handle_iff _ x w hn).1 hz
        · have hlt : above (bif b' then c + 1 else c) w < 1 := by
            cases b'
            · exact hwf.2.trans_lt (by linarith [hs.rho_le])
            · exact hwt.2.trans_lt (by linarith [hs.rho_le])
          by_cases hb : (bif b then c + 1 else c) = bif b' then c + 1 else c
          · rw [hb, mem_halfStrip_iff_above]
            exact ⟨h0.le, h1⟩
          · obtain ⟨y, hy, e⟩ := hs.exists_eq_handle x h0.le hlt h1
            obtain ⟨⟨x', w'⟩, ⟨-, hw'⟩, e'⟩ :=
              hs.inter_handle _ _ hb ⟨hz, (y, _), ⟨hy, abs_le.1 h1⟩, e⟩
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hs.isOpenEmbedding.injective e')
            exact absurd ((mem_triangle_iff_above w').1 hw' _) (not_le.2 h0)
      rw [mem_halfStrip_iff_above] at hstrip
      cases b
      · rw [(hh w).1, (hL w).1]
        exact hstrip
      · rw [(hh w).2, (hL w).2, abs_neg]
        exact hstrip
    inter_face := by
      rintro z ⟨h0, h1⟩
      rw [himg] at h0 h1
      have hne : c ≠ c + 1 := by fin_cases c <;> simp
      obtain ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩ := hs.inter_handle c (c + 1) hne ⟨h0, h1⟩
      refine ⟨(x, w), ⟨trivial, ?_⟩, rfl⟩
      have ht := (mem_triangle_iff_above w).1 hw
      have a0 := ((mem_halfStrip_iff_above _ w).1 ((hs.mem_handle_iff c x w (Or.inl hw)).1 h0)).1
      have a1 := ((mem_halfStrip_iff_above _ w).1
        ((hs.mem_handle_iff (c + 1) x w (Or.inl hw)).1 h1)).1
      have e1 := above_add_one c w
      have e2 := above_succ_add_one c w
      refine eq_of_along_eq (c := c) ?_ ?_
      · rw [hapex.1]
        linarith [ht c, ht (c + 1)]
      · rw [hapex.2]
        linarith [ht c, ht (c + 1)]
    isClosed := hs.isClosed_piece c
    tube_mem_iff := by
      intro x w hw
      have hwf := hw false
      have hwt := hw true
      rw [(hL w).1, (hh w).1] at hwf
      rw [(hL w).2, (hh w).2] at hwt
      rw [Bool.forall_bool, (hL w).1, (hL w).2, neg_nonneg]
      have hρ1 : ρ / 5 < 1 := by linarith [hs.rho_le]
      rcases mem_nearTriangle_or_exists hs.rho_pos hs.rho_le (c := c) (w := w) hwf.1
        (by linarith [hwt.1]) hwf.2.le hwt.2.le with hn | ⟨b', h0, h1⟩
      · rw [hs.mem_piece_iff c x w hn, mem_sector_iff_along]
      · have e1 := above_add_one c w
        have e2 := above_succ_add_one c w
        cases b'
        · obtain ⟨y, hy, e⟩ := hs.exists_eq_handle x h0.le (hwf.2.trans hρ1) h1
          have h2 := (hs.handle_mem_piece c y hy _ (abs_le.1 h1)).1
          change h c (y, along c w) ∈ piece c ↔ 0 ≤ along c w at h2
          change 0 < above c w at h0
          rw [← e]
          exact h2.trans ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩
        · obtain ⟨y, hy, e⟩ := hs.exists_eq_handle x h0.le (hwt.2.trans hρ1) h1
          have h2 := (hs.handle_mem_piece (c + 1) y hy _ (abs_le.1 h1)).2.1
          change h (c + 1) (y, along (c + 1) w) ∈ piece (c + 1 + 2) ↔ along (c + 1) w ≤ 0 at h2
          change 0 < above (c + 1) w at h0
          rw [hc2] at h2
          rw [← e]
          exact h2.trans ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
    face_mem_iff := by
      rintro (_ | _) y hy t ht
      · exact (hs.handle_mem_piece c y hy t ht).1
      · have := (hs.handle_mem_piece (c + 1) y hy (-t) (hneg (x := (y, t)) ⟨hy, ht⟩).2).2.1
        rw [hc2, neg_nonpos] at this
        exact this
    frontier_subset := by
      intro z hz
      have hzc : z ∈ piece c := (hs.isClosed_piece c).frontier_subset hz
      have hother : z ∈ piece (c + 1) ∪ piece (c + 2) := by
        refine closure_minimal (fun y hy => ?_) ((hs.isClosed_piece _).union (hs.isClosed_piece _))
          (frontier_subset_closure (frontier_compl (piece c) ▸ hz))
        obtain ⟨d, hd⟩ := mem_iUnion.1 (hs.iUnion_piece.ge (mem_univ y))
        obtain rfl | rfl | rfl : d = c ∨ d = c + 1 ∨ d = c + 2 := by
          fin_cases c <;> fin_cases d <;> simp
        · exact (hy hd).elim
        · exact Or.inl hd
        · exact Or.inr hd
      have hcorner : ∀ x w, w ∈ triangle → Φ (x, w) ∈ piece c →
          (along c w = 0 ∨ along (c + 1) w = 0) →
          Φ (x, w) ∈ Φ '' (univ ×ˢ {w | w ∈ cornerMargin L 0 ∧ ∃ b, L w b = 0}) := by
        intro x w hw hP h0
        have hsec := (mem_sector_iff_along c w).1 ((hs.mem_piece_iff c x w (Or.inl hw)).1 hP)
        have ht := (mem_triangle_iff_above w).1 hw
        refine ⟨(x, w), ⟨trivial, ?_, ?_⟩, rfl⟩
        · rintro (_ | _)
          · rw [(hL w).1, (hh w).1]
            exact ⟨hsec.1, ht _⟩
          · rw [(hL w).2, (hh w).2]
            exact ⟨neg_nonneg.2 hsec.2, ht _⟩
        · rcases h0 with h0 | h0
          · exact ⟨false, by rw [(hL w).1, h0]⟩
          · exact ⟨true, by rw [(hL w).2, h0, neg_zero]⟩
      rcases hother with h1 | h2
      · have h3 := hs.inter_piece (c + 1)
        rw [show c + 1 + 2 = c from hc2] at h3
        rcases h3 ⟨hzc, h1⟩ with ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ | ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩
        · have h4 := hs.handle_mem_piece (c + 1) y hy t ht
          rw [hc2] at h4
          obtain rfl : t = 0 := le_antisymm (h4.2.1.1 hzc) (h4.1.1 h1)
          exact Or.inr (mem_iUnion.2 ⟨true, (y, 0), ⟨hy, rfl⟩, by simp [sideFace]⟩)
        · refine Or.inl (hcorner x w hw hzc (Or.inr ?_))
          exact le_antisymm
            ((mem_sector_iff_along c w).1 ((hs.mem_piece_iff c x w (Or.inl hw)).1 hzc)).2
            ((mem_sector_iff_along _ w).1 ((hs.mem_piece_iff _ x w (Or.inl hw)).1 h1)).1
      · rcases hs.inter_piece c ⟨h2, hzc⟩ with ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ | ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩
        · have h4 := hs.handle_mem_piece c y hy t ht
          obtain rfl : t = 0 := le_antisymm (h4.2.1.1 h2) (h4.1.1 hzc)
          exact Or.inr (mem_iUnion.2 ⟨false, (y, 0), ⟨hy, rfl⟩, rfl⟩)
        · refine Or.inl (hcorner x w hw hzc (Or.inl ?_))
          have h5 := ((mem_sector_iff_along _ w).1 ((hs.mem_piece_iff _ x w (Or.inl hw)).1 h2)).2
          rw [show c + 2 + 1 = c by fin_cases c <;> rfl] at h5
          exact le_antisymm h5
            ((mem_sector_iff_along c w).1 ((hs.mem_piece_iff c x w (Or.inl hw)).1 hzc)).1 }

/-- The surface is compact, being the boundary of the handlebodies. -/
theorem IsSpread.compactSpace (hs : IsSpread T X Φ h κ piece ρ) :
    CompactSpace T.surface.carrier := by
  have h1 : IsCompact (range fun x => κ 0 (x, 0)) := by
    have := Manifold3.isCompact_smoothHandlebody T.genus
    exact hs.range_collar 0 ▸ this.of_isClosed_subset isClosed_frontier
      this.isClosed.frontier_subset
  have h2 : IsEmbedding fun x => κ 0 (x, 0) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hs.isLocalDiffeomorph_collar 0).contMDiff.continuous (hs.injective_collar 0)
      (hs.isLocalDiffeomorph_collar 0).isLocalHomeomorph.isOpenMap).isEmbedding.comp
        (isEmbedding_prodMkLeft (0 : ℝ))
  exact ⟨h2.isCompact_iff.2 (by rwa [image_univ])⟩

/-- **The push**: a piece with thickened faces is carried into itself, off the thickened faces and
the triangle, and near the surface by the translation to the vertex. -/
theorem IsSpread.exists_push [CompactSpace X.carrier] (hs : IsSpread T X Φ h κ piece ρ)
    (c : Fin 3) :
    ∃ (F : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X.carrier) (δ : ℝ), 0 < δ ∧
      F '' piece c = piece c \ (Φ '' (univ ×ˢ triangle) ∪
          ⋃ d, h d '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1)) ∪
        (h c '' (Manifold3.smoothHandlebody T.genus ×ˢ {1}) ∪
          h (c + 1) '' (Manifold3.smoothHandlebody T.genus ×ˢ {-1})) ∧
      F '' frontier (piece c) = h c '' (Manifold3.smoothHandlebody T.genus ×ˢ {1}) ∪
        h (c + 1) '' (Manifold3.smoothHandlebody T.genus ×ˢ {-1}) ∧
      ∀ x w, w ∈ sector c → ‖w‖ < δ → F (Φ (x, w)) = Φ (x, vertex c + w) := by
  have := hs.compactSpace
  obtain ⟨L, hL⟩ := exists_sideCoordinates c
  have hh := cornerHeight_eq hL
  have hc2 : c + 1 + 2 = c := by fin_cases c <;> rfl
  obtain ⟨F, hF, hFr, hFΦ⟩ := (hs.isThickCorner c hL).exists_push
  have htop : ⋃ b, sideFace h c b '' (Manifold3.smoothHandlebody T.genus ×ˢ {1}) =
      h c '' (Manifold3.smoothHandlebody T.genus ×ˢ {1}) ∪
        h (c + 1) '' (Manifold3.smoothHandlebody T.genus ×ˢ {-1}) := by
    ext z
    simp only [mem_iUnion, Bool.exists_bool]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩
      exact ⟨(y, -1), ⟨hy, rfl⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩
      exact ⟨(y, 1), ⟨hy, rfl⟩, rfl⟩
  refine ⟨F, ρ / 5, div_pos hs.rho_pos (by norm_num), hF.trans (congrArg₂ _ ?_ htop),
    hFr.trans htop, fun x w hw hn => ?_⟩
  · refine Subset.antisymm (fun z hz => ⟨hz.1, fun hn => hz.2 ?_⟩)
      fun z hz => ⟨hz.1, fun hn => hz.2 ?_⟩
    · rcases hn with ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩ | hn
      · have hsec := (mem_sector_iff_along c w).1 ((hs.mem_piece_iff c x w (Or.inl hw)).1 hz.1)
        have ht := (mem_triangle_iff_above w).1 hw
        refine Or.inl ⟨(x, w), ⟨trivial, ?_⟩, rfl⟩
        rintro (_ | _)
        · rw [(hL w).1, (hh w).1]
          exact ⟨hsec.1, ht _⟩
        · rw [(hL w).2, (hh w).2]
          exact ⟨neg_nonneg.2 hsec.2, ht _⟩
      · obtain ⟨d, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := mem_iUnion.1 hn
        have h4 := hs.handle_mem_piece d y hy t ht
        refine Or.inr (mem_iUnion.2 ?_)
        obtain rfl | rfl | rfl : d = c ∨ d = c + 1 ∨ d = c + 2 := by
          fin_cases c <;> fin_cases d <;> simp
        · exact ⟨false, (y, t), ⟨hy, h4.1.1 hz.1, ht.2⟩, rfl⟩
        · rw [hc2] at h4
          exact ⟨true, (y, -t), ⟨hy, neg_nonneg.2 (h4.2.1.1 hz.1), neg_le.1 ht.1⟩,
            by simp [sideFace]⟩
        · exact (h4.2.2 (by rw [show c + 2 + 1 = c by fin_cases c <;> rfl]; exact hz.1)).elim
    · rcases hn with ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩ | hn
      · refine Or.inl ⟨(x, w), ⟨trivial, (mem_triangle_iff_above w).2 fun d => ?_⟩, rfl⟩
        have hwf := hw false
        have hwt := hw true
        rw [(hL w).1, (hh w).1] at hwf
        rw [(hL w).2, (hh w).2] at hwt
        obtain rfl | rfl | rfl : d = c ∨ d = c + 1 ∨ d = c + 2 := by
          fin_cases c <;> fin_cases d <;> simp
        · exact hwf.2
        · exact hwt.2
        · linarith [above_add_two_add_one c w, hwf.1, hwt.1]
      · obtain ⟨b, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := mem_iUnion.1 hn
        refine Or.inr (mem_iUnion.2 ?_)
        cases b
        · exact ⟨c, (y, t), ⟨hy, by linarith [ht.1], ht.2⟩, rfl⟩
        · exact ⟨c + 1, (y, -t), ⟨hy, by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · have hsec := (mem_sector_iff_along c w).1 hw
    have hab : ∀ d, above d w ≤ ρ / 5 - 1 := fun d => by
      have := real_inner_le_norm w (polar 1 (2 * π * (d : ℝ) / 3))
      rw [norm_polar_one, mul_one] at this
      rw [above]
      linarith
    rw [add_comm]
    refine hFΦ x w ?_
    rintro (_ | _)
    · rw [(hL w).1, (hh w).1]
      exact ⟨hsec.1, hab _⟩
    · rw [(hL w).2, (hh w).2]
      exact ⟨neg_nonneg.2 hsec.2, hab _⟩

end HandleCalculus

end
