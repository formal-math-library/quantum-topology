import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Closure

/-!
# The closure of a pocket near its points

The closure of a pocket is near each of its points cut out by the functions that cut out the
pocket, made weak. If the pocket meets no disc, its closure meets the discs only in the closure of
its piece.

## Main results

* `Canon.Sutured.Frame.IsPocket.closure_piece_subset`
* `Canon.Sutured.Frame.IsPocket.mem_closure_piece_of_mem_discSet`,
  `Canon.Sutured.Frame.IsPocket.eventually_mem_closure_piece`,
  `Canon.Sutured.Frame.IsPocket.exists_piece_of_mem_discSet`
* `Canon.Sutured.Frame.IsPocket.eventually_mem_closure_edge`,
  `Canon.Sutured.Frame.IsPocket.eventually_mem_closure_edge_piece`,
  `Canon.Sutured.Frame.IsPocket.eventually_mem_closure_sheet`,
  `Canon.Sutured.Frame.IsPocket.eventually_mem_closure_arc`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} {φ : N → ℂ}

/-- The numbers of the weak sign are the closure of those of the strict one. -/
private theorem closure_halfLine {c : ℝ} (hc : c ≠ 0) :
    closure {a : ℝ | 0 < c * a} = {a : ℝ | 0 ≤ c * a} := by
  refine Subset.antisymm (closure_minimal (fun a (ha : 0 < c * a) => le_of_lt ha)
    (isClosed_le continuous_const (continuous_const.mul continuous_id))) ?_
  intro a (ha : 0 ≤ c * a)
  refine mem_closure_of_tendsto (f := fun t => a + t * c) (b := 𝓝[>] (0 : ℝ))
    (((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 a (by simp)).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  show 0 < c * (a + t * c)
  nlinarith [mul_pos ht (mul_self_pos.2 hc)]

/-- The closure of a set that near a point is the part of the open piece over a convex set is near
it the part of the piece over the closure. -/
private theorem eventually_mem_closure {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : N → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {x : N}
    (hx : 0 ≤ P.height x)
    (hsurj : P.height x ≠ 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x))
    (hsurj0 : P.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, G y)) x))
    {R : Set N} {C : Set V} (hC : Convex ℝ C)
    (hR : ∀ᶠ y in 𝓝 x, y ∈ R ↔ 0 < P.height y ∧ G y ∈ C) :
    ∀ᶠ y in 𝓝 x, y ∈ closure R ↔ 0 ≤ P.height y ∧ G y ∈ closure C := by
  obtain ⟨W, hW, hxW, hWR, hbox⟩ := Piece.exists_sideBox hG hx hsurj hsurj0 hR
  filter_upwards [hW.mem_nhds hxW] with y hy
  refine ⟨fun hyR => ?_, fun hy' => closure_mono (fun v hv => (hWR hv.1).2 ⟨hv.2.1, hv.2.2⟩)
    ((hbox C hC).2 y hy hy'.1 hy'.2)⟩
  have hsub : W ∩ R ⊆ {v | 0 ≤ P.height v ∧ G v ∈ closure C} := fun v hv =>
    ⟨((hWR hv.1).1 hv.2).1.le, subset_closure ((hWR hv.1).1 hv.2).2⟩
  exact closure_minimal hsub ((isClosed_le continuous_const P.continuous_height).inter
    (isClosed_closure.preimage hG.continuous)) (hW.inter_closure ⟨hy, hyR⟩)

namespace Frame.IsPocket

variable [T2Space N] [SigmaCompactSpace N] {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ)
include h hφ

omit [T2Space N] [SigmaCompactSpace N] in
/-- The piece lies in the closure of its pocket. -/
theorem closure_piece_subset : closure (F.openPiece φ z) ⊆ closure R := by
  refine closure_minimal (fun k hk => ?_) isClosed_closure
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  obtain ⟨hkS, -⟩ := F.openPiece_subset φ z hk
  obtain ⟨W, hW, hkW, hWU, -, -, hbox⟩ := exists_submersion_box
    (Complex.imCLM.contMDiff.comp F.contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im)
    (surjective_mfderiv_of_ne_zero (F.regular k hkS))
    (h.eventually_near hφ.contMDiff.continuous hk)
  have hconv : Convex ℝ {a : ℝ | 0 < s * a} :=
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s)
  refine closure_mono (fun v hv => (hWU hv.1).2 hv.2) ((hbox _ hconv).2 k hkW ?_)
  rw [closure_halfLine hs]
  simp [show F.disc k = 1 from hkS.2]

omit [SigmaCompactSpace N] in
/-- Near a point of the edge off the sheet and the piece to which it comes, the closure of the
pocket is the piece. -/
theorem eventually_mem_closure_edge {x : N} (hx : x ∈ closure R) (h0 : P.height x = 0)
    (h1 : φ x ≠ 1) (hxK : x ∉ closure (F.openPiece φ z)) :
    ∀ᶠ y in 𝓝 x, y ∈ closure R ↔ 0 ≤ P.height y := by
  obtain ⟨W, hW, hxW, hWR, -, -, hbox⟩ := exists_submersion_box P.isCompactSide.contMDiff
    (surjective_mfderiv_of_ne_zero (P.isCompactSide.regular x h0))
    (h.eventually_mem_iff_edge hφ hx h0 h1 hxK)
  filter_upwards [hW.mem_nhds hxW] with y hy
  refine ⟨fun hyR => closure_minimal (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
    (isClosed_le continuous_const P.continuous_height) hyR, fun hy0 => ?_⟩
  exact closure_mono (fun v hv => (hWR hv.1).2 hv.2)
    ((hbox _ (convex_Ioi 0)).2 y hy (by rwa [closure_Ioi]))

variable (hpos : F.IsTransversal φ)
include hpos

omit [SigmaCompactSpace N] in
/-- Near a point of the edge off the sheet to which the piece comes, the closure of the pocket is
one side of the disc. -/
theorem eventually_mem_closure_edge_piece {x : N} (hxK : x ∈ closure (F.openPiece φ z))
    (h0 : P.height x = 0) (h1 : φ x ≠ 1) :
    ∀ᶠ y in 𝓝 x, y ∈ closure R ↔ 0 ≤ P.height y ∧ 0 ≤ s * (F.disc y).im := by
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  have hxS : x ∈ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hxK
  exact (eventually_mem_closure (G := fun y => (F.disc y).im)
    (Complex.imCLM.contMDiff.comp F.contMDiff) hxS.1.1 (fun hne => absurd h0 hne)
    (fun _ => F.transverse_edge x hxS h0) (C := {a : ℝ | 0 < s * a})
    ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s))
    (h.eventually_mem_iff_edge_piece hφ hpos hxK h0 h1)).mono fun y hy => by
      rwa [closure_halfLine hs] at hy

omit [SigmaCompactSpace N] in
/-- Near a point of the sheet off the piece to which it comes, the closure of the pocket is one
side of the sheet. -/
theorem eventually_mem_closure_sheet {x : N} (hx : x ∈ closure R) (h1 : φ x = 1)
    (hxK : x ∉ closure (F.openPiece φ z)) :
    ∀ᶠ y in 𝓝 x, y ∈ closure R ↔ 0 ≤ P.height y ∧ σ * (φ y).im ≤ 0 := by
  have hσ : -σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hxs : 0 ≤ P.height x := closure_minimal
    (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
    (isClosed_le continuous_const P.continuous_height) hx
  exact (eventually_mem_closure (G := fun y => (φ y).im) hφ.contMDiff_im hxs
    (fun _ => surjective_mfderiv_of_ne_zero (hφ.regular x hxs h1))
    (fun h0 => hφ.transverse x h0 h1) (C := {a : ℝ | 0 < -σ * a})
    ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ (-σ)))
    ((h.eventually_mem_iff_sheet hφ hpos hx hxs h1 hxK).mono fun y hy =>
      hy.trans (and_congr_right fun _ => by simp [neg_mul]))).mono fun y hy => by
    rw [closure_halfLine hσ] at hy
    simpa [neg_mul] using hy

omit [SigmaCompactSpace N] in
/-- Near a point of the sheet to which the piece comes, the closure of the pocket is one
quarter. -/
theorem eventually_mem_closure_arc {x : N} (hxK : x ∈ closure (F.openPiece φ z)) (h1 : φ x = 1) :
    ∀ᶠ y in 𝓝 x,
      y ∈ closure R ↔ 0 ≤ P.height y ∧ σ * (φ y).im ≤ 0 ∧ 0 ≤ s * (F.disc y).im := by
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  have hσ : -σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hxS : x ∈ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hxK
  exact (eventually_mem_closure (G := fun y => ((φ y).im, (F.disc y).im))
    (hφ.contMDiff_im.prodMk_space (Complex.imCLM.contMDiff.comp F.contMDiff)) hxS.1.1
    (fun _ => hpos.transverse x hxS h1) (fun h0 => hpos.transverse_edge x hxS h0 h1)
    (C := {a : ℝ | 0 < -σ * a} ×ˢ {a : ℝ | 0 < s * a})
    (((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ (-σ))).prod
      ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s)))
    ((h.eventually_mem_iff_arc hφ hpos hxK h1).mono fun y hy =>
      hy.trans (and_congr_right fun _ => by simp [neg_mul]))).mono fun y hy => by
    rw [closure_prod_eq, closure_halfLine hσ, closure_halfLine hs] at hy
    simpa [neg_mul] using hy

omit [SigmaCompactSpace N] in
/-- Near a point of the sheet to which the piece comes, the closure of the pocket meets the disc
only in the closure of the piece. -/
theorem eventually_mem_closure_piece {x : N} (hxK : x ∈ closure (F.openPiece φ z)) (h1 : φ x = 1) :
    ∀ᶠ y in 𝓝 x, y ∈ closure R → (F.disc y).im = 0 → y ∈ closure (F.openPiece φ z) := by
  have hσ : -σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hxS : x ∈ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hxK
  obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox
    (hφ.contMDiff_im.prodMk_space (Complex.imCLM.contMDiff.comp F.contMDiff :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im)) hxS.1.1
    (fun _ => hpos.transverse x hxS h1) (fun h0 => hpos.transverse_edge x hxS h0 h1)
    ((h.eventually_mem_closure_arc hφ hpos hxK h1).and (h.eventually_mem_iff_arc hφ hpos hxK h1))
  filter_upwards [hW.mem_nhds hxW] with y hy hyR hyd
  obtain ⟨hy0, hyv, -⟩ := (hWU hy).1.1 hyR
  refine closure_mono ?_ ((hbox ({a : ℝ | 0 < -σ * a} ×ˢ {(0 : ℝ)})
    (((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ (-σ))).prod
      (convex_singleton 0))).2 y hy hy0 ?_)
  · rintro v ⟨hv, hv0, hvφ, hvd : (F.disc v).im = 0⟩
    have hvU : v ∈ P.openCut φ := Piece.mem_openCut hv0 fun e => by simp [e] at hvφ
    exact (h.closure_inter_openCut hφ.contMDiff.continuous ⟨(hWU hv).1.2 ⟨hv0.le,
      by linarith [show 0 < -σ * (φ v).im from hvφ], by simp [hvd]⟩, hvU⟩).resolve_left
        fun hvR => by simpa [hvd] using ((hWU hv).2.1 hvR).2.2
  · rw [closure_prod_eq, closure_halfLine hσ]
    exact ⟨show 0 ≤ -σ * (φ y).im by linarith, subset_closure hyd⟩

/-- A point of the discs in the closure of the pocket off its piece is a limit of points of the
discs in the pocket. -/
theorem mem_closure_inter_discSet [SimplyConnectedSpace N] {x : N} (hx : x ∈ closure R)
    (hxS : x ∈ discSet P F.core F.disc) (hxK : x ∉ closure (F.openPiece φ z)) :
    x ∈ closure (R ∩ discSet P F.core F.disc) := by
  by_cases hxU : x ∈ P.openCut φ
  · exact subset_closure ⟨(h.closure_inter_openCut hφ.contMDiff.continuous ⟨hx, hxU⟩).resolve_right
      fun hK => hxK (subset_closure hK), hxS⟩
  have hnear : ∀ᶠ y in 𝓝 x, 0 < P.height y → (F.disc y).im = 0 →
      y ∈ discSet P F.core F.disc := (F.eventually_mem_discSet_iff hxS).mono fun y hy h0 hd' =>
    hy.2 ⟨h0.le, fun i hi => absurd hi (h.core_neg_of_mem_closure hφ hpos hx i).ne, hd'⟩
  have hd' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hdx : (F.disc x).im = 0 := by simp [show F.disc x = 1 from hxS.2]
  by_cases h1 : φ x = 1
  · have hσ : -σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
    obtain ⟨W, -, hxW, hWU, hbox⟩ := Piece.exists_sideBox
      (hφ.contMDiff_im.prodMk_space hd') hxS.1.1 (fun _ => hpos.transverse x hxS h1)
      (fun h0 => hpos.transverse_edge x hxS h0 h1)
      (hnear.and (h.eventually_mem_iff_sheet hφ hpos hx hxS.1.1 h1 hxK))
    refine closure_mono ?_ ((hbox ({a : ℝ | 0 < -σ * a} ×ˢ {(0 : ℝ)})
      (((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ (-σ))).prod
        (convex_singleton 0))).2 x hxW hxS.1.1 (by
      rw [closure_prod_eq, closure_halfLine hσ]
      exact ⟨by simp [h1], subset_closure hdx⟩))
    intro v hv
    exact ⟨(hWU hv.1).2.2 ⟨hv.2.1, by linarith [show 0 < -σ * (φ v).im from hv.2.2.1]⟩,
      (hWU hv.1).1 hv.2.1 hv.2.2.2⟩
  · have h0 : P.height x = 0 :=
      le_antisymm (not_lt.1 fun h => hxU (Piece.mem_openCut h h1)) hxS.1.1
    obtain ⟨W, -, hxW, hWU, hbox⟩ := Piece.exists_sideBox hd' hxS.1.1
      (fun hne => absurd h0 hne) (fun _ => F.transverse_edge x hxS h0)
      (hnear.and (h.eventually_mem_iff_edge hφ hx h0 h1 hxK))
    refine closure_mono ?_ ((hbox {(0 : ℝ)} (convex_singleton 0)).2 x hxW
      hxS.1.1 (subset_closure hdx))
    intro v hv
    exact ⟨(hWU hv.1).2.2 hv.2.1, (hWU hv.1).1 hv.2.1 hv.2.2⟩

/-- If the pocket meets no disc, its closure meets the discs only in the closure of its piece. -/
theorem mem_closure_piece_of_mem_discSet [SimplyConnectedSpace N]
    (hd : Disjoint R (discSet P F.core F.disc)) {x : N} (hx : x ∈ closure R)
    (hxS : x ∈ discSet P F.core F.disc) : x ∈ closure (F.openPiece φ z) := by
  by_contra hxK
  simpa [disjoint_iff_inter_eq_empty.1 hd] using h.mem_closure_inter_discSet hφ hpos hx hxS hxK

/-- A point of the discs in the closure of the pocket off its piece is in the closure of an open
piece in the pocket. -/
theorem exists_piece_of_mem_discSet [SimplyConnectedSpace N] {x : N} (hx : x ∈ closure R)
    (hxS : x ∈ discSet P F.core F.disc) (hxK : x ∉ closure (F.openPiece φ z)) :
    ∃ y ∈ R ∩ discSet P F.core F.disc,
      F.openPiece φ y ⊆ R ∧ x ∈ closure (F.openPiece φ y) := by
  set C := connectedComponentIn (discSet P F.core F.disc ∩ P.openCut φ) ''
    (R ∩ discSet P F.core F.disc)
  have hsub : ∀ y ∈ R ∩ discSet P F.core F.disc, y ∈ F.openPiece φ y ∧ F.openPiece φ y ⊆ R := by
    rintro y ⟨hyR, hyS⟩
    have hy := mem_openPiece (show y ∈ discSet P F.core F.disc ∩ P.openCut φ from
      ⟨hyS, (h.subset hyR).1⟩)
    refine ⟨hy, h.subset_of_isPreconnected hφ.contMDiff.continuous
      (F.isPreconnected_openPiece φ y) (fun v hv => (F.openPiece_subset φ y hv).2)
      (disjoint_left.2 fun v hv hvz => (h.subset hyR).2 ?_) ⟨y, hy, hyR⟩⟩
    rwa [← openPiece_eq hvz, openPiece_eq hv]
  have hC : C.Finite := (hpos.finite_pieces hφ).subset
    (image_mono fun y hy => ⟨hy.2, (h.subset hy.1).1⟩)
  have hxC : x ∈ closure (⋃ D ∈ C, D) :=
    closure_mono (fun y hy => mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hy, (hsub y hy).1⟩)
      (h.mem_closure_inter_discSet hφ hpos hx hxS hxK)
  rw [hC.closure_biUnion] at hxC
  obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := mem_iUnion₂.1 hxC
  exact ⟨y, hy, (hsub y hy).2, hxy⟩

end Frame.IsPocket

end Canon.Sutured

end
