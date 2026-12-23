/-
Two segment regions that hold each other's segments close up a piece of the complement.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Position.SegmentRegion
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.ExtremalPiece
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.PieceMap
import Mathlib.Topology.Subpath

/-!
# Overlapping segment regions

If the open parts of two segment regions each contain the segment of the other, then together
they are a whole component of the complement of `S`, and every way from the rim through it back to
`S` is homotopic into `S`.  So this does not happen when there are other ways back.

## Main results

* `NormalSurfaces.TorusPosition.IsSegmentRegion.not_overlap`
-/

noncomputable section

open Set Topology Filter Canon
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open scoped unitInterval

namespace NormalSurfaces.TorusPosition

variable {M : Type*} [TopologicalSpace M]

/-- A path class from `b` to `x` continues in `A` to a point of `S` at the edge `e`. -/
private def Good {b : M} (S A : Set M) (e : Piece b S) (x : M) (p : Quotient b x) : Prop :=
  ∃ (s : M) (hs : s ∈ S) (κ : Path x s), (∀ t, κ t ∈ A) ∧ Piece.of hs (p.trans (qmk κ)) = e

private theorem Good.all {b : M} {S A : Set M} {e : Piece b S} {x : M} {p : Quotient b x}
    (hA : ∀ z ∈ A ∩ S, ∀ z' ∈ A ∩ S, ∀ γ : Path z z', (∀ t, γ t ∈ A) →
      ∃ η : Path z z', (∀ t, η t ∈ A ∩ S) ∧ γ.Homotopic η)
    (h : Good S A e x p) {s : M} (hs : s ∈ S) (κ : Path x s) (hκ : ∀ t, κ t ∈ A) :
    Piece.of hs (p.trans (qmk κ)) = e := by
  obtain ⟨s₀, hs₀, κ₀, hκ₀, he⟩ := h
  obtain ⟨η, hη, hh⟩ := hA s₀ ⟨κ₀.target ▸ hκ₀ 1, hs₀⟩ s ⟨κ.target ▸ hκ 1, hs⟩
    (κ₀.symm.trans κ) fun t => by
      simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply]
      split_ifs
      exacts [hκ₀ _, hκ _]
  rw [← he, ← Piece.of_trans hs₀ hs (p.trans (qmk κ₀)) η fun t => (hη t).2,
    ← Path.Homotopic.Quotient.eq.2 hh]
  simp [Path.Homotopic.Quotient.trans_assoc]
  simp [← Path.Homotopic.Quotient.trans_assoc]

/-- A path is the product of its two parts at a time. -/
private theorem mk_eq_subpath_trans {x y : M} (γ : Path x y) (t : I) :
    qmk γ = (qmk ((γ.subpath 0 t).cast γ.source.symm rfl)).trans
      (qmk ((γ.subpath t 1).cast rfl γ.target.symm)) := by
  have H : ((γ.subpath 0 t).trans (γ.subpath t 1)).Homotopic (γ.subpath 0 1) :=
    ⟨Path.Homotopy.subpathTransSubpath γ 0 t 1⟩
  rw [← Path.Homotopic.Quotient.mk_trans,
    show ((γ.subpath 0 t).cast γ.source.symm rfl).trans
        ((γ.subpath t 1).cast rfl γ.target.symm) =
      ((γ.subpath 0 t).trans (γ.subpath t 1)).cast γ.source.symm γ.target.symm
      from Path.ext (funext fun u => by simp [Path.trans_apply]),
    Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.eq.2 H,
    ← Path.Homotopic.Quotient.mk_cast, Path.subpath_zero_one]
  exact congrArg qmk (Path.ext rfl)

/-- A way on in `A` takes a class at the edge along. -/
private theorem Good.trans {b : M} {S A : Set M} {e : Piece b S} {w w' : M} {p : Quotient b w}
    (τ : Path w w') (hτ : ∀ u, τ u ∈ A) (h : Good S A e w p) :
    Good S A e w' (p.trans (qmk τ)) := by
  obtain ⟨s, hs, κ, hκ, he⟩ := h
  refine ⟨s, hs, τ.symm.trans κ, fun u => ?_, ?_⟩
  · simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply]
    split_ifs
    exacts [hτ _, hκ _]
  · rw [← he]
    simp [← Path.Homotopic.Quotient.trans_assoc]
    simp [Path.Homotopic.Quotient.trans_assoc]

/-- A class that ends in one of the open regions and is at the edge in each of them there. -/
private def Both {b : M} (S K K' W W' : Set M) (e : Piece b S) (w : M) (p : Quotient b w) : Prop :=
  (w ∈ W \ (S ∪ K) ∨ w ∈ W' \ (S ∪ K')) ∧ (w ∈ W \ (S ∪ K) → Good S W e w p) ∧
    (w ∈ W' \ (S ∪ K') → Good S W' e w p)

/-- Being at the edge in both regions continues along paths off the surface. -/
private theorem Both.along {b : M} {S K K' W W' : Set M} {e : Piece b S} (hWc : IsClosed W)
    (hWc' : IsClosed W') (hUo : IsOpen (W \ (S ∪ K))) (hUo' : IsOpen (W' \ (S ∪ K')))
    (hbound : ∀ x ∉ S, x ∉ W \ (S ∪ K) → x ∉ W' \ (S ∪ K') → x ∉ W ∧ x ∉ W')
    (hone : ∀ {w p}, w ∈ W \ (S ∪ K) → Good S W e w p → Both S K K' W W' e w p)
    (hone' : ∀ {w p}, w ∈ W' \ (S ∪ K') → Good S W' e w p → Both S K K' W W' e w p)
    {w w' : M} {p : Quotient b w} (τ : Path w w') (hτ : ∀ u, τ u ∉ S)
    (hp : Both S K K' W W' e w p) : Both S K K' W W' e w' (p.trans (qmk τ)) := by
  let P : I → Prop := fun u =>
    Both S K K' W W' e (τ u) (p.trans (qmk ((τ.subpath 0 u).cast τ.source.symm rfl)))
  have hstep : ∀ {A : Set M}, ∀ u v, (∀ r ∈ uIcc u v, τ r ∈ A) →
      Good S A e (τ u) (p.trans (qmk ((τ.subpath 0 u).cast τ.source.symm rfl))) →
      Good S A e (τ v) (p.trans (qmk ((τ.subpath 0 v).cast τ.source.symm rfl))) := by
    intro A u v huv hg
    have hH : (((τ.subpath 0 u).cast τ.source.symm rfl).trans (τ.subpath u v)).Homotopic
        ((τ.subpath 0 v).cast τ.source.symm rfl) := by
      refine Path.Homotopic.Quotient.eq.1 ?_
      rw [show ((τ.subpath 0 u).cast τ.source.symm rfl).trans (τ.subpath u v) =
          ((τ.subpath 0 u).trans (τ.subpath u v)).cast τ.source.symm rfl from
        Path.ext (funext fun r => by simp [Path.trans_apply]),
        Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.eq.2
          ⟨Path.Homotopy.subpathTransSubpath τ 0 u v⟩, ← Path.Homotopic.Quotient.mk_cast]
    rw [← Path.Homotopic.Quotient.eq.2 hH, Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.trans_assoc]
    refine Good.trans _ (fun r => ?_) hg
    obtain ⟨q, hq, he⟩ := (τ.range_subpath u v).le (mem_range_self r)
    exact he ▸ huv q hq
  have hloc : ∀ u, ∀ᶠ v in 𝓝 u, (P v ↔ P u) := fun u => by
    have hint : ∀ {V : Set M}, IsOpen V → τ u ∈ V →
        ∀ᶠ v in 𝓝 u, ∀ r ∈ uIcc u v, τ r ∈ V := fun {V} hV hu => by
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.isOpen_iff.1 (hV.preimage τ.continuous) u hu
      filter_upwards [Metric.ball_mem_nhds u hδ] with v hv r hr
      refine hball (show dist r u < δ from lt_of_le_of_lt ?_ hv)
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      rcases le_total u v with huv | huv
      · rw [uIcc_of_le huv] at hr
        rw [abs_of_nonneg (sub_nonneg.2 (show (u : ℝ) ≤ v from huv)),
          abs_of_nonneg (sub_nonneg.2 (show (u : ℝ) ≤ r from hr.1))]
        linarith [show (r : ℝ) ≤ v from hr.2]
      · rw [uIcc_of_ge huv] at hr
        rw [abs_of_nonpos (sub_nonpos.2 (show (v : ℝ) ≤ u from huv)),
          abs_of_nonpos (sub_nonpos.2 (show (r : ℝ) ≤ u from hr.2))]
        linarith [show (v : ℝ) ≤ r from hr.1]
    by_cases hu : τ u ∈ W \ (S ∪ K)
    · filter_upwards [hint hUo hu] with v hv
      refine ⟨fun hP => hone hu (hstep v u (uIcc_comm u v ▸ fun r hr => (hv r hr).1)
          (hP.2.1 (hv v right_mem_uIcc))),
        fun hP => hone (hv v right_mem_uIcc) (hstep u v (fun r hr => (hv r hr).1) (hP.2.1 hu))⟩
    by_cases hu' : τ u ∈ W' \ (S ∪ K')
    · filter_upwards [hint hUo' hu'] with v hv
      refine ⟨fun hP => hone' hu' (hstep v u (uIcc_comm u v ▸ fun r hr => (hv r hr).1)
          (hP.2.2 (hv v right_mem_uIcc))),
        fun hP => hone' (hv v right_mem_uIcc) (hstep u v (fun r hr => (hv r hr).1) (hP.2.2 hu'))⟩
    filter_upwards [τ.continuous.continuousAt.preimage_mem_nhds ((hWc.union hWc').isOpen_compl
      |>.mem_nhds fun h0 => h0.elim (hbound _ (hτ u) hu hu').1 (hbound _ (hτ u) hu hu').2)]
      with v hv
    exact iff_of_false (fun hP => hP.1.elim (fun h0 => hv (.inl h0.1)) fun h0 => hv (.inr h0.1))
      fun hP => hP.1.elim hu hu'
  have hc : IsClopen {u | P u} := ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun u hu => by
      filter_upwards [hloc u] with v hv using fun h0 => hu (hv.1 h0)),
    isOpen_iff_mem_nhds.2 fun u hu => by filter_upwards [hloc u] with v hv using hv.2 hu⟩
  have key₀ : ∀ {v} (_ : w = v) (ρ : Path w v), (∀ u, ρ u = w) →
      Both S K K' W W' e v (p.trans (qmk ρ)) := by
    rintro _ rfl ρ hρ
    rw [show ρ = Path.refl w from Path.ext (funext hρ), Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
    exact hp
  have key₁ : ∀ {v} (_ : v = w') (ρ : Path w v), (∀ u, ρ u = τ u) →
      Both S K K' W W' e v (p.trans (qmk ρ)) → Both S K K' W W' e w' (p.trans (qmk τ)) := by
    rintro _ rfl ρ hρ h1
    rwa [show τ = ρ from (Path.ext (funext hρ)).symm]
  have h0 : P 0 := key₀ τ.source.symm _ fun u => by simp [Path.subpath, τ.source]
  exact key₁ τ.target _ (fun u => by simp [Path.subpath])
    ((isClopen_iff.1 hc).resolve_left (nonempty_iff_ne_empty.1 ⟨0, h0⟩) |>.ge trivial :)

/-- A common point of two segment regions is joined to the surface in both, if the first holds
the segment of the second. -/
theorem IsSegmentRegion.exists_joinedIn_inter [T2Space M] [LocallyPathConnectedSpace M]
    {S K K' W W' : Set M} (h : IsSegmentRegion S K W) (h' : IsSegmentRegion S K' W')
    (hK' : K' \ S ⊆ W \ (S ∪ K)) {x : M} (hx : x ∈ W \ (S ∪ K)) (hx' : x ∈ W' \ (S ∪ K')) :
    ∃ s ∈ S, JoinedIn (W ∩ W') x s := by
  let U' := W' \ (S ∪ K')
  have hWc' : IsClosed W' := h'.isCompact.isClosed
  have hKW : K' ⊆ W := h'.closure_segment ▸
    h.isCompact.isClosed.closure_subset_iff.2 fun y hy => (hK' hy).1
  obtain ⟨z, hz⟩ := h'.nonempty_inter
  obtain ⟨y, -, hy⟩ := mem_closure_iff.1 (h'.closure_segment.ge hz.1) univ isOpen_univ trivial
  obtain ⟨γ, hγ⟩ := ((h.isOpen_open.isConnected_iff_isPathConnected).1
    h.isConnected_open).joinedIn x hx y (hK' hy)
  let Z : Set I := {t | γ t ∉ U'}
  have hZc : IsClosed Z := (h'.isOpen_open.preimage γ.continuous).isClosed_compl
  have hZne : Z.Nonempty := ⟨1, by
    show γ 1 ∉ U'
    rw [γ.target]
    exact fun h0 => h0.2 (.inr hy.1)⟩
  obtain ⟨t, ht, htmin⟩ := hZc.isCompact.exists_isLeast hZne
  have hlt : ∀ u < t, γ u ∈ U' := fun u hu => by
    by_contra h0
    exact absurd (htmin h0) (not_le.2 hu)
  have ht0 : (0 : I) < t := lt_of_le_of_ne t.2.1 fun h0 => ht (by
    subst h0
    exact γ.source.symm ▸ hx')
  have htW : γ t ∈ W' := hWc'.closure_subset_iff.2 sdiff_subset
    (γ.continuous.continuousWithinAt.mem_closure (s := Iio t)
      (by rw [closure_Iio' (a := t) ⟨0, ht0⟩]; exact mem_Iic.2 le_rfl) hlt)
  have htK : γ t ∈ K' := by
    by_contra h0
    exact ht ⟨htW, fun h1 => h1.elim (fun hS => (hγ t).2 (.inl hS)) h0⟩
  obtain ⟨s, hs, hks⟩ := h'.exists_joinedIn_segment _ htK
  refine ⟨s, hs.2, JoinedIn.trans ⟨(γ.subpath 0 t).cast γ.source.symm rfl, fun u => ?_⟩
    (hks.mono fun w hw => ⟨hKW hw, h'.subset hw⟩)⟩
  obtain ⟨v, hv, he⟩ := (γ.range_subpath_of_le 0 t ht0.le).le (mem_range_self u)
  rw [Path.cast_coe, ← he]
  refine ⟨(hγ v).1, ?_⟩
  rcases hv.2.eq_or_lt with h0 | h0
  exacts [h0 ▸ htW, (hlt v h0).1]

/-- A path to a set from a point off a closed one it meets first leaves that for good. -/
private theorem exists_path_from_surface {S A : Set M} (hS : IsClosed S) {x z : M}
    (γ : Path x z) (hx : x ∉ S) (hz : z ∈ S) (hγ : ∀ t, γ t ∈ A) :
    ∃ y ∈ S, ∃ θ : Path y x, (∀ u : I, u ≠ 0 → θ u ∉ S) ∧ ∀ u, θ u ∈ A := by
  obtain ⟨t, ht, htmin⟩ := (hS.preimage γ.continuous).isCompact.exists_isLeast
    ⟨1, show γ 1 ∈ S from γ.target.symm ▸ hz⟩
  refine ⟨γ t, ht, ((γ.subpath 0 t).cast γ.source.symm rfl).symm, fun u hu h0 => ?_,
    fun u => hγ _⟩
  have h1 := htmin (show Set.Icc.convexComb 0 t (unitInterval.symm u) ∈ γ ⁻¹' S from h0)
  have h2 : (t : ℝ) ≤ (1 - u) * t := by
    simpa [Set.Icc.coe_convexComb, unitInterval.coe_symm_eq] using Subtype.coe_le_coe.2 h1
  have h3 : (0 : ℝ) < u := lt_of_le_of_ne u.2.1 fun h0 => hu (Subtype.ext h0.symm)
  have h4 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h0 => hx (by
    have h5 : γ t ∈ S := ht
    rwa [show t = 0 from Subtype.ext h0.symm, γ.source] at h5)
  nlinarith

/-- A short segment of a collar line that misses `B` lies in a closed set whose open part off the
surface and `B` contains its far end. -/
private theorem fibrePath_mem_of_mem (D : TwoSidedCut M) {s : D.surface} {c d : ℝ} (hc : c ≠ 0)
    (hd : 0 < d) {A B : Set M} (hB : ∀ v : ℝ, 0 < v → v ≤ d → D.collar (s, v * c) ∉ B)
    (hA : IsClosed A) (hAo : IsOpen (A \ (D.surface ∪ B)))
    (hmem : D.collar (s, d * c) ∈ A \ (D.surface ∪ B)) (u : I) :
    D.fibrePath s (d * c) 0 u ∈ A := by
  let L := (fun v : ℝ => D.collar (s, v * c)) '' Ioc 0 d
  have hcl : Continuous fun v : ℝ => D.collar (s, v * c) :=
    D.isOpenEmbedding.continuous.comp (by fun_prop)
  have hL : L ⊆ A \ (D.surface ∪ B) := by
    refine ((convex_Ioc 0 d).isPreconnected.image _ hcl.continuousOn
      ).subset_left_of_subset_union (v := Aᶜ) hAo hA.isOpen_compl
      (disjoint_left.2 fun w hw h0 => h0 hw.1) ?_ ⟨_, mem_image_of_mem _ ⟨hd, le_rfl⟩, hmem⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (em _).imp (fun h0 => ⟨h0, fun h1 => h1.elim (fun hS => mul_ne_zero hv.1.ne' hc
      (D.collar_mem_surface_iff.1 hS)) (hB v hv.1 hv.2)⟩) id
  have hu : D.fibrePath s (d * c) 0 u = D.collar (s, ((1 - (u : ℝ)) * d) * c) := by
    rw [TwoSidedCut.fibrePath_apply, AffineMap.lineMap_apply_ring']
    congr 2
    ring
  rw [hu]
  exact closure_minimal (hL.trans sdiff_subset) hA
    (map_mem_closure (f := fun v : ℝ => D.collar (s, v * c)) hcl
    (by rw [closure_Ioc hd.ne]; exact ⟨by nlinarith [u.2.2], by nlinarith [u.2.1]⟩)
    fun v hv => ⟨v, hv, rfl⟩)

/-- In two segment regions that hold each other's segments, being at the edge in one gives being
at it in both, and this continues along paths off the surface. -/
private theorem Both.of_regions [T2Space M] [LocallyPathConnectedSpace M] {b : M}
    {S K K' W W' : Set M} {e : Piece b S} (h : IsSegmentRegion S K W)
    (h' : IsSegmentRegion S K' W') (hK : K \ S ⊆ W' \ (S ∪ K')) (hK' : K' \ S ⊆ W \ (S ∪ K)) :
    (∀ {w} {p : Quotient b w}, w ∈ W \ (S ∪ K) → Good S W e w p → Both S K K' W W' e w p) ∧
      ∀ {w w'} {p : Quotient b w} (τ : Path w w'), (∀ u, τ u ∉ S) →
        Both S K K' W W' e w p → Both S K K' W W' e w' (p.trans (qmk τ)) := by
  have hW := fun a ha b hb c hc => h.exists_path_homotopic_into_inter (z := a) (z' := b) ha hb c hc
  have hW' := fun a ha b hb c hc =>
    h'.exists_path_homotopic_into_inter (z := a) (z' := b) ha hb c hc
  have hone : ∀ {w} {p : Quotient b w}, w ∈ W \ (S ∪ K) → Good S W e w p →
      Both S K K' W W' e w p := fun {w p} hw hg =>
    ⟨.inl hw, fun _ => hg, fun hw' => by
      obtain ⟨s, hs, κ, hκ⟩ := h.exists_joinedIn_inter h' hK' hw hw'
      exact ⟨s, hs, κ, fun u => (hκ u).2, hg.all hW hs κ fun u => (hκ u).1⟩⟩
  have hone' : ∀ {w} {p : Quotient b w}, w ∈ W' \ (S ∪ K') → Good S W' e w p →
      Both S K K' W W' e w p := fun {w p} hw hg =>
    ⟨.inr hw, fun hw' => by
      obtain ⟨s, hs, κ, hκ⟩ := h.exists_joinedIn_inter h' hK' hw' hw
      exact ⟨s, hs, κ, fun u => (hκ u).1, hg.all hW' hs κ fun u => (hκ u).2⟩, fun _ => hg⟩
  refine ⟨hone, fun τ hτ hp => hp.along h.isCompact.isClosed h'.isCompact.isClosed h.isOpen_open
    h'.isOpen_open (fun x hxS h1 h2 => ?_) hone hone' τ hτ⟩
  exact ⟨fun hx => h1 ⟨hx, fun h0 => h0.elim hxS fun hk => h2 (hK ⟨hk, hxS⟩)⟩,
    fun hx => h2 ⟨hx, fun h0 => h0.elim hxS fun hk => h1 (hK' ⟨hk, hxS⟩)⟩⟩

/-- A path starts in any neighbourhood of its source. -/
private theorem exists_subpath_subset {x y : M} (γ : Path x y) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ t : I, (0 : ℝ) < t ∧ ∀ u, γ.subpath 0 t u ∈ O := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
    ((γ.continuous.tendsto' 0 x γ.source).eventually_mem hO)
  let t : I := ⟨min (r / 2) 1, le_min (half_pos hr).le zero_le_one, min_le_right _ _⟩
  refine ⟨t, lt_min (half_pos hr) one_pos, fun u => ?_⟩
  obtain ⟨v, hv, he⟩ := (γ.range_subpath_of_le 0 t t.2.1).le
    (mem_range_self u)
  rw [← he]
  refine hr' ?_
  rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg v.2.1]
  calc (v : ℝ) ≤ min (r / 2) 1 := hv.2
    _ ≤ r / 2 := min_le_left _ _
    _ < r := half_lt_self hr

/-- Two segment regions cannot hold each other's segments in their open parts, if from each way
out of `S` there is a way back that is not homotopic with it into `S`. -/
theorem IsSegmentRegion.not_overlap [T2Space M] [LocallyPathConnectedSpace M] (D : TwoSidedCut M)
    {K K' W W' : Set M} (h : IsSegmentRegion D.surface K W)
    (h' : IsSegmentRegion D.surface K' W')
    (hK : K \ D.surface ⊆ W' \ (D.surface ∪ K'))
    (hK' : K' \ D.surface ⊆ W \ (D.surface ∪ K))
    (hdense : ∀ s ∈ D.surface, s ∈ closure (D.surface \ (K ∪ K')))
    (hback : ∀ s ∈ D.surface, ∀ (y : M) (θ : Path s y), (∀ t : I, t ≠ 0 → θ t ∉ D.surface) →
      ∃ s' ∈ D.surface, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ D.surface) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ D.surface) ∧ (θ.trans θ'.symm).Homotopic η) :
    False := by
  classical
  have := D.locallyPathConnectedSpace_surface
  let S := D.surface
  have hSc : IsClosed S := D.isCompact.isClosed
  have hKc : IsClosed K := h.closure_segment ▸ isClosed_closure
  have hKc' : IsClosed K' := h'.closure_segment ▸ isClosed_closure
  have hWc : IsClosed W := h.isCompact.isClosed
  have hWc' : IsClosed W' := h'.isCompact.isClosed
  -- the starting way out
  obtain ⟨x, hx⟩ := h.isConnected_open.nonempty
  obtain ⟨z, hz, γ₀, hγ₀⟩ := h.exists_joinedIn x hx
  obtain ⟨z₀, ht, θ, hθ, hθW⟩ :=
    exists_path_from_surface hSc γ₀ (fun h0 => hx.2 (.inl h0)) hz.2 hγ₀
  obtain ⟨s', hs', θ', hθ', hne⟩ := hback _ ht x θ hθ
  set e : Piece z₀ S := Piece.of (show z₀ ∈ S from ht) (qmk (Path.refl _))
  suffices key : Piece.of hs' ((qmk θ).trans (qmk θ').symm) = e by
    obtain ⟨η, hη, hh⟩ := Piece.of_eq_of_iff.1 key.symm
    refine hne ⟨η, hη, Path.Homotopic.Quotient.eq.1 ?_⟩
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm θ', hh,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  -- being at the edge in both regions continues along paths off the surface
  have hW := fun a ha b hb c hc => h.exists_path_homotopic_into_inter (z := a) (z' := b) ha hb c hc
  have hW' := fun a ha b hb c hc =>
    h'.exists_path_homotopic_into_inter (z := a) (z' := b) ha hb c hc
  obtain ⟨hone, halong⟩ := Both.of_regions (e := e) h h' hK hK'
  have hx0 : Both S K K' W W' e x (qmk θ) := hone hx ⟨_, ht, θ.symm, fun u => hθW _, by
    simp [e, Path.Homotopic.Quotient.mk_symm]⟩
  -- to the collar near the way back
  obtain ⟨t₁, ht₁, hin⟩ := exists_subpath_subset θ'
    (D.isOpenEmbedding.isOpen_range.mem_nhds (D.surface_subset_range hs'))
  let ι : Path s' (θ' t₁) := (θ'.subpath 0 t₁).cast θ'.source.symm rfl
  let back : Path x (θ' t₁) := ((θ'.subpath t₁ 1).cast rfl θ'.target.symm).symm
  have hy : Both S K K' W W' e (θ' t₁) ((qmk θ).trans (qmk back)) := halong back (fun u => by
    obtain ⟨v, hv, he⟩ := (θ'.range_subpath_of_le t₁ 1 t₁.2.2).le
      (mem_range_self (unitInterval.symm u))
    show θ'.subpath t₁ 1 (unitInterval.symm u) ∉ S
    rw [← he]
    exact hθ' v fun h0 => absurd hv.1 (not_le.2 (show (v : I) < t₁ from h0 ▸ ht₁))) hx0
  have hyR : θ' t₁ ∈ range D.collar := by simpa using hin 1
  obtain ⟨⟨s₀, c⟩, hsc⟩ := hyR
  have hc : c ≠ 0 := fun h0 => hθ' t₁ (fun h1 => by simp [h1] at ht₁) (hsc ▸
    D.collar_mem_surface_iff.2 h0)
  -- a point of the surface beside it and off both segments
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 (IsOpen.pathComponent s₀)
  obtain ⟨s₁, hs₁V, hs₁S, hs₁K⟩ := mem_closure_iff.1 (hdense _ s₀.2) V hV
    (hVe.ge (mem_pathComponent_self s₀))
  obtain ⟨ρ⟩ : Joined s₀ ⟨s₁, hs₁S⟩ := hVe.le (show (⟨s₁, hs₁S⟩ : S) ∈ Subtype.val ⁻¹' V from hs₁V)
  let flat : Path (D.collar (s₀, c)) (D.collar (⟨s₁, hs₁S⟩, c)) :=
    ρ.map (f := fun w => D.collar (w, c)) (D.isOpenEmbedding.continuous.comp (by fun_prop))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    ((Continuous.tendsto' (f := fun u : ℝ => D.collar (⟨s₁, hs₁S⟩, u * c))
      (D.isOpenEmbedding.continuous.comp (by fun_prop)) 0 s₁
      (by simpa using D.collar_zero ⟨s₁, hs₁S⟩)).eventually
      ((hKc.union hKc').isOpen_compl.mem_nhds hs₁K))
  let d : ℝ := min (δ / 2) 1
  have hd : 0 < d := lt_min (half_pos hδ) one_pos
  let down : Path (D.collar (⟨s₁, hs₁S⟩, c)) (D.collar (⟨s₁, hs₁S⟩, d * c)) :=
    D.fibrePath ⟨s₁, hs₁S⟩ c (d * c)
  let p₁ := (((qmk θ).trans (qmk back)).trans (qmk (flat.cast hsc.symm rfl))).trans (qmk down)
  have hy₁ : Both S K K' W W' e _ p₁ := halong down (fun u hu => by
      rw [TwoSidedCut.fibrePath_apply, D.collar_mem_surface_iff,
        AffineMap.lineMap_apply_ring'] at hu
      have hpos : 0 < (u : ℝ) * d + (1 - u) := by
        rcases u.2.2.eq_or_lt with h0 | h0
        · rw [h0]; linarith
        · nlinarith [u.2.1]
      exact mul_ne_zero hpos.ne' hc (by linarith))
    (halong (flat.cast hsc.symm rfl) (fun u hu => hc (D.collar_mem_surface_iff.1 hu)) hy)
  let seg : Path (D.collar (⟨s₁, hs₁S⟩, d * c)) s₁ :=
    (D.fibrePath ⟨s₁, hs₁S⟩ (d * c) 0).cast rfl (D.collar_zero ⟨s₁, hs₁S⟩).symm
  have hseg : ∀ {A B : Set M}, IsClosed A → IsOpen (A \ (S ∪ B)) → B ⊆ K ∪ K' →
      D.collar (⟨s₁, hs₁S⟩, d * c) ∈ A \ (S ∪ B) → ∀ u, seg u ∈ A :=
    fun hA hAo hB hmem u => fibrePath_mem_of_mem D hc hd (fun v hv0 hv1 h0 =>
      hδ' (show dist v 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hv0]
        exact hv1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))) (hB h0)) hA hAo hmem u
  have he₁ : Piece.of hs₁S (p₁.trans (qmk seg)) = e := by
    rcases hy₁.1 with h0 | h0
    · exact (hy₁.2.1 h0).all hW hs₁S seg (hseg hWc h.isOpen_open subset_union_left h0)
    · exact (hy₁.2.2 h0).all hW' hs₁S seg (hseg hWc' h'.isOpen_open subset_union_right h0)
  -- the labels of the collar
  refine Eq.trans ?_ he₁
  rw [← D.collarLabelling_of_mem hs' (D.surface_subset_range hs'),
    ← D.collarLabelling_of_mem hs₁S (D.surface_subset_range hs₁S)]
  have hR : ∀ w : S × ℝ, D.collar w ∈ range D.collar := fun w => mem_range_self w
  have hy' : θ' t₁ ∈ range D.collar := hsc ▸ hR _
  rw [D.collarLabelling.map_path _ _ (hR _) _ p₁ seg fun u => ⟨_, rfl⟩,
    D.collarLabelling.map_path _ _ (hR _) _ _ down fun u => ⟨_, rfl⟩,
    D.collarLabelling.map_path _ _ hy' _ _ (flat.cast hsc.symm rfl) fun u => ⟨_, rfl⟩,
    ← D.collarLabelling.map_path _ _ hy' (D.surface_subset_range hs') _ ι.symm fun u => hin _,
    show qmk θ' = (qmk ι).trans (qmk back.symm) from (mk_eq_subpath_trans θ' t₁).trans
      (by simp only [ι, back, Path.symm_symm])]
  simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    Path.trans_symm, Path.symm_symm]

end NormalSurfaces.TorusPosition

end
