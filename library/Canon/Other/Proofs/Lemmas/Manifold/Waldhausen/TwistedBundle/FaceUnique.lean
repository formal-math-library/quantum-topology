import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.ArcCrossings
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Conditions
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.RimColours
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SeamChart
import Canon.Other.Proofs.Lemmas.Topology.InjectiveTrans

/-!
# The pieces of the colours next to a face

In a crossing minimal carving a piece of a colour reaches a face along one arc of its rim only.
When the pieces of both colours at a point of the seam reach one face, they reach it at one
crossing.

## Main results

* `Canon.Carving.IsCrossingMinimal.isFaceUniqueIn`
* `Canon.Carving.IsCrossingMinimal.exists_crossing_of_both_colours`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

namespace Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] {K : Carving W}

private theorem isClosed_middles (K : Carving W) : IsClosed (⋃ j, K.rim j ⟨0, by norm_num⟩) :=
  isClosed_iUnion_of_finite fun j => (((isClosed_eq (f := fun w : Slab => ‖(w.1 : E2)‖)
    (by fun_prop) continuous_const).inter (isClosed_eq (f := fun w : Slab => w.2) continuous_snd
      continuous_const)).isCompact.image (K.slabsInBody.isEmbedding j).continuous).isClosed

omit [T2Space W] in
private theorem mem_middles_iff {j : Fin K.numSlabs} {z : closedBall (0 : E2) 1}
    {t : Icc (-1 : ℝ) 1} (hz : ‖(z : E2)‖ = 1) :
    (K.slab j (z, t) ∈ ⋃ j, K.rim j ⟨0, by norm_num⟩) ↔ (t : ℝ) = 0 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, (z, t), ⟨hz, Subtype.ext h⟩, rfl⟩⟩
  obtain ⟨l, w, ⟨-, hw⟩, e⟩ := mem_iUnion.1 h
  obtain ⟨-, rfl⟩ := slab_apply_eq K.slabsInBody.isEmbedding K.slabsInBody.disjoint e
  exact congrArg Subtype.val hw

/-- A point of a rim in a colour is joined along the rim in that colour to a point that is no
crossing. -/
private theorem IsTransverse.exists_noncrossing (ht : K.IsTransverse) {X : Set W}
    (hX : X = K.outer ∨ X = K.bandSides) {i : Fin K.numSlabs} {u : closedBall (0 : E2) 1}
    (hu : ‖(u : E2)‖ = 1) (t : Icc (-1 : ℝ) 1) (hut : K.slab i (u, t) ∈ X) :
    ∃ (u' : closedBall (0 : E2) 1) (S : Set (closedBall (0 : E2) 1)), u' ∉ K.crossings i ∧
      ‖(u' : E2)‖ = 1 ∧ IsPreconnected S ∧ u ∈ S ∧ u' ∈ S ∧
      ∀ z ∈ S, ‖(z : E2)‖ = 1 ∧ K.slab i (z, t) ∈ X := by
  obtain ⟨v, γ, hv, hγ, hγX⟩ := ht.exists_noncrossing_mem_colour hX i hu
    ((ht.slab_mem_colour_iff hX i u t bandMiddle).1 hut)
  refine ⟨v, range γ, hv, by simpa using hγ 1, isPreconnected_range γ.continuous,
    ⟨0, γ.source⟩, ⟨1, γ.target⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact ⟨hγ s, (ht.slab_mem_colour_iff hX i (γ s) t bandMiddle).2 (hγX s)⟩

/-- An arc off the middle rims between two points of a rim on one side bounds the crossings on one
of the arcs of the rim between them by its points on the seam. -/
private theorem IsCrossingMinimal.exists_rimArc_of_arc (hK : K.IsCrossingMinimal)
    {i : Fin K.numSlabs} {t : Icc (-1 : ℝ) 1} (ht0 : (t : ℝ) ≠ 0)
    {u v : closedBall (0 : E2) 1} (hu : ‖(u : E2)‖ = 1) (hv : ‖(v : E2)‖ = 1)
    (huc : u ∉ K.crossings i) (hvc : v ∉ K.crossings i) (huv : u ≠ v)
    {γ : Path (K.slab i (u, t)) (K.slab i (v, t))} (hγ : Injective γ)
    (hγX : ∀ s, γ s ∈ K.paint ∧ γ s ∉ ⋃ j, K.rim j ⟨0, by norm_num⟩)
    (hfin : (range γ ∩ K.seam).Finite)
    (hchange : ∀ {s : Icc (-1 : ℝ) 1} (δ : Path (K.slab i (u, s)) (K.slab i (v, s))),
      Injective δ → (∀ a, δ a ∈ K.paint) → range δ ∩ K.seam ⊆ range γ ∩ K.seam →
      ∀ y ∈ range δ ∩ K.seam,
        y ∈ closure (range δ \ K.outer) ∧ y ∈ closure (range δ \ K.bandSides)) :
    ∃ A : Set (closedBall (0 : E2) 1), IsPreconnected A ∧ A ⊆ {z | ‖(z : E2)‖ = 1} ∧
      u ∈ A ∧ v ∈ A ∧ (A ∩ K.crossings i).ncard ≤ (range γ ∩ K.seam).ncard := by
  have h := K.slabsInBody'
  have htr := hK.isTransverse
  -- the arc keeps away from the middles
  obtain ⟨ε, hε, hεγ⟩ : ∃ ε > 0, ∀ a l w, γ a = K.slab l w → ε ≤ |(w.2 : ℝ)| := by
    set D : Set ℝ := ⋃ l, (fun w : Slab => (w.2 : ℝ)) '' (K.slab l ⁻¹' range γ)
    have hD : IsClosed D := isClosed_iUnion_of_finite fun l =>
      (((isCompact_range γ.continuous).isClosed.preimage
        (h.isEmbedding l).continuous).isCompact.image (by fun_prop)).isClosed
    have h0 : (0 : ℝ) ∉ D := fun hm => by
      obtain ⟨l, ⟨z, r⟩, ⟨a, ha⟩, hr⟩ := mem_iUnion.1 hm
      have hz : ‖(z : E2)‖ = 1 := (h.mem_iff l (z, r)).1 (ha ▸ (hγX a).1)
      exact (hγX a).2 (ha ▸ (mem_middles_iff hz).2 hr)
    obtain ⟨ε, hε, hεD⟩ := Metric.mem_nhds_iff.1 (hD.isOpen_compl.mem_nhds h0)
    exact ⟨ε, hε, fun a l w e => not_lt.1 fun hlt =>
      hεD (mem_ball_zero_iff.2 hlt) (mem_iUnion.2 ⟨l, w, ⟨a, e⟩, rfl⟩)⟩
  obtain ⟨b, hb⟩ : ∃ b, (faceLevel b : ℝ) * t = |(t : ℝ)| := by
    rcases le_total 0 (t : ℝ) with h0 | h0
    · exact ⟨true, by simp [faceLevel, abs_of_nonneg h0]⟩
    · exact ⟨false, by simp [faceLevel, abs_of_nonpos h0]⟩
  set e := min ε |(t : ℝ)| with he
  have he0 : 0 < e := lt_min hε (abs_pos.2 ht0)
  have he1 : e ≤ 1 := (min_le_right _ _).trans (abs_le.2 t.2)
  set L := e / 2
  set r := e / 4
  have hrL : r < L := by simp only [r, L]; linarith
  have hL1 : L < 1 := by simp only [L]; linarith
  have hL0 : 0 < L := by simp only [L]; linarith
  have hLt : L < |(t : ℝ)| := by simp only [L]; linarith [min_le_right ε |(t : ℝ)|]
  have hLε : L < ε := by simp only [L]; linarith [min_le_left ε |(t : ℝ)|]
  set s₀ : Icc (-1 : ℝ) 1 := scaleLevel ⟨hL0, hL1.le⟩ (faceLevel b)
  have hs₀ : (faceLevel b : ℝ) * s₀ = L := by
    show (faceLevel b : ℝ) * (L * faceLevel b) = L
    rw [mul_left_comm, faceLevel_mul_self, mul_one]
  -- the two radii
  have hlev : ∀ a : I, (1 - (a : ℝ)) * s₀ + a * t ∈ Icc (-1 : ℝ) 1 := fun a =>
    (convex_Icc (-1 : ℝ) 1) s₀.2 t.2 (sub_nonneg.2 a.2.2) a.2.1 (sub_add_cancel 1 _)
  let rad : closedBall (0 : E2) 1 → I → W := fun z a => K.slab i (z, ⟨_, hlev a⟩)
  let radial : ∀ z, Path (K.slab i (z, s₀)) (K.slab i (z, t)) := fun z =>
    { toFun := rad z
      continuous_toFun := (h.isEmbedding i).continuous.comp (by fun_prop)
      source' := congrArg (K.slab i) (Prod.ext rfl (Subtype.ext (by simp)))
      target' := congrArg (K.slab i) (Prod.ext rfl (Subtype.ext (by simp))) }
  have hlevb : ∀ a : I, (faceLevel b : ℝ) * ((1 - (a : ℝ)) * s₀ + a * t) =
      (1 - (a : ℝ)) * L + a * |(t : ℝ)| := fun a => by
    rw [← hs₀, ← hb]
    ring
  have hradi : ∀ z, Injective (radial z) := fun z a a' e' => by
    have e'' : (1 - (a : ℝ)) * s₀ + a * t = (1 - (a' : ℝ)) * s₀ + a' * t :=
      congrArg (fun w : Slab => (w.2 : ℝ)) ((h.isEmbedding i).injective e')
    have := congrArg (fun x => (faceLevel b : ℝ) * x) e''
    simp only [hlevb] at this
    refine Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hLt.ne') ?_)
    linarith
  have hsep : Disjoint (range (radial u)) (range (radial v)) := disjoint_left.2 <| by
    rintro _ ⟨a, rfl⟩ ⟨a', e'⟩
    exact huv (congrArg Prod.fst ((h.isEmbedding i).injective e')).symm
  have hoffγ : ∀ z, K.slab i (z, s₀) ∉ range γ := fun z ⟨a, ha⟩ => by
    have := hεγ a i (z, s₀) ha
    rw [← abs_faceLevel_mul b, hs₀, abs_of_pos hL0] at this
    linarith
  obtain ⟨δ, hδ, hδr⟩ := exists_injective_path_between_ends (hradi u) (hradi v) hγ hsep
    (hoffγ u) (hoffγ v)
  have hcases : ∀ a, (∃ z a', (z = u ∨ z = v) ∧ δ a = radial z a') ∨ δ a ∈ range γ := fun a => by
    rcases hδr (mem_range_self a) with (⟨a', e'⟩ | h') | ⟨a', e'⟩
    exacts [.inl ⟨u, a', .inl rfl, e'.symm⟩, .inr h', .inl ⟨v, a', .inr rfl, e'.symm⟩]
  have hnorm : ∀ {z}, z = u ∨ z = v → ‖(z : E2)‖ = 1 ∧ z ∉ K.crossings i := fun hz => by
    rcases hz with rfl | rfl
    exacts [⟨hu, huc⟩, ⟨hv, hvc⟩]
  have hδp : ∀ a, δ a ∈ K.paint := fun a => by
    rcases hcases a with ⟨z, a', hz, e'⟩ | ⟨a', e'⟩
    · exact e' ▸ (h.mem_iff i (z, ⟨_, hlev a'⟩)).2 (hnorm hz).1
    · exact e' ▸ (hγX a').1
  have hδs : range δ ∩ K.seam ⊆ range γ ∩ K.seam := by
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    rcases hcases a with ⟨z, a', hz, e'⟩ | h'
    · have hmem : radial z a' ∈ K.seam := e' ▸ ha
      exact absurd ⟨(hnorm hz).1, (htr.slab_mem_seam_iff i z ⟨_, hlev a'⟩ (hnorm hz).1).1 hmem⟩
        (hnorm hz).2
    · exact ⟨h', ha⟩
  have hthin : ∀ a l w, δ a = K.slab l w → r < |(w.2 : ℝ)| := by
    intro a l w e'
    rcases hcases a with ⟨z, a', -, e''⟩ | ⟨a', e''⟩
    · obtain ⟨-, hw⟩ := slab_apply_eq h.isEmbedding h.disjoint (e''.symm.trans e')
      rw [← hw, ← abs_faceLevel_mul b, hlevb]
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      nlinarith [a'.2.1, a'.2.2]
    · linarith [hεγ a' l w (e''.trans e')]
  have hbeside : ∀ a, a ≠ 0 → a ≠ 1 → ∀ w, δ a = K.slab i w →
      (faceLevel b : ℝ) * w.2 ∉ Icc r L := by
    intro a ha0 ha1 w e' hw
    rcases hcases a with ⟨z, a', hz, e''⟩ | ⟨a', e''⟩
    · have hw' : (z, (⟨_, hlev a'⟩ : Icc (-1 : ℝ) 1)) = w :=
        (h.isEmbedding i).injective (e''.symm.trans e')
      rw [← hw', hlevb] at hw
      have : (a' : ℝ) = 0 := by nlinarith [hw.2, a'.2.1]
      rcases hz with rfl | rfl
      · exact ha0 (hδ (e''.trans ((congrArg (radial z) (Subtype.ext this : a' = 0)).trans
          ((radial z).source.trans δ.source.symm))))
      · exact ha1 (hδ (e''.trans ((congrArg (radial z) (Subtype.ext this : a' = 0)).trans
          ((radial z).source.trans δ.target.symm))))
    · have := hεγ a' i w (e''.trans e')
      rw [← abs_faceLevel_mul b] at this
      linarith [hw.2, abs_of_pos
        (lt_of_lt_of_le (show (0 : ℝ) < r by simp only [r]; linarith) hw.1)]
  obtain ⟨A, hA, hA1, hAu, hAv, hcard⟩ := hK.exists_rimArc_ncard_le (j := i) (b := b)
    (r := r) (L := L) (by simp only [r]; linarith) hrL hL1 hu hv huc hvc (β := δ) hδ hδp
    hthin hbeside
    (hfin.subset hδs) (hchange δ hδ hδp hδs)
  exact ⟨A, hA, hA1, hAu, hAv, hcard.trans (ncard_le_ncard hδs hfin)⟩

variable [CompactSpace W]

/-- In a crossing minimal carving a piece of a colour reaches each face along one arc of its rim. -/
theorem IsCrossingMinimal.isFaceUniqueIn (hW : IsTopologicalManifoldWithBoundary 3 W)
    (hK : K.IsCrossingMinimal) {X : Set W} (hX : X = K.outer ∨ X = K.bandSides) :
    K.IsFaceUniqueIn X := by
  intro i t ht0 u v hu hv huc hvc hmem
  rcases eq_or_ne u v with rfl | huv
  · exact mem_connectedComponentIn ⟨hu, huc⟩
  have hne : K.slab i (u, t) ≠ K.slab i (v, t) := fun e =>
    huv (congrArg Prod.fst ((K.slabsInBody.isEmbedding i).injective e))
  obtain ⟨γ, hγ, hγX, hγs⟩ := exists_arc_offSeam hW hX (isClosed_middles K) hne hmem
  have hXp : X ⊆ K.paint := by
    rcases hX with rfl | rfl
    exacts [subset_union_left, subset_union_right]
  have hnone : range γ ∩ K.seam = ∅ := eq_empty_of_forall_notMem <| by
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [γ.source] at ha
      exact huc ⟨hu, (hK.isTransverse.slab_mem_seam_iff i u t hu).1 ha⟩
    rcases eq_or_ne a 1 with rfl | ha1
    · rw [γ.target] at ha
      exact hvc ⟨hv, (hK.isTransverse.slab_mem_seam_iff i v t hv).1 ha⟩
    exact hγs a ha0 ha1 ha
  obtain ⟨A, hA, hA1, hAu, hAv, hcard⟩ := hK.exists_rimArc_of_arc ht0 hu hv huc hvc huv hγ
    (fun s => ⟨hXp (hγX s).1, (hγX s).2⟩) (hnone ▸ finite_empty)
    (fun δ _ _ hsub y hy => absurd (hsub hy) (hnone ▸ notMem_empty y))
  rw [hnone, ncard_empty, Nat.le_zero,
    ncard_eq_zero ((hK.isTransverse.finite_crossings i).inter_of_right A)] at hcard
  refine hA.subset_connectedComponentIn hAu ?_ hAv
  exact fun z hz => ⟨hA1 hz, fun hc => eq_empty_iff_forall_notMem.1 hcard z ⟨hz, hc⟩⟩

/-- When the pieces of the colours at a point of the seam both reach a side of a rim, they reach
one crossing there. -/
theorem IsCrossingMinimal.exists_crossing_of_both_colours
    (hW : IsTopologicalManifoldWithBoundary 3 W) (hK : K.IsCrossingMinimal) {x : W}
    (hx : x ∈ K.seam) (i : Fin K.numSlabs) (t : Icc (-1 : ℝ) 1) (ht0 : (t : ℝ) ≠ 0)
    (u v : closedBall (0 : E2) 1) (hu : ‖(u : E2)‖ = 1) (hv : ‖(v : E2)‖ = 1)
    (huo : K.slab i (u, t) ∈ connectedComponentIn (K.outer \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x)
    (hvb : K.slab i (v, t) ∈ connectedComponentIn (K.bandSides \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x) :
    ∃ c ∈ K.crossings i,
      K.slab i (c, t) ∈ connectedComponentIn (K.outer \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x ∧
      K.slab i (c, t) ∈ connectedComponentIn (K.bandSides \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x := by
  classical
  have htr := hK.isTransverse
  have hc : Continuous fun z => K.slab i (z, t) :=
    (K.slabsInBody.isEmbedding i).continuous.comp (by fun_prop)
  -- a piece of the rim in a colour off the middles stays in its piece
  have hmove : ∀ {X : Set W} {S : Set (closedBall (0 : E2) 1)} {z z'}, IsPreconnected S →
      z ∈ S → z' ∈ S → (∀ a ∈ S, ‖(a : E2)‖ = 1 ∧ K.slab i (a, t) ∈ X) →
      K.slab i (z, t) ∈ connectedComponentIn (X \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x →
      K.slab i (z', t) ∈ connectedComponentIn (X \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x := by
    intro X S z z' hS hz hz' hSX h
    rw [connectedComponentIn_eq h]
    refine (hS.image _ hc.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hz) ?_
      (mem_image_of_mem _ hz')
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨(hSX a ha).2, fun hm => ht0 ((mem_middles_iff (hSX a ha).1).1 hm)⟩
  obtain ⟨u', S, hu'c, hu', hS, huS, hu'S, hSX⟩ := htr.exists_noncrossing (.inl rfl) hu t
    (connectedComponentIn_subset _ _ huo).1
  obtain ⟨v', S', hv'c, hv', hS', hvS', hv'S', hS'X⟩ := htr.exists_noncrossing (.inr rfl) hv t
    (connectedComponentIn_subset _ _ hvb).1
  have huo' := hmove hS huS hu'S hSX huo
  have hvb' := hmove hS' hvS' hv'S' hS'X hvb
  have huO := (connectedComponentIn_subset _ _ huo').1
  have hvB := (connectedComponentIn_subset _ _ hvb').1
  have hus : K.slab i (u', t) ∉ K.seam := fun h =>
    hu'c ⟨hu', (htr.slab_mem_seam_iff i u' t hu').1 h⟩
  have hvs : K.slab i (v', t) ∉ K.seam := fun h =>
    hv'c ⟨hv', (htr.slab_mem_seam_iff i v' t hv').1 h⟩
  have huv : u' ≠ v' := fun e => hus (K.outer_inter_bandSides.le ⟨huO, e ▸ hvB⟩)
  -- an arc through the point
  obtain ⟨γ₁, hγ₁, hγ₁X, hγ₁s⟩ := exists_arc_offSeam hW (.inl rfl) (isClosed_middles K)
    (fun e : x = K.slab i (u', t) => hus (e ▸ hx)) huo'
  obtain ⟨γ₂, hγ₂, hγ₂X, hγ₂s⟩ := exists_arc_offSeam hW (.inr rfl) (isClosed_middles K)
    (fun e : x = K.slab i (v', t) => hvs (e ▸ hx)) hvb'
  have hone₁ : range γ₁ ∩ K.seam ⊆ {x} := by
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact γ₁.source
    rcases eq_or_ne a 1 with rfl | ha1
    · exact absurd (γ₁.target ▸ ha) hus
    exact absurd ha (hγ₁s a ha0 ha1)
  have hone₂ : range γ₂ ∩ K.seam ⊆ {x} := by
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact γ₂.source
    rcases eq_or_ne a 1 with rfl | ha1
    · exact absurd (γ₂.target ▸ ha) hvs
    exact absurd ha (hγ₂s a ha0 ha1)
  have hγ : Injective (γ₁.symm.trans γ₂) := by
    refine injective_trans (fun a a' e => unitInterval.symm_bijective.injective (hγ₁ e)) hγ₂
      fun y hy => hone₂ ⟨hy.2, ?_⟩
    rw [Path.symm_range] at hy
    obtain ⟨⟨a, rfl⟩, a', e⟩ := hy
    exact K.outer_inter_bandSides.le ⟨(hγ₁X a).1, e ▸ (hγ₂X a').1⟩
  have hseam : range (γ₁.symm.trans γ₂) ∩ K.seam ⊆ {x} := by
    rw [Path.trans_range, Path.symm_range, union_inter_distrib_right]
    exact union_subset hone₁ hone₂
  obtain ⟨A, hA, hA1, hAu, hAv, hcard⟩ := hK.exists_rimArc_of_arc ht0 hu' hv' hu'c hv'c huv hγ
    (fun a => by
      rcases (Path.trans_range γ₁.symm γ₂).le (mem_range_self a) with h | ⟨a', e⟩
      · obtain ⟨a', e⟩ := (Path.symm_range (γ := γ₁)).le h
        exact e ▸ ⟨.inl (hγ₁X a').1, (hγ₁X a').2⟩
      · exact e ▸ ⟨.inr (hγ₂X a').1, (hγ₂X a').2⟩)
    ((finite_singleton x).subset hseam) fun {s} δ hδ hδp hδs y hy => by
      -- the colour changes at the point
      have hyx : y = x := hseam (hδs hy)
      rw [hyx] at hy ⊢
      obtain ⟨⟨a₀, ha₀⟩, -⟩ := hy
      have hδ0 : δ 0 ∈ K.outer ∧ δ 0 ∉ K.seam := by
        rw [δ.source]
        exact ⟨(htr.slab_mem_colour_iff (.inl rfl) i u' t s).1 huO, fun h =>
          hu'c ⟨hu', (htr.slab_mem_seam_iff i u' s hu').1 h⟩⟩
      have hδ1 : δ 1 ∈ K.bandSides ∧ δ 1 ∉ K.seam := by
        rw [δ.target]
        exact ⟨(htr.slab_mem_colour_iff (.inr rfl) i v' t s).1 hvB, fun h =>
          hv'c ⟨hv', (htr.slab_mem_seam_iff i v' s hv').1 h⟩⟩
      have h0 : 0 < (a₀ : ℝ) := a₀.2.1.lt_of_ne fun e =>
        hδ0.2 (by rw [show (0 : I) = a₀ from Subtype.ext e, ha₀]; exact hx)
      have h1 : (a₀ : ℝ) < 1 := a₀.2.2.lt_of_ne fun e =>
        hδ1.2 (by rw [show (1 : I) = a₀ from Subtype.ext e.symm, ha₀]; exact hx)
      have key : ∀ (J : Set I) (P Q : Set W), IsPreconnected J → a₀ ∉ J → IsClosed P →
          IsClosed Q → P ∪ Q = K.paint → P ∩ Q = K.seam → (∃ a ∈ J, δ a ∈ P ∧ δ a ∉ K.seam) →
          δ '' J ⊆ range δ \ Q := by
        intro J P Q hJ haJ hP hQ hcov hPQ ⟨a, ha, haP, has⟩
        have hoff : δ '' J ∩ (P ∩ Q) = ∅ := eq_empty_of_forall_notMem <| by
          rintro _ ⟨⟨a', ha', rfl⟩, h'⟩
          have := hseam (hδs ⟨mem_range_self a', hPQ.le h'⟩)
          exact haJ (hδ (ha₀.trans (this : δ a' = x).symm) ▸ ha')
        rcases isPreconnected_iff_subset_of_disjoint_closed.1
          (hJ.image δ δ.continuous.continuousOn) P Q hP hQ
          (by rintro _ ⟨a', -, rfl⟩; exact hcov ▸ hδp a') hoff with h | h
        · exact fun y hy => ⟨image_subset_range _ _ hy, fun hQy =>
            eq_empty_iff_forall_notMem.1 hoff y ⟨hy, h hy, hQy⟩⟩
        · exact absurd (hPQ.le ⟨haP, h (mem_image_of_mem δ ha)⟩) has
      have hJ₁ : δ '' Iio a₀ ⊆ range δ \ K.bandSides := key _ _ _ isPreconnected_Iio
        self_notMem_Iio isClosed_outer isClosed_bandSides rfl K.outer_inter_bandSides
        ⟨0, h0, hδ0⟩
      have hJ₂ : δ '' Ioi a₀ ⊆ range δ \ K.outer := key _ _ _ isPreconnected_Ioi
        self_notMem_Ioi isClosed_bandSides isClosed_outer (union_comm _ _) bandSides_inter_outer
        ⟨1, h1, hδ1⟩
      rw [← ha₀]
      exact ⟨closure_mono hJ₂ (image_closure_subset_closure_image δ.continuous
          (mem_image_of_mem δ (by rw [closure_Ioi' ⟨1, h1⟩]; exact self_mem_Ici))),
        closure_mono hJ₁ (image_closure_subset_closure_image δ.continuous
          (mem_image_of_mem δ (by rw [closure_Iio' ⟨0, h0⟩]; exact self_mem_Iic)))⟩
  have hcard' : (A ∩ K.crossings i).ncard ≤ 1 :=
    hcard.trans ((ncard_le_ncard hseam (finite_singleton x)).trans (ncard_singleton x).le)
  set P := (fun z => K.slab i (z, t)) ⁻¹' K.outer
  set Q := (fun z => K.slab i (z, t)) ⁻¹' K.bandSides
  have hP : IsClosed P := isClosed_outer.preimage hc
  have hQ : IsClosed Q := isClosed_bandSides.preimage hc
  have hAcov : A ⊆ P ∪ Q := fun z hz => (K.slabsInBody'.mem_iff i (z, t)).2 (hA1 hz)
  obtain ⟨c, hcA, hcP, hcQ⟩ := (isPreconnected_closed_iff.1 hA P Q hP hQ hAcov
    ⟨u', hAu, huO⟩ ⟨v', hAv, hvB⟩)
  have hcc : ∀ z ∈ A, z ∈ P → z ∈ Q → z ∈ K.crossings i := fun z hz h h' =>
    ⟨hA1 hz, (htr.slab_mem_seam_iff i z t (hA1 hz)).1 (K.outer_inter_bandSides.le ⟨h, h'⟩)⟩
  have hfinA : (A ∩ K.crossings i).Finite := (htr.finite_crossings i).inter_of_right A
  have honly : ∀ z ∈ A, z ∈ P → z ∈ Q → z = c := fun z hz h h' =>
    ncard_le_one_iff hfinA |>.1 hcard' ⟨hz, hcc z hz h h'⟩ ⟨hcA, hcc c hcA hcP hcQ⟩
  -- the part in each colour is connected
  have hhalf : ∀ {P Q : Set (closedBall (0 : E2) 1)}, IsClosed P → IsClosed Q → A ⊆ P ∪ Q →
      c ∈ P → (∀ z ∈ A, z ∈ P → z ∈ Q → z = c) → IsPreconnected (A ∩ P) := by
    intro P Q hP hQ hcov hcP honly
    refine isPreconnected_iff_subset_of_disjoint_closed.2 fun C₁ C₂ h₁ h₂ hsub hdis => ?_
    wlog hc₁ : c ∈ C₁ generalizing C₁ C₂
    · exact (this C₂ C₁ h₂ h₁ (union_comm C₁ C₂ ▸ hsub) (inter_comm C₁ C₂ ▸ hdis)
        ((hsub ⟨hcA, hcP⟩).resolve_left hc₁)).symm
    have hc₂ : c ∉ C₂ := fun h => eq_empty_iff_forall_notMem.1 hdis c ⟨⟨hcA, hcP⟩, hc₁, h⟩
    refine .inl fun z hz => ?_
    have hcovA : A ⊆ C₁ ∪ Q ∪ C₂ ∩ P := fun y hy => by
      by_cases hyP : y ∈ P
      · exact (hsub ⟨hy, hyP⟩).elim (fun h => .inl (.inl h)) fun h => .inr ⟨h, hyP⟩
      · exact .inl (.inr ((hcov hy).resolve_left hyP))
    have hdisA : A ∩ ((C₁ ∪ Q) ∩ (C₂ ∩ P)) = ∅ :=
      eq_empty_of_forall_notMem fun y ⟨hyA, h, hy2, hyP⟩ => h.elim
        (fun hy1 => eq_empty_iff_forall_notMem.1 hdis y ⟨⟨hyA, hyP⟩, hy1, hy2⟩)
        fun hyQ => hc₂ (honly y hyA hyP hyQ ▸ hy2)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hA (C₁ ∪ Q) (C₂ ∩ P) (h₁.union hQ)
      (h₂.inter hP) hcovA hdisA with h | h
    · exact (hsub hz).elim id fun hz2 => (h hz.1).elim id fun hzQ =>
        absurd (honly z hz.1 hz.2 hzQ ▸ hz2) hc₂
    · exact absurd (h hcA).1 hc₂
  refine ⟨c, hcc c hcA hcP hcQ, ?_, ?_⟩
  · exact hmove (hhalf hP hQ hAcov hcP honly) ⟨hAu, huO⟩ ⟨hcA, hcP⟩
      (fun a ha => ⟨hA1 ha.1, ha.2⟩) huo'
  · exact hmove (hhalf hQ hP (union_comm P Q ▸ hAcov) hcQ fun z hz h h' => honly z hz h' h)
      ⟨hAv, hvB⟩ ⟨hcA, hcQ⟩ (fun a ha => ⟨hA1 ha.1, ha.2⟩) hvb'

end Carving

end Canon

end
