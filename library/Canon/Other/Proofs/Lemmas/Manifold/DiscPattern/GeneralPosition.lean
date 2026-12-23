import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Transversal
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Perturb
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Refine
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.Lemmas

/-!
# Moving a spanning disc to general position

The vertices off the rim of a spanning disc are moved one after another, each off the planes
through three points of a finite set: the vertices of a placed complex and those of the disc.
Then a simplex of the disc meets one of the complex, the two with at most four vertices together,
only in the hull of its rim vertices, so not at all when the rim misses the complex.

## Main results

* `Canon.DiscPattern.exists_notMem_affineSpan`: a point moves a little off finitely many planes.
* `Canon.DiscPattern.exists_isGeneric`: a spanning disc moves a little to general position.
-/

noncomputable section

namespace Canon.DiscPattern

open Finset TriangleSurface Module

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point moves a little off every plane through three of finitely many given points. -/
theorem exists_notMem_affineSpan (S : Finset E) (v : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w, ‖w - v‖ < δ ∧ ∀ P ⊆ S, P.card ≤ 3 → w ∉ affineSpan ℝ (P : Set E) := by
  classical
  have hd : Dense (⋂ P ∈ ((S.powerset.filter fun P => P.card ≤ 3 : Finset (Finset E)) :
      Set (Finset E)), ((affineSpan ℝ (P : Set E) : Set E))ᶜ) := by
    refine dense_biInter_of_isOpen
      (fun P _ => (AffineSubspace.closed_of_finiteDimensional _).isOpen_compl)
      (finite_toSet _).countable fun P hP => interior_eq_empty_iff_dense_compl.1 ?_
    by_contra hne
    have htop : affineSpan ℝ (P : Set E) = ⊤ := top_le_iff.1
      ((isOpen_interior.affineSpan_eq_top (Set.nonempty_iff_ne_empty.2 hne)).ge.trans
        (affineSpan_le.2 interior_subset))
    have hdir : vectorSpan ℝ (P : Set E) = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    have hP3 : P.card ≤ 3 := (mem_filter.1 (mem_coe.1 hP)).2
    rcases Nat.eq_zero_or_pos P.card with h0 | h0
    · simp [card_eq_zero.1 h0] at hdir
    · have := finrank_vectorSpan_image_finset_le ℝ (id : E → E) P (n := P.card - 1) (by omega)
      rw [image_id, hdir, finrank_top, finrank_euclideanSpace_fin] at this
      omega
  obtain ⟨w, hw, hwS⟩ := hd.inter_open_nonempty _ Metric.isOpen_ball ⟨v, Metric.mem_ball_self hδ⟩
  refine ⟨w, by rwa [← dist_eq_norm], fun P hPS hP3 => ?_⟩
  exact Set.mem_iInter₂.1 hwS P (by simp [hPS, hP3])

/-- A hull with one more point meets another hull nowhere new, when the point is off their
planes. -/
private theorem inter_convexHull_insert_subset {P Q : Set E} {w : E}
    (hw : w ∉ affineSpan ℝ (P ∪ Q)) :
    convexHull ℝ P ∩ convexHull ℝ (insert w Q) ⊆ convexHull ℝ Q := by
  rintro p ⟨hpP, hp⟩
  have hP : p ∈ affineSpan ℝ (P ∪ Q) :=
    affineSpan_mono ℝ Set.subset_union_left (convexHull_subset_affineSpan P hpP)
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · rw [insert_empty_eq, convexHull_singleton, Set.mem_singleton_iff] at hp
    exact absurd (hp ▸ hP) hw
  rw [convexHull_insert hQ, convexJoin_singleton_left, Set.mem_iUnion₂] at hp
  obtain ⟨r, hr, a, b, ha, -, hab, rfl⟩ := hp
  have hR : r ∈ affineSpan ℝ (P ∪ Q) :=
    affineSpan_mono ℝ Set.subset_union_right (convexHull_subset_affineSpan Q hr)
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    simpa [hab] using hr
  refine absurd ?_ hw
  convert AffineMap.lineMap_mem (a⁻¹) hR hP using 1
  rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha.ne',
    one_smul]
  have : a⁻¹ * b = a⁻¹ - 1 := by
    rw [eq_sub_iff_add_eq, ← inv_mul_cancel₀ ha.ne', ← mul_add, add_comm, hab, mul_one]
  rw [this]
  module

variable {V : Type*} [DecidableEq E]

/-- The points of `U` move a little, until simplices on few points meet the given simplices only
in the hulls of their other points. -/
private theorem exists_move (x : V → E) (A₀ : Finset V) (W : Finset E) {δ : ℝ} (hδ : 0 < δ)
    (U : Finset E) : ∃ y : E → E, (∀ v ∉ U, y v = v) ∧ (∀ v, ‖y v - v‖ < δ) ∧
      ∀ A ⊆ A₀, ∀ B ⊆ W, A.card + B.card ≤ 4 →
        convexHull ℝ (x '' (A : Set V)) ∩ convexHull ℝ (y '' (B : Set E)) ⊆
          convexHull ℝ (y '' ((B \ U : Finset E) : Set E)) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨id, fun v _ => rfl, fun v => by simpa using hδ, fun A _ B _ _ => by simp⟩
  | insert z U hz ih =>
    obtain ⟨y, hy, hyd, hI⟩ := ih
    obtain ⟨w, hw, hoff⟩ := exists_notMem_affineSpan (A₀.image x ∪ W.image y) z hδ
    have hsame : ∀ {B : Finset E}, z ∉ B → Function.update y z w '' (B : Set E) = y '' B :=
      fun {B} h => Set.image_congr fun v hv =>
        Function.update_of_ne (ne_of_mem_of_not_mem (mem_coe.1 hv) h) _ _
    refine ⟨Function.update y z w, fun v hv => ?_, fun v => ?_, fun A hA B hB hAB => ?_⟩
    · rw [mem_insert, not_or] at hv
      rw [Function.update_of_ne hv.1, hy v hv.2]
    · rcases eq_or_ne v z with rfl | h
      · rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact hyd v
    rw [sdiff_insert, hsame (notMem_erase z _)]
    by_cases hzB : z ∈ B
    · have hB' : Function.update y z w '' (B : Set E) = insert w (y '' (B.erase z : Finset E)) := by
        conv_lhs => rw [← insert_erase hzB, coe_insert, Set.image_insert_eq, Function.update_self,
          hsame (notMem_erase z B)]
      have hcard : A.card + (B.erase z).card ≤ 3 := by
        have := card_erase_add_one hzB
        omega
      have hoff' : w ∉ affineSpan ℝ (x '' (A : Set V) ∪ y '' (B.erase z : Finset E)) := by
        rw [← coe_image, ← coe_image, ← coe_union]
        exact hoff _ (union_subset_union (image_subset_image hA)
          (image_subset_image ((erase_subset _ _).trans hB)))
          ((card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans hcard))
      rw [hB']
      refine fun p hp => ?_
      have := hI A hA (B.erase z) ((erase_subset _ _).trans hB) (by omega)
        ⟨hp.1, inter_convexHull_insert_subset hoff' hp⟩
      rwa [erase_sdiff_comm] at this
    · rw [hsame hzB, erase_eq_of_notMem fun h => hzB (mem_sdiff.1 h).1]
      exact hI A hA B hB hAB

variable [LinearOrder V] {K : TetraComplex V} {x : V → E} {T : Finset (Finset E)}

/-- A spanning disc without chord, with a vertex off the rim in every triangle and its rim off a
placed complex, moves a little, keeping its rim, to general position. -/
theorem exists_isGeneric {n : ℕ} {q : ℕ → E} (h : PLDisc.IsSpanningDisc T id n q) (hn : 0 < n)
    (hchord : ∀ d ∈ edges T, d ⊆ vertices (boundary T) → d ∈ boundary T)
    (hfree : ∀ t ∈ T, ∃ v ∈ t, v ∉ vertices (boundary T))
    (hrim : ∀ s ∈ K.tets, ∀ d ∈ boundary T,
      Disjoint (convexHull ℝ (x '' (s : Set V))) (convexHull ℝ (d : Set E)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : E → E, (∀ v ∈ vertices (boundary T), y v = v) ∧ (∀ v ∈ vertices T, ‖y v - v‖ < δ) ∧
      PLDisc.IsSpanningDisc (T.image (·.image y)) id n q ∧
      IsGeneric K x (T.image (·.image y)) := by
  obtain ⟨ε, hε, H⟩ := h.exists_perturb
  obtain ⟨y, hy, hyd, hI⟩ := exists_move x (K.tets.biUnion id) (vertices T) (lt_min hδ hε)
    (vertices T \ vertices (boundary T))
  have hfix : ∀ v ∈ vertices (boundary T), y v = v := fun v hv =>
    hy v fun h => (mem_sdiff.1 h).2 hv
  have hsp : PLDisc.IsSpanningDisc T y n q :=
    H y (fun v _ => (hyd v).trans_le (min_le_right _ _)) fun v hv => hfix v hv
  have hr := hsp.injOn
  have hb : boundary (T.image (·.image y)) = boundary T := by
    rw [boundary_image hr]
    refine (image_congr fun d hd => ?_).trans image_id
    exact (image_congr fun v hv => hfix v (mem_vertices.2 ⟨d, hd, hv⟩)).trans image_id
  -- a face and a simplex of the disc with at most four vertices together are apart
  have apart : ∀ s ∈ K.tets, ∀ A ⊆ s, ∀ t ∈ T, ∀ B ⊆ t, A.card + B.card ≤ 4 →
      Disjoint (convexHull ℝ (x '' (A : Set V))) (convexHull ℝ (y '' (B : Set E))) := by
    intro s hs A hA t ht B hB hAB
    rw [Set.disjoint_left]
    intro p hpA hpB
    have hp := hI A (hA.trans (subset_biUnion_of_mem id hs)) B (hB.trans (subset_vertices ht)) hAB
      ⟨hpA, hpB⟩
    rw [show B \ (vertices T \ vertices (boundary T)) = B ∩ vertices (boundary T) from by
        ext v
        simp only [mem_sdiff, mem_inter, not_and, not_not]
        exact ⟨fun h => ⟨h.1, h.2 (subset_vertices ht (hB h.1))⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩,
      Set.image_congr (g := id) fun v hv => hfix v (mem_inter.1 (mem_coe.1 hv)).2,
      Set.image_id] at hp
    set R := B ∩ vertices (boundary T)
    have hRt : R ⊆ t := inter_subset_left.trans hB
    obtain ⟨d, hd, hRd⟩ : ∃ d ∈ boundary T, R ⊆ d := by
      obtain ⟨v, hv, hvR⟩ := hfree t ht
      have h2 : R.card ≤ 2 := by
        have hle := card_le_card (show R ⊆ t.erase v from fun u hu =>
          mem_erase.2 ⟨fun e => hvR (e ▸ (mem_inter.1 hu).2), hRt hu⟩)
        rwa [card_erase_of_mem hv, h.card_eq t ht] at hle
      rcases h2.eq_or_lt with h2 | h2
      · exact ⟨R, hchord R (mem_edges.2 ⟨h2, t, ht, hRt⟩) inter_subset_right, subset_rfl⟩
      · obtain ⟨u, hu⟩ : R.Nonempty := coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨p, hp⟩)
        obtain ⟨d, hd, hud⟩ := mem_vertices.1 (mem_inter.1 hu).2
        exact ⟨d, hd, fun w hw => card_le_one.1 (by omega) w hw u hu ▸ hud⟩
    exact Set.disjoint_left.1 (hrim s hs d hd)
      (convexHull_mono (Set.image_mono (coe_subset.2 hA)) hpA)
      (convexHull_mono (coe_subset.2 hRd) hp)
  refine ⟨y, hfix, fun v _ => (hyd v).trans_le (min_le_left _ _), hsp.image hn,
    ⟨fun s hs a ha hmem => ?_, fun F hF u hu hmem => ?_, fun e he d hd => ?_, ?_⟩⟩
  · obtain ⟨t', ht', hp⟩ := mem_support.1 hmem
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
    rw [coe_image] at hp
    refine Set.disjoint_left.1 (apart s hs {a} (by simpa) t ht t subset_rfl ?_)
      (subset_convexHull ℝ _ ⟨a, by simp, rfl⟩) hp
    rw [card_singleton, h.card_eq t ht]
  · rw [vertices_image] at hu
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
    obtain ⟨s, hs, hFs, hF3⟩ := K.mem_triangles.1 hF
    refine Set.disjoint_left.1 (apart s hs F hFs t ht {v} (by simpa) ?_) hmem
      (subset_convexHull ℝ _ ⟨v, by simp, rfl⟩)
    rw [card_singleton, hF3]
  · rw [edges_image hr] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := mem_image.1 hd
    obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
    obtain ⟨hd2, t, ht, hdt⟩ := mem_edges.1 hd₀
    rw [coe_image]
    exact apart s hs e hes t ht d₀ hdt (by omega)
  · rw [hb]
    exact hrim

end Canon.DiscPattern
