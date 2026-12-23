import Canon.Other.Proofs.Lemmas.Knot.Virtual.Cellular
import Canon.Other.Proofs.Lemmas.Knot.Virtual.EdgeStrip
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The boundary of a face of a cellular link

A homotopy of two maps of an interval that fixes the ends may be built in pieces and in convex
domains of charts. When the regions off a projection are planes, the boundary of a monogon, bigon
or triangle of the projection, pushed into its face along the strips of its edges, bounds there:
one side is homotopic rel ends to the other.

## Main definitions

* `Canon.IntervalHomotopic`: homotopic rel ends on an interval, inside a set.

## Main results

* `Canon.SurfaceLink.IsCellular.intervalHomotopic_monogon`;
* `Canon.SurfaceLink.IsCellular.intervalHomotopic_bigon`;
* `Canon.SurfaceLink.IsCellular.intervalHomotopic_triangle`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Two maps are homotopic on an interval rel its ends inside a set. -/
def IntervalHomotopic (W : Set X) (a b : ℝ) (f g : ℝ → X) : Prop :=
  ∃ K : ℝ × ℝ → X, ContinuousOn K (Icc 0 1 ×ˢ Icc a b) ∧ MapsTo K (Icc 0 1 ×ˢ Icc a b) W ∧
    (∀ t ∈ Icc a b, K (0, t) = f t ∧ K (1, t) = g t) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, K (s, a) = f a ∧ K (s, b) = f b

namespace IntervalHomotopic

variable {W W' : Set X} {a b m : ℝ} {f f' g g' h : ℝ → X}

/-- A map is homotopic to itself. -/
theorem refl (hf : ContinuousOn f (Icc a b)) (hW : MapsTo f (Icc a b) W) :
    IntervalHomotopic W a b f f :=
  ⟨fun p => f p.2, hf.comp continuousOn_snd fun _ hp => hp.2, fun _ hp => hW hp.2,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- A larger set allows the same homotopies. -/
theorem mono (H : IntervalHomotopic W a b f g) (hW : W ⊆ W') : IntervalHomotopic W' a b f g :=
  let ⟨K, hK, hKW, hK', hKe⟩ := H
  ⟨K, hK, hKW.mono_right hW, hK', hKe⟩

/-- The last map is continuous. -/
theorem continuousOn_right (H : IntervalHomotopic W a b f g) : ContinuousOn g (Icc a b) := by
  obtain ⟨K, hK, -, hK', -⟩ := H
  exact (hK.comp (continuousOn_const.prodMk continuousOn_id) fun t ht =>
    ⟨right_mem_Icc.2 zero_le_one, ht⟩).congr fun t ht => (hK' t ht).2.symm

/-- The last map has its values in the set. -/
theorem mapsTo_right (H : IntervalHomotopic W a b f g) : MapsTo g (Icc a b) W := by
  obtain ⟨K, -, hKW, hK', -⟩ := H
  exact fun t ht => (hK' t ht).2 ▸ hKW (mk_mem_prod (right_mem_Icc.2 zero_le_one) ht)

/-- The ends of the last map are those of the first. -/
theorem ends (H : IntervalHomotopic W a b f g) (hab : a ≤ b) : g a = f a ∧ g b = f b := by
  obtain ⟨K, -, -, hK', hKe⟩ := H
  exact ⟨(hK' a ⟨le_rfl, hab⟩).2.symm.trans (hKe 1 (right_mem_Icc.2 zero_le_one)).1,
    (hK' b ⟨hab, le_rfl⟩).2.symm.trans (hKe 1 (right_mem_Icc.2 zero_le_one)).2⟩

/-- Maps equal on the interval can replace the two maps. -/
theorem congr (H : IntervalHomotopic W a b f g) (hab : a ≤ b) (hf : EqOn f f' (Icc a b))
    (hg : EqOn g g' (Icc a b)) : IntervalHomotopic W a b f' g' := by
  obtain ⟨K, hK, hKW, hK', hKe⟩ := H
  exact ⟨K, hK, hKW, fun t ht => ⟨(hK' t ht).1.trans (hf ht), (hK' t ht).2.trans (hg ht)⟩,
    fun s hs => ⟨(hKe s hs).1.trans (hf ⟨le_rfl, hab⟩), (hKe s hs).2.trans (hf ⟨hab, le_rfl⟩)⟩⟩

/-- Homotopies can be read backwards. -/
theorem symm (H : IntervalHomotopic W a b f g) (hab : a ≤ b) : IntervalHomotopic W a b g f := by
  obtain ⟨ha, hb⟩ := H.ends hab
  obtain ⟨K, hK, hKW, hK', hKe⟩ := H
  have hmaps : MapsTo (fun p : ℝ × ℝ => (1 - p.1, p.2)) (Icc 0 1 ×ˢ Icc a b)
      (Icc 0 1 ×ˢ Icc a b) :=
    fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  refine ⟨fun p => K (1 - p.1, p.2), hK.comp (by fun_prop) hmaps, fun p hp => hKW (hmaps hp),
    fun t ht => ⟨by simp [(hK' t ht).2], by simp [(hK' t ht).1]⟩, fun s hs => ?_⟩
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact ⟨(hKe _ hs').1.trans ha.symm, (hKe _ hs').2.trans hb.symm⟩

/-- Homotopies can be composed. -/
theorem trans (H : IntervalHomotopic W a b f g) (H' : IntervalHomotopic W a b g h) (hab : a ≤ b) :
    IntervalHomotopic W a b f h := by
  obtain ⟨ha, hb⟩ := H.ends hab
  obtain ⟨K, hK, hKW, hK', hKe⟩ := H
  obtain ⟨K', hL, hLW, hL', hLe⟩ := H'
  set M : ℝ × ℝ → X := fun p => if p.1 ≤ 1 / 2 then K (2 * p.1, p.2) else K' (2 * p.1 - 1, p.2)
  have h₁ : EqOn M (fun p => K (2 * p.1, p.2)) (Icc 0 (1 / 2) ×ˢ Icc a b) := fun p hp =>
    if_pos hp.1.2
  have h₂ : EqOn M (fun p => K' (2 * p.1 - 1, p.2)) (Icc (1 / 2) 1 ×ˢ Icc a b) := fun p hp => by
    by_cases hle : p.1 ≤ 1 / 2
    · have he : p.1 = 1 / 2 := le_antisymm hle hp.1.1
      simp only [M, if_pos hle, he]
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, (hK' p.2 hp.2).2, (hL' p.2 hp.2).1]
    · exact if_neg hle
  have hm₁ : MapsTo (fun p : ℝ × ℝ => (2 * p.1, p.2)) (Icc 0 (1 / 2) ×ˢ Icc a b)
      (Icc 0 1 ×ˢ Icc a b) :=
    fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hm₂ : MapsTo (fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) (Icc (1 / 2) 1 ×ˢ Icc a b)
      (Icc 0 1 ×ˢ Icc a b) :=
    fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hsplit : Icc (0 : ℝ) 1 ×ˢ Icc a b =
      Icc 0 (1 / 2) ×ˢ Icc a b ∪ Icc (1 / 2) 1 ×ˢ Icc a b := by
    rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  refine ⟨M, ?_, ?_, fun t ht => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩⟩
  · rw [hsplit]
    exact ((hK.comp (by fun_prop) hm₁).congr h₁).union_of_isClosed
      ((hL.comp (by fun_prop) hm₂).congr h₂) (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
  · rw [hsplit]
    rintro p (hp | hp)
    · rw [h₁ hp]; exact hKW (hm₁ hp)
    · rw [h₂ hp]; exact hLW (hm₂ hp)
  · simp [M, (hK' t ht).1]
  · simp only [M, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, if_false]
    norm_num [(hL' t ht).2]
  all_goals
    simp only [M]
    split_ifs with hs'
  · exact (hKe _ ⟨by linarith [hs.1], by linarith⟩).1
  · exact (hLe _ ⟨by linarith, by linarith [hs.2]⟩).1.trans ha
  · exact (hKe _ ⟨by linarith [hs.1], by linarith⟩).2
  · exact (hLe _ ⟨by linarith, by linarith [hs.2]⟩).2.trans hb

/-- Homotopies on two adjacent intervals make one. -/
theorem concat (H : IntervalHomotopic W a m f g) (H' : IntervalHomotopic W m b f g) (ham : a ≤ m)
    (hmb : m ≤ b) : IntervalHomotopic W a b f g := by
  obtain ⟨K, hK, hKW, hK', hKe⟩ := H
  obtain ⟨K', hL, hLW, hL', hLe⟩ := H'
  set M : ℝ × ℝ → X := fun p => if p.2 ≤ m then K p else K' p
  have h₁ : EqOn M K (Icc 0 1 ×ˢ Icc a m) := fun p hp => if_pos hp.2.2
  have h₂ : EqOn M K' (Icc 0 1 ×ˢ Icc m b) := fun p hp => by
    by_cases hle : p.2 ≤ m
    · have he : p = (p.1, m) := Prod.ext rfl (le_antisymm hle hp.2.1)
      simp only [M, if_pos hle]
      rw [he, (hKe p.1 hp.1).2, (hLe p.1 hp.1).1]
    · exact if_neg hle
  have hsplit : Icc (0 : ℝ) 1 ×ˢ Icc a b = Icc 0 1 ×ˢ Icc a m ∪ Icc 0 1 ×ˢ Icc m b := by
    rw [← prod_union, Icc_union_Icc_eq_Icc ham hmb]
  refine ⟨M, ?_, ?_, fun t ht => ?_, fun s hs => ⟨?_, ?_⟩⟩
  · rw [hsplit]
    exact (hK.congr h₁).union_of_isClosed (hL.congr h₂) (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
  · rw [hsplit]
    rintro p (hp | hp)
    · rw [h₁ hp]; exact hKW hp
    · rw [h₂ hp]; exact hLW hp
  · rcases le_total t m with h | h
    · rw [h₁ ⟨left_mem_Icc.2 zero_le_one, ht.1, h⟩, h₁ ⟨right_mem_Icc.2 zero_le_one, ht.1, h⟩]
      exact hK' t ⟨ht.1, h⟩
    · rw [h₂ ⟨left_mem_Icc.2 zero_le_one, h, ht.2⟩, h₂ ⟨right_mem_Icc.2 zero_le_one, h, ht.2⟩]
      exact hL' t ⟨h, ht.2⟩
  · rw [h₁ ⟨hs, le_rfl, ham⟩]
    exact (hKe s hs).1
  · rw [h₂ ⟨hs, hmb, le_rfl⟩]
    exact (hLe s hs).2

/-- Maps that factor through paths with common ends in a convex set are homotopic. -/
theorem of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {φ : E → X}
    (hC : Convex ℝ C) (hφ : ContinuousOn φ C) (hW : MapsTo φ C W) (hab : a ≤ b) {α β : ℝ → E}
    (hα : ContinuousOn α (Icc a b)) (hβ : ContinuousOn β (Icc a b)) (hαC : MapsTo α (Icc a b) C)
    (hβC : MapsTo β (Icc a b) C) (ha : α a = β a) (hb : α b = β b)
    (hf : ∀ t ∈ Icc a b, f t = φ (α t)) (hg : ∀ t ∈ Icc a b, g t = φ (β t)) :
    IntervalHomotopic W a b f g := by
  have hmaps : MapsTo (fun p : ℝ × ℝ => (1 - p.1) • α p.2 + p.1 • β p.2) (Icc 0 1 ×ˢ Icc a b) C :=
    fun p hp => hC (hαC hp.2) (hβC hp.2) (by linarith [hp.1.2]) hp.1.1 (by ring)
  refine ⟨fun p => φ ((1 - p.1) • α p.2 + p.1 • β p.2), hφ.comp ?_ hmaps,
    fun p hp => hW (hmaps hp), fun t ht => ⟨by simp [hf t ht], by simp [hg t ht]⟩, fun s _ => ?_⟩
  · exact ((continuousOn_const.sub continuousOn_fst).smul
      (hα.comp continuousOn_snd fun p hp => hp.2)).add
        (continuousOn_fst.smul (hβ.comp continuousOn_snd fun p hp => hp.2))
  · exact ⟨by simp [← ha, ← add_smul, hf a ⟨le_rfl, hab⟩],
      by simp [← hb, ← add_smul, hf b ⟨hab, le_rfl⟩]⟩

/-- A homotopy read along a path between the ends is a homotopy. -/
theorem comp (H : IntervalHomotopic W a b f g) {σ : ℝ → ℝ} {a' b' : ℝ}
    (hσ : ContinuousOn σ (Icc a' b')) (hmaps : MapsTo σ (Icc a' b') (Icc a b)) (ha : σ a' = a)
    (hb : σ b' = b) : IntervalHomotopic W a' b' (fun t => f (σ t)) fun t => g (σ t) := by
  obtain ⟨K, hK, hKW, hK', hKe⟩ := H
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1, σ p.2)) (Icc 0 1 ×ˢ Icc a' b') (Icc 0 1 ×ˢ Icc a b) :=
    fun p hp => ⟨hp.1, hmaps hp.2⟩
  exact ⟨fun p => K (p.1, σ p.2),
    hK.comp (continuousOn_fst.prodMk (hσ.comp continuousOn_snd fun p hp => hp.2)) hm,
    fun p hp => hKW (hm hp), fun t ht => hK' _ (hmaps ht),
    fun s hs => by simpa [ha, hb] using hKe s hs⟩

end IntervalHomotopic

/-- The trapezoid over a segment of length `ℓ` of height `η`. -/
def edgeTrapezoid (ℓ η : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ η ∧ z.2 ≤ z.1 ∧ z.1 + z.2 ≤ ℓ}

/-- The trapezoid is convex. -/
theorem convex_edgeTrapezoid (ℓ η : ℝ) : Convex ℝ (edgeTrapezoid ℓ η) := by
  rintro z ⟨h1, h2, h3, h4⟩ w ⟨k1, k2, k3, k4⟩ s t hs ht hst
  simp only [edgeTrapezoid, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  obtain rfl : t = 1 - s := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- A trapezoid over a segment lies in the wider neighbourhoods of the segment. -/
theorem edgeTrapezoid_subset_edgeRect {ℓ η r : ℝ} (hη : η < r) :
    edgeTrapezoid ℓ η ⊆ edgeRect ℓ r := fun z ⟨h1, h2, h3, h4⟩ =>
  mem_edgeRect.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The path along the upper edges of the trapezoid, in thirds of the unit interval. -/
def pushedEdge (ℓ η t : ℝ) : ℝ × ℝ :=
  (η * max 0 (min 1 (3 * t)) + (ℓ - 2 * η) * max 0 (min 1 (3 * t - 1)) +
      η * max 0 (min 1 (3 * t - 2)),
    η * (max 0 (min 1 (3 * t)) - max 0 (min 1 (3 * t - 2))))

/-- The pushed path is continuous. -/
theorem continuous_pushedEdge (ℓ η : ℝ) : Continuous (pushedEdge ℓ η) := by
  unfold pushedEdge
  fun_prop

/-- The pushed path climbs the first corner. -/
theorem pushedEdge_of_le {ℓ η t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 3) :
    pushedEdge ℓ η t = (η * (3 * t), η * (3 * t)) := by
  rw [pushedEdge, min_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_left ((min_le_right _ _).trans (by linarith)),
    max_eq_left ((min_le_right _ _).trans (by linarith))]
  simp

/-- The pushed path runs along the top. -/
theorem pushedEdge_of_mem {ℓ η t : ℝ} (h : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    pushedEdge ℓ η t = (η + (ℓ - 2 * η) * (3 * t - 1), η) := by
  rw [pushedEdge, min_eq_left (by linarith [h.1]), max_eq_right zero_le_one,
    min_eq_right (by linarith [h.2]), max_eq_right (by linarith [h.1]),
    max_eq_left ((min_le_right _ _).trans (by linarith [h.2]))]
  simp

/-- The pushed path descends to the second corner. -/
theorem pushedEdge_of_ge {ℓ η t : ℝ} (h : 2 / 3 ≤ t) (h1 : t ≤ 1) :
    pushedEdge ℓ η t = (ℓ - η * (3 - 3 * t), η * (3 - 3 * t)) := by
  rw [pushedEdge, min_eq_left (by linarith), max_eq_right zero_le_one,
    min_eq_left (by linarith), max_eq_right zero_le_one, min_eq_right (by linarith),
    max_eq_right (by linarith)]
  ext <;> ring

/-- The pushed path stays in the trapezoid. -/
theorem pushedEdge_mem {ℓ η t : ℝ} (hη : 0 ≤ η) (hℓ : 2 * η ≤ ℓ) (ht : t ∈ Icc (0 : ℝ) 1) :
    pushedEdge ℓ η t ∈ edgeTrapezoid ℓ η := by
  rcases le_total t (1 / 3) with h | h
  · rw [pushedEdge_of_le ht.1 h]
    exact ⟨mul_nonneg hη (by linarith [ht.1]), mul_le_of_le_one_right hη (by linarith), le_rfl,
      by nlinarith⟩
  rcases le_total t (2 / 3) with h' | h'
  · rw [pushedEdge_of_mem ⟨h, h'⟩]
    exact ⟨hη, le_rfl, le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith)),
      by nlinarith⟩
  · rw [pushedEdge_of_ge h' ht.2]
    exact ⟨mul_nonneg hη (by linarith [ht.2]), mul_le_of_le_one_right hη (by linarith),
      by nlinarith, by linarith⟩

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

/-- In a cellular link two paths off the projection with the same ends are homotopic there. -/
theorem IsCellular.intervalHomotopic (hc : L.IsCellular) {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → S.carrier} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfL : MapsTo f (Icc a b) L.shadowImageᶜ) (hgL : MapsTo g (Icc a b) L.shadowImageᶜ)
    (ha : f a = g a) (hb : f b = g b) :
    IntervalHomotopic L.shadowImageᶜ a b f g := by
  obtain ⟨φ, hinj, hφ, hrange⟩ := hc (f a) (hfL ⟨le_rfl, hab⟩)
  have hind : Topology.IsOpenEmbedding φ :=
    .of_continuous_injective_isOpenMap hφ.contMDiff.continuous hinj hφ.isOpenMap
  have hinC : ∀ {k : ℝ → S.carrier}, ContinuousOn k (Icc a b) →
      MapsTo k (Icc a b) L.shadowImageᶜ → k a = f a → ∀ t ∈ Icc a b, φ (invFun φ (k t)) = k t := by
    intro k hk hkL hka t ht
    refine invFun_eq ?_
    show k t ∈ range φ
    rw [hrange, ← hka]
    exact (isPreconnected_Icc.image _ hk).subset_connectedComponentIn
      (mem_image_of_mem _ ⟨le_rfl, hab⟩) hkL.image_subset (mem_image_of_mem _ ht)
  have hcont : ∀ {k : ℝ → S.carrier}, ContinuousOn k (Icc a b) →
      (∀ t ∈ Icc a b, φ (invFun φ (k t)) = k t) → ContinuousOn (invFun φ ∘ k) (Icc a b) :=
    fun hk he => hind.isInducing.continuousOn_iff.2 (hk.congr he)
  refine (IntervalHomotopic.of_convex (E := EuclideanSpace ℝ (Fin 2)) convex_univ
    hφ.contMDiff.continuous.continuousOn (W := range φ) (fun z _ => mem_range_self z) hab
    (hcont hf (hinC hf hfL rfl)) (hcont hg (hinC hg hgL ha.symm)) (mapsTo_univ _ _)
    (mapsTo_univ _ _) (by simp [ha]) (by simp [hb]) (fun t ht => (hinC hf hfL rfl t ht).symm)
    fun t ht => (hinC hg hgL ha.symm t ht).symm).mono ?_
  rw [hrange]
  exact connectedComponentIn_subset _ _

/-- Paths that agree near both ends and are off the projection between are homotopic. -/
theorem IsCellular.intervalHomotopic_of_eqOn (hc : L.IsCellular) {W : Set S.carrier}
    (hW : L.shadowImageᶜ ⊆ W) {a a₁ b₁ b : ℝ} (ha₁ : a ≤ a₁) (hab : a₁ ≤ b₁) (hb₁ : b₁ ≤ b)
    {f g : ℝ → S.carrier} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfW : MapsTo f (Icc a b) W) (hfL : MapsTo f (Icc a₁ b₁) L.shadowImageᶜ)
    (hgL : MapsTo g (Icc a₁ b₁) L.shadowImageᶜ) (hl : EqOn f g (Icc a a₁))
    (hr : EqOn f g (Icc b₁ b)) : IntervalHomotopic W a b f g := by
  have s₁ : Icc a a₁ ⊆ Icc a b := Icc_subset_Icc le_rfl (hab.trans hb₁)
  have s₂ : Icc a₁ b₁ ⊆ Icc a b := Icc_subset_Icc ha₁ hb₁
  have s₃ : Icc b₁ b ⊆ Icc a b := Icc_subset_Icc (ha₁.trans hab) le_rfl
  refine (((IntervalHomotopic.refl (hf.mono s₁) (hfW.mono_left s₁)).congr ha₁ (fun _ _ => rfl)
    hl).concat ((hc.intervalHomotopic hab (hf.mono s₂) (hg.mono s₂) hfL hgL
      (hl ⟨ha₁, le_rfl⟩) (hr ⟨le_rfl, hb₁⟩)).mono hW) ha₁ hab).concat
    ((IntervalHomotopic.refl (hf.mono s₃) (hfW.mono_left s₃)).congr hb₁ (fun _ _ => rfl) hr)
    (ha₁.trans hab) hb₁

namespace IsEdgeStrip

variable {p : Fin L.numComponents × ℝ} {δ ℓ ε₀ ε₁ r : ℝ} {ψ₀ ψ₁ c : ℝ × ℝ → S.carrier}

/-- Off the axis and the two ends a strip avoids the projection. -/
theorem notMem_shadowImage (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r) {z : ℝ × ℝ}
    (hz : z ∈ edgeRect ℓ r) (h2 : z.2 ≠ 0) (h0 : z.1 ≠ 0) (hℓ : z.1 ≠ ℓ) :
    c z ∉ L.shadowImage := by
  intro hmem
  obtain ⟨i, t, he⟩ : ∃ i t, L.shadow i t = c z := by simpa [shadowImage] using hmem
  rcases h.eq_shadow z hz (i, t) he with ⟨e, -⟩ | e | e
  exacts [h2 e, h0 e, hℓ e]

/-- A set that holds the edge and the regions holds the trapezoids over the edge. -/
theorem mapsTo_trapezoid (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r) {η : ℝ} (hη : η < r)
    {W : Set S.carrier} (hW : L.shadowImageᶜ ⊆ W) (hbot : ∀ u ∈ Icc (0 : ℝ) ℓ, c (u, 0) ∈ W) :
    MapsTo c (edgeTrapezoid ℓ η) W := fun z hz => by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rcases h1.eq_or_lt with he | hlt
  · rw [show z = (z.1, 0) from Prod.ext rfl he.symm]
    exact hbot _ ⟨by linarith, by linarith⟩
  · exact hW (h.notMem_shadowImage (edgeTrapezoid_subset_edgeRect hη ⟨h1, h2, h3, h4⟩) hlt.ne'
      (by linarith : 0 < z.1).ne' (by linarith : z.1 < ℓ).ne)

/-- The top of the pushed edge is off the projection. -/
theorem pushedEdge_notMem (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r) {η : ℝ} (hη0 : 0 < η)
    (hη : η < r) {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    c (pushedEdge ℓ η t) ∈ L.shadowImageᶜ := by
  have hℓ := h.two_mul_lt
  have hmem := edgeTrapezoid_subset_edgeRect hη
    (pushedEdge_mem (ℓ := ℓ) (t := t) hη0.le (by linarith)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [pushedEdge_of_mem ht] at hmem ⊢
  refine h.notMem_shadowImage hmem hη0.ne' ?_ ?_
  · simp only
    nlinarith [ht.1]
  · simp only
    nlinarith [ht.2]

/-- A reparametrised bottom is homotopic to the reparametrised pushed edge. -/
theorem intervalHomotopic_pushedEdge (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r) {η : ℝ}
    (hη0 : 0 < η) (hη : η < r) {W : Set S.carrier} (hW : L.shadowImageᶜ ⊆ W)
    (hbot : ∀ u ∈ Icc (0 : ℝ) ℓ, c (u, 0) ∈ W) {a b : ℝ} (hab : a ≤ b) {σ τ : ℝ → ℝ}
    (hσ : ContinuousOn σ (Icc a b)) (hτ : ContinuousOn τ (Icc a b))
    (hσI : MapsTo σ (Icc a b) (Icc 0 1)) (hτI : MapsTo τ (Icc a b) (Icc 0 1))
    (ha : σ a = 0 ∧ τ a = 0 ∨ σ a = 1 ∧ τ a = 1) (hb : σ b = 0 ∧ τ b = 0 ∨ σ b = 1 ∧ τ b = 1) :
    IntervalHomotopic W a b (fun t => c (ℓ * σ t, 0)) (fun t => c (pushedEdge ℓ η (τ t))) := by
  have hℓ := h.two_mul_lt
  have hℓ0 : 0 ≤ ℓ := by linarith [h.pos]
  have hp0 : pushedEdge ℓ η 0 = (0, 0) := by
    rw [pushedEdge_of_le le_rfl (by norm_num)]; simp
  have hp1 : pushedEdge ℓ η 1 = (ℓ, 0) := by
    rw [pushedEdge_of_ge (by norm_num) le_rfl]; simp
  refine IntervalHomotopic.of_convex (convex_edgeTrapezoid ℓ η)
    (h.smoothOn.continuousOn.mono (edgeTrapezoid_subset_edgeRect hη)) (h.mapsTo_trapezoid hη hW hbot) hab
    (α := fun t => (ℓ * σ t, 0)) (β := fun t => pushedEdge ℓ η (τ t))
    ((continuousOn_const.mul hσ).prodMk continuousOn_const)
    ((continuous_pushedEdge ℓ η).comp_continuousOn hτ) (fun t ht => ?_)
    (fun t ht => pushedEdge_mem hη0.le (by linarith) (hτI ht)) ?_ ?_ (fun _ _ => rfl) fun _ _ => rfl
  · obtain ⟨h1, h2⟩ := hσI ht
    exact ⟨le_rfl, hη0.le, mul_nonneg hℓ0 h1,
      by simpa using mul_le_of_le_one_right hℓ0 h2⟩
  · rcases ha with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e', hp0, hp1]
  · rcases hb with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e', hp0, hp1]

/-- The strip read from its other end. -/
theorem reverse (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r) :
    L.IsEdgeStrip (p.1, p.2 + δ * ℓ) (-δ) ℓ ε₁ ε₀ ψ₁ ψ₀ (fun z => c (ℓ - z.1, z.2)) r := by
  have hmem : ∀ {z : ℝ × ℝ}, z ∈ edgeRect ℓ r → (ℓ - z.1, z.2) ∈ edgeRect ℓ r := fun hz =>
    mem_edgeRect.2 ⟨⟨by linarith [(mem_edgeRect.1 hz).1.2], by linarith [(mem_edgeRect.1 hz).1.1]⟩,
      (mem_edgeRect.1 hz).2⟩
  have hd : ∀ z ∈ edgeRect ℓ r,
      Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun y => c (-1 * (y.1 - ℓ), 1 * y.2)) z) ∧
        (IsPositiveMapAt (fun y => c (-1 * (y.1 - ℓ), 1 * y.2)) z ↔
          (IsPositiveMapAt c (-1 * (z.1 - ℓ), 1 * z.2) ↔ (0 : ℝ) < -1 * 1)) := fun z hz => by
    have hz' : (-1 * (z.1 - ℓ), 1 * z.2) ∈ edgeRect ℓ r := by simpa using hmem hz
    exact isPositiveMapAt_comp_diag (by norm_num)
      ((h.smoothOn.contMDiffAt ((isOpen_edgeRect ℓ r).mem_nhds hz')).mdifferentiableAt (by simp))
      (h.bijective _ hz')
  have hfun : (fun z : ℝ × ℝ => c (ℓ - z.1, z.2)) = fun y => c (-1 * (y.1 - ℓ), 1 * y.2) := by
    funext y; simp
  refine ⟨h.pos, h.two_mul_lt, h.smoothOn.comp
    (show ContDiff ℝ ∞ fun z : ℝ × ℝ => (ℓ - z.1, z.2) by fun_prop).contMDiff.contMDiffOn
      fun z hz => hmem hz, fun z hz => by rw [hfun]; exact (hd z hz).1, fun u hu => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz w hw => ?_, fun z hz x hx => ?_⟩
  · simp only
    rw [h.axis (ℓ - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    congr 1
    ring
  · have hz' : (-z.1, z.2) ∈ ball (0 : ℝ × ℝ) r := by
      rw [mem_ball_zero_prod] at hz ⊢; simpa using hz
    simpa [sub_eq_add_neg] using h.finish _ hz'
  · have hz' : (-z.1, z.2) ∈ ball (0 : ℝ × ℝ) r := by
      rw [mem_ball_zero_prod] at hz ⊢; simpa using hz
    simpa using h.start _ hz'
  · rw [hfun, (hd z hz).2, (hd w hw).2,
      h.sign (-1 * (z.1 - ℓ), 1 * z.2) (by simpa using hmem hz) (-1 * (w.1 - ℓ), 1 * w.2)
        (by simpa using hmem hw)]
  · rcases h.eq_shadow _ (hmem hz) x hx with ⟨e, e'⟩ | e | e
    · refine .inl ⟨e, ?_⟩
      simp only at e' ⊢
      rwa [show p.2 + δ * ℓ + -δ * z.1 = p.2 + δ * (ℓ - z.1) by ring]
    · exact .inr (.inr (by linarith))
    · exact .inr (.inl (by linarith))

/-- Two strips meet in a corner when the second starts where the first ends, turned as the
crossing is. -/
theorem corner (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r) {p' : Fin L.numComponents × ℝ}
    {δ' ℓ' ε₀' ε₁' r' : ℝ} {ψ₂ c' : ℝ × ℝ → S.carrier}
    (h' : L.IsEdgeStrip p' δ' ℓ' ε₀' ε₁' (ψ₁ ∘ Prod.swap) ψ₂ c' r') (he₁ : ε₁ = δ')
    (he₀ : ε₀' = -δ) {v : ℝ} (hv : v ∈ Ico 0 (min r r')) : c (ℓ - v, v) = c' (v, v) := by
  have hr : |v| < r ∧ |v| < r' := by
    rw [abs_of_nonneg hv.1]
    exact ⟨hv.2.trans_le (min_le_left _ _), hv.2.trans_le (min_le_right _ _)⟩
  have h₁ := h.finish (-v, v) (mem_ball_zero_prod.2 ⟨by simpa using hr.1, hr.1⟩)
  rw [← sub_eq_add_neg] at h₁
  rw [h₁, h'.start (v, v) (mem_ball_zero_prod.2 ⟨hr.2, hr.2⟩), comp_apply, Prod.swap_prod_mk]
  simp [he₁, he₀]

end IsEdgeStrip

variable {W : Set S.carrier} {p p' p'' : Fin L.numComponents × ℝ}
  {δ ℓ ε₀ ε₁ r δ' ℓ' ε₀' ε₁' r' δ'' ℓ'' ε₀'' ε₁'' r'' : ℝ}
  {ψ₀ ψ₁ c ψ₀' ψ₁' c' ψ₀'' ψ₁'' c'' : ℝ × ℝ → S.carrier}

/-- The edge of a monogon is null homotopic. -/
theorem IsCellular.intervalHomotopic_monogon (hc : L.IsCellular)
    (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r) (hW : L.shadowImageᶜ ⊆ W)
    (hbot : ∀ u ∈ Icc (0 : ℝ) ℓ, c (u, 0) ∈ W)
    (hcorner : ∀ v ∈ Ico 0 r, c (ℓ - v, v) = c (v, v)) :
    IntervalHomotopic W 0 1 (fun t => c (ℓ * t, 0)) fun _ => c (0, 0) := by
  have hr := h.pos
  have hℓ := h.two_mul_lt
  set η := r / 2 with hη
  have hη0 : 0 < η := by positivity
  have hηr : η < r := by linarith
  have h₁ := h.intervalHomotopic_pushedEdge hη0 hηr hW hbot zero_le_one (σ := fun t => t)
    (τ := fun t => t) continuousOn_id continuousOn_id (fun t ht => ht) (fun t ht => ht)
    (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
  set w : ℝ → ℝ := fun t => η * min 1 (min (3 * t) (3 * (1 - t))) with hw
  have hwI : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Icc 0 η := fun t ht =>
    ⟨mul_nonneg hη0.le (le_min zero_le_one (le_min (by linarith [ht.1]) (by linarith [ht.2]))),
      mul_le_of_le_one_right hη0.le (min_le_left _ _)⟩
  have hdiag : MapsTo (fun t => (w t, w t)) (Icc 0 1) (edgeTrapezoid ℓ η) := fun t ht =>
    ⟨(hwI t ht).1, (hwI t ht).2, le_rfl, by simp only; linarith [(hwI t ht).2]⟩
  have hdiag' : ContinuousOn (fun t => (w t, w t)) (Icc 0 1) := by
    refine Continuous.continuousOn ?_; simp only [hw]; fun_prop
  have h₂ : IntervalHomotopic W 0 1 (fun t => c (pushedEdge ℓ η t)) fun t => c (w t, w t) := by
    refine hc.intervalHomotopic_of_eqOn hW (a₁ := 1 / 3) (b₁ := 2 / 3) (by norm_num) (by norm_num)
      (by norm_num) h₁.continuousOn_right
      ((h.smoothOn.continuousOn.mono (edgeTrapezoid_subset_edgeRect hηr)).comp hdiag' hdiag)
      h₁.mapsTo_right (fun t ht => h.pushedEdge_notMem hη0 hηr ht) (fun t ht => ?_)
      (fun t ht => ?_) fun t ht => ?_
    · have : w t = η := by
        simp only [hw]
        rw [min_eq_left (le_min (by linarith [ht.1]) (by linarith [ht.2])), mul_one]
      rw [this]
      exact h.notMem_shadowImage (edgeTrapezoid_subset_edgeRect hηr ⟨hη0.le, le_rfl, le_rfl, by
        simp only; linarith⟩) hη0.ne' hη0.ne' (by simp only; linarith)
    · simp only [hw, pushedEdge_of_le ht.1 ht.2]
      rw [min_eq_right ((min_le_left _ _).trans (by linarith [ht.2])),
        min_eq_left (by linarith [ht.2])]
    · simp only [hw, pushedEdge_of_ge ht.1 ht.2]
      rw [min_eq_right ((min_le_right _ _).trans (by linarith [ht.1])),
        min_eq_right (by linarith [ht.1]), show (3 : ℝ) * (1 - t) = 3 - 3 * t by ring]
      exact hcorner _ ⟨mul_nonneg hη0.le (by linarith [ht.2]), lt_of_le_of_lt
        (mul_le_of_le_one_right hη0.le (by linarith [ht.1])) hηr⟩
  refine (h₁.trans h₂ zero_le_one).trans ?_ zero_le_one
  exact .of_convex (convex_edgeTrapezoid ℓ η)
    (h.smoothOn.continuousOn.mono (edgeTrapezoid_subset_edgeRect hηr)) (h.mapsTo_trapezoid hηr hW hbot)
    zero_le_one hdiag' continuousOn_const hdiag
    (fun t _ => ⟨le_rfl, hη0.le, le_rfl, by simp only; linarith⟩) (by simp [hw]) (by simp [hw])
    (fun _ _ => rfl) fun _ _ => rfl

/-- The two edges of a bigon are homotopic. -/
theorem IsCellular.intervalHomotopic_bigon (hc : L.IsCellular)
    (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r)
    (h' : L.IsEdgeStrip p' δ' ℓ' ε₀' ε₁' ψ₀' ψ₁' c' r') (hW : L.shadowImageᶜ ⊆ W)
    (hbot : ∀ u ∈ Icc (0 : ℝ) ℓ, c (u, 0) ∈ W) (hbot' : ∀ u ∈ Icc (0 : ℝ) ℓ', c' (u, 0) ∈ W)
    (hend : ∀ v ∈ Ico 0 (min r r'), c (ℓ - v, v) = c' (v, v))
    (hend' : ∀ v ∈ Ico 0 (min r r'), c' (ℓ' - v, v) = c (v, v)) :
    IntervalHomotopic W 0 1 (fun t => c (ℓ * t, 0)) fun t => c' (ℓ' * (1 - t), 0) := by
  set η := min r r' / 2 with hη
  have hr : 0 < min r r' := lt_min h.pos h'.pos
  have hη0 : 0 < η := by positivity
  have hηr : η < r := by linarith [min_le_left r r']
  have hηr' : η < r' := by linarith [min_le_right r r']
  have h₁ := h.intervalHomotopic_pushedEdge hη0 hηr hW hbot zero_le_one (σ := fun t => t)
    (τ := fun t => t) continuousOn_id continuousOn_id (fun t ht => ht) (fun t ht => ht)
    (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
  have hflip : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h₃ := h'.intervalHomotopic_pushedEdge hη0 hηr' hW hbot' zero_le_one
    (σ := fun t => 1 - t) (τ := fun t => 1 - t) (by fun_prop) (by fun_prop) hflip hflip
    (.inr ⟨sub_zero 1, sub_zero 1⟩) (.inl ⟨sub_self 1, sub_self 1⟩)
  have hsmall : ∀ x ∈ Icc (0 : ℝ) 1, η * x ∈ Ico 0 (min r r') := fun x hx =>
    ⟨mul_nonneg hη0.le hx.1, lt_of_le_of_lt (mul_le_of_le_one_right hη0.le hx.2) (by linarith)⟩
  refine (h₁.trans ?_ zero_le_one).trans (h₃.symm zero_le_one) zero_le_one
  refine hc.intervalHomotopic_of_eqOn hW (a₁ := 1 / 3) (b₁ := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num) h₁.continuousOn_right h₃.continuousOn_right h₁.mapsTo_right
    (fun t ht => h.pushedEdge_notMem hη0 hηr ht)
    (fun t ht => h'.pushedEdge_notMem hη0 hηr' ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => ?_) fun t ht => ?_
  · simp only [pushedEdge_of_le ht.1 ht.2,
      pushedEdge_of_ge (t := 1 - t) (by linarith [ht.2]) (by linarith [ht.1])]
    rw [show 3 - 3 * (1 - t) = 3 * t by ring]
    exact (hend' _ (hsmall _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)).symm
  · simp only [pushedEdge_of_ge ht.1 ht.2,
      pushedEdge_of_le (t := 1 - t) (by linarith [ht.2]) (by linarith [ht.1])]
    rw [show 3 * (1 - t) = 3 - 3 * t by ring]
    exact hend _ (hsmall _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- One edge of a triangle is homotopic to the other two, one after the other. -/
theorem IsCellular.intervalHomotopic_triangle (hc : L.IsCellular)
    (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r)
    (h' : L.IsEdgeStrip p' δ' ℓ' ε₀' ε₁' ψ₀' ψ₁' c' r')
    (h'' : L.IsEdgeStrip p'' δ'' ℓ'' ε₀'' ε₁'' ψ₀'' ψ₁'' c'' r'') (hW : L.shadowImageᶜ ⊆ W)
    (hbot : ∀ u ∈ Icc (0 : ℝ) ℓ, c (u, 0) ∈ W) (hbot' : ∀ u ∈ Icc (0 : ℝ) ℓ', c' (u, 0) ∈ W)
    (hbot'' : ∀ u ∈ Icc (0 : ℝ) ℓ'', c'' (u, 0) ∈ W)
    (hend : ∀ v ∈ Ico 0 (min r r'), c (ℓ - v, v) = c' (v, v))
    (hend' : ∀ v ∈ Ico 0 (min r' r''), c' (ℓ' - v, v) = c'' (v, v))
    (hend'' : ∀ v ∈ Ico 0 (min r'' r), c'' (ℓ'' - v, v) = c (v, v)) :
    IntervalHomotopic W 0 1 (fun t => c'' (ℓ'' * (1 - t), 0))
      fun t => if t ≤ 1 / 2 then c (ℓ * (2 * t), 0) else c' (ℓ' * (2 * t - 1), 0) := by
  set η := min r (min r' r'') / 2 with hη
  have hr : 0 < min r (min r' r'') := lt_min h.pos (lt_min h'.pos h''.pos)
  have hη0 : 0 < η := by positivity
  have hηr : η < r := by linarith [min_le_left r (min r' r'')]
  have hηr' : η < r' := by linarith [min_le_right r (min r' r''), min_le_left r' r'']
  have hηr'' : η < r'' := by linarith [min_le_right r (min r' r''), min_le_right r' r'']
  have hsmall : ∀ {s s' : ℝ}, η < s → η < s' → ∀ x ∈ Icc (0 : ℝ) 1, η * x ∈ Ico 0 (min s s') :=
    fun hs hs' x hx => ⟨mul_nonneg hη0.le hx.1,
      lt_of_le_of_lt (mul_le_of_le_one_right hη0.le hx.2) (lt_min hs hs')⟩
  -- the two edges pushed
  set G : ℝ → S.carrier := fun t =>
    if t ≤ 1 / 2 then c (pushedEdge ℓ η (2 * t)) else c' (pushedEdge ℓ' η (2 * t - 1))
  have hmid : c (ℓ, 0) = c' (0, 0) := by
    simpa using hend 0 ⟨le_rfl, lt_min h.pos h'.pos⟩
  have hp1 : pushedEdge ℓ η 1 = (ℓ, 0) := by
    rw [pushedEdge_of_ge (by norm_num) le_rfl]; simp
  have hp0 : pushedEdge ℓ' η 0 = (0, 0) := by
    rw [pushedEdge_of_le le_rfl (by norm_num)]; simp
  have hG : IntervalHomotopic W 0 1
      (fun t => if t ≤ 1 / 2 then c (ℓ * (2 * t), 0) else c' (ℓ' * (2 * t - 1), 0)) G := by
    refine IntervalHomotopic.concat (m := 1 / 2) ?_ ?_ (by norm_num) (by norm_num)
    · exact (h.intervalHomotopic_pushedEdge hη0 hηr hW hbot (a := 0) (b := 1 / 2) (by norm_num)
        (σ := fun t => 2 * t) (τ := fun t => 2 * t) (by fun_prop) (by fun_prop)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (.inl ⟨mul_zero 2, mul_zero 2⟩) (.inr ⟨by norm_num, by norm_num⟩)).congr (by norm_num)
        (fun t ht => (if_pos ht.2).symm) fun t ht => (if_pos ht.2).symm
    · refine (h'.intervalHomotopic_pushedEdge hη0 hηr' hW hbot' (a := 1 / 2) (b := 1) (by norm_num)
        (σ := fun t => 2 * t - 1) (τ := fun t => 2 * t - 1) (by fun_prop) (by fun_prop)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (.inl ⟨by norm_num, by norm_num⟩) (.inr ⟨by norm_num, by norm_num⟩)).congr (by norm_num)
        (fun t ht => ?_) fun t ht => ?_
      all_goals
        rcases eq_or_lt_of_le ht.1 with he | hlt
        · subst he
          norm_num [G, hmid, hp1, hp0]
        · simp only [G, if_neg hlt.not_ge]
  -- the middle corner cut off
  set H : ℝ → S.carrier := fun t =>
    if t ∈ Icc (1 / 3 : ℝ) (2 / 3) then c' (η, η) else G t
  have hcut : IntervalHomotopic W (1 / 3) (2 / 3) G fun _ => c' (η, η) := by
    have hw : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), η * |6 * t - 3| ∈ Icc 0 η := fun t ht =>
      ⟨mul_nonneg hη0.le (abs_nonneg _), mul_le_of_le_one_right hη0.le
        (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩
    have hℓ' := h'.two_mul_lt
    refine .of_convex (convex_edgeTrapezoid ℓ' η)
      (h'.smoothOn.continuousOn.mono (edgeTrapezoid_subset_edgeRect hηr'))
      (h'.mapsTo_trapezoid hηr' hW hbot') (by norm_num)
      (α := fun t => (η * |6 * t - 3|, η * |6 * t - 3|)) (β := fun _ => (η, η)) (by fun_prop)
      continuousOn_const (fun t ht => ⟨(hw t ht).1, (hw t ht).2, le_rfl, by
        simp only; linarith [(hw t ht).2]⟩)
      (fun t _ => ⟨hη0.le, le_rfl, le_rfl, by simp only; linarith⟩) (by norm_num) (by norm_num)
      (fun t ht => ?_) fun _ _ => rfl
    rcases le_or_gt t (1 / 2) with hle | hlt
    · have hrw : |6 * t - 3| = 3 - 6 * t := by rw [abs_of_nonpos (by linarith)]; ring
      simp only [G, if_pos hle, hrw, pushedEdge_of_ge (t := 2 * t) (by linarith [ht.1]) (by linarith)]
      rw [show 3 - 3 * (2 * t) = 3 - 6 * t by ring]
      exact hend _ (hsmall hηr hηr' _ ⟨by linarith, by linarith [ht.1]⟩)
    · have hrw : |6 * t - 3| = 3 * (2 * t - 1) := by rw [abs_of_nonneg (by linarith)]; ring
      simp only [G, if_neg hlt.not_ge, hrw,
        pushedEdge_of_le (t := 2 * t - 1) (by linarith) (by linarith [ht.2])]
  have hGH : IntervalHomotopic W 0 1 G H := by
    obtain ⟨he, he'⟩ := hcut.ends (by norm_num)
    have h13 : Icc (0 : ℝ) (1 / 3) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
    have h23 : Icc (2 / 3 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
    refine (((IntervalHomotopic.refl (hG.continuousOn_right.mono h13)
      (hG.mapsTo_right.mono_left h13)).congr (by norm_num) (fun _ _ => rfl) fun t ht => ?_).concat
      (hcut.congr (by norm_num) (fun _ _ => rfl) fun t ht => (if_pos ht).symm) (by norm_num)
        (by norm_num)).concat
      ((IntervalHomotopic.refl (hG.continuousOn_right.mono h23)
        (hG.mapsTo_right.mono_left h23)).congr (by norm_num) (fun _ _ => rfl) fun t ht => ?_)
      (by norm_num) (by norm_num)
    · rcases ht.2.eq_or_lt with rfl | hlt
      · simp only [show (1 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) by norm_num, if_true]
        exact he.symm
      · simp only [show t ∉ Icc (1 / 3 : ℝ) (2 / 3) from fun h => hlt.not_ge h.1, if_false]
    · rcases ht.1.eq_or_lt with rfl | hlt
      · simp only [show (2 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) by norm_num, if_true]
        exact he'.symm
      · simp only [show t ∉ Icc (1 / 3 : ℝ) (2 / 3) from fun h => hlt.not_ge h.2, if_false]
  -- the third edge pushed, timed to match
  set τ : ℝ → ℝ := fun t => 1 - max (min (2 * t) (t / 2 + 1 / 4)) (2 * t - 1) with hτ
  have hτI : MapsTo τ (Icc 0 1) (Icc 0 1) := fun t ht => by
    simp only [hτ, mem_Icc, sub_nonneg, max_le_iff, sub_le_self_iff]
    exact ⟨⟨(min_le_right _ _).trans (by linarith [ht.2]), by linarith [ht.2]⟩,
      le_max_of_le_left (le_min (by linarith [ht.1]) (by linarith [ht.1]))⟩
  have h₀ := h''.intervalHomotopic_pushedEdge hη0 hηr'' hW hbot'' zero_le_one
    (σ := fun t => 1 - t) (τ := τ) (by fun_prop) (by simp only [hτ]; fun_prop)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) hτI
    (.inr ⟨sub_zero 1, by norm_num [hτ]⟩) (.inl ⟨sub_self 1, by norm_num [hτ]⟩)
  refine (h₀.trans ?_ zero_le_one).trans ((hG.trans hGH zero_le_one).symm zero_le_one) zero_le_one
  refine hc.intervalHomotopic_of_eqOn hW (a₁ := 1 / 6) (b₁ := 5 / 6) (by norm_num) (by norm_num)
    (by norm_num) h₀.continuousOn_right hGH.continuousOn_right h₀.mapsTo_right
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · refine h''.pushedEdge_notMem hη0 hηr'' ?_
    have hlo : (1 / 3 : ℝ) ≤ max (min (2 * t) (t / 2 + 1 / 4)) (2 * t - 1) :=
      le_max_of_le_left (le_min (by linarith [ht.1]) (by linarith [ht.1]))
    have hhi : max (min (2 * t) (t / 2 + 1 / 4)) (2 * t - 1) ≤ (2 / 3 : ℝ) :=
      max_le ((min_le_right _ _).trans (by linarith [ht.2])) (by linarith [ht.2])
    exact ⟨by simp only [hτ]; linarith, by simp only [hτ]; linarith⟩
  · simp only [H, G]
    split_ifs with h₁ h₂
    · exact h'.notMem_shadowImage (edgeTrapezoid_subset_edgeRect hηr'
        ⟨hη0.le, le_rfl, le_rfl, by simp only; linarith [h'.two_mul_lt]⟩) hη0.ne' hη0.ne'
        (by simp only; linarith [h'.two_mul_lt])
    · exact h.pushedEdge_notMem hη0 hηr ⟨by linarith [ht.1],
        by by_contra; exact h₁ ⟨by linarith, by linarith⟩⟩
    · exact h'.pushedEdge_notMem hη0 hηr' ⟨by by_contra; exact h₁ ⟨by linarith, by linarith⟩,
        by linarith [ht.2]⟩
  · have hτt : τ t = 1 - 2 * t := by
      simp only [hτ]
      rw [min_eq_left (by linarith [ht.2]), max_eq_left (by linarith)]
    simp only [H, G, hτt, show t ∉ Icc (1 / 3 : ℝ) (2 / 3) from fun h => by linarith [h.1, ht.2],
      if_false, show t ≤ 1 / 2 by linarith [ht.2], if_true,
      pushedEdge_of_ge (t := 1 - 2 * t) (by linarith [ht.2]) (by linarith [ht.1]),
      pushedEdge_of_le (t := 2 * t) (by linarith [ht.1]) (by linarith [ht.2])]
    rw [show 3 - 3 * (1 - 2 * t) = 3 * (2 * t) by ring]
    exact hend'' _ (hsmall hηr'' hηr _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · have hτt : τ t = 2 - 2 * t := by
      simp only [hτ]
      rw [max_eq_right ((min_le_right _ _).trans (by linarith [ht.1]))]
      ring
    simp only [H, G, hτt, show t ∉ Icc (1 / 3 : ℝ) (2 / 3) from fun h => by linarith [h.2, ht.1],
      if_false, show ¬t ≤ 1 / 2 by linarith [ht.1],
      pushedEdge_of_le (t := 2 - 2 * t) (by linarith [ht.2]) (by linarith [ht.1]),
      pushedEdge_of_ge (t := 2 * t - 1) (by linarith [ht.1]) (by linarith [ht.2])]
    rw [show 3 - 3 * (2 * t - 1) = 3 * (2 - 2 * t) by ring]
    exact (hend' _ (hsmall hηr' hηr'' _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)).symm

end SurfaceLink

end Canon

end
