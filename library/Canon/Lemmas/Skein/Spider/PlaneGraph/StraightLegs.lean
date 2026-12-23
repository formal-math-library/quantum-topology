/-
Points of labelled plane sets with straight legs.
-/
import Canon.Lemmas.Skein.Spider.PlaneGraph.Point

/-!
# Points with straight legs

A labelled plane set looks near a point like the drawing of a web if it consists there of straight
legs with the labels of a cup or of a vertex, and a homeomorphism of the plane takes the legs to
those of the drawn piece.

## Main definition

* `Skein.PlanarWebSignature.legView`: the labels that one sees near a point with straight legs.

## Main result

* `Skein.PlanarWebSignature.isWebPoint_of_legs`
-/

open Complex Set Topology Filter PresentedBicategory

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {G : Set ℂ} {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)} {z : ℂ}

/-- The labels that one sees from `w` when one looks at `w'`, if the piece `x` is drawn with
straight legs that leave the point `z` in the directions `u 0, u 1, …`. -/
def legView (x : S.Piece) (z : ℂ) (u : ℕ → ℂ) (w w' : ℂ) : Set (S.Colour ⊕ S.Vertex) :=
  {a | (∃ (k : ℕ) (c : S.Colour), x.cod[k]? = some c ∧ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      w = z + s • u k ∧ w' = z + t • u k ∧ (s < t ∧ a = .inl c ∨ t < s ∧ a = .inl (S.dual c))) ∨
    ∃ v, x = .vertex v ∧ w = z ∧ ∃ i, a = .inr (S.turn^[i] v) ∧
      (w' = z ∨ i < (S.legs v).length ∧ ∃ s : ℝ, 0 ≤ s ∧ w' = z + s • u i)}

/-- The points of a leg of a drawn piece. -/
theorem mem_segment_add_iff {P L y : ℂ} :
    y ∈ segment ℝ P (P + L) ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ y = P + s • L := by
  rw [segment_eq_image', add_sub_cancel_left]
  exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs.1, hs.2, h.symm⟩, fun ⟨s, h₀, h₁, h⟩ => ⟨s, ⟨h₀, h₁⟩, h.symm⟩⟩

/-- **A point with straight legs** that have the labels of a cup or of a vertex, and that a
homeomorphism of the plane takes to the legs of the drawn piece. -/
theorem isWebPoint_of_legs {x : S.Piece} (hx : x.dom = []) (hx' : x.cod ≠ []) {u : ℕ → ℂ}
    {ψ : ℂ ≃ₜ ℂ} (hψ : ∀ w, 0 ≤ w.im → ψ w = w)
    (hu : ∀ᶠ s : ℝ in 𝓝[≥] 0, ∀ k < x.cod.length,
      ψ (z + s • u k) = piecePoint ([], x, []) + s • legDirection x.cod.length k)
    (hG : ∀ᶠ w in 𝓝 z, w ∈ G ↔ ∃ k < x.cod.length, ∃ s : ℝ, 0 ≤ s ∧ w = z + s • u k)
    (hν : ∀ᶠ w in 𝓝 z, w ∈ G → ∀ᶠ w' in 𝓝[G] w, ν w w' = legView x z u w w') :
    IsWebPoint G ν z := by
  have hd : S.IsWeb [] x.cod [([], x, [])] := by simp [IsDiag, hx]
  set n := x.cod.length
  set P : ℂ := piecePoint ([], x, []) with hP
  have hn : 0 < n := List.length_pos_iff.2 hx'
  have hPim : P.im = -1 := by simp [hP, piecePoint]
  have hL (k : ℕ) : (legDirection n k).im = 1 := by simp [legDirection]
  have hPL (k : ℕ) : P + legDirection n k = k := by
    simp [hP, piecePoint, legDirection, hx, n]
  have hz : ψ z = P := by
    simpa using hu.self_of_nhdsWithin self_mem_Ici 0 hn
  obtain ⟨ε, hε, hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hu
  have hε : 0 < ε := hε
  have hu₀ (k : ℕ) (hk : k < n) : u k ≠ 0 := fun h => by
    have := hu ⟨hε.le, le_rfl⟩ k hk
    rw [h, smul_zero, add_zero, hz, left_eq_add, smul_eq_zero] at this
    exact this.elim hε.ne' fun h => by simpa [h] using hL k
  -- the legs correspond
  have key : ∀ᶠ w in 𝓝 z, (ψ w).im < 0 ∧ ∀ k < n, ∀ s : ℝ, 0 ≤ s →
      (w = z + s • u k ↔ ψ w = P + s • legDirection n k) := by
    have h₁ : ∀ᶠ w in 𝓝 z, (ψ w).im < 0 ∧ (ψ w).im < P.im + ε := by
      have : Tendsto (fun w => (ψ w).im) (𝓝 z) (𝓝 P.im) := by
        rw [← hz]
        exact (continuous_im.comp ψ.continuous).tendsto z
      exact (this.eventually_lt_const (by simp [hPim])).and
        (this.eventually_lt_const (lt_add_of_pos_right _ hε))
    have h₂ : ∀ᶠ w in 𝓝 z, ∀ k ∈ Finset.range n, dist w z < ε * ‖u k‖ :=
      (Finset.range n).eventually_all.2 fun k hk =>
        Metric.ball_mem_nhds z (mul_pos hε (norm_pos_iff.2 (hu₀ k (Finset.mem_range.1 hk))))
    filter_upwards [h₁, h₂] with w h₁ h₂
    refine ⟨h₁.1, fun k hk s hs => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h₃ := h₂ k (Finset.mem_range.2 hk)
      rw [h, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs] at h₃
      rw [h]
      exact hu ⟨hs, (lt_of_mul_lt_mul_right h₃ (norm_nonneg _)).le⟩ k hk
    · refine ψ.injective (h.trans (hu ⟨hs, ?_⟩ k hk).symm)
      have h₃ := h₁.2
      rw [h, add_im, smul_im, hL, smul_eq_mul, mul_one] at h₃
      exact (lt_of_add_lt_add_left h₃).le
  -- the drawing of the piece
  have hseg {y : ℂ} (hy : y.im < 0) (k : ℕ) :
      y ∈ segment ℝ P k ↔ ∃ s : ℝ, 0 ≤ s ∧ y = P + s • legDirection n k := by
    rw [← hPL k, mem_segment_add_iff]
    refine exists_congr fun s => and_congr_right fun _ => and_iff_right_of_imp fun h => ?_
    rw [h, add_im, smul_im, hL, hPim, smul_eq_mul, mul_one] at hy
    linarith
  have hdraw {y : ℂ} (hy : y.im < 0) : y ∈ drawing [([], x, [])] ↔
      ∃ k < n, ∃ s : ℝ, 0 ≤ s ∧ y = P + s • legDirection n k := by
    simp only [drawing, List.foldl_cons, List.foldl_nil, image_empty, empty_union, drawLayer,
      List.length_nil, hx, not_lt_zero, iUnion_of_empty, iUnion_empty, Nat.cast_zero, zero_add,
      ← hP, mem_union, mem_iUnion, exists_prop, hseg hy, mem_singleton_iff]
    exact or_iff_left_of_imp fun h => ⟨0, hn, 0, le_rfl, by simp [h]⟩
  have hstr {T : ℂ × ℂ × S.Colour} : T ∈ strands [([], x, [])] ↔
      ∃ (k : ℕ) (c : S.Colour), x.cod[k]? = some c ∧ T = (P, (k : ℂ), c) := by
    simp [strands, layerStrands, hx, ← hP]
  have hlab {T : ℂ × S.Vertex} : T ∈ labels [([], x, [])] ↔ x = .vertex T.2 ∧ T.1 = P := by
    simp [labels, ← hP]
  refine ⟨x.cod, ⟨_, hd⟩, ψ, hψ, ?_⟩
  filter_upwards [key, eventually_eventually_nhds.2 key, hG, hν] with w h₁ h₂ h₃ h₄
  refine ⟨?_, fun hw => ?_⟩
  · rw [h₃, hdraw h₁.1]
    exact exists_congr fun k => and_congr_right fun hk => exists_congr fun s =>
      and_congr_right fun hs => h₁.2 k hk s hs
  filter_upwards [h₄ hw, nhdsWithin_le_nhds h₂] with w' h₅ h₆
  rw [h₅]
  ext a
  have him {y : ℂ} {k : ℕ} {s : ℝ} (h : y = P + s • legDirection n k) : y.im = P.im + s := by
    simp [h, hL]
  have hn' {v : S.Vertex} (hv : x = .vertex v) : n = (S.legs v).length := by
    simp only [n, hv, Piece.cod]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨k, c, hc, s, t, hs, ht, e, e', h⟩
    have hk := (List.getElem?_eq_some_iff.1 hc).1
    have e₁ := (h₁.2 k hk s hs).1 e
    have e₂ := (h₆.2 k hk t ht).1 e'
    refine ⟨(P, k, c), hstr.2 ⟨k, c, hc, rfl⟩, (hseg h₁.1 k).2 ⟨s, hs, e₁⟩,
      (hseg h₆.1 k).2 ⟨t, ht, e₂⟩, ?_⟩
    rwa [him e₁, him e₂, add_lt_add_iff_left, add_lt_add_iff_left]
  · rintro ⟨T, hT, h₇, h₈, h⟩
    obtain ⟨k, c, hc, rfl⟩ := hstr.1 hT
    have hk := (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨s, hs, e₁⟩ := (hseg h₁.1 k).1 h₇
    obtain ⟨t, ht, e₂⟩ := (hseg h₆.1 k).1 h₈
    rw [him e₁, him e₂, add_lt_add_iff_left, add_lt_add_iff_left] at h
    exact ⟨k, c, hc, s, t, hs, ht, (h₁.2 k hk s hs).2 e₁, (h₆.2 k hk t ht).2 e₂, h⟩
  · rintro ⟨v, hv, hw', i, ha, h⟩
    have hw' : ψ w = P := (congrArg ψ hw').trans hz
    refine ⟨(P, v), hlab.2 ⟨hv, rfl⟩, hw', i, ha,
      h.imp (fun h => ?_) fun ⟨hi, s, hs, e⟩ => ⟨hi, ?_⟩⟩
    · rw [h, hz, hw']
    · rw [hw', ← hn' hv, hPL, hseg h₆.1]
      exact ⟨s, hs, (h₆.2 i (hn' hv ▸ hi) s hs).1 e⟩
  · rintro ⟨⟨_, v⟩, hT, e, i, ha, h⟩
    obtain ⟨hv, rfl⟩ := hlab.1 hT
    refine ⟨v, hv, ψ.injective (e.trans hz.symm), i, ha,
      h.imp (fun h => ?_) fun ⟨hi, h⟩ => ⟨hi, ?_⟩⟩
    · exact ψ.injective ((h.trans e).trans hz.symm)
    · change ψ w = P at e
      rw [e, ← hn' hv, hPL, hseg h₆.1] at h
      obtain ⟨s, hs, h⟩ := h
      exact ⟨s, hs, (h₆.2 i (hn' hv ▸ hi) s hs).2 h⟩

end Skein.PlanarWebSignature
