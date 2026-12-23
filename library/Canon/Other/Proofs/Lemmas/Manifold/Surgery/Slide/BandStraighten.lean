import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BandArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.HalfArc

/-!
# Band sums with given arcs in the band

A band sum that misses the middle line of its band is moved by an ambient isotopy onto the two
summands outside the band and any chosen arc in each half of the band, together with whatever
else misses the band. So two band sums in one band differ by an isotopy.

## Main results

* `Canon.IsBandSum.exists_ambientIsotopy_image_eq`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon.IsBandSum

open UnknotTube (point horiz)

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {φ : E → E} {γ₁ u₁ γ₂ u₂ γ u : ℝ → E}

/-- Band sums missing the middle line of their band are carried onto the summands outside the band
and an arc `v` and its mirror image in the two halves of the band, the summands outside the band
and the rest staying fixed. -/
theorem exists_ambientIsotopy_image_eq (H : IsBandSum φ γ₁ u₁ γ₂ u₂ γ u)
    (hy : ∀ q ∈ bandCube, φ q ∈ range γ → q 1 ≠ 0) {S : Set E} (hS : IsClosed S)
    (hSd : Disjoint S (φ '' bandCube)) {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hvd : ∀ s ∈ Icc (0 : ℝ) 1, deriv v s ≠ 0) (hvi : InjOn v (Icc 0 1))
    (hv0 : v 0 = -1 + 2 * Complex.I) (hv1 : v 1 = 1 + 2 * Complex.I)
    (hvmem : ∀ s ∈ Ioo (0 : ℝ) 1, |(v s).re| ≤ 2 ∧ 0 < (v s).im ∧ (v s).im < 2)
    (hvt0 : (deriv v 0).im ≠ 0) (hvt1 : (deriv v 1).im ≠ 0)
    (hvs0 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), (v s).re = -1) (hvs1 : ∀ᶠ s in 𝓝[≤] (1 : ℝ), (v s).re = 1) :
    ∃ θ : AmbientIsotopy, θ.toFun 1 '' (range γ ∪ S) =
      ((range γ₁ ∪ range γ₂) \ φ '' bandCube ∪ S) ∪
        (bandPlane φ '' (v '' Icc 0 1) ∪
          bandPlane φ '' (flipHalf (-1) '' (v '' Icc 0 1))) ∧
      ∀ x ∈ (range γ₁ ∪ range γ₂) \ φ '' bandCube ∪ S, θ.toFun 1 x = x := by
  have hγ := H.loop.simple
  obtain ⟨x, y, z, w, σ, hxy, hyz, hzw, hwx, hσ, i1, i2, ey, ez, ew, ex, hA, hB⟩ :=
    H.exists_arcs hy
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  set Q := φ '' bandSquare
  set C := φ '' bandCube
  set O := (range γ₁ ∪ range γ₂) \ C ∪ S
  have hQC : Q ⊆ C := image_mono inter_subset_left
  have hside : ∀ {p}, p ∈ range γ₁ ∪ range γ₂ → p ∈ C → p ∈ Q := fun {p} hp hc =>
    H.mem_square_of_mem (hp.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)) hc
  have hdiff : (range γ₁ ∪ range γ₂) \ Q = (range γ₁ ∪ range γ₂) \ C := Subset.antisymm
    (fun p hp => ⟨hp.1, fun hc => hp.2 (hside hp.1 hc)⟩) (sdiff_subset_sdiff_right hQC)
  -- the band sum is the outer part and the two arcs
  set A := γ '' Icc y z
  set B := γ '' Icc w (x + 1)
  have hwhole : range γ ∪ S = O ∪ (A ∪ B) := by
    refine Subset.antisymm ?_ ?_
    · rintro p (⟨t, rfl⟩ | hp)
      · obtain ⟨t', ht', e⟩ := hγ.exists_mem_Ico x (mem_range_self t (f := γ))
        rw [← e]
        rcases lt_or_ge t' y with h | h
        · rcases ht'.1.eq_or_lt with h' | h'
          · exact .inr (.inr ⟨x + 1, ⟨hwx.le, le_rfl⟩, by rw [← h', hγ.periodic]⟩)
          · have := (i1 ▸ mem_image_of_mem γ ⟨h', h⟩ : γ t' ∈ range γ₁ \ Q)
            exact .inl (.inl (hdiff ▸ ⟨.inl this.1, this.2⟩))
        rcases le_or_gt t' z with h2 | h2
        · exact .inr (.inl ⟨t', ⟨h, h2⟩, rfl⟩)
        rcases lt_or_ge t' w with h3 | h3
        · have := (i2 ▸ mem_image_of_mem γ ⟨h2, h3⟩ : γ t' ∈ range γ₂ \ Q)
          exact .inl (.inl (hdiff ▸ ⟨.inr this.1, this.2⟩))
        · exact .inr (.inr ⟨t', ⟨h3, ht'.2.le⟩, rfl⟩)
      · exact .inl (.inr hp)
    · rintro p ((hp | hp) | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
      · rw [← hdiff] at hp
        obtain ⟨h | h, hn⟩ := hp
        · exact .inl (image_subset_range _ _ ((Set.ext_iff.1 i1 p).2 ⟨h, hn⟩))
        · exact .inl (image_subset_range _ _ ((Set.ext_iff.1 i2 p).2 ⟨h, hn⟩))
      · exact .inr hp
      · exact .inl (mem_range_self t)
      · exact .inl (mem_range_self t)
  -- what is fixed
  set R := range γ₁ ∪ range γ₂ ∪ S
  have hR : IsClosed R := (H.loop₁.isClosed_range.union H.loop₂.isClosed_range).union hS
  have hRc : φ ⁻¹' R ∩ bandCube ⊆ {q | |q 0| = 1} := by
    rintro q ⟨(hq | hq) | hq, hc⟩
    · simp [(H.side₁ ▸ ⟨hq, hc⟩ : q ∈ bandSide (-1)).1]
    · simp [(H.side₂ ▸ ⟨hq, hc⟩ : q ∈ bandSide 1).1]
    · exact absurd ⟨q, hc, rfl⟩ (disjoint_left.1 hSd hq)
  have hO : ∀ p ∈ O, p ∈ R \ C := by
    rintro p (⟨hp, hn⟩ | hp)
    exacts [⟨.inl hp, hn⟩, ⟨.inr hp, disjoint_left.1 hSd hp⟩]
  -- one arc at a time
  have step : ∀ {τ p q : ℝ}, (τ = 1 ∨ τ = -1) → p ≠ q → |q - p| < 1 →
      γ p = φ (bandSideEnd (-1) (2 * τ)) → γ q = φ (bandSideEnd 1 (2 * τ)) →
      (∀ t ∈ uIcc p q, ∃ r ∈ bandSquare, φ r = γ t ∧ 0 < τ * r 1) →
      (∀ᶠ s in 𝓝[<] (0 : ℝ), γ (p + s * (q - p)) ∈ range γ₁) →
      (∀ᶠ s in 𝓝[>] (1 : ℝ), γ (p + s * (q - p)) ∈ range γ₂) →
      ∀ (S' : Set E), (∀ x ∈ S', ∃ r ∈ bandCube, φ r = x ∧ τ * r 1 ≤ 0) →
      ∃ θ : AmbientIsotopy, θ.toFun 1 '' (O ∪ (γ '' uIcc p q ∪ S')) =
        O ∪ (bandPlane φ '' (flipHalf τ '' (v '' Icc 0 1)) ∪ S') ∧
        ∀ x ∈ O, θ.toFun 1 x = x := by
    intro τ p q hτ hpq hlen hp hq harc hbef haft S' hS'
    have hend : ∀ a, bandSideEnd a (2 * τ) = point (flipHalf τ ⟨a, 2⟩) 0 := fun a => by
      rw [bandSideEnd_eq_point]
      congr 1
      apply Complex.ext <;> simp [flipHalf, mul_comm]
    have harc' : ∀ t ∈ uIcc p q, ∃ r : ℂ, γ t = bandPlane φ r ∧ |r.re| ≤ 2 ∧ |r.im| ≤ 2 ∧
        0 < τ * r.im := fun t ht => by
      obtain ⟨r, hr, e, hr1⟩ := harc t ht
      exact ⟨horiz r, by rw [bandPlane, point_horiz_of_eq_zero hr.2, e], hr.1 0, hr.1 1, hr1⟩
    obtain ⟨θ, T, hθ, -, himg, hfix⟩ := H.chart.exists_halfArcMotionTo hγ H.loop.smooth
      H.loop.deriv_ne_zero H.loop₁.simple H.loop₁.smooth H.loop₁.deriv_ne_zero H.side₁
      H.loop₂.simple H.loop₂.smooth H.loop₂.deriv_ne_zero H.side₂ hτ hpq hlen
      (by rw [hp, hend]; rfl) (by rw [hq, hend]; rfl) harc' hbef haft hR hRc hv hvd hvi hv0 hv1
      hvmem hvt0 hvt1 hvs0 hvs1
    refine ⟨θ, ?_, fun x hx => (hfix x (.inl (hO x hx))).1⟩
    have hfO : θ.toFun 1 '' O = O :=
      (image_congr fun x hx => (hfix x (.inl (hO x hx))).1).trans (image_id' _)
    have hfS : θ.toFun 1 '' S' = S' := (image_congr fun x hx => (hfix x (.inr (by
      obtain ⟨r, hr, e, hr1⟩ := hS' x hx
      exact ⟨r, ⟨hr, hr1⟩, e⟩))).1).trans (image_id' _)
    have hplane : γ '' uIcc p q = bandPlane φ '' {r | bandPlane φ r ∈ γ '' uIcc p q} := by
      refine Subset.antisymm ?_ (image_subset_iff.2 fun r hr => hr)
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, e, -⟩ := harc' t ht
      exact ⟨r, ⟨t, ht, e⟩, e.symm⟩
    have hfA : θ.toFun 1 '' (γ '' uIcc p q) =
        bandPlane φ '' (flipHalf τ '' (v '' Icc 0 1)) := by
      rw [← himg, image_image (bandPlane φ) T]
      conv_lhs => rw [hplane, image_image]
      exact image_congr fun r _ => hθ r
    rw [image_union (θ.toFun 1) O, image_union (θ.toFun 1) _ S', hfO, hfS, hfA]
  have hnear : ∀ {f : ℝ → ℝ} {a b c : ℝ}, Continuous f → f a ∈ Ioo b c →
      ∀ᶠ s in 𝓝 a, f s ∈ Ioo b c := fun hf h => hf.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)
  obtain ⟨θ₁, h₁, f₁⟩ := step (p := y) (q := z) hσ hyz.ne
    (by rw [abs_of_pos (sub_pos.2 hyz)]; linarith) ey ez
    (fun t ht => hA t (by rwa [uIcc_of_le hyz.le] at ht)) (by
      filter_upwards [(hnear (f := fun s => y + s * (z - y)) (a := 0) (b := x) (c := y + 1)
        (by fun_prop) ⟨by simpa using hxy, by simp⟩).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs (hs0 : s < 0)
      refine (i1 ▸ mem_image_of_mem γ ⟨hs.1, ?_⟩ : _ ∈ range γ₁ \ Q).1
      nlinarith) (by
      filter_upwards [(hnear (f := fun s => y + s * (z - y)) (a := 1) (b := x) (c := w)
        (by fun_prop) ⟨by linarith, by linarith⟩).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
      refine (i2 ▸ mem_image_of_mem γ ⟨?_, hs.2⟩ : _ ∈ range γ₂ \ Q).1
      nlinarith) B fun p ⟨t, ht, e⟩ => by
        obtain ⟨r, hr, e', hr1⟩ := hB t ht
        exact ⟨r, hr.1, e'.trans e, hr1.le⟩
  rw [uIcc_of_le hyz.le] at h₁
  obtain ⟨θ₂, h₂, f₂⟩ := step (p := x + 1) (q := w) hσ' hwx.ne'
    (by rw [abs_of_neg (sub_neg.2 hwx)]; linarith)
    (by rw [hγ.periodic x, ex, mul_neg, neg_mul])
    (by rw [ew, mul_neg, neg_mul])
    (fun t ht => by
      obtain ⟨r, hr, e, hr1⟩ := hB t (by rwa [uIcc_of_ge hwx.le] at ht)
      exact ⟨r, hr, e, by linarith [neg_mul σ (r 1)]⟩) (by
      filter_upwards [(hnear (f := fun s => x + 1 + s * (w - (x + 1))) (a := 0) (b := x)
        (c := y + 1) (by fun_prop) ⟨by simp, by simpa using hxy⟩).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs (hs0 : s < 0)
      rw [← hγ.periodic.sub_eq]
      refine (i1 ▸ mem_image_of_mem γ ⟨?_, by linarith [hs.2]⟩ : _ ∈ range γ₁ \ Q).1
      nlinarith) (by
      filter_upwards [(hnear (f := fun s => x + 1 + s * (w - (x + 1))) (a := 1) (b := z)
        (c := x + 1) (by fun_prop) ⟨by linarith, by linarith⟩).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
      refine (i2 ▸ mem_image_of_mem γ ⟨hs.1, ?_⟩ : _ ∈ range γ₂ \ Q).1
      nlinarith) (bandPlane φ '' (flipHalf σ '' (v '' Icc 0 1))) (by
      rintro _ ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
      have hm : |(v s).re| ≤ 2 ∧ 0 ≤ (v s).im ∧ (v s).im ≤ 2 := by
        rcases hs.1.eq_or_lt with rfl | h0
        · simp [hv0]
        rcases hs.2.eq_or_lt with rfl | h1
        · simp [hv1]
        obtain ⟨a, b, c⟩ := hvmem s ⟨h0, h1⟩
        exact ⟨a, b.le, c.le⟩
      refine ⟨point (flipHalf σ (v s)) 0, (point_mem_bandSquare.2 ⟨by simpa [flipHalf]
        using hm.1, ?_⟩).1, rfl, ?_⟩
      · rcases hσ with rfl | rfl <;> simp [flipHalf, abs_of_nonneg hm.2.1, hm.2.2]
      · rcases hσ with rfl | rfl <;> simp [flipHalf, point] <;> linarith [hm.2.1])
  rw [uIcc_of_ge hwx.le] at h₂
  refine ⟨θ₁.trans θ₂, ?_, fun x hx => show θ₂.toFun 1 (θ₁.toFun 1 x) = x by
    rw [f₁ x hx, f₂ x hx]⟩
  show (fun p => θ₂.toFun 1 (θ₁.toFun 1 p)) '' _ = _
  rw [← image_image (θ₂.toFun 1) (θ₁.toFun 1), hwhole, h₁, union_comm _ B, h₂]
  have hid : flipHalf 1 '' (v '' Icc 0 1) = v '' Icc 0 1 := by
    simp [image_image, flipHalf]
  rcases hσ with rfl | rfl
  · rw [hid, union_comm (bandPlane φ '' (v '' _))]
  · rw [neg_neg, hid]

end Canon.IsBandSum

end
