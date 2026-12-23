/-
The push-off sign of a closed cut of a crossing.
-/
import Canon.Lemmas.Skein.FrameSign.CutClosingManifold
import Canon.Lemmas.Skein.LinkingSign.PieceEdges
import Canon.Lemmas.Skein.PieceGluingManifold

/-!
# The push-off sign of a closed cut of a crossing

The outside of a crossing of a family of bands of a manifold consists of the bands which miss
the box of the crossing and of two strips joining the four faces of the box
(`Skein.KauffmanSphere.IsCrossingCutM`); the cut is closed up, in the box, by two strips of `ℝ³`
seen through the chart of the crossing (`Skein.KauffmanSphere.IsCrossingCutM.closing`).  This
file computes the push-off sign of the resulting family of bands with respect to a cocycle on
the paths off its centre lines, as a product of the values of the cocycle on

* the upper edges of the bands away from the crossing,
* the upper edges of the two strips of the cut, between two points strictly outside the box,
* the upper edges of the two closing strips, prolonged through their flat ends to the points at
  the distance `11/4` from the centre of the box: these are the images of curves of the open
  cube of half-side `3`.

For two closings of one cut with cocycles which agree on the paths off the box, the first two
kinds of factors are the same.

## Main results

* `Skein.KauffmanSphere.IsCrossingCutM.half_lS_le_len`,
  `Skein.KauffmanSphere.IsCrossingCutM.half_lE_le_len`: the flat ends of a strip of a cut do not
  overlap.
* `Skein.KauffmanSphere.IsCrossingCutM.pushOffSign_closing`: the push-off sign of a closed cut.
* `Skein.KauffmanSphere.IsCrossingCutM.prod_segOn_outside_eq`: the factors outside the box
  agree for two functions of paths which agree on the paths off the box.
-/

open Set Function VanKampen

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KauffmanSphere

/-! ### Flat strips along the axes -/

/-- Two flat strips along axes of the plane with positive distances from the origin which have
the same centre point have the same distance. -/
theorem eq_of_flatEnd_axis_zero_eq {d d' : Fin 4} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : flatEnd (axis d) r 0 = flatEnd (axis d') r' 0) : r = r' := by
  have h0 : flatEnd (axis d) r 0 0 = flatEnd (axis d') r' 0 0 := by rw [h]
  have h1 : flatEnd (axis d) r 0 1 = flatEnd (axis d') r' 0 1 := by rw [h]
  fin_cases d <;> fin_cases d' <;> simp [flatEnd, axis] at h0 h1 <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {φ : E3 → M} {m : ℕ} {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M}
  {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}

/-! ### The lengths of the strips of a cut -/

/-- The flat beginning of a strip of a cut ends before the strip does. -/
theorem IsCrossingCutM.half_lS_le_len (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hinj : InjOn φ standardBall) (k : Fin 2) : lS k / 2 ≤ len k := by
  by_contra hlt
  rw [not_le] at hlt
  have hS := hcut.lS_pos k
  have hE := hcut.lE_pos k
  have hlen := hcut.len_pos k
  set ε := min (lS k / 2 - len k) (lE k / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ lS k / 2 - len k := min_le_left _ _
  have hε2 : ε ≤ lE k / 2 := min_le_right _ _
  have h1 := hcut.start k (len k + ε) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp)
  have h2 := hcut.finish k (-ε) 0 (by rw [abs_neg, abs_of_pos hε0]; exact hε2) (by simp)
  rw [sub_neg_eq_add, h1, neg_zero] at h2
  have hq1 : (len k + ε) / lS k ≤ 1 / 2 := by
    rw [div_le_iff₀ hS]
    linarith
  have hq1' : 0 < (len k + ε) / lS k := div_pos (by linarith) hS
  have hq2 : ε / lE k ≤ 1 / 2 := by
    rw [div_le_iff₀ hE]
    linarith
  have hq2' : 0 < ε / lE k := div_pos hε0 hE
  have hm1 : flatEnd (axis (dS k)) (5 / 2 + (len k + ε) / lS k) 0 ∈ standardBall :=
    flatEnd_mem_standardBall _ (by rw [abs_of_pos (by linarith)]; linarith) (by simp)
  have hm2 : flatEnd (axis (dE k)) (5 / 2 + -ε / lE k) 0 ∈ standardBall :=
    flatEnd_mem_standardBall _ (by
      rw [neg_div, abs_of_pos (by linarith)]
      linarith) (by simp)
  have h3 := eq_of_flatEnd_axis_zero_eq (by linarith) (by rw [neg_div]; linarith)
    (hinj hm1 hm2 h2)
  rw [neg_div] at h3
  linarith

/-- The flat end of a strip of a cut begins after the strip does. -/
theorem IsCrossingCutM.half_lE_le_len (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hinj : InjOn φ standardBall) (k : Fin 2) : lE k / 2 ≤ len k := by
  by_contra hlt
  rw [not_le] at hlt
  have hS := hcut.lS_pos k
  have hE := hcut.lE_pos k
  have hlen := hcut.len_pos k
  set ε := min (lE k / 2 - len k) (lS k / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ lE k / 2 - len k := min_le_left _ _
  have hε2 : ε ≤ lS k / 2 := min_le_right _ _
  have h1 := hcut.finish k (len k + ε) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp)
  have h2 := hcut.start k (-ε) 0 (by rw [abs_neg, abs_of_pos hε0]; exact hε2) (by simp)
  rw [show len k - (len k + ε) = -ε by ring, h2, neg_zero] at h1
  have hq1 : (len k + ε) / lE k ≤ 1 / 2 := by
    rw [div_le_iff₀ hE]
    linarith
  have hq1' : 0 < (len k + ε) / lE k := div_pos (by linarith) hE
  have hq2 : ε / lS k ≤ 1 / 2 := by
    rw [div_le_iff₀ hS]
    linarith
  have hq2' : 0 < ε / lS k := div_pos hε0 hS
  have hm1 : flatEnd (axis (dE k)) (5 / 2 + (len k + ε) / lE k) 0 ∈ standardBall :=
    flatEnd_mem_standardBall _ (by rw [abs_of_pos (by linarith)]; linarith) (by simp)
  have hm2 : flatEnd (axis (dS k)) (5 / 2 + -ε / lS k) 0 ∈ standardBall :=
    flatEnd_mem_standardBall _ (by
      rw [neg_div, abs_of_pos (by linarith)]
      linarith) (by simp)
  have h3 := eq_of_flatEnd_axis_zero_eq (by rw [neg_div]; linarith) (by linarith)
    (hinj hm2 hm1 h1)
  rw [neg_div] at h3
  linarith

/-! ### The push-off sign of a closed cut -/

/-- **The push-off sign of a closed cut.**  Let a cut of a crossing be closed by two strips
`σ k` of the box, run through with changes of speed `θ k`, and let `b` be a family of bands
glued from the pieces of the closed cut.  The push-off sign of `b` with respect to the path
transport of a cocycle `Ψ` on the paths off the centre lines of `b` is the product of the values
of `Ψ` on the upper edges of the bands away from the crossing, on the upper edges of the strips
of the cut between the parameters `lS k / 4` and `len k - lE k / 4`, and on the images under the
chart of the upper edges of the strips of the box, between the parameters `-5/2` and `5/2`. -/
theorem IsCrossingCutM.pushOffSign_closing (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hφ : Continuous φ) (hinj : InjOn φ standardBall) (π : Equiv.Perm (Fin 2))
    {σ : Fin 2 → ℝ × ℝ → E3} (hσ : ∀ k, IsBoxStrip (σ k) (dE k) (dS (π k)))
    {θ : Fin 2 → ℝ → ℝ} (hθ : ∀ k, IsSpeedChange (θ k) (lE k) (lS (π k))) {ρ : ℝ} (hρ : 0 < ρ)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 →
      closingPiece bZ Λ (fun k => chartStripM φ (σ k) (θ k)) (closingPerm m π p) (x, t) =
        closingPiece bZ Λ (fun k => chartStripM φ (σ k) (θ k)) p
          (closingLength m len (fun k => 9 * (lE k + lS (π k)) / 4) p + x, t))
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (rep : Fin n → Fin m ⊕ (Fin 2 ⊕ Fin 2))
    (hrep1 : ∀ p, ∃ j k, (closingPerm m π)^[k] (rep j) = p)
    (hrep2 : ∀ j j' k k',
      (closingPerm m π)^[k] (rep j) = (closingPerm m π)^[k'] (rep j') → j = j')
    (hbR : ∀ i s t, |t| ≤ 1 → b i (s, t) =
      PieceGluing.bandMap (closingPiece bZ Λ fun k => chartStripM φ (σ k) (θ k))
        (closingLength m len fun k => 9 * (lE k + lS (π k)) / 4) (closingPerm m π) (rep i)
        (s, t))
    {Ψ : ∀ a b : M, Path a b → ℤˣ} (hΨ : IsCocycleOn (coreSet b)ᶜ Ψ) :
    hb.pushOffSign hΨ.toPathTransport =
      (∏ j, segOn Ψ (fun s => bZ j (s, 1)) 0 1) *
        (∏ k, segOn Ψ (fun x => Λ k (x, 1)) (lS k / 4) (len k - lE k / 4)) *
        ∏ k, segOn Ψ (fun r => φ (σ k (r, 1))) (-(5 / 2)) (5 / 2) := by
  classical
  set S : Fin 2 → ℝ × ℝ → M := fun k => chartStripM φ (σ k) (θ k) with hSdef
  set L : Fin 2 → ℝ := fun k => 9 * (lE k + lS (π k)) / 4 with hLdef
  have hLpos : ∀ k, 0 < L k := fun k => by
    have h1 := hcut.lE_pos k
    have h2 := hcut.lS_pos (π k)
    simp only [hLdef]
    positivity
  have hℓ : ∀ p, 0 < closingLength m len L p := by
    rintro (j | k | k)
    · exact one_pos
    · exact hcut.len_pos k
    · exact hLpos k
  -- the points of the upper edges of the pieces are off the centre lines
  have hUΛ : ∀ k x, 0 ≤ x → x ≤ len k → Λ k (x, 1) ∈ (coreSet b)ᶜ := fun k x hx0 hx =>
    hb.piece_notMem_coreSet (closingPerm m π) hρ hℓ hjoin rep hrep1 hbR (Sum.inr (Sum.inl k))
      hx0 hx (by simp) one_ne_zero
  have hUS : ∀ k x, 0 ≤ x → x ≤ L k → S k (x, 1) ∈ (coreSet b)ᶜ := fun k x hx0 hx =>
    hb.piece_notMem_coreSet (closingPerm m π) hρ hℓ hjoin rep hrep1 hbR (Sum.inr (Sum.inr k))
      hx0 hx (by simp) one_ne_zero
  -- the lengths of the flat ends
  have hlenS : ∀ k, lS k / 2 ≤ len k := hcut.half_lS_le_len hinj
  have hlenE : ∀ k, lE k / 2 ≤ len k := hcut.half_lE_le_len hinj
  -- the edges of the strips of the cut at their ends are edges of the strips of the box
  have hE1 : ∀ k x, len k - lE k / 4 ≤ x → x ≤ len k →
      Λ k (x, 1) = φ (σ k (-(9 / 4) - (len k - x) / lE k, 1)) := by
    intro k x hx1 hx2
    have hE := hcut.lE_pos k
    have h1 := hcut.finish k (len k - x) 1 (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by simp)
    rw [sub_sub_cancel] at h1
    have hq : 0 ≤ (len k - x) / lE k := div_nonneg (by linarith) hE.le
    rw [h1, (hσ k).apply_of_le _ 1 (by linarith) (by simp)]
    congr 2
    ring
  have hE2 : ∀ k x, 0 ≤ x → x ≤ lS (π k) / 4 →
      Λ (π k) (x, 1) = φ (σ k (9 / 4 + x / lS (π k), 1)) := by
    intro k x hx1 hx2
    have hS := hcut.lS_pos (π k)
    have h1 := hcut.start (π k) x 1 (by rw [abs_of_nonneg hx1]; linarith) (by simp)
    have hq : 0 ≤ x / lS (π k) := div_nonneg hx1 hS.le
    rw [h1, (hσ k).apply_of_ge _ 1 (by linarith) (by simp)]
    congr 2
    ring
  -- the edges of the strips of the box
  have hFσ : ∀ k, Continuous fun r : ℝ => φ (σ k (r, 1)) := fun k =>
    hφ.comp ((hσ k).contDiff.continuous.comp (by fun_prop))
  have hθmem : ∀ k x, 0 ≤ x → x ≤ L k → θ k x ∈ Icc (-(9 / 4) : ℝ) (9 / 4) := by
    intro k x hx0 hx
    rw [← (hθ k).image_Icc (hcut.lE_pos k) (hcut.lS_pos (π k))]
    exact ⟨x, ⟨hx0, hx⟩, rfl⟩
  have hUσ : ∀ k, MapsTo (fun r : ℝ => φ (σ k (r, 1))) (Icc (-(5 / 2)) (5 / 2))
      (coreSet b)ᶜ := by
    intro k r hr
    have hE := hcut.lE_pos k
    have hS := hcut.lS_pos (π k)
    rcases le_total r (-(9 / 4)) with h1 | h1
    · -- the flat end on which the strip enters the box
      have hx1 : len k - lE k / 4 ≤ len k - lE k * (-(9 / 4) - r) := by nlinarith [hr.1]
      have hx2 : len k - lE k * (-(9 / 4) - r) ≤ len k := by nlinarith
      have h2 := hE1 k _ hx1 hx2
      have h3 : -(9 / 4) - (len k - (len k - lE k * (-(9 / 4) - r))) / lE k = r := by
        field_simp
        ring
      rw [h3] at h2
      change φ (σ k (r, 1)) ∈ (coreSet b)ᶜ
      rw [← h2]
      exact hUΛ k _ (by nlinarith [hlenE k]) hx2
    · rcases le_total r (9 / 4) with h2 | h2
      · -- the part in the box
        have hr' : r ∈ θ k '' Icc 0 (L k) := by
          rw [(hθ k).image_Icc hE hS]
          exact ⟨h1, h2⟩
        obtain ⟨x, hx, rfl⟩ := hr'
        exact hUS k x hx.1 hx.2
      · -- the flat end on which the strip leaves the box
        have hx1 : 0 ≤ lS (π k) * (r - 9 / 4) := by nlinarith
        have hx2 : lS (π k) * (r - 9 / 4) ≤ lS (π k) / 4 := by nlinarith [hr.2]
        have h3 := hE2 k _ hx1 hx2
        have h4 : 9 / 4 + lS (π k) * (r - 9 / 4) / lS (π k) = r := by
          field_simp
          ring
        rw [h4] at h3
        change φ (σ k (r, 1)) ∈ (coreSet b)ᶜ
        rw [← h3]
        exact hUΛ (π k) _ hx1 (by nlinarith [hlenS (π k)])
  -- the edges of the strips of the cut
  have hFΛ : ∀ k, Continuous fun x : ℝ => Λ k (x, 1) := fun k =>
    (hcut.contMDiff k).continuous.comp (by fun_prop)
  have hUΛ' : ∀ k, MapsTo (fun x : ℝ => Λ k (x, 1)) (Icc 0 (len k)) (coreSet b)ᶜ :=
    fun k x hx => hUΛ k x hx.1 hx.2
  -- the rule of Chasles along a strip of the cut
  have hC1 : ∀ k, segOn Ψ (fun x => Λ k (x, 1)) 0 (len k) =
      segOn Ψ (fun x => Λ k (x, 1)) 0 (lS k / 4) *
        segOn Ψ (fun x => Λ k (x, 1)) (lS k / 4) (len k - lE k / 4) *
        segOn Ψ (fun x => Λ k (x, 1)) (len k - lE k / 4) (len k) := by
    intro k
    have hS := hcut.lS_pos k
    have hE := hcut.lE_pos k
    have m0 : (0 : ℝ) ∈ Icc 0 (len k) := ⟨le_rfl, (hcut.len_pos k).le⟩
    have m1 : lS k / 4 ∈ Icc 0 (len k) := ⟨by positivity, by linarith [hlenS k]⟩
    have m2 : len k - lE k / 4 ∈ Icc 0 (len k) := ⟨by linarith [hlenE k], by linarith⟩
    have m3 : len k ∈ Icc 0 (len k) := ⟨(hcut.len_pos k).le, le_rfl⟩
    rw [hΨ.segOn_mul_segOn ordConnected_Icc (hFΛ k).continuousOn (hUΛ' k) m0 m1 m2,
      hΨ.segOn_mul_segOn ordConnected_Icc (hFΛ k).continuousOn (hUΛ' k) m0 m2 m3]
  -- the end of a strip of the cut is the beginning of the edge of a strip of the box
  have hC2 : ∀ k, segOn Ψ (fun x => Λ k (x, 1)) (len k - lE k / 4) (len k) =
      segOn Ψ (fun r => φ (σ k (r, 1))) (-(5 / 2)) (-(9 / 4)) := by
    intro k
    have hE := hcut.lE_pos k
    have hle : len k - lE k / 4 ≤ len k := by linarith
    have h1 : segOn Ψ (fun x => Λ k (x, 1)) (len k - lE k / 4) (len k) =
        segOn Ψ (fun x => φ (σ k (-(9 / 4) - (len k - x) / lE k, 1))) (len k - lE k / 4)
          (len k) := by
      refine segOn_congr Ψ fun x hx => ?_
      rw [uIcc_of_le hle] at hx
      exact hE1 k x hx.1 hx.2
    have hmaps : MapsTo (fun x : ℝ => -(9 / 4) - (len k - x) / lE k)
        (uIcc (len k - lE k / 4) (len k)) (Icc (-(5 / 2)) (5 / 2)) := by
      intro x hx
      rw [uIcc_of_le hle] at hx
      have hq0 : 0 ≤ (len k - x) / lE k := div_nonneg (by linarith [hx.2]) hE.le
      have hq1 : (len k - x) / lE k ≤ 1 / 4 := by
        rw [div_le_iff₀ hE]
        linarith [hx.1]
      exact ⟨by linarith, by linarith⟩
    have e1 : -(9 / 4) - (len k - (len k - lE k / 4)) / lE k = -(5 / 2) := by
      field_simp
      ring
    have e2 : -(9 / 4) - (len k - len k) / lE k = -(9 / 4) := by
      rw [sub_self, zero_div, sub_zero]
    rw [h1, hΨ.segOn_comp (F := fun r => φ (σ k (r, 1))) ordConnected_Icc
      (hFσ k).continuousOn (hUσ k) (by fun_prop) hmaps, e1, e2]
  -- the beginning of a strip of the cut is the end of the edge of a strip of the box
  have hC3 : ∀ k, segOn Ψ (fun x => Λ (π k) (x, 1)) 0 (lS (π k) / 4) =
      segOn Ψ (fun r => φ (σ k (r, 1))) (9 / 4) (5 / 2) := by
    intro k
    have hS := hcut.lS_pos (π k)
    have hle : (0 : ℝ) ≤ lS (π k) / 4 := by positivity
    have h1 : segOn Ψ (fun x => Λ (π k) (x, 1)) 0 (lS (π k) / 4) =
        segOn Ψ (fun x => φ (σ k (9 / 4 + x / lS (π k), 1))) 0 (lS (π k) / 4) := by
      refine segOn_congr Ψ fun x hx => ?_
      rw [uIcc_of_le hle] at hx
      exact hE2 k x hx.1 hx.2
    have hmaps : MapsTo (fun x : ℝ => 9 / 4 + x / lS (π k)) (uIcc 0 (lS (π k) / 4))
        (Icc (-(5 / 2)) (5 / 2)) := by
      intro x hx
      rw [uIcc_of_le hle] at hx
      have hq0 : 0 ≤ x / lS (π k) := div_nonneg hx.1 hS.le
      have hq1 : x / lS (π k) ≤ 1 / 4 := by
        rw [div_le_iff₀ hS]
        linarith [hx.2]
      exact ⟨by linarith, by linarith⟩
    have e1 : 9 / 4 + 0 / lS (π k) = (9 / 4 : ℝ) := by rw [zero_div, add_zero]
    have e2 : 9 / 4 + lS (π k) / 4 / lS (π k) = (5 / 2 : ℝ) := by
      field_simp
      ring
    rw [h1, hΨ.segOn_comp (F := fun r => φ (σ k (r, 1))) ordConnected_Icc
      (hFσ k).continuousOn (hUσ k) (by fun_prop) hmaps, e1, e2]
  -- a closing strip is a strip of the box
  have hC4 : ∀ k, segOn Ψ (fun x => S k (x, 1)) 0 (L k) =
      segOn Ψ (fun r => φ (σ k (r, 1))) (-(9 / 4)) (9 / 4) := by
    intro k
    have hmaps : MapsTo (θ k) (uIcc 0 (L k)) (Icc (-(5 / 2)) (5 / 2)) := by
      intro x hx
      rw [uIcc_of_le (hLpos k).le] at hx
      have := hθmem k x hx.1 hx.2
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have h1 := hΨ.segOn_comp (F := fun r => φ (σ k (r, 1))) ordConnected_Icc
      (hFσ k).continuousOn (hUσ k) (hθ k).contDiff.continuous.continuousOn hmaps
    rw [(hθ k).apply_zero (hcut.lE_pos k)] at h1
    have h2 : θ k (L k) = 9 / 4 := (hθ k).apply_length (hcut.lS_pos (π k))
    rw [h2] at h1
    exact h1
  -- the rule of Chasles along the edge of a strip of the box
  have hC5 : ∀ k, segOn Ψ (fun r => φ (σ k (r, 1))) (-(5 / 2)) (-(9 / 4)) *
      segOn Ψ (fun r => φ (σ k (r, 1))) (-(9 / 4)) (9 / 4) *
      segOn Ψ (fun r => φ (σ k (r, 1))) (9 / 4) (5 / 2) =
      segOn Ψ (fun r => φ (σ k (r, 1))) (-(5 / 2)) (5 / 2) := by
    intro k
    have m0 : (-(5 / 2) : ℝ) ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := ⟨le_rfl, by norm_num⟩
    have m1 : (-(9 / 4) : ℝ) ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := ⟨by norm_num, by norm_num⟩
    have m2 : (9 / 4 : ℝ) ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := ⟨by norm_num, by norm_num⟩
    have m3 : (5 / 2 : ℝ) ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := ⟨by norm_num, le_rfl⟩
    rw [hΨ.segOn_mul_segOn ordConnected_Icc (hFσ k).continuousOn (hUσ k) m0 m1 m2,
      hΨ.segOn_mul_segOn ordConnected_Icc (hFσ k).continuousOn (hUσ k) m0 m2 m3]
  -- the product over the pieces
  have hA : ∏ k, segOn Ψ (fun x => Λ k (x, 1)) 0 (lS k / 4) =
      ∏ k, segOn Ψ (fun r => φ (σ k (r, 1))) (9 / 4) (5 / 2) := by
    rw [← Equiv.prod_comp π fun k => segOn Ψ (fun x => Λ k (x, 1)) 0 (lS k / 4)]
    exact Finset.prod_congr rfl fun k _ => hC3 k
  rw [hb.pushOffSign_eq_prod_pieces hΨ (closingPerm m π) hρ hℓ hjoin rep hrep1 hrep2 hbR,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [closingPiece, closingLength, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.prod_congr rfl fun k _ => hC1 k, Finset.prod_congr rfl fun k _ => hC4 k,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA,
    Finset.prod_congr rfl fun k _ => hC2 k, ← Finset.prod_congr rfl fun k _ => hC5 k,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-! ### The factors outside the box -/

/-- **The factors outside the box.**  For two functions of paths which agree on the paths inside
a set containing the upper edges of the bands away from a crossing and of the strips of a cut
between their ends, the products of the values on these edges agree. -/
theorem IsCrossingCutM.prod_segOn_outside_eq (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hinj : InjOn φ standardBall) {V : Set M} {Ψ Ψ' : ∀ a b : M, Path a b → ℤˣ}
    (hΨ : ∀ {a c : M} (p : Path a c), (∀ t, p t ∈ V) → Ψ _ _ p = Ψ' _ _ p)
    (hbZ : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, bZ j (s, 1) ∈ V)
    (hΛ : ∀ k x, 0 < x → x < len k → Λ k (x, 1) ∈ V) :
    (∏ j, segOn Ψ (fun s => bZ j (s, 1)) 0 1) *
        (∏ k, segOn Ψ (fun x => Λ k (x, 1)) (lS k / 4) (len k - lE k / 4)) =
      (∏ j, segOn Ψ' (fun s => bZ j (s, 1)) 0 1) *
        ∏ k, segOn Ψ' (fun x => Λ k (x, 1)) (lS k / 4) (len k - lE k / 4) := by
  congr 1
  · refine Finset.prod_congr rfl fun j _ => segOn_eq_of_forall_eq hΨ fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact hbZ j s hs
  · refine Finset.prod_congr rfl fun k _ => segOn_eq_of_forall_eq hΨ fun x hx => ?_
    have hS := hcut.lS_pos k
    have hE := hcut.lE_pos k
    have h1 := hcut.half_lS_le_len hinj k
    have h2 := hcut.half_lE_le_len hinj k
    rw [uIcc_of_le (by linarith)] at hx
    exact hΛ k x (by linarith [hx.1]) (by linarith [hx.2])

end KauffmanSphere

end Skein
