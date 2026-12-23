/-
The cup move on the nose: a flat affine strand beside the wall and the needle.
-/
import Canon.Lemmas.Skein.Wall.CupChart
import Canon.Lemmas.Skein.Wall.ParamDiffeo
import Canon.Lemmas.Skein.Wall.RealisationUnique

/-!
# The cup move on the nose

Let the thin bands of a germ of a tangle contain, in a wall chart, the vertical ribbon along a
segment of the plane `x = xa` beside the wall, which rises with the slope `mz > 0` with respect to
the parameter.  The needle of `Canon/Lemmas/Skein/Wall/CupDefs.lean` at a point of the segment
pushes a finger of the ribbon through the wall.  If the box of the needle meets the thin bands in
the ribbon only and the heights of the other points over the wall stay away, the stated tangles of
the thin bands and of their images under the needle are related by a cup move through the wall:
this is the chart of the cup move of a needle (`Skein.KRel.IsWallChart.exists_cupChart_needle`)
for the affine height `y ↦ zc + mz (y - yc) / vy`, read on the bands.

## Main results

* `Skein.KRel.needleBox_affine`: the box of the needle along an affine strand.
* `Skein.KRel.isWallCupMove_needle_thinBand`: the cup move on the nose.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- The box of the needle of size `4 w` along the line `z = zc + mz (y - yc) / vy` is the box
`|x| ≤ 3 |xa|`, `|y - yc| ≤ 6 w |vy| / mz`, `|z - zc| ≤ 12 w`. -/
theorem needleBox_affine (xa yc zc w : ℝ) {vy mz : ℝ} (hvy : vy ≠ 0) (hmz : 0 < mz) :
    needleBox xa (fun y => zc + mz * (y - yc) / vy) zc (4 * w) =
      {q | |q 0| ≤ 3 * |xa| ∧ |q 1 - yc| ≤ 6 * w * |vy| / mz ∧ |q 2 - zc| ≤ 12 * w} := by
  ext q
  have h1 : |zc + mz * (q 1 - yc) / vy - zc| = mz * |q 1 - yc| / |vy| := by
    rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hmz]
  have hvy' : 0 < |vy| := abs_pos.2 hvy
  simp only [needleBox, mem_ofPred_eq, h1]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · rw [div_le_iff₀ hvy', le_div_iff₀ hmz]
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- **The cup move on the nose.**  Let the band of the component `k₀` of the thin bands of width
`w` of the germ `(c, a)` be, for `|x - xc| ≤ r`, the vertical ribbon over the segment
`x ↦ (xa, yc + vy (x - xc), zc + mz (x - xc))` of the plane `x = xa` beside the wall, `xa ≠ 0`,
`vy ≠ 0`, `mz > 0`, which crosses the box `|x| ≤ 3 |xa|`, `|y - yc| ≤ 6 w |vy| / mz`,
`|z - zc| ≤ 12 w` of the chart (`6 w ≤ mz r`).  Suppose that the thin bands meet this box in the
ribbon only, and that no point of the thin bands over the component of the wall through the
chart has its height within `4 w` of `zc`.  Let `Ξ` be the needle of size `4 w` at the point of
parameter `xc`: in the chart it is the shear with the profile `needleProfile xa κ 1 ζ`,
`κ y = mz (y - yc) / (2 w vy)`, `ζ z = heightCut ((z - zc) / (4 w))`.  Then the stated tangles of
the thin bands and of their images under `Ξ`, with the same states, are related by a cup move
through the wall.  The ends of the bands lie outside the box, where `Ξ` is the identity, so the
states are those of the ends which have not moved. -/
theorem isWallCupMove_needle_thinBand
    {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) {w : ℝ} (hw : 0 < w)
    {k₀ : Fin n ⊕ Fin m} {s₀ ℓ xc r xa yc zc vy mz : ℝ} (hℓ : 0 < ℓ)
    (hxa : xa ≠ 0) (hvy : vy ≠ 0) (hmz : 0 < mz)
    (hbox : 6 * w ≤ mz * r)
    (hwin : Icc (s₀ + ℓ * (xc - r)) (s₀ + ℓ * (xc + r)) ⊆
      interior (coreDom (n := n) (m := m) k₀))
    (hflat : ∀ x, |x - xc| ≤ r → ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a k₀ (s₀ + ℓ * x, w * t) =
        ψ !₂[xa, yc + vy * (x - xc), zc + mz * (x - xc) + w * t])
    (hiso : ∀ k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k → p.2 ∈ Icc (-1 : ℝ) 1 →
      Sum.elim (thinBand w c) (thinBand w a) k p ∈
        ψ '' {q | |q 0| ≤ 3 * |xa| ∧ |q 1 - yc| ≤ 6 * w * |vy| / mz ∧ |q 2 - zc| ≤ 12 * w} →
      ∃ x, |x - xc| < r ∧ SameParam k k₀ p.1 (s₀ + ℓ * x))
    (hgap : ∀ k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k → p.2 ∈ Icc (-1 : ℝ) 1 →
      (Sum.elim (thinBand w c) (thinBand w a) k p).1 ∈ W →
      connectedComponentIn W (Sum.elim (thinBand w c) (thinBand w a) k p).1 =
        connectedComponentIn W (e.symm 0) →
      4 * w < |(Sum.elim (thinBand w c) (thinBand w a) k p).2 - zc|)
    (Ξ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hΞ : ∀ q, Ξ (ψ q) = ψ (xShear (needleProfile xa (fun y => mz * (y - yc) / (2 * w * vy))
      (fun _ => 1) fun z => heightCut ((z - zc) / (4 * w))) q))
    (hΞr : ∀ x, x ∉ range ψ → Ξ x = x)
    (σ : Fin m → Bool → ℤˣ) {T T' : StatedSurfaceTangle I S}
    (h0 : T.1 = (bandSystemSet (thinBand w c) (thinBand w a), bandEnds (thinBand w a) σ))
    (h1 : T'.1 = (bandSystemSet (fun i q => Ξ (thinBand w c i q))
        (fun j q => Ξ (thinBand w a j q)),
      bandEnds (fun j q => Ξ (thinBand w a j q)) σ)) :
    StatedTangle.IsWallCupMove o W T T' := by
  -- the height of the strand as a function of the second coordinate
  set h : ℝ → ℝ := fun y => zc + mz * (y - yc) / vy with hh
  have hyc : h yc = zc := by simp [hh]
  have hμ : (0 : ℝ) < 4 * w := by linarith
  have hhx : ∀ x, h (yc + vy * (x - xc)) = zc + mz * (x - xc) := fun x => by
    simp only [hh]
    field_simp
    ring
  have hsm : ContDiff ℝ ∞ h := by
    simp only [hh]
    fun_prop
  have hderiv : ∀ y, deriv h y = mz / vy := fun y => by
    have h1 : HasDerivAt h (mz * 1 / vy) y :=
      (((hasDerivAt_id y).sub_const yc).const_mul mz).div_const vy |>.const_add zc
    rw [h1.deriv, mul_one]
  have hsurj : Surjective h := fun z => ⟨yc + vy * (z - zc) / mz, by
    simp only [hh]
    field_simp
    ring⟩
  -- the needle in the form of the chart of the cup move
  have hκ : (fun y => 2 * (h y - h yc) / (4 * w)) = fun y => mz * (y - yc) / (2 * w * vy) := by
    funext y
    rw [hyc]
    simp only [hh]
    field_simp
    ring
  have hΞ' : ∀ q, Ξ (ψ q) = ψ (xShear (needleProfile xa (fun y => 2 * (h y - h yc) / (4 * w))
      (fun _ => 1) fun z => heightCut ((z - h yc) / (4 * w))) q) := fun q => by
    rw [hκ, hyc]
    exact hΞ q
  -- the points of the thin bands in the box
  set B : Set (S × ℝ) := bandSystemSet (thinBand w c) (thinBand w a) with hBdef
  have hboxeq := needleBox_affine xa yc zc w hvy hmz
  have hper : ∀ (k : Fin n ⊕ Fin m) (s x t : ℝ), SameParam k k₀ s (s₀ + ℓ * x) →
      Sum.elim (thinBand w c) (thinBand w a) k (s, t) =
        Sum.elim c a k₀ (s₀ + ℓ * x, w * t) := by
    rintro k s x t ⟨rfl, hs | ⟨hk, z, hz⟩⟩
    · rw [elim_thinBand_apply, hs]
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
      rw [elim_thinBand_apply, hz]
      exact (apply_add_int_of_periodic (hg.closed.2.1 i) z s (w * t)).symm
  have hparam : ∀ x, |x - xc| ≤ r → s₀ + ℓ * x ∈ interior (coreDom (n := n) (m := m) k₀) := by
    intro x hx
    have h2 := abs_le.1 hx
    refine hwin ⟨?_, ?_⟩ <;> nlinarith
  have hB : B ∩ ψ '' needleBox xa h (h yc) (4 * w) =
      ψ '' {q | q 0 = xa ∧ |h (q 1) - h yc| ≤ 3 * (4 * w) / 2 ∧ |q 2 - h (q 1)| ≤ 4 * w / 4} := by
    ext P
    constructor
    · rintro ⟨hPB, q, hq, rfl⟩
      obtain ⟨k, s, hs, t, ht, hkq⟩ := mem_bandSystemSet_iff_elim.1 hPB
      have hq' := hq
      rw [hyc, hboxeq] at hq'
      obtain ⟨x, hx, hsame⟩ := hiso k (s, t) hs ht (by rw [hkq]; exact mem_image_of_mem ψ hq')
      have hqx : ψ q = ψ !₂[xa, yc + vy * (x - xc), zc + mz * (x - xc) + w * t] := by
        rw [← hkq, hper k s x t hsame, hflat x hx.le t ht]
      have hqe := hψ.isFibreChart.injective hqx
      refine mem_image_of_mem ψ ⟨by rw [hqe]; simp, hq.2.1, ?_⟩
      have e1 : q 1 = yc + vy * (x - xc) := by rw [hqe]; simp
      have e2 : q 2 = zc + mz * (x - xc) + w * t := by rw [hqe]; simp
      rw [e1, e2, hhx, add_sub_cancel_left, abs_mul, abs_of_pos hw]
      have := abs_le.2 ht
      nlinarith
    · rintro ⟨q, ⟨hq0, hq1, hq2⟩, rfl⟩
      set x : ℝ := xc + (q 1 - yc) / vy with hx
      have hy : yc + vy * (x - xc) = q 1 := by
        rw [hx]
        field_simp
        ring
      have hxr : |x - xc| ≤ r := by
        have h3 : |h (q 1) - h yc| = mz * |x - xc| := by
          rw [← hy, hhx, hyc, add_sub_cancel_left, abs_mul, abs_of_pos hmz]
        rw [h3] at hq1
        by_contra hcon
        have := mul_lt_mul_of_pos_left (not_le.1 hcon) hmz
        linarith
      have ht : (q 2 - h (q 1)) / w ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hw, div_le_iff₀ hw]
        linarith
      have hpt : Sum.elim c a k₀ (s₀ + ℓ * x, w * ((q 2 - h (q 1)) / w)) = ψ q := by
        rw [hflat x hxr _ ht]
        congr 1
        have e3 : zc + mz * (x - xc) + w * ((q 2 - h (q 1)) / w) = q 2 := by
          rw [← hhx, hy]
          field_simp
          ring
        rw [hy, e3, ← hq0]
        exact (eq_vec3 q).symm
      refine ⟨mem_bandSystemSet_iff_elim.2 ⟨k₀, s₀ + ℓ * x, interior_subset (hparam x hxr),
        _, ht, ?_⟩, mem_image_of_mem ψ ⟨?_, hq1, ?_⟩⟩
      · rw [elim_thinBand_apply, hpt]
      · rw [hq0]
        nlinarith [abs_nonneg xa]
      · have h5 : |q 2 - h yc| ≤ |q 2 - h (q 1)| + |h (q 1) - h yc| := by
          have := abs_add_le (q 2 - h (q 1)) (h (q 1) - h yc)
          rwa [sub_add_sub_cancel] at this
        linarith
  have hgap' : ∀ p ∈ B, p.1 ∈ connectedComponentIn W (e.symm 0) →
      p.2 ∉ Icc (h yc - 4 * w) (h yc + 4 * w) := by
    intro p hp hpc hmem
    obtain ⟨k, s, hs, t, ht, rfl⟩ := mem_bandSystemSet_iff_elim.1 hp
    have h6 := hgap k (s, t) hs ht (connectedComponentIn_subset W _ hpc)
      (connectedComponentIn_eq hpc).symm
    rw [hyc] at hmem
    have h7 : |(Sum.elim (thinBand w c) (thinBand w a) k (s, t)).2 - zc| ≤ 4 * w :=
      abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    linarith
  obtain ⟨ψ₂, f, ε, hψ₂, hf, hε, hS, hF, hout, hgapf⟩ :=
    hψ.exists_cupChart_needle hxa hsm (fun y => by rw [hderiv]; exact div_ne_zero hmz.ne' hvy)
      hsurj (χ := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) hμ (fun _ _ => rfl) hΞ' hΞr hB hgap'
  -- the ends of the bands are outside the box
  have hfix : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      Ξ (thinBand w a j (t, s)) = thinBand w a j (t, s) := by
    intro j t ht s hs
    refine needle_of_notMem hxa hμ hΞ' hΞr fun hmem => ?_
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    rw [hyc, hboxeq] at hmem
    obtain ⟨x, hx, hk, hsame⟩ := hiso (Sum.inr j) (t, s) ht01 hs hmem
    have h8 := hparam x hx.le
    rw [← hk, coreDom_inr, interior_Icc] at h8
    rcases hsame with hsame | ⟨hl, -⟩
    · rw [← hsame] at h8
      rcases ht with rfl | rfl
      · exact lt_irrefl _ h8.1
      · exact lt_irrefl _ h8.2
    · simp at hl
  have hT' : T'.1.1 = Ξ '' B := by
    rw [h1]
    exact TangleStack.bandSystemSet_comp Ξ (thinBand w c) (thinBand w a)
  refine ⟨ψ₂, f, ε, hψ₂, hf, hε, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]
    exact hS
  · rw [hT']
    exact hF
  · rw [hT', h0]
    exact hout
  · rw [h0, h1]
    exact (bandEnds_comp_of_eq Ξ (thinBand w a) σ hfix).symm
  · rw [h0]
    exact hgapf

end Skein.KRel
