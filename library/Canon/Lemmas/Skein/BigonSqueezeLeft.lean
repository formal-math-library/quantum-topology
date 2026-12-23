/-
The coproduct of a collared stated tangle of the bigon, computed after squeezing the tangle
into the left half.
-/
import Canon.Lemmas.Skein.BigonBasis
import Canon.Lemmas.Skein.BigonCollar
import Canon.Lemmas.Skein.BigonCollarEnds
import Canon.Lemmas.Skein.BigonSqueeze
import Canon.Lemmas.Skein.JointTransverse
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.Wall.Ambient
import Canon.Skein.Bigon
import Canon.Skein.StatedAlgebra

/-!
# The state sum of a collared tangle squeezed to the left

Let `T` be a collared stated tangle of the bigon `[0, 1] × ℝ`: over the collar `x ≥ 1 - δ` of
the right boundary line it consists of the flat bands at the levels `k < nR`.  The stretching
of the strip by the function `Skein.Bigon.squeezeLeft δ` squeezes the part of `T` over
`x ≤ 1 - δ` into the left half and stretches the right collar over the right half.  The image
is isotopic to `T`, it is vertically transverse to the middle line, its lift to the left half
is `T` itself with new states on the right ends, and its lift to the right half consists of
flat bands.  So the coproduct of the class of `T` is the sum, over the states `ν` of the right
ends, of the tensor products of the class of `T` with the states `ν` on its right ends and of
the class of the parallel arcs with the states `ν` on the left and the states of `T` on the
right.

## Main results

* `Skein.Bigon.IsCollaredParam.coproduct_eq_sum_right`: the coproduct of a collared tangle as
  a sum over the states of its right ends.

The lemmas of the namespace `Skein.Bigon.SqueezeLeft` are the steps of the proof: the
preimages of the squeezed tangle under the two halves, its vertical transversality to the
middle line, and its lifts.
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Skein

namespace Bigon

namespace SqueezeLeft

/-! ### The squeezing function -/

section Function

variable {δ : ℝ} {φ : ℝ → ℝ}

/-- A function that halves the arguments up to `1 - δ` fixes `0`. -/
theorem map_zero (hδ : δ < 1 / 2) (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2) : φ 0 = 0 := by
  have h := haff 0 (by linarith)
  rwa [zero_div] at h

/-- An increasing function that fixes `0` and `1` maps the segment `[0, 1]` into itself. -/
theorem map_mem_Icc (hδ : δ < 1 / 2) (h1 : φ 1 = 1) (hm : StrictMono φ)
    (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    φ x ∈ Icc (0 : ℝ) 1 :=
  ⟨by rw [← map_zero hδ haff]; exact hm.monotone hx.1, by rw [← h1]; exact hm.monotone hx.2⟩

/-- The squeezing function takes a value at most `(1 - δ) / 2` exactly up to `1 - δ`. -/
theorem map_le_iff (hm : StrictMono φ) (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2) {x : ℝ} :
    φ x ≤ (1 - δ) / 2 ↔ x ≤ 1 - δ := by
  rw [← haff (1 - δ) le_rfl]
  exact hm.le_iff_le

/-- The squeezing function maps the collar `[1 - δ, 1]` onto `[(1 - δ) / 2, 1]`. -/
theorem exists_map_eq (hδ0 : 0 < δ) (hc : Continuous φ) (h1 : φ 1 = 1)
    (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2) {v : ℝ} (hv : v ∈ Icc ((1 - δ) / 2) 1) :
    ∃ x ∈ Icc (1 - δ) 1, φ x = v := by
  have h := intermediate_value_Icc (show 1 - δ ≤ 1 by linarith) hc.continuousOn
  rw [haff (1 - δ) le_rfl, h1] at h
  obtain ⟨x, hx, rfl⟩ := h hv
  exact ⟨x, hx, rfl⟩

/-- The first coordinate of the image of a point under the stretching by a function that maps
the segment into itself. -/
theorem stretch_fst_coe (hδ : δ < 1 / 2) (h1 : φ 1 = 1) (hm : StrictMono φ)
    (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    ((stretch φ p).1.1 : ℝ) = φ p.1.1 := by
  simp only [stretch]
  rw [projIcc_of_mem zero_le_one (map_mem_Icc hδ h1 hm haff p.1.1.2)]

end Function

/-! ### The two halves of the squeezed tangle -/

section Halves

variable {δ : ℝ} {φ : ℝ → ℝ} {nR : ℕ} {B : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}

/-- **The left half of the squeezed tangle.**  If a set of points of the thickened strip
consists of flat bands over the collar `x ≥ 1 - δ`, the part over the left half of its image
under the stretching by the squeezing function is the set itself. -/
theorem preimage_half_zero_image_stretch (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hc : Continuous φ)
    (h1 : φ 1 = 1) (hm : StrictMono φ) (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2)
    (hR : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) →
      (p ∈ B ↔ ∃ k : ℕ, k < nR ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4)) :
    Prod.map (IsCoproduct.half 0) id ⁻¹' (stretch φ '' B) = B := by
  ext q
  constructor
  · rintro ⟨p, hp, he⟩
    have e1 : φ p.1.1 = (q.1.1 : ℝ) / 2 := by
      have h := congrArg (fun z : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (z.1.1 : ℝ)) he
      simp only [Prod.map_fst] at h
      rwa [stretch_fst_coe hδ h1 hm haff, half_zero_fst] at h
    have e2 : p.1.2 = q.1.2 := by
      have h := congrArg (fun z : (Icc (0 : ℝ) 1 × ℝ) × ℝ => z.1.2) he
      exact h
    have e3 : p.2 = q.2 := by
      have h := congrArg Prod.snd he
      exact h
    by_cases hx : (p.1.1 : ℝ) ≤ 1 - δ
    · rw [haff _ hx] at e1
      have hpq : p = q := Prod.ext (Prod.ext (Subtype.ext (by linarith)) e2) e3
      exact hpq ▸ hp
    · have hq : 1 - δ ≤ (q.1.1 : ℝ) := by
        have h := not_le.1 ((not_congr (map_le_iff hm haff)).2 hx)
        rw [e1] at h
        linarith
      obtain ⟨k, hk, hy, hh⟩ := (hR p (not_le.1 hx).le).1 hp
      exact (hR q hq).2 ⟨k, hk, e2 ▸ hy, e3 ▸ hh⟩
  · intro hq
    by_cases hx : (q.1.1 : ℝ) ≤ 1 - δ
    · refine ⟨q, hq, Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl⟩
      show ((stretch φ q).1.1 : ℝ) = ((IsCoproduct.half 0 q.1).1 : ℝ)
      rw [stretch_fst_coe hδ h1 hm haff, half_zero_fst, haff _ hx]
    · have hx' : 1 - δ < (q.1.1 : ℝ) := not_le.1 hx
      obtain ⟨x, hx0, hxv⟩ := exists_map_eq hδ0 hc h1 haff (v := (q.1.1 : ℝ) / 2)
        ⟨by linarith, by linarith [q.1.1.2.2]⟩
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx0.1], hx0.2⟩
      obtain ⟨k, hk, hy, hh⟩ := (hR q hx'.le).1 hq
      refine ⟨((⟨x, hxI⟩, q.1.2), q.2), (hR _ hx0.1).2 ⟨k, hk, hy, hh⟩,
        Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl⟩
      show ((stretch φ ((⟨x, hxI⟩, q.1.2), q.2)).1.1 : ℝ) = ((IsCoproduct.half 0 q.1).1 : ℝ)
      rw [stretch_fst_coe hδ h1 hm haff, half_zero_fst]
      exact hxv

/-- **The right half of the squeezed tangle.**  If a set of points of the thickened strip
consists of flat bands over the collar `x ≥ 1 - δ`, the part over the right half of its image
under the stretching by the squeezing function consists of the flat bands. -/
theorem preimage_half_one_image_stretch (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hc : Continuous φ)
    (h1 : φ 1 = 1) (hm : StrictMono φ) (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2)
    (hR : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) →
      (p ∈ B ↔ ∃ k : ℕ, k < nR ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4)) :
    Prod.map (IsCoproduct.half 1) id ⁻¹' (stretch φ '' B) =
      {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ |
        ∃ k : ℕ, k < nR ∧ q.1.2 = (k : ℝ) ∧ |q.2 - (k : ℝ)| ≤ 1 / 4} := by
  ext q
  constructor
  · rintro ⟨p, hp, he⟩
    have e1 : φ p.1.1 = ((q.1.1 : ℝ) + 1) / 2 := by
      have h := congrArg (fun z : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (z.1.1 : ℝ)) he
      simp only [Prod.map_fst] at h
      rwa [stretch_fst_coe hδ h1 hm haff, half_one_fst] at h
    have e2 : p.1.2 = q.1.2 := by
      have h := congrArg (fun z : (Icc (0 : ℝ) 1 × ℝ) × ℝ => z.1.2) he
      exact h
    have e3 : p.2 = q.2 := by
      have h := congrArg Prod.snd he
      exact h
    have hx : 1 - δ ≤ (p.1.1 : ℝ) := by
      by_contra hlt
      have h := (map_le_iff hm haff).2 (not_le.1 hlt).le
      rw [e1] at h
      linarith [q.1.1.2.1]
    obtain ⟨k, hk, hy, hh⟩ := (hR p hx).1 hp
    exact ⟨k, hk, e2 ▸ hy, e3 ▸ hh⟩
  · rintro ⟨k, hk, hy, hh⟩
    obtain ⟨x, hx0, hxv⟩ := exists_map_eq hδ0 hc h1 haff (v := ((q.1.1 : ℝ) + 1) / 2)
      ⟨by linarith [q.1.1.2.1], by linarith [q.1.1.2.2]⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx0.1], hx0.2⟩
    refine ⟨((⟨x, hxI⟩, q.1.2), q.2), (hR _ hx0.1).2 ⟨k, hk, hy, hh⟩,
      Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl⟩
    show ((stretch φ ((⟨x, hxI⟩, q.1.2), q.2)).1.1 : ℝ) = ((IsCoproduct.half 1 q.1).1 : ℝ)
    rw [stretch_fst_coe hδ h1 hm haff, half_one_fst]
    exact hxv

end Halves

/-! ### The squeezed tangle is vertically transverse to the middle line -/

section Transverse

/-- Two levels within `1 / 4` of one height are equal. -/
theorem level_eq {k k' : ℕ} {h : ℝ} (hk : |h - k| ≤ 1 / 4) (hk' : |h - k'| ≤ 1 / 4) :
    k = k' := by
  have h1 := abs_le.1 hk
  have h2 := abs_le.1 hk'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h3 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [h1.1, h1.2, h2.1, h2.2]
  · have h3 : (k' : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- A curve of the strip whose first coordinate has a non-zero derivative at a time crosses the
middle line transversally there. -/
theorem isTransverseAtB_midLine {γ : ℝ → Icc (0 : ℝ) 1 × ℝ} {t d : ℝ} (hd : d ≠ 0)
    (h : HasDerivAt (fun s => ((γ s).1 : ℝ)) d t) :
    IsTransverseAtB ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) midLine γ t := by
  refine ⟨univ, Filter.univ_mem, fun z => (z.1 : ℝ) - 1 / 2, ?_, ?_, d, hd, ?_⟩
  · have h1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - 1 / 2) :=
      (contDiff_id.sub contDiff_const).contMDiff
    exact (h2.comp h1).contMDiffOn
  · ext z
    simp [midLine, sub_eq_zero]
  · exact h.sub_const _

variable {δ : ℝ} {nL nR n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ} {φ : ℝ → ℝ}
  {TL : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

/-- **The squeezed tangle is vertically transverse to the middle line.**  The image of a
collared tangle under the stretching by the squeezing function meets the middle line in the
image of its right collar, where its bands are flat and cross the collar vertically and
transversally. -/
theorem isVerticallyTransverse_midLine (hcol : IsCollaredParam δ nL nR c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hdiff : Differentiable ℝ φ) (hd : ∀ x, 0 < deriv φ x) (h1 : φ 1 = 1) (hm : StrictMono φ)
    (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2)
    {Φ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hΦ : IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Φ) (hΦ1 : Φ 1 = stretch φ)
    (hTLb : TL.1.1 = stretch φ '' bandSystemSet c a) (hTLe : TL.1.2 = bandEnds a σ) :
    TL.IsVerticallyTransverse midLine := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hpar := h.comp_diffeotopy hΦ h11
  rw [hΦ1] at hpar
  have hends := h.bandEnds_comp_diffeotopy hΦ h11 σ
  rw [hΦ1] at hends
  have hfst : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, ((stretch φ p).1.1 : ℝ) = φ p.1.1 :=
    stretch_fst_coe hcol.lt h1 hm haff
  have hmid : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (stretch φ p).1 ∈ midLine →
      1 - δ < (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) < 1 := by
    intro p hp
    have e : φ p.1.1 = 1 / 2 := by
      rw [← hfst]
      exact hp
    constructor
    · by_contra hle
      have h2 := (map_le_iff hm haff).2 (not_lt.1 hle)
      rw [e] at h2
      linarith [hcol.pos]
    · refine lt_of_le_of_ne p.1.1.2.2 fun hx => ?_
      rw [hx, h1] at e
      norm_num at e
  refine ⟨n, m, fun i => stretch φ ∘ c i, fun j => stretch φ ∘ a j, σ, hpar, ?_, ?_, ?_, ?_⟩
  · exact Prod.ext (hTLb.trans (TangleStack.bandSystemSet_comp _ _ _).symm) (hTLe.trans hends.symm)
  · intro i p hp hmem
    exfalso
    have h2 := hcol.lt_closed_lt h i hp
    have h3 := (hmid (c i p) hmem).1
    linarith [h2.2]
  · intro j p hp hmem
    obtain ⟨hx1, hx2⟩ := hmid (a j p) hmem
    obtain ⟨hv1, hv2, d, hd0, hder⟩ := hcol.vertical j p hp (Or.inr ⟨hx1.le, hx2⟩)
    refine ⟨fun s hs => ?_, hv2, ?_⟩
    · show ((stretch φ (a j (p.1, s))).1 : Icc (0 : ℝ) 1 × ℝ) = (stretch φ (a j p)).1
      simp only [stretch, hv1 s hs]
    · have hφd : HasDerivAt φ (deriv φ ((a j (p.1, p.2)).1.1 : ℝ))
          ((a j (p.1, p.2)).1.1 : ℝ) := (hdiff _).hasDerivAt
      have hcomp := hφd.comp p.1 hder
      refine isTransverseAtB_midLine (mul_ne_zero (hd _).ne' hd0) (hcomp.congr_of_eventuallyEq ?_)
      exact Filter.Eventually.of_forall fun t => hfst _
  · intro p hp q hq hpc hqc hh
    rw [hTLb] at hp hq
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    have hpx := hmid p₀ hpc
    have hqx := hmid q₀ hqc
    have ex : (p₀.1.1 : ℝ) = q₀.1.1 := by
      refine hm.injective ?_
      rw [← hfst, ← hfst]
      exact Eq.trans hpc hqc.symm
    obtain ⟨k, -, hy, hk⟩ := (hcol.right p₀ hpx.1.le).1 hp₀
    obtain ⟨k', -, hy', hk'⟩ := (hcol.right q₀ hqx.1.le).1 hq₀
    have hh' : p₀.2 = q₀.2 := hh
    rw [hh'] at hk
    have hkk := level_eq hk hk'
    have hpq : p₀ = q₀ :=
      Prod.ext (Prod.ext (Subtype.ext ex) (by rw [hy, hy', hkk])) hh'
    rw [hpq]

end Transverse

/-! ### The halves of the strip at the boundary lines -/

section HalfBoundary

/-- The left half of the strip fixes the points of the left boundary line. -/
theorem half_zero_eq_self {z : Icc (0 : ℝ) 1 × ℝ} (hz : (z.1 : ℝ) = 0) :
    IsCoproduct.half 0 z = z :=
  Prod.ext (Subtype.ext (by rw [half_zero_fst, hz, zero_div])) rfl

/-- The right half of the strip fixes the points of the right boundary line. -/
theorem half_one_eq_self {z : Icc (0 : ℝ) 1 × ℝ} (hz : (z.1 : ℝ) = 1) :
    IsCoproduct.half 1 z = z :=
  Prod.ext (Subtype.ext (by rw [half_one_fst, hz]; norm_num)) rfl

/-- The left half of the strip sends exactly the left boundary line to the boundary. -/
theorem half_zero_mem_boundary_iff {z : Icc (0 : ℝ) 1 × ℝ} :
    IsCoproduct.half 0 z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔
      (z.1 : ℝ) = 0 := by
  rw [mem_boundary_strip_iff, half_zero_fst]
  have h1 := z.1.2.2
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    exact Or.inl (by rw [h, zero_div])

/-- The right half of the strip sends exactly the right boundary line to the boundary. -/
theorem half_one_mem_boundary_iff {z : Icc (0 : ℝ) 1 × ℝ} :
    IsCoproduct.half 1 z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔
      (z.1 : ℝ) = 1 := by
  rw [mem_boundary_strip_iff, half_one_fst]
  have h0 := z.1.2.1
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    exact Or.inr (by rw [h]; norm_num)

/-- A point of the right boundary line, seen in the left half, is the point of the left
boundary line at the same level, seen in the right half. -/
theorem half_zero_eq_half_one {z w : Icc (0 : ℝ) 1 × ℝ} (hz : (z.1 : ℝ) = 1)
    (hw : (w.1 : ℝ) = 0) (h : z.2 = w.2) : IsCoproduct.half 0 z = IsCoproduct.half 1 w :=
  Prod.ext (Subtype.ext (by rw [half_zero_fst, half_one_fst, hz, hw, zero_add])) h

/-- The two halves of the strip are injective maps. -/
theorem half_injective (i : Fin 2) : Function.Injective (IsCoproduct.half i) := by
  intro z w h
  have e1 : ((IsCoproduct.half i z).1 : ℝ) = (IsCoproduct.half i w).1 := by rw [h]
  rw [(half_fst_snd i z).1, (half_fst_snd i w).1] at e1
  have e2 : (IsCoproduct.half i z).2 = (IsCoproduct.half i w).2 := by rw [h]
  exact Prod.ext (Subtype.ext (by linarith)) e2

/-- A point of the left half and a point of the right half with the same image in the strip
lie on the right and on the left boundary line, at the same level. -/
theorem half_zero_eq_half_one_imp {z w : Icc (0 : ℝ) 1 × ℝ}
    (h : IsCoproduct.half 0 z = IsCoproduct.half 1 w) :
    (z.1 : ℝ) = 1 ∧ (w.1 : ℝ) = 0 ∧ z.2 = w.2 := by
  have e1 : ((IsCoproduct.half 0 z).1 : ℝ) = (IsCoproduct.half 1 w).1 := by rw [h]
  rw [half_zero_fst, half_one_fst] at e1
  have e2 : (IsCoproduct.half 0 z).2 = (IsCoproduct.half 1 w).2 := by rw [h]
  exact ⟨by linarith [z.1.2.2, w.1.2.1], by linarith [z.1.2.2, w.1.2.1], e2⟩

end HalfBoundary

/-! ### Parallel arcs -/

section Arcs

variable {N : ℕ}

/-- The points of the bands of parallel arcs in which a higher arc ends higher on both edges:
those of the flat bands at the levels below the number of arcs. -/
theorem mem_arcs_bands (ν ρ : Fin N → ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (arcs.tangle 1 ν ρ).1.1 ↔
      ∃ k : ℕ, k < N ∧ q.1.2 = (k : ℝ) ∧ |q.2 - (k : ℝ)| ≤ 1 / 4 := by
  show q ∈ bandSystemSet (fun i : Fin 0 => i.elim0)
    (band (fun j : Fin N => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) fun j => ((j : ℕ) : ℝ)) ↔ _
  rw [mem_bandSystemSet_band]
  simp only [Units.val_one, Int.cast_one, one_mul, sub_self, zero_mul, add_zero]
  constructor
  · rintro ⟨j, hy, hh⟩
    exact ⟨j, j.2, hy, hh⟩
  · rintro ⟨k, hk, hy, hh⟩
    exact ⟨⟨k, hk⟩, hy, hh⟩

/-- The ends with the state `l` of parallel arcs in which a higher arc ends higher on both
edges: the vertical segments at the levels of the arcs, on the left boundary line where the
left state is `l` and on the right boundary line where the right state is `l`. -/
theorem mem_arcs_ends (ν ρ : Fin N → ℤˣ) (l : ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (arcs.tangle 1 ν ρ).1.2 l ↔
      ∃ j : Fin N, q.1.2 = ((j : ℕ) : ℝ) ∧ |q.2 - ((j : ℕ) : ℝ)| ≤ 1 / 4 ∧
        ((ν j = l ∧ (q.1.1 : ℝ) = 0) ∨ (ρ j = l ∧ (q.1.1 : ℝ) = 1)) := by
  show q ∈ bandEnds
    (band (fun j : Fin N => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) fun j => ((j : ℕ) : ℝ))
    (fun j e => bif e then ρ j else ν j) l ↔ _
  rw [mem_bandEnds_band]
  simp only [Units.val_one, Int.cast_one, one_mul, cond_false, cond_true]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h3, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨h3, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨h3, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩

/-- Parallel arcs with the same states on the right determine their states on the left. -/
theorem arcs_left_injective (ρ : Fin N → ℤˣ) :
    Function.Injective fun ν : Fin N → ℤˣ => arcs.tangle 1 ν ρ := by
  intro ν ν' h
  have h1 : bandEnds
      (band (fun j : Fin N => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) fun j => ((j : ℕ) : ℝ))
      (fun j e => bif e then ρ j else ν j) = bandEnds
      (band (fun j : Fin N => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) fun j => ((j : ℕ) : ℝ))
      (fun j e => bif e then ρ j else ν' j) := congrArg (fun T => T.1.2) h
  funext j
  exact congrFun (congrFun (eq_of_bandEnds_band_eq h1) j) false

end Arcs

/-! ### The lifts of the squeezed tangle -/

section Lifts

variable {δ : ℝ} {nL nR n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ} {φ : ℝ → ℝ}
  {T T' TL : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

/-- The points of a collared tangle on the right boundary line are those of the flat bands. -/
theorem mem_bands_right (hcol : IsCollaredParam δ nL nR c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : (p.1.1 : ℝ) = 1) :
    p ∈ T.1.1 ↔ ∃ k : ℕ, k < nR ∧ p.1.2 = (k : ℝ) ∧ |p.2 - (k : ℝ)| ≤ 1 / 4 := by
  rw [hT]
  exact hcol.right p (by rw [hp]; linarith [hcol.pos])

/-- Relabelling the right ends of a tangle keeps the states of the points of the left boundary
line. -/
theorem relabel_iff_left {ν : Fin nR → ℤˣ} (hν : IsStdRelabel 1 ν T T') (l : ℤˣ)
    {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hp : (p.1.1 : ℝ) = 0) : p ∈ T'.1.2 l ↔ p ∈ T.1.2 l := by
  rw [hν.2 l p]
  constructor
  · rintro ⟨-, ⟨-, hl⟩ | ⟨h1, -⟩⟩
    · exact hl
    · rw [hp] at h1
      exact absurd h1 zero_ne_one
  · intro hl
    exact ⟨(T.ends_subset_inter_boundary l hl).1, Or.inl ⟨by rw [hp, sub_self], hl⟩⟩

/-- After relabelling the right ends of a collared tangle, the points of the right boundary
line with the state `l` are those of the flat bands at the levels with the new state `l`. -/
theorem relabel_iff_right (hcol : IsCollaredParam δ nL nR c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) {ν : Fin nR → ℤˣ}
    (hν : IsStdRelabel 1 ν T T') (l : ℤˣ) {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : (p.1.1 : ℝ) = 1) :
    p ∈ T'.1.2 l ↔
      ∃ j : Fin nR, p.1.2 = ((j : ℕ) : ℝ) ∧ |p.2 - ((j : ℕ) : ℝ)| ≤ 1 / 4 ∧ ν j = l := by
  rw [hν.2 l p]
  constructor
  · rintro ⟨hB, ⟨h0, -⟩ | ⟨-, k, hy, hk⟩⟩
    · rw [hp, sub_self] at h0
      exact absurd h0 one_ne_zero
    · obtain ⟨k', -, hy', hh⟩ := (mem_bands_right hcol hT hp).1 hB
      have hkk : k' = (k : ℕ) := Nat.cast_injective (R := ℝ) (hy'.symm.trans hy)
      rw [hkk] at hh
      exact ⟨k, hy, hh, hk⟩
  · rintro ⟨j, hy, hh, hj⟩
    exact ⟨(mem_bands_right hcol hT hp).2 ⟨j, j.2, hy, hh⟩, Or.inr ⟨hp, j, hy, hj⟩⟩

/-- **The lifts of the squeezed tangle, first half.**  The collared tangle with new states
`ν` on its right ends and the parallel arcs with the states `ν` on the left and the states of
the tangle on the right form a lift of the squeezed tangle to the two halves of the strip. -/
theorem isFaceLift_pair (hcol : IsCollaredParam δ nL nR c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) (hc : Continuous φ) (h1 : φ 1 = 1)
    (hm : StrictMono φ) (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2)
    (hTLb : TL.1.1 = stretch φ '' T.1.1) (hTLe : TL.1.2 = T.1.2) {ν : Fin nR → ℤˣ}
    (hν : IsStdRelabel 1 ν T T') :
    StatedTangle.IsFaceLift IsCoproduct.half TL
      ![T', arcs.tangle 1 ν fun k : Fin nR => rightState T k] := by
  have hR : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) →
      (p ∈ T.1.1 ↔ ∃ k : ℕ, k < nR ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4) := by
    rw [hT]
    exact hcol.right
  have hmid : ∀ (l : ℤˣ) (p q : (Icc (0 : ℝ) 1 × ℝ) × ℝ), (p.1.1 : ℝ) = 1 → (q.1.1 : ℝ) = 0 →
      p.1.2 = q.1.2 → p.2 = q.2 →
      (p ∈ T'.1.2 l ↔ q ∈ (arcs.tangle 1 ν fun k : Fin nR => rightState T k).1.2 l) := by
    intro l p q hp hq hy hh
    rw [relabel_iff_right hcol hT hν l hp, mem_arcs_ends, hy, hh]
    refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro hj
      exact Or.inl ⟨hj, hq⟩
    · rintro (⟨hj, -⟩ | ⟨-, h1'⟩)
      · exact hj
      · rw [hq] at h1'
        exact absurd h1' zero_ne_one
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
  · show T'.1.1 = Prod.map (IsCoproduct.half 0) id ⁻¹' TL.1.1
    rw [hTLb, preimage_half_zero_image_stretch hcol.pos hcol.lt hc h1 hm haff hR]
    exact hν.1
  · show (arcs.tangle 1 ν fun k : Fin nR => rightState T k).1.1 =
      Prod.map (IsCoproduct.half 1) id ⁻¹' TL.1.1
    rw [hTLb, preimage_half_one_image_stretch hcol.pos hcol.lt hc h1 hm haff hR]
    ext q
    exact mem_arcs_bands _ _ q
  · intro l p hp
    have hx : (p.1.1 : ℝ) = 0 := half_zero_mem_boundary_iff.1 hp
    show p ∈ T'.1.2 l ↔ (IsCoproduct.half 0 p.1, p.2) ∈ TL.1.2 l
    rw [half_zero_eq_self hx, hTLe]
    exact relabel_iff_left hν l hx
  · intro l p hp
    have hx : (p.1.1 : ℝ) = 1 := half_one_mem_boundary_iff.1 hp
    show p ∈ (arcs.tangle 1 ν fun k : Fin nR => rightState T k).1.2 l ↔
      (IsCoproduct.half 1 p.1, p.2) ∈ TL.1.2 l
    rw [half_one_eq_self hx, hTLe, mem_arcs_ends]
    have hp' : ((p.1, p.2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) = p := rfl
    rw [hp', hcol.mem_ends_right_iff (congrArg Prod.fst hT) l hx, mem_bands_right hcol hT hx]
    constructor
    · rintro ⟨j, hy, hh, ⟨-, h0⟩ | ⟨hj, -⟩⟩
      · rw [hx] at h0
        exact absurd h0 one_ne_zero
      · exact ⟨⟨j, j.2, hy, hh⟩, j, hy, hj⟩
    · rintro ⟨⟨k', -, hy', hh⟩, k, hy, hk⟩
      have hkk : k' = (k : ℕ) := Nat.cast_injective (R := ℝ) (hy'.symm.trans hy)
      rw [hkk] at hh
      exact ⟨k, hy, hh, Or.inr ⟨hk, hx⟩⟩
  · intro l p q hpq hh
    rw [show p = q from Prod.ext (half_injective 0 hpq) hh]
  · intro l p q hpq hh
    obtain ⟨hp, hq, hy⟩ := half_zero_eq_half_one_imp hpq
    exact hmid l p q hp hq hy hh
  · intro l p q hpq hh
    obtain ⟨hq, hp, hy⟩ := half_zero_eq_half_one_imp hpq.symm
    exact (hmid l q p hq hp hy hh.symm).symm
  · intro l p q hpq hh
    rw [show p = q from Prod.ext (half_injective 1 hpq) hh]

/-- **The lifts of the squeezed tangle, second half.**  Every lift of the squeezed tangle to the
two halves of the strip consists of the collared tangle with some states `ν` on its right
ends and of the parallel arcs with the states `ν` on the left and the states of the tangle on
the right. -/
theorem exists_eq_of_isFaceLift (hcol : IsCollaredParam δ nL nR c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) (hc : Continuous φ) (h1 : φ 1 = 1)
    (hm : StrictMono φ) (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2)
    (hTLb : TL.1.1 = stretch φ '' T.1.1) (hTLe : TL.1.2 = T.1.2)
    (Tν : (Fin nR → ℤˣ) → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hTν : ∀ ν, IsStdRelabel 1 ν T (Tν ν))
    {T₀ : Fin 2 → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hlift : StatedTangle.IsFaceLift IsCoproduct.half TL T₀) :
    ∃ ν : Fin nR → ℤˣ, T₀ = ![Tν ν, arcs.tangle 1 ν fun k : Fin nR => rightState T k] := by
  obtain ⟨hb, hX, hg⟩ := hlift
  have hR : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) →
      (p ∈ T.1.1 ↔ ∃ k : ℕ, k < nR ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4) := by
    rw [hT]
    exact hcol.right
  have hB0 : (T₀ 0).1.1 = T.1.1 := by
    rw [hb 0, hTLb, preimage_half_zero_image_stretch hcol.pos hcol.lt hc h1 hm haff hR]
  -- the bands of the right half are those of parallel arcs
  have hB1 : (T₀ 1).1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
      (band (fun j : Fin nR => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ))
        fun j => ((j : ℕ) : ℝ)) := by
    rw [hb 1, hTLb, preimage_half_one_image_stretch hcol.pos hcol.lt hc h1 hm haff hR]
    ext q
    exact (mem_arcs_bands (fun _ => 1) (fun _ => 1) q).symm
  obtain ⟨σ₁, hσ₁⟩ := (T₀ 1).exists_labels_of_bands_eq
    (isTangleParam_band (fun _ _ hij => one_le_abs_units_mul_sub 1 hij)
      (fun _ _ hij => one_le_abs_sub hij) _) hB1
  -- the states on the right boundary line are those of the tangle
  have hρ : ∀ j : Fin nR, σ₁ j true = rightState T j := by
    intro j
    have hx : (((rightPoint j j).1.1 : Icc (0 : ℝ) 1) : ℝ) = 1 := rightPoint_fst_coe _ _
    have hmem : rightPoint j j ∈ (T₀ 1).1.2 (σ₁ j true) := by
      rw [hσ₁]
      exact (mem_bandEnds_band _ _ σ₁ _ _).2
        ⟨j, rfl, Or.inr ⟨rfl, hx, by simp [rightPoint]⟩⟩
    have h2 := (hX 1 (σ₁ j true) (rightPoint j j) (half_one_mem_boundary_iff.2 hx)).1 hmem
    rw [half_one_eq_self hx, hTLe] at h2
    obtain ⟨-, k, hk, hk'⟩ := (hcol.mem_ends_right_iff (congrArg Prod.fst hT) (σ₁ j true) hx).1 h2
    have hjk : j = k := Fin.ext (Nat.cast_injective (R := ℝ) hk)
    subst hjk
    exact hk'.symm
  refine ⟨fun j => σ₁ j false, ?_⟩
  -- the left half is the tangle with the new states on its right ends
  have hrel : IsStdRelabel 1 (fun j => σ₁ j false) T (T₀ 0) := by
    refine ⟨hB0, fun l p => ⟨fun hp => ?_, ?_⟩⟩
    · obtain ⟨hpB, hpbd⟩ := (T₀ 0).ends_subset_inter_boundary l hp
      rw [hB0] at hpB
      rcases (mem_boundary_strip_iff p.1).1 (TangleStack.mem_boundary_prod_real_iff.1 hpbd)
        with hx | hx
      · have h2 := (hX 0 l p (half_zero_mem_boundary_iff.2 hx)).1 hp
        rw [half_zero_eq_self hx, hTLe] at h2
        exact ⟨hpB, Or.inl ⟨by rw [hx, sub_self], h2⟩⟩
      · have h2 := (hg 0 1 l p ((⟨0, left_mem_Icc.2 zero_le_one⟩, p.1.2), p.2)
          (half_zero_eq_half_one hx rfl rfl) rfl).1 hp
        rw [hσ₁] at h2
        obtain ⟨j, hy, ⟨hj, -, -⟩ | ⟨-, h3, -⟩⟩ := (mem_bandEnds_band _ _ σ₁ _ _).1 h2
        · exact ⟨hpB, Or.inr ⟨hx, j, hy, hj⟩⟩
        · exact absurd h3 zero_ne_one
    · rintro ⟨hpB, ⟨hx, hl⟩ | ⟨hx, k, hy, hk⟩⟩
      · rw [sub_self] at hx
        refine (hX 0 l p (half_zero_mem_boundary_iff.2 hx)).2 ?_
        rw [half_zero_eq_self hx, hTLe]
        exact hl
      · refine (hg 0 1 l p ((⟨0, left_mem_Icc.2 zero_le_one⟩, p.1.2), p.2)
          (half_zero_eq_half_one hx rfl rfl) rfl).2 ?_
        rw [hσ₁]
        obtain ⟨k', -, hy', hh⟩ := (mem_bands_right hcol hT hx).1 hpB
        have hkk : k' = (k : ℕ) := Nat.cast_injective (R := ℝ) (hy'.symm.trans hy)
        rw [hkk] at hh
        refine (mem_bandEnds_band _ _ σ₁ _ _).2 ⟨k, hy, Or.inl ⟨hk, rfl, ?_⟩⟩
        simpa using hh
  have h0 : T₀ 0 = Tν fun j => σ₁ j false :=
    Subtype.ext (Prod.ext (hrel.1.trans (hTν _).1.symm)
      (funext fun l => Set.ext fun p => (hrel.2 l p).trans ((hTν _).2 l p).symm))
  have h1' : T₀ 1 = arcs.tangle 1 (fun j => σ₁ j false) fun k : Fin nR => rightState T k := by
    refine Subtype.ext (Prod.ext hB1 ?_)
    rw [hσ₁]
    show bandEnds _ σ₁ = bandEnds _ fun j e => bif e then rightState T j else σ₁ j false
    congr 1
    funext j e
    cases e
    · rfl
    · exact hρ j
  funext f
  revert f
  exact Fin.forall_fin_two.2 ⟨h0, h1'⟩

/-- **The sum over the lifts of the squeezed tangle.**  A sum over the lifts of the squeezed
tangle to the two halves of the strip is the sum over the states of the right ends of the
collared tangle. -/
theorem finsum_isFaceLift {A : Type*} [AddCommMonoid A] (hcol : IsCollaredParam δ nL nR c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) (hc : Continuous φ) (h1 : φ 1 = 1)
    (hm : StrictMono φ) (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2)
    (hTLb : TL.1.1 = stretch φ '' T.1.1) (hTLe : TL.1.2 = T.1.2)
    (Tν : (Fin nR → ℤˣ) → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hTν : ∀ ν, IsStdRelabel 1 ν T (Tν ν))
    (F : (Fin 2 → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) → A) :
    ∑ᶠ (T₀ : Fin 2 → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
        (_ : StatedTangle.IsFaceLift IsCoproduct.half TL T₀), F T₀ =
      ∑ ν : Fin nR → ℤˣ, F ![Tν ν, arcs.tangle 1 ν fun k : Fin nR => rightState T k] := by
  classical
  set G : (Fin nR → ℤˣ) →
      Fin 2 → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
    fun ν => ![Tν ν, arcs.tangle 1 ν fun k : Fin nR => rightState T k] with hG
  have hGinj : Function.Injective G := fun ν ν' hνν' =>
    arcs_left_injective (fun k : Fin nR => rightState T k) (congrFun hνν' 1)
  have hset : {T₀ | StatedTangle.IsFaceLift IsCoproduct.half TL T₀} = range G := by
    ext T₀
    constructor
    · intro hlift
      obtain ⟨ν, hν⟩ := exists_eq_of_isFaceLift hcol hT hc h1 hm haff hTLb hTLe Tν hTν hlift
      exact ⟨ν, hν.symm⟩
    · rintro ⟨ν, rfl⟩
      exact isFaceLift_pair hcol hT hc h1 hm haff hTLb hTLe (hTν ν)
  have h2 : ∑ᶠ (T₀) (_ : StatedTangle.IsFaceLift IsCoproduct.half TL T₀), F T₀ =
      ∑ᶠ T₀ ∈ range G, F T₀ := by
    rw [← hset]
    rfl
  rw [h2, finsum_mem_range hGinj, finsum_eq_sum_of_fintype]

end Lifts

end SqueezeLeft

variable {δ : ℝ} {nL nR n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

/-- **The coproduct of a collared stated tangle, squeezed to the left.**  The coproduct of the
class of a collared stated tangle `T` is computed on its image under
`stretch (squeezeLeft δ)`, which is isotopic to `T` and vertically transverse to the middle
line: the left half of the image is `T` itself, with the states `ν` on its right ends, and the
right half consists of the flat bands, the parallel arcs with the states `ν` on the left and
the states of `T` on the right.  So the coproduct is the sum of the tensor products of their
classes over all families `ν` of states of the right ends. -/
theorem IsCollaredParam.coproduct_eq_sum_right (hcol : IsCollaredParam δ nL nR c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (R : Type*) [CommRing R] (r : Rˣ)
    (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
    (hΔ : IsCoproduct R r Δ)
    (Tν : (Fin nR → ℤˣ) → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hTν : ∀ ν, IsStdRelabel 1 ν T (Tν ν)) :
    Δ (StatedSkein.mk orientation R r T) =
      ∑ ν : Fin nR → ℤˣ, PiTensorProduct.tprod R
        ![StatedSkein.mk orientation R r (Tν ν),
          arcs R r ν (fun k : Fin nR => rightState T k)] := by
  obtain ⟨hφ, h0, h1, hd, hm, haff⟩ := squeezeLeft_spec hcol.pos (by linarith [hcol.lt])
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_isInteriorDiffeotopy_stretch hφ h0 h1 hd
  obtain ⟨TL, hiso, hTLb, hTLe⟩ := T.exists_isotopicB_image hΦ
  rw [hΦ1] at hTLb
  have hvert : TL.IsVerticallyTransverse midLine :=
    SqueezeLeft.isVerticallyTransverse_midLine hcol h (hφ.differentiable (by simp)) hd h1 hm
      haff hΦ hΦ1 (by rw [hTLb, hT]) (by rw [hTLe, hT])
  rw [StatedSkein.mk_eq_of_isotopic hiso, hΔ.2 TL (hvert.isJointlyVerticallyTransverse fun e =>
    image_connectedComponentIn_eq_midLine half_fst_snd e.2.1 e.2.2)]
  simp only [IsTriangularDecomposition.lifts, Set.mem_ofPred_eq]
  rw [SqueezeLeft.finsum_isFaceLift hcol hT hφ.continuous h1 hm haff hTLb hTLe Tν hTν
    fun T₀ => PiTensorProduct.tprod R fun f => StatedSkein.mk orientation R r (T₀ f)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  funext f
  revert f
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

end Bigon

end Skein
