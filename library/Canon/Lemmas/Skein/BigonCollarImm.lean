/-
The collar of a family of germs of tangles of the bigon is immersed along its cores.
-/
import Canon.Lemmas.Skein.BigonCollarParam
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Manifold.IccCurve
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The collar of a family of germs is immersed along its cores

The collar `Skein.Bigon.collarArc δ θ a` of an arc `a` of a germ of a tangle of the strip
changes the parameter of the arc, pulls each end out to a wall of the widened strip along a
segment orthogonal to the wall, and squeezes the widened strip back.  This file shows that for
all small widths `δ` the collars of the arcs of a smooth family of germs are immersed along
their cores, at all times of the collar and of the family.

In the coordinates `(x, y, h)` of the space the velocity of the core of the collar near an end
is `κ' ∂ₜa + ϑ |ν'| e`, where `e` is the inward normal of the wall and the numbers `κ' ≥ 0`,
`ϑ |ν'| ≥ 0` are not both zero.  At the end the transversal vector `∂ₛa` is vertical and `∂ₜa`
points into the strip or along the wall, so every vector `λ ∂ₜa + (1 - λ) e` is independent of
`∂ₛa`; by compactness this holds for the parameters up to some `ρ > 0`, at all times of the
family, and a collar of width `δ ≤ ρ` uses only these parameters near its ends.  Away from the
ends the collar is the arc with another parameter, squeezed.

## Main results

* `Skein.Bigon.exists_pos_forall_indep_of_end`: independence near an end, uniformly.
* `Skein.Bigon.exists_pos_forall_injective_fderivWithin_collar`: the collar of a smooth family
  of arcs of the slab `0 ≤ x ≤ 1` of the space is immersed along its cores, in coordinates.
* `Skein.Bigon.exists_pos_forall_injective_mfderivWithin_collar`: the collar of a family of
  germs of tangles of the strip is immersed along the cores of its arcs.
-/

open scoped Manifold ContDiff
open Set Real Skein.KRel

noncomputable section

namespace Skein.Bigon

/-! ### Independent vectors and a tube lemma -/

/-- Two vectors of the space with a non-zero minor in the third column are linearly
independent. -/
private theorem eq_zero_of_minor_ne {v w : (ℝ × ℝ) × ℝ}
    (h : v.1.1 * w.2 - v.2 * w.1.1 ≠ 0 ∨ v.1.2 * w.2 - v.2 * w.1.2 ≠ 0) {a b : ℝ}
    (hab : a • v + b • w = 0) : a = 0 ∧ b = 0 := by
  have h1 : a * v.1.1 + b * w.1.1 = 0 := by
    simpa using congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hab
  have h2 : a * v.1.2 + b * w.1.2 = 0 := by
    simpa using congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) hab
  have h3 : a * v.2 + b * w.2 = 0 := by
    simpa using congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) hab
  have ha : a = 0 := by
    rcases h with h | h
    · have : a * (v.1.1 * w.2 - v.2 * w.1.1) = 0 := by linear_combination w.2 * h1 - w.1.1 * h3
      exact (mul_eq_zero.1 this).resolve_right h
    · have : a * (v.1.2 * w.2 - v.2 * w.1.2) = 0 := by linear_combination w.2 * h2 - w.1.2 * h3
      exact (mul_eq_zero.1 this).resolve_right h
  refine ⟨ha, ?_⟩
  subst ha
  simp only [zero_mul, zero_add, mul_eq_zero] at h1 h2 h3
  by_contra hb
  have e1 := h1.resolve_left hb
  have e2 := h2.resolve_left hb
  have e3 := h3.resolve_left hb
  rw [e1, e2, e3] at h
  simp at h

/-- A continuous function on the cube which does not vanish on the face `t = 0` does not vanish
on a slab `0 ≤ t ≤ ρ`. -/
private theorem exists_pos_forall_ne_zero {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, g (u, 0, l) ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) ρ, ∀ l ∈ Icc (0 : ℝ) 1,
      g (u, t, l) ≠ 0 := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hB : IsCompact ((Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∩ g ⁻¹' {0}) :=
    hK.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left
  rcases ((Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∩ g ⁻¹' {0}).eq_empty_or_nonempty
    with hne | hne
  · refine ⟨1, one_pos, le_rfl, fun u hu t ht l hl h => ?_⟩
    have : (u, t, l) ∈ (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∩ g ⁻¹' {0} :=
      ⟨⟨hu, ht, hl⟩, h⟩
    rw [hne] at this
    exact this
  · obtain ⟨k, hk, hmin⟩ := hB.exists_isMinOn hne
      (f := fun q : ℝ × ℝ × ℝ => q.2.1) (by fun_prop)
    have hk0 : 0 < k.2.1 := by
      rcases hk.1.2.1.1.lt_or_eq with h | h
      · exact h
      · exfalso
        refine h0 k.1 hk.1.1 k.2.2 hk.1.2.2 ?_
        have : k = (k.1, 0, k.2.2) := by rw [h]
        rw [← this]
        exact hk.2
    refine ⟨min (k.2.1 / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _,
      fun u hu t ht l hl h => ?_⟩
    have h1 : t ≤ k.2.1 / 2 := ht.2.trans (min_le_left _ _)
    have h2 : t ≤ 1 := ht.2.trans (min_le_right _ _)
    have h3 : k.2.1 ≤ t := hmin (a := (u, t, l)) ⟨⟨hu, ⟨ht.1, h2⟩, hl⟩, h⟩
    linarith

/-- **Independence near an end.**  Let `P`, `Q` be continuous families of vectors of the space
on the square and `e` a continuous function without zero such that, on the side `t = 0`, the
vector `Q` is vertical and not zero, the horizontal part of `P` is not zero and the first
component of `P` has the sign of `e` or is zero.  Then, up to some `ρ > 0`, every combination
`α P + β (e, 0, 0)` with `α, β ≥ 0` not both zero is independent of `Q`. -/
theorem exists_pos_forall_indep_of_end {P Q : ℝ × ℝ → (ℝ × ℝ) × ℝ} {e : ℝ → ℝ}
    (hP : ContinuousOn P (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hQ : ContinuousOn Q (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (he : ContinuousOn e (Icc (0 : ℝ) 1))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, (Q (u, 0)).1.1 = 0 ∧ (Q (u, 0)).1.2 = 0 ∧ (Q (u, 0)).2 ≠ 0 ∧
      e u ≠ 0 ∧ 0 ≤ e u * (P (u, 0)).1.1 ∧ ((P (u, 0)).1.1 ≠ 0 ∨ (P (u, 0)).1.2 ≠ 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) ρ, ∀ α β : ℝ, 0 ≤ α →
      0 ≤ β → 0 < α + β → ∀ a b : ℝ,
        a • (α • P (u, t) + β • (((e u, 0), 0) : (ℝ × ℝ) × ℝ)) + b • Q (u, t) = 0 →
          a = 0 ∧ b = 0 := by
  have hP' : ContinuousOn (fun k : ℝ × ℝ × ℝ => P (k.1, k.2.1))
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    hP.comp (by fun_prop) fun k hk => ⟨hk.1, hk.2.1⟩
  have hQ' : ContinuousOn (fun k : ℝ × ℝ × ℝ => Q (k.1, k.2.1))
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    hQ.comp (by fun_prop) fun k hk => ⟨hk.1, hk.2.1⟩
  have he' : ContinuousOn (fun k : ℝ × ℝ × ℝ => e k.1)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    he.comp (by fun_prop) fun k hk => hk.1
  have hg : ContinuousOn (fun k : ℝ × ℝ × ℝ =>
      ((k.2.2 * (P (k.1, k.2.1)).1.1 + (1 - k.2.2) * e k.1) * (Q (k.1, k.2.1)).2 -
        k.2.2 * (P (k.1, k.2.1)).2 * (Q (k.1, k.2.1)).1.1) ^ 2 +
      (k.2.2 * (P (k.1, k.2.1)).1.2 * (Q (k.1, k.2.1)).2 -
        k.2.2 * (P (k.1, k.2.1)).2 * (Q (k.1, k.2.1)).1.2) ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    have hl : ContinuousOn (fun k : ℝ × ℝ × ℝ => k.2.2)
        (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by fun_prop
    exact (((((hl.mul hP'.fst.fst).add ((continuousOn_const.sub hl).mul he')).mul hQ'.snd).sub
      ((hl.mul hP'.snd).mul hQ'.fst.fst)).pow 2).add
        ((((hl.mul hP'.fst.snd).mul hQ'.snd).sub ((hl.mul hP'.snd).mul hQ'.fst.snd)).pow 2)
  obtain ⟨ρ, hρ, hρ1, hne⟩ := exists_pos_forall_ne_zero hg fun u hu l hl h => by
    obtain ⟨q1, q2, q3, e0, hs, hp⟩ := h0 u hu
    simp only [q1, q2, mul_zero, sub_zero] at h
    have h1 : (l * (P (u, 0)).1.1 + (1 - l) * e u) * (Q (u, 0)).2 = 0 := by
      nlinarith [sq_nonneg ((l * (P (u, 0)).1.1 + (1 - l) * e u) * (Q (u, 0)).2),
        sq_nonneg (l * (P (u, 0)).1.2 * (Q (u, 0)).2)]
    have h2 : l * (P (u, 0)).1.2 * (Q (u, 0)).2 = 0 := by
      nlinarith [sq_nonneg ((l * (P (u, 0)).1.1 + (1 - l) * e u) * (Q (u, 0)).2),
        sq_nonneg (l * (P (u, 0)).1.2 * (Q (u, 0)).2)]
    have h3 : l * (P (u, 0)).1.1 + (1 - l) * e u = 0 := (mul_eq_zero.1 h1).resolve_right q3
    have h4 : l * (P (u, 0)).1.2 = 0 := (mul_eq_zero.1 h2).resolve_right q3
    have h5 : l * (e u * (P (u, 0)).1.1) + (1 - l) * (e u * e u) = 0 := by
      linear_combination e u * h3
    have h6 : 0 < e u * e u := mul_self_pos.2 e0
    have h7 : 0 ≤ l * (e u * (P (u, 0)).1.1) := mul_nonneg hl.1 hs
    have h8 : 0 ≤ (1 - l) * (e u * e u) := mul_nonneg (sub_nonneg.2 hl.2) h6.le
    have h9 : (1 - l) * (e u * e u) = 0 := by linarith
    have hl1 : l = 1 := by
      have := (mul_eq_zero.1 h9).resolve_right h6.ne'
      linarith
    rw [hl1] at h3 h4
    rcases hp with hp | hp
    · exact hp (by linarith)
    · exact hp (by linarith)
  refine ⟨ρ, hρ, hρ1, fun u hu t ht α β hα hβ hαβ a b hab => ?_⟩
  have hl : α / (α + β) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hα hαβ.le, (div_le_one hαβ).2 (by linarith)⟩
  have hl' : 1 - α / (α + β) = β / (α + β) := by field_simp; ring
  have hn := hne u hu t ht _ hl
  refine eq_zero_of_minor_ne ?_ hab
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    add_zero] at c1 c2
  refine hn ?_
  rw [hl']
  have e1 : (α / (α + β) * (P (u, t)).1.1 + β / (α + β) * e u) * (Q (u, t)).2 -
      α / (α + β) * (P (u, t)).2 * (Q (u, t)).1.1 = 0 := by
    field_simp
    linear_combination c1
  have e2 : α / (α + β) * (P (u, t)).1.2 * (Q (u, t)).2 -
      α / (α + β) * (P (u, t)).2 * (Q (u, t)).1.2 = 0 := by
    field_simp
    linear_combination c2
  rw [e1, e2]
  norm_num

/-! ### Derivatives of a family of maps of the strip within the strip -/

/-- A linear map on the product of the line with the plane, on the vectors without first
component. -/
private theorem map_zero_pair {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ℝ × ℝ × ℝ →L[ℝ] G) (a b : ℝ) : L (0, a, b) = a • L (0, 1, 0) + b • L (0, 0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp

/-- A linear map on the plane is given by its values on the two vectors of the basis. -/
private theorem map_pair {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ℝ × ℝ →L[ℝ] G) (a b : ℝ) : L (a, b) = a • L (1, 0) + b • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp

/-- The product of the line of times with the strip over `[0, 1]` is convex. -/
private theorem convex_timeStrip :
    Convex ℝ ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  convex_univ.prod ((convex_Icc 0 1).prod convex_univ)

/-- The strip over `[0, 1]` has unique differentials. -/
private theorem uniqueDiffOn_strip : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- The product of the line of times with the strip over `[0, 1]` has unique differentials. -/
private theorem uniqueDiffOn_timeStrip :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  uniqueDiffOn_univ.prod uniqueDiffOn_strip

/-- **Chain rule for a member of a family with another parameter.**  If `F` has the derivative
`F'` within the product of the line of times with the strip, then the member at the time `u`,
its first variable changed by a function `τ` which maps `[0, 1]` to itself, has a derivative
within the strip, whose values on the two vectors of the basis are `τ'` times the partial
derivative along the strip and the partial derivative across it. -/
private theorem exists_hasFDerivWithinAt_slice {F : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {F' : ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ} {u : ℝ} {τ : ℝ → ℝ} {τ' t s : ℝ}
    (hF : HasFDerivWithinAt F F' (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (u, τ t, s))
    (hτ : HasDerivAt τ τ' t) (hmaps : MapsTo τ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) :
    ∃ L : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ,
      HasFDerivWithinAt (fun p : ℝ × ℝ => F (u, τ p.1, p.2)) L (Icc (0 : ℝ) 1 ×ˢ univ) (t, s) ∧
        ∀ a b : ℝ, L (a, b) = (τ' * a) • F' (0, 1, 0) + b • F' (0, 0, 1) := by
  have hφ : HasFDerivAt (fun p : ℝ × ℝ => (u, τ p.1, p.2))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
        (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) τ').comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) (t, s) :=
    (hasFDerivAt_const u (t, s)).prodMk
      ((hτ.hasFDerivAt.comp (t, s) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have hmaps' : MapsTo (fun p : ℝ × ℝ => (u, τ p.1, p.2)) (Icc (0 : ℝ) 1 ×ˢ univ)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := fun p hp => ⟨mem_univ _, hmaps hp.1, mem_univ _⟩
  refine ⟨F'.comp _, hF.comp (t, s) hφ.hasFDerivWithinAt hmaps', fun a b => ?_⟩
  rw [← map_zero_pair]
  simp [mul_comm]

/-- **The derivative of a sheared and squeezed map of the strip.**  A map `Φ` of the strip into
the space whose first coordinate is changed by a function `w` of the first variable and then by
an affine map is immersed at a point within `S` as soon as the vector `∂ₜΦ - w' (1, 0, 0)` and
the vector `∂ₛΦ` are independent. -/
private theorem injective_fderivWithin_shear {Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {L : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ} {w : ℝ → ℝ} {w' c k : ℝ} {p : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffWithinAt ℝ S p) (hΦ : HasFDerivWithinAt Φ L S p) (hw : HasDerivAt w w' p.1)
    (hk : k ≠ 0)
    (hind : ∀ a b : ℝ, a • (L (1, 0) - w' • (((1, 0), 0) : (ℝ × ℝ) × ℝ)) + b • L (0, 1) = 0 →
      a = 0 ∧ b = 0) :
    Function.Injective (fderivWithin ℝ
      (fun q : ℝ × ℝ => ((((Φ q).1.1 - w q.1 + c) / k, (Φ q).1.2), (Φ q).2)) S p) := by
  have hw' : HasFDerivWithinAt (fun q : ℝ × ℝ => w q.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w').comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      S p := (hw.hasFDerivAt.comp p hasFDerivAt_fst).hasFDerivWithinAt
  have hx := (((hΦ.fst.fst).sub hw').add_const c).const_smul k⁻¹
  have h : HasFDerivWithinAt
      (fun q : ℝ × ℝ => ((k⁻¹ • ((Φ q).1.1 - w q.1 + c), (Φ q).1.2), (Φ q).2)) _ S p :=
    (hx.prodMk hΦ.fst.snd).prodMk hΦ.snd
  have hfun : (fun q : ℝ × ℝ => ((((Φ q).1.1 - w q.1 + c) / k, (Φ q).1.2), (Φ q).2)) =
      fun q : ℝ × ℝ => ((k⁻¹ • ((Φ q).1.1 - w q.1 + c), (Φ q).1.2), (Φ q).2) := by
    funext q
    rw [smul_eq_mul, div_eq_inv_mul]
  rw [hfun, h.fderivWithin hS]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : k⁻¹ * ((L v).1.1 - v.1 * w') = 0 := by
    simpa using congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hv
  have h2 : (L v).1.2 = 0 := by
    simpa using congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) hv
  have h3 : (L v).2 = 0 := by
    simpa using congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) hv
  have h1' : (L v).1.1 - v.1 * w' = 0 := (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hk)
  have hv' : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := map_pair L v.1 v.2
  obtain ⟨ha, hb⟩ := hind v.1 v.2 (by
    have e : v.1 • (L (1, 0) - w' • (((1, 0), 0) : (ℝ × ℝ) × ℝ)) + v.2 • L (0, 1) =
        L v - (v.1 * w') • (((1, 0), 0) : (ℝ × ℝ) × ℝ) := by
      rw [hv', smul_sub, smul_smul]; abel
    rw [e]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simpa using h1'
    · simpa using h2
    · simpa using h3)
  exact Prod.ext ha hb

/-- **The derivative of a family at an end.**  At an end of an arc which lies on a wall, with a
vertical transversal run through upwards, the partial derivative across the strip is vertical
and not zero, the partial derivative along the strip points into the strip or along the wall,
and its horizontal part is not zero. -/
private theorem end_facts {F : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ} {F' : ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ}
    {u e : ℝ} (he : e = 0 ∨ e = 1)
    (hF : HasFDerivWithinAt F F' (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (u, e, 0))
    (hx : ∀ q, (F q).1.1 ∈ Icc (0 : ℝ) 1)
    (hwall : (F (u, e, 0)).1.1 = 0 ∨ (F (u, e, 0)).1.1 = 1)
    (hvert : ∀ s, (F (u, e, s)).1.2 = (F (u, e, 0)).1.2)
    (hup : 0 < deriv (fun s => (F (u, e, s)).2) 0)
    (himm : ∀ a b : ℝ, a • F' (0, 1, 0) + b • F' (0, 0, 1) = 0 → a = 0 ∧ b = 0) :
    (F' (0, 0, 1)).1.1 = 0 ∧ (F' (0, 0, 1)).1.2 = 0 ∧ (F' (0, 0, 1)).2 ≠ 0 ∧
      0 ≤ (1 - 2 * (F (u, e, 0)).1.1) * ((1 - 2 * e) * (F' (0, 1, 0)).1.1) ∧
      ((F' (0, 1, 0)).1.1 ≠ 0 ∨ (F' (0, 1, 0)).1.2 ≠ 0) := by
  have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have hq : (u, e, (0 : ℝ)) ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    ⟨mem_univ _, he', mem_univ _⟩
  have hX : HasFDerivWithinAt (fun q => (F q).1.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp F'))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (u, e, 0) := hF.fst.fst
  have hy1 : ((0, 1 - 2 * e, 0) : ℝ × ℝ × ℝ) ∈
      posTangentConeAt ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (u, e, 0) :=
    mem_posTangentConeAt_of_segment_subset (convex_timeStrip.segment_subset hq
      ⟨mem_univ _, by rcases he with rfl | rfl <;> norm_num, mem_univ _⟩)
  have hy2 : ((0, 0, 1) : ℝ × ℝ × ℝ) ∈
      posTangentConeAt ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (u, e, 0) :=
    mem_posTangentConeAt_of_segment_subset (convex_timeStrip.segment_subset hq
      ⟨mem_univ _, by simpa using he', mem_univ _⟩)
  have hy3 : (-(0, 0, 1) : ℝ × ℝ × ℝ) ∈
      posTangentConeAt ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (u, e, 0) :=
    mem_posTangentConeAt_of_segment_subset (convex_timeStrip.segment_subset hq
      ⟨mem_univ _, by simpa using he', mem_univ _⟩)
  have hlin : F' (0, 1 - 2 * e, 0) = (1 - 2 * e) • F' (0, 1, 0) := by
    rw [map_zero_pair]; simp
  have hγ : HasDerivAt (fun s : ℝ => F (u, e, s)) (F' (0, 0, 1)) 0 :=
    hF.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) u).prodMk
      ((hasDerivAt_const (0 : ℝ) e).prodMk (hasDerivAt_id' (0 : ℝ))))
      (Filter.Eventually.of_forall fun s => (⟨mem_univ _, he', mem_univ _⟩ :
        (u, e, s) ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
  have hγy : HasDerivAt (fun s : ℝ => (F (u, e, s)).1.2) (F' (0, 0, 1)).1.2 0 :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ
  have hγz : HasDerivAt (fun s : ℝ => (F (u, e, s)).2) (F' (0, 0, 1)).2 0 :=
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ
  have hQy : (F' (0, 0, 1)).1.2 = 0 := by
    have hc : (fun s : ℝ => (F (u, e, s)).1.2) = fun _ => (F (u, e, 0)).1.2 := funext hvert
    rw [hc] at hγy
    exact hγy.unique (hasDerivAt_const _ _)
  have hQz : 0 < (F' (0, 0, 1)).2 := by rwa [hγz.deriv] at hup
  have hQx_sign : (F' (0, 0, 1)).1.1 = 0 ∧
      0 ≤ (1 - 2 * (F (u, e, 0)).1.1) * ((1 - 2 * e) * (F' (0, 1, 0)).1.1) := by
    rcases hwall with h0 | h1
    · have hmin : IsLocalMinOn (fun q => (F q).1.1)
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (u, e, 0) :=
        Filter.Eventually.of_forall fun q => by
          show (F (u, e, 0)).1.1 ≤ (F q).1.1
          rw [h0]; exact (hx q).1
      have n1 := hmin.hasFDerivWithinAt_nonneg hX hy1
      have n2 := hmin.hasFDerivWithinAt_eq_zero hX hy2 hy3
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst'] at n1 n2
      rw [hlin] at n1
      refine ⟨n2, ?_⟩
      rw [h0]
      simpa using n1
    · have hmax : IsLocalMaxOn (fun q => (F q).1.1)
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (u, e, 0) :=
        Filter.Eventually.of_forall fun q => by
          show (F q).1.1 ≤ (F (u, e, 0)).1.1
          rw [h1]; exact (hx q).2
      have n1 := hmax.hasFDerivWithinAt_nonpos hX hy1
      have n2 := hmax.hasFDerivWithinAt_eq_zero hX hy2 hy3
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst'] at n1 n2
      rw [hlin] at n1
      refine ⟨n2, ?_⟩
      rw [h1]
      have n3 : (1 - 2 * e) * (F' (0, 1, 0)).1.1 ≤ 0 := by simpa using n1
      linarith
  refine ⟨hQx_sign.1, hQy, hQz.ne', hQx_sign.2, ?_⟩
  by_contra hcon
  push Not at hcon
  have h := himm (F' (0, 0, 1)).2 (-(F' (0, 1, 0)).2) (by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [hcon.1, hQx_sign.1]
    · simp [hcon.2, hQy]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]; ring)
  exact hQz.ne' h.1

/-! ### The collar in coordinates -/

/-- **The collar of a family of arcs of the space is immersed along its cores.**  Let `F` be a
smooth family of maps of the strip over `[0, 1]` into the slab `0 ≤ x ≤ 1` of the space, with
the time as first variable, which are immersed along the cores, whose ends lie on the two walls
and have vertical transversals, run through upwards.  Then for all small widths the collar of
every member, written in the coordinates of the space, is immersed along its core. -/
theorem exists_pos_forall_injective_fderivWithin_collar {F : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (fderivWithin ℝ (fun p : ℝ × ℝ => F (u, p)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)))
    (hx : ∀ q, (F q).1.1 ∈ Icc (0 : ℝ) 1)
    (hwall : ∀ u ∈ Icc (0 : ℝ) 1, ∀ e ∈ ({0, 1} : Set ℝ),
      ((F (u, e, 0)).1.1 = 0 ∨ (F (u, e, 0)).1.1 = 1) ∧
        ∀ s, (F (u, e, s)).1.2 = (F (u, e, 0)).1.2)
    (hup : ∀ u ∈ Icc (0 : ℝ) 1, ∀ e ∈ ({0, 1} : Set ℝ),
      0 < deriv (fun s => (F (u, e, s)).2) 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fderivWithin ℝ (fun p : ℝ × ℝ =>
        ((squeeze (smoothTransition (2 * θ - 1))
          ((F (u, collarParam δ θ p.1, p.2)).1.1 - smoothTransition (2 * θ - 1) *
            (collarShift p.1 * (1 - 2 * (F (u, 0, 0)).1.1) +
              collarShift (1 - p.1) * (1 - 2 * (F (u, 1, 0)).1.1))),
          (F (u, collarParam δ θ p.1, p.2)).1.2), (F (u, collarParam δ θ p.1, p.2)).2))
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) := by
  have hd : ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), HasFDerivWithinAt F
      (fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) q) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) q :=
    fun q hq => ((hF q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hcont : ContinuousOn (fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    hF.continuousOn_fderivWithin uniqueDiffOn_timeStrip (by simp)
  have hmem : ∀ u t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      (u, t, (0 : ℝ)) ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    fun u t ht => ⟨mem_univ _, ht, mem_univ _⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the two partial derivatives are independent along the cores
  have hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ,
      a • fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (u, t, 0) (0, 1, 0) +
        b • fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (u, t, 0) (0, 0, 1) = 0 →
      a = 0 ∧ b = 0 := by
    intro u hu t ht a b hab
    obtain ⟨L, hL, hLv⟩ := exists_hasFDerivWithinAt_slice (τ := id) (hd (u, t, 0) (hmem u t ht))
      (hasDerivAt_id t) (mapsTo_id _)
    have h1 := himm u hu t ht
    rw [show (fun p : ℝ × ℝ => F (u, p)) = fun p : ℝ × ℝ => F (u, id p.1, p.2) from rfl,
      hL.fderivWithin (uniqueDiffOn_strip (t, 0) ⟨ht, mem_univ _⟩)] at h1
    have h2 : L (a, b) = 0 := by rw [hLv, one_mul]; exact hab
    have h3 := (injective_iff_map_eq_zero L).1 h1 _ h2
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  -- the end `t = 0`
  have hP0 : ContinuousOn (fun z : ℝ × ℝ =>
      fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (z.1, z.2, 0) (0, 1, 0))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hcont.comp (by fun_prop) fun z hz => hmem z.1 z.2 hz.2).clm_apply continuousOn_const
  have hQ0 : ContinuousOn (fun z : ℝ × ℝ =>
      fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (z.1, z.2, 0) (0, 0, 1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hcont.comp (by fun_prop) fun z hz => hmem z.1 z.2 hz.2).clm_apply continuousOn_const
  have he0 : ContinuousOn (fun u : ℝ => 1 - 2 * (F (u, 0, 0)).1.1) (Icc (0 : ℝ) 1) :=
    continuousOn_const.sub (continuousOn_const.mul
      (hF.continuousOn.comp (by fun_prop) fun u _ => hmem u 0 h01).fst.fst)
  obtain ⟨ρ₀, hρ₀, hρ₀1, hend0⟩ := exists_pos_forall_indep_of_end hP0 hQ0 he0 fun u hu => by
    obtain ⟨f1, f2, f3, f4, f5⟩ := end_facts (Or.inl rfl) (hd (u, 0, 0) (hmem u 0 h01)) hx
      (hwall u hu 0 (by simp)).1 (hwall u hu 0 (by simp)).2 (hup u hu 0 (by simp))
      (hind u hu 0 h01)
    refine ⟨f1, f2, f3, ?_, ?_, f5⟩
    · rcases (hwall u hu 0 (by simp)).1 with h | h <;> rw [h] <;> norm_num
    · simpa using f4
  -- the end `t = 1`
  have hP1 : ContinuousOn (fun z : ℝ × ℝ =>
      -fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (z.1, 1 - z.2, 0) (0, 1, 0))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((hcont.comp (by fun_prop) fun z hz => hmem z.1 (1 - z.2)
      ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩).clm_apply continuousOn_const).neg
  have hQ1 : ContinuousOn (fun z : ℝ × ℝ =>
      fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (z.1, 1 - z.2, 0) (0, 0, 1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hcont.comp (by fun_prop) fun z hz => hmem z.1 (1 - z.2)
      ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩).clm_apply continuousOn_const
  have he1 : ContinuousOn (fun u : ℝ => 1 - 2 * (F (u, 1, 0)).1.1) (Icc (0 : ℝ) 1) :=
    continuousOn_const.sub (continuousOn_const.mul
      (hF.continuousOn.comp (by fun_prop) fun u _ => hmem u 1 h11).fst.fst)
  obtain ⟨ρ₁, hρ₁, hρ₁1, hend1⟩ := exists_pos_forall_indep_of_end hP1 hQ1 he1 fun u hu => by
    obtain ⟨f1, f2, f3, f4, f5⟩ := end_facts (Or.inr rfl) (hd (u, 1, 0) (hmem u 1 h11)) hx
      (hwall u hu 1 (by simp)).1 (hwall u hu 1 (by simp)).2 (hup u hu 1 (by simp))
      (hind u hu 1 h11)
    simp only [sub_zero]
    refine ⟨f1, f2, f3, ?_, ?_, ?_⟩
    · rcases (hwall u hu 1 (by simp)).1 with h | h <;> rw [h] <;> norm_num
    · have f4' : 0 ≤ (1 - 2 * (F (u, 1, 0)).1.1) * ((1 - 2 * 1) *
          (fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (u, 1, 0) (0, 1, 0)).1.1) := f4
      simp only [Prod.fst_neg]
      linarith
    · simpa using f5
  refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, (min_le_left _ _).trans hρ₀1, ?_⟩
  intro δ hδ θ hθ u hu t ht
  have hδ0 : δ ≤ ρ₀ := hδ.2.trans (min_le_left _ _)
  have hδ1 : δ ≤ ρ₁ := hδ.2.trans (min_le_right _ _)
  have hδ' : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ0.trans hρ₀1⟩
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ'.1.le, hδ'.2⟩
  have hτmem := collarParam_mem hδI θ ht
  have hϑ0 := smoothTransition.nonneg (2 * θ - 1)
  obtain ⟨L, hL, hLv⟩ := exists_hasFDerivWithinAt_slice (τ := collarParam δ θ) (s := 0)
    (hd (u, collarParam δ θ t, 0) (hmem u _ hτmem))
    (hasDerivAt_collarParam δ θ t).differentiableAt.hasDerivAt
    fun t ht => collarParam_mem hδI θ ht
  have hs1 : HasDerivAt collarShift (deriv collarShift t) t :=
    (hasDerivAt_collarShift t).differentiableAt.hasDerivAt
  have hs2 : HasDerivAt (fun t : ℝ => collarShift (1 - t)) (-deriv collarShift (1 - t)) t :=
    ((hasDerivAt_collarShift (1 - t)).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by ring)
  have hw := ((hs1.mul_const (1 - 2 * (F (u, 0, 0)).1.1)).add
    (hs2.mul_const (1 - 2 * (F (u, 1, 0)).1.1))).const_mul (smoothTransition (2 * θ - 1))
  refine injective_fderivWithin_shear (Φ := fun p : ℝ × ℝ => F (u, collarParam δ θ p.1, p.2))
    (w := fun t : ℝ => smoothTransition (2 * θ - 1) *
      (collarShift t * (1 - 2 * (F (u, 0, 0)).1.1) +
        collarShift (1 - t) * (1 - 2 * (F (u, 1, 0)).1.1)))
    (c := smoothTransition (2 * θ - 1)) (k := 1 + 2 * smoothTransition (2 * θ - 1))
    (uniqueDiffOn_strip (t, 0) ⟨ht, mem_univ _⟩) hL hw (by linarith) ?_
  intro a b hab
  rw [hLv, hLv] at hab
  simp only [mul_one, mul_zero, zero_smul, one_smul, add_zero, zero_add] at hab
  -- the case where the end is not shifted at this parameter
  have hgood : 0 < deriv (collarParam δ θ) t →
      smoothTransition (2 * θ - 1) * (deriv collarShift t * (1 - 2 * (F (u, 0, 0)).1.1) +
        -deriv collarShift (1 - t) * (1 - 2 * (F (u, 1, 0)).1.1)) = 0 → a = 0 ∧ b = 0 := by
    intro hpos hzero
    rw [hzero, zero_smul, sub_zero, smul_smul] at hab
    obtain ⟨h1, h2⟩ := hind u hu _ hτmem _ _ hab
    exact ⟨(mul_eq_zero.1 h1).resolve_right hpos.ne', h2⟩
  rcases le_or_gt θ (1 / 2) with hθ2 | hθ2
  · refine hgood (deriv_collarParam_pos_of_lt hδ' (by linarith) t) ?_
    rw [smoothTransition.zero_of_nonpos (show 2 * θ - 1 ≤ 0 by linarith), zero_mul]
  have hϑpos : 0 < smoothTransition (2 * θ - 1) :=
    smoothTransition.pos_of_pos (by linarith)
  rcases lt_or_ge t (1 / 4) with ht4 | ht4
  · -- near the end `t = 0`
    have hz : deriv collarShift (1 - t) = 0 := deriv_collarShift_of_ge (by linarith)
    have hneg := deriv_collarShift_neg ht4
    have hτ0 : collarParam δ θ t ∈ Icc (0 : ℝ) ρ₀ :=
      ⟨hτmem.1, (collarParam_le_of_le hδI hθ2.le ht.1 ht4.le).trans hδ0⟩
    refine hend0 u hu _ hτ0 (deriv (collarParam δ θ) t)
      (-(smoothTransition (2 * θ - 1) * deriv collarShift t))
      (deriv_collarParam_nonneg hδI θ t) (by nlinarith) ?_ a b ?_
    · have := deriv_collarParam_nonneg hδI θ t
      nlinarith
    · rw [← hab, hz]
      congr 2
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp; ring
      · simp
      · simp
  rcases le_or_gt t (3 / 4) with ht34 | ht34
  · -- away from the ends
    refine hgood (deriv_collarParam_pos_of_mem hδ' θ ⟨by linarith, by linarith⟩) ?_
    rw [deriv_collarShift_of_ge ht4, deriv_collarShift_of_ge (show 1 / 4 ≤ 1 - t by linarith)]
    ring
  · -- near the end `t = 1`
    have hz : deriv collarShift t = 0 := deriv_collarShift_of_ge (by linarith)
    have hneg := deriv_collarShift_neg (show 1 - t < 1 / 4 by linarith)
    have hτ1 : 1 - collarParam δ θ t ∈ Icc (0 : ℝ) ρ₁ :=
      ⟨by linarith [hτmem.2],
        by linarith [le_collarParam_of_ge hδI hθ2.le ht34.le ht.2]⟩
    have h := hend1 u hu _ hτ1 (deriv (collarParam δ θ) t)
      (-(smoothTransition (2 * θ - 1) * deriv collarShift (1 - t)))
      (deriv_collarParam_nonneg hδI θ t) (by nlinarith)
      (by have := deriv_collarParam_nonneg hδI θ t; nlinarith) (-a) b (by
        simp only [sub_sub_cancel]
        rw [← hab, hz]
        congr 1
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp; ring
        · simp
        · simp)
    exact ⟨neg_eq_zero.1 h.1, h.2⟩

/-! ### Maps of the strip into the thickened strip, in coordinates -/

/-- The three coordinates of the thickened strip are smooth. -/
private theorem contMDiff_coords :
    ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
      (fun q : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (((q.1.1 : ℝ), q.1.2), q.2)) :=
  ((contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_fst)).prodMk_space
    (contMDiff_snd.comp contMDiff_fst)).prodMk_space contMDiff_snd

/-- The map of the slab `0 ≤ x ≤ 1` of the space onto the thickened strip is smooth on the
slab. -/
private theorem contMDiffOn_stripPt :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun w : (ℝ × ℝ) × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one w.1.1, w.1.2), w.2))
      {w | w.1.1 ∈ Icc (0 : ℝ) 1} :=
  ((contMDiffOn_projIcc.comp (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn
    fun _ hw => hw).prodMk (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffOn).prodMk
      contDiff_snd.contMDiff.contMDiffOn

/-- A map of the strip into the thickened strip which is immersed at a point within a set is
immersed there in the coordinates of the space. -/
private theorem injective_fderivWithin_coords {a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hS : UniqueDiffWithinAt ℝ S p)
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) a S p)
    (hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) a S p)) :
    Function.Injective
      (fderivWithin ℝ (fun q => ((((a q).1.1 : ℝ), (a q).1.2), (a q).2)) S p) := by
  have hh : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (fun q => ((((a q).1.1 : ℝ), (a q).1.2), (a q).2)) S p :=
    ((contMDiff_coords (a p)).mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt p ha
  have hr : MDifferentiableWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (fun w : (ℝ × ℝ) × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one w.1.1, w.1.2), w.2))
      {w | w.1.1 ∈ Icc (0 : ℝ) 1} ((((a p).1.1 : ℝ), (a p).1.2), (a p).2) :=
    (contMDiffOn_stripPt _ (a p).1.1.2).mdifferentiableWithinAt (by simp)
  have hsub : S ⊆ (fun q => ((((a q).1.1 : ℝ), (a q).1.2), (a q).2)) ⁻¹'
      {w : (ℝ × ℝ) × ℝ | w.1.1 ∈ Icc (0 : ℝ) 1} := fun q _ => (a q).1.1.2
  have hcomp := mfderivWithin_comp p hr hh hsub hS.uniqueMDiffWithinAt
  have hfun : ((fun w : (ℝ × ℝ) × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one w.1.1, w.1.2), w.2)) ∘
      fun q => ((((a q).1.1 : ℝ), (a q).1.2), (a q).2)) = a := by
    funext q
    simp only [Function.comp_apply, projIcc_val]
  rw [hfun] at hcomp
  rw [← mfderivWithin_eq_fderivWithin]
  intro v w hvw
  have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ]
    TangentSpace (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (a p) => L v) hcomp
  have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ]
    TangentSpace (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (a p) => L w) hcomp
  exact hinj (h1.trans ((congrArg _ hvw).trans h2.symm))

/-- A map of the strip into the slab `0 ≤ x ≤ 1` of the space which is immersed at a point
within a set gives a map into the thickened strip which is immersed there. -/
private theorem injective_mfderivWithin_stripPt {g : ℝ × ℝ → (ℝ × ℝ) × ℝ} {S : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hS : UniqueDiffWithinAt ℝ S p) (hp : p ∈ S)
    (hg : MapsTo g S {w | w.1.1 ∈ Icc (0 : ℝ) 1})
    (hinj : Function.Injective (fderivWithin ℝ g S p)) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (fun q => ((projIcc (0 : ℝ) 1 zero_le_one (g q).1.1, (g q).1.2), (g q).2)) S p) := by
  have hdiff : DifferentiableWithinAt ℝ g S p := by
    by_contra hnd
    rw [fderivWithin_zero_of_not_differentiableWithinAt hnd] at hinj
    have h := hinj (a₁ := ((1 : ℝ), (0 : ℝ))) (a₂ := 0) (by simp)
    simp at h
  have hG : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      ((fun w : (ℝ × ℝ) × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one w.1.1, w.1.2), w.2)) ∘ g) S p :=
    ((contMDiffOn_stripPt (g p) (hg hp)).mdifferentiableWithinAt (by simp)).comp p
      hdiff.mdifferentiableWithinAt hg
  have hcomp := mfderiv_comp_mfderivWithin p
    ((contMDiff_coords _).mdifferentiableAt (by simp)) hG hS.uniqueMDiffWithinAt
  have heq : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      ((fun q : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (((q.1.1 : ℝ), q.1.2), q.2)) ∘
        ((fun w : (ℝ × ℝ) × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one w.1.1, w.1.2), w.2)) ∘ g))
      S p = fderivWithin ℝ g S p := by
    rw [← mfderivWithin_eq_fderivWithin]
    refine mfderivWithin_congr_of_mem (fun q hq => ?_) hp
    simp only [Function.comp_apply, projIcc_of_mem zero_le_one (hg hq)]
  have hcomp' := heq.symm.trans hcomp
  intro v w hvw
  have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ => L v) hcomp'
  have h2 := congrArg (fun L : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ => L w) hcomp'
  exact hinj (h1.trans ((congrArg _ hvw).trans h2.symm))

/-! ### The collar of a family of germs -/

variable {n m : ℕ}

/-- **The collar is immersed.**  For small widths the collar of a family of germs of tangles of
the strip is immersed along the cores of the arcs, at all times of the family and of the
collar. -/
theorem exists_pos_forall_injective_mfderivWithin_collar
    {C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (collarArc δ θ (A u j))
          (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) := by
  have hwall : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ e ∈ ({0, 1} : Set ℝ),
      (((A u j (e, 0)).1.1 : ℝ) = 0 ∨ ((A u j (e, 0)).1.1 : ℝ) = 1) ∧
        ∀ s, (A u j (e, s)).1.2 = (A u j (e, 0)).1.2 := fun u hu j e he =>
    ⟨(mem_boundary_strip_iff _).1 ((h.isTangleGerm hu).end_vertical j e he 0).2,
      fun s => congrArg Prod.snd ((h.isTangleGerm hu).end_vertical j e he s).1⟩
  have key : ∀ j, ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
          (collarArc δ θ (A u j)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) := by
    intro j
    have hF : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
        ((((A q.1 j q.2).1.1 : ℝ), (A q.1 j q.2).1.2), (A q.1 j q.2).2))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      contMDiffOn_iff_contDiffOn.1 (contMDiff_coords.comp_contMDiffOn (h.contMDiffOn j))
    obtain ⟨δ₀, hδ₀, hδ₀1, hcol⟩ := exists_pos_forall_injective_fderivWithin_collar hF
      (fun u hu t ht => injective_fderivWithin_coords
        (uniqueDiffOn_strip (t, 0) ⟨ht, mem_univ _⟩)
        (((h.isTangleGerm hu).contMDiffOn j (t, 0) ⟨ht, mem_univ _⟩).mdifferentiableWithinAt
          (by simp))
        ((h.isTangleGerm hu).injective_mfderivWithin j t ht))
      (fun q => (A q.1 j q.2).1.1.2) (fun u hu e he => hwall u hu j e he)
      (fun u hu e he => (h.isTangleGerm hu).end_upward j e he)
    refine ⟨δ₀, hδ₀, hδ₀1, fun δ hδ θ hθ u hu t ht => ?_⟩
    refine injective_mfderivWithin_stripPt (uniqueDiffOn_strip (t, 0) ⟨ht, mem_univ _⟩)
      ⟨ht, mem_univ _⟩ (fun p hp => ?_) (hcol δ hδ θ hθ u hu t ht)
    exact squeeze_sub_mem_Icc (smoothTransition.nonneg _) (A u j _).1.1.2
      (hwall u hu j 0 (by simp)).1 (hwall u hu j 1 (by simp)).1 hp.1
  choose d hd using key
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · exact ⟨1, one_pos, le_rfl, fun δ hδ θ hθ u hu j => hm.elim j⟩
  · obtain ⟨j₀, hj₀⟩ := Finite.exists_min d
    exact ⟨d j₀, (hd j₀).1, (hd j₀).2.1, fun δ hδ θ hθ u hu j t ht =>
      (hd j).2.2 δ ⟨hδ.1, hδ.2.trans (hj₀ j)⟩ θ hθ u hu t ht⟩

end Skein.Bigon
