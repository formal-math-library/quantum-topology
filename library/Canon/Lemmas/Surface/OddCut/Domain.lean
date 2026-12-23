/-
The non-negative part of a function on a sublevel set of a proper function, as a bordism.
-/
import Canon.Lemmas.Skein.FiniteGeneration.SublevelBordism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutting a sublevel set by the zero set of a function

Let `M` be a σ-compact Hausdorff oriented surface without boundary, `F` a smooth real function
on `M` with compact sublevel sets and `c` a regular value of `F`.  Let `φ` be a second smooth
function which takes only the values `1` and `-1` on a two-sided neighbourhood
`|F - c| ≤ η` of the level `F = c`, and whose zeros in the sublevel set `F ≤ c` are regular.
Then the part `P = {φ ≥ 0, F ≤ c}` of the sublevel set is a compact domain with smooth boundary:
it is the image of a bordism from the empty manifold, and its boundary circles are the zero
circles of `φ` in `F ≤ c` and the level circles `F = c` on which `φ = 1`.

The domain is the sublevel set `ψ ≤ 0` of the function `ψ = -χ(F) φ + Φ(F)`, where `Φ` vanishes
below `c - η` and is `1 + (t - c) / η` from `c - η / 2` on, and `χ` is `1` below `c + η / 2`
and `0` above `c + η`.  This function has compact sublevel sets and `0` is a regular value of
it: it is `-φ` where `F < c - η` and `(F - c) / η` near the points with `F = c`, `φ = 1`.

When `φ` is odd and `F` is even under an involution `τ` of `M`, the domain `P` and its image
`τ P` cover the sublevel set `F ≤ c` and meet exactly in the zero circles of `φ`.

## Main results

* `Surface.LevelCollar.exists_bordism_preimage_Iic_collar`: the bordism of a sublevel set below
  a bicollared level, with its interior and its collar.
* `Surface.exists_bordism_oddCut`: the domain `{φ ≥ 0, F ≤ c}` is a bordism.
* `Surface.oddCut_union_image`, `Surface.oddCut_inter_image`: the domain and its image under
  the involution.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M]

omit [SigmaCompactSpace M] in
/-- **A sublevel set below a bicollared level is a bordism, with its collar.**  For a continuous
function `f` with a bicollar `β` of the level `f = c`, a compact sublevel set `f ≤ c` is the
image of a bordism `W` from the empty manifold to the level under a smooth injective map `j`.
The map is an orientation-preserving local diffeomorphism at the interior points of `W`, which
it carries onto the open sublevel set `f < c`, and near the boundary the collar of `W` is the
bicollar: `j (W.outCollar (t, y)) = β (-t, y)` for small `t`. -/
theorem LevelCollar.exists_bordism_preimage_Iic_collar {o : Manifold.Orientation (𝓡∂ 2) M}
    {f : M → ℝ} {c : ℝ} (D : LevelCollar o f c) (hf : Continuous f)
    (hc : IsCompact (f ⁻¹' Iic c)) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) D.L) (j : W.carrier → M),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧ Function.Injective j ∧ range j = f ⁻¹' Iic c ∧
      (∀ w ∈ (𝓡∂ 2).interior W.carrier,
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j w ∧ W.orientation.PreservesAt o j w) ∧
      j '' (𝓡∂ 2).interior W.carrier = f ⁻¹' Iio c ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × D.L.carrier, p.1.1 0 < ε →
        j (W.outCollar p) = D.β (-(p.1.1 0), p.2) := by
  let β₁ : ℝ × (BordismB.ClosedOrientedManifold.empty 1).carrier → M := fun q => isEmptyElim q.2
  have hP₂ : ∀ p : ℝ × D.L.carrier, |p.1| < D.δ →
      (D.β (-p.1, p.2) ∈ f ⁻¹' Iic c ↔ 0 ≤ p.1) := by
    rintro ⟨s, y⟩ hs
    have hs' : |-s| < D.δ := by rwa [abs_neg]
    have h1 : f (D.β (-s, y)) = c + -s := D.f_β (-s, y) hs'
    show f (D.β (-s, y)) ≤ c ↔ 0 ≤ s
    rw [h1]
    constructor <;> intro h <;> linarith
  have hfr : frontier (f ⁻¹' Iic c) ⊆ β₁ '' {p | p.1 = 0} ∪
      (fun q : ℝ × D.L.carrier => D.β (-q.1, q.2)) '' {p | p.1 = 0} := by
    intro x hx
    have hxc : f x = c := by
      have h1 : x ∈ f ⁻¹' frontier (Iic c) := hf.frontier_preimage_subset _ hx
      rwa [frontier_Iic, mem_preimage, mem_singleton_iff] at h1
    obtain ⟨⟨s, y⟩, hs, rfl⟩ := D.eq_iff_mem_image.1 hxc
    obtain rfl : s = 0 := hs
    refine Or.inr ⟨(0, y), rfl, ?_⟩
    show D.β (-0, y) = D.β (0, y)
    rw [neg_zero]
  obtain ⟨W, j, h1, h2, h3, h4, h5, ε, hε, -, h6⟩ := BordismB.exists_of_bicollars o
    (BordismB.ClosedOrientedManifold.empty 1) D.L β₁
    (fun q : ℝ × D.L.carrier => D.β (-q.1, q.2)) (f ⁻¹' Iic c) D.δ_pos hc
    (fun x _ => BoundarylessManifold.isInteriorPoint' x) (fun p => isEmptyElim p.2)
    (fun p hp => D.isLocalDiffeomorphAt_comp_neg (N := D.L) (ψ := id)
      (Diffeomorph.refl (𝓡 1) D.L.carrier ∞).isLocalDiffeomorph p hp)
    (fun p => isEmptyElim p.2) (D.injOn_comp_neg Function.injective_id)
    (Set.disjoint_left.2 fun x hx => isEmptyElim (Classical.choose hx).2)
    (fun p => isEmptyElim p.2) D.preservesAt_β_neg (fun p => isEmptyElim p.2) hP₂ hfr
  refine ⟨W, j, h1, h2, h3, h4, ?_, ε, hε, h6⟩
  rw [h5]
  refine Subset.antisymm (fun x hx => ?_)
    (interior_maximal (preimage_mono Iio_subset_Iic_self) (isOpen_Iio.preimage hf))
  have hxc : f x ≤ c := (interior_subset hx : x ∈ f ⁻¹' Iic c)
  refine lt_of_le_of_ne hxc fun hxe => ?_
  -- a point of the level is `β (0, y)`, and `β (s, y)` leaves the sublevel set for `s > 0`
  obtain ⟨⟨s, y⟩, hs, rfl⟩ := D.eq_iff_mem_image.1 hxe
  obtain rfl : s = 0 := hs
  have hcont : ContinuousAt (fun s : ℝ => D.β (s, y)) 0 :=
    ContinuousAt.comp (g := D.β) (f := fun s : ℝ => (s, y))
      (D.continuousAt_β (p := ((0 : ℝ), y)) (by rw [abs_zero]; exact D.δ_pos))
      (continuousAt_id.prodMk continuousAt_const)
  have e1 : ∀ᶠ s : ℝ in 𝓝 0, D.β (s, y) ∈ f ⁻¹' Iic c :=
    hcont.eventually (Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset)
  have e2 : ∀ᶠ s : ℝ in 𝓝 0, |s| < D.δ :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |(0 : ℝ)| < D.δ by rw [abs_zero]; exact D.δ_pos)
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
    (((e1.and e2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h7 : f (D.β (s, y)) = c + s := D.f_β (s, y) hs2
  have h8 : f (D.β (s, y)) ≤ c := hs1
  have h9 : (0 : ℝ) < s := hs0
  linarith

namespace OddCut

/-- The profile `Φ` of the cut function: it vanishes for `t ≤ c - η` and is `1 + (t - c) / η`
for `t ≥ c - η / 2`. -/
def profile (c η t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (c - η)) / (η / 2)) * (1 + (t - c) / η)

/-- The fade `χ` of the cut function: it is `1` for `t ≤ c + η / 2` and `0` for `t ≥ c + η`. -/
def fade (c η t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - (c + η / 2)) / (η / 2))

/-- The profile is smooth. -/
theorem contDiff_profile (c η : ℝ) : ContDiff ℝ ∞ (profile c η) := by
  unfold profile
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)

/-- The fade is smooth. -/
theorem contDiff_fade (c η : ℝ) : ContDiff ℝ ∞ (fade c η) := by
  unfold fade
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The profile vanishes up to `c - η`. -/
theorem profile_of_le {c η t : ℝ} (hη : 0 < η) (ht : t ≤ c - η) : profile c η t = 0 := by
  unfold profile
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- From `c - η / 2` on the profile is affine, with the value `1` at `c`. -/
theorem profile_of_ge {c η t : ℝ} (hη : 0 < η) (ht : c - η / 2 ≤ t) :
    profile c η t = 1 + (t - c) / η := by
  unfold profile
  rw [Real.smoothTransition.one_of_one_le, one_mul]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The profile is non-negative. -/
theorem profile_nonneg {c η : ℝ} (hη : 0 < η) (t : ℝ) : 0 ≤ profile c η t := by
  rcases le_total t (c - η) with h | h
  · rw [profile_of_le hη h]
  · unfold profile
    refine mul_nonneg (Real.smoothTransition.nonneg _) ?_
    have : -1 ≤ (t - c) / η := by rw [le_div_iff₀ hη]; linarith
    linarith

/-- Below `c` the profile is less than `1`. -/
theorem profile_lt_one {c η t : ℝ} (hη : 0 < η) (ht : t < c) : profile c η t < 1 := by
  rcases le_total t (c - η) with h | h
  · rw [profile_of_le hη h]; exact one_pos
  · unfold profile
    have h1 : (t - c) / η < 0 := div_neg_of_neg_of_pos (by linarith) hη
    have h2 : -1 ≤ (t - c) / η := by rw [le_div_iff₀ hη]; linarith
    calc Real.smoothTransition ((t - (c - η)) / (η / 2)) * (1 + (t - c) / η)
        ≤ 1 * (1 + (t - c) / η) :=
          mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (by linarith)
      _ < 1 := by linarith

/-- The profile has the value `1` at `c`. -/
theorem profile_self {c η : ℝ} (hη : 0 < η) : profile c η c = 1 := by
  rw [profile_of_ge hη (by linarith)]; simp

/-- Above `c` the profile is greater than `1`. -/
theorem one_lt_profile {c η t : ℝ} (hη : 0 < η) (ht : c < t) : 1 < profile c η t := by
  rw [profile_of_ge hη (by linarith)]
  have : 0 < (t - c) / η := div_pos (by linarith) hη
  linarith

/-- The fade is `1` up to `c + η / 2`. -/
theorem fade_of_le {c η t : ℝ} (hη : 0 < η) (ht : t ≤ c + η / 2) : fade c η t = 1 := by
  unfold fade
  rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The fade vanishes from `c + η` on. -/
theorem fade_of_ge {c η t : ℝ} (hη : 0 < η) (ht : c + η ≤ t) : fade c η t = 0 := by
  unfold fade
  rw [Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The fade is non-negative. -/
theorem fade_nonneg (c η t : ℝ) : 0 ≤ fade c η t := by
  unfold fade
  linarith [Real.smoothTransition.le_one ((t - (c + η / 2)) / (η / 2))]

/-- The fade is at most `1`. -/
theorem fade_le_one (c η t : ℝ) : fade c η t ≤ 1 := by
  unfold fade
  linarith [Real.smoothTransition.nonneg ((t - (c + η / 2)) / (η / 2))]

/-- The cut function `ψ = -χ(F) φ + Φ(F)`, whose sublevel set `ψ ≤ 0` is `{φ ≥ 0, F ≤ c}`. -/
def cutFun (F φ : M → ℝ) (c η : ℝ) (x : M) : ℝ :=
  -(fade c η (F x) * φ x) + profile c η (F x)

omit [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- The cut function is smooth. -/
theorem contMDiff_cutFun {F φ : M → ℝ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F)
    (hφ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ) (c η : ℝ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (cutFun F φ c η) :=
  ((((contDiff_fade c η).comp_contMDiff hF).mul hφ).neg).add
    ((contDiff_profile c η).comp_contMDiff hF)

section Values

variable {F φ : M → ℝ} {c η : ℝ}

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- Below `c - η` the cut function is `-φ`. -/
theorem cutFun_of_le (hη : 0 < η) {x : M} (hx : F x ≤ c - η) : cutFun F φ c η x = -φ x := by
  unfold cutFun
  rw [fade_of_le hη (by linarith), profile_of_le hη hx, one_mul, add_zero]

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- Where `φ = 1` and `F` is within `η / 2` of `c`, the cut function is `(F - c) / η`. -/
theorem cutFun_of_eq_one (hη : 0 < η) {x : M} (hφx : φ x = 1) (h1 : c - η / 2 ≤ F x)
    (h2 : F x ≤ c + η / 2) : cutFun F φ c η x = (F x - c) / η := by
  unfold cutFun
  rw [fade_of_le hη h2, profile_of_ge hη h1, hφx]
  ring

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- Above `c` the cut function is positive. -/
theorem cutFun_pos_of_lt (hη : 0 < η) (hφ1 : ∀ x, |F x - c| ≤ η → φ x = 1 ∨ φ x = -1) {x : M}
    (hx : c < F x) : 0 < cutFun F φ c η x := by
  unfold cutFun
  have hp := one_lt_profile hη hx
  rcases le_or_gt (F x) (c + η) with h | h
  · have h0 := fade_nonneg c η (F x)
    have h1 := fade_le_one c η (F x)
    rcases hφ1 x (by rw [abs_le]; constructor <;> linarith) with h2 | h2 <;> rw [h2] <;> linarith
  · rw [fade_of_ge hη h.le]
    linarith

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- In the sublevel set `F ≤ c` the cut function is `-φ + Φ(F)`. -/
theorem cutFun_of_mem_Icc (hη : 0 < η) {x : M} (h2 : F x ≤ c) :
    cutFun F φ c η x = -φ x + profile c η (F x) := by
  unfold cutFun
  rw [fade_of_le hη (by linarith), one_mul]

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- The zeros of the cut function: the zeros of `φ` in the sublevel set, and the points of the
level where `φ = 1`. -/
theorem cutFun_eq_zero_iff (hη : 0 < η) (hφ1 : ∀ x, |F x - c| ≤ η → φ x = 1 ∨ φ x = -1)
    (x : M) : cutFun F φ c η x = 0 ↔ (φ x = 0 ∧ F x ≤ c) ∨ (φ x = 1 ∧ F x = c) := by
  rcases lt_or_ge c (F x) with h | h
  · have := cutFun_pos_of_lt hη hφ1 h
    constructor
    · intro h0; linarith
    · rintro (⟨-, h1⟩ | ⟨-, h1⟩) <;> linarith
  rcases lt_or_ge (F x) (c - η) with h' | h'
  · rw [cutFun_of_le hη h'.le, neg_eq_zero]
    constructor
    · exact fun h0 => Or.inl ⟨h0, h⟩
    · rintro (⟨h0, -⟩ | ⟨-, h1⟩)
      · exact h0
      · linarith
  · rw [cutFun_of_mem_Icc hη h]
    have hp := profile_nonneg (c := c) hη (F x)
    rcases hφ1 x (by rw [abs_le]; constructor <;> linarith) with h2 | h2
    · rw [h2]
      constructor
      · intro h0
        refine Or.inr ⟨rfl, le_antisymm h (not_lt.1 fun hlt => ?_)⟩
        have := profile_lt_one hη hlt
        linarith
      · rintro (⟨h0, -⟩ | ⟨-, h1⟩)
        · norm_num at h0
        · rw [h1, profile_self hη]; norm_num
    · rw [h2]
      constructor
      · intro h0; linarith
      · rintro (⟨h0, -⟩ | ⟨h0, -⟩) <;> norm_num at h0

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- The cut function is negative exactly where `φ > 0` and `F < c`. -/
theorem cutFun_neg_iff (hη : 0 < η) (hφ1 : ∀ x, |F x - c| ≤ η → φ x = 1 ∨ φ x = -1)
    (x : M) : cutFun F φ c η x < 0 ↔ 0 < φ x ∧ F x < c := by
  rcases le_or_gt c (F x) with h | h
  · rcases h.eq_or_lt with h1 | h1
    · have h0 : cutFun F φ c η x = -φ x + 1 := by
        rw [cutFun_of_mem_Icc hη h1.ge, ← h1, profile_self hη]
      rw [h0]
      constructor
      · intro h2
        rcases hφ1 x (by rw [← h1, sub_self, abs_zero]; exact hη.le) with h3 | h3 <;>
          rw [h3] at h2 <;> linarith
      · rintro ⟨-, h2⟩; linarith
    · have := cutFun_pos_of_lt hη hφ1 h1
      constructor
      · intro h0; linarith
      · rintro ⟨-, h2⟩; linarith
  rcases lt_or_ge (F x) (c - η) with h' | h'
  · rw [cutFun_of_le hη h'.le, neg_lt_zero]
    exact ⟨fun h0 => ⟨h0, h⟩, fun h0 => h0.1⟩
  · rw [cutFun_of_mem_Icc hη h.le]
    have hp := profile_nonneg (c := c) hη (F x)
    have hp1 := profile_lt_one hη h
    rcases hφ1 x (by rw [abs_le]; constructor <;> linarith) with h2 | h2
    · rw [h2]
      exact ⟨fun _ => ⟨one_pos, h⟩, fun _ => by linarith⟩
    · rw [h2]
      constructor
      · intro h0; linarith
      · rintro ⟨h0, -⟩; linarith

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- The sublevel set `ψ ≤ 0` of the cut function is `{φ ≥ 0, F ≤ c}`. -/
theorem cutFun_nonpos_iff (hη : 0 < η) (hφ1 : ∀ x, |F x - c| ≤ η → φ x = 1 ∨ φ x = -1)
    (x : M) : cutFun F φ c η x ≤ 0 ↔ 0 ≤ φ x ∧ F x ≤ c := by
  rw [le_iff_lt_or_eq, cutFun_neg_iff hη hφ1, cutFun_eq_zero_iff hη hφ1]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1.le, h2.le⟩
    · exact ⟨h1.ge, h2⟩
    · exact ⟨by rw [h1]; exact zero_le_one, h2.le⟩
  · rintro ⟨h1, h2⟩
    rcases h2.eq_or_lt with h3 | h3
    · rcases hφ1 x (by rw [h3, sub_self, abs_zero]; exact hη.le) with h4 | h4
      · exact Or.inr (Or.inr ⟨h4, h3⟩)
      · rw [h4] at h1; linarith
    · rcases h1.eq_or_lt with h4 | h4
      · exact Or.inr (Or.inl ⟨h4.symm, h2⟩)
      · exact Or.inl ⟨h4, h3⟩

end Values

omit [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- The cut function has compact sublevel sets when `F` has. -/
theorem isCompact_preimage_cutFun {F φ : M → ℝ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F)
    (hφ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ) (hproper : ∀ a, IsCompact (F ⁻¹' Iic a)) {c η : ℝ}
    (hη : 0 < η) (a : ℝ) : IsCompact (cutFun F φ c η ⁻¹' Iic a) := by
  refine (hproper (max (c + η) (c + η * a))).of_isClosed_subset
    (isClosed_Iic.preimage (contMDiff_cutFun hF hφ c η).continuous) fun x hx => ?_
  rcases le_or_gt (F x) (c + η) with h | h
  · exact (le_max_of_le_left h : F x ≤ max (c + η) (c + η * a))
  · refine (le_max_of_le_right ?_ : F x ≤ max (c + η) (c + η * a))
    have h1 : cutFun F φ c η x = 1 + (F x - c) / η := by
      unfold cutFun
      rw [fade_of_ge hη h.le, profile_of_ge hη (by linarith), zero_mul, neg_zero, zero_add]
    have h2 : cutFun F φ c η x ≤ a := hx
    rw [h1] at h2
    have h3 : (F x - c) / η ≤ a - 1 := by linarith
    rw [div_le_iff₀ hη] at h3
    show F x ≤ c + η * a
    nlinarith

omit [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- `0` is a regular value of the cut function. -/
theorem mfderiv_cutFun_ne_zero {F φ : M → ℝ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F)
    (hφ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ) {c η : ℝ} (hη : 0 < η)
    (hc : ∀ x, F x = c → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hφ1 : ∀ x, |F x - c| ≤ η → φ x = 1 ∨ φ x = -1)
    (hreg : ∀ x, F x ≤ c → φ x = 0 → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x ≠ 0) (x : M)
    (hx : cutFun F φ c η x = 0) : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (cutFun F φ c η) x ≠ 0 := by
  rcases (cutFun_eq_zero_iff hη hφ1 x).1 hx with ⟨h0, hle⟩ | ⟨h1, hxc⟩
  · -- a zero of `φ`: there `F < c - η` and the cut function is `-φ` nearby
    have hlt : F x < c - η := by
      by_contra hge
      rcases hφ1 x (by rw [abs_le]; constructor <;> linarith) with h | h <;> rw [h0] at h <;>
        norm_num at h
    have hev : cutFun F φ c η =ᶠ[𝓝 x] fun y => -φ y := by
      filter_upwards [(isOpen_Iio.preimage hF.continuous).mem_nhds hlt] with y hy
      exact cutFun_of_le hη (le_of_lt hy)
    have hd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => -φ y) x
        (-mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x) :=
      ((hφ.mdifferentiableAt (by simp)).hasMFDerivAt).neg
    rw [(hd.congr_of_eventuallyEq hev).mfderiv]
    exact neg_ne_zero.2 (hreg x hle h0)
  · -- a point of the level with `φ = 1`: the cut function is `(F - c) / η` nearby
    have hU : IsOpen {y : M | |F y - c| < η / 2 ∧ 0 < φ y} :=
      (isOpen_lt (continuous_abs.comp (hF.continuous.sub continuous_const))
        continuous_const).inter (isOpen_lt continuous_const hφ.continuous)
    have hxU : x ∈ {y : M | |F y - c| < η / 2 ∧ 0 < φ y} := by
      refine ⟨?_, by rw [h1]; exact one_pos⟩
      rw [hxc, sub_self, abs_zero]
      linarith
    have hev : cutFun F φ c η =ᶠ[𝓝 x] (η⁻¹ : ℝ) • (F - fun _ => c) := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      obtain ⟨hy1, hy2⟩ := hy
      rw [abs_lt] at hy1
      have hφy : φ y = 1 := by
        rcases hφ1 y (by rw [abs_le]; constructor <;> linarith) with h | h
        · exact h
        · rw [h] at hy2; linarith
      rw [cutFun_of_eq_one hη hφy (by linarith) (by linarith)]
      show (F y - c) / η = η⁻¹ * (F y - c)
      rw [div_eq_inv_mul]
    have hd := (((hF.mdifferentiableAt (by simp)).hasMFDerivAt).sub
      (hasMFDerivAt_const c x)).const_smul (η⁻¹ : ℝ)
    intro h0
    rw [(hd.congr_of_eventuallyEq hev).mfderiv] at h0
    exact hc x hxc (sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero hη.ne')))

end OddCut

open OddCut in
/-- **The non-negative part of a sublevel set is a bordism.**  Let `F` be a smooth function with
compact sublevel sets on an oriented surface `M` without boundary, `c` a regular value of `F`,
and `φ` a smooth function which takes only the values `1` and `-1` where `|F - c| ≤ η` and
whose zeros in the sublevel set `F ≤ c` are regular.  Then the compact set `{φ ≥ 0, F ≤ c}` is
the image of a bordism `W` from the empty manifold to a closed one-manifold `L` under a smooth
injective map `j`, which is an orientation-preserving local diffeomorphism at the interior
points of `W` and carries them onto `{φ > 0, F < c}`.  The boundary of `W` is carried onto the
zero set of `φ` in `F ≤ c` together with the part `φ = 1` of the level `F = c`: the restriction
of `j` to it is the embedding `b` of `L`. -/
theorem exists_bordism_oddCut (o : Manifold.Orientation (𝓡∂ 2) M) {F φ : M → ℝ}
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F) (hφ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ)
    (hproper : ∀ a, IsCompact (F ⁻¹' Iic a)) {c η : ℝ} (hη : 0 < η)
    (hc : ∀ x, F x = c → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hφ1 : ∀ x, |F x - c| ≤ η → φ x = 1 ∨ φ x = -1)
    (hreg : ∀ x, F x ≤ c → φ x = 0 → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x ≠ 0) :
    ∃ (L : BordismB.ClosedOrientedManifold 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) L) (j : W.carrier → M)
      (b : L.carrier → M),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧ Function.Injective j ∧
      range j = {x | 0 ≤ φ x ∧ F x ≤ c} ∧
      (∀ w ∈ (𝓡∂ 2).interior W.carrier,
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j w ∧ W.orientation.PreservesAt o j w) ∧
      j '' (𝓡∂ 2).interior W.carrier = {x | 0 < φ x ∧ F x < c} ∧
      Continuous b ∧ Function.Injective b ∧
      range b = {x | φ x = 0 ∧ F x ≤ c} ∪ {x | φ x = 1 ∧ F x = c} ∧
      ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 = 0 → j (W.outCollar p) = b p.2 := by
  have hψ := contMDiff_cutFun hF hφ c η
  obtain ⟨D⟩ := nonempty_levelCollar o hψ (isCompact_preimage_cutFun hF hφ hproper hη)
    (mfderiv_cutFun_ne_zero hF hφ hη hc hφ1 hreg)
  obtain ⟨W, j, h1, h2, h3, h4, h5, ε, hε, h6⟩ :=
    D.exists_bordism_preimage_Iic_collar hψ.continuous
      (isCompact_preimage_cutFun hF hφ hproper hη 0)
  have hδ0 : |(0 : ℝ)| < D.δ := by rw [abs_zero]; exact D.δ_pos
  refine ⟨D.L, W, j, fun y => D.β (0, y), h1, h2, ?_, h4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3]
    ext x
    exact cutFun_nonpos_iff hη hφ1 x
  · rw [h5]
    ext x
    exact cutFun_neg_iff hη hφ1 x
  · refine continuous_iff_continuousAt.2 fun y => ?_
    exact ContinuousAt.comp (g := D.β) (f := fun y : D.L.carrier => ((0 : ℝ), y))
      (D.continuousAt_β (p := ((0 : ℝ), y)) hδ0) (continuousAt_const.prodMk continuousAt_id)
  · intro y y' h
    have := D.injOn_β (show ((0 : ℝ), y) ∈ {p : ℝ × D.L.carrier | |p.1| < D.δ} from hδ0)
      (show ((0 : ℝ), y') ∈ {p : ℝ × D.L.carrier | |p.1| < D.δ} from hδ0) h
    exact (Prod.ext_iff.1 this).2
  · ext x
    show x ∈ range (fun y => D.β (0, y)) ↔ (φ x = 0 ∧ F x ≤ c) ∨ (φ x = 1 ∧ F x = c)
    rw [← cutFun_eq_zero_iff hη hφ1 x, D.eq_iff_mem_image]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(0, y), rfl, rfl⟩
    · rintro ⟨⟨s, y⟩, hs, rfl⟩
      obtain rfl : s = 0 := hs
      exact ⟨y, rfl⟩
  · intro p hp
    rw [h6 p (by rw [hp]; exact hε), hp, neg_zero]

section Involution

variable {X : Type*} {τ : X → X} {F φ : X → ℝ}

/-- For an odd function `φ` and an even function `F` under an involution `τ`, the domain
`{φ ≥ 0, F ≤ c}` and its image under `τ` cover the sublevel set `F ≤ c`. -/
theorem oddCut_union_image (hτ : ∀ x, τ (τ x) = x) (hφτ : ∀ x, φ (τ x) = -φ x)
    (hFτ : ∀ x, F (τ x) = F x) (c : ℝ) :
    {x | 0 ≤ φ x ∧ F x ≤ c} ∪ τ '' {x | 0 ≤ φ x ∧ F x ≤ c} = {x | F x ≤ c} := by
  ext x
  constructor
  · rintro (⟨-, h⟩ | ⟨y, ⟨-, h⟩, rfl⟩)
    · exact h
    · show F (τ y) ≤ c
      rw [hFτ]
      exact h
  · intro h
    rcases le_total 0 (φ x) with h0 | h0
    · exact Or.inl ⟨h0, h⟩
    · refine Or.inr ⟨τ x, ⟨?_, ?_⟩, hτ x⟩
      · rw [hφτ]; linarith
      · rw [hFτ]; exact h

/-- For an odd function `φ` and an even function `F` under an involution `τ`, the domain
`{φ ≥ 0, F ≤ c}` and its image under `τ` meet exactly in the zero set of `φ` in the sublevel
set `F ≤ c`. -/
theorem oddCut_inter_image (hτ : ∀ x, τ (τ x) = x) (hφτ : ∀ x, φ (τ x) = -φ x)
    (hFτ : ∀ x, F (τ x) = F x) (c : ℝ) :
    {x | 0 ≤ φ x ∧ F x ≤ c} ∩ τ '' {x | 0 ≤ φ x ∧ F x ≤ c} = {x | φ x = 0 ∧ F x ≤ c} := by
  ext x
  constructor
  · rintro ⟨⟨h0, h⟩, y, ⟨h1, -⟩, rfl⟩
    rw [hφτ] at h0
    refine ⟨?_, h⟩
    rw [hφτ]
    linarith
  · rintro ⟨h0, h⟩
    refine ⟨⟨h0.ge, h⟩, τ x, ⟨?_, ?_⟩, hτ x⟩
    · rw [hφτ, h0, neg_zero]
    · rw [hFτ]; exact h

/-- The involution carries the zero set of an odd function in a sublevel set of an even function
to itself. -/
theorem oddCut_image_zero (hτ : ∀ x, τ (τ x) = x) (hφτ : ∀ x, φ (τ x) = -φ x)
    (hFτ : ∀ x, F (τ x) = F x) (c : ℝ) :
    τ '' {x | φ x = 0 ∧ F x ≤ c} = {x | φ x = 0 ∧ F x ≤ c} := by
  ext x
  constructor
  · rintro ⟨y, ⟨h0, h⟩, rfl⟩
    exact ⟨by rw [hφτ, h0, neg_zero], by rw [hFτ]; exact h⟩
  · rintro ⟨h0, h⟩
    exact ⟨τ x, ⟨by rw [hφτ, h0, neg_zero], by rw [hFτ]; exact h⟩, hτ x⟩

/-- The involution carries the part `φ = 1` of a level of an even function off the domain
`{φ ≥ 0, F ≤ c}`. -/
theorem oddCut_disjoint_image_level (hφτ : ∀ x, φ (τ x) = -φ x) (c : ℝ) :
    Disjoint (τ '' {x | φ x = 1 ∧ F x = c}) {x | 0 ≤ φ x ∧ F x ≤ c} := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, ⟨h1, -⟩, rfl⟩ ⟨h0, -⟩
  rw [hφτ, h1] at h0
  linarith

end Involution

end Surface
