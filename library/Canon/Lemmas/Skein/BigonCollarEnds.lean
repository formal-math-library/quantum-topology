/-
The ends of a collared stated tangle of the bigon and their relabelling.
-/
import Canon.Lemmas.Skein.BigonCollar
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.TangleStates

/-!
# The ends of a collared stated tangle of the bigon

Near the two boundary lines a collared stated tangle of the bigon consists of flat bands at the
levels `0, 1, …`.  So its ends on a boundary line are the vertical segments over the points
`(w, k)` at the heights within `1 / 4` of `k`, one state on each, and the states on one boundary
line can be replaced by any other family of states.

## Main results

* `Skein.Bigon.IsCollaredParam.lt_closed_lt`: the closed components stay off the collars.
* `Skein.Bigon.IsCollaredParam.mem_ends_left_iff`, `…mem_ends_right_iff`: the ends on a boundary
  line and their states.
* `Skein.Bigon.IsCollaredParam.exists_isStdRelabel_left`, `…exists_isStdRelabel_right`: every
  family of states can be put on the ends on a boundary line.
* `Skein.Bigon.IsCollaredParam.isStdRelabel_left_self`: putting the states of the tangle on its
  left ends gives the tangle back.
* `Skein.Bigon.IsStdRelabel.unique`: the relabelled tangle is determined.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

namespace Bigon

/-- A point of the thickened strip is a boundary point exactly when its first coordinate is `0`
or `1`. -/
theorem mem_boundary_thickStrip_iff (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    p ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ↔
      (p.1.1 : ℝ) = 0 ∨ (p.1.1 : ℝ) = 1 := by
  rw [TangleStack.mem_boundary_prod_real_iff, mem_boundary_strip_iff]

/-- The vertical segment of half-length `1 / 4` around the height `k` over a point of the strip
is connected. -/
theorem isPreconnected_vertSegment (z : Icc (0 : ℝ) 1 × ℝ) (k : ℝ) :
    IsPreconnected {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ | p.1 = z ∧ |p.2 - k| ≤ 1 / 4} := by
  have e : {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ | p.1 = z ∧ |p.2 - k| ≤ 1 / 4} =
      (fun h : ℝ => (z, h)) '' Icc (k - 1 / 4) (k + 1 / 4) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      rw [abs_le] at h2
      exact ⟨p.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, Prod.ext h1.symm rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨rfl, abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩
  rw [e]
  exact isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn

section Wall

variable {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

/-- On a boundary line along which the bands of a stated tangle are the vertical segments of
half-length `1 / 4` around the height `k` over the points of level `k < N`, a point has the
state of the centre of its segment. -/
theorem mem_ends_iff_centre {x₀ : Icc (0 : ℝ) 1} (hx₀ : (x₀ : ℝ) = 0 ∨ (x₀ : ℝ) = 1) {N : ℕ}
    (hN : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, p.1.1 = x₀ →
      (p ∈ T.1.1 ↔ ∃ k : ℕ, k < N ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4))
    (l : ℤˣ) {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hp : p.1.1 = x₀) :
    p ∈ T.1.2 l ↔ p ∈ T.1.1 ∧ ∃ k : Fin N, p.1.2 = ((k : ℕ) : ℝ) ∧
      (((x₀, ((k : ℕ) : ℝ)), ((k : ℕ) : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ T.1.2 l := by
  have key : ∀ k : ℕ, k < N → p.1.2 = k → |p.2 - k| ≤ 1 / 4 →
      (p ∈ T.1.2 l ↔
        (((x₀, (k : ℝ)), (k : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ T.1.2 l) := by
    intro k hk hy hh
    refine T.mem_ends_iff_of_isPreconnected (isPreconnected_vertSegment (x₀, (k : ℝ)) k)
      (fun q hq => ⟨(hN q (by rw [hq.1])).2 ⟨k, hk, by rw [hq.1], hq.2⟩,
        (mem_boundary_thickStrip_iff q).2 (by rw [hq.1]; exact hx₀)⟩)
      ⟨Prod.ext hp hy, hh⟩ ⟨rfl, by simp⟩ l
  constructor
  · intro hl
    have hpT : p ∈ T.1.1 := (T.ends_subset_inter_boundary l hl).1
    obtain ⟨k, hk, hy, hh⟩ := (hN p hp).1 hpT
    exact ⟨hpT, ⟨k, hk⟩, hy, (key k hk hy hh).1 hl⟩
  · rintro ⟨hpT, k, hy, hc⟩
    obtain ⟨k', hk', hy', hh⟩ := (hN p hp).1 hpT
    obtain rfl : k' = k := Nat.cast_injective (R := ℝ) (hy'.symm.trans hy)
    exact (key k hk' hy' hh).2 hc

/-- The state `1` or `-1` read off at a boundary point of a stated tangle is the state of the
point. -/
theorem ite_mem_ends_eq_iff {P : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hP : P ∈ T.1.1)
    (hb : P ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ))
    (l : ℤˣ) :
    (open Classical in if P ∈ T.1.2 1 then (1 : ℤˣ) else -1) = l ↔ P ∈ T.1.2 l := by
  obtain ⟨l₀, hl₀, huniq⟩ := T.existsUnique_mem_ends hP hb
  split_ifs with h1
  · constructor
    · rintro rfl
      exact h1
    · intro hl
      exact (huniq 1 h1).trans (huniq l hl).symm
  · have e : l₀ = -1 := (Int.units_eq_one_or l₀).resolve_left fun e => h1 (e ▸ hl₀)
    subst e
    constructor
    · rintro rfl
      exact hl₀
    · intro hl
      exact (huniq l hl).symm

/-- The point of level `j` of the left boundary line, in coordinates. -/
theorem leftPoint_eq (j : ℕ) (h : ℝ) :
    leftPoint j h = ((⟨0, left_mem_Icc.2 zero_le_one⟩, (j : ℝ)), h) :=
  Prod.ext (Prod.ext (Subtype.ext (leftPoint_fst_coe j h)) rfl) rfl

/-- The point of level `j` of the right boundary line, in coordinates. -/
theorem rightPoint_eq (j : ℕ) (h : ℝ) :
    rightPoint j h = ((⟨1, right_mem_Icc.2 zero_le_one⟩, (j : ℝ)), h) :=
  Prod.ext (Prod.ext (Subtype.ext (rightPoint_fst_coe j h)) rfl) rfl

end Wall

section Relabel

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

/-- If the points of the bands of a stated tangle on the boundary line `x = w` lie at the
levels `k < N`, every family `ν` of states can be put on its ends on this line. -/
theorem exists_isStdRelabel_of_levels
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) {w : ℝ} (hw : w = 0 ∨ w = 1) {N : ℕ}
    (hN : ∀ p ∈ bandSystemSet c a, (p.1.1 : ℝ) = w → ∃ k : Fin N, p.1.2 = ((k : ℕ) : ℝ))
    (ν : Fin N → ℤˣ) : ∃ T', IsStdRelabel w ν T T' := by
  classical
  have hB : T.1.1 = bandSystemSet c a := congrArg Prod.fst hT
  have hE : T.1.2 = bandEnds a σ := congrArg Prod.snd hT
  -- the new labels
  obtain ⟨σ', spec1, spec2⟩ : ∃ σ' : Fin m → Bool → ℤˣ,
      (∀ j b (k : Fin N), ((a j (endParam b, 0)).1.1 : ℝ) = w →
        (a j (endParam b, 0)).1.2 = ((k : ℕ) : ℝ) → σ' j b = ν k) ∧
      ∀ j b, ((a j (endParam b, 0)).1.1 : ℝ) ≠ w → σ' j b = σ j b := by
    refine ⟨fun j b => if hx : ((a j (endParam b, 0)).1.1 : ℝ) = w ∧
        ∃ k : Fin N, (a j (endParam b, 0)).1.2 = ((k : ℕ) : ℝ) then ν hx.2.choose else σ j b,
      fun j b k hx hy => ?_, fun j b hx => dif_neg fun h' => hx h'.1⟩
    have hx' : ((a j (endParam b, 0)).1.1 : ℝ) = w ∧
        ∃ k : Fin N, (a j (endParam b, 0)).1.2 = ((k : ℕ) : ℝ) := ⟨hx, k, hy⟩
    have e : hx'.2.choose = k :=
      Fin.ext (Nat.cast_injective (R := ℝ) (hx'.2.choose_spec.symm.trans hy))
    show (if hx : ((a j (endParam b, 0)).1.1 : ℝ) = w ∧
        ∃ k : Fin N, (a j (endParam b, 0)).1.2 = ((k : ℕ) : ℝ) then ν hx.2.choose else σ j b) =
      ν k
    rw [dif_pos hx', e]
  -- a point of an end lies over the same point of the strip as the middle of the end
  have hmid : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      (a e.1 (endParam e.2, s)).1 = (a e.1 (endParam e.2, 0)).1 := fun e s hs =>
    (h.2.1 e.1 _ (endParam_mem e.2) s hs).2
  have hw' : (1 : ℝ) - w ≠ w := by
    rcases hw with rfl | rfl <;> norm_num
  refine ⟨⟨(bandSystemSet c a, bandEnds a σ'), n, m, c, a, σ', h, rfl, rfl⟩, hB.symm, ?_⟩
  intro l p
  show p ∈ bandEnds a σ' l ↔ _
  rw [hB, hE]
  constructor
  · intro hp
    obtain ⟨e, hσ', s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
    have hq := h.endSegment_subset e ⟨s, hs, rfl⟩
    refine ⟨hq.1, ?_⟩
    by_cases hxw : ((a e.1 (endParam e.2, s)).1.1 : ℝ) = w
    · obtain ⟨k, hk⟩ := hN _ hq.1 hxw
      refine Or.inr ⟨hxw, k, hk, ?_⟩
      rw [← hσ']
      exact (spec1 e.1 e.2 k (by rw [← hmid e s hs]; exact hxw)
        (by rw [← hmid e s hs]; exact hk)).symm
    · refine Or.inl ⟨?_, mem_bandEnds_iff.2 ⟨e, ?_, s, hs, rfl⟩⟩
      · rcases (mem_boundary_thickStrip_iff _).1 hq.2 with h0 | h1
        · rcases hw with rfl | rfl
          · exact absurd h0 hxw
          · rw [h0]; norm_num
        · rcases hw with rfl | rfl
          · rw [h1]; norm_num
          · exact absurd h1 hxw
      · rw [← hσ']
        exact (spec2 e.1 e.2 (by rw [← hmid e s hs]; exact hxw)).symm
  · rintro ⟨hpB, ⟨hx, hpl⟩ | ⟨hx, k, hy, hν⟩⟩
    · obtain ⟨e, hσ, s, hs, rfl⟩ := mem_bandEnds_iff.1 hpl
      refine mem_bandEnds_iff.2 ⟨e, ?_, s, hs, rfl⟩
      rw [spec2 e.1 e.2 (by rw [← hmid e s hs, hx]; exact hw'), hσ]
    · have hb : p ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary
          ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
        (mem_boundary_thickStrip_iff p).2 (by rw [hx]; exact hw)
      obtain ⟨e, s, hs, rfl⟩ := h.exists_mem_endSegment hpB hb
      refine mem_bandEnds_iff.2 ⟨e, ?_, s, hs, rfl⟩
      rw [spec1 e.1 e.2 k (by rw [← hmid e s hs]; exact hx) (by rw [← hmid e s hs]; exact hy),
        hν]

/-- Two relabellings of one stated tangle by the same states are equal. -/
theorem IsStdRelabel.unique {w : ℝ} {N : ℕ} {ν : Fin N → ℤˣ}
    {T₁ T₂ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (h₁ : IsStdRelabel w ν T T₁) (h₂ : IsStdRelabel w ν T T₂) : T₁ = T₂ := by
  refine Subtype.ext (Prod.ext (h₁.1.trans h₂.1.symm) ?_)
  funext l
  ext p
  rw [h₁.2 l p, h₂.2 l p]

end Relabel

section Collar

variable {δ : ℝ} {nL nR n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

/-- A connected set of points of the bands of a boundary tangle that meets a closed component
lies in the closed components. -/
theorem subset_bandSet_of_isPreconnected
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {F : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} (hF : IsPreconnected F)
    (hsub : F ⊆ bandSystemSet c a) {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : q ∈ F)
    (hqc : q ∈ bandSet c) : F ⊆ bandSet c := by
  have hC : IsClosed (bandSet c) := by
    rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => h.1.1.isCompact_band i).isClosed
  have hA : IsClosed (arcBandSet a) :=
    isClosed_iUnion_of_finite fun j =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (h.1.2.1 j).continuousOn).isClosed
  have hdisj : bandSet c ∩ arcBandSet a = ∅ := Set.disjoint_iff_inter_eq_empty.1 h.1.2.2.2.2.2
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hF _ _ hC hA hsub
      (by rw [hdisj, inter_empty]) with h1 | h1
  · exact h1
  · have h2 : q ∈ bandSet c ∩ arcBandSet a := ⟨hqc, h1 hq⟩
    rw [hdisj] at h2
    exact absurd h2 (notMem_empty _)

/-- **The closed components of a collared tangle stay off the two collars.**  A flat band over a
collar is connected and reaches the boundary line, so it does not meet a closed component. -/
theorem IsCollaredParam.lt_closed_lt (hcol : IsCollaredParam δ nL nR c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (i : Fin n) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    δ < ((c i p).1.1 : ℝ) ∧ ((c i p).1.1 : ℝ) < 1 - δ := by
  have hqc : c i p ∈ bandSet c := ⟨i, p.1, p.2, abs_le.2 hp, rfl⟩
  have hx01 := (c i p).1.1.2
  have hint : ∀ z ∈ bandSet c, ¬ ((z.1.1 : ℝ) = 0 ∨ (z.1.1 : ℝ) = 1) := by
    rintro z ⟨i', s, t, ht, rfl⟩ hz
    exact ((((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.1.1.2.2.2.2 i' s t ht) ((mem_boundary_thickStrip_iff _).2 hz)
  have hcont : Continuous fun x : ℝ =>
      (((projIcc 0 1 zero_le_one x, (c i p).1.2), (c i p).2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
    (continuous_projIcc.prodMk continuous_const).prodMk continuous_const
  have hself : (((projIcc 0 1 zero_le_one ((c i p).1.1 : ℝ), (c i p).1.2), (c i p).2) :
      (Icc (0 : ℝ) 1 × ℝ) × ℝ) = c i p :=
    Prod.ext (Prod.ext (projIcc_val zero_le_one _) rfl) rfl
  refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
  · -- the flat band from the left boundary line to the point
    obtain ⟨k, hk, hy, hh⟩ := (hcol.left _ hle).1 (Or.inl hqc)
    have hsub : (fun x : ℝ => (((projIcc 0 1 zero_le_one x, (c i p).1.2), (c i p).2) :
        (Icc (0 : ℝ) 1 × ℝ) × ℝ)) '' Icc 0 ((c i p).1.1 : ℝ) ⊆ bandSystemSet c a := by
      rintro _ ⟨x, hx, rfl⟩
      refine (hcol.left _ ?_).2 ⟨k, hk, hy, hh⟩
      show ((projIcc 0 1 zero_le_one x : Icc (0 : ℝ) 1) : ℝ) ≤ δ
      rw [projIcc_of_mem zero_le_one ⟨hx.1, hx.2.trans hx01.2⟩]
      exact hx.2.trans hle
    have h0 := subset_bandSet_of_isPreconnected h (isPreconnected_Icc.image _ hcont.continuousOn)
      hsub ⟨_, right_mem_Icc.2 hx01.1, hself⟩ hqc
      ⟨0, left_mem_Icc.2 hx01.1, rfl⟩
    exact hint _ h0 (Or.inl (by simp))
  · -- the flat band from the point to the right boundary line
    obtain ⟨k, hk, hy, hh⟩ := (hcol.right _ hle).1 (Or.inl hqc)
    have hsub : (fun x : ℝ => (((projIcc 0 1 zero_le_one x, (c i p).1.2), (c i p).2) :
        (Icc (0 : ℝ) 1 × ℝ) × ℝ)) '' Icc ((c i p).1.1 : ℝ) 1 ⊆ bandSystemSet c a := by
      rintro _ ⟨x, hx, rfl⟩
      refine (hcol.right _ ?_).2 ⟨k, hk, hy, hh⟩
      show 1 - δ ≤ ((projIcc 0 1 zero_le_one x : Icc (0 : ℝ) 1) : ℝ)
      rw [projIcc_of_mem zero_le_one ⟨hx01.1.trans hx.1, hx.2⟩]
      exact hle.trans hx.1
    have h1 := subset_bandSet_of_isPreconnected h (isPreconnected_Icc.image _ hcont.continuousOn)
      hsub ⟨_, left_mem_Icc.2 hx01.2, hself⟩ hqc
      ⟨1, right_mem_Icc.2 hx01.2, rfl⟩
    exact hint _ h1 (Or.inr (by simp))

/-- The points of a collared tangle on the left boundary line. -/
theorem IsCollaredParam.mem_left_iff (hcol : IsCollaredParam δ nL nR c a)
    (hB : T.1.1 = bandSystemSet c a) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (hp : p.1.1 = ⟨0, left_mem_Icc.2 zero_le_one⟩) :
    p ∈ T.1.1 ↔ ∃ k : ℕ, k < nL ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4 := by
  rw [hB]
  exact hcol.left p (by rw [hp]; exact hcol.pos.le)

/-- The points of a collared tangle on the right boundary line. -/
theorem IsCollaredParam.mem_right_iff (hcol : IsCollaredParam δ nL nR c a)
    (hB : T.1.1 = bandSystemSet c a) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (hp : p.1.1 = ⟨1, right_mem_Icc.2 zero_le_one⟩) :
    p ∈ T.1.1 ↔ ∃ k : ℕ, k < nR ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4 := by
  rw [hB]
  exact hcol.right p (by rw [hp]; linarith [hcol.pos])

/-- **The ends of a collared stated tangle on the left boundary line**: a point over `x = 0`
has the state `l` exactly when it is a point of the bands, over some `(0, k)` with `k < nL`,
and `l` is the state `leftState T k` of the level `k`. -/
theorem IsCollaredParam.mem_ends_left_iff (hcol : IsCollaredParam δ nL nR c a)
    (hB : T.1.1 = bandSystemSet c a) (l : ℤˣ) {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : (p.1.1 : ℝ) = 0) :
    p ∈ T.1.2 l ↔ p ∈ T.1.1 ∧ ∃ k : Fin nL, p.1.2 = ((k : ℕ) : ℝ) ∧ leftState T k = l := by
  have hp' : p.1.1 = ⟨0, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext hp
  rw [mem_ends_iff_centre (Or.inl rfl) (hcol.mem_left_iff hB) l hp']
  refine and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => ?_
  rw [← leftPoint_eq]
  refine (ite_mem_ends_eq_iff ?_ ((mem_boundary_thickStrip_iff _).2
    (Or.inl (leftPoint_fst_coe _ _))) l).symm
  rw [leftPoint_eq]
  exact (hcol.mem_left_iff hB _ rfl).2 ⟨k, k.2, rfl, by simp⟩

/-- **The ends of a collared stated tangle on the right boundary line**: a point over `x = 1`
has the state `l` exactly when it is a point of the bands, over some `(1, k)` with `k < nR`,
and `l` is the state `rightState T k` of the level `k`. -/
theorem IsCollaredParam.mem_ends_right_iff (hcol : IsCollaredParam δ nL nR c a)
    (hB : T.1.1 = bandSystemSet c a) (l : ℤˣ) {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : (p.1.1 : ℝ) = 1) :
    p ∈ T.1.2 l ↔ p ∈ T.1.1 ∧ ∃ k : Fin nR, p.1.2 = ((k : ℕ) : ℝ) ∧ rightState T k = l := by
  have hp' : p.1.1 = ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext hp
  rw [mem_ends_iff_centre (Or.inr rfl) (hcol.mem_right_iff hB) l hp']
  refine and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => ?_
  rw [← rightPoint_eq]
  refine (ite_mem_ends_eq_iff ?_ ((mem_boundary_thickStrip_iff _).2
    (Or.inr (rightPoint_fst_coe _ _))) l).symm
  rw [rightPoint_eq]
  exact (hcol.mem_right_iff hB _ rfl).2 ⟨k, k.2, rfl, by simp⟩

/-- Every family of states can be put on the left ends of a collared stated tangle. -/
theorem IsCollaredParam.exists_isStdRelabel_left (hcol : IsCollaredParam δ nL nR c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) (ν : Fin nL → ℤˣ) :
    ∃ T', IsStdRelabel 0 ν T T' := by
  refine exists_isStdRelabel_of_levels h hT (Or.inl rfl) (fun p hp hx => ?_) ν
  obtain ⟨k, hk, hy, -⟩ := (hcol.left p (by rw [hx]; exact hcol.pos.le)).1 hp
  exact ⟨⟨k, hk⟩, hy⟩

/-- Every family of states can be put on the right ends of a collared stated tangle. -/
theorem IsCollaredParam.exists_isStdRelabel_right (hcol : IsCollaredParam δ nL nR c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) (ν : Fin nR → ℤˣ) :
    ∃ T', IsStdRelabel 1 ν T T' := by
  refine exists_isStdRelabel_of_levels h hT (Or.inr rfl) (fun p hp hx => ?_) ν
  obtain ⟨k, hk, hy, -⟩ := (hcol.right p (by rw [hx]; linarith [hcol.pos])).1 hp
  exact ⟨⟨k, hk⟩, hy⟩

/-- Putting its own states on the left ends of a collared stated tangle gives the tangle
back. -/
theorem IsCollaredParam.isStdRelabel_left_self (hcol : IsCollaredParam δ nL nR c a)
    (hB : T.1.1 = bandSystemSet c a) :
    IsStdRelabel 0 (fun k : Fin nL => leftState T k) T T := by
  refine ⟨rfl, fun l p => ?_⟩
  constructor
  · intro hp
    have hpb := T.ends_subset_inter_boundary l hp
    refine ⟨hpb.1, ?_⟩
    rcases (mem_boundary_thickStrip_iff p).1 hpb.2 with h0 | h1
    · exact Or.inr ⟨h0, ((hcol.mem_ends_left_iff hB l h0).1 hp).2⟩
    · exact Or.inl ⟨by rw [h1]; norm_num, hp⟩
  · rintro ⟨hpT, ⟨-, hp⟩ | ⟨h0, hk⟩⟩
    · exact hp
    · exact (hcol.mem_ends_left_iff hB l h0).2 ⟨hpT, hk⟩

end Collar

end Bigon

end Skein
