/-
The wall move of the triangle: a stated tangle of the triangle which is straight near the
boundary lines is isotopic to a collared one.
-/
import Canon.Lemmas.Skein.BigonTriangleCollarDefs
import Canon.Lemmas.Skein.BigonTriangleEndLocus

/-!
# The wall move of the triangle

The triangle is the strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge
(`Canon/Lemmas/Skein/BigonTriangleEndLocus.lean`).  A stated tangle of the strip which is
straight near the boundary lines, none of whose ends lies at the removed point and whose ends on
the upper right edge are higher than its ends on the lower right edge, is brought to the collar
normal form of the triangle by a wall move (`Canon/Lemmas/Skein/BigonWallMove.lean`): the ends
on the left line go to the levels `0, 1, …` as in the bigon, and the ends on the right line go
to the levels `0, 1, …` over the points of second coordinate `1 - d, 2 - d, …`, where `d` is
the number of the ends on the lower right edge.  No end crosses the removed point during the
move, so that the move is an isotopy of the triangle.

## Main definitions and results

* `Skein.Bigon.eq_of_wallLevel_eq`: the levels of the ends on a boundary line are pairwise
  distinct.
* `Skein.Bigon.IsTangleParam.comp_wallMove`: a wall move whose shift is constant along every end
  carries boundary tangles of the strip to boundary tangles.
* `Skein.BigonTriangle.exists_isCollaredParam_of_isStraightParam`: from straight to collared
  (`Skein.BigonTriangle.IsCollaredParam`, `Canon/Lemmas/Skein/BigonTriangleCollarDefs.lean`).
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

namespace Bigon

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

section Levels

variable {w : ℝ} {N : ℕ} {g τ : ℝ → ℝ} {κ : Fin m × Bool → ℕ}

/-- Two ends on one boundary line with the same level, the first of which ends below the
second: impossible, since the heights between them would belong to further ends of this level,
whose heights form a closed set. -/
private theorem not_top_lt_of_wallLevel_eq
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hg : StrictMono g) (hgc : Continuous g)
    (hW1 : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
      κ e < N ∧ ∀ p ∈ endSegment a e, p.1.2 + τ p.2 = κ e ∧ |g p.2 - κ e| ≤ 1 / 4)
    (hW2 : ∀ k < N, ∀ z : ℝ, |z - k| ≤ 1 / 4 → ∃ e : Fin m × Bool,
      ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w ∧ κ e = k ∧ ∃ p ∈ endSegment a e, g p.2 = z)
    {e e' : Fin m × Bool} (he : ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w)
    (he' : ((a e'.1 (endParam e'.2, 0)).1.1 : ℝ) = w) (hκ : κ e = κ e') :
    ¬ (a e.1 (endParam e.2, 1)).2 < (a e'.1 (endParam e'.2, 1)).2 := by
  intro hlt
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hz : g (a e.1 (endParam e.2, 1)).2 < g (a e'.1 (endParam e'.2, 1)).2 := hg hlt
  have h0 := abs_le.1 ((hW1 e he).2 _ ⟨1, hp1, rfl⟩).2
  have h1 := abs_le.1 ((hW1 e' he').2 _ ⟨1, hp1, rfl⟩).2
  rw [← hκ] at h1
  -- the heights of the other ends on the line, read through `g`
  let C : Set ℝ := ⋃ e'' ∈ {e'' : Fin m × Bool | e'' ≠ e ∧
    ((a e''.1 (endParam e''.2, 0)).1.1 : ℝ) = w},
      (fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => g p.2) '' endSegment a e''
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun e'' _ =>
    ((h.isCompact_endSegment e'').image (hgc.comp continuous_snd)).isClosed
  have hsub : Ioc (g (a e.1 (endParam e.2, 1)).2) (g (a e'.1 (endParam e'.2, 1)).2) ⊆ C := by
    intro z hz'
    have hzk : |z - (κ e : ℝ)| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith [hz'.1, hz'.2, h0.1, h0.2, h1.1, h1.2]
    obtain ⟨e'', he'', -, p, hp, hgp⟩ := hW2 (κ e) (hW1 e he).1 z hzk
    refine mem_biUnion (x := e'') ⟨?_, he''⟩ ⟨p, hp, hgp⟩
    rintro rfl
    obtain ⟨s, hs, rfl⟩ := hp
    have h2 : (a e''.1 (endParam e''.2, s)).2 ≤ (a e''.1 (endParam e''.2, 1)).2 :=
      (h.2.2.1 e''.1 _ (endParam_mem e''.2)).monotoneOn hs hp1 hs.2
    have h3 := hg.monotone h2
    have h4 : g (a e''.1 (endParam e''.2, s)).2 = z := hgp
    linarith [hz'.1]
  have hmem : g (a e.1 (endParam e.2, 1)).2 ∈ C :=
    hC.closure_subset_iff.2 hsub (by rw [closure_Ioc hz.ne]; exact left_mem_Icc.2 hz.le)
  obtain ⟨e'', ⟨hne, he''⟩, p, ⟨s, hs, rfl⟩, hgp⟩ := mem_iUnion₂.1 hmem
  exact hne (IsTangleParam.end_height_ne h (he''.trans he.symm) hs hp1 (hg.injective hgp))

/-- **The levels are pairwise distinct.**  For levels `κ`, a change of heights `g` and a shift
`τ` as in `Skein.Bigon.exists_wallLevels`, two ends on the boundary line with the same level are
equal. -/
theorem eq_of_wallLevel_eq
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hg : StrictMono g) (hgc : Continuous g)
    (hW1 : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
      κ e < N ∧ ∀ p ∈ endSegment a e, p.1.2 + τ p.2 = κ e ∧ |g p.2 - κ e| ≤ 1 / 4)
    (hW2 : ∀ k < N, ∀ z : ℝ, |z - k| ≤ 1 / 4 → ∃ e : Fin m × Bool,
      ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w ∧ κ e = k ∧ ∃ p ∈ endSegment a e, g p.2 = z)
    {e e' : Fin m × Bool} (he : ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w)
    (he' : ((a e'.1 (endParam e'.2, 0)).1.1 : ℝ) = w) (hκ : κ e = κ e') : e = e' := by
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  by_contra hne
  rcases lt_trichotomy (a e.1 (endParam e.2, 1)).2 (a e'.1 (endParam e'.2, 1)).2 with
    hlt | heq | hlt
  · exact not_top_lt_of_wallLevel_eq h hg hgc hW1 hW2 he he' hκ hlt
  · exact hne (IsTangleParam.end_height_ne h (he.trans he'.symm) hp1 hp1 heq)
  · exact not_top_lt_of_wallLevel_eq h hg hgc hW1 hW2 he' he hκ.symm hlt

end Levels

/-- **Wall moves of boundary tangles.**  A wall move of the thickened strip which changes the
heights with positive derivative and whose shift along the boundary lines is constant along
every end carries a parametrisation of a boundary tangle of the strip to one. -/
theorem IsTangleParam.comp_wallMove
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {B Z : ℝ → ℝ → ℝ}
    (hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2)
    (hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2) {u : ℝ}
    (hpos : ∀ x z, 0 < deriv (fun z' => z' + u * Z x z') z)
    (hendB : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      B (a e.1 (endParam e.2, s)).1.1 (a e.1 (endParam e.2, s)).2 =
        B (a e.1 (endParam e.2, 0)).1.1 (a e.1 (endParam e.2, 0)).2) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i => wallMove B Z u ∘ c i) (fun j => wallMove B Z u ∘ a j) := by
  have hmonoZ : ∀ x, StrictMono fun z => z + u * Z x z := fun x =>
    strictMono_of_deriv_pos (hpos x)
  have hendF : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      (wallMove B Z u (a e.1 (endParam e.2, s))).1 ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
        (wallMove B Z u (a e.1 (endParam e.2, s))).1 =
          (wallMove B Z u (a e.1 (endParam e.2, 0))).1 := by
    intro e s hs
    have h1 := h.2.1 e.1 _ (endParam_mem e.2) s hs
    refine ⟨(mem_boundary_strip_iff (wallMove B Z u (a e.1 (endParam e.2, s))).1).2
      ((mem_boundary_strip_iff (a e.1 (endParam e.2, s)).1).1 h1.1), ?_⟩
    show ((a e.1 (endParam e.2, s)).1.1, (a e.1 (endParam e.2, s)).1.2 +
        u * B (a e.1 (endParam e.2, s)).1.1 (a e.1 (endParam e.2, s)).2) =
      ((a e.1 (endParam e.2, 0)).1.1, (a e.1 (endParam e.2, 0)).1.2 +
        u * B (a e.1 (endParam e.2, 0)).1.1 (a e.1 (endParam e.2, 0)).2)
    rw [hendB e s hs, h1.2]
  have hupF : ∀ e : Fin m × Bool,
      StrictMonoOn (fun s => (wallMove B Z u (a e.1 (endParam e.2, s))).2) (Icc (-1) 1) := by
    intro e s hs s' hs' hlt
    have hh := h.2.2.1 e.1 _ (endParam_mem e.2) hs hs' hlt
    have hx : ((a e.1 (endParam e.2, s)).1.1 : ℝ) = (a e.1 (endParam e.2, s')).1.1 := by
      rw [(h.2.1 e.1 _ (endParam_mem e.2) s hs).2, (h.2.1 e.1 _ (endParam_mem e.2) s' hs').2]
    show (a e.1 (endParam e.2, s)).2 + u * Z (a e.1 (endParam e.2, s)).1.1 _ <
      (a e.1 (endParam e.2, s')).2 + u * Z (a e.1 (endParam e.2, s')).1.1 _
    rw [hx]
    exact hmonoZ _ hh
  refine h.comp_of_mem_boundary_iff (contMDiff_wallMove_apply hB hZ u)
    (injective_wallMove hmonoZ) (injective_mfderiv_wallMove hB hZ hpos)
    (wallMove_mem_boundary_iff B Z u) ?_ ?_ ?_
  · rintro j t (rfl | rfl) s hs
    · exact hendF (j, false) s hs
    · exact hendF (j, true) s hs
  · rintro j t (rfl | rfl)
    · exact hupF (j, false)
    · exact hupF (j, true)
  · intro p hp q hq hpb hqb hcomp hheq
    have hpX : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      TangleStack.mem_boundary_prod_real_iff.1 hpb
    have hqX : q.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      TangleStack.mem_boundary_prod_real_iff.1 hqb
    have hpX' : (wallMove B Z u p).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      (mem_boundary_strip_iff (wallMove B Z u p).1).2 ((mem_boundary_strip_iff p.1).1 hpX)
    have hqX' : (wallMove B Z u q).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      (mem_boundary_strip_iff (wallMove B Z u q).1).2 ((mem_boundary_strip_iff q.1).1 hqX)
    rw [connectedComponentIn_boundary_strip hpX', connectedComponentIn_boundary_strip hqX']
      at hcomp
    have hx : (p.1.1 : ℝ) = q.1.1 := by
      have h1 : (wallMove B Z u p).1 ∈
          {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((wallMove B Z u q).1.1 : ℝ)} := by
        rw [← hcomp]
        rfl
      exact h1
    have hz : p.2 = q.2 := by
      have h2 : p.2 + u * Z p.1.1 p.2 = q.2 + u * Z q.1.1 q.2 := hheq
      rw [hx] at h2
      exact (hmonoZ _).injective h2
    refine h.2.2.2 p hp q hq hpb hqb ?_ hz
    rw [connectedComponentIn_boundary_strip hpX, connectedComponentIn_boundary_strip hqX, hx]

end Bigon

namespace BigonTriangle

variable {δ : ℝ} {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **From straight to collared, in the triangle.**  A stated tangle of the strip which is
straight near the boundary lines, none of whose ends lies at the removed point and whose ends on
the upper right edge are higher than its ends on the lower right edge, is isotopic to a collared
one through tangles none of whose ends crosses the removed point. -/
theorem exists_isCollaredParam_of_isStraightParam (hs : Bigon.IsStraightParam δ c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hX : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) endLocus c a)
    (hsep : ∀ e e' : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 →
      ((a e'.1 (endParam e'.2, 0)).1.1 : ℝ) = 1 → (a e.1 (endParam e.2, 0)).1.2 < 1 / 2 →
      1 / 2 < (a e'.1 (endParam e'.2, 0)).1.2 →
      (a e.1 (endParam e.2, 0)).2 < (a e'.1 (endParam e'.2, 0)).2)
    (σ : Fin m → Bool → ℤˣ) :
    ∃ (nL nD nU : ℕ) (F : (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (_ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (fun i => F ∘ c i) (fun j => F ∘ a j))
      (hX' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) endLocus (fun i => F ∘ c i) (fun j => F ∘ a j)),
      (StatedTangle.ofParam hX σ).IsotopicB (StatedTangle.ofParam hX' σ) ∧
        IsCollaredParam δ nL nD nU (fun i => F ∘ c i) (fun j => F ∘ a j) := by
  classical
  obtain ⟨NL, gL, τL, κL, hgL, hgLd, hτL, hL1, hL2⟩ := Bigon.exists_wallLevels h 0
  obtain ⟨NR, gR, τR, κR, hgR, hgRd, hτR, hR1, hR2⟩ := Bigon.exists_wallLevels h 1
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hgRmono : StrictMono gR := strictMono_of_deriv_pos hgRd
  -- the ends on the lower right edge have lower levels than those on the upper right edge
  have hlev : ∀ e e' : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 →
      ((a e'.1 (endParam e'.2, 0)).1.1 : ℝ) = 1 → (a e.1 (endParam e.2, 0)).1.2 < 1 / 2 →
      1 / 2 < (a e'.1 (endParam e'.2, 0)).1.2 → κR e < κR e' := by
    intro e e' he he' hy hy'
    have h1 := abs_le.1 ((hR1 e he).2 _ ⟨0, h0, rfl⟩).2
    have h2 := abs_le.1 ((hR1 e' he').2 _ ⟨0, h0, rfl⟩).2
    have h3 := hgRmono (hsep e e' he he' hy hy')
    have h4 : (κR e : ℝ) < κR e' + 1 := by linarith [h1.1, h2.2]
    have h5 : κR e ≤ κR e' := Nat.lt_succ_iff.1 (by exact_mod_cast h4)
    refine lt_of_le_of_ne h5 fun heq => ?_
    have hee := Bigon.eq_of_wallLevel_eq h hgRmono hgR.continuous hR1 hR2 he he' heq
    rw [hee] at hy
    linarith
  -- the number `d` of the ends on the lower right edge
  obtain ⟨d, hdN, hdlo, hdup⟩ : ∃ d : ℕ, d ≤ NR ∧
      (∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 →
        (a e.1 (endParam e.2, 0)).1.2 < 1 / 2 → κR e < d) ∧
      ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 →
        1 / 2 < (a e.1 (endParam e.2, 0)).1.2 → d ≤ κR e := by
    by_cases hU : ∃ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 ∧
        1 / 2 < (a e.1 (endParam e.2, 0)).1.2
    · let U : Set ℕ := {k | ∃ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 ∧
        1 / 2 < (a e.1 (endParam e.2, 0)).1.2 ∧ κR e = k}
      have hmemU : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 →
          1 / 2 < (a e.1 (endParam e.2, 0)).1.2 → κR e ∈ U := fun e he hy => ⟨e, he, hy, rfl⟩
      obtain ⟨e₁, he₁, hy₁⟩ := hU
      obtain ⟨e₀, he₀, hy₀, hk₀⟩ : sInf U ∈ U := Nat.sInf_mem ⟨κR e₁, hmemU e₁ he₁ hy₁⟩
      refine ⟨sInf U, ?_, fun e he hy => ?_, fun e he hy => Nat.sInf_le (hmemU e he hy)⟩
      · rw [← hk₀]
        exact (hR1 e₀ he₀).1.le
      · rw [← hk₀]
        exact hlev e e₀ he he₀ hy hy₀
    · exact ⟨NR, le_rfl, fun e he _ => (hR1 e he).1, fun e he hy => absurd ⟨e, he, hy⟩ hU⟩
  -- the wall move
  let B : ℝ → ℝ → ℝ := fun x z =>
    Bigon.cutLeft x * τL z + Bigon.cutRight x * (τR z + (1 - d))
  let Z : ℝ → ℝ → ℝ := fun x z =>
    Bigon.cutLeft x * (gL z - z) + Bigon.cutRight x * (gR z - z)
  have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2 :=
    ((Bigon.contDiff_cutLeft.comp contDiff_fst).mul (hτL.comp contDiff_snd)).add
      ((Bigon.contDiff_cutRight.comp contDiff_fst).mul
        ((hτR.comp contDiff_snd).add contDiff_const))
  have hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2 :=
    ((Bigon.contDiff_cutLeft.comp contDiff_fst).mul
      ((hgL.comp contDiff_snd).sub contDiff_snd)).add
      ((Bigon.contDiff_cutRight.comp contDiff_fst).mul
        ((hgR.comp contDiff_snd).sub contDiff_snd))
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x z, 0 < deriv (fun z' => z' + u * Z x z') z :=
    fun u hu x z => Bigon.deriv_wallHeight_pos hgL hgR hgLd hgRd hu x z
  have hmonoZ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, StrictMono fun z => z + u * Z x z :=
    fun u hu x => strictMono_of_deriv_pos (hpos u hu x)
  -- over the collars the wall move is the shift by `τ` and the change of heights by `g`
  have hFL : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ≤ 1 / 4 →
      Bigon.wallMove B Z 1 p = ((p.1.1, p.1.2 + τL p.2), gL p.2) := by
    intro p hp
    have e1 : B p.1.1 p.2 = τL p.2 := by
      show Bigon.cutLeft p.1.1 * τL p.2 + Bigon.cutRight p.1.1 * (τR p.2 + (1 - d)) = _
      rw [Bigon.cutLeft_of_le hp, Bigon.cutRight_of_le (by linarith), one_mul, zero_mul,
        add_zero]
    have e2 : Z p.1.1 p.2 = gL p.2 - p.2 := by
      show Bigon.cutLeft p.1.1 * (gL p.2 - p.2) + Bigon.cutRight p.1.1 * (gR p.2 - p.2) = _
      rw [Bigon.cutLeft_of_le hp, Bigon.cutRight_of_le (by linarith), one_mul, zero_mul,
        add_zero]
    show ((p.1.1, p.1.2 + 1 * B p.1.1 p.2), p.2 + 1 * Z p.1.1 p.2) = _
    rw [e1, e2, one_mul, one_mul, add_sub_cancel]
  have hFR : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 3 / 4 ≤ (p.1.1 : ℝ) →
      Bigon.wallMove B Z 1 p = ((p.1.1, p.1.2 + (τR p.2 + (1 - d))), gR p.2) := by
    intro p hp
    have e1 : B p.1.1 p.2 = τR p.2 + (1 - d) := by
      show Bigon.cutLeft p.1.1 * τL p.2 + Bigon.cutRight p.1.1 * (τR p.2 + (1 - d)) = _
      rw [Bigon.cutLeft_of_ge (by linarith), Bigon.cutRight_of_ge hp, one_mul, zero_mul,
        zero_add]
    have e2 : Z p.1.1 p.2 = gR p.2 - p.2 := by
      show Bigon.cutLeft p.1.1 * (gL p.2 - p.2) + Bigon.cutRight p.1.1 * (gR p.2 - p.2) = _
      rw [Bigon.cutLeft_of_ge (by linarith), Bigon.cutRight_of_ge hp, one_mul, zero_mul,
        zero_add]
    show ((p.1.1, p.1.2 + 1 * B p.1.1 p.2), p.2 + 1 * Z p.1.1 p.2) = _
    rw [e1, e2, one_mul, one_mul, add_sub_cancel]
  -- the shift is constant along every end
  have hendB : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      B (a e.1 (endParam e.2, s)).1.1 (a e.1 (endParam e.2, s)).2 =
        B (a e.1 (endParam e.2, 0)).1.1 (a e.1 (endParam e.2, 0)).2 := by
    intro e s hs'
    have h1 := h.2.1 e.1 _ (endParam_mem e.2) s hs'
    have hx : ((a e.1 (endParam e.2, s)).1.1 : ℝ) = (a e.1 (endParam e.2, 0)).1.1 := by
      rw [h1.2]
    have hy : (a e.1 (endParam e.2, s)).1.2 = (a e.1 (endParam e.2, 0)).1.2 := by rw [h1.2]
    have hps : a e.1 (endParam e.2, s) ∈ endSegment a e := ⟨s, hs', rfl⟩
    have hp0 : a e.1 (endParam e.2, 0) ∈ endSegment a e := ⟨0, h0, rfl⟩
    show Bigon.cutLeft _ * τL _ + Bigon.cutRight _ * (τR _ + (1 - d)) =
      Bigon.cutLeft _ * τL _ + Bigon.cutRight _ * (τR _ + (1 - d))
    rw [hx]
    rcases (mem_boundary_strip_iff _).1 (h.2.1 e.1 _ (endParam_mem e.2) 0 h0).1 with hw | hw
    · have e1 := ((hL1 e hw).2 _ hps).1
      have e2 := ((hL1 e hw).2 _ hp0).1
      rw [hw, Bigon.cutRight_of_le (by norm_num), zero_mul, zero_mul, add_zero, add_zero]
      congr 1
      linarith
    · have e1 := ((hR1 e hw).2 _ hps).1
      have e2 := ((hR1 e hw).2 _ hp0).1
      rw [hw, Bigon.cutLeft_of_ge (by norm_num), zero_mul, zero_mul, zero_add, zero_add]
      congr 2
      linarith
  -- the wall move carries the tangle to tangles of the strip at all times
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i => Bigon.wallMove B Z u ∘ c i) (fun j => Bigon.wallMove B Z u ∘ a j) :=
    fun u hu => Bigon.IsTangleParam.comp_wallMove h hB hZ (hpos u hu) hendB
  -- no end crosses the removed point
  have hTX : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) endLocus
      (fun i => Bigon.wallMove B Z u ∘ c i) (fun j => Bigon.wallMove B Z u ∘ a j) := by
    intro u hu
    refine (hT u hu).mono endLocus_subset_boundary fun j t ht =>
      ⟨((hT u hu).2.1 j t ht 0 h0).1, (mem_surface_iff _).2 fun hx => ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = endParam b := by
      rcases ht with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hx' : ((a j (endParam b, 0)).1.1 : ℝ) = 1 := hx
    have hne := (mem_surface_iff _).1 (hX.2.1 j _ ht 0 h0).1.2 hx'
    have hκ := ((hR1 (j, b) hx').2 _ ⟨0, h0, rfl⟩).1
    have hτ : τR (a j (endParam b, 0)).2 = κR (j, b) - (a j (endParam b, 0)).1.2 := by
      linarith
    have hBv : B (a j (endParam b, 0)).1.1 (a j (endParam b, 0)).2 =
        κR (j, b) - (a j (endParam b, 0)).1.2 + (1 - d) := by
      show Bigon.cutLeft _ * τL _ + Bigon.cutRight _ * (τR _ + (1 - d)) = _
      rw [hx', Bigon.cutLeft_of_ge (by norm_num), Bigon.cutRight_of_ge (by norm_num), zero_mul,
        zero_add, one_mul, hτ]
    show (a j (endParam b, 0)).1.2 +
      u * B (a j (endParam b, 0)).1.1 (a j (endParam b, 0)).2 ≠ 1 / 2
    rw [hBv]
    rcases lt_or_gt_of_ne hne with hy | hy
    · have hd : (κR (j, b) : ℝ) + 1 ≤ d := by exact_mod_cast hdlo (j, b) hx' hy
      refine ne_of_lt ?_
      rcases hu.1.eq_or_lt with rfl | hu0
      · rw [zero_mul, add_zero]
        exact hy
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hy.le),
          mul_nonneg hu0.le (sub_nonneg.2 hd)]
    · have hd : (d : ℝ) ≤ κR (j, b) := by exact_mod_cast hdup (j, b) hx' hy
      refine ne_of_gt ?_
      rcases hu.1.eq_or_lt with rfl | hu0
      · rw [zero_mul, add_zero]
        exact hy
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hy.le),
          mul_nonneg hu0.le (sub_nonneg.2 hd)]
  refine ⟨NL, d, NR - d, Bigon.wallMove B Z 1, hT 1 h11, hTX 1 h11,
    hX.isotopicB_comp (Bigon.contMDiff_wallMove hB hZ) (Bigon.wallMove_zero B Z) hTX σ,
    hs.pos, by linarith [hs.le], fun q hq => ?_, fun q hq => ?_, fun j p hp hcase => ?_⟩
  · rw [TangleStack.bandSystemSet_comp]
    exact Bigon.mem_image_iff_of_wallLevels (w := ⟨0, left_mem_Icc.2 zero_le_one⟩) (D := Iic δ)
      (F := Bigon.wallMove B Z 1) h (Or.inl rfl) hL1 hL2 hs.left (fun _ => rfl)
      (fun p hp => hFL p (le_trans hp hs.le)) hq
  · -- the wall move followed by the translation by `d - 1` along the boundary lines
    rw [TangleStack.bandSystemSet_comp]
    let T : (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ := fun p =>
      ((p.1.1, p.1.2 - (1 - d)), p.2)
    have hTinj : Injective T := by
      rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩ hpq
      simp only [T, Prod.mk.injEq, sub_left_inj] at hpq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpq
      rfl
    have hTF : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ∈ Ici (1 - δ) →
        (T ∘ Bigon.wallMove B Z 1) p = ((p.1.1, p.1.2 + τR p.2), gR p.2) := by
      intro p hp
      have hp' : 3 / 4 ≤ (p.1.1 : ℝ) := by
        have := hs.le
        have : 1 - δ ≤ (p.1.1 : ℝ) := hp
        linarith
      show T (Bigon.wallMove B Z 1 p) = _
      rw [hFR p hp']
      refine Prod.ext (Prod.ext rfl ?_) rfl
      show p.1.2 + (τR p.2 + (1 - d)) - (1 - d) = p.1.2 + τR p.2
      ring
    have key := Bigon.mem_image_iff_of_wallLevels (w := ⟨1, right_mem_Icc.2 zero_le_one⟩)
      (D := Ici (1 - δ)) (F := T ∘ Bigon.wallMove B Z 1) h (Or.inr rfl) hR1 hR2 hs.right
      (fun _ => rfl) hTF (q := T q) hq
    rw [image_comp, hTinj.mem_set_image] at key
    rw [key, Nat.add_sub_cancel' hdN]
    refine exists_congr fun k => and_congr_right fun _ => and_congr_left' ?_
    show q.1.2 - (1 - d) = k ↔ q.1.2 = (k : ℝ) + 1 - d
    constructor <;> intro hh <;> linarith
  · have hcase' : (0 < ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) ≤ δ) ∨
        (1 - δ ≤ ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) < 1) := hcase
    obtain ⟨hv1, hv2, hv3⟩ := hs.vertical j p hp hcase'
    have hxs : ∀ s ∈ Icc (-1 : ℝ) 1, ((a j (p.1, s)).1.1 : ℝ) = (a j p).1.1 := fun s hs' => by
      rw [hv1 s hs']
    refine ⟨fun s hs' => ?_, fun s hs' s' hs'' hlt => ?_, hv3⟩
    · have hτ : B (a j (p.1, s)).1.1 (a j (p.1, s)).2 = B (a j p).1.1 (a j p).2 := by
        show Bigon.cutLeft _ * τL _ + Bigon.cutRight _ * (τR _ + (1 - d)) =
          Bigon.cutLeft _ * τL _ + Bigon.cutRight _ * (τR _ + (1 - d))
        rw [hxs s hs']
        rcases hcase' with ⟨-, hle⟩ | ⟨hge, -⟩
        · have e1 := Bigon.shift_eq_of_wallLevels (w := ⟨0, left_mem_Icc.2 zero_le_one⟩)
            (D := Iic δ) h (Or.inl rfl) hL1 hs.left hp.1 (z₀ := (a j p).1) hle hv1 hs' hp.2
          rw [Bigon.cutRight_of_le (by have := hs.le; linarith), zero_mul, zero_mul, add_zero,
            add_zero, e1]
        · have e1 := Bigon.shift_eq_of_wallLevels (w := ⟨1, right_mem_Icc.2 zero_le_one⟩)
            (D := Ici (1 - δ)) h (Or.inr rfl) hR1 hs.right hp.1 (z₀ := (a j p).1) hge hv1 hs'
            hp.2
          rw [Bigon.cutLeft_of_ge (by have := hs.le; linarith), zero_mul, zero_mul, zero_add,
            zero_add, e1]
      show ((a j (p.1, s)).1.1, (a j (p.1, s)).1.2 +
          1 * B (a j (p.1, s)).1.1 (a j (p.1, s)).2) =
        ((a j p).1.1, (a j p).1.2 + 1 * B (a j p).1.1 (a j p).2)
      rw [hτ, hv1 s hs']
    · have hh := hv2 hs' hs'' hlt
      show (a j (p.1, s)).2 + 1 * Z (a j (p.1, s)).1.1 _ <
        (a j (p.1, s')).2 + 1 * Z (a j (p.1, s')).1.1 _
      rw [hxs s hs', hxs s' hs'']
      exact hmonoZ 1 h11 _ hh

end BigonTriangle

end Skein
