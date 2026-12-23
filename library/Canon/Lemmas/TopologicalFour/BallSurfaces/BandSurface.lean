/-
The saddle cobordism of a band between two parallel straight strands of a knot.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.TopologicalFour.BallSurfaces.BandProfile
import Canon.Lemmas.TopologicalFour.BallSurfaces.LevelSurface

/-!
# The saddle of a band

A knot with two antiparallel straight horizontal strands `x = ± c` over the square, and nothing
else there, is joined by the surface that is the cylinder over the knot outside the square and the
level surface `x₂ = 0`, `x₀² = c² π (q² + κ t)` over it.  Its top is any link with the points of the
level at the end, directed as the knot outside and as the level curves inside.

## Main definitions

* `TopologicalFour.BallSurfaces.IsBandPair`: the two strands.
* `TopologicalFour.BallSurfaces.IsBandTop`: the links at the top of the band.
* `TopologicalFour.BallSurfaces.bandCarrier`: the surface.

## Main results

* `TopologicalFour.BallSurfaces.exists_bandCobordism`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Knot (saddlePlaneIncl saddlePlaneCoord IsPositiveChart wedge collarCoframe)

noncomputable section

namespace TopologicalFour.BallSurfaces

/-- A point of space in coordinates. -/
abbrev point (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x, y, z]

/-- The knot `L` runs over the window `|x| ≤ 1`, `|y| ≤ 3 / 2` along two antiparallel straight
strands at the height `0`: upwards along `x = c` around the parameter `α`, at the speed `v`, and
downwards along `x = -c` around the parameter `β`, at the speed `w`; no other point of the knot is
over the window. -/
structure IsBandPair (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (c α β v w : ℝ) :
    Prop where
  /-- The strands are apart. -/
  c_pos : 0 < c
  /-- The strands are in the square. -/
  c_lt : c < 1
  /-- The first speed is positive. -/
  v_pos : 0 < v
  /-- The second speed is positive. -/
  w_pos : 0 < w
  /-- The first strand. -/
  first : ∀ s, |v * s| ≤ 3 / 2 → L 0 (α + s) = point c (v * s) 0
  /-- The second strand. -/
  second : ∀ s, |w * s| ≤ 3 / 2 → L 0 (β + s) = point (-c) (-(w * s)) 0
  /-- Nothing else is over the window. -/
  window : ∀ x ∈ L.carrier, |x 0| ≤ 1 → |x 1| ≤ 3 / 2 → x 2 = 0 ∧ |x 0| = c
  /-- The second strand comes after the first. -/
  first_lt : α + 3 / 2 / v ≤ β - 3 / 2 / w
  /-- The first strand comes again after the second. -/
  second_lt : β + 3 / 2 / w ≤ α + 2 * Real.pi - 3 / 2 / v

/-- The function of the band, whose zero set is the surface over the square. -/
def bandFun (c : ℝ) (P : ℝ × ℝ × ℝ) : ℝ := P.1 ^ 2 - c ^ 2 * bandLevel P.2.1 P.2.2

/-- The field `(c² ∂π/∂q, 2 x, 0)`, tangent to the levels of the band. -/
def levelField (c : ℝ) (P : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point (c ^ 2 * deriv (fun q => bandLevel q P.2.2) P.2.1) (2 * P.1) 0

/-- The points at the time `t` of the band on the knot `L`. -/
def bandCarrier (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | (p.1 ∈ L.carrier ∧ (1 ≤ |p.1 0| ∨ 3 / 5 ≤ |p.1 1|)) ∨
    (p.1 2 = 0 ∧ bandFun c (saddlePlaneCoord p) = 0 ∧ |p.1 1| ≤ 3 / 5)}

/-- The link `L'` is the top of the band on `L`: it has the points of the band at the time `1`,
runs as `L` outside the square and along the field of the band inside it. -/
structure IsBandTop (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (c : ℝ) {n : ℕ}
    (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop where
  /-- The points. -/
  mem_carrier : ∀ x, x ∈ L'.carrier ↔ (x, (1 : ℝ)) ∈ bandCarrier L c
  /-- The direction outside. -/
  outside : ∀ i s θ, L' i s = L 0 θ → (c < |L' i s 0| ∨ 3 / 5 < |L' i s 1|) →
    ∃ a : ℝ, 0 < a ∧ deriv (L' i) s = a • deriv (L 0) θ
  /-- The direction inside. -/
  inside : ∀ i s, |L' i s 0| < 1 → |L' i s 1| < 1 →
    ∃ a : ℝ, 0 < a ∧ deriv (L' i) s = a • levelField c (L' i s 0, L' i s 1, 1)

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {c α β v w : ℝ}

theorem mem_carrier_iff {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {x : EuclideanSpace ℝ (Fin 3)} : x ∈ L.carrier ↔ ∃ i t, L i t = x := by
  simp [Knot.Link.carrier]

theorem contDiff_bandFun (c : ℝ) : ContDiff ℝ ∞ (bandFun c) :=
  (contDiff_fst.pow 2).sub (contDiff_const.mul (contDiff_bandLevel.comp contDiff_snd))

theorem abs_le_of_bandFun_eq_zero {P : ℝ × ℝ × ℝ} (hc : 0 < c) (h : bandFun c P = 0) :
    |P.1| ≤ c := by
  rw [bandFun, sub_eq_zero] at h
  have h1 := bandLevel_le_one P.2.1 P.2.2
  exact abs_le_of_sq_le_sq (by nlinarith) hc.le

theorem abs_eq_of_level_eq_one {P : ℝ × ℝ × ℝ} (hc : 0 < c) (h : bandFun c P = 0)
    (h1 : bandLevel P.2.1 P.2.2 = 1) : |P.1| = c := by
  rw [bandFun, h1, mul_one, sub_eq_zero] at h
  rw [← abs_of_pos hc]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h

namespace IsBandPair

/-- The points `(± c, q, 0)` of the window lie on the knot. -/
theorem mem_carrier (hL : IsBandPair L c α β v w) {x : EuclideanSpace ℝ (Fin 3)}
    (h1 : |x 1| ≤ 3 / 2) (h2 : x 2 = 0) (h0 : |x 0| = c) : x ∈ L.carrier := by
  rcases (abs_eq hL.c_pos.le).1 h0 with h | h
  · refine (mem_carrier_iff L).2 ⟨0, α + x 1 / v, ?_⟩
    rw [hL.first _ (by rwa [mul_div_cancel₀ _ hL.v_pos.ne']), mul_div_cancel₀ _ hL.v_pos.ne']
    ext i
    fin_cases i <;> simp [h, h2]
  · refine (mem_carrier_iff L).2 ⟨0, β + -x 1 / w, ?_⟩
    rw [hL.second _ (by rwa [mul_div_cancel₀ _ hL.w_pos.ne', abs_neg]),
      mul_div_cancel₀ _ hL.w_pos.ne', neg_neg]
    ext i
    fin_cases i <;> simp [h, h2]

/-- Over the open square the surface is the level surface. -/
theorem mem_bandCarrier_iff_of_inside (hL : IsBandPair L c α β v w)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (h0 : |p.1 0| < 1) (h1 : |p.1 1| < 1) :
    p ∈ bandCarrier L c ↔ p.1 2 = 0 ∧ bandFun c (saddlePlaneCoord p) = 0 := by
  constructor
  · rintro (⟨hp, h | h⟩ | ⟨h2, hH, -⟩)
    · linarith
    · obtain ⟨h2, hc'⟩ := hL.window _ hp h0.le (by linarith)
      refine ⟨h2, ?_⟩
      show p.1 0 ^ 2 - c ^ 2 * bandLevel (p.1 1) p.2 = 0
      rw [bandLevel_of_le_sq (by nlinarith [sq_abs (p.1 1)]), ← sq_abs (p.1 0), hc']
      ring
    · exact ⟨h2, hH⟩
  · rintro ⟨h2, hH⟩
    rcases le_or_gt |p.1 1| (3 / 5) with h | h
    · exact Or.inr ⟨h2, hH, h⟩
    · exact Or.inl ⟨hL.mem_carrier (by linarith) h2
        (abs_eq_of_level_eq_one (P := saddlePlaneCoord p) hL.c_pos hH
          (bandLevel_of_le_sq (show 5 / 16 ≤ (p.1 1) ^ 2 by nlinarith [sq_abs (p.1 1)]) p.2)),
        Or.inr h.le⟩

/-- Away from the middle of the square the surface is the cylinder over the knot. -/
theorem mem_bandCarrier_iff_of_outside (hL : IsBandPair L c α β v w)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (h : c < |p.1 0| ∨ 3 / 5 < |p.1 1|) :
    p ∈ bandCarrier L c ↔ p.1 ∈ L.carrier := by
  constructor
  · rintro (⟨hp, -⟩ | ⟨-, hH, h1⟩)
    · exact hp
    · exact absurd h (not_or.2 ⟨not_lt.2 (abs_le_of_bandFun_eq_zero
        (P := saddlePlaneCoord p) hL.c_pos hH), not_lt.2 h1⟩)
  · intro hp
    rcases lt_or_ge |p.1 1| (3 / 5) with h1 | h1
    · refine Or.inl ⟨hp, Or.inl ?_⟩
      by_contra hcon
      obtain ⟨-, hc'⟩ := hL.window _ hp (not_le.1 hcon).le (by linarith)
      rcases h with h | h <;> linarith
    · exact Or.inl ⟨hp, Or.inr h1⟩

/-- Up to the time `1 / 4` the surface is the cylinder over the knot. -/
theorem mem_bandCarrier_iff_of_le (hL : IsBandPair L c α β v w) (x : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : t ≤ 1 / 4) : (x, t) ∈ bandCarrier L c ↔ x ∈ L.carrier := by
  rcases lt_or_ge |x 0| 1 with h0 | h0
  · rcases lt_or_ge |x 1| 1 with h1 | h1
    · rw [hL.mem_bandCarrier_iff_of_inside (p := (x, t)) h0 h1]
      constructor
      · rintro ⟨h2, hH⟩
        exact hL.mem_carrier (by linarith) h2 (abs_eq_of_level_eq_one
          (P := saddlePlaneCoord (x, t)) hL.c_pos hH (bandLevel_of_le _ ht))
      · intro hx
        obtain ⟨h2, hc'⟩ := hL.window x hx h0.le (by linarith)
        refine ⟨h2, ?_⟩
        show x 0 ^ 2 - c ^ 2 * bandLevel (x 1) t = 0
        rw [bandLevel_of_le _ ht, ← sq_abs (x 0), hc']
        ring
    · exact hL.mem_bandCarrier_iff_of_outside (p := (x, t)) (Or.inr (by linarith))
  · exact hL.mem_bandCarrier_iff_of_outside (p := (x, t)) (Or.inl (hL.c_lt.trans_le h0))

/-- The velocity of the knot on the strands is a positive multiple of `(0, 2 x, 0)`. -/
theorem exists_deriv_eq (hL : IsBandPair L c α β v w) {θ : ℝ} (h0 : |L 0 θ 0| ≤ 1)
    (h1 : |L 0 θ 1| < 3 / 2) : ∃ a : ℝ, 0 < a ∧ deriv (L 0) θ = a • point 0 (2 * L 0 θ 0) 0 := by
  obtain ⟨h2, hc'⟩ := hL.window _ ((mem_carrier_iff L).2 ⟨0, θ, rfl⟩) h0 h1.le
  have key : ∀ (γ u e : ℝ), 0 < u → e ^ 2 = 1 →
      (∀ s, |u * s| ≤ 3 / 2 → L 0 (γ + s) = point (e * c) (e * (u * s)) 0) →
      L 0 θ 0 = e * c → ∃ a : ℝ, 0 < a ∧ deriv (L 0) θ = a • point 0 (2 * L 0 θ 0) 0 := by
    intro γ u e hu he hseg hx
    have hs : |u * (e * L 0 θ 1 / u)| < 3 / 2 := by
      rw [mul_div_cancel₀ _ hu.ne', abs_mul]
      rcases sq_eq_one_iff.1 he with h | h <;> simpa [h] using h1
    have heq : L 0 (γ + e * L 0 θ 1 / u) = L 0 θ := by
      rw [hseg _ hs.le, mul_div_cancel₀ _ hu.ne', ← mul_assoc, ← sq, he, one_mul]
      ext i
      fin_cases i <;> simp [hx, h2]
    rw [← L.deriv_eq_of_apply_eq heq]
    have hev : L 0 =ᶠ[𝓝 (γ + e * L 0 θ 1 / u)] fun θ' => point (e * c) (e * (u * (θ' - γ))) 0 := by
      have hopen : {θ' | |u * (θ' - γ)| < 3 / 2} ∈ 𝓝 (γ + e * L 0 θ 1 / u) :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hs)
      filter_upwards [hopen] with θ' hθ'
      rw [← hseg (θ' - γ) (le_of_lt hθ'), add_sub_cancel]
    have hd : HasDerivAt (fun θ' => point (e * c) (e * (u * (θ' - γ))) 0) (point 0 (e * u) 0)
        (γ + e * L 0 θ 1 / u) := by
      have hE : (fun θ' => point (e * c) (e * (u * (θ' - γ))) 0) = fun θ' =>
          point (e * c) (-(e * (u * γ))) 0 + θ' • point 0 (e * u) 0 := by
        funext θ'
        ext i
        fin_cases i <;> simp
        ring
      rw [hE]
      simpa using ((hasDerivAt_id' (γ + e * L 0 θ 1 / u)).smul_const (point 0 (e * u) 0)).const_add
        (point (e * c) (-(e * (u * γ))) 0)
    rw [hev.deriv_eq, hd.deriv, hx]
    refine ⟨u / (2 * c), div_pos hu (by linarith [hL.c_pos]), ?_⟩
    ext i
    have := hL.c_pos.ne'
    fin_cases i <;> simp [point]
    field_simp
  rcases (abs_eq hL.c_pos.le).1 hc' with h | h
  · exact key α v 1 hL.v_pos (one_pow 2) (fun s hs => by simpa using hL.first s hs)
      (by simpa using h)
  · exact key β w (-1) hL.w_pos (by norm_num) (fun s hs => by simpa using hL.second s hs)
      (by simpa using h)

end IsBandPair

/-! ### The derivatives of the function of the band -/

theorem fderiv_bandFun_fst (c : ℝ) (P : ℝ × ℝ × ℝ) :
    fderiv ℝ (bandFun c) P (1, 0, 0) = 2 * P.1 := by
  have hg : HasFDerivAt (bandFun c) (fderiv ℝ (bandFun c) P) P :=
    ((contDiff_bandFun c).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc : HasDerivAt (fun a : ℝ => ((a, P.2) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) P.1 :=
    (hasDerivAt_id' P.1).prodMk (hasDerivAt_const P.1 P.2)
  have h : HasDerivAt (fun a : ℝ => a ^ 2 - c ^ 2 * bandLevel P.2.1 P.2.2) (2 * P.1) P.1 := by
    simpa using (hasDerivAt_pow 2 P.1).sub_const (c ^ 2 * bandLevel P.2.1 P.2.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => ((a, P.2) : ℝ × ℝ × ℝ)) P.1 hg hc).unique h

theorem fderiv_bandFun_snd (c : ℝ) (P : ℝ × ℝ × ℝ) :
    fderiv ℝ (bandFun c) P (0, 1, 0) = -(c ^ 2 * deriv (fun q => bandLevel q P.2.2) P.2.1) := by
  have hg : HasFDerivAt (bandFun c) (fderiv ℝ (bandFun c) P) P :=
    ((contDiff_bandFun c).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc : HasDerivAt (fun b : ℝ => ((P.1, b, P.2.2) : ℝ × ℝ × ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ))
      P.2.1 :=
    (hasDerivAt_const P.2.1 P.1).prodMk
      ((hasDerivAt_id' P.2.1).prodMk (hasDerivAt_const P.2.1 P.2.2))
  have hd : HasDerivAt (fun q => bandLevel q P.2.2) (deriv (fun q => bandLevel q P.2.2) P.2.1)
      P.2.1 :=
    ((contDiff_bandLevel.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp)).differentiableAt.hasDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (f := fun b : ℝ => ((P.1, b, P.2.2) : ℝ × ℝ × ℝ)) P.2.1
    hg hc).unique ((hd.const_mul (c ^ 2)).const_sub (P.1 ^ 2))

theorem fderiv_bandFun_thd (c : ℝ) (P : ℝ × ℝ × ℝ) :
    fderiv ℝ (bandFun c) P (0, 0, 1) = -(c ^ 2 * deriv (fun t => bandLevel P.2.1 t) P.2.2) := by
  have hg : HasFDerivAt (bandFun c) (fderiv ℝ (bandFun c) P) P :=
    ((contDiff_bandFun c).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc : HasDerivAt (fun b : ℝ => ((P.1, P.2.1, b) : ℝ × ℝ × ℝ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      P.2.2 :=
    (hasDerivAt_const P.2.2 P.1).prodMk
      ((hasDerivAt_const P.2.2 P.2.1).prodMk (hasDerivAt_id' P.2.2))
  have hd : HasDerivAt (fun t => bandLevel P.2.1 t) (deriv (fun t => bandLevel P.2.1 t) P.2.2)
      P.2.2 :=
    ((contDiff_bandLevel.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).differentiableAt.hasDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (f := fun b : ℝ => ((P.1, P.2.1, b) : ℝ × ℝ × ℝ)) P.2.2
    hg hc).unique ((hd.const_mul (c ^ 2)).const_sub (P.1 ^ 2))

/-- Where the level is constantly `1` nearby, its derivative along `q` vanishes. -/
theorem deriv_bandLevel_eq_zero {q t : ℝ} (h : 1 / 4 < q ^ 2 + bandShift t) :
    deriv (fun q => bandLevel q t) q = 0 := by
  have hc : (fun q => bandLevel q t) =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)).mem_nhds
      h] with q' hq'
    exact bandShape_of_ge (le_of_lt hq')
  rw [hc.deriv_eq, deriv_const]

/-- Near the middle of the band the level falls at the rate `2` in the time. -/
theorem deriv_bandLevel_snd {q t : ℝ} (hq : |q| < 1 / 8) (ht : |t - 1 / 2| < 1 / 16) :
    deriv (fun t => bandLevel q t) t = -2 := by
  have hq2 : q ^ 2 < 1 / 64 := by nlinarith [sq_abs q, abs_nonneg q]
  have hc : (fun t => bandLevel q t) =ᶠ[𝓝 t] fun t' => 4 * (q ^ 2 + (1 / 2 - t') / 2) := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun t' : ℝ => |t' - 1 / 2|)
      continuous_const).mem_nhds ht] with t' ht'
    obtain ⟨a, b⟩ := abs_lt.1 (show |t' - 1 / 2| < 1 / 16 from ht')
    rw [bandLevel, bandShift_of_mem (by linarith) (by linarith), bandShape_of_le (by linarith)]
  rw [hc.deriv_eq]
  have h : HasDerivAt (fun t' : ℝ => 4 * (q ^ 2 + (1 / 2 - t') / 2)) (4 * (-1 / 2)) t :=
    (((((hasDerivAt_id' t).const_sub (1 / 2)).div_const 2)).const_add (q ^ 2)).const_mul 4
  rw [h.deriv]
  norm_num

/-- Off the middle of the band the gradient of the function has a horizontal part. -/
theorem sq_add_sq_pos {P : ℝ × ℝ × ℝ} (hc : 0 < c) (h0 : bandFun c P = 0)
    (hN : ¬ (|P.2.1| < 1 / 8 ∧ |P.2.2 - 1 / 2| < 1 / 16)) :
    0 < (2 * P.1) ^ 2 + (c ^ 2 * deriv (fun q => bandLevel q P.2.2) P.2.1) ^ 2 := by
  rcases eq_or_ne P.1 0 with hx | hx
  · have hl : bandLevel P.2.1 P.2.2 = 0 := by
      rw [bandFun, hx] at h0
      simpa [hc.ne'] using h0
    have hu : P.2.1 ^ 2 + bandShift P.2.2 = 0 := bandShape_eq_zero_iff.1 hl
    have hq : P.2.1 ≠ 0 := by
      intro hq
      rw [hq] at hu
      exact hN ⟨by norm_num [hq], by
        rw [(bandShift_eq_zero_iff (t := P.2.2)).1 (by linarith)]
        norm_num⟩
    have hev : (fun q => bandLevel q P.2.2) =ᶠ[𝓝 P.2.1] fun q => 4 * (q ^ 2 + bandShift P.2.2) := by
      filter_upwards [(isOpen_lt ((continuous_pow 2).add continuous_const)
        continuous_const).mem_nhds (show P.2.1 ^ 2 + bandShift P.2.2 < 1 / 8 by rw [hu]; norm_num)]
        with q hq'
      exact bandShape_of_le (le_of_lt hq')
    have hd : HasDerivAt (fun q => 4 * (q ^ 2 + bandShift P.2.2)) (4 * (2 * P.2.1)) P.2.1 := by
      simpa using (((hasDerivAt_pow 2 P.2.1).add_const (bandShift P.2.2)).const_mul 4)
    rw [hev.deriv_eq, hd.deriv]
    positivity
  · have : 0 < (2 * P.1) ^ 2 := by positivity
    positivity

/-! ### The pair of forms -/

/-- The pair of forms of the band, from velocity fields of its two ends. -/
def bandCoframe (c : ℝ) (vB vT : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) := by
  classical
  exact if p.2 < 1 / 4 then collarCoframe (vB p.1)
    else if 5 / 8 < p.2 then collarCoframe (vT p.1)
    else if |p.1 0| ≤ c ∧ |p.1 1| ≤ 3 / 5 then
      if |p.1 1| < 1 / 8 ∧ |p.2 - 1 / 2| < 1 / 16 then
        ((EuclideanSpace.proj (0 : Fin 3)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ),
          (EuclideanSpace.proj (1 : Fin 3)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
      else collarCoframe (levelField c (saddlePlaneCoord p))
    else collarCoframe (vB p.1)

/-- A collar along a positive multiple of the field of the band is positive on the oriented
tangent pairs. -/
theorem wedge_collarCoframe_levelField_pos {Q u w : ℝ × ℝ × ℝ} {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (h : IsOrientedBy (bandFun c) Q u w s)
    (hg : 0 < (2 * Q.1) ^ 2 + (c ^ 2 * deriv (fun q => bandLevel q Q.2.2) Q.2.1) ^ 2) :
    0 < wedge (collarCoframe (a • levelField c Q)) (saddlePlaneIncl u) (saddlePlaneIncl w) := by
  obtain ⟨h1, h2, -⟩ := h
  rw [fderiv_bandFun_fst] at h1
  rw [fderiv_bandFun_snd] at h2
  set d := c ^ 2 * deriv (fun q => bandLevel q Q.2.2) Q.2.1 with hd
  have hin : ∀ r : ℝ × ℝ × ℝ,
      ⟪a • levelField c Q, (saddlePlaneIncl r).1⟫ = a * (d * r.1 + 2 * Q.1 * r.2.1) := by
    intro r
    simp [levelField, point, PiLp.inner_apply, Fin.sum_univ_three, hd]
    ring
  have e : wedge (collarCoframe (a • levelField c Q)) (saddlePlaneIncl u) (saddlePlaneIncl w) =
      a * s * ((2 * Q.1) ^ 2 + d ^ 2) := by
    rw [Knot.wedge_apply, Knot.collarCoframe_eq]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, Knot.saddlePlaneIncl_snd, hin]
    linear_combination (a * (2 * Q.1)) * h1 - (a * d) * h2
  rw [e]
  positivity

/-- Outside the middle of the square the pair of forms is positive on the cylinder. -/
theorem wedge_bandCoframe_pos_outside (hL : IsBandPair L c α β v w) {n : ℕ}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL' : IsBandTop L c L')
    {vB vT : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hvB : ∀ i s, vB (L i s) = deriv (L i) s) (hvT : ∀ i s, vT (L' i s) = deriv (L' i) s)
    {θ t : ℝ} (h : c < |L 0 θ 0| ∨ 3 / 5 < |L 0 θ 1|) :
    0 < wedge (bandCoframe c vB vT (L 0 θ, t)) (deriv (L 0) θ, 0) (0, 1) := by
  have hne : deriv (L 0) θ ≠ 0 := L.deriv_ne_zero 0 θ
  have hbot := Knot.wedge_collarCoframe_pos hne
  rw [← hvB] at hbot
  rw [bandCoframe]
  rcases lt_or_ge t (1 / 4) with ht | ht
  · rw [if_pos ht, ← hvB]
    exact hbot
  rw [if_neg (not_lt.2 ht)]
  rcases lt_or_ge (5 / 8) t with ht' | ht'
  · rw [if_pos ht']
    have hmem : (L 0 θ, (1 : ℝ)) ∈ bandCarrier L c :=
      (hL.mem_bandCarrier_iff_of_outside (p := (L 0 θ, 1)) h).2 ((mem_carrier_iff L).2 ⟨0, θ, rfl⟩)
    obtain ⟨i, s, hs⟩ := (mem_carrier_iff L').1 ((hL'.mem_carrier _).2 hmem)
    obtain ⟨a, ha, had⟩ := hL'.outside i s θ hs (by rwa [hs])
    rw [← hs, hvT, had]
    have e : wedge (collarCoframe (a • deriv (L 0) θ)) (deriv (L 0) θ, (0 : ℝ))
        ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) = a * ‖deriv (L 0) θ‖ ^ 2 := by
      simp [Knot.wedge_apply, collarCoframe]
    rw [e]
    positivity
  · rw [if_neg (not_lt.2 ht'), if_neg (by rintro ⟨a, b⟩; rcases h with h | h <;> linarith), ← hvB]
    exact hbot

/-- Over the square the pair of forms is positive on the oriented tangent pairs of the level
surface. -/
theorem wedge_bandCoframe_pos_inside (hL : IsBandPair L c α β v w) {n : ℕ}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL' : IsBandTop L c L')
    {vB vT : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hvB : ∀ i s, vB (L i s) = deriv (L i) s) (hvT : ∀ i s, vT (L' i s) = deriv (L' i) s)
    {Q : ℝ × ℝ × ℝ} (h0 : |Q.1| < 1) (h1 : |Q.2.1| < 1) (hH : bandFun c Q = 0)
    {u w' : ℝ × ℝ × ℝ} {s : ℝ} (hs : 0 < s) (hor : IsOrientedBy (bandFun c) Q u w' s) :
    0 < wedge (bandCoframe c vB vT (saddlePlaneIncl Q)) (saddlePlaneIncl u)
      (saddlePlaneIncl w') := by
  have hc := hL.c_pos
  -- on the constant part of the level the velocity of the knot is a multiple of the field
  have hstraight : 1 / 4 < Q.2.1 ^ 2 + bandShift Q.2.2 →
      ∃ a : ℝ, 0 < a ∧ vB (saddlePlaneIncl Q).1 = a • levelField c Q := by
    intro hu
    have hx := abs_eq_of_level_eq_one hc hH (bandShape_of_ge hu.le)
    have hmem : (saddlePlaneIncl Q).1 ∈ L.carrier :=
      hL.mem_carrier (by simpa using (by linarith : |Q.2.1| ≤ 3 / 2)) (by simp) (by simpa using hx)
    obtain ⟨i, θ, hθ⟩ := (mem_carrier_iff L).1 hmem
    rw [Subsingleton.elim i 0] at hθ
    obtain ⟨a, ha, had⟩ := hL.exists_deriv_eq (θ := θ) (by rw [hθ]; simpa using h0.le)
      (by rw [hθ]; simpa using h1.trans (by norm_num))
    refine ⟨a, ha, ?_⟩
    rw [← hθ, hvB, had, levelField, deriv_bandLevel_eq_zero hu, hθ]
    simp
  rw [bandCoframe]
  simp only [Knot.saddlePlaneIncl_snd, Knot.saddlePlaneIncl_fst_zero, Knot.saddlePlaneIncl_fst_one]
  rcases lt_or_ge Q.2.2 (1 / 4) with ht | ht
  · rw [if_pos ht]
    have hu : 1 / 4 < Q.2.1 ^ 2 + bandShift Q.2.2 := by
      rw [bandShift_of_le ht.le]
      nlinarith [sq_nonneg Q.2.1]
    obtain ⟨a, ha, hv⟩ := hstraight hu
    rw [hv]
    exact wedge_collarCoframe_levelField_pos hs ha hor
      (sq_add_sq_pos hc hH fun hN => by obtain ⟨a', b'⟩ := abs_lt.1 hN.2; linarith)
  rw [if_neg (not_lt.2 ht)]
  rcases lt_or_ge (5 / 8) Q.2.2 with ht' | ht'
  · rw [if_pos ht']
    have hmem : ((saddlePlaneIncl Q).1, (1 : ℝ)) ∈ bandCarrier L c := by
      refine (hL.mem_bandCarrier_iff_of_inside (by simpa using h0) (by simpa using h1)).2
        ⟨by simp, ?_⟩
      rw [← hH]
      show (saddlePlaneIncl Q).1 0 ^ 2 - c ^ 2 * bandLevel ((saddlePlaneIncl Q).1 1) 1 =
        Q.1 ^ 2 - c ^ 2 * bandLevel Q.2.1 Q.2.2
      rw [bandLevel_of_ge _ ht'.le, bandLevel_of_ge _ (by norm_num)]
      simp
    obtain ⟨i, σ, hσ⟩ := (mem_carrier_iff L').1 ((hL'.mem_carrier _).2 hmem)
    obtain ⟨a, ha, had⟩ := hL'.inside i σ (by rw [hσ]; simpa using h0)
      (by rw [hσ]; simpa using h1)
    have hfield : levelField c (L' i σ 0, L' i σ 1, 1) = levelField c Q := by
      have hfun : (fun q => bandLevel q Q.2.2) = fun q => bandLevel q 1 := funext fun q => by
        rw [bandLevel_of_ge _ ht'.le, bandLevel_of_ge _ (by norm_num)]
      rw [hσ, levelField, levelField, hfun]
      simp
    rw [← hσ, hvT, had, hfield]
    exact wedge_collarCoframe_levelField_pos hs ha hor
      (sq_add_sq_pos hc hH fun hN => by obtain ⟨a', b'⟩ := abs_lt.1 hN.2; linarith)
  rw [if_neg (not_lt.2 ht')]
  by_cases hmid : |Q.1| ≤ c ∧ |Q.2.1| ≤ 3 / 5
  · rw [if_pos hmid]
    by_cases hN : |Q.2.1| < 1 / 8 ∧ |Q.2.2 - 1 / 2| < 1 / 16
    · rw [if_pos hN]
      obtain ⟨-, -, h3⟩ := hor
      rw [fderiv_bandFun_thd, deriv_bandLevel_snd hN.1 hN.2] at h3
      rw [Knot.wedge_apply]
      simp
      nlinarith [mul_pos hs (pow_pos hc 2)]
    · rw [if_neg hN, Knot.saddlePlaneCoord_saddlePlaneIncl, ← one_smul ℝ (levelField c Q)]
      exact wedge_collarCoframe_levelField_pos hs one_pos hor (sq_add_sq_pos hc hH hN)
  · rw [if_neg hmid]
    have hq : 3 / 5 < |Q.2.1| := by
      by_contra hq
      exact hmid ⟨abs_le_of_bandFun_eq_zero hc hH, not_lt.1 hq⟩
    have hu : 1 / 4 < Q.2.1 ^ 2 + bandShift Q.2.2 := by
      nlinarith [sq_abs Q.2.1, neg_sixteenth_le_bandShift Q.2.2]
    obtain ⟨a, ha, hv⟩ := hstraight hu
    rw [hv]
    exact wedge_collarCoframe_levelField_pos hs ha hor
      (sq_add_sq_pos hc hH fun hN => by linarith [hN.1])

/-- The gradient of the function of the band vanishes nowhere on its zero set. -/
theorem fderiv_bandFun_ne_zero {Q : ℝ × ℝ × ℝ} (hc : 0 < c) (hH : bandFun c Q = 0) :
    fderiv ℝ (bandFun c) Q ≠ 0 := by
  intro h
  by_cases hN : |Q.2.1| < 1 / 8 ∧ |Q.2.2 - 1 / 2| < 1 / 16
  · have := congrArg (fun D => D ((0 : ℝ), (0 : ℝ), (1 : ℝ))) h
    simp [fderiv_bandFun_thd, deriv_bandLevel_snd hN.1 hN.2, hc.ne'] at this
  · have h1 := congrArg (fun D => D ((1 : ℝ), (0 : ℝ), (0 : ℝ))) h
    have h2 := congrArg (fun D => D ((0 : ℝ), (1 : ℝ), (0 : ℝ))) h
    simp only [fderiv_bandFun_fst, fderiv_bandFun_snd, zero_apply,
      neg_eq_zero] at h1 h2
    have := sq_add_sq_pos hc hH hN
    rw [h1, h2] at this
    norm_num at this

/-- The band is compact between the times `0` and `1`. -/
theorem isCompact_bandCarrier_inter (hc : 0 < c) :
    IsCompact (bandCarrier L c ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  have hcl : IsClosed (bandCarrier L c) := by
    refine IsClosed.union ?_ ?_
    · exact (L.isCompact_carrier.isClosed.preimage continuous_fst).inter
        ((isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
          continuous_fst).abs).union (isClosed_le continuous_const
            ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).abs))
    · exact (isClosed_eq ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst)
        continuous_const).inter ((isClosed_eq ((contDiff_bandFun c).continuous.comp
          saddlePlaneCoord.continuous) continuous_const).inter
            (isClosed_le ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).abs
              continuous_const))
  obtain ⟨R, hR⟩ := L.isCompact_carrier.isBounded.subset_closedBall 0
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max R (c + 1))).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    (hcl.inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))) ?_
  rintro p ⟨hp, ht⟩
  refine ⟨?_, ht⟩
  rcases hp with ⟨hp, -⟩ | ⟨h2, hH, h1⟩
  · exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hp)
  · refine Metric.closedBall_subset_closedBall (le_max_right _ _) (mem_closedBall_zero_iff.2 ?_)
    have h0 := abs_le_of_bandFun_eq_zero (P := saddlePlaneCoord p) hc hH
    have hn : ‖p.1‖ ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    have e0 : p.1 0 ^ 2 ≤ c ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hc])
    nlinarith [norm_nonneg p.1, sq_abs (p.1 1), abs_nonneg (p.1 1)]

/-- **The saddle of a band.**  The band on a knot with two antiparallel strands over the square is a
link cobordism from the knot to every top of the band. -/
theorem exists_bandCobordism (hL : IsBandPair L c α β v w) {n : ℕ}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL' : IsBandTop L c L') :
    ∃ E : Knot.LinkCobordism L L', E.carrier = bandCarrier L c := by
  obtain ⟨vB, hvB⟩ := L.exists_velocity_field
  obtain ⟨vT, hvT⟩ := L'.exists_velocity_field
  refine ⟨{
    carrier := bandCarrier L c
    coframe := bandCoframe c vB vT
    exists_chart' := fun p hp => ?_
    isCompact' := isCompact_bandCarrier_inter hL.c_pos
    bottom' := ⟨1 / 4, by norm_num, fun t ht =>
      ⟨fun x => hL.mem_bandCarrier_iff_of_le x ht.le, fun i s => by
        rw [bandCoframe, if_pos (show ((L i s), t).2 < 1 / 4 from ht), hvB]⟩⟩
    top' := ⟨3 / 8, by norm_num, fun t ht => ⟨fun x => ?_, fun i s => by
      have h : ¬ t < 1 / 4 := by linarith
      rw [bandCoframe, if_neg h, if_pos (show (5 / 8 : ℝ) < t by linarith), hvT]⟩⟩ }, rfl⟩
  · by_cases hout : c < |p.1 0| ∨ 3 / 5 < |p.1 1|
    · -- the cylinder over the knot
      have hpL := (hL.mem_bandCarrier_iff_of_outside hout).1 hp
      obtain ⟨i, θ, hθ⟩ := (mem_carrier_iff L).1 hpL
      rw [Subsingleton.elim i 0] at hθ
      set U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {q | c < |q.1 0| ∨ 3 / 5 < |q.1 1|}
      have hU : IsOpen U :=
        (isOpen_lt continuous_const
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst).abs).union
          (isOpen_lt continuous_const
            ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).abs)
      set φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => (L 0 q.1, q.2) with hφdef
      have h0 := Knot.isPositiveChart_cylinderMap L (fun q => collarCoframe (vB q.1)) 0
        isOpen_univ θ le_rfl fun τ _ s => by
          rw [hvB]
          exact Knot.wedge_collarCoframe_pos (L.deriv_ne_zero 0 s)
      have hφU : IsOpen (φ ⁻¹' U) := hU.preimage (L.contDiff_cylinderMap 0).continuous
      have h1 := (h0.mono (V₁ := Set.Ioo (θ - Real.pi) (θ + Real.pi) ×ˢ Set.univ ∩ φ ⁻¹' U)
        Set.inter_subset_left ((isOpen_Ioo.prod isOpen_univ).inter hφU)).of_inter_eq
        (S' := bandCarrier L c) (c' := fun q => collarCoframe (vB q.1)) hU
        (by
          ext q
          constructor <;> rintro ⟨hq, hqU⟩
          · exact ⟨(hL.mem_bandCarrier_iff_of_outside hqU).2 hq, hqU⟩
          · exact ⟨(hL.mem_bandCarrier_iff_of_outside hqU).1 hq, hqU⟩)
        (fun q hq => hq.2) fun q hq => rfl
      refine ⟨_, φ, ⟨h1.isOpen, h1.contDiffOn, h1.injOn,
        fun V' hV' hV'o => h1.exists_isOpen_image hV' hV'o, fun q hq => ?_⟩, (θ, p.2),
        ⟨⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, trivial⟩, ?_⟩, ?_⟩
      · rw [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd]
        exact wedge_bandCoframe_pos_outside hL hL' hvB hvT hq.2
      · show (L 0 θ, p.2) ∈ U
        rw [hθ]
        exact hout
      · show (L 0 θ, p.2) = p
        rw [hθ]
    · -- the level surface
      rw [not_or, not_lt, not_lt] at hout
      have hp0 : |p.1 0| < 1 := hout.1.trans_lt hL.c_lt
      have hp1 : |p.1 1| < 1 := by linarith [hout.2]
      refine exists_isPositiveChart_levelSurface (contDiff_bandFun c)
        (U := {q | |q.1 0| < 1 ∧ |q.1 1| < 1})
        ((isOpen_lt ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst).abs
          continuous_const).inter
          (isOpen_lt ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).abs
            continuous_const))
        (fun x hx => hL.mem_bandCarrier_iff_of_inside hx.1 hx.2) ?_ hp ⟨hp0, hp1⟩ ?_
      · intro Q hQ hH u w' s hs hor
        exact wedge_bandCoframe_pos_inside hL hL' hvB hvT (by simpa using hQ.1)
          (by simpa using hQ.2) hH hs hor
      · exact fderiv_bandFun_ne_zero hL.c_pos
          ((hL.mem_bandCarrier_iff_of_inside hp0 hp1).1 hp).2
  · rw [hL'.mem_carrier x]
    have hfun :
        bandFun c (saddlePlaneCoord (x, t)) = bandFun c (saddlePlaneCoord (x, (1 : ℝ))) := by
      show x 0 ^ 2 - c ^ 2 * bandLevel (x 1) t = x 0 ^ 2 - c ^ 2 * bandLevel (x 1) 1
      rw [bandLevel_of_ge _ (show (5 / 8 : ℝ) ≤ t by linarith), bandLevel_of_ge _ (by norm_num)]
    simp only [bandCarrier, Set.mem_ofPred_eq, hfun]

end TopologicalFour.BallSurfaces

end
