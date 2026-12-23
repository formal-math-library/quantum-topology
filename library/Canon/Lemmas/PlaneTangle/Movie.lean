/-
Framed tangles of the plane as sets of complex numbers with normal vectors.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Sides
import Mathlib.Analysis.Complex.Isometry

/-!
# Plane tangles in the complex plane

A framed tangle of the plane is a curve with a normal vector at each point.  Up to isotopy only the
directions of these vectors matter.

## Main definitions

* `PlaneTangle.IsMovie`: a smooth family of curves in the complex plane with normal vectors.
* `PlaneTangle.Shows`: a framed tangle is a given curve with normal vectors in given directions.

## Main results

* `PlaneTangle.IsMovie.exists_shows`: a movie shows framed tangles.
* `PlaneTangle.IsMovie.isIsotopic`: they are isotopic.
* `PlaneTangle.isMovie_still`: a framed tangle that does not move is a movie.
-/

open Set Filter Topology HigherBord FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-- Normal vectors may be multiplied by numbers other than zero. -/
theorem FurtherTheorems.IsFramedAt.rescale {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : Set (E × ℝ)} {f f' : E × ℝ → ι → E} {y : E × ℝ}
    (h : IsFramedAt T f y) (hf' : ContinuousWithinAt f' T y)
    (hf : ∀ j, ∃ c : ℝ, c ≠ 0 ∧ f' y j = c • f y j) : IsFramedAt T f' y := by
  choose c hc hcf using hf
  have h1 : f' y = fun j => c j • f y j := funext hcf
  refine ⟨h.submersive, hf', ?_, fun j e he => ?_⟩
  · rw [h1]
    exact h.linearIndependent.units_smul fun j => Units.mk0 _ (hc j)
  · rw [hcf, real_inner_smul_left, h.inner_eq_zero j he, mul_zero]

/-- A linear isometry carries families of framed curves along. -/
theorem FurtherTheorems.IsFramedAt.comp_isometry {E E' ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {T : Set (E × ℝ)} {f : E × ℝ → ι → E} (L : E' ≃ₗᵢ[ℝ] E) {y : E' × ℝ}
    (h : IsFramedAt T f (L y.1, y.2)) :
    IsFramedAt {z | (L z.1, z.2) ∈ T} (fun z j => L.symm (f (L z.1, z.2) j)) y := by
  let Λ : (E' × ℝ) ≃L[ℝ] E × ℝ := L.toContinuousLinearEquiv.prodCongr (.refl ℝ ℝ)
  obtain ⟨hy, c, F, hc, hF, -, honto⟩ := id h.submersive
  have hF' : IsLocalEquation {z | (L z.1, z.2) ∈ T} y (F ∘ (Λ : E' × ℝ →L[ℝ] E × ℝ)) :=
    IsLocalEquation.comp_linear (M := T) (Λ : E' × ℝ →L[ℝ] E × ℝ) (x' := y) hF fun α => by
      obtain ⟨e, he⟩ := hF.2.1 α
      exact ⟨Λ.symm e, (congrArg _ (Λ.apply_symm_apply e)).trans he⟩
  have hd : ∀ w, fderiv ℝ (F ∘ (Λ : E' × ℝ →L[ℝ] E × ℝ)) y w =
      fderiv ℝ F (L y.1, y.2) (Λ w) := fun w => by
    rw [fderiv_comp_linear hF.1 (Λ : E' × ℝ →L[ℝ] E × ℝ) y]
    rfl
  refine ⟨⟨hy, c, _, hc.trans Λ.toLinearEquiv.finrank_eq.symm, hF', fun _ _ => trivial,
    fun r _ => ?_⟩, ?_, ?_, fun j e he => ?_⟩
  · obtain ⟨e, he, he'⟩ := honto r trivial
    exact ⟨Λ.symm e, by rw [hd, Λ.apply_symm_apply, he], he'⟩
  · exact continuousWithinAt_pi.2 fun j => L.symm.continuous.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_pi.1 h.continuousWithinAt j).comp (f := Λ)
        Λ.continuous.continuousWithinAt fun _ h => h)
  · exact h.linearIndependent.map' L.symm.toLinearEquiv.toLinearMap
      (LinearMap.ker_eq_bot.2 L.symm.injective)
  · rw [← L.inner_map_map, L.apply_symm_apply]
    refine h.inner_eq_zero j (hF.isTangent h.mem ?_)
    have := he c _ hF'
    rwa [hd] at this

namespace PlaneTangle

variable {a b w : List Bool}

/-! ### The complex plane -/

/-- The plane of framed tangles is the complex plane. -/
def flat : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (0 + 2)) :=
  Complex.orthonormalBasisOneI.repr

@[simp]
theorem flat_row (z : ℂ) : flat z row = z.re :=
  congrFun (Complex.orthonormalBasisOneI_repr_apply z) 0

@[simp]
theorem flat_height (z : ℂ) : flat z height = z.im :=
  congrFun (Complex.orthonormalBasisOneI_repr_apply z) 1

theorem flat_symm_re (x : EuclideanSpace ℝ (Fin (0 + 2))) : (flat.symm x).re = x row := by
  rw [← flat_row, LinearIsometryEquiv.apply_symm_apply]

theorem flat_symm_im (x : EuclideanSpace ℝ (Fin (0 + 2))) : (flat.symm x).im = x height := by
  rw [← flat_height, LinearIsometryEquiv.apply_symm_apply]

/-- The point of the square `[0, 1]²` at a point of the square `|re| ≤ 1 / 2`, `0 ≤ im ≤ 1`. -/
def point (z : ℂ) : EuclideanSpace ℝ (Fin (0 + 2)) :=
  flat (z + 1 / 2)

/-- The complex number at a point of the plane of framed tangles, the inverse of `point`: moved by
`1 / 2` to the left, so that the square `[0, 1]²` goes to `|re| ≤ 1 / 2`, `0 ≤ im ≤ 1`. -/
def spot (x : EuclideanSpace ℝ (Fin (0 + 2))) : ℂ :=
  flat.symm x - 1 / 2

@[simp]
theorem spot_point (z : ℂ) : spot (point z) = z := by
  simp [spot, point]

@[simp]
theorem point_spot (x : EuclideanSpace ℝ (Fin (0 + 2))) : point (spot x) = x := by
  simp [spot, point]

@[simp]
theorem spot_re (x : EuclideanSpace ℝ (Fin (0 + 2))) : (spot x).re = x row - 1 / 2 := by
  rw [spot, Complex.sub_re, flat_symm_re]
  norm_num

@[simp]
theorem spot_im (x : EuclideanSpace ℝ (Fin (0 + 2))) : (spot x).im = x height := by
  rw [spot, Complex.sub_im, flat_symm_im]
  norm_num

@[simp]
theorem point_row (z : ℂ) : point z row = z.re + 1 / 2 := by
  have h := spot_re (point z)
  rw [spot_point] at h
  linarith

@[simp]
theorem point_height (z : ℂ) : point z height = z.im := by
  rw [← spot_im, spot_point]

theorem contDiff_spot : ContDiff ℝ ∞ spot :=
  flat.symm.contDiff.sub contDiff_const

/-! ### Movies -/

/-- At the heights in `s` the set `S` consists of vertical lines with horizontal normal vectors.
From left to right these point to the right and to the left as `w` says. -/
def HasEnds (S : Set ℂ) (n : ℂ → ℂ) (s : Set ℝ) (w : List Bool) : Prop :=
  ∃ l : List (ℝ × Bool), l.map Prod.snd = w ∧ l.Pairwise (·.1 < ·.1) ∧ ∀ z : ℂ, z.im ∈ s →
    (z ∈ S ↔ ∃ p ∈ l, z.re = p.1) ∧
      ∀ p ∈ l, z.re = p.1 → ∃ c : ℝ, 0 < c ∧ n z = (bif p.2 then c else -c : ℝ)

/-- The set `T` is a smooth family of plane curves, one at each time, with the normal vectors `n`.
Below and above the square these curves are vertical lines with the directions `a` and `b`. -/
structure IsMovie (a b : List Bool) (T : Set (ℂ × ℝ)) (n : ℂ × ℝ → ℂ) : Prop where
  isClosed : IsClosed T
  abs_re_lt (y) (hy : y ∈ T) : |y.1.re| < 1 / 2
  framed (y) (hy : y ∈ T) : IsFramedAt T (fun y (_ : Fin (0 + 1)) => n y) y
  bottom (u : ℝ) : HasEnds {z | (z, u) ∈ T} (fun z => n (z, u)) (Iic 0) a
  top (u : ℝ) : HasEnds {z | (z, u) ∈ T} (fun z => n (z, u)) (Ici 1) b

/-- The curve of a framed tangle. -/
def pic (M : FramedCurves 0 a b) : Set ℂ :=
  {z | point z ∈ M.carrier}

/-- The normal vector of a framed tangle. -/
def nor (M : FramedCurves 0 a b) (z : ℂ) : ℂ :=
  flat.symm (M.frameAt (point z) 0)

/-- The framed tangle `M` is the curve `S` with normal vectors in the directions of `n`. -/
def Shows (M : FramedCurves 0 a b) (S : Set ℂ) (n : ℂ → ℂ) : Prop :=
  pic M = S ∧ ∀ z ∈ S, ∃ c : ℝ, 0 < c ∧ nor M z = c • n z

/-- The vector of length one in the direction of `v`. -/
def dir (v : ℂ) : ℂ :=
  ‖v‖⁻¹ • v

theorem signFrame_eq (s : Bool) : (signFrame s : Fin (0 + 1) → _) =
    fun _ => flat (bif s then 1 else -1 : ℝ) := by
  funext j
  obtain rfl : j = Fin.last 0 := Fin.ext (by simp)
  rw [signFrame_row]
  refine ext_coords ?_ ?_ fun i => i.elim0
  · rw [flat_height, Complex.ofReal_im]
    simp [height, row]
  · rw [flat_row, Complex.ofReal_re]
    simp

theorem dir_ofReal {s : Bool} {c : ℝ} (hc : 0 < c) :
    dir (bif s then c else -c : ℝ) = (bif s then 1 else -1 : ℝ) := by
  have h1 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
  cases s
  · simp only [dir, cond_false, Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_of_pos hc,
      Complex.real_smul, ← Complex.ofReal_mul]
    rw [mul_neg, h1]
  · simp only [dir, cond_true, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      Complex.real_smul, ← Complex.ofReal_mul]
    rw [h1]

/-- The ends of a curve with normal vectors are standard once these have length one. -/
theorem HasEnds.isStandard {S : Set ℂ} {n : ℂ → ℂ} {s : Set ℝ} (h : HasEnds S n s w) :
    IsStandard {x | spot x ∈ S} (fun x (_ : Fin (0 + 1)) => flat (dir (n (spot x)))) s w := by
  obtain ⟨l, hl, hp, h⟩ := h
  have hx : ∀ (x : EuclideanSpace ℝ (Fin (0 + 2))) (r : ℝ),
      x = place (r + 1 / 2) (x height) ↔ (spot x).re = r := fun x r => by
    refine ⟨fun h => ?_, fun h => ext_coords (by simp) ?_ fun i => i.elim0⟩
    · rw [spot_re, h, place_row]
      ring
    · rw [place_row, ← h, spot_re]
      ring
  refine ⟨l.map fun p => (p.1 + 1 / 2, p.2), ?_, ?_, fun x hxs => ⟨?_, ?_⟩⟩
  · rw [List.map_map]
    exact hl
  · rw [List.pairwise_map]
    exact hp.imp fun h => by simpa using h
  · refine ((h (spot x) (by simpa using hxs)).1).trans ⟨?_, ?_⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨_, List.mem_map_of_mem hp, (hx x p.1).2 e⟩
    · rintro ⟨_, hp', e⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
      exact ⟨p, hp, (hx x p.1).1 e⟩
  · rintro _ hp' e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
    obtain ⟨c, hc, hn⟩ := (h (spot x) (by simpa using hxs)).2 p hp ((hx x p.1).1 e)
    rw [signFrame_eq]
    funext
    beta_reduce
    rw [hn, dir_ofReal hc]

variable {T : Set (ℂ × ℝ)} {n : ℂ × ℝ → ℂ}

/-- The normal vectors of a movie do not vanish. -/
theorem ne_zero_of_isFramedAt {y : ℂ × ℝ}
    (h : IsFramedAt T (fun y (_ : Fin (0 + 1)) => n y) y) : n y ≠ 0 :=
  h.linearIndependent.ne_zero 0

theorem continuousWithinAt_dir {y : ℂ × ℝ}
    (h : IsFramedAt T (fun y (_ : Fin (0 + 1)) => n y) y) :
    ContinuousWithinAt (fun y => dir (n y)) T y := by
  have h1 := continuousWithinAt_pi.1 h.continuousWithinAt 0
  exact (h1.norm.inv₀ (norm_ne_zero_iff.2 (ne_zero_of_isFramedAt h))).smul h1

theorem isFramedAt_translate {q : ℂ × ℝ} {c : ℂ}
    (h : IsFramedAt T (fun y (_ : Fin (0 + 1)) => n y) (q.1 - c, q.2)) :
    IsFramedAt {z : ℂ × ℝ | (z.1 - c, z.2) ∈ T}
      (fun z (_ : Fin (0 + 1)) => dir (n (z.1 - c, z.2))) q := by
  have hΨ : ContDiff ℝ ∞ fun z : ℂ × ℝ => z.1 - c := contDiff_fst.sub contDiff_const
  have hd : (fderiv ℝ (fun z : ℂ × ℝ => z.1 - c) q).comp
      (ContinuousLinearMap.inl ℝ ℂ ℝ) = .id ℝ ℂ := by
    rw [fderiv_sub_const, fderiv_fst]
    rfl
  have h1 := IsFramedAt.preimage (y := q) hΨ contDiff_id h
    fun w => ⟨w, 0, fun c F _ => by rw [Prod.mk_zero_zero, map_zero], by
      rw [add_zero]
      exact (DFunLike.congr_fun hd w).symm⟩
  have h2 : ContinuousWithinAt (fun z : ℂ × ℝ => dir (n (z.1 - c, z.2)))
      {z : ℂ × ℝ | (z.1 - c, z.2) ∈ T} q :=
    ContinuousWithinAt.comp (g := fun y => dir (n y)) (f := fun z : ℂ × ℝ => (z.1 - c, z.2))
      (x := q) (t := T) (continuousWithinAt_dir h)
        (hΨ.continuous.prodMk continuous_snd).continuousWithinAt fun _ h => h
  refine h1.rescale (continuousWithinAt_pi.2 fun _ => h2) fun _ => ⟨‖n (q.1 - c, q.2)‖⁻¹,
    inv_ne_zero (norm_ne_zero_iff.2 (ne_zero_of_isFramedAt h)), ?_⟩
  rw [hd]
  simp [dir, ContinuousLinearMap.adjoint_id]

/-- A movie is a family of framed tangles. -/
theorem IsMovie.isFamily (h : IsMovie a b T n) :
    IsFamily a b {y | (spot y.1, y.2) ∈ T} fun y _ => flat (dir (n (spot y.1, y.2))) where
  isClosed := h.isClosed.preimage
    ((contDiff_spot.continuous.comp continuous_fst).prodMk continuous_snd)
  mem_Ioo y hy i := by
    obtain rfl : i = Fin.last 0 := Fin.ext (by simp)
    have h1 := abs_lt.1 (h.abs_re_lt _ hy)
    simp only [spot_re] at h1
    exact ⟨by linarith, by linarith⟩
  framed y hy := by
    have h1 : IsFramedAt {z : ℂ × ℝ | (z.1 - 1 / 2, z.2) ∈ T}
        (fun z (_ : Fin (0 + 1)) => dir (n (z.1 - 1 / 2, z.2))) (flat.symm y.1, y.2) := by
      exact isFramedAt_translate (h.framed _ hy)
    exact h1.comp_isometry flat.symm
  bottom u := (h.bottom u).isStandard
  top u := (h.top u).isStandard

/-- The directions of a standard basis. -/
theorem norm_signFrame (s : Bool) (j : Fin (0 + 1)) :
    ‖(signFrame s j : EuclideanSpace ℝ (Fin (0 + 2)))‖ = 1 := by
  rw [signFrame_eq, flat.norm_map, Complex.norm_real]
  cases s <;> simp

/-- At the ends the basis is standard. -/
theorem exists_eq_signFrame {S : Set (EuclideanSpace ℝ (Fin (0 + 2)))}
    {g : EuclideanSpace ℝ (Fin (0 + 2)) → Fin (0 + 1) → EuclideanSpace ℝ (Fin (0 + 2))} {s : Set ℝ}
    (h : IsStandard S g s w) {x : EuclideanSpace ℝ (Fin (0 + 2))} (hx : x height ∈ s)
    (hxS : x ∈ S) : ∃ s, g x = signFrame s := by
  obtain ⟨l, -, -, hl⟩ := h
  obtain ⟨p, hp, e⟩ := (hl x hx).1.1 hxS
  exact ⟨p.2, (hl x hx).2 p hp e⟩

/-- **Only the directions matter.**  Two framed tangles that are the same curve with normal vectors
in the same directions are isotopic. -/
theorem isIsotopic_of_shows {M N : FramedCurves 0 a b} {S : Set ℂ} {n : ℂ → ℂ}
    (hM : Shows M S n) (hN : Shows N S n) : M.IsIsotopic N := by
  have hS : M.carrier = N.carrier := by
    ext x
    have h := Set.ext_iff.1 (hM.1.trans hN.1.symm) (spot x)
    simpa [pic] using h
  have hc : ∀ x ∈ M.carrier, ∀ j, ∃ c : ℝ, 0 < c ∧ N.frameAt x j = c • M.frameAt x j := by
    intro x hx j
    obtain rfl : j = 0 := Fin.ext (by simp)
    have hxS : spot x ∈ S := by
      rw [← hM.1]
      simpa [pic] using hx
    obtain ⟨c, hc, h⟩ := hM.2 _ hxS
    obtain ⟨c', hc', h'⟩ := hN.2 _ hxS
    refine ⟨c' * c⁻¹, by positivity, flat.symm.injective ?_⟩
    rw [nor, point_spot] at h h'
    rw [h', map_smul, h, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have hT : N.still = M.still := by rw [still, still, hS]
  let s := Real.smoothTransition
  have hs : Continuous s := Real.smoothTransition.continuous
  let f : EuclideanSpace ℝ (Fin (0 + 2)) × ℝ → Fin (0 + 1) → EuclideanSpace ℝ (Fin (0 + 2)) :=
    fun y j => (1 - s y.2) • M.frameAt y.1 j + s y.2 • N.frameAt y.1 j
  have hends : ∀ {r : Set ℝ} {w : List Bool} (u : ℝ), IsStandard M.carrier M.frameAt r w →
      IsStandard N.carrier N.frameAt r w →
      IsStandard {x | (x, u) ∈ M.still} (fun x => f (x, u)) r w := by
    intro r w u h h'
    refine h.congr fun x hx => ⟨Iff.rfl, fun hxS => funext fun j => ?_⟩
    obtain ⟨i, hi⟩ := exists_eq_signFrame h hx hxS
    obtain ⟨i', hi'⟩ := exists_eq_signFrame h' hx (hS ▸ hxS)
    obtain ⟨c, hc, e⟩ := hc x hxS j
    have h1 : c = 1 := by
      have h2 := congrArg norm e
      rw [hi, hi', norm_smul, norm_signFrame, norm_signFrame, Real.norm_of_nonneg hc.le] at h2
      linarith
    simp only [f, e, h1, one_smul, ← add_smul, sub_add_cancel]
  refine IsFamily.isIsotopic (T := M.still) (f := f) ⟨M.isFamily_still.isClosed,
    M.isFamily_still.mem_Ioo, fun y hy => ?_,
    fun u => hends u (M.isFamily_still.bottom u) (N.isFamily_still.bottom u),
    fun u => hends u (M.isFamily_still.top u) (N.isFamily_still.top u)⟩
    ⟨fun _ => Iff.rfl, fun x hx => ?_⟩ ⟨fun x => (Set.ext_iff.1 hS x), fun x hx => ?_⟩
  · refine (M.isFamily_still.framed y hy).rescale (continuousWithinAt_pi.2 fun j => ?_) fun j => ?_
    · have h1 := continuousWithinAt_pi.1 (M.isFamily_still.framed y hy).continuousWithinAt j
      have h2 := continuousWithinAt_pi.1
        (hT ▸ (N.isFamily_still.framed y (hT ▸ hy)).continuousWithinAt) j
      exact ((continuous_const.sub (hs.comp continuous_snd)).continuousWithinAt.smul h1).add
        ((hs.comp continuous_snd).continuousWithinAt.smul h2)
    · obtain ⟨c, hc, e⟩ := hc y.1 hy j
      refine ⟨(1 - s y.2) + s y.2 * c, ne_of_gt ?_, ?_⟩
      · have h0 : 0 ≤ s y.2 := Real.smoothTransition.nonneg _
        have h1 : s y.2 ≤ 1 := Real.smoothTransition.le_one _
        rcases h0.eq_or_lt with h | h
        · rw [← h]
          norm_num
        · have := mul_pos h hc
          linarith
      · simp only [f, e, smul_smul, add_smul]
  · rw [← M.frameAt_eq hx]
    funext j
    simp [f, s]
  · rw [← N.frameAt_eq hx]
    funext j
    simp [f, s]

/-- The normal vectors of the framed tangles that a movie shows. -/
theorem IsMovie.nor_curves (h : IsMovie a b T n) {u : ℝ} {z : ℂ} (hz : (z, u) ∈ T) :
    nor (h.isFamily.curves u) z = dir (n (z, u)) := by
  have h1 : (point z, u) ∈ {y : EuclideanSpace ℝ (Fin (0 + 2)) × ℝ | (spot y.1, y.2) ∈ T} := by
    simpa using hz
  rw [nor, h.isFamily.curves_frameAt h1]
  simp

/-- The framed tangles that a movie shows. -/
theorem IsMovie.shows_curves (h : IsMovie a b T n) (u : ℝ) :
    Shows (h.isFamily.curves u) {z | (z, u) ∈ T} fun z => n (z, u) := by
  refine ⟨?_, fun z hz => ⟨‖n (z, u)‖⁻¹, ?_, h.nor_curves hz⟩⟩
  · ext z
    change (spot (point z), u) ∈ T ↔ _
    rw [spot_point]
    rfl
  · exact inv_pos.2 (norm_pos_iff.2 (ne_zero_of_isFramedAt (h.framed _ hz)))

/-- **The framed tangles of a movie are isotopic.** -/
theorem IsMovie.isIsotopic (h : IsMovie a b T n) {M N : FramedCurves 0 a b}
    (hM : Shows M {z | (z, 0) ∈ T} fun z => n (z, 0))
    (hN : Shows N {z | (z, 1) ∈ T} fun z => n (z, 1)) : M.IsIsotopic N :=
  (isIsotopic_of_shows hM (h.shows_curves 0)).trans
    ((h.isFamily.isIsotopic (h.isFamily.has_curves 0) (h.isFamily.has_curves 1)).trans
      (isIsotopic_of_shows (h.shows_curves 1) hN))

theorem point_eq_place {z : ℂ} {r : ℝ} : point z = place r (point z height) ↔ z.re = r - 1 / 2 := by
  refine ⟨fun h => ?_, fun h => ext_coords (by simp) ?_ fun i => i.elim0⟩
  · have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (0 + 2)) => x row) h
    simp only [point_row, place_row] at h1
    linarith
  · rw [point_row, place_row, h]
    ring

/-- Standard ends in the complex plane. -/
theorem hasEnds_of_isStandard {S : Set (EuclideanSpace ℝ (Fin (0 + 2)))}
    {g : EuclideanSpace ℝ (Fin (0 + 2)) → Fin (0 + 1) → EuclideanSpace ℝ (Fin (0 + 2))} {s : Set ℝ}
    (h : IsStandard S g s w) :
    HasEnds {z | point z ∈ S} (fun z => dir (flat.symm (g (point z) 0))) s w := by
  obtain ⟨l, hl, hp, h⟩ := h
  refine ⟨l.map fun p => (p.1 - 1 / 2, p.2), ?_, ?_, fun z hz => ⟨?_, ?_⟩⟩
  · rw [List.map_map]
    exact hl
  · rw [List.pairwise_map]
    exact hp.imp fun h => by simpa using h
  · refine ((h (point z) (by simpa using hz)).1).trans ⟨?_, ?_⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨_, List.mem_map_of_mem hp, point_eq_place.1 e⟩
    · rintro ⟨_, hp', e⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
      exact ⟨p, hp, point_eq_place.2 e⟩
  · rintro _ hp' e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
    have h1 := (h (point z) (by simpa using hz)).2 p hp (point_eq_place.2 e)
    refine ⟨1, one_pos, ?_⟩
    beta_reduce
    rw [h1, signFrame_eq, LinearIsometryEquiv.symm_apply_apply]
    exact dir_ofReal one_pos

/-- A family of framed tangles is a movie. -/
theorem isMovie_of_isFamily {T : Set (EuclideanSpace ℝ (Fin (0 + 2)) × ℝ)}
    {f : EuclideanSpace ℝ (Fin (0 + 2)) × ℝ → Fin (0 + 1) → EuclideanSpace ℝ (Fin (0 + 2))}
    (hT : IsFamily a b T f) : IsMovie a b {y | (point y.1, y.2) ∈ T}
      fun y => dir (flat.symm (f (point y.1, y.2) 0)) := by
  have hc : Continuous fun y : ℂ × ℝ => (point y.1, y.2) :=
    (flat.continuous.comp (continuous_fst.add continuous_const)).prodMk continuous_snd
  refine ⟨hT.isClosed.preimage hc, fun y hy => ?_, fun y hy => ?_,
    fun u => hasEnds_of_isStandard (hT.bottom u), fun u => hasEnds_of_isStandard (hT.top u)⟩
  · have h1 := hT.mem_Ioo _ hy (Fin.last 0)
    change (point y.1) row ∈ _ at h1
    rw [point_row] at h1
    exact abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · have h1 := IsFramedAt.comp_isometry (y := (y.1 + 1 / 2, y.2)) flat (hT.framed _ hy)
    have h2 : IsFramedAt {z : ℂ × ℝ | (flat z.1, z.2) ∈ T}
        (fun z (_ : Fin (0 + 1)) => flat.symm (f (flat z.1, z.2) 0)) (y.1 - -(1 / 2), y.2) := by
      rw [sub_neg_eq_add]
      refine h1.congr isOpen_univ trivial rfl fun z _ => funext fun j => ?_
      obtain rfl : j = 0 := Fin.ext (by simp)
      rfl
    have h3 := isFramedAt_translate h2
    simp only [sub_neg_eq_add] at h3
    exact h3

/-- The normal vector at a point of a framed tangle does not vanish. -/
theorem nor_ne_zero {M : FramedCurves 0 a b} {z : ℂ} (hz : z ∈ pic M) : nor M z ≠ 0 := by
  rw [nor, M.frameAt_eq hz]
  exact fun h => (M.framing.linearIndependent_frame ⟨_, hz⟩).ne_zero 0 (by simpa using h)

/-- A vector is a positive multiple of the vector of length one in its direction. -/
theorem norm_smul_dir {v : ℂ} (hv : v ≠ 0) : ‖v‖ • dir v = v := by
  rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

/-- A framed tangle that does not move. -/
theorem isMovie_still (M : FramedCurves 0 a b) :
    IsMovie a b {y | y.1 ∈ pic M} fun y => dir (nor M y.1) :=
  isMovie_of_isFamily M.isFamily_still

/-- A framed tangle is its curve with its normal vectors. -/
theorem shows_self (M : FramedCurves 0 a b) : Shows M (pic M) (nor M) :=
  ⟨rfl, fun _ _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩⟩

end PlaneTangle
