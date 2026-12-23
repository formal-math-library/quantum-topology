/-
Pulling a tangle onto vertical lines near finitely many points, by maps of space that keep the
heights.
-/
import Canon.Lemmas.Tangle.MapImage
import Canon.Lemmas.Tangle.TransversalEnds
import Canon.Lemmas.Analysis.NormalBand

/-!
# Pulling the ends of a tangle onto vertical lines

Near a point `e` of space the map `(x, y, z) ↦ (x(e) + (1 - s λ) (x - x(e)), y(e) + (1 - s λ)
(y - y(e)), z)`, where `λ` is a bump function at `e`, contracts the horizontal planes towards the
vertical line through `e`; for `s = 1` it collapses a neighbourhood of `e` onto that line.  It is
not injective, but it is injective on a curve through `e` whose height is strictly monotone, and
it keeps the heights.  This file shows that these maps carry a tangle whose arcs are transversal
to the faces at their end points, so that the tangle is fixed-end isotopic to one with vertical
ends, and that the same holds, simultaneously, for the two factors of a product and the product.

## Main definitions and results

* `TangleB.IsPull E r H`: the family `H s` of maps pulls space towards the vertical lines through
  the points `E e`, within the distance `3 r` of these points.
* `TangleB.exists_isPull`: such families exist.
* `TangleB.IsPull.isCarriedBy`: the maps `H s`, `0 ≤ s ≤ 1`, carry a tangle whose heights
  separate its points near the points `E e`.
* `TangleB.exists_pull_radius`: the heights separate the points of a tangle near its end points
  when its arcs are transversal to the faces there.
* `TangleB.stackPoints`: the points at which two stacked tangles end.
* `TangleB.IsProduct.exists_isPull`: pulls of arbitrarily small radius at these points whose
  stages carry the two factors of a product with transversal ends.
* `TangleB.IsProduct.exists_hasVerticalEnds_of_transversal`: a product of two tangles with
  transversal ends is fixed-end isotopic to a product of tangles with vertical ends that are
  fixed-end isotopic to the factors.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The distance of two points of `ℝ³` is the largest distance of their coordinates. -/
theorem dist_lt_iff {p q : ℝ × ℝ × ℝ} {ρ : ℝ} :
    dist p q < ρ ↔ |p.1 - q.1| < ρ ∧ |p.2.1 - q.2.1| < ρ ∧ |p.2.2 - q.2.2| < ρ := by
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
    Real.dist_eq]

/-- A point between two points of an open interval, moved towards the second one, stays in the
interval. -/
theorem sub_mul_sub_mem_Ioo {x y lo hi k : ℝ} (hx : x ∈ Ioo lo hi) (hy : y ∈ Ioo lo hi)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) : x - k * (x - y) ∈ Ioo lo hi := by
  have h := (convex_Ioo lo hi).add_smul_sub_mem hx hy ⟨hk0, hk1⟩
  have e : x + k • (y - x) = x - k * (x - y) := by rw [smul_eq_mul]; ring
  rwa [e] at h

/-! ### Pulls -/

/-- `IsPull E r H`: the maps `H s` pull space towards the vertical lines through the points
`E e`, which are at distance at least `6 r` from each other.  The family is jointly smooth and
keeps the heights; `H s` is the identity at the distance `2 r` from the points, and within the
distance `3 r` of `E e` it moves a point horizontally towards the vertical line through `E e`
by the fraction `s l` of its horizontal distance, where `0 ≤ l ≤ 1` and `l = 1` within the
distance `r`. -/
structure IsPull {ι : Type*} (E : ι → ℝ × ℝ × ℝ) (r : ℝ) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    Prop where
  pos : 0 < r
  sep : ∀ e e', e ≠ e' → 6 * r ≤ dist (E e) (E e')
  contDiff : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2)
  off : ∀ s q, (∀ e, 2 * r ≤ dist q (E e)) → H s q = q
  near : ∀ s q e, dist q (E e) < 3 * r → ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ (dist q (E e) ≤ r → l = 1) ∧
    H s q = (q.1 - s * l * (q.1 - (E e).1), q.2.1 - s * l * (q.2.1 - (E e).2.1), q.2.2)

/-- Pulls exist: bump functions at the points cut the horizontal contractions off. -/
theorem exists_isPull {ι : Type*} [Fintype ι] (E : ι → ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ e e', e ≠ e' → 6 * r ≤ dist (E e) (E e')) : ∃ H, IsPull E r H := by
  classical
  obtain ⟨φ, hφi, hφo⟩ : ∃ φ : ∀ e, ContDiffBump (E e), (∀ e, (φ e).rIn = r) ∧
      ∀ e, (φ e).rOut = 2 * r :=
    ⟨fun e => ⟨r, 2 * r, hr, by linarith⟩, fun e => rfl, fun e => rfl⟩
  have hX : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
  have hY : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hZ : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hb : ∀ e, ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => φ e p.2 := fun e =>
    (φ e).contDiff.comp contDiff_snd
  refine ⟨fun s q => (q.1 - s * ∑ e, φ e q * (q.1 - (E e).1),
    q.2.1 - s * ∑ e, φ e q * (q.2.1 - (E e).2.1), q.2.2), hr, hsep, ?_, fun s q hq => ?_,
    fun s q e hq => ?_⟩
  · exact (hX.sub (contDiff_fst.mul (ContDiff.sum fun e _ =>
      (hb e).mul (hX.sub contDiff_const)))).prodMk
      ((hY.sub (contDiff_fst.mul (ContDiff.sum fun e _ =>
        (hb e).mul (hY.sub contDiff_const)))).prodMk hZ)
  · have h0 : ∀ e, φ e q = 0 := fun e => (φ e).zero_of_le_dist (by rw [hφo]; exact hq e)
    simp only [h0, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
  · have h0 : ∀ e', e' ≠ e → φ e' q = 0 := by
      intro e' hne
      refine (φ e').zero_of_le_dist ?_
      rw [hφo]
      have h1 := hsep e e' hne.symm
      have h2 := dist_triangle (E e) q (E e')
      rw [dist_comm (E e) q] at h2
      linarith
    have s1 : ∑ e', φ e' q * (q.1 - (E e').1) = φ e q * (q.1 - (E e).1) :=
      Finset.sum_eq_single e (fun e' _ hne => by rw [h0 e' hne, zero_mul])
        (fun h => absurd (Finset.mem_univ e) h)
    have s2 : ∑ e', φ e' q * (q.2.1 - (E e').2.1) = φ e q * (q.2.1 - (E e).2.1) :=
      Finset.sum_eq_single e (fun e' _ hne => by rw [h0 e' hne, zero_mul])
        (fun h => absurd (Finset.mem_univ e) h)
    refine ⟨φ e q, (φ e).nonneg, (φ e).le_one, fun hle =>
      (φ e).one_of_mem_closedBall (Metric.mem_closedBall.2 (by rw [hφi]; exact hle)), ?_⟩
    simp only [s1, s2, mul_assoc]

namespace IsPull

variable {ι : Type*} {E : ι → ℝ × ℝ × ℝ} {r : ℝ} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- A pull keeps the heights. -/
theorem snd_snd (h : IsPull E r H) (s : ℝ) (q : ℝ × ℝ × ℝ) : (H s q).2.2 = q.2.2 := by
  by_cases hq : ∃ e, dist q (E e) < 3 * r
  · obtain ⟨e, he⟩ := hq
    obtain ⟨l, -, -, -, e1⟩ := h.near s q e he
    rw [e1]
  · rw [h.off s q fun e => by
      have := not_lt.1 fun hlt => hq ⟨e, hlt⟩
      linarith [h.pos]]

/-- A pull starts at the identity. -/
theorem zero (h : IsPull E r H) (q : ℝ × ℝ × ℝ) : H 0 q = q := by
  by_cases hq : ∃ e, dist q (E e) < 3 * r
  · obtain ⟨e, he⟩ := hq
    obtain ⟨l, -, -, -, e1⟩ := h.near 0 q e he
    rw [e1]
    simp
  · exact h.off 0 q fun e => by
      have := not_lt.1 fun hlt => hq ⟨e, hlt⟩
      linarith [h.pos]

/-- A pull fixes the points towards whose vertical lines it pulls. -/
theorem apply_self (h : IsPull E r H) (s : ℝ) (e : ι) : H s (E e) = E e := by
  obtain ⟨l, -, -, -, e1⟩ := h.near s (E e) e (by rw [dist_self]; linarith [h.pos])
  rw [e1]
  simp

/-- The stages of a pull are smooth. -/
theorem contDiff_stage (h : IsPull E r H) (s : ℝ) : ContDiff ℝ ∞ (H s) := by
  have e : H s = (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) ∘ fun x => (s, x) := rfl
  rw [e]
  exact h.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The stages `0 ≤ s ≤ 1` of a pull keep the points near `E e` near `E e`. -/
theorem dist_apply_lt (h : IsPull E r H) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ × ℝ} {e : ι}
    (hq : dist q (E e) < 3 * r) : dist (H s q) (E e) < 3 * r := by
  obtain ⟨l, hl0, hl1, -, e1⟩ := h.near s q e hq
  rw [dist_lt_iff] at hq ⊢
  rw [e1]
  have hk0 : 0 ≤ s * l := mul_nonneg hs.1 hl0
  have hk1 : s * l ≤ 1 := by nlinarith [hs.2, mul_nonneg hs.1 (sub_nonneg.2 hl1)]
  have key : ∀ u : ℝ, |u| < 3 * r → |u - s * l * u| < 3 * r := by
    intro u hu
    have e2 : u - s * l * u = (1 - s * l) * u := by ring
    rw [e2, abs_mul, abs_of_nonneg (sub_nonneg.2 hk1)]
    nlinarith [abs_nonneg u, mul_nonneg hk0 (abs_nonneg u)]
  refine ⟨?_, ?_, hq.2.2⟩
  · have := key _ hq.1
    have e3 : q.1 - s * l * (q.1 - (E e).1) - (E e).1 =
        q.1 - (E e).1 - s * l * (q.1 - (E e).1) := by ring
    show |q.1 - s * l * (q.1 - (E e).1) - (E e).1| < 3 * r
    rwa [e3]
  · have := key _ hq.2.1
    have e3 : q.2.1 - s * l * (q.2.1 - (E e).2.1) - (E e).2.1 =
        q.2.1 - (E e).2.1 - s * l * (q.2.1 - (E e).2.1) := by ring
    show |q.2.1 - s * l * (q.2.1 - (E e).2.1) - (E e).2.1| < 3 * r
    rwa [e3]

/-- The stages `0 ≤ s ≤ 1` of a pull keep the points away from `E e` away from `E e`. -/
theorem le_dist_apply (h : IsPull E r H) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ × ℝ} {e : ι}
    (hq : 3 * r ≤ dist q (E e)) : 3 * r ≤ dist (H s q) (E e) := by
  by_cases hq' : ∃ e', dist q (E e') < 3 * r
  · obtain ⟨e', he'⟩ := hq'
    have hne : e ≠ e' := fun heq => absurd (heq ▸ he') (not_lt.2 hq)
    have h1 := h.dist_apply_lt hs he'
    have h2 := h.sep e e' hne
    have h3 := dist_triangle (E e) (H s q) (E e')
    rw [dist_comm (E e) (H s q)] at h3
    linarith
  · rw [h.off s q fun e' => by
      have := not_lt.1 fun hlt => hq' ⟨e', hlt⟩
      linarith [h.pos]]
    exact hq

/-- The last stage of a pull sends the points near `E e` to the vertical line through `E e`. -/
theorem apply_one (h : IsPull E r H) {q : ℝ × ℝ × ℝ} {e : ι} (hq : dist q (E e) ≤ r) :
    H 1 q = ((E e).1, (E e).2.1, q.2.2) := by
  obtain ⟨l, -, -, hl, e1⟩ := h.near 1 q e (by linarith [h.pos])
  rw [e1, hl hq]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show q.1 - 1 * 1 * (q.1 - (E e).1) = (E e).1
    ring
  · show q.2.1 - 1 * 1 * (q.2.1 - (E e).2.1) = (E e).2.1
    ring

/-- A pull conjugated by a translation is a pull towards the translated points. -/
theorem conj (h : IsPull E r H) (v : ℝ × ℝ × ℝ) :
    IsPull (fun e => E e - v) r (fun s p => H s (p + v) - v) := by
  have hd : ∀ q e, dist (q + v) (E e) = dist q (E e - v) := fun q e => by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  refine ⟨h.pos, fun e e' hne => ?_, ?_, fun s q hq => ?_, fun s q e hq => ?_⟩
  · rw [dist_sub_right]
    exact h.sep e e' hne
  · exact (h.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).sub
      contDiff_const
  · show H s (q + v) - v = q
    rw [h.off s (q + v) fun e => by rw [hd]; exact hq e, add_sub_cancel_right]
  · obtain ⟨l, hl0, hl1, hl, e1⟩ := h.near s (q + v) e (by rw [hd]; exact hq)
    refine ⟨l, hl0, hl1, fun hle => hl (by rw [hd]; exact hle), ?_⟩
    show H s (q + v) - v = _
    rw [e1]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (q + v).1 - s * l * ((q + v).1 - (E e).1) - v.1 = q.1 - s * l * (q.1 - (E e - v).1)
      rw [Prod.fst_add, Prod.fst_sub]
      ring
    · show (q + v).2.1 - s * l * ((q + v).2.1 - (E e).2.1) - v.2.1 =
        q.2.1 - s * l * (q.2.1 - (E e - v).2.1)
      rw [Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub]
      ring
    · show (q + v).2.2 - v.2.2 = q.2.2
      rw [Prod.snd_add, Prod.snd_add]
      ring

/-- The derivative of a stage of a pull keeps the vertical components of vectors. -/
theorem fderiv_snd_snd (h : IsPull E r H) (s : ℝ) (q w : ℝ × ℝ × ℝ) :
    (fderiv ℝ (H s) q w).2.2 = w.2.2 := by
  obtain ⟨L, hL⟩ : ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, ∀ p, L p = p.2.2 :=
    ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)), fun p => rfl⟩
  have hd : DifferentiableAt ℝ (H s) q := (h.contDiff_stage s).differentiable (by simp) q
  have e1 : (fun p => L (H s p)) = L := funext fun p => by rw [hL, hL, h.snd_snd]
  have e2 : fderiv ℝ (fun p => L (H s p)) q = L.comp (fderiv ℝ (H s) q) :=
    (L.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  rw [e1, ContinuousLinearMap.fderiv] at e2
  have e3 := congrArg (fun M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => M w) e2
  simp only [ContinuousLinearMap.comp_apply] at e3
  rw [hL, hL] at e3
  exact e3.symm

/-- **The stages of a pull carry a tangle whose heights separate its points near the points of
the pull.**  Let the points `E e` lie horizontally inside the box of `S`, let every end point of
`S` be one of them, and suppose that within the distance `3 r` of each `E e` two points of `S` at
the same height are equal and no velocity of `S` is horizontal.  Then the stages `H s`,
`0 ≤ s ≤ 1`, carry `S`. -/
theorem isCarriedBy [Finite ι] (h : IsPull E r H) (S : TangleB a c)
    (hE : ∀ e, (E e).1 ∈ Ioo 0 S.width ∧ (E e).2.1 ∈ Ioo (-1 : ℝ) 1)
    (hend : ∀ i, (∃ e, S.arc i 0 = E e) ∧ ∃ e, S.arc i 1 = E e)
    (hinj : ∀ e, ∀ q ∈ S.carrier, ∀ q' ∈ S.carrier, dist q (E e) < 3 * r →
      dist q' (E e) < 3 * r → q.2.2 = q'.2.2 → q = q')
    (hreg : ∀ e, ∀ q ∈ S.orientedCarrier, dist q.1 (E e) < 3 * r → q.2.2.2 ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S.IsCarriedBy (H s) := by
  have hfar : ∀ q, (¬ ∃ e, dist q (E e) < 3 * r) → ∀ e, 2 * r ≤ dist q (E e) := fun q hq e => by
    have := not_lt.1 fun hlt => hq ⟨e, hlt⟩
    linarith [h.pos]
  refine ⟨h.contDiff_stage s, fun q hq q' hq' heq => ?_, fun q hq hzero => ?_,
    fun p hp hbox => ?_, fun i => ?_, fun i => ?_⟩
  · have hz : q.2.2 = q'.2.2 := by rw [← h.snd_snd s q, ← h.snd_snd s q', heq]
    by_cases hq1 : ∃ e, dist q (E e) < 3 * r
    · obtain ⟨e, he⟩ := hq1
      refine hinj e q hq q' hq' he ?_ hz
      by_contra hcon
      have h1 := h.dist_apply_lt hs he
      have h2 := h.le_dist_apply hs (not_lt.1 hcon)
      rw [heq] at h1
      linarith
    · by_cases hq2 : ∃ e, dist q' (E e) < 3 * r
      · obtain ⟨e, he⟩ := hq2
        have h1 := h.dist_apply_lt hs he
        have h2 := h.le_dist_apply hs (not_lt.1 fun hlt => hq1 ⟨e, hlt⟩)
        rw [heq] at h2
        linarith
      · rw [h.off s q (hfar q hq1), h.off s q' (hfar q' hq2)] at heq
        exact heq
  · by_cases hq1 : ∃ e, dist q.1 (E e) < 3 * r
    · obtain ⟨e, he⟩ := hq1
      refine hreg e q hq he ?_
      rw [← h.fderiv_snd_snd s q.1 q.2, hzero]
      rfl
    · have hopen : IsOpen {p : ℝ × ℝ × ℝ | ∀ e, 2 * r < dist p (E e)} := by
        have : {p : ℝ × ℝ × ℝ | ∀ e, 2 * r < dist p (E e)} =
            ⋂ e, {p : ℝ × ℝ × ℝ | 2 * r < dist p (E e)} := by
          ext p
          simp
        rw [this]
        exact isOpen_iInter_of_finite fun e =>
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hmem : q.1 ∈ {p : ℝ × ℝ × ℝ | ∀ e, 2 * r < dist p (E e)} := fun e => by
        have := not_lt.1 fun hlt => hq1 ⟨e, hlt⟩
        linarith [h.pos]
      have hev : H s =ᶠ[𝓝 q.1] fun p => p := by
        filter_upwards [hopen.mem_nhds hmem] with p hp
        exact h.off s p fun e => (hp e).le
      rw [hev.fderiv_eq] at hzero
      have hid : fderiv ℝ (fun p : ℝ × ℝ × ℝ => p) q.1 = ContinuousLinearMap.id ℝ _ :=
        fderiv_fun_id
      rw [hid] at hzero
      exact S.snd_ne_zero_of_mem_orientedCarrier hq hzero
  · by_cases hq1 : ∃ e, dist p (E e) < 3 * r
    · obtain ⟨e, he⟩ := hq1
      obtain ⟨l, hl0, hl1, -, e1⟩ := h.near s p e he
      have hk0 : 0 ≤ s * l := mul_nonneg hs.1 hl0
      have hk1 : s * l ≤ 1 := by nlinarith [hs.2, mul_nonneg hs.1 (sub_nonneg.2 hl1)]
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox
      rw [e1]
      have hx := sub_mul_sub_mem_Ioo (x := p.1) ⟨b1, b2⟩ (hE e).1 hk0 hk1
      have hy := sub_mul_sub_mem_Ioo (x := p.2.1) ⟨b3, b4⟩ (hE e).2 hk0 hk1
      exact ⟨hx.1, hx.2, hy.1, hy.2, b5, b6⟩
    · rwa [h.off s p (hfar p hq1)]
  · obtain ⟨e, he⟩ := (hend i).1
    rw [he, h.apply_self]
  · obtain ⟨e, he⟩ := (hend i).2
    rw [he, h.apply_self]

/-- The image of a tangle under the last stage of a pull has vertical ends, if the end points of
the tangle are points of the pull. -/
theorem hasVerticalEnds_image (h : IsPull E r H) {S : TangleB a c}
    (hend : ∀ i, (∃ e, S.arc i 0 = E e) ∧ ∃ e, S.arc i 1 = E e) (hc : S.IsCarriedBy (H 1)) :
    hc.image.HasVerticalEnds := by
  intro i
  have key : ∀ τ : ℝ, (∃ e, S.arc i τ = E e) → ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t - τ| < ε →
      (deriv (hc.image.arc i) t).1 = 0 ∧ (deriv (hc.image.arc i) t).2.1 = 0 := by
    rintro τ ⟨e, he⟩
    have hcont : ContinuousAt (S.arc i) τ := (S.arc_contDiff i).continuous.continuousAt
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hcont r h.pos
    refine ⟨ε, hε, fun t ht => ?_⟩
    have hopen : IsOpen {t' : ℝ | |t' - τ| < ε} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hev : hc.image.arc i =ᶠ[𝓝 t] fun t' => ((E e).1, (E e).2.1, (S.arc i t').2.2) := by
      filter_upwards [hopen.mem_nhds ht] with t' ht'
      have hd : dist (S.arc i t') (E e) ≤ r := by
        rw [← he]
        exact (hball (by rwa [Real.dist_eq])).le
      rw [IsCarriedBy.image_arc, h.apply_one hd]
    have hz : HasDerivAt (fun t' => (S.arc i t').2.2) (deriv (S.arc i) t).2.2 t :=
      (hasDerivAt_coords
        ((S.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt).2.2
    have hd : HasDerivAt (fun t' => ((E e).1, (E e).2.1, (S.arc i t').2.2))
        ((0 : ℝ), (0 : ℝ), (deriv (S.arc i) t).2.2) t :=
      (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk hz)
    rw [hev.deriv_eq, hd.deriv]
    exact ⟨rfl, rfl⟩
  obtain ⟨ε₀, hε₀, h0⟩ := key 0 (hend i).1
  obtain ⟨ε₁, hε₁, h1⟩ := key 1 (hend i).2
  refine ⟨min ε₀ ε₁ / 2, by positivity, fun t ht => ?_⟩
  have hm0 : min ε₀ ε₁ ≤ ε₀ := min_le_left _ _
  have hm1 : min ε₀ ε₁ ≤ ε₁ := min_le_right _ _
  have hmp : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  rcases ht with ht | ht
  · exact h0 t (by rw [sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
  · exact h1 t (by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1])

end IsPull

/-! ### Tangles with transversal ends -/

/-- **Near a transversal end point the heights separate the points of a tangle.**  If no arc of
`S` is tangent to a face at an end point, then within some distance of each end point two points
of `S` at the same height are equal, and no velocity of `S` is horizontal. -/
theorem exists_pull_radius (S : TangleB a c)
    (ht : ∀ i, (deriv (S.arc i) 0).2.2 ≠ 0 ∧ (deriv (S.arc i) 1).2.2 ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ e : Fin a × Bool,
      (∀ q ∈ S.carrier, ∀ q' ∈ S.carrier, dist q (S.endPoint e) < ρ →
        dist q' (S.endPoint e) < ρ → q.2.2 = q'.2.2 → q = q') ∧
      ∀ q ∈ S.orientedCarrier, dist q.1 (S.endPoint e) < ρ → q.2.2.2 ≠ 0 := by
  have key : ∀ e : Fin a × Bool, ∃ ρ : ℝ, 0 < ρ ∧
      (∀ q ∈ S.carrier, ∀ q' ∈ S.carrier, dist q (S.endPoint e) < ρ →
        dist q' (S.endPoint e) < ρ → q.2.2 = q'.2.2 → q = q') ∧
      ∀ q ∈ S.orientedCarrier, dist q.1 (S.endPoint e) < ρ → q.2.2.2 ≠ 0 := by
    rintro ⟨i, b⟩
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = if b then 1 else 0 := ⟨_, rfl⟩
    have hτI : τ ∈ Icc (0 : ℝ) 1 := by
      rw [hτ]
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hpt : S.endPoint (i, b) = S.arc i τ := by rw [hτ]; rfl
    obtain ⟨z, hz⟩ : ∃ z : ℝ → ℝ, z = fun t => (S.arc i t).2.2 := ⟨_, rfl⟩
    have hzs : ContDiff ℝ ∞ z := by
      rw [hz]
      exact (contDiff_snd.comp contDiff_snd).comp (S.arc_contDiff i)
    have hzd : ∀ t, deriv z t = (deriv (S.arc i) t).2.2 := fun t => by
      rw [hz]
      exact (hasDerivAt_coords
        ((S.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt).2.2.deriv
    have hne : deriv z τ ≠ 0 := by
      rw [hzd, hτ]
      split_ifs
      · exact (ht i).2
      · exact (ht i).1
    have hopen : IsOpen {t : ℝ | deriv z t ≠ 0} :=
      isOpen_ne_fun (hzs.continuous_deriv (by simp)) continuous_const
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen τ hne
    obtain ⟨ρ, hρ, hnear⟩ := Metric.eventually_nhds_iff.1
      (S.eventually_mem_carrier_imp_arc i hτI (Metric.ball_mem_nhds τ hη))
    refine ⟨ρ, hρ, fun q hq q' hq' hd hd' hzz => ?_, fun q hq hd => ?_⟩
    · rw [hpt] at hd hd'
      obtain ⟨t, ⟨ht1, -⟩, rfl⟩ := hnear hd hq
      obtain ⟨t', ⟨ht1', -⟩, rfl⟩ := hnear hd' hq'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht1 ht1'
      have hzz' : z t = z t' := by rw [hz]; exact hzz
      by_contra hcon
      have htt : t ≠ t' := fun e => hcon (by rw [e])
      rcases lt_or_gt_of_ne htt with hlt | hlt
      · obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero hlt hzs.continuous.continuousOn hzz'
        have hξm : ξ ∈ Metric.ball τ η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        exact hball hξm hξ0
      · obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero hlt hzs.continuous.continuousOn hzz'.symm
        have hξm : ξ ∈ Metric.ball τ η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        exact hball hξm hξ0
    · rw [hpt] at hd
      obtain ⟨t, ⟨ht1, ht2⟩, e⟩ := hnear hd (S.mem_carrier_iff_exists.2 ⟨q.2, hq⟩)
      have h1 : (S.arc i t, deriv (S.arc i) t) ∈ S.orientedCarrier := by
        simpa using S.mem_orientedCarrier_arc i ht2 one_pos
      have h2 : (S.arc i t, q.2) ∈ S.orientedCarrier := by rw [e]; exact hq
      obtain ⟨k, hk, ek⟩ := S.exists_pos_smul_eq_of_mem_orientedCarrier h1 h2
      rw [ek]
      show k * (deriv (S.arc i) t).2.2 ≠ 0
      rw [← hzd]
      exact mul_ne_zero hk.ne' (hball ht1)
  choose ρ hρ hP using key
  obtain ⟨ρ₀, hρ₀, hle⟩ := NormalBand.exists_pos_forall_le ρ hρ
  exact ⟨ρ₀, hρ₀, fun e => ⟨fun q hq q' hq' hd hd' =>
    (hP e).1 q hq q' hq' (hd.trans_le (hle e)) (hd'.trans_le (hle e)),
    fun q hq hd => (hP e).2 q hq (hd.trans_le (hle e))⟩⟩

section Product

variable {a₁ c₁ a₂ c₂ : ℕ} {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- The points at which two stacked tangles end: the end points of the lower tangle `S₂`, and
the end points of the upper tangle `S₁` moved up by the height of `S₂`. -/
def stackPoints (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) : Set (ℝ × ℝ × ℝ) :=
  range S₂.endPoint ∪ range fun e => S₁.endPoint e + (0, 0, S₂.height)

/-- Two stacked tangles end at finitely many points. -/
theorem finite_stackPoints (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) :
    (stackPoints S₁ S₂).Finite :=
  (finite_range _).union (finite_range _)

/-- The end points of the arcs of the lower of two stacked tangles are points at which the two
tangles end. -/
theorem exists_arc_eq_stackPoint (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (i : Fin a₂) :
    (∃ e : stackPoints S₁ S₂, S₂.arc i 0 = (e : ℝ × ℝ × ℝ)) ∧
      ∃ e : stackPoints S₁ S₂, S₂.arc i 1 = (e : ℝ × ℝ × ℝ) :=
  ⟨⟨⟨_, Or.inl (mem_range_self (i, false))⟩, (S₂.endPoint_false i).symm⟩,
    ⟨⟨_, Or.inl (mem_range_self (i, true))⟩, (S₂.endPoint_true i).symm⟩⟩

/-- The end points of the arcs of the upper of two stacked tangles are, moved up by the height
of the lower one, points at which the two tangles end. -/
theorem exists_arc_eq_stackPoint_sub (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (i : Fin a₁) :
    (∃ e : stackPoints S₁ S₂, S₁.arc i 0 = (e : ℝ × ℝ × ℝ) - (0, 0, S₂.height)) ∧
      ∃ e : stackPoints S₁ S₂, S₁.arc i 1 = (e : ℝ × ℝ × ℝ) - (0, 0, S₂.height) :=
  ⟨⟨⟨_, Or.inr (mem_range_self (i, false))⟩, by
      show S₁.arc i 0 = S₁.endPoint (i, false) + (0, 0, S₂.height) - (0, 0, S₂.height)
      rw [add_sub_cancel_right, S₁.endPoint_false]⟩,
    ⟨⟨_, Or.inr (mem_range_self (i, true))⟩, by
      show S₁.arc i 1 = S₁.endPoint (i, true) + (0, 0, S₂.height) - (0, 0, S₂.height)
      rw [add_sub_cancel_right, S₁.endPoint_true]⟩⟩

/-- In a product, a point at which one of the two stacked factors ends and near which the
lower factor has a point is an end point of the lower factor: the upper end points of the upper
factor are far from the lower factor, and its lower end points are end points of the lower
factor. -/
theorem IsProduct.exists_endPoint_eq_of_dist_lt (h : IsProduct S₁ S₂ T) {E q : ℝ × ℝ × ℝ}
    {ρ : ℝ} (hE : E ∈ stackPoints S₁ S₂)
    (hρ : ρ ≤ S₁.height) (hq : q ∈ S₂.carrier) (hd : dist q E < ρ) :
    ∃ e, E = S₂.endPoint e := by
  rcases hE with ⟨e₂, rfl⟩ | ⟨e₁, rfl⟩
  · exact ⟨e₂, rfl⟩
  · rcases (S₁.endPoint_mem_endLines e₁).2.2.2 with hz | hz
    · obtain ⟨i', he₂⟩ := h.exists_endPoint_eq_add e₁.1 e₁.2 hz
      exact ⟨(i', !e₁.2), he₂.symm⟩
    · exfalso
      rw [dist_lt_iff] at hd
      have h1 := (S₂.snd_snd_mem_Icc_of_mem_carrier hq).2
      have h2 := (abs_lt.1 hd.2.2).1
      simp only [Prod.snd_add, hz] at h2
      linarith

/-- In a product, a point at which one of the two stacked factors ends and near which, moved
down by the height of the lower factor, the upper factor has a point is, moved down, an end
point of the upper factor. -/
theorem IsProduct.exists_endPoint_eq_sub_of_dist_lt (h : IsProduct S₁ S₂ T) {E q : ℝ × ℝ × ℝ}
    {ρ : ℝ} (hE : E ∈ stackPoints S₁ S₂)
    (hρ : ρ ≤ S₂.height) (hq : q ∈ S₁.carrier) (hd : dist q (E - (0, 0, S₂.height)) < ρ) :
    ∃ e, E - (0, 0, S₂.height) = S₁.endPoint e := by
  rcases hE with ⟨e₂, rfl⟩ | ⟨e₁, rfl⟩
  · rcases (S₂.endPoint_mem_endLines e₂).2.2.2 with hz | hz
    · exfalso
      rw [dist_lt_iff] at hd
      have h1 := (S₁.snd_snd_mem_Icc_of_mem_carrier hq).1
      have h2 := (abs_lt.1 hd.2.2).2
      simp only [Prod.snd_sub, hz] at h2
      linarith
    · obtain ⟨i', he₁⟩ := h.exists_endPoint_eq_sub e₂.1 e₂.2 hz
      exact ⟨(i', !e₂.2), he₁.symm⟩
  · exact ⟨e₁, add_sub_cancel_right _ _⟩

/-- **A pull for the two factors of a product with transversal ends.**  Let `T` be a product of
`S₁` and `S₂`, no arc of which is tangent to a face of its box at an end point.  Then there are
pulls of arbitrarily small radius `r` towards the vertical lines through the points at which the
two stacked factors end, whose stages carry the lower factor and, conjugated by the translation
by the height of the lower factor, the upper factor; within the distance `3 r` of these points
no velocity of the factors is horizontal. -/
theorem IsProduct.exists_isPull (h : IsProduct S₁ S₂ T)
    (ht₁ : ∀ i, (deriv (S₁.arc i) 0).2.2 ≠ 0 ∧ (deriv (S₁.arc i) 1).2.2 ≠ 0)
    (ht₂ : ∀ i, (deriv (S₂.arc i) 0).2.2 ≠ 0 ∧ (deriv (S₂.arc i) 1).2.2 ≠ 0) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ (r : ℝ) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), r ≤ r₀ ∧ 3 * r ≤ S₁.height ∧
      3 * r ≤ S₂.height ∧
      IsPull (fun e : stackPoints S₁ S₂ => (e : ℝ × ℝ × ℝ)) r H ∧
      (∀ u ∈ Icc (0 : ℝ) 1, S₂.IsCarriedBy (H u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        S₁.IsCarriedBy fun p => H u (p + (0, 0, S₂.height)) - (0, 0, S₂.height)) ∧
      (∀ E ∈ stackPoints S₁ S₂, ∀ q ∈ S₂.orientedCarrier, dist q.1 E < 3 * r → q.2.2.2 ≠ 0) ∧
      ∀ E ∈ stackPoints S₁ S₂, ∀ q ∈ S₁.orientedCarrier,
        dist q.1 (E - (0, 0, S₂.height)) < 3 * r → q.2.2.2 ≠ 0 := by
  classical
  have hp₁ := S₁.height_pos
  have hp₂ := S₂.height_pos
  -- the points towards whose vertical lines space is pulled: all end points of the factors
  obtain ⟨P, hP⟩ : ∃ P : Set (ℝ × ℝ × ℝ), P = stackPoints S₁ S₂ := ⟨_, rfl⟩
  rw [← hP]
  have hPfin : P.Finite := by
    rw [hP]
    exact finite_stackPoints S₁ S₂
  have : Fintype P := hPfin.fintype
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_forall_le_dist_of_injective
    (E := fun e : P => (e : ℝ × ℝ × ℝ)) Subtype.val_injective
  obtain ⟨ρ₁, hρ₁, hR₁⟩ := exists_pull_radius S₁ ht₁
  obtain ⟨ρ₂, hρ₂, hR₂⟩ := exists_pull_radius S₂ ht₂
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min r₀ (min (δ / 6) (min (ρ₁ / 3) (min (ρ₂ / 3)
      (min (S₁.height / 3) (S₂.height / 3))))) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_min hr₀ (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))))
  have hrr : r ≤ r₀ := by rw [hr]; exact min_le_left _ _
  have hr6 : 6 * r ≤ δ := by
    have : r ≤ δ / 6 := by rw [hr]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr1 : 3 * r ≤ ρ₁ := by
    have : r ≤ ρ₁ / 3 := by
      rw [hr]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hr2 : 3 * r ≤ ρ₂ := by
    have : r ≤ ρ₂ / 3 := by
      rw [hr]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hrh1 : 3 * r ≤ S₁.height := by
    have : r ≤ S₁.height / 3 := by
      rw [hr]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  have hrh2 : 3 * r ≤ S₂.height := by
    have : r ≤ S₂.height / 3 := by
      rw [hr]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    linarith
  obtain ⟨H, hH⟩ := TangleB.exists_isPull (fun e : P => (e : ℝ × ℝ × ℝ)) hr0
    (fun e e' hne => hr6.trans (hsep e e' hne))
  have hH₁ := hH.conj (0, 0, S₂.height)
  -- the lower factor
  have hE₂ : ∀ e : P, (e : ℝ × ℝ × ℝ).1 ∈ Ioo 0 S₂.width ∧
      (e : ℝ × ℝ × ℝ).2.1 ∈ Ioo (-1 : ℝ) 1 := by
    rintro ⟨p, hp⟩
    rw [hP] at hp
    rcases hp with ⟨e₂, rfl⟩ | ⟨e₁, rfl⟩
    · obtain ⟨b1, b2, b3, -⟩ := S₂.endPoint_mem_endLines e₂
      exact ⟨⟨b1, b2⟩, by show (S₂.endPoint e₂).2.1 ∈ Ioo (-1 : ℝ) 1; rw [b3]; norm_num⟩
    · obtain ⟨b1, b2, b3, -⟩ := S₁.endPoint_mem_endLines e₁
      refine ⟨⟨by simpa using b1, by simpa [h.1] using b2⟩, ?_⟩
      simp only [Prod.snd_add, Prod.fst_add, b3, add_zero]
      norm_num
  have hend₂ : ∀ i, (∃ e : P, S₂.arc i 0 = (e : ℝ × ℝ × ℝ)) ∧
      ∃ e : P, S₂.arc i 1 = (e : ℝ × ℝ × ℝ) := by
    rw [hP]
    exact exists_arc_eq_stackPoint S₁ S₂
  have hloc₂ : ∀ E ∈ P, (∀ q ∈ S₂.carrier, ∀ q' ∈ S₂.carrier, dist q E < 3 * r →
      dist q' E < 3 * r → q.2.2 = q'.2.2 → q = q') ∧
      ∀ q ∈ S₂.orientedCarrier, dist q.1 E < 3 * r → q.2.2.2 ≠ 0 := by
    intro E hE
    refine ⟨fun q hq q' hq' hd hd' => ?_, fun q hq hd => ?_⟩
    · obtain ⟨e₂, rfl⟩ := h.exists_endPoint_eq_of_dist_lt (hP ▸ hE) hrh1 hq hd
      exact (hR₂ e₂).1 q hq q' hq' (hd.trans_le hr2) (hd'.trans_le hr2)
    · obtain ⟨e₂, rfl⟩ := h.exists_endPoint_eq_of_dist_lt (hP ▸ hE) hrh1
        (S₂.mem_carrier_iff_exists.2 ⟨q.2, hq⟩) hd
      exact (hR₂ e₂).2 q hq (hd.trans_le hr2)
  have hc₂ : ∀ u ∈ Icc (0 : ℝ) 1, S₂.IsCarriedBy (H u) := fun u hu =>
    hH.isCarriedBy S₂ hE₂ hend₂ (fun e => (hloc₂ e e.2).1) (fun e => (hloc₂ e e.2).2) hu
  -- the upper factor
  have hE₁ : ∀ e : P, ((e : ℝ × ℝ × ℝ) - (0, 0, S₂.height)).1 ∈ Ioo 0 S₁.width ∧
      ((e : ℝ × ℝ × ℝ) - (0, 0, S₂.height)).2.1 ∈ Ioo (-1 : ℝ) 1 := by
    intro e
    obtain ⟨⟨b1, b2⟩, b3⟩ := hE₂ e
    refine ⟨⟨by simpa using b1, by simpa [h.1] using b2⟩, by simpa using b3⟩
  have hend₁ : ∀ i, (∃ e : P, S₁.arc i 0 = (e : ℝ × ℝ × ℝ) - (0, 0, S₂.height)) ∧
      ∃ e : P, S₁.arc i 1 = (e : ℝ × ℝ × ℝ) - (0, 0, S₂.height) := by
    rw [hP]
    exact exists_arc_eq_stackPoint_sub S₁ S₂
  have hloc₁ : ∀ E ∈ P, (∀ q ∈ S₁.carrier, ∀ q' ∈ S₁.carrier,
      dist q (E - (0, 0, S₂.height)) < 3 * r →
      dist q' (E - (0, 0, S₂.height)) < 3 * r → q.2.2 = q'.2.2 → q = q') ∧
      ∀ q ∈ S₁.orientedCarrier, dist q.1 (E - (0, 0, S₂.height)) < 3 * r → q.2.2.2 ≠ 0 := by
    intro E hE
    refine ⟨fun q hq q' hq' hd hd' => ?_, fun q hq hd => ?_⟩
    · obtain ⟨e₁, he⟩ := h.exists_endPoint_eq_sub_of_dist_lt (hP ▸ hE) hrh2 hq hd
      rw [he] at hd hd'
      exact (hR₁ e₁).1 q hq q' hq' (hd.trans_le hr1) (hd'.trans_le hr1)
    · obtain ⟨e₁, he⟩ := h.exists_endPoint_eq_sub_of_dist_lt (hP ▸ hE) hrh2
        (S₁.mem_carrier_iff_exists.2 ⟨q.2, hq⟩) hd
      rw [he] at hd
      exact (hR₁ e₁).2 q hq (hd.trans_le hr1)
  have hc₁ : ∀ u ∈ Icc (0 : ℝ) 1,
      S₁.IsCarriedBy fun p => H u (p + (0, 0, S₂.height)) - (0, 0, S₂.height) := fun u hu =>
    hH₁.isCarriedBy S₁ hE₁ hend₁ (fun e => (hloc₁ e e.2).1) (fun e => (hloc₁ e e.2).2) hu
  exact ⟨r, H, hrr, hrh1, hrh2, hH, hc₂, hc₁, fun E hE => (hloc₂ E hE).2,
    fun E hE => (hloc₁ E hE).2⟩

/-- **A product of tangles with transversal ends has a normal form with vertical ends.**  Let
`T` be a product of `S₁` and `S₂`, no arc of which is tangent to a face of its box at an end
point.  Then `S₁`, `S₂` and `T` are fixed-end isotopic to tangles `S₁'`, `S₂'` and `T'` such that
`T'` is a product of `S₁'` and `S₂'` and the arcs of `S₁'` and `S₂'` are vertical near their end
points. -/
theorem IsProduct.exists_hasVerticalEnds_of_transversal (h : IsProduct S₁ S₂ T)
    (ht₁ : ∀ i, (deriv (S₁.arc i) 0).2.2 ≠ 0 ∧ (deriv (S₁.arc i) 1).2.2 ≠ 0)
    (ht₂ : ∀ i, (deriv (S₂.arc i) 0).2.2 ≠ 0 ∧ (deriv (S₂.arc i) 1).2.2 ≠ 0) :
    ∃ (S₁' : TangleB a₁ c₁) (S₂' : TangleB a₂ c₂) (T' : TangleB a c),
      S₁.FixedEndIsotopic S₁' ∧ S₂.FixedEndIsotopic S₂' ∧ T.FixedEndIsotopic T' ∧
      IsProduct S₁' S₂' T' ∧ S₁'.HasVerticalEnds ∧ S₂'.HasVerticalEnds := by
  obtain ⟨r, H, -, -, -, hH, hc₂, hc₁, -, -⟩ := h.exists_isPull ht₁ ht₂ one_pos
  obtain ⟨T', hT, hS₁, hS₂, hprod⟩ :=
    h.exists_fixedEndIsotopic_image hH.contDiff hH.zero hc₂ hc₁
  exact ⟨_, _, T', hS₁, hS₂, hT, hprod,
    (hH.conj (0, 0, S₂.height)).hasVerticalEnds_image (exists_arc_eq_stackPoint_sub S₁ S₂) _,
    hH.hasVerticalEnds_image (exists_arc_eq_stackPoint S₁ S₂) _⟩

end Product

end TangleB
