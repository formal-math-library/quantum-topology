/-
The transversals through the ball of the members of a skein triple stand over the standard cores.
-/
import Canon.Lemmas.Skein.BigonRules.Transversal
import Canon.Lemmas.Skein.BigonRules.Picture
import Canon.Lemmas.Skein.Wall.RealisationUnique
import Canon.Skein.TangleRelations

/-!
# Standing transversals of the three members of a skein triple

A parametrisation of a member of a skein triple of stated tangles of the strip, in the form
which `Skein.StatedTangle.exists_param_runsAlong_standing_of_isSkeinTriple` gives, has
transversals through the ball of the chart `φ` which *stand*: each is a segment
`t ↦ φ (q + (e t / 4) e₃)` over a point `q` of the standard ball.  Here these points are
identified: the transversals through the ball are exactly the standing segments over the cores
of the standard picture, which are the two hypotheses of
`Skein.Bigon.mem_framing_iff_of_isBoxModel`.

## Main results

* `Skein.Bigon.standing_crossing`: the first member and the cores of the standard crossing.
* `Skein.Bigon.standing_aSmoothing`, `Skein.Bigon.standing_bSmoothing`: the second and the third
  member and the cores of the two smoothings.

## Implementation notes

The points of the bands in the ball are the image of the standard picture, and `φ` is injective
on the ball.  So the point `q` under a transversal is a point of the picture, with all the
points of its standing segment which are in the ball
(`Skein.Bigon.exists_standing_of_isTransversal`).  For the smoothings `q` is in the plane of
the picture, hence on a core.  For the crossing the two end points of the segment, at the
heights `q 2 ± 1/4`, are points of the two standing ribbons, which are of half-width `1/4` and
apart over the origin: so `q` is on a core (`Skein.Bigon.mem_crossingCore_of_ends`).
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m : ℕ}

/-- A point of `ℝ³` is the vector of its three coordinates. -/
private theorem vec_coord (q : EuclideanSpace ℝ (Fin 3)) : !₂[q 0, q 1, q 2] = q := by
  ext i
  fin_cases i <;> rfl

/-- A vector of `ℝ³` is in the standard ball if and only if its three coordinates are in
`[-3, 3]`. -/
private theorem vec_mem_standardBall {x y z : ℝ} :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall ↔
      |x| ≤ 3 ∧ |y| ≤ 3 ∧ |z| ≤ 3 := by
  simp [standardBall, Fin.forall_fin_succ]

/-- The standing segment of length `1/2` over a point of the standard ball in the slab
`|z| ≤ 5/2` stays in the standard ball. -/
theorem standing_mem_standardBall {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall)
    (hq2 : |q 2| ≤ 5 / 2) {e : ℝ} (he : |e| = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (!₂[q 0, q 1, q 2 + e * t / 4] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
  refine vec_mem_standardBall.2 ⟨hq 0, hq 1, ?_⟩
  have h1 : |e * t| ≤ 1 := by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 ht
  rw [abs_le] at hq2 h1 ⊢
  constructor <;> linarith [h1.1, h1.2, hq2.1, hq2.2]

/-- The half `[-1/2, 1/2]` of the transversal parameters is in `[-1, 1]`. -/
private theorem Icc_half_subset : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Icc (-1 : ℝ) 1 := fun _ ht =>
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The transversals of a system of bands through the ball of a chart stand over points of the
picture, when they stand over points of the standard ball and the points of the bands in the
ball are the image of the picture `D`: a transversal through the ball is the standing segment
over a point `q`, and every point of the whole standing segment over `q` which is in the
standard ball is a point of `D`. -/
theorem exists_standing_of_isTransversal
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : InjOn φ standardBall) {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hset : bandSystemSet c a ∩ φ '' standardBall = φ '' (D ∩ standardBall)) {e : ℝ}
    {Q : EuclideanSpace ℝ (Fin 3) → Prop}
    (hst : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∈ φ '' standardBall →
      ∃ q ∈ standardBall, Q q ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + e * t / 4])
    {f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hf : IsTransversal c a f)
    (h0 : f 0 ∈ φ '' standardBall) :
    ∃ q ∈ standardBall, Q q ∧
      (∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), f t = φ !₂[q 0, q 1, q 2 + e * t / 4]) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, (!₂[q 0, q 1, q 2 + e * t / 4] : EuclideanSpace ℝ (Fin 3)) ∈
        standardBall → (!₂[q 0, q 1, q 2 + e * t / 4] : EuclideanSpace ℝ (Fin 3)) ∈ D := by
  obtain ⟨k, s, hs, hk⟩ := hf
  have hcore : core c a k s = f 0 := by
    rw [← hk 0 ⟨by norm_num, by norm_num⟩]
    cases k <;> rfl
  obtain ⟨q, hq, hQ, hqt⟩ := hst k s hs (hcore ▸ h0)
  refine ⟨q, hq, hQ, fun t ht => (hk t ht).symm.trans (hqt t (Icc_half_subset ht)),
    fun t ht hmem => ?_⟩
  have h1 : φ !₂[q 0, q 1, q 2 + e * t / 4] ∈ bandSystemSet c a ∩ φ '' standardBall :=
    ⟨hqt t ht ▸ mem_bandSystemSet_iff_elim.2 ⟨k, s, hs, t, ht, rfl⟩,
      mem_image_of_mem φ hmem⟩
  rw [hset] at h1
  obtain ⟨p, hp, hpe⟩ := h1
  exact hφ hp.2 hmem hpe ▸ hp.1

/-- A standing segment over a point of a picture in the plane `z = 0` is a transversal of the
system of bands whose points in the ball of the chart are the image of the picture, when the
transversals which meet the ball stay in it and stand over points of the plane. -/
theorem isTransversal_of_mem_picture
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : InjOn φ standardBall) {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hset : bandSystemSet c a ∩ φ '' standardBall = φ '' (D ∩ standardBall))
    (hin : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a x (s, t) ∈ φ '' standardBall →
      ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim c a x (s, t') ∈ φ '' standardBall)
    {e : ℝ} (he : |e| = 1)
    (hst : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∈ φ '' standardBall →
      ∃ q ∈ standardBall, q 2 = 0 ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + e * t / 4])
    {x : ℝ × ℝ × ℝ} (hx2 : x.2.2 = 0)
    (hx : (!₂[x.1, x.2.1, x.2.2] : EuclideanSpace ℝ (Fin 3)) ∈ D ∩ standardBall) :
    IsTransversal c a fun t => φ !₂[x.1, x.2.1, x.2.2 + e * t / 4] := by
  have h1 : φ !₂[x.1, x.2.1, x.2.2] ∈ bandSystemSet c a ∩ φ '' standardBall :=
    hset ▸ mem_image_of_mem φ hx
  obtain ⟨k, s, hs, t₁, ht₁, hk⟩ := mem_bandSystemSet_iff_elim.1 h1.1
  have hcore : core c a k s ∈ φ '' standardBall := by
    have := hin k s hs t₁ ht₁ (hk ▸ h1.2) 0 ⟨by norm_num, by norm_num⟩
    cases k <;> exact this
  obtain ⟨q, hq, hq2, hqt⟩ := hst k s hs hcore
  have hmem : (!₂[q 0, q 1, q 2 + e * t₁ / 4] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
    standing_mem_standardBall hq (by rw [hq2]; norm_num) he ht₁
  have heq : (!₂[q 0, q 1, q 2 + e * t₁ / 4] : EuclideanSpace ℝ (Fin 3)) =
      !₂[x.1, x.2.1, x.2.2] := hφ hmem hx.2 ((hqt t₁ ht₁).symm.trans hk)
  have h0 : q 0 = x.1 := by simpa using congrFun (congrArg WithLp.ofLp heq) 0
  have h1' : q 1 = x.2.1 := by simpa using congrFun (congrArg WithLp.ofLp heq) 1
  refine ⟨k, s, hs, fun t ht => ?_⟩
  rw [hqt t (Icc_half_subset ht), h0, h1', hq2, hx2]

/-- A standing segment over a point of the core of a ribbon of the standard crossing is a
transversal of the system of bands of which the ribbon is a lengthwise piece, when the
transversals through the ball stand over points of the ball. -/
theorem isTransversal_of_isCrossStrip
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : InjOn φ standardBall) {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {e : ℝ}
    (hst : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∈ φ '' standardBall →
      ∃ q ∈ standardBall, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + e * t / 4])
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ)
    {u : ℝ} (hu : u ∈ Icc (-3 : ℝ) 3) {x : ℝ × ℝ × ℝ}
    (hx : σ (u, 0) = !₂[x.1, x.2.1, x.2.2]) (hmem : σ (u, 0) ∈ standardBall) :
    IsTransversal c a fun t => φ !₂[x.1, x.2.1, x.2.2 + e * t / 4] := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key : ∀ (k : Fin n ⊕ Fin m) (s : ℝ), s ∈ coreDom (n := n) (m := m) k →
      core c a k s = φ (σ (u, 0)) → Sum.elim c a k (s, 0) = core c a k s →
      IsTransversal c a fun t => φ !₂[x.1, x.2.1, x.2.2 + e * t / 4] := by
    intro k s hs hcore hk0
    obtain ⟨q, hq, hqt⟩ := hst k s hs (hcore ▸ mem_image_of_mem φ hmem)
    have heq : q = σ (u, 0) := by
      refine hφ hq hmem ?_
      have := hqt 0 h0
      rw [hk0, hcore] at this
      rw [this]
      simp [vec_coord]
    have h0' : q 0 = x.1 := by rw [heq, hx]; rfl
    have h1' : q 1 = x.2.1 := by rw [heq, hx]; rfl
    have h2' : q 2 = x.2.2 := by rw [heq, hx]; rfl
    exact ⟨k, s, hs, fun t ht => by rw [hqt t (Icc_half_subset ht), h0', h1', h2']⟩
  rcases hσ with ⟨i, t₀, c₀, e₀, -, -, h⟩ | ⟨j, t₀, c₀, e₀, -, -, h⟩
  · refine key (Sum.inl i) (t₀ + c₀ * u) (mem_univ _) ?_ rfl
    have := h u hu 0 h0
    rwa [mul_zero] at this
  · have := h u hu 0 h0
    rw [mul_zero] at this
    exact key (Sum.inr j) (t₀ + c₀ * u) ⟨this.1, this.2.1⟩ this.2.2 rfl

/-- Two points `(x, y, z ± 1/4)` of the standard crossing of ribbons have their middle `(x, y, z)`
on one of the two cores of the crossing. -/
theorem mem_crossingCore_of_ends {x y z : ℝ}
    (hp : (!₂[x, y, z + 1 / 4] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonCrossing)
    (hm : (!₂[x, y, z - 1 / 4] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonCrossing) :
    (x, y, z) ∈ FramedTangleB.crossingCore := by
  have hone : Real.smoothTransition (1 - (0 : ℝ) * 0) = 1 := by
    rw [mul_zero, sub_zero]
    exact Real.smoothTransition.one
  have hp' : (y = 0 ∧ |z + 1 / 4 - Real.smoothTransition (1 - x * x)| ≤ 1 / 4) ∨
      (x = 0 ∧ |z + 1 / 4 + Real.smoothTransition (1 - y * y)| ≤ 1 / 4) := hp
  have hm' : (y = 0 ∧ |z - 1 / 4 - Real.smoothTransition (1 - x * x)| ≤ 1 / 4) ∨
      (x = 0 ∧ |z - 1 / 4 + Real.smoothTransition (1 - y * y)| ≤ 1 / 4) := hm
  rcases hp' with ⟨hy, hp⟩ | ⟨hx, hp⟩ <;> rcases hm' with ⟨hy', hm⟩ | ⟨hx', hm⟩
  · refine Or.inl ⟨hy, ?_⟩
    rw [abs_le] at hp hm
    change z = Real.smoothTransition (1 - x * x)
    linarith [hp.1, hp.2, hm.1, hm.2]
  · exfalso
    rw [hx', hone] at hp
    rw [hy, hone] at hm
    rw [abs_le] at hp hm
    linarith [hp.1, hm.2]
  · exfalso
    rw [hy', hone] at hp
    rw [hx, hone] at hm
    rw [abs_le] at hp hm
    linarith [hp.2, hm.1]
  · refine Or.inr ⟨hx, ?_⟩
    rw [abs_le] at hp hm
    change z = -Real.smoothTransition (1 - y * y)
    linarith [hp.1, hp.2, hm.1, hm.2]

/-- **The crossing.**  The transversals through the ball of a parametrisation of the first
member of a skein triple, standing as
`Skein.StatedTangle.exists_param_runsAlong_standing_of_isSkeinTriple` says, are exactly the
standing segments over the cores of the standard crossing.  (A standing segment of length `1/2`
inside the two standing ribbons of the crossing is a transversal of one of them; the cores of
the two ribbons are cores of the parametrisation by `IsCrossStrip` / `IsArcCrossStrip`.) -/
theorem standing_crossing
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ)
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hset : bandSystemSet c a ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    (hover : IsCrossStrip c φ overRibbon ∨ IsArcCrossStrip a φ overRibbon)
    (hunder : IsCrossStrip c φ underRibbon ∨ IsArcCrossStrip a φ underRibbon)
    {e : ℝ} (he : |e| = 1)
    (hst : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∈ φ '' standardBall →
      ∃ q ∈ standardBall, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + e * t / 4]) :
    (∀ x ∈ FramedTangleB.crossingCore ∩ FramedTangleB.pictureCube,
      IsTransversal c a fun t => φ !₂[x.1, x.2.1, x.2.2 + e * t / 4]) ∧
    ∀ f, IsTransversal c a f → f 0 ∈ φ '' standardBall →
      ∃ x ∈ FramedTangleB.crossingCore ∩ FramedTangleB.pictureCube,
        ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), f t = φ !₂[x.1, x.2.1, x.2.2 + e * t / 4] := by
  constructor
  · rintro x ⟨hx | hx, hcube⟩
    · have hσ : overRibbon (x.1, 0) = !₂[x.1, x.2.1, x.2.2] := by
        simp [overRibbon, hx.1, hx.2]
      exact isTransversal_of_isCrossStrip hφ.2.2 hst hover (abs_le.1 hcube.1) hσ
        (hσ ▸ vec_mem_standardBall.2 hcube)
    · have hσ : underRibbon (x.2.1, 0) = !₂[x.1, x.2.1, x.2.2] := by
        simp [underRibbon, hx.1, hx.2]
      exact isTransversal_of_isCrossStrip hφ.2.2 hst hunder (abs_le.1 hcube.2.1) hσ
        (hσ ▸ vec_mem_standardBall.2 hcube)
  · intro f hf h0
    obtain ⟨q, hq, -, hqt, hD⟩ := exists_standing_of_isTransversal (Q := fun _ => True) hφ.2.2
      hset (fun x s hs hx => (hst x s hs hx).imp fun q hq => ⟨hq.1, trivial, hq.2⟩) hf h0
    have hqD : q ∈ ribbonCrossing := by
      have := hD 0 ⟨by norm_num, by norm_num⟩ (by simpa [vec_coord] using hq)
      simpa [vec_coord] using this
    have hq2 : |q 2| ≤ 5 / 2 := by
      have hb : ∀ u : ℝ, 0 ≤ Real.smoothTransition u ∧ Real.smoothTransition u ≤ 1 := fun u =>
        ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
      rcases hqD with ⟨-, h⟩ | ⟨-, h⟩
      · rw [abs_le] at h ⊢
        constructor <;> linarith [h.1, h.2, (hb (1 - q 0 * q 0)).1, (hb (1 - q 0 * q 0)).2]
      · rw [abs_le] at h ⊢
        constructor <;> linarith [h.1, h.2, (hb (1 - q 1 * q 1)).1, (hb (1 - q 1 * q 1)).2]
    have hends : ∀ t ∈ Icc (-1 : ℝ) 1,
        (!₂[q 0, q 1, q 2 + e * t / 4] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonCrossing := fun t ht =>
      hD t ht (standing_mem_standardBall hq hq2 he ht)
    have hp := hends 1 ⟨by norm_num, le_rfl⟩
    have hm := hends (-1) ⟨le_rfl, by norm_num⟩
    refine ⟨(q 0, q 1, q 2), ⟨?_, hq 0, hq 1, hq 2⟩, hqt⟩
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 he with rfl | rfl
    · rw [show q 2 + 1 * 1 / 4 = q 2 + 1 / 4 by ring] at hp
      rw [show q 2 + 1 * -1 / 4 = q 2 - 1 / 4 by ring] at hm
      exact mem_crossingCore_of_ends hp hm
    · rw [show q 2 + -1 * 1 / 4 = q 2 - 1 / 4 by ring] at hp
      rw [show q 2 + -1 * -1 / 4 = q 2 + 1 / 4 by ring] at hm
      exact mem_crossingCore_of_ends hm hp

/-- **The `A`-smoothing.**  The transversals through the ball of a parametrisation of the
second member of a skein triple, standing over points of the plane of the picture as
`Skein.StatedTangle.exists_param_runsAlong_standing_of_isSkeinTriple` says, are exactly the
standing segments over the cores of the standard `A`-smoothing.  (A point `φ x` with `x` on a
core in the cube is a point of a band by `hset`; its transversal stays in the ball by `hin` and
stands over a point `q` of the plane by `hst`; `φ` is injective on the ball, so `x = q`.) -/
theorem standing_aSmoothing
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ)
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hset : bandSystemSet c a ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall))
    (hin : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a x (s, t) ∈ φ '' standardBall →
      ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim c a x (s, t') ∈ φ '' standardBall)
    {e : ℝ} (he : |e| = 1)
    (hst : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∈ φ '' standardBall →
      ∃ q ∈ standardBall, q 2 = 0 ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + e * t / 4]) :
    (∀ x ∈ FramedTangleB.aSmoothingCore ∩ FramedTangleB.pictureCube,
      IsTransversal c a fun t => φ !₂[x.1, x.2.1, x.2.2 + e * t / 4]) ∧
    ∀ f, IsTransversal c a f → f 0 ∈ φ '' standardBall →
      ∃ x ∈ FramedTangleB.aSmoothingCore ∩ FramedTangleB.pictureCube,
        ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), f t = φ !₂[x.1, x.2.1, x.2.2 + e * t / 4] := by
  constructor
  · rintro x ⟨hx, hcube⟩
    refine isTransversal_of_mem_picture hφ.2.2 hset hin he hst hx.1
      ⟨?_, vec_mem_standardBall.2 hcube⟩
    simpa [hx.1] using hx.2
  · intro f hf h0
    obtain ⟨q, hq, hq2, hqt, hD⟩ := exists_standing_of_isTransversal hφ.2.2 hset hst hf h0
    have hqD : q ∈ ribbonASmoothing := by
      have := hD 0 ⟨by norm_num, by norm_num⟩ (by simpa [vec_coord] using hq)
      simpa [vec_coord] using this
    exact ⟨(q 0, q 1, q 2), ⟨⟨hq2, hqD.2⟩, hq 0, hq 1, hq 2⟩, hqt⟩

/-- **The `B`-smoothing.**  The transversals through the ball of a parametrisation of the
third member of a skein triple, standing over points of the plane of the picture, are exactly
the standing segments over the cores of the standard `B`-smoothing. -/
theorem standing_bSmoothing
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ)
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hset : bandSystemSet c a ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall))
    (hin : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a x (s, t) ∈ φ '' standardBall →
      ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim c a x (s, t') ∈ φ '' standardBall)
    {e : ℝ} (he : |e| = 1)
    (hst : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∈ φ '' standardBall →
      ∃ q ∈ standardBall, q 2 = 0 ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + e * t / 4]) :
    (∀ x ∈ FramedTangleB.bSmoothingCore ∩ FramedTangleB.pictureCube,
      IsTransversal c a fun t => φ !₂[x.1, x.2.1, x.2.2 + e * t / 4]) ∧
    ∀ f, IsTransversal c a f → f 0 ∈ φ '' standardBall →
      ∃ x ∈ FramedTangleB.bSmoothingCore ∩ FramedTangleB.pictureCube,
        ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), f t = φ !₂[x.1, x.2.1, x.2.2 + e * t / 4] := by
  constructor
  · rintro x ⟨hx, hcube⟩
    refine isTransversal_of_mem_picture hφ.2.2 hset hin he hst hx.1
      ⟨?_, vec_mem_standardBall.2 hcube⟩
    simpa [hx.1] using hx.2
  · intro f hf h0
    obtain ⟨q, hq, hq2, hqt, hD⟩ := exists_standing_of_isTransversal hφ.2.2 hset hst hf h0
    have hqD : q ∈ ribbonBSmoothing := by
      have := hD 0 ⟨by norm_num, by norm_num⟩ (by simpa [vec_coord] using hq)
      simpa [vec_coord] using this
    exact ⟨(q 0, q 1, q 2), ⟨⟨hq2, hqD.2⟩, hq 0, hq 1, hq 2⟩, hqt⟩

end Bigon

end Skein
