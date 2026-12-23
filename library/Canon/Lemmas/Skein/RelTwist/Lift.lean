/-
Lifting a germ of a band through a thickening of its core.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Flatten
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Lifting a band through a thickening of its core

Let `N : ℝ³ → M` be a smooth map which is a local diffeomorphism at the points of the first
axis and is invariant under the turn `(s, u, v) ↦ (s + 2π, ε u, ε v)`, `ε = ±1`, and let
`g : ℝ × ℝ → M` be a smooth map with the same symmetry whose core `s ↦ g (s, 0)` is the image of
the first axis.  Near its core, `g` lifts through `N`: there is a smooth displacement field `D`
on the plane, vanishing on the line `u = 0`, with `g (s, u) = N ((s, u, 0) + D (s, u))` for all
small `u`, and with the symmetry of `g` (`Skein.RelTwist.exists_displacement`).

The lift is the point of a small ball about `(s, 0, 0)` which `N` maps to `g (s, u)`; the radius
of the ball and the width of the strip are uniform in `s` by compactness of a period and the
symmetry.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelTwist

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The turn -/

/-- Going once around the first axis of `ℝ³`: the map `(s, u, v) ↦ (s + 2π, ε u, ε v)`. -/
def turn (ε : ℝ) (q : E3) : E3 := !₂[q 0 + 2 * Real.pi, ε * q 1, ε * q 2]

/-- The inverse of the turn for `ε = ±1`: the map `(s, u, v) ↦ (s - 2π, ε u, ε v)`. -/
def turnInv (ε : ℝ) (q : E3) : E3 := !₂[q 0 - 2 * Real.pi, ε * q 1, ε * q 2]

/-- The linear part of the turn: the map `(s, u, v) ↦ (s, ε u, ε v)`. -/
def turnL (ε : ℝ) (q : E3) : E3 := !₂[q 0, ε * q 1, ε * q 2]

/-- For `ε = ±1` the inverse turn undoes the turn. -/
theorem turnInv_turn {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (q : E3) : turnInv ε (turn ε q) = q := by
  ext j
  rcases hε with rfl | rfl <;> fin_cases j <;> simp [turn, turnInv]

/-- For `ε = ±1` the turn undoes the inverse turn. -/
theorem turn_turnInv {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (q : E3) : turn ε (turnInv ε q) = q := by
  ext j
  rcases hε with rfl | rfl <;> fin_cases j <;> simp [turn, turnInv]

/-- The difference of the images of two points under the turn is the image of their difference
under its linear part. -/
theorem turn_sub_turn (ε : ℝ) (x y : E3) : turn ε x - turn ε y = turnL ε (x - y) := by
  ext j
  fin_cases j <;> simp [turn, turnL] <;> ring

/-- The linear part of the turn fixes the origin. -/
theorem turnL_zero (ε : ℝ) : turnL ε 0 = 0 := by
  ext j
  fin_cases j <;> simp [turnL]

/-- The linear part of the turn commutes with the multiplication by scalars. -/
theorem turnL_smul (ε c : ℝ) (x : E3) : turnL ε (c • x) = c • turnL ε x := by
  ext j
  fin_cases j <;> simp [turnL] <;> ring

/-- For `ε = ±1` the linear part of the turn keeps the norm. -/
theorem norm_turnL {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x : E3) : ‖turnL ε x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  rcases hε with rfl | rfl <;> simp [turnL]

/-- For `ε = ±1` the turn keeps distances. -/
theorem dist_turn {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x y : E3) :
    dist (turn ε x) (turn ε y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, turn_sub_turn, norm_turnL hε]

/-- For `ε = ±1` the inverse turn keeps distances. -/
theorem dist_turnInv {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x y : E3) :
    dist (turnInv ε x) (turnInv ε y) = dist x y := by
  rw [← dist_turn hε (turnInv ε x), turn_turnInv hε, turn_turnInv hε]

/-- The point `(s, u, 0)` of `ℝ³`. -/
theorem planeIncl_mk (s u : ℝ) : planeIncl (s, u) = !₂[s, u, 0] := by
  ext j
  fin_cases j <;> simp

/-- The turn of a point of the plane of the first two coordinates. -/
theorem turn_planeIncl (ε s u : ℝ) :
    turn ε (planeIncl (s, u)) = planeIncl (s + 2 * Real.pi, ε * u) := by
  ext j
  fin_cases j <;> simp [turn]

/-- The inverse turn of a point of the plane of the first two coordinates. -/
theorem turnInv_planeIncl (ε s u : ℝ) :
    turnInv ε (planeIncl (s, u)) = planeIncl (s - 2 * Real.pi, ε * u) := by
  ext j
  fin_cases j <;> simp [turnInv]

/-- The distance of two points of the first axis. -/
theorem dist_planeIncl_fst (s s' : ℝ) :
    dist (planeIncl (s, 0)) (planeIncl (s', 0)) = |s - s'| := by
  rw [dist_eq_norm, ← map_sub, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.sqrt_sq_eq_abs]

/-- The turn is smooth. -/
theorem contDiff_turn (ε : ℝ) : ContDiff ℝ ∞ (turn ε) := by
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : E3 => q j := fun j =>
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · simpa [turn] using (h 0).add contDiff_const
  · simpa [turn] using contDiff_const.mul (h 1)
  · simpa [turn] using contDiff_const.mul (h 2)

/-- The inverse turn is smooth. -/
theorem contDiff_turnInv (ε : ℝ) : ContDiff ℝ ∞ (turnInv ε) := by
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : E3 => q j := fun j =>
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · simpa [turnInv] using (h 0).sub contDiff_const
  · simpa [turnInv] using contDiff_const.mul (h 1)
  · simpa [turnInv] using contDiff_const.mul (h 2)

/-- The turn as a diffeomorphism of `ℝ³`. -/
def turnDiffeo {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 where
  toFun := turn ε
  invFun := turnInv ε
  left_inv := turnInv_turn hε
  right_inv := turn_turnInv hε
  contMDiff_toFun := (contDiff_turn ε).contMDiff
  contMDiff_invFun := (contDiff_turnInv ε).contMDiff

/-! ### Uniformity along a periodic line -/

/-- A property of the points of the line which holds on a period and is kept by the shifts by
the period, forwards and backwards, holds everywhere. -/
theorem forall_of_forall_mem_Icc {P : ℝ → Prop} {T : ℝ} (hT : 0 < T)
    (h0 : ∀ s ∈ Icc 0 T, P s) (hadd : ∀ s, P s → P (s + T)) (hsub : ∀ s, P s → P (s - T)) :
    ∀ s, P s := by
  have key : ∀ k : ℤ, ∀ s ∈ Icc 0 T, P (s + k * T) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s hs; simpa using h0 s hs
    | succ k ih =>
      intro s hs
      have := hadd _ (ih s hs)
      convert this using 1
      push_cast
      ring
    | pred k ih =>
      intro s hs
      have := hsub _ (ih s hs)
      convert this using 1
      push_cast
      ring
  intro s
  have hs := toIcoMod_add_toIcoDiv_zsmul hT 0 s
  have hm := toIcoMod_mem_Ico hT 0 s
  have := key (toIcoDiv hT 0 s) (toIcoMod hT 0 s) ⟨by simpa using hm.1, by simpa using hm.2.le⟩
  rw [zsmul_eq_mul] at hs
  rwa [hs] at this

/-- A property of a point of the line and a positive size which passes to smaller sizes and
holds, near every point, for one size, holds on a compact interval for one size. -/
theorem exists_pos_forall_mem_Icc {Q : ℝ → ℝ → Prop}
    (hmono : ∀ s r r', 0 < r' → r' ≤ r → Q s r → Q s r')
    (hloc : ∀ s₀, ∃ r > 0, ∀ s, |s - s₀| < r → Q s r) (a b : ℝ) :
    ∃ r > 0, ∀ s ∈ Icc a b, Q s r := by
  refine isCompact_Icc.induction_on (p := fun K => ∃ r > 0, ∀ s ∈ K, Q s r) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun s hs => absurd hs (notMem_empty s)⟩
  · rintro K K' hKK' ⟨r, hr, h⟩
    exact ⟨r, hr, fun s hs => h s (hKK' hs)⟩
  · rintro K K' ⟨r, hr, h⟩ ⟨r', hr', h'⟩
    refine ⟨min r r', lt_min hr hr', fun s hs => ?_⟩
    rcases hs with hs | hs
    · exact hmono s r _ (lt_min hr hr') (min_le_left _ _) (h s hs)
    · exact hmono s r' _ (lt_min hr hr') (min_le_right _ _) (h' s hs)
  · intro s₀ _
    obtain ⟨r, hr, h⟩ := hloc s₀
    refine ⟨ball s₀ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s₀ hr), r, hr, fun s hs => ?_⟩
    exact h s (by rwa [mem_ball, Real.dist_eq] at hs)

/-! ### The lift -/

section Lift

variable {N : E3 → M} {ε : ℝ} {g : ℝ × ℝ → M}

omit [TopologicalSpace M] in
/-- A map invariant under the turn is invariant under its inverse. -/
theorem apply_turnInv (hε : ε = 1 ∨ ε = -1) (hturn : ∀ q, N (turn ε q) = N q) (q : E3) :
    N (turnInv ε q) = N q := by
  rw [← hturn (turnInv ε q), turn_turnInv hε]

/-- **A uniform radius.**  A map of `ℝ³` which is invariant under the turn and a local
diffeomorphism at the points of the first axis is injective and a local diffeomorphism on the
balls of one radius about all points of the first axis. -/
theorem exists_radius (hε : ε = 1 ∨ ε = -1) (hturn : ∀ q, N (turn ε q) = N q)
    (hloc : ∀ s, IsLocalDiffeomorphAt (𝓡 3) I ∞ N (planeIncl (s, 0))) :
    ∃ ρ > 0, ∀ s, InjOn N (ball (planeIncl (s, 0)) ρ) ∧
      ∀ x ∈ ball (planeIncl (s, 0)) ρ, IsLocalDiffeomorphAt (𝓡 3) I ∞ N x := by
  obtain ⟨ρ, hρ, h⟩ := exists_pos_forall_mem_Icc
    (Q := fun s r => InjOn N (ball (planeIncl (s, 0)) r) ∧
      ∀ x ∈ ball (planeIncl (s, 0)) r, IsLocalDiffeomorphAt (𝓡 3) I ∞ N x)
    (fun s r r' _ hrr' h => ⟨h.1.mono (ball_subset_ball hrr'),
      fun x hx => h.2 x (ball_subset_ball hrr' hx)⟩)
    (fun s₀ => by
      obtain ⟨Φ, hΦ, hEq⟩ := hloc s₀
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Φ.open_source _ hΦ
      refine ⟨r / 2, by positivity, fun s hs => ?_⟩
      have hball : ball (planeIncl (s, 0)) (r / 2) ⊆ Φ.source := by
        intro x hx
        apply hsub
        rw [mem_ball] at hx ⊢
        have := dist_triangle x (planeIncl (s, 0)) (planeIncl (s₀, 0))
        rw [dist_planeIncl_fst] at this
        linarith
      refine ⟨fun x hx y hy hxy => ?_, fun x hx => ⟨Φ, hball hx, hEq⟩⟩
      exact Φ.injOn (hball hx) (hball hy) (by rw [← hEq (hball hx), ← hEq (hball hy), hxy]))
    0 (2 * Real.pi)
  have hNinv := apply_turnInv hε hturn
  refine ⟨ρ, hρ, forall_of_forall_mem_Icc (by positivity) h ?_ ?_⟩
  · rintro s ⟨h1, h2⟩
    have hmem : ∀ x ∈ ball (planeIncl (s + 2 * Real.pi, 0)) ρ,
        turnInv ε x ∈ ball (planeIncl (s, 0)) ρ := by
      intro x hx
      rw [mem_ball] at hx ⊢
      have e : planeIncl (s, 0) = turnInv ε (planeIncl (s + 2 * Real.pi, 0)) := by
        rw [turnInv_planeIncl]
        simp
      rw [e, dist_turnInv hε]
      exact hx
    refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · have h3 := h1 (hmem x hx) (hmem y hy) (by rw [hNinv, hNinv, hxy])
      have h4 := congrArg (turn ε) h3
      rwa [turn_turnInv hε, turn_turnInv hε] at h4
    · have h4 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (turnInv ε) x :=
        (turnDiffeo hε).symm.isLocalDiffeomorph x
      have h5 := h4.comp I M (h2 _ (hmem x hx))
      have e : N ∘ turnInv ε = N := funext hNinv
      rwa [e] at h5
  · rintro s ⟨h1, h2⟩
    have hmem : ∀ x ∈ ball (planeIncl (s - 2 * Real.pi, 0)) ρ,
        turn ε x ∈ ball (planeIncl (s, 0)) ρ := by
      intro x hx
      rw [mem_ball] at hx ⊢
      have e : planeIncl (s, 0) = turn ε (planeIncl (s - 2 * Real.pi, 0)) := by
        rw [turn_planeIncl]
        simp
      rw [e, dist_turn hε]
      exact hx
    refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · have h3 := h1 (hmem x hx) (hmem y hy) (by rw [hturn, hturn, hxy])
      have h4 := congrArg (turnInv ε) h3
      rwa [turnInv_turn hε, turnInv_turn hε] at h4
    · have h4 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (turn ε) x :=
        (turnDiffeo hε).isLocalDiffeomorph x
      have h5 := h4.comp I M (h2 _ (hmem x hx))
      have e : N ∘ turn ε = N := funext hturn
      rwa [e] at h5

/-- **A uniform width.**  For a map `g` of the plane with the symmetry of `N` whose core is the
image of the first axis, the points `g (s, u)` with `|u|` small are values of `N` on the ball of
radius `ρ` about `(s, 0, 0)`. -/
theorem exists_width (hε : ε = 1 ∨ ε = -1) (hturn : ∀ q, N (turn ε q) = N q)
    (hloc : ∀ s, IsLocalDiffeomorphAt (𝓡 3) I ∞ N (planeIncl (s, 0))) (hg : Continuous g)
    (hcore : ∀ s, g (s, 0) = N (planeIncl (s, 0)))
    (hgturn : ∀ s u, g (s + 2 * Real.pi, u) = g (s, ε * u)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ s u, |u| < δ → ∃ x ∈ ball (planeIncl (s, 0)) ρ, N x = g (s, u) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_mem_Icc
    (Q := fun s r => ∀ u, |u| < r → ∃ x ∈ ball (planeIncl (s, 0)) ρ, N x = g (s, u))
    (fun s r r' _ hrr' h u hu => h u (lt_of_lt_of_le hu hrr'))
    (fun s₀ => by
      obtain ⟨Φ, hΦ, hEq⟩ := hloc s₀
      have hV : IsOpen (Φ.source ∩ ball (planeIncl (s₀, 0)) (ρ / 2)) :=
        Φ.open_source.inter isOpen_ball
      have hW := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV inter_subset_left
      have hmem : g (s₀, 0) ∈ Φ.toOpenPartialHomeomorph ''
          (Φ.source ∩ ball (planeIncl (s₀, 0)) (ρ / 2)) := by
        refine ⟨planeIncl (s₀, 0), ⟨hΦ, mem_ball_self (by positivity)⟩, ?_⟩
        rw [hcore]
        exact (hEq hΦ).symm
      obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1
        (hg.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem))
      refine ⟨min η (ρ / 2), lt_min hη (by positivity), fun s hs u hu => ?_⟩
      have hsu : (s, u) ∈ ball ((s₀, 0) : ℝ × ℝ) η := by
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
        exact max_lt (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le hu (min_le_left _ _))
      obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hsub hsu
      refine ⟨x, ?_, ?_⟩
      · rw [mem_ball] at hx2 ⊢
        have := dist_triangle x (planeIncl (s₀, 0)) (planeIncl (s, 0))
        rw [dist_planeIncl_fst, abs_sub_comm] at this
        have := lt_of_lt_of_le hs (min_le_right _ _)
        linarith
      · rw [hEq hx1]
        exact hx3)
    0 (2 * Real.pi)
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : ∀ u : ℝ, |ε * u| = |u| := fun u => by
    rcases hε with rfl | rfl <;> simp
  refine ⟨δ, hδ, forall_of_forall_mem_Icc (by positivity) h ?_ ?_⟩
  · intro s hs u hu
    obtain ⟨x, hx, hxe⟩ := hs (ε * u) (by rwa [hεabs])
    refine ⟨turn ε x, ?_, ?_⟩
    · rw [mem_ball] at hx ⊢
      have e : planeIncl (s + 2 * Real.pi, 0) = turn ε (planeIncl (s, 0)) := by
        rw [turn_planeIncl]
        simp
      rw [e, dist_turn hε]
      exact hx
    · rw [hturn, hxe, hgturn]
  · intro s hs u hu
    obtain ⟨x, hx, hxe⟩ := hs (ε * u) (by rwa [hεabs])
    refine ⟨turnInv ε x, ?_, ?_⟩
    · rw [mem_ball] at hx ⊢
      have e : planeIncl (s - 2 * Real.pi, 0) = turnInv ε (planeIncl (s, 0)) := by
        rw [turnInv_planeIncl]
        simp
      rw [e, dist_turnInv hε]
      exact hx
    · rw [apply_turnInv hε hturn, hxe]
      have := hgturn (s - 2 * Real.pi) (ε * u)
      rw [sub_add_cancel, ← mul_assoc, hε2, one_mul] at this
      exact this

/-- **The lift near the core.**  Let `N` be a map of `ℝ³` into `M`, invariant under the turn, which
is a local diffeomorphism at the points of the first axis, and `g` a smooth map of the plane
into `M` with the symmetry of `N` whose core is the image of the first axis.  Then on a strip
`|u| < δ` the map `g` is `N ∘ ℓ` for a smooth map `ℓ` into `ℝ³` which is the inclusion on the
line `u = 0` and has the symmetry of `g`. -/
theorem exists_lift (hε : ε = 1 ∨ ε = -1) (hturn : ∀ q, N (turn ε q) = N q)
    (hloc : ∀ s, IsLocalDiffeomorphAt (𝓡 3) I ∞ N (planeIncl (s, 0)))
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (hcore : ∀ s, g (s, 0) = N (planeIncl (s, 0)))
    (hgturn : ∀ s u, g (s + 2 * Real.pi, u) = g (s, ε * u)) :
    ∃ (δ : ℝ) (ℓ : ℝ × ℝ → E3), 0 < δ ∧ (∀ s u, |u| < δ → ContDiffAt ℝ ∞ ℓ (s, u)) ∧
      (∀ s, ℓ (s, 0) = planeIncl (s, 0)) ∧ (∀ s u, |u| < δ → N (ℓ (s, u)) = g (s, u)) ∧
      ∀ s u, |u| < δ → ℓ (s + 2 * Real.pi, u) = turn ε (ℓ (s, ε * u)) := by
  obtain ⟨ρ, hρ, hrad⟩ := exists_radius hε hturn hloc
  obtain ⟨δ, hδ, hw⟩ := exists_width hε hturn hloc hg.continuous hcore hgturn hρ
  have hex : ∀ p : ℝ × ℝ, |p.2| < δ →
      ∃ x, x ∈ ball (planeIncl (p.1, 0)) ρ ∧ N x = g p := fun p hp => by
    obtain ⟨x, hx, hxe⟩ := hw p.1 p.2 hp
    exact ⟨x, hx, hxe⟩
  choose! ℓ hℓ using hex
  have huniq : ∀ p : ℝ × ℝ, |p.2| < δ → ∀ x ∈ ball (planeIncl (p.1, 0)) ρ, N x = g p →
      x = ℓ p := fun p hp x hx hxe =>
    (hrad p.1).1 hx (hℓ p hp).1 (hxe.trans (hℓ p hp).2.symm)
  have hεabs : ∀ u : ℝ, |ε * u| = |u| := fun u => by
    rcases hε with rfl | rfl <;> simp
  refine ⟨δ, ℓ, hδ, fun s₁ u₁ hu₁ => ?_, fun s => ?_, fun s u hu => (hℓ (s, u) hu).2,
    fun s u hu => ?_⟩
  · -- smoothness: the lift is a local inverse of `N` composed with `g`
    obtain ⟨hx₁, hx₁e⟩ := hℓ (s₁, u₁) hu₁
    have hl := (hrad s₁).2 _ hx₁
    have hsrc : g (s₁, u₁) ∈ hl.localInverse.source := by
      rw [← hx₁e]
      exact hl.localInverse_mem_source
    have hm0 : hl.localInverse (g (s₁, u₁)) = ℓ (s₁, u₁) := by
      rw [← hx₁e]
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    have hmsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p => hl.localInverse (g p)) (s₁, u₁) := by
      have h1 : ContMDiffAt I (𝓡 3) ∞ hl.localInverse (g (s₁, u₁)) :=
        hl.localInverse_contMDiffOn.contMDiffAt (hl.localInverse.open_source.mem_nhds hsrc)
      exact h1.comp (s₁, u₁) hg.contMDiffAt
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₁, u₁), ℓ p = hl.localInverse (g p) := by
      have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₁, u₁), |p.2| < δ :=
        (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hu₁
      have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₁, u₁), g p ∈ hl.localInverse.source :=
        hg.continuous.continuousAt.preimage_mem_nhds (hl.localInverse.open_source.mem_nhds hsrc)
      have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₁, u₁),
          dist (hl.localInverse (g p)) (planeIncl (p.1, 0)) < ρ := by
        have hc : ContinuousAt (fun p : ℝ × ℝ =>
            dist (hl.localInverse (g p)) (planeIncl (p.1, 0))) (s₁, u₁) := by
          exact Filter.Tendsto.dist hmsm.continuousAt (planeIncl.continuous.comp
            (continuous_fst.prodMk continuous_const)).continuousAt
        refine hc.eventually_lt continuousAt_const ?_
        simp only
        rw [hm0]
        exact mem_ball.1 hx₁
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
      exact (huniq p hp1 _ (mem_ball.2 hp3) (hl.localInverse_right_inv hp2)).symm
    exact (contMDiffAt_iff_contDiffAt.1 hmsm).congr_of_eventuallyEq hev
  · exact (huniq (s, 0) (by simpa using hδ) _ (mem_ball_self hρ) (hcore s).symm).symm
  · obtain ⟨hx, hxe⟩ := hℓ (s, ε * u) (by rwa [hεabs])
    refine (huniq (s + 2 * Real.pi, u) hu _ ?_ ?_).symm
    · rw [mem_ball] at hx ⊢
      have e : planeIncl (s + 2 * Real.pi, 0) = turn ε (planeIncl (s, 0)) := by
        rw [turn_planeIncl]
        simp
      rw [e, dist_turn hε]
      exact hx
    · rw [hturn, hxe, hgturn]

/-- **The displacement of a band against a thickening of its core.**  Let `N` be a map of `ℝ³`
into `M`, invariant under the turn `(s, u, v) ↦ (s + 2π, ε u, ε v)`, which is a local
diffeomorphism at the points of the first axis, and `g` a smooth map of the plane into `M` with
the symmetry of `N` whose core is the image of the first axis.  Then there is a smooth field `D`
of vectors of `ℝ³` on the plane, vanishing on the line `u = 0` and with the symmetry of `g`,
such that `g (s, u) = N ((s, u, 0) + D (s, u))` for all small `u`. -/
theorem exists_displacement (hε : ε = 1 ∨ ε = -1) (hturn : ∀ q, N (turn ε q) = N q)
    (hloc : ∀ s, IsLocalDiffeomorphAt (𝓡 3) I ∞ N (planeIncl (s, 0)))
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (hcore : ∀ s, g (s, 0) = N (planeIncl (s, 0)))
    (hgturn : ∀ s u, g (s + 2 * Real.pi, u) = g (s, ε * u)) :
    ∃ (δ : ℝ) (D : ℝ × ℝ → E3), 0 < δ ∧ ContDiff ℝ ∞ D ∧ (∀ s, D (s, 0) = 0) ∧
      (∀ s u, |u| ≤ δ → N (planeIncl (s, u) + D (s, u)) = g (s, u)) ∧
      ∀ s u, D (s + 2 * Real.pi, u) = turnL ε (D (s, ε * u)) := by
  obtain ⟨δ, ℓ, hδ, hsm, hℓ0, hℓN, hℓturn⟩ := exists_lift hε hturn hloc hg hcore hgturn
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : ∀ u : ℝ, |ε * u| = |u| := fun u => by
    rcases hε with rfl | rfl <;> simp
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 3, 2 * δ / 3, by positivity, by linarith⟩
  have hχ1 : ∀ u : ℝ, |u| ≤ δ / 3 → χ u = 1 := fun u hu =>
    χ.one_of_mem_closedBall (by rwa [mem_closedBall, Real.dist_eq, sub_zero])
  have hχ0 : ∀ u : ℝ, 2 * δ / 3 ≤ |u| → χ u = 0 := fun u hu =>
    χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  have hχε : ∀ u : ℝ, χ (ε * u) = χ u := fun u => by
    rcases hε with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, χ.neg]
  classical
  refine ⟨δ / 3, fun p => if |p.2| < δ then χ p.2 • (ℓ p - planeIncl p) else 0, by positivity,
    ?_, fun s => ?_, fun s u hu => ?_, fun s u => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : |p.2| < δ
    · have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, (if |q.2| < δ then χ q.2 • (ℓ q - planeIncl q) else 0) =
          χ q.2 • (ℓ q - planeIncl q) := by
        have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2| < δ :=
          (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hp
        filter_upwards [h1] with q hq
        rw [if_pos hq]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact (χ.contDiff.comp contDiff_snd).contDiffAt.smul
        ((hsm p.1 p.2 hp).sub planeIncl.contDiff.contDiffAt)
    · have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, (if |q.2| < δ then χ q.2 • (ℓ q - planeIncl q) else 0) =
          (0 : E3) := by
        have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 2 * δ / 3 < |q.2| :=
          continuousAt_const.eventually_lt (continuous_abs.comp continuous_snd).continuousAt
            (by have := not_lt.1 hp; show 2 * δ / 3 < |p.2|; linarith)
        filter_upwards [h1] with q hq
        split_ifs
        · rw [hχ0 q.2 hq.le, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · dsimp only
    rw [if_pos (by simpa using hδ), hℓ0, sub_self, smul_zero]
  · have hu' : |u| < δ := by linarith
    dsimp only
    rw [if_pos hu', hχ1 u hu, one_smul, add_sub_cancel, hℓN s u hu']
  · dsimp only
    by_cases hu : |u| < δ
    · rw [if_pos hu, if_pos (by rwa [hεabs]), hℓturn s u hu, hχε, turnL_smul]
      congr 1
      rw [← turn_sub_turn, turn_planeIncl, ← mul_assoc, hε2, one_mul]
    · rw [if_neg hu, if_neg (by rwa [hεabs]), turnL_zero]

end Lift

end Skein.RelTwist
