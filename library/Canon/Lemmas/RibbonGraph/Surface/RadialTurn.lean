/-
Turns of space about a point by an angle that depends on the distance, and disjoint unions of
maps with separated supports.
-/
import Canon.Lemmas.RibbonGraph.Surface.UprightTurn
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# Turns about a point and maps with separated supports

For a smooth function `h` with nonzero quaternion values, `x ↦ c + R (x - c)`, where `R` is the
rotation by the value of `h` at the square of the distance from `c` to `x`, is a diffeomorphism
of space. Finitely many maps, each the identity outside a closed set, with the closed sets
pairwise disjoint, combine into one map.

## Main definitions

* `RibbonGraphB.radialTurn`: the turn.
* `RibbonGraphB.combineMaps`: the combination.
-/

open Set Filter
open scoped ContDiff Quaternion Topology

noncomputable section

namespace RibbonGraphB

/-- Rotations by quaternions are linear. -/
theorem quatTurn_smul (q : ℍ[ℝ]) (a : ℝ) (v : ℝ × ℝ × ℝ) :
    quatTurn q (a • v) = a • quatTurn q v := by
  ext <;> simp [quatTurn, quatSandwich, quatVec] <;> ring

/-- Rotations by quaternions are additive. -/
theorem quatTurn_add (q : ℍ[ℝ]) (v v' : ℝ × ℝ × ℝ) :
    quatTurn q (v + v') = quatTurn q v + quatTurn q v' := by
  ext <;> simp [quatTurn, quatSandwich, quatVec] <;> ring

/-- A coordinate is small when the sum of the squares is. -/
theorem abs_lt_of_pairing_lt {v : ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : pairing v v < ρ ^ 2) :
    |v.1| < ρ ∧ |v.2.1| < ρ ∧ |v.2.2| < ρ := by
  unfold pairing at h
  have h1 := mul_self_nonneg v.1
  have h2 := mul_self_nonneg v.2.1
  have h3 := mul_self_nonneg v.2.2
  exact ⟨abs_lt_of_sq_lt_sq (by nlinarith) hρ.le, abs_lt_of_sq_lt_sq (by nlinarith) hρ.le,
    abs_lt_of_sq_lt_sq (by nlinarith) hρ.le⟩

/-- Away from the cube of half side `ρ` about `c` the squared distance to `c` is at least `ρ ^ 2`. -/
theorem sq_le_pairing_sub {c x : ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ Metric.closedBall c ρ) : ρ ^ 2 ≤ pairing (x - c) (x - c) := by
  by_contra h
  obtain ⟨h1, h2, h3⟩ := abs_lt_of_pairing_lt hρ (not_le.1 h)
  refine hx ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact max_le h1.le (max_le h2.le h3.le)

/-- The turn about `c` by the value of `h` at the squared distance. -/
def radialTurn (h : ℝ → ℍ[ℝ]) (c x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  c + quatTurn (h (pairing (x - c) (x - c))) (x - c)

variable {h : ℝ → ℍ[ℝ]} {c : ℝ × ℝ × ℝ}

/-- The turn keeps the distance from the centre. -/
theorem pairing_radialTurn_sub (hh : ∀ p, h p ≠ 0) (x : ℝ × ℝ × ℝ) :
    pairing (radialTurn h c x - c) (radialTurn h c x - c) = pairing (x - c) (x - c) := by
  rw [radialTurn, add_sub_cancel_left, pairing_quatTurn_self (hh _)]

/-- The turn by the conjugates undoes the turn. -/
theorem radialTurn_star_radialTurn (hh : ∀ p, h p ≠ 0) (x : ℝ × ℝ × ℝ) :
    radialTurn (fun p => star (h p)) c (radialTurn h c x) = x := by
  rw [radialTurn, pairing_radialTurn_sub hh, radialTurn, add_sub_cancel_left,
    quatTurn_star_quatTurn (hh _)]
  exact add_sub_cancel _ _

/-- The turn is injective. -/
theorem radialTurn_injective (hh : ∀ p, h p ≠ 0) : Function.Injective (radialTurn h c) :=
  Function.LeftInverse.injective (radialTurn_star_radialTurn hh)

/-- A turn whose value is one at a point fixes it. -/
theorem radialTurn_eq_self {x : ℝ × ℝ × ℝ} (hx : h (pairing (x - c) (x - c)) = 1) :
    radialTurn h c x = x := by
  rw [radialTurn, hx, quatTurn_one]
  exact add_sub_cancel _ _

/-- Families of turns are smooth. -/
theorem contDiff_radialTurn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℝ → ℍ[ℝ]} (hF : ContDiff ℝ ∞ fun z : P × ℝ => F z.1 z.2)
    (hne : ∀ p ρ, F p ρ ≠ 0) (c : ℝ × ℝ × ℝ) {g : P → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => radialTurn (F p) c (g p) := by
  have hs : ContDiff ℝ ∞ fun p => g p - c := hg.sub contDiff_const
  have hp : ContDiff ℝ ∞ fun p => pairing (g p - c) (g p - c) := by
    unfold pairing
    exact ((hs.fst.mul hs.fst).add (hs.snd.fst.mul hs.snd.fst)).add (hs.snd.snd.mul hs.snd.snd)
  refine contDiff_const.add (contDiff_iff_contDiffAt.2 fun p => ?_)
  exact ContDiffAt.comp (f := fun p : P => (F p (pairing (g p - c) (g p - c)), g p - c)) p
    (contDiffAt_quatTurn (p := (_, _)) (hne _ _))
    (((hF.comp (contDiff_id.prodMk hp)).prodMk hs).contDiffAt)

/-- The differential of a turn is invertible. -/
theorem det3_fderiv_radialTurn_ne_zero (hh : ContDiff ℝ ∞ h) (hne : ∀ ρ, h ρ ≠ 0)
    (x : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (radialTurn h c) x (1, 0, 0)) (fderiv ℝ (radialTurn h c) x (0, 1, 0))
      (fderiv ℝ (radialTurn h c) x (0, 0, 1)) ≠ 0 := by
  intro hs
  have hd : DifferentiableAt ℝ (radialTurn h c) x :=
    ((contDiff_radialTurn (P := ℝ × ℝ × ℝ) (F := fun _ => h) (hh.comp contDiff_snd)
      (fun _ => hne) c contDiff_id).differentiable (by simp)).differentiableAt
  have hinvd : DifferentiableAt ℝ (radialTurn (fun ρ => star (h ρ)) c) (radialTurn h c x) := by
    have hFs : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => star (h z.2) := by
      have e : (fun z : (ℝ × ℝ × ℝ) × ℝ => star (h z.2)) =
          fun z => (2 * (h z.2).re) • (1 : ℍ[ℝ]) - h z.2 := by
        funext z
        ext <;> simp [two_mul]
      rw [e]
      have h2 : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => h z.2 := hh.comp contDiff_snd
      exact ((contDiff_const.mul (contDiff_quat_coords.1.comp h2)).smul contDiff_const).sub h2
    exact ((contDiff_radialTurn (P := ℝ × ℝ × ℝ) (F := fun _ ρ => star (h ρ)) hFs
      (fun _ ρ => star_ne_zero.2 (hne ρ)) c contDiff_id).differentiable (by simp)).differentiableAt
  have hcomp := hinvd.hasFDerivAt.comp x hd.hasFDerivAt
  have e : radialTurn (fun ρ => star (h ρ)) c ∘ radialTurn h c = id :=
    funext (radialTurn_star_radialTurn hne)
  rw [e] at hcomp
  have h1 := hcomp.unique (hasFDerivAt_id x)
  have h2 := det3_map (fderiv ℝ (radialTurn (fun ρ => star (h ρ)) c) (radialTurn h c x))
    (fderiv ℝ (radialTurn h c) x (1, 0, 0)) (fderiv ℝ (radialTurn h c) x (0, 1, 0))
    (fderiv ℝ (radialTurn h c) x (0, 0, 1))
  have h3 : ∀ v, fderiv ℝ (radialTurn (fun ρ => star (h ρ)) c) (radialTurn h c x)
      (fderiv ℝ (radialTurn h c) x v) = v := fun v => congrArg (fun L => L v) h1
  rw [h3, h3, h3, hs, mul_zero] at h2
  norm_num [det3] at h2

/-- For a smooth family of maps of space the determinant of the differential at a point depends
continuously on the parameter. -/
theorem continuous_det3_fderiv_slice {g : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => g z.1 z.2) (x : ℝ × ℝ × ℝ) :
    Continuous fun s => det3 (fderiv ℝ (g s) x (1, 0, 0)) (fderiv ℝ (g s) x (0, 1, 0))
      (fderiv ℝ (g s) x (0, 0, 1)) := by
  have hslice : ∀ s, HasFDerivAt (g s)
      ((fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ => g z.1 z.2) (s, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))) x := fun s =>
    HasFDerivAt.comp (f := fun y : ℝ × ℝ × ℝ => (s, y)) x
      ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt (x := (s, x)))
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
  have hv : ∀ v, Continuous fun s => fderiv ℝ (g s) x v := fun v => by
    simp only [(hslice _).fderiv]
    exact ((hg.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have := hv (1, 0, 0)
  have := hv (0, 1, 0)
  have := hv (0, 0, 1)
  unfold det3
  fun_prop

/-- The turn keeps the orientation when its function is joined to the constant one by a smooth
family. -/
theorem det3_fderiv_radialTurn_pos {F : ℝ → ℝ → ℍ[ℝ]}
    (hF : ContDiff ℝ ∞ fun z : ℝ × ℝ => F z.1 z.2) (hne : ∀ s ρ, F s ρ ≠ 0)
    (h0 : ∀ ρ, F 0 ρ = 1) (x : ℝ × ℝ × ℝ) (s : ℝ) :
    0 < det3 (fderiv ℝ (radialTurn (F s) c) x (1, 0, 0))
      (fderiv ℝ (radialTurn (F s) c) x (0, 1, 0))
      (fderiv ℝ (radialTurn (F s) c) x (0, 0, 1)) := by
  have hF' : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ => F z.1.1 z.2 :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hjoint : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => radialTurn (F z.1) c z.2 :=
    contDiff_radialTurn (P := ℝ × ℝ × ℝ × ℝ) (F := fun z => F z.1) hF' (fun z => hne _) c
      contDiff_snd
  set d : ℝ → ℝ := fun s => det3 (fderiv ℝ (radialTurn (F s) c) x (1, 0, 0))
    (fderiv ℝ (radialTurn (F s) c) x (0, 1, 0)) (fderiv ℝ (radialTurn (F s) c) x (0, 0, 1))
  have hdc : Continuous d :=
    continuous_det3_fderiv_slice (g := fun s y => radialTurn (F s) c y) hjoint x
  have hd0 : d 0 = 1 := by
    have e : radialTurn (F 0) c = id := funext fun y => radialTurn_eq_self (h0 _)
    simp [d, e, det3]
  have hdne : ∀ s, d s ≠ 0 := fun s => det3_fderiv_radialTurn_ne_zero
    (hF.comp (contDiff_const.prodMk contDiff_id)) (hne s) x
  by_contra hneg
  obtain ⟨s', hs'⟩ := mem_range_of_exists_le_of_exists_ge hdc ⟨s, not_lt.1 hneg⟩
    ⟨0, by rw [hd0]; exact zero_le_one⟩
  exact hdne s' hs'

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]

/-- The combination of maps: the identity plus the sum of their displacements. -/
def combineMaps (g : ι → E → E) (x : E) : E :=
  x + ∑ w, (g w x - x)

variable {g : ι → E → E} {S : ι → Set E} (hS : ∀ w, IsClosed (S w))
  (hdisj : Pairwise fun v w => Disjoint (S v) (S w)) (hfix : ∀ w, ∀ x ∉ S w, g w x = x)
include hS hdisj hfix

omit hS in
/-- On one of the sets the combination is the map of that set. -/
theorem combineMaps_eq {w : ι} {x : E} (hx : x ∈ S w) : combineMaps g x = g w x := by
  rw [combineMaps, Finset.sum_eq_single w (fun v _ hv => by
    rw [hfix v x fun h => Set.disjoint_left.1 (hdisj hv) h hx, sub_self])
    (fun h => absurd (Finset.mem_univ w) h)]
  exact add_sub_cancel _ _

omit hS hdisj in
/-- Outside all the sets the combination is the identity. -/
theorem combineMaps_eq_self {x : E} (hx : ∀ w, x ∉ S w) : combineMaps g x = x := by
  rw [combineMaps, Finset.sum_eq_zero fun v _ => by rw [hfix v x (hx v), sub_self], add_zero]

/-- Near every point the combination is one of the maps or the identity. -/
theorem eventually_combineMaps_eq (x : E) :
    (∃ w, ∀ᶠ y in 𝓝 x, combineMaps g y = g w y) ∨ ∀ᶠ y in 𝓝 x, combineMaps g y = y := by
  classical
  by_cases h : ∃ w, x ∈ S w
  · obtain ⟨w, hw⟩ := h
    refine Or.inl ⟨w, ?_⟩
    have : ∀ᶠ y in 𝓝 x, ∀ v, v ≠ w → y ∉ S v := eventually_all.2 fun v => by
      by_cases hv : v = w
      · exact Eventually.of_forall fun _ h => absurd hv h
      · exact ((hS v).isOpen_compl.eventually_mem
          (Set.disjoint_left.1 (hdisj (Ne.symm hv)) hw)).mono fun y hy _ => hy
    filter_upwards [this] with y hy
    rw [combineMaps, Finset.sum_eq_single w (fun v _ hv => by rw [hfix v y (hy v hv), sub_self])
      (fun h => absurd (Finset.mem_univ w) h)]
    exact add_sub_cancel _ _
  · push Not at h
    refine Or.inr ?_
    have : ∀ᶠ y in 𝓝 x, ∀ v, y ∉ S v :=
      eventually_all.2 fun v => (hS v).isOpen_compl.eventually_mem (h v)
    filter_upwards [this] with y hy
    exact combineMaps_eq_self hfix hy

omit hS in
/-- The combination of injective maps is injective. -/
theorem combineMaps_injective (hinj : ∀ w, Function.Injective (g w)) :
    Function.Injective (combineMaps g) := by
  have hmaps : ∀ w, ∀ x ∈ S w, g w x ∈ S w := fun w x hx => by
    by_contra h
    have e := hinj w (hfix w _ h)
    exact h (e.symm ▸ hx)
  intro x y h
  by_cases hx : ∃ w, x ∈ S w <;> by_cases hy : ∃ w, y ∈ S w
  · obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    rw [combineMaps_eq hdisj hfix hv, combineMaps_eq hdisj hfix hw] at h
    by_cases hvw : v = w
    · subst hvw
      exact hinj v h
    · exact (Set.disjoint_left.1 (hdisj hvw) (h ▸ hmaps v x hv) (hmaps w y hw)).elim
  · obtain ⟨v, hv⟩ := hx
    push Not at hy
    rw [combineMaps_eq hdisj hfix hv, combineMaps_eq_self hfix hy] at h
    exact absurd (h ▸ hmaps v x hv) (hy v)
  · obtain ⟨w, hw⟩ := hy
    push Not at hx
    rw [combineMaps_eq hdisj hfix hw, combineMaps_eq_self hfix hx] at h
    exact absurd (h ▸ hmaps w y hw) (hx w)
  · push Not at hx hy
    rwa [combineMaps_eq_self hfix hx, combineMaps_eq_self hfix hy] at h

end RibbonGraphB

end
