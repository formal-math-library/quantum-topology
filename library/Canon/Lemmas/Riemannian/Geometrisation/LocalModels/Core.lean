/-
The convex cocompact core of a group of isometries of a non-negatively curved space.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Convex cocompact cores

For a group `Γ` of isometries of a proper non-negatively curved space and a point `o`, a ray from
`o` is taken along which the distance from the orbit of `o` grows at unit speed.  The points whose
Busemann values for all these rays are non-negative form a closed convex invariant set on which
`Γ` acts cocompactly (`LocalModels.exists_cocompact_core`).  For the deck group of an open
non-negatively curved manifold it covers the compact totally convex set of Cheeger and Gromoll.
-/

open Filter Metric Set MulAction
open scoped Topology

namespace LocalModels

variable {X : Type*} [MetricSpace X] {Γ : Type*} [Group Γ] [MulAction Γ X] [IsIsometricSMul Γ X]

/-- The distance of a point from an orbit is invariant in the point. -/
theorem infDist_smul_orbit (g : Γ) (x y : X) :
    infDist (g • x) (orbit Γ y) = infDist x (orbit Γ y) := by
  conv_lhs => rw [← smul_orbit g y]
  exact infDist_image (isometry_smul X g)

/-- The distance of a point from an orbit is symmetric in the two orbits. -/
theorem infDist_orbit_comm (x y : X) : infDist x (orbit Γ y) = infDist y (orbit Γ x) := by
  have key : ∀ x y : X, infDist x (orbit Γ y) ≤ infDist y (orbit Γ x) := fun x y =>
    (le_infDist ⟨x, mem_orbit_self x⟩).2 <| by
      rintro _ ⟨g, rfl⟩
      calc infDist x (orbit Γ y) = infDist (g • x) (orbit Γ y) := (infDist_smul_orbit g x y).symm
        _ ≤ dist (g • x) y := infDist_le_dist_of_mem (mem_orbit_self y)
        _ = dist y (g • x) := dist_comm _ _
  exact le_antisymm (key x y) (key y x)

/-- Moving the centre of an orbit changes the distance from it by at most as much. -/
theorem infDist_orbit_le_add (x y z : X) :
    infDist x (orbit Γ y) ≤ infDist x (orbit Γ z) + dist y z := by
  rw [infDist_orbit_comm x y, infDist_orbit_comm x z]
  exact infDist_le_infDist_add_dist

variable (Γ) in
/-- A ray from `o` on which the distance from the orbit of `o` is the arc length. -/
def IsMinRay (o : X) (γ : ℝ → X) : Prop :=
  γ 0 = o ∧ (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ infDist (γ t) (orbit Γ o)

variable (Γ) in
/-- The points with non-negative Busemann value for every minimal ray from `o`. -/
def core (o : X) : Set X :=
  {x | ∀ γ, IsMinRay Γ o γ → ∀ n : ℕ, (n : ℝ) ≤ infDist x (orbit Γ (γ n))}

/-- The core contains its centre. -/
theorem mem_core_self (o : X) : o ∈ core Γ o := fun _ hγ n => by
  rw [infDist_orbit_comm]
  exact hγ.2.2 n (Nat.cast_nonneg n)

/-- The core is invariant. -/
theorem smul_mem_core {o x : X} (g : Γ) (hx : x ∈ core Γ o) : g • x ∈ core Γ o := fun γ hγ n => by
  rw [infDist_smul_orbit]
  exact hx γ hγ n

omit [IsIsometricSMul Γ X] in
/-- The core is closed. -/
theorem isClosed_core (o : X) : IsClosed (core Γ o) := by
  simp only [core, ofPred_forall]
  exact isClosed_iInter fun γ => isClosed_iInter fun _ => isClosed_iInter fun n =>
    isClosed_le continuous_const (continuous_infDist_pt _)

/-- The core is convex. -/
theorem isGeodConvex_core (hX : IsNonnegCurved X) (o : X) : IsGeodConvex (core Γ o) := by
  intro c x hx y hy hc t ht γ hγ n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (dist x y ^ 2 / ε + n + ε)
  have hNn : (n : ℝ) ≤ N := by
    have : 0 ≤ dist x y ^ 2 / ε := by positivity
    linarith
  have hL : dist x y ^ 2 ≤ N * ε := by
    have : dist x y ^ 2 / ε ≤ N := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rwa [div_le_iff₀ hε] at this
  have hεN : ε ≤ N := by
    have : 0 ≤ dist x y ^ 2 / ε := by positivity
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : (N : ℝ) - ε ≤ infDist (c t) (orbit Γ (γ N)) := by
    refine (le_infDist ⟨_, mem_orbit_self _⟩).2 fun p hp => ?_
    have hA : (N : ℝ) ≤ dist p x := by
      rw [dist_comm]
      exact (hx γ hγ N).trans (infDist_le_dist_of_mem hp)
    have hB : (N : ℝ) ≤ dist p y := by
      rw [dist_comm]
      exact (hy γ hγ N).trans (infDist_le_dist_of_mem hp)
    have h := hX.comparison hc p t ht
    have hA2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg N) hA 2) (sub_nonneg.2 ht.2)
    have hB2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hB 2) ht.1
    have ht' : t * (1 - t) * dist x y ^ 2 ≤ N * ε :=
      le_trans (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [ht.1, ht.2])) hL
    rw [dist_comm]
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    nlinarith
  have h2 := infDist_orbit_le_add (Γ := Γ) (c t) (γ N) (γ n)
  rw [hγ.2.1 N n (Nat.cast_nonneg N) (Nat.cast_nonneg n), abs_of_nonneg (sub_nonneg.2 hNn)] at h2
  linarith

/-- The group acts cocompactly on its core. -/
theorem exists_forall_infDist_core_le [ProperSpace X] (hX : IsNonnegCurved X) (o : X) :
    ∃ R : ℝ, ∀ x ∈ core Γ o, infDist x (orbit Γ o) ≤ R := by
  by_contra hcon
  push Not at hcon
  have hi : ∀ i : ℕ, ∃ y ∈ core Γ o, (i : ℝ) < infDist y (orbit Γ o) ∧
      dist o y < infDist y (orbit Γ o) + 1 / (i + 1) := fun i => by
    obtain ⟨x, hx, hxi⟩ := hcon i
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (infDist_lt_iff ⟨o, mem_orbit_self o⟩).1
      (lt_add_of_pos_right (infDist x (orbit Γ o)) (by positivity : (0 : ℝ) < 1 / (i + 1)))
    refine ⟨g⁻¹ • x, smul_mem_core g⁻¹ hx, by rwa [infDist_smul_orbit], ?_⟩
    rw [infDist_smul_orbit, dist_comm, ← dist_smul g, smul_inv_smul]
    exact hg
  choose y hy hyi hyd using hi
  have hL : ∀ i, 0 < dist o (y i) := fun i => by
    have := infDist_le_dist_of_mem (x := y i) (mem_orbit_self (M := Γ) o)
    rw [dist_comm] at this
    linarith [hyi i, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  choose c hc using fun i => hX.exists_seg o (y i)
  have hev : ∀ t : ℝ, 0 ≤ t → ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ),
      t / dist o (y i) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    refine Eventually.filter_mono (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t] with i hi
    refine ⟨div_nonneg ht (hL i).le, (div_le_one (hL i)).2 ?_⟩
    have := infDist_le_dist_of_mem (x := y i) (mem_orbit_self (M := Γ) o)
    rw [dist_comm] at this
    linarith [hyi i]
  obtain ⟨γ, hγ⟩ := exists_tendsto_of_bounded (hyperfilter ℕ)
    (fun i t => c i (max t 0 / dist o (y i))) o fun t => ⟨max t 0, by
      filter_upwards [hev _ (le_max_right t 0)] with i hi
      rw [dist_comm, (hc i).dist_left hi, div_mul_cancel₀ _ (hL i).ne']⟩
  have hray : IsMinRay Γ o γ := by
    refine ⟨tendsto_nhds_unique (hγ 0) ?_, fun s t hs ht => ?_, fun t ht => ?_⟩
    · simp only [max_self, zero_div, (hc _).1]
      exact tendsto_const_nhds
    · refine tendsto_nhds_unique ((hγ s).dist (hγ t)) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev s hs, hev t ht] with i hi hj
      rw [max_eq_left hs, max_eq_left ht, (hc i).2.2 _ hi _ hj, ← sub_div, abs_div,
        abs_of_pos (hL i), div_mul_cancel₀ _ (hL i).ne']
    · have h0 : Tendsto (fun i : ℕ => t - 1 / ((i : ℝ) + 1)) (hyperfilter ℕ : Filter ℕ) (𝓝 t) := by
        simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub t).mono_left
          (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)
      refine le_of_tendsto_of_tendsto h0
        (((continuous_infDist_pt _).tendsto _).comp (hγ t)) ?_
      filter_upwards [hev t ht] with i hi
      simp only [Function.comp_apply, max_eq_left ht]
      have h := infDist_le_infDist_add_dist (s := orbit Γ o) (x := y i)
        (y := c i (t / dist o (y i)))
      rw [dist_comm (y i) (c i _), (hc i).dist_right hi, sub_mul, one_mul, div_mul_cancel₀ _ (hL i).ne'] at h
      linarith [hyd i]
  have hmem : γ 1 ∈ core Γ o := by
    refine (isClosed_core o).mem_of_tendsto (hγ 1) ?_
    filter_upwards [hev 1 zero_le_one] with i hi
    rw [max_eq_left zero_le_one]
    exact isGeodConvex_core hX o (c i) o (mem_core_self o) _ (hy i) (hc i) _ hi
  have h1 := hmem γ hray 1
  rw [Nat.cast_one, infDist_zero_of_mem (mem_orbit_self (γ 1))] at h1
  linarith

/-- **Cocompact core.**  A group of isometries of a proper non-negatively curved space has a
closed convex invariant set containing a given point on which it acts cocompactly. -/
theorem exists_cocompact_core [ProperSpace X] (hX : IsNonnegCurved X) (o : X) :
    ∃ C : Set X, IsClosed C ∧ IsGeodConvex C ∧ (∀ g : Γ, ∀ x ∈ C, g • x ∈ C) ∧ o ∈ C ∧
      ∃ R : ℝ, ∀ x ∈ C, ∃ g : Γ, dist (g • o) x ≤ R := by
  obtain ⟨R, hR⟩ := exists_forall_infDist_core_le (Γ := Γ) hX o
  refine ⟨core Γ o, isClosed_core o, isGeodConvex_core hX o, fun g x => smul_mem_core g,
    mem_core_self o, R + 1, fun x hx => ?_⟩
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (infDist_lt_iff ⟨o, mem_orbit_self o⟩).1
    (lt_of_le_of_lt (hR x hx) (lt_add_one R))
  exact ⟨g, by rw [dist_comm]; exact hg.le⟩

end LocalModels
