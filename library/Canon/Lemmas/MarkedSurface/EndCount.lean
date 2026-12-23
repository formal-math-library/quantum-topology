/-
The number of arms of a set at a point, a local topological invariant.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.MarkedSurface.SphereCharts
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# The number of arms of a set at a point

Near a marked point on the boundary of a surface a curve diagram is a star: finitely many rays
from the origin of a half-plane chart.  The number of rays does not depend on the chart.  This
file counts them without charts: a set `K` has *at most `n` arms* at a point `p` if, in small
neighbourhoods of `p`, the points of `K` other than `p` fall into `n` classes whose members are
joined inside `K` without passing through `p`, and *at least `n` arms* if arbitrarily close to
`p` there are `n` points of `K` of which no two are joined in this way.

* `MarkedSurface.ArmsLE`, `MarkedSurface.ArmsGE`, `MarkedSurface.armCount`: the two conditions,
  and the least number `n` with at most `n` arms.
* `MarkedSurface.ArmsGE.le_of_armsLE`: at least `m` and at most `n` arms give `m ≤ n`; hence
  `MarkedSurface.armCount_eq`.
* `MarkedSurface.ArmsLE.union`, `MarkedSurface.ArmsGE.union`: the arms of a union of two closed
  sets that meet near `p` at most in `p` are the arms of the two sets together.
* `MarkedSurface.HalfPlanarAt.armCount_eq`: a star in a half-plane chart has as many arms as
  rays.
-/

open Topology Filter Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {K K₁ K₂ : Set S} {p : S} {n m n₁ n₂ : ℕ}

/-- The set `K` has *at most `n` arms* at the point `p`: for every neighbourhood `W` of `p`
there are a neighbourhood `N` of `p` and a colouring with `n` colours of the points of `K` in
`N` other than `p`, such that any two points of the same colour lie in a preconnected subset of
`K ∩ W` that does not contain `p`. -/
def ArmsLE (K : Set S) (p : S) (n : ℕ) : Prop :=
  ∀ W ∈ 𝓝 p, ∃ N ∈ 𝓝 p, ∃ c : S → ℕ, (∀ x ∈ (K ∩ N) \ {p}, c x < n) ∧
    ∀ x ∈ (K ∩ N) \ {p}, ∀ y ∈ (K ∩ N) \ {p}, c x = c y →
      ∃ C ⊆ (K ∩ W) \ {p}, IsPreconnected C ∧ x ∈ C ∧ y ∈ C

/-- The set `K` has *at least `n` arms* at the point `p`: there is a neighbourhood `W` of `p`
such that every neighbourhood `N` of `p` contains `n` points of `K` other than `p`, no two of
which lie in a preconnected subset of `K ∩ W` that does not contain `p`. -/
def ArmsGE (K : Set S) (p : S) (n : ℕ) : Prop :=
  ∃ W ∈ 𝓝 p, ∀ N ∈ 𝓝 p, ∃ x : ℕ → S, (∀ i < n, x i ∈ (K ∩ N) \ {p}) ∧
    ∀ i < n, ∀ j < n, i ≠ j → ∀ C ⊆ (K ∩ W) \ {p}, IsPreconnected C → x i ∈ C → x j ∉ C

/-- The number of arms of the set `K` at the point `p`: the least `n` such that `K` has at most
`n` arms at `p`, and `0` if there is none. -/
noncomputable def armCount (K : Set S) (p : S) : ℕ :=
  sInf {n | ArmsLE K p n}

/-- A set with at least `m` and at most `n` arms at a point has `m ≤ n`: of `m` points in `n`
classes, two lie in one class. -/
theorem ArmsGE.le_of_armsLE (hGE : ArmsGE K p m) (hLE : ArmsLE K p n) : m ≤ n := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨W, hW, hGE⟩ := hGE
  obtain ⟨N, hN, c, hc, hjoin⟩ := hLE W hW
  obtain ⟨x, hx, hsep⟩ := hGE N hN
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range m) (t := Finset.range n) (f := fun i => c (x i))
    (by simpa using hlt)
    (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2
      (hc _ (hx i (Finset.mem_range.1 (Finset.mem_coe.1 hi))))))
  rw [Finset.mem_range] at hi hj
  obtain ⟨C, hC, hCc, hxi, hxj⟩ := hjoin _ (hx i hi) _ (hx j hj) heq
  exact hsep i hi j hj hne C hC hCc hxi hxj

/-- A set with at most `n` and at least `n` arms at a point has `n` arms there. -/
theorem armCount_eq (hLE : ArmsLE K p n) (hGE : ArmsGE K p n) : armCount K p = n :=
  le_antisymm (Nat.sInf_le hLE) (le_csInf ⟨n, hLE⟩ fun _ hm => hGE.le_of_armsLE hm)

/-- Every set has at least `0` arms at every point. -/
theorem armsGE_zero (K : Set S) (p : S) : ArmsGE K p 0 :=
  ⟨univ, univ_mem, fun _ _ => ⟨fun _ => p, fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩

/-- A closed set has at most `0` arms at a point off the set. -/
theorem armsLE_zero_of_notMem (hK : IsClosed K) (hp : p ∉ K) : ArmsLE K p 0 := by
  intro W _
  refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hp, fun _ => 0, ?_, ?_⟩
  · rintro x ⟨⟨hxK, hxN⟩, -⟩
    exact absurd hxK hxN
  · rintro x ⟨⟨hxK, hxN⟩, -⟩
    exact absurd hxK hxN

/-- A closed set has no arm at a point off the set. -/
theorem armCount_eq_zero_of_notMem (hK : IsClosed K) (hp : p ∉ K) : armCount K p = 0 :=
  armCount_eq (armsLE_zero_of_notMem hK hp) (armsGE_zero K p)

/-- A union of a set with at most `n₁` arms and a set with at most `n₂` arms at a point has at
most `n₁ + n₂` arms there. -/
theorem ArmsLE.union (h₁ : ArmsLE K₁ p n₁) (h₂ : ArmsLE K₂ p n₂) :
    ArmsLE (K₁ ∪ K₂) p (n₁ + n₂) := by
  classical
  intro W hW
  obtain ⟨N₁, hN₁, c₁, hc₁, hj₁⟩ := h₁ W hW
  obtain ⟨N₂, hN₂, c₂, hc₂, hj₂⟩ := h₂ W hW
  have hsub₁ : (K₁ ∩ W) \ {p} ⊆ ((K₁ ∪ K₂) ∩ W) \ {p} := fun z hz =>
    ⟨⟨Or.inl hz.1.1, hz.1.2⟩, hz.2⟩
  have hsub₂ : (K₂ ∩ W) \ {p} ⊆ ((K₁ ∪ K₂) ∩ W) \ {p} := fun z hz =>
    ⟨⟨Or.inr hz.1.1, hz.1.2⟩, hz.2⟩
  -- a point of the union near `p` lies in `K₁`, or in `K₂` and not in `K₁`
  have hmem₁ : ∀ x ∈ ((K₁ ∪ K₂) ∩ (N₁ ∩ N₂)) \ {p}, x ∈ K₁ → x ∈ (K₁ ∩ N₁) \ {p} :=
    fun x hx hx₁ => ⟨⟨hx₁, hx.1.2.1⟩, hx.2⟩
  have hmem₂ : ∀ x ∈ ((K₁ ∪ K₂) ∩ (N₁ ∩ N₂)) \ {p}, x ∉ K₁ → x ∈ (K₂ ∩ N₂) \ {p} :=
    fun x hx hx₁ => ⟨⟨hx.1.1.resolve_left hx₁, hx.1.2.2⟩, hx.2⟩
  refine ⟨N₁ ∩ N₂, inter_mem hN₁ hN₂, fun x => if x ∈ K₁ then c₁ x else n₁ + c₂ x, ?_, ?_⟩
  · intro x hx
    beta_reduce
    by_cases hx₁ : x ∈ K₁
    · rw [if_pos hx₁]
      exact lt_of_lt_of_le (hc₁ x (hmem₁ x hx hx₁)) (Nat.le_add_right _ _)
    · rw [if_neg hx₁]
      exact Nat.add_lt_add_left (hc₂ x (hmem₂ x hx hx₁)) _
  · intro x hx y hy hc
    beta_reduce at hc
    by_cases hx₁ : x ∈ K₁ <;> by_cases hy₁ : y ∈ K₁
    · rw [if_pos hx₁, if_pos hy₁] at hc
      obtain ⟨C, hC, hCc, hxC, hyC⟩ := hj₁ x (hmem₁ x hx hx₁) y (hmem₁ y hy hy₁) hc
      exact ⟨C, hC.trans hsub₁, hCc, hxC, hyC⟩
    · rw [if_pos hx₁, if_neg hy₁] at hc
      have := hc₁ x (hmem₁ x hx hx₁)
      omega
    · rw [if_neg hx₁, if_pos hy₁] at hc
      have := hc₁ y (hmem₁ y hy hy₁)
      omega
    · rw [if_neg hx₁, if_neg hy₁] at hc
      obtain ⟨C, hC, hCc, hxC, hyC⟩ := hj₂ x (hmem₂ x hx hx₁) y (hmem₂ y hy hy₁)
        (Nat.add_left_cancel hc)
      exact ⟨C, hC.trans hsub₂, hCc, hxC, hyC⟩

/-- A union of two closed sets with at least `n₁` and at least `n₂` arms at a point, which meet
near the point at most in the point, has at least `n₁ + n₂` arms there. -/
theorem ArmsGE.union (h₁ : ArmsGE K₁ p n₁) (h₂ : ArmsGE K₂ p n₂) (hK₁ : IsClosed K₁)
    (hK₂ : IsClosed K₂) {U : Set S} (hU : U ∈ 𝓝 p) (h : K₁ ∩ K₂ ∩ U ⊆ {p}) :
    ArmsGE (K₁ ∪ K₂) p (n₁ + n₂) := by
  obtain ⟨W₁, hW₁, h₁⟩ := h₁
  obtain ⟨W₂, hW₂, h₂⟩ := h₂
  refine ⟨W₁ ∩ W₂ ∩ U, inter_mem (inter_mem hW₁ hW₂) hU, fun N hN => ?_⟩
  obtain ⟨x₁, hx₁, hs₁⟩ := h₁ N hN
  obtain ⟨x₂, hx₂, hs₂⟩ := h₂ N hN
  -- a preconnected piece of the union near `p` that misses `p` lies in one of the two sets
  have hone : ∀ C ⊆ ((K₁ ∪ K₂) ∩ (W₁ ∩ W₂ ∩ U)) \ {p}, IsPreconnected C →
      (C ∩ K₁).Nonempty → C ⊆ (K₁ ∩ W₁) \ {p} := by
    intro C hC hCc hne z hz
    refine ⟨⟨?_, (hC hz).1.2.1.1⟩, (hC hz).2⟩
    by_contra hz₁
    have hz₂ : z ∈ K₂ := (hC hz).1.1.resolve_left hz₁
    obtain ⟨w, hwC, hw₁, hw₂⟩ := isPreconnected_closed_iff.1 hCc K₁ K₂ hK₁ hK₂
      (fun y hy => (hC hy).1.1) hne ⟨z, hz, hz₂⟩
    exact (hC hwC).2 (h ⟨⟨hw₁, hw₂⟩, (hC hwC).1.2.2⟩)
  have hone' : ∀ C ⊆ ((K₁ ∪ K₂) ∩ (W₁ ∩ W₂ ∩ U)) \ {p}, IsPreconnected C →
      (C ∩ K₂).Nonempty → C ⊆ (K₂ ∩ W₂) \ {p} := by
    intro C hC hCc hne z hz
    refine ⟨⟨?_, (hC hz).1.2.1.2⟩, (hC hz).2⟩
    by_contra hz₂
    have hz₁ : z ∈ K₁ := (hC hz).1.1.resolve_right hz₂
    obtain ⟨w, hwC, hw₁, hw₂⟩ := isPreconnected_closed_iff.1 hCc K₁ K₂ hK₁ hK₂
      (fun y hy => (hC hy).1.1) ⟨z, hz, hz₁⟩ hne
    exact (hC hwC).2 (h ⟨⟨hw₁, hw₂⟩, (hC hwC).1.2.2⟩)
  refine ⟨fun i => if i < n₁ then x₁ i else x₂ (i - n₁), ?_, ?_⟩
  · intro i hi
    beta_reduce
    by_cases hi₁ : i < n₁
    · rw [if_pos hi₁]
      exact ⟨⟨Or.inl (hx₁ i hi₁).1.1, (hx₁ i hi₁).1.2⟩, (hx₁ i hi₁).2⟩
    · rw [if_neg hi₁]
      have hi₂ : i - n₁ < n₂ := by omega
      exact ⟨⟨Or.inr (hx₂ _ hi₂).1.1, (hx₂ _ hi₂).1.2⟩, (hx₂ _ hi₂).2⟩
  · intro i hi j hj hne C hC hCc hxi hxj
    beta_reduce at hxi hxj
    by_cases hi₁ : i < n₁ <;> by_cases hj₁ : j < n₁
    · rw [if_pos hi₁] at hxi
      rw [if_pos hj₁] at hxj
      exact hs₁ i hi₁ j hj₁ hne C (hone C hC hCc ⟨_, hxi, (hx₁ i hi₁).1.1⟩) hCc hxi hxj
    · rw [if_pos hi₁] at hxi
      rw [if_neg hj₁] at hxj
      have hj₂ : j - n₁ < n₂ := by omega
      have hsub := hone C hC hCc ⟨_, hxi, (hx₁ i hi₁).1.1⟩
      have hsub' := hone' C hC hCc ⟨_, hxj, (hx₂ _ hj₂).1.1⟩
      exact (hC hxi).2 (h ⟨⟨(hsub hxi).1.1, (hsub' hxi).1.1⟩, (hC hxi).1.2.2⟩)
    · rw [if_neg hi₁] at hxi
      rw [if_pos hj₁] at hxj
      have hi₂ : i - n₁ < n₂ := by omega
      have hsub := hone C hC hCc ⟨_, hxj, (hx₁ j hj₁).1.1⟩
      have hsub' := hone' C hC hCc ⟨_, hxi, (hx₂ _ hi₂).1.1⟩
      exact (hC hxi).2 (h ⟨⟨(hsub hxi).1.1, (hsub' hxi).1.1⟩, (hC hxi).1.2.2⟩)
    · rw [if_neg hi₁] at hxi
      rw [if_neg hj₁] at hxj
      have hi₂ : i - n₁ < n₂ := by omega
      have hj₂ : j - n₁ < n₂ := by omega
      exact hs₂ _ hi₂ _ hj₂ (by omega) C (hone' C hC hCc ⟨_, hxi, (hx₂ _ hi₂).1.1⟩) hCc hxi hxj

/-- The number of arms of a union of two closed sets that meet near the point at most in the
point is the sum of the numbers of arms of the two sets. -/
theorem armCount_union (h₁ : ArmsLE K₁ p n₁) (h₁' : ArmsGE K₁ p n₁) (h₂ : ArmsLE K₂ p n₂)
    (h₂' : ArmsGE K₂ p n₂) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) {U : Set S} (hU : U ∈ 𝓝 p)
    (h : K₁ ∩ K₂ ∩ U ⊆ {p}) : armCount (K₁ ∪ K₂) p = armCount K₁ p + armCount K₂ p := by
  rw [armCount_eq (h₁.union h₂) (h₁'.union h₂' hK₁ hK₂ hU h), armCount_eq h₁ h₁',
    armCount_eq h₂ h₂']

/-! ### Stars in half-plane charts -/

section star

variable {D : Finset ℂ}

/-- The direction of a positive multiple of a unit vector is the vector. -/
theorem div_norm_of_pos_mul {u : ℂ} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 < s) :
    ((s : ℂ) * u) / ((‖(s : ℂ) * u‖ : ℝ) : ℂ) = u := by
  rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

/-- In a half-plane chart at `p` in which `K` is a star, a point of `K` other than `p` is mapped
to a positive multiple of a direction of the star. -/
theorem exists_pos_mul_of_mem_star_chart (e : OpenPartialHomeomorph S halfPlane)
    (hpe : p ∈ e.source) (hp0 : (e p : ℂ) = 0)
    (hK : ∀ w ∈ e.source, (w ∈ K ↔ (e w : ℂ) ∈ star D)) {x : S} (hx : x ∈ K)
    (hxs : x ∈ e.source) (hxp : x ≠ p) :
    ∃ u ∈ D, ∃ s : ℝ, 0 < s ∧ (e x : ℂ) = s * u := by
  obtain ⟨u, hu, s, hs, heq⟩ := (hK x hxs).1 hx
  refine ⟨u, hu, s, lt_of_le_of_ne hs fun hs0 => hxp (e.injOn hxs hpe (Subtype.ext ?_)), heq⟩
  rw [heq, hp0, ← hs0, Complex.ofReal_zero, zero_mul]

/-- In a half-plane chart at `p`, every neighbourhood of `p` contains the preimage of a
half-disc about the origin. -/
theorem exists_pos_forall_symm_mem (e : OpenPartialHomeomorph S halfPlane) (hpe : p ∈ e.source)
    (hp0 : (e p : ℂ) = 0) {W : Set S} (hW : W ∈ 𝓝 p) :
    ∃ ρ > 0, ∀ z : halfPlane, ‖(z : ℂ)‖ < ρ → z ∈ e.target ∧ e.symm z ∈ W ∧
      e.symm z ∈ e.source ∧ e (e.symm z) = z := by
  have hopen : IsOpen (e '' (interior W ∩ e.source)) :=
    e.isOpen_image_of_subset_source (isOpen_interior.inter e.open_source) inter_subset_right
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen (e p)
    (mem_image_of_mem e ⟨mem_interior_iff_mem_nhds.2 hW, hpe⟩)
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hball (show z ∈ Metric.ball (e p) ρ by
    rw [Metric.mem_ball, Subtype.dist_eq, hp0, dist_zero_right]
    exact hz)
  rw [e.left_inv hw.2]
  exact ⟨e.map_source hw.2, interior_subset hw.1, hw.2, rfl⟩

/-- The point `|t| u` of the closed upper half-plane, for a vector `u` of the closed upper
half-plane, as a function of the real number `t`. -/
noncomputable def halfPlaneRay (u : ℂ) (hu : 0 ≤ u.im) (t : ℝ) : halfPlane :=
  ⟨((|t| : ℝ) : ℂ) * u, by
    change 0 ≤ (((|t| : ℝ) : ℂ) * u).im
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (abs_nonneg t) hu⟩

/-- The ray `t ↦ |t| u` in the closed upper half-plane is continuous. -/
theorem continuous_halfPlaneRay (u : ℂ) (hu : 0 ≤ u.im) : Continuous (halfPlaneRay u hu) :=
  Continuous.subtype_mk (by fun_prop) _

/-- The point of the ray at a positive parameter. -/
theorem coe_halfPlaneRay_of_pos (u : ℂ) (hu : 0 ≤ u.im) {t : ℝ} (ht : 0 < t) :
    (halfPlaneRay u hu t : ℂ) = t * u := by
  change ((|t| : ℝ) : ℂ) * u = t * u
  rw [abs_of_pos ht]

/-- A set that is, in a half-plane chart at `p`, the star with the unit directions `D` has at
most as many arms at `p` as the star has rays: two points on one ray are joined by a segment of
the ray. -/
theorem HalfPlanarAt.armsLE (h : HalfPlanarAt K p (star D)) (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hD' : ∀ u ∈ D, 0 ≤ u.im) : ArmsLE K p D.card := by
  classical
  obtain ⟨e, hpe, hp0, himg⟩ := h
  rw [image_inter_source_eq_iff] at himg
  intro W hW
  obtain ⟨ρ, hρ, hsymm⟩ := exists_pos_forall_symm_mem e hpe hp0 hW
  -- the points of `K` near `p` lie on the rays, close to the origin
  have hray : ∀ x ∈ (K ∩ (e.source ∩ e ⁻¹' Metric.ball (e p) ρ)) \ {p},
      ∃ u ∈ D, ∃ s : ℝ, 0 < s ∧ s < ρ ∧ (e x : ℂ) = s * u := by
    rintro x ⟨⟨hxK, hxs, hxb⟩, hxp⟩
    obtain ⟨u, hu, s, hs, heq⟩ := exists_pos_mul_of_mem_star_chart e hpe hp0 himg hxK hxs hxp
    refine ⟨u, hu, s, hs, ?_, heq⟩
    have hdist : dist (e x) (e p) < ρ := hxb
    rwa [Subtype.dist_eq, hp0, dist_zero_right, heq, norm_mul, hD u hu, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hs.le] at hdist
  choose! dir hdir s hs0 hsρ hes using hray
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e p) ρ,
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨hpe, Metric.mem_ball_self hρ⟩,
    fun x => if h : dir x ∈ D then (D.equivFin ⟨dir x, h⟩ : ℕ) else 0, ?_, ?_⟩
  · intro x hx
    beta_reduce
    rw [dif_pos (hdir x hx)]
    exact (D.equivFin _).2
  · intro x hx y hy hc
    beta_reduce at hc
    rw [dif_pos (hdir x hx), dif_pos (hdir y hy)] at hc
    have huv : dir x = dir y := congrArg Subtype.val (D.equivFin.injective (Fin.ext hc))
    have hu := hdir x hx
    have hpos : ∀ t ∈ uIcc (s x) (s y), 0 < t ∧ t < ρ := by
      intro t ht
      rw [mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le (hs0 x hx) h1, lt_of_le_of_lt h2 (hsρ y hy)⟩
      · exact ⟨lt_of_lt_of_le (hs0 y hy) h1, lt_of_le_of_lt h2 (hsρ x hx)⟩
    have hnorm : ∀ t ∈ uIcc (s x) (s y),
        ‖(halfPlaneRay (dir x) (hD' _ hu) t : ℂ)‖ < ρ := by
      intro t ht
      rw [coe_halfPlaneRay_of_pos _ _ (hpos t ht).1, norm_mul, hD _ hu, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (hpos t ht).1.le]
      exact (hpos t ht).2
    refine ⟨e.symm '' (halfPlaneRay (dir x) (hD' _ hu) '' uIcc (s x) (s y)), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨-, hW', hsrc, hee⟩ := hsymm _ (hnorm t ht)
      refine ⟨⟨(himg _ hsrc).2 ?_, hW'⟩, fun hp' => ?_⟩
      · rw [hee]
        change (halfPlaneRay (dir x) (hD' _ hu) t : ℂ) ∈ star D
        rw [coe_halfPlaneRay_of_pos _ _ (hpos t ht).1]
        exact ⟨dir x, hu, t, (hpos t ht).1.le, rfl⟩
      · rw [mem_singleton_iff] at hp'
        have h0 : (halfPlaneRay (dir x) (hD' _ hu) t : ℂ) = 0 := by rw [← hee, hp', hp0]
        have h1 : ‖(halfPlaneRay (dir x) (hD' _ hu) t : ℂ)‖ = t := by
          rw [coe_halfPlaneRay_of_pos _ _ (hpos t ht).1, norm_mul, hD _ hu, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (hpos t ht).1.le]
        rw [h0, norm_zero] at h1
        exact (hpos t ht).1.ne h1
    · refine (isPreconnected_uIcc.image _ (continuous_halfPlaneRay _ _).continuousOn).image _
        (e.continuousOn_symm.mono ?_)
      rintro _ ⟨t, ht, rfl⟩
      exact (hsymm _ (hnorm t ht)).1
    · refine ⟨_, ⟨s x, left_mem_uIcc, rfl⟩, ?_⟩
      have hex : halfPlaneRay (dir x) (hD' _ hu) (s x) = e x :=
        Subtype.ext (by rw [coe_halfPlaneRay_of_pos _ _ (hs0 x hx), hes x hx])
      rw [hex]
      exact e.left_inv hx.1.2.1
    · refine ⟨_, ⟨s y, right_mem_uIcc, rfl⟩, ?_⟩
      have hey : halfPlaneRay (dir x) (hD' _ hu) (s y) = e y :=
        Subtype.ext (by rw [coe_halfPlaneRay_of_pos _ _ (hs0 y hy), hes y hy, huv])
      rw [hey]
      exact e.left_inv hy.1.2.1

/-- A set that is, in a half-plane chart at `p`, the star with the unit directions `D` has at
least as many arms at `p` as the star has rays: points on different rays are not joined on the
star without passing through the origin. -/
theorem HalfPlanarAt.armsGE (h : HalfPlanarAt K p (star D)) (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hD' : ∀ u ∈ D, 0 ≤ u.im) : ArmsGE K p D.card := by
  classical
  obtain ⟨e, hpe, hp0, himg⟩ := h
  rw [image_inter_source_eq_iff] at himg
  refine ⟨e.source, e.open_source.mem_nhds hpe, fun N hN => ?_⟩
  obtain ⟨ρ, hρ, hsymm⟩ := exists_pos_forall_symm_mem e hpe hp0 hN
  -- an enumeration of the directions
  have hu : ∀ i : ℕ, ∃ u : ℂ, 0 ≤ u.im ∧
      ∀ hi : i < D.card, u = (D.equivFin.symm ⟨i, hi⟩ : ℂ) := by
    intro i
    by_cases hi : i < D.card
    · exact ⟨_, hD' _ (D.equivFin.symm ⟨i, hi⟩).2, fun _ => rfl⟩
    · exact ⟨0, by simp, fun h => absurd h hi⟩
  choose u hu0 hueq using hu
  have huD : ∀ i < D.card, u i ∈ D := fun i hi => by
    rw [hueq i hi]
    exact (D.equivFin.symm ⟨i, hi⟩).2
  have huinj : ∀ i < D.card, ∀ j < D.card, u i = u j → i = j := by
    intro i hi j hj hij
    rw [hueq i hi, hueq j hj] at hij
    exact Fin.mk.inj (D.equivFin.symm.injective (Subtype.ext hij))
  have hρ2 : 0 < ρ / 2 := by positivity
  have hz : ∀ i < D.card, (halfPlaneRay (u i) (hu0 i) (ρ / 2) : ℂ) = ((ρ / 2 : ℝ) : ℂ) * u i :=
    fun i _ => coe_halfPlaneRay_of_pos _ _ hρ2
  have hznorm : ∀ i < D.card, ‖(halfPlaneRay (u i) (hu0 i) (ρ / 2) : ℂ)‖ < ρ := by
    intro i hi
    rw [hz i hi, norm_mul, hD _ (huD i hi), mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ2.le]
    linarith
  refine ⟨fun i => e.symm (halfPlaneRay (u i) (hu0 i) (ρ / 2)), fun i hi => ?_, ?_⟩
  · obtain ⟨-, hN', hsrc, hee⟩ := hsymm _ (hznorm i hi)
    beta_reduce
    refine ⟨⟨(himg _ hsrc).2 ?_, hN'⟩, fun hp' => ?_⟩
    · rw [hee]
      change (halfPlaneRay (u i) (hu0 i) (ρ / 2) : ℂ) ∈ star D
      rw [hz i hi]
      exact ⟨u i, huD i hi, ρ / 2, hρ2.le, rfl⟩
    · rw [mem_singleton_iff] at hp'
      have h0 : (halfPlaneRay (u i) (hu0 i) (ρ / 2) : ℂ) = 0 := by rw [← hee, hp', hp0]
      have h1 : ‖(halfPlaneRay (u i) (hu0 i) (ρ / 2) : ℂ)‖ = ρ / 2 := by
        rw [hz i hi, norm_mul, hD _ (huD i hi), mul_one, Complex.norm_real,
          Real.norm_of_nonneg hρ2.le]
      rw [h0, norm_zero] at h1
      exact hρ2.ne h1
  · intro i hi j hj hne C hC hCc hxi hxj
    beta_reduce at hxi hxj
    -- the direction is a continuous function on `C` with values in the finite set `D`
    have hmaps : ∀ w ∈ C, ∃ u' ∈ D, ∃ t : ℝ, 0 < t ∧ (e w : ℂ) = t * u' := fun w hw =>
      exists_pos_mul_of_mem_star_chart e hpe hp0 himg (hC hw).1.1 (hC hw).1.2 (hC hw).2
    have hcont : ContinuousOn (fun w : S => (e w : ℂ) / ((‖(e w : ℂ)‖ : ℝ) : ℂ)) C := by
      have h1 : ContinuousOn (fun w : S => (e w : ℂ)) C :=
        continuous_subtype_val.comp_continuousOn (e.continuousOn.mono fun w hw => (hC hw).1.2)
      refine h1.div (Complex.continuous_ofReal.comp_continuousOn h1.norm) fun w hw => ?_
      obtain ⟨u', hu', t, ht, heq⟩ := hmaps w hw
      rw [heq, norm_mul, hD u' hu', mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact_mod_cast ht.ne'
    have hmapsTo : MapsTo (fun w : S => (e w : ℂ) / ((‖(e w : ℂ)‖ : ℝ) : ℂ)) C (D : Set ℂ) := by
      intro w hw
      obtain ⟨u', hu', t, ht, heq⟩ := hmaps w hw
      change (e w : ℂ) / ((‖(e w : ℂ)‖ : ℝ) : ℂ) ∈ (D : Set ℂ)
      rw [heq, div_norm_of_pos_mul (hD u' hu') ht]
      exact hu'
    have hconst := hCc.constant_of_mapsTo D.finite_toSet.isDiscrete hcont hmapsTo hxi hxj
    have hval : ∀ k < D.card, (e (e.symm (halfPlaneRay (u k) (hu0 k) (ρ / 2))) : ℂ) /
        ((‖(e (e.symm (halfPlaneRay (u k) (hu0 k) (ρ / 2))) : ℂ)‖ : ℝ) : ℂ) = u k := by
      intro k hk
      rw [(hsymm _ (hznorm k hk)).2.2.2, hz k hk, div_norm_of_pos_mul (hD _ (huD k hk)) hρ2]
    simp only [hval i hi, hval j hj] at hconst
    exact hne (huinj i hi j hj hconst)

/-- **The number of arms of a star.**  A set that is, in a half-plane chart at `p`, the star
with the unit directions `D` has as many arms at `p` as the star has rays. -/
theorem HalfPlanarAt.armCount_eq (h : HalfPlanarAt K p (star D)) (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hD' : ∀ u ∈ D, 0 ≤ u.im) : armCount K p = D.card :=
  MarkedSurface.armCount_eq (h.armsLE hD hD') (h.armsGE hD hD')

end star

end MarkedSurface
