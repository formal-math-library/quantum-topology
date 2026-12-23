/-
Surfaces that are near each point the zeros of a section that comes to rest.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.LimitSection
import Canon.Lemmas.SeibergWitten.MovingPath.SheetPhase
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# Surfaces of zeros of sections that come to rest

A surface in the product of the line with a three-manifold comes to rest at both ends if near each
point of the three-manifold it is the set of zeros of a section that comes to rest there, with
transverse zeros also in the limits.

## Main definition

* `SeibergWitten.MovingPath.HasSteadySectionAt`: such a section near a point.

## Main result

* `SeibergWitten.MovingPath.isSteadySurface_of_forall`: the surface comes to rest.
-/

open Complex EmbeddedContact Filter Function Manifold Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Coordinates for fields and surfaces that agree on their image. -/
theorem IsAxisChart.congr {v v' : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {Z Z' : Set (ℝ × Y)}
    {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsAxisChart he v K Z Ψ J)
    (h' : ∀ p ∈ ball (0 : ℂ × ℂ) 2, v' (Ψ p).1 (Ψ p).2 = v (Ψ p).1 (Ψ p).2 ∧
      (Ψ p ∈ Z' ↔ Ψ p ∈ Z)) : IsAxisChart he v' K Z' Ψ J :=
  { h with
    boxQuaternion_apply := fun p hp x => by rw [(h' p hp).1, h.boxQuaternion_apply p hp]
    mem_iff := fun p hp => by rw [(h' p hp).2, h.mem_iff p hp] }

section Limit

variable [CompactSpace Y] [T2Space Y]

/-- **Coordinates about points near the centre** of convergent coordinates. -/
theorem TendstoAxisChart.exists_eventually {v : ℕ → ℝ → Y → Fin 3 → ℝ} {v' : ℝ → Y → Fin 3 → ℝ}
    {Z : ℕ → Set (ℝ × Y)} {Z' : Set (ℝ × Y)} {Ψ : ℕ → ℂ × ℂ → ℝ × Y} {Ψ' : ℂ × ℂ → ℝ × Y}
    (h : TendstoAxisChart he v v' Z Z' Ψ Ψ') {q : ℕ → ℝ × Y} (hq : Tendsto q atTop (𝓝 (Ψ' 0)))
    (hqZ : ∀ᶠ n in atTop, q n ∈ Z n) {U : Set (ℝ × Y)} (hU : U ∈ 𝓝 (Ψ' 0)) :
    ∃ K, ∀ᶠ n in atTop, ∃ Ψ J, Ψ 0 = q n ∧ IsAxisChart he (v n) K (Z n) Ψ J ∧
      MapsTo Ψ (ball 0 2) U := by
  obtain ⟨K, J, J', hJ', hJ, hlim⟩ := h
  have hb : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  obtain ⟨h1, h2⟩ := tendsto_invFunOn_axisChart hJ' hJ hlim hb
  obtain ⟨P, hP, Q, hQ, h3⟩ := eventually_prod_iff.1 (tendsto_axisChart hJ hlim hb hU)
  obtain ⟨s, hs, hsQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have hq' : Tendsto (fun n => (n, q n)) atTop (atTop ×ˢ 𝓝 (Ψ' 0)) := tendsto_id.prodMk hq
  obtain ⟨t, ht, ht1, hts⟩ : ∃ t > 0, t ≤ 1 / 2 ∧ 4 * t ≤ s :=
    ⟨min (1 / 2) (s / 4), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by ring)⟩
  refine ⟨K / t, ?_⟩
  filter_upwards [hq'.eventually h1, (h2.comp hq').eventually (ball_mem_nhds 0 ht), hJ, hP, hqZ]
    with n a1 a2 a3 a4 a5
  obtain ⟨x, hx⟩ : ∃ x, x = invFunOn (Ψ n) (ball 0 2) (q n) := ⟨_, rfl⟩
  have hx0 : x ∈ ball (0 : ℂ × ℂ) 2 := hx ▸ invFunOn_mem a1
  have hxq : Ψ n x = q n := hx ▸ invFunOn_eq a1
  have hx2 : x.2 = 0 := (a3.mem_iff x hx0).1 (hxq ▸ a5)
  have hx1 : ‖x.1‖ < t := (norm_fst_le x).trans_lt (mem_ball_zero_iff.1 (hx ▸ a2))
  refine ⟨fun p => Ψ n ((x.1, 0) + t • p), fun p => J n ((x.1, 0) + t • p), ?_,
    a3.comp_smul ht (by linarith) (by linarith), fun p hp => h3 a4 (hsQ _ ?_)⟩
  · simp only [smul_zero, add_zero, ← hxq, ← hx2]
  · rw [mem_ball_zero_iff] at hp ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg ht.le, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _)]
    nlinarith

end Limit

variable (he u) {ι : Type*}

/-- Near `y` the surface `S` is the set of zeros of a section, for a unit field which is the
direction `d` there. Both come to rest, at `d' ς` and at a section with the zeros `L ς`. -/
def HasSteadySectionAt (T : ι → LinearTube e) (d : ℝ → Y → Fin 3 → ℝ) (S : Set (ℝ × Y))
    (d' : ℤˣ → Y → Fin 3 → ℝ) (L : ℤˣ → Set Y) (y : Y) : Prop :=
  ∃ (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (σ' : ℤˣ → Y → ℍ[ℝ]), IsSteady e v ∧ IsSteady e σ ∧
    (∀ᶠ z in 𝓝 y, ∀ t, v t z ⬝ᵥ v t z = 1 ∧ d t z = v t z ∧
      IsMovingSectionAt he u T 0 S v σ (t, z)) ∧
    ∀ ς : ℤˣ, (∀ᶠ z in 𝓝 y, Tendsto (fun t => v ((ς : ℤ) * t) z) atTop (𝓝 (d' ς z)) ∧
      Tendsto (fun t => σ ((ς : ℤ) * t) z) atTop (𝓝 (σ' ς z))) ∧
        IsMovingSectionAt he u T 0 (univ ×ˢ L ς) (fun _ => d' ς) (fun _ => σ' ς) (0, y)

variable {he u} [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {T : ι → LinearTube e}
  {d : ℝ → Y → Fin 3 → ℝ} {S : Set (ℝ × Y)} {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y} {y : Y}

include hdir hn

/-- Coordinates along the zeros of a section. -/
private theorem exists_isAxisChart_of_section {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    (hv : IsSteady e v) (hσ : IsSteady e σ) (h : ∀ᶠ z in 𝓝 y, ∀ t, v t z ⬝ᵥ v t z = 1 ∧
      d t z = v t z ∧ IsMovingSectionAt he u T 0 S v σ (t, z)) {t : ℝ} (ht : (t, y) ∈ S)
    {U : Set (ℝ × Y)} (hU : U ∈ 𝓝 (t, y)) : ∃ K Ψ J, Ψ 0 = (t, y) ∧ IsAxisChart he d K S Ψ J ∧
      MapsTo Ψ (ball 0 2) U := by
  have h0 {s : ℝ} {z : Y} (hz : IsMovingSectionAt he u T 0 S v σ (s, z)) :
      (s, z) ∈ S ↔ σ s z = 0 := by
    simpa using hz.eventually_eq_zero_iff.self_of_nhds.symm
  have h1 : Tendsto (fun x : ℝ × ℝ × Y => x.2.2) (𝓝 (0, t, y)) (𝓝 y) :=
    continuousAt_snd.snd
  have h2 : Tendsto (fun q : ℝ × Y => q.2) (𝓝 (t, y)) (𝓝 y) := continuousAt_snd
  have h3 := h.self_of_nhds t
  obtain ⟨K, Ψ, J, hΨ, h4, -⟩ := exists_isAxisChart_family hdir hn (v := fun _ => v)
    (σ := fun _ => σ) (p := (t, y)) (U := U ∩ {q | ∀ t, v t q.2 ⬝ᵥ v t q.2 = 1 ∧
      d t q.2 = v t q.2 ∧ IsMovingSectionAt he u T 0 S v σ (t, q.2)})
    (by
      filter_upwards [h1.eventually h] with x hx
      exact ⟨(hv.contMDiff.comp contMDiff_snd) x, (hx x.2.1).1⟩)
    (by
      filter_upwards [h1.eventually h] with x hx
      have h5 := (hx x.2.1).2.2
      exact ⟨(hσ.contMDiff.comp contMDiff_snd) x, h5.eventually_imQ_mul.self_of_nhds,
        fun h6 => h5.eventually_defect.self_of_nhds ((h0 h5).2 h6)⟩)
    ((h0 h3.2.2).1 ht) (h3.2.2.exists_ne_zero ht) (inter_mem hU (h2.eventually h))
  obtain ⟨h5, h6⟩ := h4.self_of_nhds
  exact ⟨K, Ψ 0, J 0, hΨ, h5.congr fun p hp => ⟨((h6 hp).2 _).2.1, h0 ((h6 hp).2 _).2.2⟩,
    fun p hp => (h6 hp).1⟩

/-- Coordinates along the zeros of a section at the ends, where it comes to rest. -/
private theorem exists_tendstoAxisChart_of_section {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    {σ' : ℤˣ → Y → ℍ[ℝ]} (hv : IsSteady e v) (hσ : IsSteady e σ)
    (h : ∀ᶠ z in 𝓝 y, ∀ t, v t z ⬝ᵥ v t z = 1 ∧ d t z = v t z ∧
      IsMovingSectionAt he u T 0 S v σ (t, z)) {ς : ℤˣ}
    (hς : ∀ᶠ z in 𝓝 y, Tendsto (fun t => v ((ς : ℤ) * t) z) atTop (𝓝 (d' ς z)) ∧
      Tendsto (fun t => σ ((ς : ℤ) * t) z) atTop (𝓝 (σ' ς z)))
    (h' : IsMovingSectionAt he u T 0 (univ ×ˢ L ς) (fun _ => d' ς) (fun _ => σ' ς) (0, y))
    (hy : y ∈ L ς) {a : ℕ → ℝ} (ha : Tendsto (fun n => (ς : ℤ) * a n) atTop atTop) :
    ∃ Ψ Ψ', Ψ' 0 = (0, y) ∧ TendstoAxisChart he (fun n t => d (t + a n)) (fun _ => d' ς)
      (fun n => raise (a n) ⁻¹' S) (univ ×ˢ L ς) Ψ Ψ' := by
  obtain ⟨g, hg, hg1, hg0⟩ := hv.exists_extension he ς
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := hσ.exists_extension he ς
  have h0 {s : ℝ} {z : Y} (hz : IsMovingSectionAt he u T 0 S v σ (s, z)) :
      (s, z) ∈ S ↔ σ s z = 0 := by
    simpa using hz.eventually_eq_zero_iff.self_of_nhds.symm
  have hlim {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Y → F} {k : ℝ → ℝ → Y → F}
      {z : Y} (hf : Tendsto (fun p : ℝ × Y => f ((ς : ℤ) * p.1) p.2) (atTop ×ˢ 𝓝 z)
        (𝓝 (k 0 0 z))) : Tendsto (fun t => f ((ς : ℤ) * t) z) atTop (𝓝 (k 0 0 z)) :=
    hf.comp (tendsto_id.prodMk tendsto_const_nhds)
  -- the limit
  have h1 : ∀ᶠ z in 𝓝 y, g 0 0 z = d' ς z ∧ ρ 0 0 z = σ' ς z := hς.mono fun z hz =>
    ⟨tendsto_nhds_unique (hlim (tendsto_extension hg hg1 z)) hz.1,
      tendsto_nhds_unique (hlim (tendsto_extension hρ hρ1 z)) hz.2⟩
  have h2 : ∀ᶠ z in 𝓝 y, g 0 0 z ⬝ᵥ g 0 0 z = 1 := h.mono fun z hz =>
    tendsto_nhds_unique ((((by fun_prop : Continuous fun w : Fin 3 → ℝ => w ⬝ᵥ w).tendsto _).comp
      (hlim (tendsto_extension hg hg1 z))).congr fun t => (hz _).1) tendsto_const_nhds
  have h3 : ∀ᶠ z in 𝓝 y, imQ (d' ς z) * σ' ς z = σ' ς z * imQ (direction he u z) ∧
      (z ∈ L ς ↔ σ' ς z = 0) ∧
        (z ∈ L ς → ∀ w, VortexSurface.defect e (d' ς) (fun _ => σ' ς) 0 z w = 0) := by
    have h4 : Tendsto (fun z => ((0 : ℝ), z)) (𝓝 y) (𝓝 (0, y)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [h4.eventually h'.eventually_imQ_mul, h4.eventually h'.eventually_eq_zero_iff,
      h4.eventually h'.eventually_defect] with z a1 a2 a3
    exact ⟨a1, by simpa using a2.symm, fun hz => a3 ⟨trivial, hz⟩⟩
  have h4 : Tendsto (fun x : ℝ × ℝ × Y => x.2.2) (𝓝 (0, 0, y)) (𝓝 y) := continuousAt_snd.snd
  have h5 : Tendsto (fun q : ℝ × Y => q.2) (𝓝 (0, y)) (𝓝 y) := continuousAt_snd
  have hy' := h3.self_of_nhds.2.1.1 hy
  obtain ⟨K, Ψ, J, hΨ, h6, h7⟩ := exists_isAxisChart_family hdir hn (v := g) (σ := ρ)
    (p := (0, y)) (U := {q | (∀ t, v t q.2 ⬝ᵥ v t q.2 = 1 ∧ d t q.2 = v t q.2 ∧
      IsMovingSectionAt he u T 0 S v σ (t, q.2)) ∧ (g 0 0 q.2 = d' ς q.2 ∧ ρ 0 0 q.2 = σ' ς q.2) ∧
        (q.2 ∈ L ς ↔ σ' ς q.2 = 0)})
    (by
      filter_upwards [h4.eventually h, h4.eventually h2] with x hx hx'
      refine ⟨hg x, ?_⟩
      rcases lt_or_ge 0 x.1 with h6 | h6
      · rw [hg1 _ h6]
        exact (hx _).1
      · rwa [hg0 _ h6])
    (by
      filter_upwards [h4.eventually h, h4.eventually h1.eventually_nhds, h4.eventually h3]
        with x hx hx' hx''
      refine ⟨hρ x, ?_⟩
      rcases lt_or_ge 0 x.1 with h6 | h6
      · have h7 : ρ x.1 = fun s => σ ((ς : ℤ) / x.1 + s) :=
          funext fun s => (hρ1 _ h6 s).trans (by rw [add_comm])
        have h8 := (hx ((ς : ℤ) / x.1 + x.2.1)).2.2
        rw [hg1 _ h6, add_comm]
        simp only [h7, VortexSurface.defect, pathDeriv_comp_add]
        exact ⟨h8.eventually_imQ_mul.self_of_nhds,
          fun h6 => h8.eventually_defect.self_of_nhds ((h0 h8).2 h6)⟩
      · obtain ⟨h7, h8⟩ := hx'.self_of_nhds
        have h9 (w : ℍ[ℝ]) : VortexSurface.pathDeriv e (ρ x.1) x.2.1 x.2.2 w =
            VortexSurface.pathDeriv e (fun _ => σ' ς) 0 x.2.2 w := by
          rw [VortexSurface.pathDeriv_congr (g := fun _ => σ' ς)]
          · simp only [VortexSurface.pathDeriv, deriv_const]
          · have h10 : ContinuousAt (fun q : ℝ × Y => q.2) (x.2.1, x.2.2) := continuousAt_snd
            exact (h10.eventually hx').mono fun q hq => (congrFun (hρ0 _ h6 q.1) q.2).trans hq.2
        rw [hg0 _ h6, hρ0 _ h6, h7, h8]
        refine ⟨hx''.1, fun h10 w => ?_⟩
        have h11 := hx''.2.2 (hx''.2.1.2 h10) w
        simp only [VortexSurface.defect, h7, h9] at h11 ⊢
        exact h11)
    (by rwa [h1.self_of_nhds.2]) (by
      obtain ⟨w, hw⟩ := h'.exists_ne_zero ⟨trivial, hy⟩
      refine ⟨w, ?_⟩
      rwa [VortexSurface.pathDeriv_congr (g := fun _ => σ' ς) (h5.eventually h1 |>.mono fun q hq =>
        (congrFun (hρ0 _ le_rfl q.1) q.2).trans hq.2)])
    (h5.eventually (h.and (h1.and (h3.mono fun z hz => hz.2.1))))
  have hα : Tendsto (fun n => ((ς : ℤ) * a n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ha
  refine ⟨fun n => Ψ ((ς : ℤ) * a n)⁻¹, Ψ 0, hΨ, K, fun n => J ((ς : ℤ) * a n)⁻¹, J 0, ?_, ?_,
    fun p hp => (h7 p hp).comp hα⟩
  · obtain ⟨h8, h9⟩ := h6.self_of_nhds
    refine h8.congr fun p hp => ?_
    obtain ⟨-, ⟨h10, h11⟩, h12⟩ := h9 hp
    rw [hg0 _ le_rfl, h10]
    refine ⟨rfl, ?_⟩
    simp only [mem_prod, mem_univ, true_and, h12, mem_ofPred_eq, hρ0 _ le_rfl, h11]
  · filter_upwards [hα.eventually h6, ha.eventually_gt_atTop 0] with n ⟨h8, h9⟩ h10
    have h12 : ((ς : ℤ) : ℝ) / ((ς : ℤ) * a n : ℝ)⁻¹ = a n := by
      have h13 : ((ς : ℤ) : ℝ) * (ς : ℤ) = 1 := by
        rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
      rw [div_inv_eq_mul, ← mul_assoc, h13, one_mul]
    refine h8.congr fun p hp => ?_
    obtain ⟨h11, -⟩ := h9 hp
    obtain ⟨-, h13, h14⟩ := h11 ((Ψ ((ς : ℤ) * a n)⁻¹ p).1 + a n)
    simp only [mem_ofPred_eq, hg1 _ (inv_pos.2 h10), hρ1 _ (inv_pos.2 h10), h12]
    exact ⟨h13, h0 h14⟩

omit hdir hn in
/-- Paths that come to rest converge locally uniformly. -/
private theorem tendsto_of_isSteady {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {f : ℝ → Y → F} (hf : IsSteady e f) {ς : ℤˣ} {x : F}
    (h : Tendsto (fun t => f ((ς : ℤ) * t) y) atTop (𝓝 x)) :
    Tendsto (fun p : ℝ × Y => f ((ς : ℤ) * p.1) p.2) (atTop ×ˢ 𝓝 y) (𝓝 x) := by
  obtain ⟨g, hg, hg1, -⟩ := hf.exists_extension he ς
  have h1 := tendsto_extension hg hg1 y
  have h2 : Tendsto (fun t => f ((ς : ℤ) * t) y) atTop (𝓝 (g 0 0 y)) :=
    h1.comp (tendsto_id.prodMk tendsto_const_nhds)
  rwa [tendsto_nhds_unique h2 h] at h1

/-- **A surface comes to rest** if near each point it is the set of zeros of a section that comes to
rest. -/
theorem isSteadySurface_of_forall {O : Set Y} (hO : IsOpen O)
    (h : ∀ y ∈ O, HasSteadySectionAt he u T d S d' L y) : IsSteadySurface he d S O d' L := by
  have h0 {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
      (hz : IsMovingSectionAt he u T 0 S v σ (t, y)) : (t, y) ∈ S ↔ σ t y = 0 := by
    simpa using hz.eventually_eq_zero_iff.self_of_nhds.symm
  have hcl (p : ℝ × Y) (hp : p ∈ closure S) (hpO : p.2 ∈ O) : p ∈ S := by
    obtain ⟨v, σ, -, -, hσ, h1, -⟩ := h p.2 hpO
    refine (h0 (h1.self_of_nhds p.1).2.2).2 (not_not.1 fun h2 => ?_)
    refine mem_closure_iff_frequently.1 hp ?_
    filter_upwards [hσ.contMDiff.continuous.continuousAt.eventually_ne h2,
      continuousAt_snd.eventually h1] with q hq hq'
    rwa [h0 (hq' q.1).2.2]
  have hend (ς : ℤˣ) (y : Y) (hy : y ∈ O) (hL : y ∉ L ς) :
      ∀ᶠ p in atTop ×ˢ 𝓝 y, (((ς : ℤ) * p.1, p.2) : ℝ × Y) ∉ S := by
    obtain ⟨v, σ, σ', -, hσ, h1, h2⟩ := h y hy
    have h3 : σ' ς y ≠ 0 := fun h3 => hL (by
      simpa using (h2 ς).2.eventually_eq_zero_iff.self_of_nhds.1 h3)
    filter_upwards [(tendsto_of_isSteady he hσ (h2 ς).1.self_of_nhds.2).eventually_ne h3,
      tendsto_snd.eventually h1] with q hq hq'
    rwa [h0 (hq' _).2.2]
  have htend (ς : ℤˣ) (y : Y) (hy : y ∈ O) (hL : y ∈ L ς) (a : ℕ → ℝ)
      (ha : Tendsto (fun n => (ς : ℤ) * a n) atTop atTop) : ∃ Ψ Ψ', Ψ' 0 = (0, y) ∧
        TendstoAxisChart he (fun n t => d (t + a n)) (fun _ => d' ς) (fun n => raise (a n) ⁻¹' S)
          (univ ×ˢ L ς) Ψ Ψ' := by
    obtain ⟨v, σ, σ', hv, hσ, h1, h2⟩ := h y hy
    exact exists_tendstoAxisChart_of_section hdir hn hv hσ h1 (h2 ς).1 (h2 ς).2 hL ha
  refine ⟨hO, fun p hp => ?_, fun ς y hy => ?_, hcl, hend, fun A hA hAO => ?_, htend⟩
  · obtain ⟨v, σ, -, hv, -, h1, -⟩ := h p.2 hp
    exact hv.contMDiff.continuous.continuousAt.congr
      ((continuousAt_snd.eventually h1).mono fun q hq => (hq q.1).2.1.symm)
  · obtain ⟨v, σ, σ', hv, -, h1, h2⟩ := h y hy
    exact (tendsto_of_isSteady he hv (h2 ς).1.self_of_nhds.1).congr'
      ((tendsto_snd.eventually h1).mono fun q hq => (hq _).2.1.symm)
  -- the constants
  obtain ⟨A', hA', hAA', hA'O⟩ := exists_compact_between hA hO hAO
  by_contra! hK
  choose p hpS hpA hp using fun n : ℕ => hK n A' hA' hA'O
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨⟨τ, y⟩, ⟨-, hy⟩, φ, hφ, hlim⟩ := (isCompact_univ.prod hA).tendsto_subseq
    (x := fun n => (((p n).1 : EReal), (p n).2)) fun n => ⟨trivial, hpA n⟩
  have h1 : Tendsto (fun n => (p (φ n)).2) atTop (𝓝 y) := hlim.snd_nhds
  have h2 : Tendsto (fun n => ((p (φ n)).1 : EReal)) atTop (𝓝 τ) := hlim.fst_nhds
  have key {a : ℕ → ℝ} {v' : ℝ → Y → Fin 3 → ℝ} {Z' : Set (ℝ × Y)} {Ψ : ℕ → ℂ × ℂ → ℝ × Y}
      {Ψ' : ℂ × ℂ → ℝ × Y} (hΨ : TendstoAxisChart he (fun n t => d (t + a n)) v'
        (fun n => raise (a n) ⁻¹' S) Z' Ψ Ψ') {t : ℝ} (h0 : Ψ' 0 = (t, y))
      (ha : Tendsto (fun n => (p (φ n)).1 - a n) atTop (𝓝 t)) : False := by
    have h3 (n : ℕ) (q : ℝ × Y) : raise (a n) (q.1 - a n, q.2) = q := by simp [raise]
    obtain ⟨K, hK⟩ := hΨ.exists_eventually (q := fun n => ((p (φ n)).1 - a n, (p (φ n)).2))
      (h0 ▸ ha.prodMk_nhds h1) (.of_forall fun n => by
        rw [mem_preimage, h3]
        exact hpS _) (U := {q | q.2 ∈ A'}) (by
          rw [h0]
          exact continuousAt_snd.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 (hAA' hy)))
    obtain ⟨n, ⟨Ψ₁, J₁, h4, h5, h6⟩, h7⟩ := (hK.and ((tendsto_natCast_atTop_atTop.comp
      hφ.tendsto_atTop).eventually_ge_atTop K)).exists
    refine hp (φ n) (fun x => raise (a n) (Ψ₁ x)) J₁ ?_ ?_ fun x hx => ⟨trivial, h6 hx⟩
    · simp only [h4, h3]
    · have h8 := (h5.raise (a n)).of_le h7
      rw [image_preimage_eq S fun q => ⟨_, h3 n q⟩] at h8
      simp only [sub_add_cancel] at h8
      exact h8
  have hinf (ς : ℤˣ) (h3 : Tendsto (fun n => (ς : ℤ) * (p (φ n)).1) atTop atTop) : False := by
    have h4 : y ∈ L ς := by
      by_contra hL
      obtain ⟨n, hn⟩ := ((h3.prodMk h1).eventually (hend ς y (hAO hy) hL)).exists
      have h5 : ((ς : ℤ) : ℝ) * ((ς : ℤ) * (p (φ n)).1) = (p (φ n)).1 := by
        rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
      exact hn (by rw [h5]; exact hpS _)
    obtain ⟨Ψ, Ψ', h5, h6⟩ := htend ς y (hAO hy) h4 _ h3
    exact key h6 h5 (by simp)
  induction τ using EReal.rec with
  | bot => exact hinf (-1) (by simpa using EReal.tendsto_coe_nhds_bot_iff.1 h2)
  | top => exact hinf 1 (by simpa using EReal.tendsto_coe_nhds_top_iff.1 h2)
  | coe t =>
    have h3 := EReal.tendsto_coe.1 h2
    obtain ⟨v, σ, -, hv, hσ, h4, -⟩ := h y (hAO hy)
    obtain ⟨K, Ψ, J, h5, h6, -⟩ := exists_isAxisChart_of_section hdir hn hv hσ h4 (hcl (t, y)
      (mem_closure_of_tendsto (h3.prodMk_nhds h1) (.of_forall fun n => hpS _)) (hAO hy)) univ_mem
    have h7 : raise 0 ⁻¹' S = S := by
      ext q
      simp [raise]
    exact key (a := fun _ => 0) (Ψ := fun _ => Ψ) ⟨K, fun _ => J, J, h6, .of_forall fun n => by
      simpa only [add_zero, h7] using h6, fun p hp => tendsto_const_nhds⟩ h5 (by simpa using h3)

end SeibergWitten.MovingPath
