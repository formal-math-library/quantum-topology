/-
Finitely many disjoint neck spheres separating the two sides of an open set.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.NeckPath
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.Separation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Cutting along necks

Let every frontier point of an open set `P` of a closed three-manifold be the centre of a good
neck that misses a set `F`.  Then finitely many of these necks have disjoint shells of a given
width, and no connected set off their middle spheres meets both `F ∩ P` and `F \ P`.

The necks are a maximal family whose middle spheres are far from one another.  In the coordinates
of the neck of a frontier point `x` off the spheres, either spheres lie on both sides, and then the
component of `x` is trapped in the neck; or there is one only on one side, and then the component
continues through a long band free of spheres and frontier points, a dead end in the sense of
`Riemannian.Surgery.DeadEnd`.

* `Riemannian.Surgery.exists_separating_necks`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 6

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

private abbrev Sph := sphere (0 : Space 3) 1

/-- The point with direction `θ` and logarithmic radius `σ t`. -/
def polar (σ : ℝ) (p : sphere (0 : Space 3) 1 × ℝ) : Space 3 :=
  Real.exp (σ * p.2) • (p.1 : Space 3)

theorem continuous_polar (σ : ℝ) : Continuous (polar σ) := by
  unfold polar; fun_prop

theorem log_norm_polar (σ : ℝ) (p : sphere (0 : Space 3) 1 × ℝ) :
    Real.log ‖polar σ p‖ = σ * p.2 := by
  rw [polar, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]

theorem polar_ne_zero (σ : ℝ) (p : sphere (0 : Space 3) 1 × ℝ) : polar σ p ≠ 0 :=
  smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere p.1)

theorem log_norm_eq_zero {z : Space 3} (hz : ‖z‖ = 1) : Real.log ‖z‖ = 0 := by
  rw [hz, Real.log_one]

/-- Every point but the origin has coordinates. -/
theorem exists_polar_eq {σ : ℝ} (hσ : σ * σ = 1) {z : Space 3} (hz : z ≠ 0) :
    ∃ θ, polar σ (θ, σ * Real.log ‖z‖) = z := by
  refine ⟨⟨‖z‖⁻¹ • z, by simp [norm_smul, hz]⟩, ?_⟩
  rw [polar]
  show Real.exp (σ * (σ * Real.log ‖z‖)) • (‖z‖⁻¹ • z) = z
  rw [← mul_assoc, hσ, one_mul, Real.exp_log (norm_pos_iff.2 hz),
    smul_inv_smul₀ (norm_ne_zero_iff.2 hz)]

/-- The coordinates are unique. -/
theorem polar_injective {σ : ℝ} (hσ : σ * σ = 1) : Injective (polar σ) := by
  intro p q h
  have ht : p.2 = q.2 := by
    have h' := congrArg (fun z => σ * Real.log ‖z‖) h
    simpa [log_norm_polar, ← mul_assoc, hσ] using h'
  refine Prod.ext (Subtype.ext ?_) ht
  rw [polar, polar, ht] at h
  exact smul_right_injective _ (Real.exp_ne_zero _) h

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}

/-- The image of an open part of the shell of a neck is open. -/
theorem IsNeck.isOpen_image {ε Q : ℝ} {φ : Space 3 → M} (h : IsNeck g ε Q φ) (hε : ε < 2)
    {s : Set (Space 3)} (hs : IsOpen s) (hsub : s ⊆ shell 3 ε⁻¹) : IsOpen (φ '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← h.map_nhds hε (hsub hz)]
  exact image_mem_map (hs.mem_nhds hz)

variable [T2Space M]

omit [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] in
/-- The middle spheres, off which the components are taken. -/
theorem isClosed_spheres {N : ℕ} {φ : Fin N → Space 3 → M}
    (hφ : ∀ i, ContinuousOn (φ i) (sphere 0 1)) : IsClosed (⋃ i, φ i '' sphere 0 1) :=
  isClosed_iUnion_of_finite fun i =>
    ((isCompact_sphere _ _).image_of_continuousOn (hφ i)).isClosed

/-- **The dead end of a frontier point with spheres on one side only.** In the neck `φ`, oriented
by `σ`, let `v` be the height of the highest sphere, each height of it being attained on a sphere,
let the band up to `300 L` above it avoid the spheres and that from `30 L` to `300 L` the
frontier of `P`. -/
theorem exists_deadEnd {ε Q L σ : ℝ} {φ : Space 3 → M} (hφ : IsNeck g ε Q φ) (hε : ε < 2)
    (hL : 10 ≤ L) (hroom : 1000 * L ≤ ε⁻¹) (hσ : σ * σ = 1) {P S C : Set M}
    (hC : ∀ W : Set M, IsPreconnected W → W ⊆ Sᶜ → (W ∩ C).Nonempty → W ⊆ C) (hCS : C ⊆ Sᶜ)
    {v : Sph → ℝ} (hv : Continuous v) (hvl : ∀ θ, -(10 * L) ≤ v θ) (hvu : ∀ θ, v θ ≤ 2)
    (hvS : ∀ θ, φ (polar σ (θ, v θ)) ∈ S)
    (hband : ∀ θ t, v θ < t → t < 300 * L → φ (polar σ (θ, t)) ∉ S)
    (hfree : ∀ θ t, 30 * L < t → t < 300 * L → φ (polar σ (θ, t)) ∉ frontier P)
    {θ₀ : Sph} (hθ₀ : v θ₀ < 0) (hx : φ (polar σ (θ₀, 0)) ∈ C) :
    ∃ d : DeadEnd P C, φ (polar σ (θ₀, 0)) ∈ d.V ∧
      d.V ⊆ φ '' shell 3 ε⁻¹ ∧
      (∀ p ∈ d.V \ d.B, ∃ θ t, t ∈ Icc (-(10 * L)) (30 * L) ∧ φ (polar σ (θ, t)) = p) ∧
      ∀ t ∈ Ioo (30 * L) (300 * L), φ (polar σ (θ₀, t)) ∈ d.B := by
  have hL0 : 0 < L := by linarith
  have hsh : ∀ θ t, -(10 * L) ≤ t → t ≤ 300 * L → polar σ (θ, t) ∈ shell 3 ε⁻¹ := by
    intro θ t h1 h2
    refine mem_shell_iff.2 ⟨polar_ne_zero _ _, ?_⟩
    have hσ1 : |σ| = 1 := by nlinarith [abs_mul_abs_self σ, abs_nonneg σ]
    rw [log_norm_polar, abs_mul, hσ1, one_mul, abs_lt]
    constructor <;> linarith
  -- the two regions in coordinates
  set A : Set (Sph × ℝ) := {p | v p.1 < p.2 ∧ p.2 < 300 * L} with hA
  set A' : Set (Sph × ℝ) := {p | 30 * L < p.2 ∧ p.2 < 300 * L} with hA'
  set K : Set (Sph × ℝ) := {p | v p.1 ≤ p.2 ∧ p.2 ≤ 30 * L} with hK
  have hAsub : A' ⊆ A := fun p hp => ⟨by linarith [hvu p.1, hp.1], hp.2⟩
  have hAI : ∀ p ∈ A, -(10 * L) ≤ p.2 ∧ p.2 ≤ 300 * L := fun p hp =>
    ⟨(hvl p.1).trans hp.1.le, hp.2.le⟩
  have hAo : IsOpen A := (isOpen_lt (hv.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  have hA'o : IsOpen A' := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  have hopen : ∀ B : Set (Sph × ℝ), IsOpen B → B ⊆ A → IsOpen ((φ ∘ polar σ) '' B) := by
    intro B hB hBA
    rw [image_comp]
    refine hφ.isOpen_image hε ?_ ?_
    · have hc : ContinuousOn (fun z : Space 3 => ((‖z‖⁻¹ • z : Space 3), σ * Real.log ‖z‖)) {0}ᶜ :=
        ((continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 hz).smul
          continuousOn_id).prodMk ((continuous_norm.continuousOn.log
            fun z hz => norm_ne_zero_iff.2 hz).const_smul σ)
      obtain ⟨B', hB', hBB'⟩ : ∃ B' : Set (Space 3 × ℝ), IsOpen B' ∧
          (fun p : Sph × ℝ => ((p.1 : Space 3), p.2)) ⁻¹' B' = B :=
        ((Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id).isOpen_iff.1 hB)
      refine (show polar σ '' B = {0}ᶜ ∩
        (fun z : Space 3 => ((‖z‖⁻¹ • z : Space 3), σ * Real.log ‖z‖)) ⁻¹' B' from ?_) ▸
          hc.isOpen_inter_preimage isOpen_compl_singleton hB'
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨polar_ne_zero σ p, ?_⟩
        rw [mem_preimage, log_norm_polar, ← mul_assoc, hσ, one_mul,
          show ‖polar σ p‖⁻¹ • polar σ p = (p.1 : Space 3) by
            rw [polar, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
              Real.norm_of_nonneg (Real.exp_pos _).le, inv_smul_smul₀ (Real.exp_ne_zero _)]]
        exact hBB'.ge hp
      · rintro ⟨hz, hzB⟩
        obtain ⟨θ, hθ⟩ := exists_polar_eq hσ hz
        refine ⟨(θ, σ * Real.log ‖z‖), hBB'.le ?_, hθ⟩
        have h1 : (θ : Space 3) = ‖z‖⁻¹ • z := by
          conv_rhs => rw [← hθ]
          rw [polar, norm_smul, mem_sphere_zero_iff_norm.1 θ.2, mul_one,
            Real.norm_of_nonneg (Real.exp_pos _).le, inv_smul_smul₀ (Real.exp_ne_zero _)]
        rw [mem_preimage]
        simpa [h1] using hzB
    · rintro _ ⟨p, hp, rfl⟩
      exact hsh p.1 p.2 (hAI p (hBA hp)).1 (hAI p (hBA hp)).2
  have hcont : ∀ B ⊆ {p : Sph × ℝ | -(10 * L) ≤ p.2 ∧ p.2 ≤ 300 * L},
      ContinuousOn (φ ∘ polar σ) B := fun B hB =>
    hφ.contMDiffOn.continuousOn.comp (continuous_polar σ).continuousOn
      fun p hp => hsh p.1 p.2 (hB hp).1 (hB hp).2
  have hconn : ∀ B : Set (Sph × ℝ), ∀ w : Sph → ℝ, Continuous w → (∀ θ, w θ < 300 * L) →
      B = {p | w p.1 < p.2 ∧ p.2 < 300 * L} → IsPreconnected B := by
    intro B w hw hw' hB
    have : PreconnectedSpace Sph := Subtype.preconnectedSpace
      (isPreconnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    have hI : (univ ×ˢ Ioo (0 : ℝ) 1 : Set (Sph × ℝ)) |> IsPreconnected :=
      isPreconnected_univ.prod isPreconnected_Ioo
    convert hI.image (fun p => (p.1, w p.1 + p.2 * (300 * L - w p.1))) (by fun_prop) using 1
    ext ⟨θ, t⟩
    rw [hB]
    have h0 : 0 < 300 * L - w θ := sub_pos.2 (hw' θ)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(θ, (t - w θ) / (300 * L - w θ)), ⟨mem_univ _, div_pos (by linarith) h0,
        (div_lt_one h0).2 (by linarith)⟩, Prod.ext rfl ?_⟩
      show w θ + (t - w θ) / (300 * L - w θ) * (300 * L - w θ) = t
      rw [div_mul_cancel₀ _ h0.ne']
      ring
    · rintro ⟨⟨θ', s⟩, ⟨-, hs1, hs2⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h
      exact ⟨by nlinarith, by nlinarith⟩
  have hAc : IsPreconnected A := hconn A v hv (fun θ => by linarith [hvu θ]) rfl
  have hA'c : IsPreconnected A' :=
    hconn A' (fun _ => 30 * L) continuous_const (fun _ => by linarith) rfl
  have hAC : (φ ∘ polar σ) '' A ⊆ C := hC _ (hAc.image _ (hcont A hAI))
    (by rintro _ ⟨p, hp, rfl⟩; exact hband p.1 p.2 hp.1 hp.2)
    ⟨_, ⟨(θ₀, 0), ⟨hθ₀, by linarith⟩, rfl⟩, hx⟩
  have hinj : InjOn (φ ∘ polar σ) A := fun p hp q hq h => polar_injective hσ
    (hφ.injOn (hsh p.1 p.2 (hAI p hp).1 (hAI p hp).2) (hsh q.1 q.2 (hAI q hq).1 (hAI q hq).2) h)
  refine ⟨⟨(φ ∘ polar σ) '' A, (φ ∘ polar σ) '' A', hopen A hAo subset_rfl, hAC,
    hAc.image _ (hcont A hAI), hopen A' hA'o hAsub, hA'c.image _ (hcont A' fun p hp =>
      hAI p (hAsub hp)), ⟨_, (θ₀, 31 * L), ⟨by linarith, by linarith⟩, rfl⟩, image_mono hAsub,
    disjoint_left.2 ?_, ?_⟩, ⟨(θ₀, 0), ⟨hθ₀, by linarith⟩, rfl⟩, ?_, ?_,
    fun t ht => ⟨(θ₀, t), ht, rfl⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hfree p.1 p.2 hp.1 hp.2
  · -- the rest is closed in `C`
    have hKI : K ⊆ {p | -(10 * L) ≤ p.2 ∧ p.2 ≤ 300 * L} := fun p hp =>
      ⟨(hvl p.1).trans hp.1, hp.2.trans (by linarith)⟩
    have hKc : IsCompact K := by
      refine (isCompact_univ.prod (isCompact_Icc (a := -(10 * L)) (b := 30 * L))).of_isClosed_subset
        ((isClosed_le (hv.comp continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd continuous_const))
        fun p hp => ⟨mem_univ _, (hvl p.1).trans hp.1, hp.2⟩
    have hsub : (φ ∘ polar σ) '' A \ (φ ∘ polar σ) '' A' ⊆ (φ ∘ polar σ) '' K := by
      rintro _ ⟨⟨p, hp, rfl⟩, hp'⟩
      exact mem_image_of_mem _ ⟨hp.1.le, not_lt.1 fun h => hp' ⟨p, ⟨h, hp.2⟩, rfl⟩⟩
    rintro x ⟨hx1, hxC⟩
    obtain ⟨p, hp, rfl⟩ :=
      closure_minimal hsub (hKc.image_of_continuousOn (hcont K hKI)).isClosed hx1
    have hlt : v p.1 < p.2 := hp.1.lt_of_ne fun h => hCS hxC (by
      show φ (polar σ (p.1, p.2)) ∈ S
      rw [← h]
      exact hvS p.1)
    refine ⟨⟨p, ⟨hlt, by linarith [hp.2]⟩, rfl⟩, ?_⟩
    rintro ⟨q, hq, hqp⟩
    obtain rfl := hinj (hAsub hq) ⟨hlt, by linarith [hp.2]⟩ hqp
    exact hp.2.not_gt hq.1
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hsh p.1 p.2 (hAI p hp).1 (hAI p hp).2, rfl⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hp'⟩
    exact ⟨p.1, p.2, ⟨(hAI p hp).1, not_lt.1 fun h => hp' ⟨p, ⟨h, hp.2⟩, rfl⟩⟩, rfl⟩

/-- **A frontier point between two spheres is trapped.** In the neck `φ` let `lo` and `hi` be
heights on the spheres with `lo < hi` at a point of `C`; then `C` lies in the neck. -/
theorem subset_neck_of_two_sided {ε Q : ℝ} {φ : Space 3 → M} (hφ : IsNeck g ε Q φ) (hε : ε < 2)
    {S C : Set M} (hCc : IsPreconnected C) (hCS : C ⊆ Sᶜ) {lo hi : Sph → ℝ}
    (hlo : Continuous lo) (hhi : Continuous hi) (hlob : ∀ θ, |lo θ| < ε⁻¹)
    (hhib : ∀ θ, |hi θ| < ε⁻¹) (hloS : ∀ θ, φ (polar 1 (θ, lo θ)) ∈ S)
    (hhiS : ∀ θ, φ (polar 1 (θ, hi θ)) ∈ S) {θ₀ : Sph} {t₀ : ℝ} (h₀ : lo θ₀ < t₀ ∧ t₀ < hi θ₀)
    (hx : φ (polar 1 (θ₀, t₀)) ∈ C) : C ⊆ φ '' shell 3 ε⁻¹ := by
  set s : Set (Space 3) := {z | z ≠ 0} ∩
    polar 1 '' {p | lo p.1 < p.2 ∧ p.2 < hi p.1} with hs
  have hsh : ∀ p : Sph × ℝ, lo p.1 ≤ p.2 → p.2 ≤ hi p.1 → polar 1 p ∈ shell 3 ε⁻¹ := by
    intro p h1 h2
    refine mem_shell_iff.2 ⟨polar_ne_zero _ _, ?_⟩
    rw [log_norm_polar, one_mul, abs_lt]
    exact ⟨(abs_lt.1 (hlob p.1)).1.trans_le h1, h2.trans_lt (abs_lt.1 (hhib p.1)).2⟩
  have hso : IsOpen (polar 1 '' {p | lo p.1 < p.2 ∧ p.2 < hi p.1}) := by
    let c : Space 3 → Sph := fun z =>
      if hz : z = 0 then θ₀ else ⟨‖z‖⁻¹ • z, by simp [norm_smul, hz]⟩
    have hcc : ContinuousOn c {0}ᶜ := by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      refine ((continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 hz).smul
        continuousOn_id).congr fun z hz => ?_
      simp [c, show z ≠ 0 from hz]
    have hlog : ContinuousOn (fun z : Space 3 => Real.log ‖z‖) {0}ᶜ :=
      continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz
    have hopn : IsOpen ({0}ᶜ ∩ (fun z => (Real.log ‖z‖ - lo (c z), hi (c z) - Real.log ‖z‖)) ⁻¹'
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
      ((hlog.sub (hlo.comp_continuousOn hcc)).prodMk
        ((hhi.comp_continuousOn hcc).sub hlog)).isOpen_inter_preimage isOpen_compl_singleton
          (isOpen_Ioi.prod isOpen_Ioi)
    convert hopn using 1
    ext z
    constructor
    · rintro ⟨⟨θ, t⟩, ⟨h1, h2⟩, rfl⟩
      refine ⟨polar_ne_zero _ _, ?_⟩
      have hc : c (polar 1 (θ, t)) = θ := by
        refine Subtype.ext ?_
        simp only [c, dif_neg (polar_ne_zero 1 (θ, t))]
        rw [polar, norm_smul, mem_sphere_zero_iff_norm.1 θ.2, mul_one,
          Real.norm_of_nonneg (Real.exp_pos _).le, inv_smul_smul₀ (Real.exp_ne_zero _)]
      simp only [mem_preimage, mem_prod, mem_Ioi, hc, log_norm_polar, one_mul, sub_pos]
      exact ⟨h1, h2⟩
    · rintro ⟨hz, h⟩
      simp only [mem_preimage, mem_prod, mem_Ioi, sub_pos] at h
      refine ⟨(c z, Real.log ‖z‖), h, ?_⟩
      simp only [polar, c, dif_neg (show z ≠ 0 from hz), one_mul,
        Real.exp_log (norm_pos_iff.2 hz), smul_inv_smul₀ (norm_ne_zero_iff.2 hz)]
  set A : Set M := (φ ∘ polar 1) '' {p | lo p.1 < p.2 ∧ p.2 < hi p.1}
  have hAo : IsOpen A := by
    rw [show A = φ '' (polar 1 '' _) from image_comp _ _ _]
    exact hφ.isOpen_image hε hso (by rintro _ ⟨p, hp, rfl⟩; exact hsh p hp.1.le hp.2.le)
  set K : Set M := (φ ∘ polar 1) '' {p | lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1}
  have hKc : IsClosed K := by
    refine (IsCompact.image_of_continuousOn ?_ (hφ.contMDiffOn.continuousOn.comp
      (continuous_polar 1).continuousOn fun p hp => hsh p hp.1 hp.2)).isClosed
    refine (isCompact_univ.prod (isCompact_Icc (a := -ε⁻¹) (b := ε⁻¹))).of_isClosed_subset
      ((isClosed_le (hlo.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hhi.comp continuous_fst)))
      fun p hp => ⟨mem_univ _, (abs_lt.1 (hlob p.1)).1.le.trans hp.1,
        hp.2.trans (abs_lt.1 (hhib p.1)).2.le⟩
  have hKA : K ∩ C ⊆ A := by
    rintro _ ⟨⟨⟨θ, t⟩, ⟨h1, h2⟩, rfl⟩, hpC⟩
    refine ⟨(θ, t), ⟨lt_of_le_of_ne h1 fun h => hCS hpC ?_, lt_of_le_of_ne h2 fun h => hCS hpC ?_⟩,
      rfl⟩
    · show φ (polar 1 (θ, t)) ∈ S
      rw [show t = lo θ from h.symm]
      exact hloS θ
    · show φ (polar 1 (θ, t)) ∈ S
      rw [show t = hi θ from h]
      exact hhiS θ
  intro q hq
  by_contra hqn
  have hAK : A ⊆ K := image_mono fun p hp => ⟨hp.1.le, hp.2.le⟩
  have hqK : q ∉ K := fun h => hqn (by
    obtain ⟨p, hp, rfl⟩ := hKA ⟨h, hq⟩
    exact mem_image_of_mem φ (hsh p hp.1.le hp.2.le))
  obtain ⟨z, hzC, hz1, hz2⟩ := hCc A Kᶜ hAo hKc.isOpen_compl
    (fun z hz => (em (z ∈ K)).imp (fun h => hKA ⟨h, hz⟩) id)
    ⟨_, hx, (θ₀, t₀), h₀, rfl⟩ ⟨q, hq, hqK⟩
  exact hz2 (hAK hz1)

/-- A point of the middle sphere of the neck of `z` lies in the neck of `x` at height at most
`4 L`, or the other way round. -/
def AreNear (φ : M → Space 3 → M) (L : ℝ) (x z : M) : Prop :=
  (∃ a : Space 3, a ≠ 0 ∧ |Real.log ‖a‖| ≤ 4 * L ∧ φ x a ∈ φ z '' sphere 0 1) ∨
    ∃ a : Space 3, a ≠ 0 ∧ |Real.log ‖a‖| ≤ 4 * L ∧ φ z a ∈ φ x '' sphere 0 1

omit [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A finite maximal family of points of a compact set, if nearby points are related. -/
theorem exists_maximal_apart {X : Set M} (hX : IsCompact X) (R : M → M → Prop)
    (hsymm : ∀ x z, R x z → R z x) (hloc : ∀ x ∈ X, ∃ U ∈ 𝓝 x, ∀ z ∈ X ∩ U, ∀ z' ∈ X ∩ U, R z z') :
    ∃ s : Finset M, (↑s ⊆ X) ∧ (∀ x ∈ s, ∀ z ∈ s, x ≠ z → ¬ R x z) ∧
      ∀ x ∈ X, ∃ z ∈ s, R x z := by
  classical
  choose! U hU hUR using hloc
  obtain ⟨T, hTX, hcov⟩ := hX.elim_nhds_subcover U hU
  let p : ℕ → Prop := fun k => ∃ s : Finset M, s.card = k ∧ ↑s ⊆ X ∧
    ∀ x ∈ s, ∀ z ∈ s, x ≠ z → ¬ R x z
  have hp0 : p 0 := ⟨∅, rfl, by simp, by simp⟩
  have hbound : ∀ k, p k → k ≤ T.card := by
    rintro _ ⟨s, rfl, hsX, hs⟩
    have hex : ∀ x ∈ s, ∃ t ∈ T, x ∈ U t := fun x hx => by
      simpa using hcov (hsX hx)
    choose! f hf hfU using hex
    refine Finset.card_le_card_of_injOn f hf fun x hx z hz h => by_contra fun hne => ?_
    exact hs x hx z hz hne (hUR (f x) (hTX _ (hf x hx)) x ⟨hsX hx, hfU x hx⟩ z
      ⟨hsX hz, h ▸ hfU z hz⟩)
  obtain ⟨s, hcard, hsX, hs⟩ := Nat.findGreatest_spec (P := p) (Nat.zero_le T.card) hp0
  refine ⟨s, hsX, hs, fun x hx => ?_⟩
  by_contra hno
  push Not at hno
  have hxs : x ∉ s := fun h =>
    hno x h (hUR x hx x ⟨hx, mem_of_mem_nhds (hU x hx)⟩ x ⟨hx, mem_of_mem_nhds (hU x hx)⟩)
  have hp : p (s.card + 1) := by
    refine ⟨insert x s, Finset.card_insert_of_notMem hxs, by
      simp [insert_subset_iff, hx, hsX], fun a ha b hb hab => ?_⟩
    rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · exact ha ▸ hno b hb
    · exact fun h => hno a ha (hsymm _ _ (hb ▸ h))
    · exact hs a ha b hb hab
  have := Nat.le_findGreatest (P := p) (hbound _ hp) hp
  omega

/-- **Necks that separate the two sides of an open set.** In a closed three-manifold let every
frontier point of the open set `P` be the centre of a neck of quality `ε ≤ ε₀` that misses `F`,
and `1000 L ≤ 1/ε`.  Then finitely many such necks have jointly injective shells of width `L`, and
on a connected set off their middle spheres all points of `F` are on one side of `P`. -/
theorem exists_separating_necks :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x)} {ε L : ℝ} {P F : Set M},
      ε ≤ ε₀ → 10 ≤ L → 1000 * L ≤ ε⁻¹ →
      (∀ x ∈ frontier P, ∃ Q φ, IsNeck g ε Q φ ∧ (∃ y : Space 3, ‖y‖ = 1 ∧ φ y = x) ∧
        Disjoint (φ '' shell 3 ε⁻¹) F) →
      ∃ (N : ℕ) (Q : Fin N → ℝ) (φ : Fin N → Space 3 → M),
        (∀ i, IsNeck g ε (Q i) (φ i) ∧ (∃ y : Space 3, ‖y‖ = 1 ∧ φ i y ∈ frontier P) ∧
          Disjoint (φ i '' shell 3 ε⁻¹) F) ∧
        InjOn (fun p : Fin N × Space 3 => φ p.1 p.2) (univ ×ˢ shell 3 L) ∧
        ∀ C : Set M, IsPreconnected C → C ⊆ (⋃ i, φ i '' sphere 0 1)ᶜ →
          ∀ p ∈ C ∩ F, ∀ q ∈ C ∩ F, (p ∈ P ↔ q ∈ P) := by
  obtain ⟨ε₁, hε₁, hlift⟩ := exists_lift_in_neck.{u}
  obtain ⟨ε₂, hε₂, hgraph⟩ := exists_overlap.{u} (show (0 : ℝ) < 1 from one_pos)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro M _ _ _ _ _ g ε L P F hεε hL hroom hneck
  classical
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Space 3) M
  have hl : ε ≤ ε₁ := hεε.trans (min_le_left _ _)
  have hg' : ε ≤ ε₂ := hεε.trans (min_le_right _ _)
  set X := frontier P with hX
  choose! Qx φx hφx hyx hFx using hneck
  choose! y hy1 hy2 using hyx
  have hε : ∀ x ∈ X, ε < 2 := fun x hx => by
    have h0 := (hφx x hx).quality_pos
    rw [← inv_lt_inv₀ (by norm_num : (0:ℝ) < 2) h0]
    linarith
  have hsh1 : ∀ z : Space 3, ‖z‖ = 1 → z ∈ shell 3 ε⁻¹ := fun z hz =>
    mem_shell_of_norm_eq_one (by linarith) hz
  have hshl : ∀ z : Space 3, z ≠ 0 → |Real.log ‖z‖| ≤ 900 * L → z ∈ shell 3 ε⁻¹ := fun z hz h =>
    mem_shell_iff.2 ⟨hz, h.trans_lt (by linarith)⟩
  -- the selection
  obtain ⟨s, hsX, hapart, hnear⟩ := exists_maximal_apart (M := M) (isClosed_frontier.isCompact)
    (AreNear φx L) (fun x z h => h.symm) (X := X) fun x hx => by
      refine ⟨φx x '' shell 3 (L / 4), ((hφx x hx).isOpen_image (hε x hx) (isOpen_shell _ _)
        (shell_mono (by linarith))).mem_nhds
          ⟨y x, mem_shell_of_norm_eq_one (by linarith) (hy1 x hx),
          hy2 x hx⟩, ?_⟩
      rintro z ⟨hz, a, ha, hza⟩ z' ⟨hz', a', ha', hza'⟩
      obtain ⟨ha0, ha⟩ := mem_shell_iff.1 ha
      obtain ⟨ha0', ha'⟩ := mem_shell_iff.1 ha'
      have hb : |Real.log ‖a'‖ - Real.log ‖a‖| ≤ L / 2 := by
        linarith [abs_sub (Real.log ‖a'‖) (Real.log ‖a‖)]
      obtain ⟨c, hc, hcz, hcl⟩ := hlift hl (hφx z hz) (hφx x hx) (hsh1 _ (hy1 z hz))
        (hshl a ha0 (by linarith)) (hshl a' ha0' (by linarith)) ((hy2 z hz).trans hza.symm)
        (by rw [log_norm_eq_zero (hy1 z hz), abs_zero]; linarith)
      rw [log_norm_eq_zero (hy1 z hz), sub_zero] at hcl
      exact Or.inl ⟨c, ne_zero_of_mem_shell hc, by linarith,
        y z', mem_sphere_zero_iff_norm.2 (hy1 z' hz'),
        (hy2 z' hz').trans (hza'.symm.trans hcz.symm)⟩
  -- every frontier point sees a chosen sphere at height at most `9 L`
  have hsee : ∀ x ∈ X, ∃ i ∈ s, ∃ a : Space 3, a ≠ 0 ∧ |Real.log ‖a‖| ≤ 9 * L ∧
      φx x a ∈ φx i '' sphere 0 1 := by
    intro x hx
    obtain ⟨i, hi, ⟨a, ha0, ha, hai⟩ | ⟨a, ha0, ha, z, hz, hza⟩⟩ := hnear x hx
    · exact ⟨i, hi, a, ha0, by linarith, hai⟩
    have hiX := hsX hi
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hb : |Real.log ‖y i‖ - Real.log ‖a‖| ≤ 4 * L := by
      rwa [log_norm_eq_zero (hy1 i hiX), zero_sub, abs_neg]
    obtain ⟨c, hc, hcz, hcl⟩ := hlift hl (hφx x hx) (hφx i hiX) (hsh1 z hz1)
      (hshl a ha0 (by linarith)) (hsh1 _ (hy1 i hiX)) hza
      (by rw [log_norm_eq_zero hz1, abs_zero]; linarith)
    rw [log_norm_eq_zero hz1, sub_zero] at hcl
    exact ⟨i, hi, c, ne_zero_of_mem_shell hc, by linarith,
      y i, mem_sphere_zero_iff_norm.2 (hy1 i hiX), hcz.symm⟩
  refine ⟨s.card, fun i => Qx (s.equivFin.symm i), fun i => φx (s.equivFin.symm i),
    fun i => ⟨hφx _ (hsX (s.equivFin.symm i).2), ⟨y _, hy1 _ (hsX (s.equivFin.symm i).2), ?_⟩,
      hFx _ (hsX (s.equivFin.symm i).2)⟩, ?_, ?_⟩
  · show φx _ (y _) ∈ X
    rw [hy2 _ (hsX (s.equivFin.symm i).2)]
    exact hsX (s.equivFin.symm i).2
  · -- the shells are disjoint
    rintro ⟨i, a⟩ ⟨-, ha⟩ ⟨k, b⟩ ⟨-, hb⟩ heq
    simp only at heq
    set x := s.equivFin.symm i
    set z := s.equivFin.symm k
    obtain ⟨ha0, ha'⟩ := mem_shell_iff.1 ha
    obtain ⟨hb0, hb'⟩ := mem_shell_iff.1 hb
    by_cases hik : i = k
    · subst hik
      exact Prod.ext rfl ((hφx _ (hsX x.2)).injOn (hshl a ha0 (by linarith))
        (hshl b hb0 (by linarith)) heq)
    exfalso
    have hne : (x : M) ≠ z := fun h => hik (s.equivFin.symm.injective (Subtype.ext h))
    have hb1 : |Real.log ‖y (z : M)‖ - Real.log ‖b‖| ≤ L := by
      rw [log_norm_eq_zero (hy1 _ (hsX z.2)), zero_sub, abs_neg]; linarith
    obtain ⟨c, hc, hcz, hcl⟩ := hlift hl (hφx _ (hsX x.2)) (hφx _ (hsX z.2))
      (hshl a ha0 (by linarith)) (hshl b hb0 (by linarith)) (hsh1 _ (hy1 _ (hsX z.2))) heq
      (by linarith)
    refine hapart _ x.2 _ z.2 hne (Or.inl ⟨c, ne_zero_of_mem_shell hc, ?_, y (z : M),
      mem_sphere_zero_iff_norm.2 (hy1 _ (hsX z.2)), hcz.symm⟩)
    linarith [abs_sub_abs_le_abs_sub (Real.log ‖c‖) (Real.log ‖a‖)]
  -- separation
  intro C₀ hC₀ hC₀S p hp q hq
  set S : Set M := ⋃ i, φx (s.equivFin.symm i) '' sphere 0 1 with hS
  have hSmem : ∀ w, w ∈ S ↔ ∃ i ∈ s, w ∈ φx i '' sphere 0 1 := by
    intro w
    rw [hS, mem_iUnion]
    exact ⟨fun ⟨i, h⟩ => ⟨_, (s.equivFin.symm i).2, h⟩,
      fun ⟨i, hi, h⟩ => ⟨s.equivFin ⟨i, hi⟩, by rw [Equiv.symm_apply_apply]; exact h⟩⟩
  have hSc : IsClosed S := isClosed_spheres fun i =>
    (hφx _ (hsX (s.equivFin.symm i).2)).contMDiffOn.continuousOn.mono
      fun w hw => hsh1 w (mem_sphere_zero_iff_norm.1 hw)
  set C := connectedComponentIn Sᶜ p with hC
  have hpS : p ∈ Sᶜ := hC₀S hp.1
  have hC₀C : C₀ ⊆ C := hC₀.subset_connectedComponentIn hp.1 hC₀S
  have hCS : C ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCo : IsOpen C := hSc.isOpen_compl.connectedComponentIn
  have hmax : ∀ W : Set M, IsPreconnected W → W ⊆ Sᶜ → (W ∩ C).Nonempty → W ⊆ C := by
    rintro W hW hWS ⟨w, hwW, hwC⟩
    rw [hC, connectedComponentIn_eq hwC]
    exact hW.subset_connectedComponentIn hwW hWS
  -- the dead end of a frontier point of `C`
  have hdead : ∀ x ∈ C ∩ X, ∃ σ : ℝ, σ * σ = 1 ∧ ∃ (θ₀ : Sph) (d : DeadEnd P C), x ∈ d.V ∧
      d.V ⊆ φx x '' shell 3 ε⁻¹ ∧
      (∀ w ∈ d.V \ d.B, ∃ θ t, t ∈ Icc (-(10 * L)) (30 * L) ∧ φx x (polar σ (θ, t)) = w) ∧
      ∀ t ∈ Ioo (30 * L) (300 * L), φx x (polar σ (θ₀, t)) ∈ d.B := by
    rintro x ⟨hxC, hxX⟩
    set φ := φx x
    have hφ := hφx x hxX
    -- the spheres in the neck are graphs
    let near : Finset M := s.filter fun i => ∃ a : Space 3, a ≠ 0 ∧
      |Real.log ‖a‖| ≤ 500 * L ∧ φ a ∈ φx i '' sphere 0 1
    have hgr : ∀ i ∈ near, ∃ w : Sph → ℝ, Continuous w ∧ (∀ θ θ', |w θ - w θ'| ≤ 2) ∧
        (∀ θ, |w θ| ≤ 501 * L) ∧
        ∀ θ t, |t| ≤ 900 * L → (φ (polar 1 (θ, t)) ∈ φx i '' sphere 0 1 ↔ t = w θ) := by
      intro i hi
      obtain ⟨his, a, ha0, ha, z, hz, hza⟩ := Finset.mem_filter.1 hi
      obtain ⟨-, w, hw, hwa, hrange⟩ := hgraph g ε _ _ φ (φx i) hg' hφ (hφx i (hsX his)) a z
        (hshl a ha0 (by linarith)) (hsh1 z (mem_sphere_zero_iff_norm.1 hz)) hza.symm (by linarith)
      rw [mem_sphere_zero_iff_norm.1 hz] at hrange
      refine ⟨w, hw, ?_, ?_, fun θ t ht => ?_⟩
      · intro θ θ'
        linarith [abs_sub_le (w θ) (Real.log ‖a‖) (w θ'), hwa θ, hwa θ',
          abs_sub_comm (w θ') (Real.log ‖a‖)]
      · intro θ
        linarith [abs_sub_abs_le_abs_sub (w θ) (Real.log ‖a‖), hwa θ]
      have hval : ∀ θ, polar 1 (θ, w θ) = Real.exp (w θ) • (θ : Space 3) := fun θ => by
        rw [polar, one_mul]
      rw [← hrange]
      constructor
      · rintro ⟨θ', hθ'⟩
        have hmem : ∀ θ t, |t| ≤ 900 * L → polar 1 (θ, t) ∈ shell 3 ε⁻¹ := fun θ t ht =>
          hshl _ (polar_ne_zero _ _) (by rwa [log_norm_polar, one_mul])
        have hb' : |w θ'| ≤ 900 * L := by
          linarith [hwa θ', abs_sub_abs_le_abs_sub (w θ') (Real.log ‖a‖)]
        have h := hφ.injOn (hmem θ' (w θ') hb') (hmem θ t ht) (by rw [hval]; exact hθ')
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp (polar_injective (by norm_num) h)
        rfl
      · rintro rfl
        exact ⟨θ, by rw [hval]⟩
    choose! w hwc hw2 hwb hwS using hgr
    have hwmem : ∀ i ∈ near, ∀ θ, φ (polar 1 (θ, w i θ)) ∈ S := fun i hi θ =>
      (hSmem _).2 ⟨i, (Finset.mem_filter.1 hi).1, (hwS i hi θ _ (by linarith [hwb i hi θ])).2 rfl⟩
    let θ₀ : Sph := ⟨y x, mem_sphere_zero_iff_norm.2 (hy1 x hxX)⟩
    have hθ₀ : φ (polar 1 (θ₀, 0)) = x := by
      show φ (Real.exp (1 * 0) • y x) = x
      rw [mul_zero, Real.exp_zero, one_smul]
      exact hy2 x hxX
    have hne0 : ∀ i ∈ near, w i θ₀ ≠ 0 := fun i hi h => hCS hxC (by
      have := hwmem i hi θ₀
      rwa [h, hθ₀] at this)
    -- no two spheres on both sides
    have hone : ∀ i ∈ near, ∀ k ∈ near, w i θ₀ < 0 → ¬ 0 < w k θ₀ := by
      intro i hi k hk h1 h2
      have hsub := subset_neck_of_two_sided hφ (hε x hxX) hCc hCS (hwc i hi) (hwc k hk)
        (fun θ => (hwb i hi θ).trans_lt (by linarith))
        (fun θ => (hwb k hk θ).trans_lt (by linarith))
        (hwmem i hi) (hwmem k hk) (θ₀ := θ₀) (t₀ := 0) ⟨h1, h2⟩
        (show φ (polar 1 (θ₀, 0)) ∈ C by rwa [hθ₀])
      exact disjoint_left.1 (hFx x hxX) (hsub (hC₀C hp.1)) hp.2
    obtain ⟨i₀, hi₀s, a₀, ha₀, hla₀, hai₀⟩ := hsee x hxX
    have hi₀ : i₀ ∈ near := Finset.mem_filter.2 ⟨hi₀s, a₀, ha₀, by linarith, hai₀⟩
    -- the free side
    obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ ∀ i ∈ near, σ * w i θ₀ < 0 := by
      rcases lt_or_gt_of_ne (hne0 i₀ hi₀) with h | h
      · exact ⟨1, by norm_num, fun i hi => by
          rw [one_mul]
          exact lt_of_le_of_ne (not_lt.1 (hone i₀ hi₀ i hi h)) (hne0 i hi)⟩
      · exact ⟨-1, by norm_num, fun i hi => by
          have : 0 < w i θ₀ := lt_of_le_of_ne (not_lt.1 fun hi' => hone i hi i₀ hi₀ hi' h)
            (hne0 i hi).symm
          linarith⟩
    have hσ1 : |σ| = 1 := by nlinarith [abs_mul_abs_self σ, abs_nonneg σ]
    have hpol : ∀ θ t, polar σ (θ, t) = polar 1 (θ, σ * t) := fun θ t => by
      rw [polar, polar, one_mul]
    let v : Sph → ℝ := fun θ => near.sup' ⟨i₀, hi₀⟩ fun i => σ * w i θ
    have hv : Continuous v :=
      Continuous.finset_sup'_apply ⟨i₀, hi₀⟩ fun i hi => continuous_const.mul (hwc i hi)
    have habs : ∀ i θ θ', i ∈ near → |σ * w i θ - σ * w i θ'| ≤ 2 := fun i θ θ' hi => by
      rw [← mul_sub, abs_mul, hσ1, one_mul]
      exact hw2 i hi θ θ'
    have hvu : ∀ θ, v θ ≤ 2 := fun θ => Finset.sup'_le _ _ fun i hi => by
      linarith [(abs_le.1 (habs i θ θ₀ hi)).2, hside i hi]
    have hvl : ∀ θ, -(10 * L) ≤ v θ := fun θ => by
      refine le_trans ?_ (Finset.le_sup' (fun i => σ * w i θ) hi₀)
      obtain ⟨θ', hθ'⟩ := exists_polar_eq (σ := 1) (by norm_num) ha₀
      rw [one_mul] at hθ'
      have h0 := (hwS i₀ hi₀ θ' (Real.log ‖a₀‖) (by linarith)).1 (by rw [hθ']; exact hai₀)
      have h1 : -(9 * L) ≤ σ * w i₀ θ' := by
        rw [← h0]
        have : |σ * Real.log ‖a₀‖| ≤ 9 * L := by rw [abs_mul, hσ1, one_mul]; exact hla₀
        linarith [neg_abs_le (σ * Real.log ‖a₀‖)]
      linarith [(abs_le.1 (habs i₀ θ θ' hi₀)).1]
    have hvS : ∀ θ, φ (polar σ (θ, v θ)) ∈ S := fun θ => by
      obtain ⟨i, hi, hiv⟩ := Finset.exists_mem_eq_sup' ⟨i₀, hi₀⟩ fun i => σ * w i θ
      rw [hpol, show v θ = σ * w i θ from hiv, ← mul_assoc, hσ, one_mul]
      exact hwmem i hi θ
    have hband : ∀ θ t, v θ < t → t < 300 * L → φ (polar σ (θ, t)) ∉ S := by
      intro θ t h1 h2 hmem
      obtain ⟨k, hk, hkS⟩ := (hSmem _).1 hmem
      have ht : |σ * t| ≤ 500 * L := by
        rw [abs_mul, hσ1, one_mul, abs_le]
        constructor <;> linarith [hvl θ]
      have hkn : k ∈ near := Finset.mem_filter.2 ⟨hk, _, polar_ne_zero σ (θ, t),
        by rwa [log_norm_polar], hkS⟩
      rw [hpol] at hkS
      have h3 : σ * t = w k θ := (hwS k hkn θ _ (by linarith)).1 hkS
      have h4 : σ * w k θ ≤ v θ := Finset.le_sup' (fun i => σ * w i θ) hkn
      rw [← h3, ← mul_assoc, hσ, one_mul] at h4
      linarith
    have hfree : ∀ θ t, 30 * L < t → t < 300 * L → φ (polar σ (θ, t)) ∉ X := by
      intro θ t h1 h2 hmem
      set x' := φ (polar σ (θ, t))
      obtain ⟨k, hk, a, ha0, ha, hak⟩ := hsee x' hmem
      have hb : |Real.log ‖a‖ - Real.log ‖y x'‖| ≤ 9 * L := by
        rwa [log_norm_eq_zero (hy1 x' hmem), sub_zero]
      have ht : |σ * t| ≤ 300 * L := by
        rw [abs_mul, hσ1, one_mul, abs_le]; constructor <;> linarith
      obtain ⟨c, hc, hck, hcl⟩ := hlift hl hφ (hφx x' hmem)
        (hshl _ (polar_ne_zero σ (θ, t)) (by rw [log_norm_polar]; linarith))
        (hsh1 _ (hy1 x' hmem)) (hshl a ha0 (by linarith)) (hy2 x' hmem).symm
        (by rw [log_norm_polar]; linarith)
      rw [log_norm_polar] at hcl
      have hc19 : |Real.log ‖c‖ - σ * t| ≤ 19 * L := by linarith
      have hkn : k ∈ near := Finset.mem_filter.2 ⟨hk, c, ne_zero_of_mem_shell hc,
        by linarith [abs_sub_abs_le_abs_sub (Real.log ‖c‖) (σ * t)],
        (show φ c = φx x' a from hck).symm ▸ hak⟩
      obtain ⟨θ', hθ'⟩ := exists_polar_eq (σ := 1) (by norm_num) (ne_zero_of_mem_shell hc)
      rw [one_mul] at hθ'
      have h3 := (hwS k hkn θ' (Real.log ‖c‖) (by
        linarith [abs_sub_abs_le_abs_sub (Real.log ‖c‖) (σ * t)])).1
        (by rw [hθ', show φ c = φx x' a from hck]; exact hak)
      have h4 : σ * w k θ' ≤ v θ' := Finset.le_sup' (fun i => σ * w i θ') hkn
      rw [← h3] at h4
      have h5 : |σ * Real.log ‖c‖ - t| ≤ 19 * L := by
        rw [show σ * Real.log ‖c‖ - t = σ * (Real.log ‖c‖ - σ * t) by
          rw [mul_sub, ← mul_assoc, hσ, one_mul], abs_mul, hσ1, one_mul]
        exact hc19
      linarith [(abs_le.1 h5).1, hvu θ']
    have hx0 : φ (polar σ (θ₀, 0)) = x := by rw [hpol, mul_zero]; exact hθ₀
    obtain ⟨d, hd1, hd2, hd3, hd4⟩ := exists_deadEnd hφ (hε x hxX) hL hroom hσ hmax hCS hv hvl
      hvu hvS hband hfree (θ₀ := θ₀) ((Finset.sup'_lt_iff _).2 hside)
      (show φ (polar σ (θ₀, 0)) ∈ C by rwa [hx0])
    exact ⟨σ, hσ, θ₀, d, hx0 ▸ hd1, hd2, hd3, hd4⟩
  choose σ hσ θ₀ d hmem hVsub hrest htop using hdead
  have hfar : ∀ w ∈ C₀ ∩ F, ∀ x hx, w ∉ (d x hx).V := fun w hw x hx h =>
    disjoint_left.1 (hFx x hx.2) (hVsub x hx h) hw.2
  refine mem_iff_mem_of_deadEnds hCo hCc d hmem ?_ (hC₀C hp.1) (hC₀C hq.1) (hfar p hp) (hfar q hq)
  -- no dead end contains the free part of another
  intro x hx z hz hsub
  have hσ1 : |σ z hz| = 1 := by nlinarith [abs_mul_abs_self (σ z hz), abs_nonneg (σ z hz), hσ z hz]
  have hσ1x : |σ x hx| = 1 := by nlinarith [abs_mul_abs_self (σ x hx), abs_nonneg (σ x hx), hσ x hx]
  obtain ⟨θ₁, t₁, ht₁, h₁⟩ := hrest x hx _ (hsub (htop z hz (31 * L) ⟨by linarith, by linarith⟩))
  obtain ⟨θ₂, t₂, ht₂, h₂⟩ := hrest x hx _ (hsub (htop z hz (299 * L) ⟨by linarith, by linarith⟩))
  have hin : ∀ (σ' : ℝ) θ t, |σ'| = 1 → |t| ≤ 900 * L → polar σ' (θ, t) ∈ shell 3 ε⁻¹ :=
    fun σ' θ t h h' => hshl _ (polar_ne_zero _ _) (by rwa [log_norm_polar, abs_mul, h, one_mul])
  have ht : ∀ t ∈ Icc (-(10 * L)) (30 * L), |t| ≤ 30 * L := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], ht.2⟩
  have hdiff :
      |Real.log ‖polar (σ x hx) (θ₂, t₂)‖ - Real.log ‖polar (σ x hx) (θ₁, t₁)‖| ≤ 40 * L := by
    rw [log_norm_polar, log_norm_polar, ← mul_sub, abs_mul, hσ1x, one_mul, abs_le]
    exact ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
  obtain ⟨c, hc, hcz, hcl⟩ := hlift hl (hφx z hz.2) (hφx x hx.2)
    (hin (σ z hz) (θ₀ z hz) (31 * L) hσ1 (by rw [abs_of_pos (by linarith)]; linarith))
    (hin (σ x hx) θ₁ t₁ hσ1x (by linarith [ht t₁ ht₁]))
    (hin (σ x hx) θ₂ t₂ hσ1x (by linarith [ht t₂ ht₂])) h₁.symm
    (by rw [log_norm_polar, abs_mul, hσ1, one_mul, abs_of_pos (show (0:ℝ) < 31 * L by linarith)]
        linarith)
  have hceq : c = polar (σ z hz) (θ₀ z hz, 299 * L) := (hφx z hz.2).injOn hc
    (hin _ _ _ hσ1 (by rw [abs_of_pos (by linarith)]; linarith)) (hcz.trans h₂)
  rw [hceq, log_norm_polar, log_norm_polar, ← mul_sub, abs_mul, hσ1, one_mul,
    abs_of_nonneg (by linarith : (0:ℝ) ≤ 299 * L - 31 * L)] at hcl
  linarith

end Riemannian.Surgery
