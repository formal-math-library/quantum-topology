/-
A closed set without interior is pulled off the rim of a compressing disc of a level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Fillings
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Splitting
import Canon.Lemmas.Manifold3.SeifertIsotopy.CableCore
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ThickDisc

/-!
# Pulling off the rim of a compressing disc

By the loop theorem a loop of a regular level that is null below, in an open set, and not in the
level gives an embedded such loop bounding a disc in a thick disc, a chart of three-space. A
closed set without interior leaves a point of the chart free, and a radial contraction supported
in the chart carries the disc beside that point. Undoing it pulls the closed set off the loop.

## Main results

* `Manifold3.SeifertIsotopy.exists_contraction_into`
* `Manifold3.SeifertIsotopy.exists_thick_disc_below`
* `Manifold3.SeifertIsotopy.exists_loop_isotopy_off`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A compact subset of a finite dimensional space goes into a given neighbourhood of a given
point by a supported isotopy. -/
theorem exists_contraction_into {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} (hD : IsCompact D) {p : E} {V : Set E} (hV : V ∈ 𝓝 p) :
    ∃ G : I × E → E, Continuous G ∧ (∀ t, Bijective fun x => G (t, x)) ∧ (∀ x, G (0, x) = x) ∧
      (∃ K, IsCompact K ∧ ∀ t, ∀ x ∉ K, G (t, x) = x) ∧ ∀ x ∈ D, G (1, x) ∈ V := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨R₀, hR₀⟩ := hD.isBounded.subset_closedBall p
  set R : ℝ := |R₀| + 1
  have hR : 0 < R := by positivity
  set ε : ℝ := min (1 / 2) (r₀ / (2 * R))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  let κ : ℝ → ℝ := fun r => min 1 (max 0 (2 * R - r) / max r R)
  let m : I → ℝ → ℝ := fun t r => 1 - (t : ℝ) * (1 - ε) * κ r
  have hκ : ∀ r, 0 ≤ κ r ∧ κ r ≤ 1 :=
    fun r => ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) (hR.le.trans (le_max_right _ _))),
      min_le_left _ _⟩
  have hm : ∀ t r, ε ≤ m t r := fun t r => by
    have h1 : (t : ℝ) * (1 - ε) * κ r ≤ 1 * (1 - ε) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right t.2.2 (by linarith)) (hκ r).2 (hκ r).1 (by linarith)
    simp only [m]
    linarith
  have hmpos : ∀ t r, 0 < m t r := fun t r => hε.trans_le (hm t r)
  have hmono : ∀ t : I, StrictMonoOn (fun r => r * m t r) (Ici 0) := by
    intro t a ha b hb hab
    simp only [mem_Ici] at ha hb
    have hc : 0 ≤ (t : ℝ) * (1 - ε) ∧ (t : ℝ) * (1 - ε) ≤ 1 - ε :=
      ⟨mul_nonneg t.2.1 (by linarith), mul_le_of_le_one_left (by linarith) t.2.2⟩
    -- `r κ r` is a 1-Lipschitz tent
    have hμ : ∀ r : ℝ, 0 ≤ r → r * κ r = min r (max 0 (2 * R - r)) := fun r hr => by
      rcases le_total r R with h | h
      · rw [show κ r = 1 from min_eq_left (by
          rw [max_eq_right h, le_div_iff₀ hR, one_mul]
          exact le_max_of_le_right (by linarith)), mul_one,
          min_eq_left (le_max_of_le_right (by linarith))]
      · have hr0 : 0 < r := hR.trans_le h
        simp only [κ, max_eq_left h, mul_min_of_nonneg _ _ hr, mul_one]
        rw [mul_div_cancel₀ _ hr0.ne']
    have hL : min b (max 0 (2 * R - b)) - min a (max 0 (2 * R - a)) ≤ b - a := by
      rcases min_cases b (max 0 (2 * R - b)) with h | h <;>
        rcases min_cases a (max 0 (2 * R - a)) with h' | h' <;>
        linarith [le_max_left 0 (2 * R - a), le_max_right 0 (2 * R - a),
          max_le_max (le_refl (0 : ℝ)) (show 2 * R - b ≤ 2 * R - a by linarith)]
    simp only [m, mul_sub, mul_one]
    rw [mul_left_comm a, mul_left_comm b, hμ a ha, hμ b hb]
    rcases le_total (min b (max 0 (2 * R - b))) (min a (max 0 (2 * R - a))) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h hc.1]
    · nlinarith [mul_le_mul_of_nonneg_left hL hc.1,
        mul_lt_mul_of_pos_right (show (t : ℝ) * (1 - ε) < 1 by linarith) (sub_pos.2 hab)]
  have hmc : Continuous fun q : I × E => m q.1 ‖q.2 - p‖ := by
    simp only [m, κ]
    fun_prop (disch := exact fun _ => (hR.trans_le (le_max_right _ _)).ne')
  refine ⟨fun q => p + m q.1 ‖q.2 - p‖ • (q.2 - p),
    continuous_const.add (hmc.smul (continuous_snd.sub continuous_const)), fun t => ⟨?_, ?_⟩,
    fun x => by simp [m], ⟨closedBall p (2 * R), isCompact_closedBall _ _, ?_⟩, fun x hx => ?_⟩
  · intro x y hxy
    have e : m t ‖x - p‖ • (x - p) = m t ‖y - p‖ • (y - p) := add_left_cancel hxy
    have hn := congrArg norm e
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hmpos t _).le,
      Real.norm_of_nonneg (hmpos t _).le] at hn
    have hr : ‖x - p‖ = ‖y - p‖ := (hmono t).injOn (norm_nonneg _) (norm_nonneg _)
      (show ‖x - p‖ * _ = ‖y - p‖ * _ by rw [mul_comm, hn, mul_comm])
    rw [hr] at e
    exact sub_left_inj.1 (smul_right_injective E (hmpos t _).ne' e)
  · intro y
    have hcont : Continuous fun r => r * m t r := by
      simp only [m, κ]
      fun_prop (disch := exact fun _ => (hR.trans_le (le_max_right _ _)).ne')
    have hbig : ‖y - p‖ ≤ (‖y - p‖ / ε) * m t (‖y - p‖ / ε) := by
      calc ‖y - p‖ = ‖y - p‖ / ε * ε := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hm t _) (by positivity)
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc (by positivity : 0 ≤ ‖y - p‖ / ε)
      hcont.continuousOn (show ‖y - p‖ ∈ Icc ((fun r => r * m t r) 0) _ from ⟨by simp, hbig⟩)
    refine ⟨p + (m t r)⁻¹ • (y - p), ?_⟩
    have hnr : ‖(m t r)⁻¹ • (y - p)‖ = r := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hmpos t r).le, ← hre]
      field_simp [(hmpos t r).ne']
    simp [hnr, smul_inv_smul₀ (hmpos t r).ne']
  · intro t x hx
    have hlarge : 2 * R < ‖x - p‖ := by simpa [dist_eq_norm] using hx
    have : κ ‖x - p‖ = 0 := by
      simp [κ, max_eq_left (sub_nonpos.2 hlarge.le)]
    simp [m, this]
  · have hxR : ‖x - p‖ ≤ R := by
      have := hR₀ hx
      rw [mem_closedBall, dist_eq_norm] at this
      exact this.trans (by linarith [le_abs_self R₀])
    have : κ ‖x - p‖ = 1 :=
      min_eq_left (by
        rw [max_eq_right hxR, le_div_iff₀ hR, one_mul]
        exact le_max_of_le_right (by linarith))
    refine hball (mem_ball.2 ?_)
    rw [dist_eq_norm]
    simp only [m, this, Icc.coe_one, one_mul, mul_one, sub_sub_cancel, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖x - p‖ ≤ r₀ / (2 * R) * R := mul_le_mul (min_le_right _ _) hxR (norm_nonneg _)
          (by positivity)
      _ = r₀ / 2 := by field_simp
      _ < r₀ := by linarith

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A disc below a null loop.** A loop of a regular level, null below it in an open set and not
in the level, gives a thickened disc of the open set on or below the level, its rim being such a
loop. -/
theorem exists_thick_disc_below {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {W : Set M}
    (hW : IsOpen W) {s η : ℝ} (hη : 0 < η)
    (hreg : ∀ x ∈ W, h x = s → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (γ : C(Circle, {x | h x = s})) (hγW : ∀ ζ, (γ ζ : M) ∈ W) (hγ : ¬γ.Nullhomotopic)
    (hnull : IsNullIn (W ∩ {x | h x ≤ s}) γ) :
    ∃ (d : ℂ × ℝ → M) (δ : C(Circle, {x | h x = s})), IsOpenEmbedding d ∧
      range d ⊆ W ∩ {x | h x < s + η} ∧ (∀ p, h (d p) = s ↔ ‖p.1‖ = 1) ∧
      (∀ p, h (d p) ≤ s ↔ ‖p.1‖ ≤ 1) ∧ (∀ z : Circle, (δ z : M) = d ((z : ℂ), 0)) ∧
      ¬δ.Nullhomotopic := by
  let W' : Set M := W ∩ {x | h x < s + η}
  have hW' : IsOpen W' := hW.inter (isOpen_lt hh.continuous continuous_const)
  let H : M → ℝ := fun x => s - h x
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := contMDiff_const.sub hh
  have hHd : ∀ x ∈ W', H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun x hx h0 e => by
    refine hreg x hx.1 (by simp only [H] at h0; linarith) ?_
    have hdh := ((hh x).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
    have := ((hasMFDerivAt_const s x).sub hdh).mfderiv.symm.trans e
    exact neg_eq_zero.1 ((zero_sub _).symm.trans this)
  -- the singular disc
  obtain ⟨g, hg⟩ := (Circle.nullhomotopic_iff_exists_extension_closedBall _).1
    (hnull ⟨fun ζ => ⟨γ ζ, hγW ζ, (γ ζ).2.le⟩, by fun_prop⟩ fun _ => rfl)
  let L := Complex.orthonormalBasisOneI.repr
  let F : EuclideanSpace ℝ (Fin 2) → M := fun q =>
    (g ⟨(max 1 ‖q‖)⁻¹ • L.symm q, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
        L.symm.norm_map, inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right _ _⟩ : M)
  have hF : Continuous F := continuous_subtype_val.comp (g.continuous.comp (Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun q => by positivity).smul
      L.symm.continuous) _))
  have hFW : MapsTo F (closedBall 0 1) {x | x ∈ W' ∧ 0 ≤ H x} := fun q _ => by
    have hmem : ∀ x : (W ∩ {x | h x ≤ s} : Set M), (x : M) ∈ W' ∧ 0 ≤ H x := fun x =>
      ⟨⟨x.2.1, lt_of_le_of_lt (show h x.1 ≤ s from x.2.2) (lt_add_of_pos_right s hη)⟩,
        sub_nonneg.2 x.2.2⟩
    exact hmem _
  let γ' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W' ∧ H x = 0}) :=
    ⟨fun q => ⟨γ ⟨L.symm q, mem_sphere_zero_iff_norm.2
      ((L.symm.norm_map _).trans (mem_sphere_zero_iff_norm.1 q.2))⟩,
      ⟨hγW _, ((γ _).2.le.trans_lt (lt_add_of_pos_right s hη) :)⟩, sub_eq_zero.2 (γ _).2.symm⟩,
      by fun_prop⟩
  have hγ' : ∀ q, (γ' q : M) = F q := fun q => by
    have hq : ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
    refine (congrArg Subtype.val (hg ⟨L.symm q, mem_sphere_zero_iff_norm.2
      ((L.symm.norm_map _).trans hq)⟩)).symm.trans (congrArg Subtype.val (congrArg g ?_))
    exact Subtype.ext (by simp [Circle.toClosedBall, hq])
  let ρ : C({x // x ∈ W' ∧ H x = 0}, {x | h x = s}) :=
    ⟨fun x => ⟨x.1, (sub_eq_zero.1 x.2.2).symm⟩, by fun_prop⟩
  have hρ : ¬(ρ.comp γ').Nullhomotopic := fun hn => hγ <| by
    let to' : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨fun z => ⟨L (z : ℂ),
      mem_sphere_zero_iff_norm.2 ((L.norm_map _).trans (Circle.norm_coe z))⟩, by fun_prop⟩
    convert hn.comp_left to' using 1
    exact ContinuousMap.ext fun z => Subtype.ext
      (congrArg (fun u => (γ u : M)) (Subtype.ext (L.symm_apply_apply (z : ℂ)).symm))
  obtain ⟨d, δ, hd, hdW, hd0, hdpos, hδd, hδ, -⟩ :=
    Canon.exists_thickDisc_regularMiddle hW' hH.contMDiffOn hHd hF.continuousOn hFW γ' hγ' ρ hρ
  exact ⟨d, ρ.comp δ, hd, hdW, fun p => (sub_eq_zero.trans eq_comm).symm.trans (hd0 p),
    fun p => sub_nonneg.symm.trans (hdpos p), hδd, hδ⟩

/-- **Off the rim of a compressing disc.** A loop of a regular level, null below it in an open
set and not in the level, gives an embedded such loop off which every closed set without interior
is moved by an isotopy supported in a compact part of the open set below a slightly higher
level. -/
theorem exists_loop_isotopy_off {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {W : Set M}
    (hW : IsOpen W) {s η : ℝ} (hη : 0 < η)
    (hreg : ∀ x ∈ W, h x = s → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (γ : C(Circle, {x | h x = s})) (hγW : ∀ ζ, (γ ζ : M) ∈ W) (hγ : ¬γ.Nullhomotopic)
    (hnull : IsNullIn (W ∩ {x | h x ≤ s}) γ) :
    ∃ δ : C(Circle, {x | h x = s}), Injective δ ∧ (∀ ζ, (δ ζ : M) ∈ W) ∧ ¬δ.Nullhomotopic ∧
      IsNullIn (W ∩ {x | h x ≤ s}) δ ∧
      ∀ A : Set M, IsClosed A → interior A = ∅ →
        ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
          (∃ C, IsCompact C ∧ C ⊆ W ∩ {x | h x < s + η} ∧ EqOn k id Cᶜ) ∧
          Disjoint (k '' A) (range fun ζ => (δ ζ : M)) := by
  obtain ⟨d, δ, hd, hdW, hd0, hdle, hδd, hδ⟩ :=
    exists_thick_disc_below hh hW hη hreg γ hγW hγ hnull
  refine ⟨δ, fun z z' e => ?_, fun ζ => hδd ζ ▸ (hdW (mem_range_self _)).1, hδ, fun τ hτ => ?_,
    fun A hA hAi => ?_⟩
  · have e' : (δ z : M) = δ z' := congrArg Subtype.val e
    rw [hδd, hδd] at e'
    exact Subtype.ext (congrArg Prod.fst (hd.injective e'))
  · refine (Circle.nullhomotopic_iff_exists_extension_closedBall _).2
      ⟨⟨fun z => (⟨d ((z : ℂ), 0), (hdW (mem_range_self _)).1,
        (hdle _).2 (mem_closedBall_zero_iff.1 z.2)⟩ : ↥(W ∩ {x | h x ≤ s})),
        (hd.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩,
        fun ζ => Subtype.ext ?_⟩
    exact ((hτ ζ).trans (hδd ζ)).symm
  · obtain ⟨q, hq⟩ : ∃ q, d q ∉ A := by
      by_contra! hall
      have hsub : range d ⊆ interior A :=
        interior_maximal (range_subset_iff.2 hall) hd.isOpen_range
      rw [hAi] at hsub
      exact hsub (mem_range_self 0)
    obtain ⟨G, hGc, hGb, hG0, ⟨K, hK, hGK⟩, hGV⟩ := exists_contraction_into
      (D := closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ))
      ((isCompact_closedBall _ _).prod isCompact_singleton)
      ((hA.isOpen_compl.preimage hd.continuous).mem_nhds hq)
    obtain ⟨k, hk, hkd, hkK⟩ := exists_isotopicThrough_of_supported hd hGc hGb hG0 hK hGK
    refine ⟨k⁻¹, hk.inv_one, ⟨d '' K, hK.image hd.continuous,
      (image_subset_range _ _).trans hdW, fun y hy => ?_⟩, disjoint_left.2 ?_⟩
    · exact k.symm_apply_eq.2 (hkK y hy).symm
    · rintro _ ⟨x, hx, rfl⟩ ⟨ζ, e⟩
      have hx' : x = k (d ((ζ : ℂ), 0)) := by
        rw [← hδd]
        exact k.symm_apply_eq.1 e.symm
      rw [hkd] at hx'
      exact hGV ((ζ : ℂ), 0) ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le, rfl⟩ (hx' ▸ hx)

end Manifold3.SeifertIsotopy
