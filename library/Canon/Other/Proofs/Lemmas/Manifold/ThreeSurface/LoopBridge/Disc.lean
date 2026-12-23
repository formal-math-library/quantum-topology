import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Setting
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discs carried down to level zero

A disc in the polyhedral side whose rim lies on the graph over the collar, together with the flow
lines below its rim down to level zero, is a disc meeting that level exactly in its rim.

## Main results

* `exists_homeomorph_disc_plBall`: the round disc and the square;
* `IsPolyhedralSide.exists_disc_to_level`: the disc carried down.
-/

open Set Geometry Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

/-- A homeomorphism of the plane carries the round disc onto the square and circle onto rim. -/
theorem exists_homeomorph_disc_plBall : ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ),
    e '' closedBall 0 1 = plBall 2 ∧ e '' sphere 0 1 = plSphere 1 := by
  set L := EuclideanSpace.equiv (Fin 2) ℝ
  set s := L '' closedBall 0 1
  have hint : interior s = L '' ball 0 1 := by
    rw [show s = L.toHomeomorph '' closedBall 0 1 from rfl, ← L.toHomeomorph.image_interior,
      interior_closedBall _ one_ne_zero]
    rfl
  have hfr : frontier s = L '' sphere 0 1 := by
    rw [show s = L.toHomeomorph '' closedBall 0 1 from rfl, ← L.toHomeomorph.image_frontier,
      frontier_closedBall _ one_ne_zero]
    rfl
  have hsc : IsCompact s := (isCompact_closedBall _ _).image L.continuous
  have hconv : Convex ℝ s :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).linear_image L.toLinearMap
  obtain ⟨e, -, hcl, hfe⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    (by rw [hint]; exact (nonempty_ball.2 one_pos).image _) hsc.isBounded
  rw [hsc.isClosed.closure_eq] at hcl
  rw [hfr] at hfe
  refine ⟨L.toHomeomorph.trans e, ?_, ?_⟩
  · rw [plBall_eq_closedBall, ← hcl, image_image]; rfl
  · rw [show plSphere 1 = sphere (0 : Fin 2 → ℝ) 1 from ?_, ← hfe, image_image]
    · rfl
    ext x
    rw [mem_sphere_zero_iff_norm, plSphere, mem_ofPred_eq, plBall_eq_closedBall,
      mem_closedBall_zero_iff]
    refine ⟨fun ⟨h, i, hi⟩ ↦ le_antisymm h (hi ▸ ?_), fun h ↦ ⟨h.le, ?_⟩⟩
    · simpa using norm_le_pi_norm x i
    · by_contra! hne
      refine absurd h (ne_of_lt ((pi_norm_lt_iff one_pos).2 fun i ↦ ?_))
      exact lt_of_le_of_ne (by simpa using (norm_le_pi_norm x i).trans h.le) (hne i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : SimplicialComplex ℝ E} {h : E → M} {P : E → ℝ} {c : ℝ}
  {H : M → ℝ} {Φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {Ω : Set M}
  {π : M → E}

namespace IsPolyhedralSide

/-- The point over a point of the graph at a lower height: its place in the collar. -/
theorem flow_down (hS : IsPolyhedralSide K h P c H Φ X δ Ω π) {q : E} (hq : q ∈ K.space)
    (hqc : vertexMap K P q = c) (hqΩ : h q ∈ Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Φ (-(t * H (h q))) (h q) ∈ Ω ∧ H (Φ (-(t * H (h q))) (h q)) = (1 - t) * H (h q) ∧
      π (Φ (-(t * H (h q))) (h q)) = q ∧ (0 < t → Φ (-(t * H (h q))) (h q) ∉ h '' K.space) := by
  have hpos := hS.height_pos q hq
  have hlt := abs_lt.1 (hS.collar.abs_lt _ hqΩ)
  have hv : |H (h q) + -(t * H (h q))| < δ := by
    rw [abs_lt]; constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨hy, hHy⟩ := hS.collar.move _ hqΩ _ hv
  set y := Φ (-(t * H (h q))) (h q)
  have hπ : π y = q := by
    rw [← hS.lift_projection y hy, hS.collar.projection_flow hqΩ hv, hS.lift_projection _ hqΩ,
      hS.lift_level q hq hqc hqΩ]
  refine ⟨hy, by rw [hHy]; ring, hπ, fun ht0 hi ↦ ?_⟩
  have := (hS.mem_image_iff y hy).1 hi
  rw [hπ, hHy] at this
  nlinarith

/-- A point of the collar off the side at non-negative height lies a fraction of the way down
from the graph. -/
theorem exists_flow_down (hS : IsPolyhedralSide K h P c H Φ X δ Ω π) {y : M} (hy : y ∈ Ω)
    (hout : y ∉ h '' K.space) (h0 : 0 ≤ H y) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, Φ (-(τ * H (h (π y)))) (h (π y)) = y := by
  have hlt : H y < H (h (π y)) := lt_of_not_ge fun hle ↦ hout ((hS.mem_image_iff y hy).2 hle)
  have hpos := hS.height_pos _ (hS.lift_mem y hy).1
  refine ⟨1 - H y / H (h (π y)),
    ⟨sub_pos.2 ((div_lt_one hpos).2 hlt), sub_le_self _ (div_nonneg h0 hpos.le)⟩, ?_⟩
  calc Φ (-((1 - H y / H (h (π y))) * H (h (π y)))) (h (π y))
      = Φ (H y) (collarProjection H Φ (h (π y))) := by
        rw [collarProjection, ← hS.collar.add]
        congr 1
        field_simp
        ring
    _ = y := by rw [hS.projection_lift y hy, hS.collar.flow_projection]

/-- A disc of the side with rim on the graph extends by the flow lines below the rim to a disc
which meets level zero in its rim. -/
theorem exists_disc_to_level [T2Space M] (hS : IsPolyhedralSide K h P c H Φ X δ Ω π)
    {j : (Fin 2 → ℝ) → E} (hjc : ContinuousOn j (plBall 2)) (hinj : InjOn j (plBall 2))
    (hjK : MapsTo j (plBall 2) K.space)
    (hrim : ∀ q ∈ plSphere 1, vertexMap K P (j q) = c ∧ h (j q) ∈ Ω)
    (hlev : ∀ q ∈ plBall 2, vertexMap K P (j q) = c → q ∈ plSphere 1)
    {e : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ)} (he : e '' closedBall 0 1 = plBall 2)
    (hes : e '' sphere 0 1 = plSphere 1) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → M, ContinuousOn φ (closedBall 0 1) ∧
      InjOn φ (closedBall 0 1) ∧
      φ '' closedBall 0 1 = h '' (j '' plBall 2) ∪
        {y | y ∈ Ω ∧ y ∉ h '' K.space ∧ 0 ≤ H y ∧ π y ∈ j '' plBall 2} ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, H (φ p) = 0 ↔ ‖p‖ = 1) ∧
      ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, φ p = collarProjection H Φ (h (j (e p))) := by
  classical
  have hsphere : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = 1 →
      e p ∈ plSphere 1 ∧ e p ∈ plBall 2 := fun p hp ↦ by
    have h1 : e p ∈ plSphere 1 := hes ▸ mem_image_of_mem e (mem_sphere_zero_iff_norm.2 hp)
    exact ⟨h1, plSphere_subset_plBall 1 h1⟩
  have hball : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 1 → e p ∈ plBall 2 := fun p hp ↦
    he ▸ mem_image_of_mem e (mem_closedBall_zero_iff.2 hp)
  have hfull : ∀ q ∈ plBall 2, h (j q) ∈ h '' K.space := fun q hq ↦ ⟨j q, hjK hq, rfl⟩
  -- the inner part, the outer part
  let fin : EuclideanSpace ℝ (Fin 2) → M := fun p ↦ h (j (e ((2 : ℝ) • p)))
  let fout : EuclideanSpace ℝ (Fin 2) → M := fun p ↦
    Φ (-((2 * ‖p‖ - 1) * H (h (j (e (‖p‖⁻¹ • p)))))) (h (j (e (‖p‖⁻¹ • p))))
  let φ : EuclideanSpace ℝ (Fin 2) → M := fun p ↦ if ‖p‖ ≤ 1 / 2 then fin p else fout p
  have hdata : ∀ p : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖p‖ → ‖p‖ ≤ 1 →
      j (e (‖p‖⁻¹ • p)) ∈ K.space ∧ vertexMap K P (j (e (‖p‖⁻¹ • p))) = c ∧
        h (j (e (‖p‖⁻¹ • p))) ∈ Ω ∧ (2 * ‖p‖ - 1) ∈ Icc (0 : ℝ) 1 := fun p h1 h2 ↦ by
    have hn : ‖‖p‖⁻¹ • p‖ = 1 := norm_smul_inv_norm (by rintro rfl; norm_num at h1)
    obtain ⟨hs, hb⟩ := hsphere _ hn
    exact ⟨hjK hb, (hrim _ hs).1, (hrim _ hs).2, by linarith, by linarith⟩
  refine ⟨φ, ?_, ?_, ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · -- continuity
    have h1 : ContinuousOn fin (closedBall 0 (1 / 2)) := by
      refine hS.complex.continuousOn.comp (hjc.comp (f := fun p ↦ e ((2 : ℝ) • p))
        (Continuous.continuousOn (by fun_prop)) fun p hp ↦ hball _ ?_) fun p hp ↦ hjK (hball _ ?_)
      all_goals
        rw [mem_closedBall_zero_iff] at hp
        rw [norm_smul, Real.norm_two]; linarith
    set A := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {p | 1 / 2 ≤ ‖p‖}
    have h2 : ContinuousOn fout A := by
      have hdir : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖⁻¹ • p) A :=
        (continuous_norm.continuousOn.inv₀ fun p hp ↦ by
          have : (1 : ℝ) / 2 ≤ ‖p‖ := hp.2
          linarith).smul continuousOn_id
      have hA : ∀ p ∈ A, 1 / 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 1 := fun p hp ↦
        ⟨hp.2, mem_closedBall_zero_iff.1 hp.1⟩
      have hq : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ h (j (e (‖p‖⁻¹ • p)))) A := by
        refine hS.complex.continuousOn.comp (hjc.comp (f := fun p ↦ e (‖p‖⁻¹ • p))
          (e.continuous.comp_continuousOn hdir) fun p hp ↦ (hsphere _ ?_).2)
          fun p hp ↦ (hdata p (hA p hp).1 (hA p hp).2).1
        refine norm_smul_inv_norm fun h0 ↦ ?_
        have := (hA p hp).1
        rw [h0, norm_zero] at this
        norm_num at this
      have hH : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ H (h (j (e (‖p‖⁻¹ • p))))) A :=
        hS.collar.smooth.continuousOn.comp hq fun p hp ↦ (hdata p (hA p hp).1 (hA p hp).2).2.2.1
      have hlin : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ 2 * ‖p‖ - 1) A :=
        ((continuous_const.mul continuous_norm).sub continuous_const).continuousOn
      exact hS.collar.continuous_flow.comp_continuousOn ((hlin.mul hH).neg.prodMk hq)
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro p ⟨-, hp⟩
      have hp' : ‖p‖ = 1 / 2 := frontier_le_subset_eq continuous_norm continuous_const hp
      simp only [fin, fout, hp']
      norm_num [hS.collar.zero]
    · refine h1.mono fun p hp ↦ mem_closedBall_zero_iff.2 ?_
      exact closure_minimal (s := {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ ≤ 1 / 2})
        (t := {z | ‖z‖ ≤ 1 / 2}) subset_rfl (isClosed_le continuous_norm continuous_const) hp.2
    · refine h2.mono fun p hp ↦ ⟨hp.1, ?_⟩
      exact closure_minimal (t := {z | 1 / 2 ≤ ‖z‖}) (fun z hz ↦ le_of_lt (not_le.1 hz))
        (isClosed_le continuous_const continuous_norm) hp.2
  · -- injectivity
    intro p hp p' hp' hpp
    rw [mem_closedBall_zero_iff] at hp hp'
    have hinner : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, ‖a‖ ≤ 1 / 2 → ‖b‖ ≤ 1 → ¬ ‖b‖ ≤ 1 / 2 →
        fin a ≠ fout b := fun {a b} ha hb hb2 heq ↦ by
      obtain ⟨hq, hqc, hqΩ, ht⟩ := hdata b (not_le.1 hb2).le hb
      refine (hS.flow_down hq hqc hqΩ ht).2.2.2 (by linarith [not_le.1 hb2]) ?_
      have := hfull _ (hball ((2 : ℝ) • a) (by rw [norm_smul, Real.norm_two]; linarith))
      rw [show h (j (e ((2 : ℝ) • a))) = fout b from heq] at this
      exact this
    simp only [φ] at hpp
    split_ifs at hpp with h1 h2 h2
    · have hb : ∀ a : EuclideanSpace ℝ (Fin 2), ‖a‖ ≤ 1 / 2 → e ((2 : ℝ) • a) ∈ plBall 2 :=
        fun a ha ↦ hball _ (by rw [norm_smul, Real.norm_two]; linarith)
      have := e.injective (hinj (hb p h1) (hb p' h2)
        (hS.complex.injOn (hjK (hb p h1)) (hjK (hb p' h2)) hpp))
      exact smul_right_injective _ (two_ne_zero' ℝ) this
    · exact absurd hpp (hinner h1 hp' h2)
    · exact absurd hpp.symm (hinner h2 hp h1)
    · obtain ⟨hq, hqc, hqΩ, ht⟩ := hdata p (not_le.1 h1).le hp
      obtain ⟨hq', hqc', hqΩ', ht'⟩ := hdata p' (not_le.1 h2).le hp'
      obtain ⟨-, hH, hπ, -⟩ := hS.flow_down hq hqc hqΩ ht
      obtain ⟨-, hH', hπ', -⟩ := hS.flow_down hq' hqc' hqΩ' ht'
      have hjq : j (e (‖p‖⁻¹ • p)) = j (e (‖p'‖⁻¹ • p')) :=
        hπ.symm.trans ((congrArg π hpp).trans hπ')
      have hnp : p ≠ 0 := by rintro rfl; norm_num at h1
      have hnp' : p' ≠ 0 := by rintro rfl; norm_num at h2
      have hdir := e.injective (hinj (hsphere _ (norm_smul_inv_norm hnp)).2
        (hsphere _ (norm_smul_inv_norm hnp')).2 hjq)
      have hn : ‖p‖ = ‖p'‖ := by
        have := hH.symm.trans ((congrArg H hpp).trans hH')
        rw [← hjq] at this
        have := mul_right_cancel₀ (hS.height_pos _ hq).ne' this
        linarith
      rw [hn] at hdir
      exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hnp')) hdir
  · -- the image
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_closedBall_zero_iff] at hp
      simp only [φ]
      split_ifs with h1
      · exact Or.inl ⟨_, mem_image_of_mem j (hball _ (by rw [norm_smul, Real.norm_two]; linarith)),
          rfl⟩
      · obtain ⟨hq, hqc, hqΩ, ht⟩ := hdata p (not_le.1 h1).le hp
        obtain ⟨hy, hH, hπ, hout⟩ := hS.flow_down hq hqc hqΩ ht
        refine Or.inr ⟨hy, hout (by linarith [not_le.1 h1]), ?_, ?_⟩
        · rw [hH]; exact mul_nonneg (by linarith [ht.2]) (hS.height_pos _ hq).le
        · rw [hπ]
          exact mem_image_of_mem j
            (hsphere _ (norm_smul_inv_norm (by rintro rfl; norm_num at h1))).2
    · rintro (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨hy, hout, h0, q, hq, hqy⟩)
      · obtain ⟨a, ha, rfl⟩ := he.symm ▸ hq
        rw [mem_closedBall_zero_iff] at ha
        refine ⟨(1 / 2 : ℝ) • a, mem_closedBall_zero_iff.2 ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
        simp only [φ, fin]
        rw [if_pos (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith), smul_smul]
        norm_num
      · obtain ⟨τ, ⟨hτ0, hτ1⟩, hτy⟩ := hS.exists_flow_down hy hout h0
        rw [← hqy] at hτy
        obtain ⟨a, ha, rfl⟩ := hes.symm ▸ hlev q hq (hqy ▸ (hS.lift_mem y hy).2.1)
        rw [mem_sphere_zero_iff_norm] at ha
        refine ⟨((1 + τ) / 2) • a, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, ha, Real.norm_of_nonneg (by linarith)]
          linarith
        simp only [φ, fout]
        rw [norm_smul, ha, Real.norm_of_nonneg (by linarith), mul_one, if_neg (by linarith),
          smul_smul, inv_mul_cancel₀ (by linarith), one_smul,
          show 2 * ((1 + τ) / 2) - 1 = τ by ring, hτy]
  · -- level zero is the rim
    rw [mem_closedBall_zero_iff] at hp
    simp only [φ]
    split_ifs with h1
    · refine iff_of_false (hS.height_pos _ (hjK (hball _ ?_))).ne' (by linarith)
      rw [norm_smul, Real.norm_two]; linarith
    · obtain ⟨hq, hqc, hqΩ, ht⟩ := hdata p (not_le.1 h1).le hp
      rw [(hS.flow_down hq hqc hqΩ ht).2.1, mul_eq_zero, or_iff_left (hS.height_pos _ hq).ne']
      constructor <;> intro <;> linarith
  · rw [mem_sphere_zero_iff_norm] at hp
    simp only [φ, fout, collarProjection]
    rw [if_neg (by linarith), hp, inv_one, one_smul]
    norm_num

end IsPolyhedralSide

end Canon
