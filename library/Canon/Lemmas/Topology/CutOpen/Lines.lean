/-
Graphs cut open at their vertices.
-/
import Canon.Lemmas.Topology.CutOpen.Graph
import Canon.Lemmas.Topology.OneManifold.Boundary
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Graphs cut open at their vertices

A graph in a surface that is cut open at its vertices is a one-dimensional manifold with boundary,
and the boundary is what lies over the vertices.

## Main results

* `Topology.isCutOpen_spokes`: finitely many rays cut open at the origin.
* `Topology.IsGraphIn.isOneManifold`: the graph cut open.
-/

open Set Filter TopologicalSpace
open scoped NNReal

namespace Topology

/-- The sides at the origin of finitely many rays. -/
theorem isCutOpen_spokes {F : Set Circle} (hF : F.Finite) :
    IsCutOpen {z : ℂ | ∃ ζ ∈ F, ∃ r : ℝ, 0 < r ∧ z = r * ζ}
      fun q : F × Ici (0 : ℝ) => ((q.2 : ℝ) * (q.1 : Circle) : ℂ) := by
  have : Finite F := hF
  have hc : Continuous fun q : F × Ici (0 : ℝ) => ((q.2 : ℝ) * (q.1 : Circle) : ℂ) := by fun_prop
  have hpos (q : F × Ici (0 : ℝ)) : ((q.2 : ℝ) * (q.1 : Circle) : ℂ) ∈
      {z : ℂ | ∃ ζ ∈ F, ∃ r : ℝ, 0 < r ∧ z = r * ζ} ↔ 0 < (q.2 : ℝ) := by
    constructor
    · rintro ⟨ζ, -, r, hr, e⟩
      exact (eq_and_eq_of_mul_circle_eq hr q.2.2 e.symm).1 ▸ hr
    · exact fun h => ⟨q.1, q.1.2, q.2, h, rfl⟩
  have hpre : (fun q : F × Ici (0 : ℝ) => ((q.2 : ℝ) * (q.1 : Circle) : ℂ)) ⁻¹'
      {z : ℂ | ∃ ζ ∈ F, ∃ r : ℝ, 0 < r ∧ z = r * ζ} = {q | 0 < (q.2 : ℝ)} := Set.ext hpos
  have hn (q : F × Ici (0 : ℝ)) : ‖((q.2 : ℝ) * (q.1 : Circle) : ℂ)‖ = q.2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg q.2.2]
  refine ⟨?_, fun z => ?_, ⟨fun _ h => h, fun q hq q' hq' e => ?_, ?_⟩, ?_, fun q N hN => ?_⟩
  · refine isProperMap_of_comp_of_t2 hc continuous_norm ?_
    rw [show norm ∘ _ = Subtype.val ∘ Prod.snd from funext hn]
    exact isClosed_Ici.isClosedEmbedding_subtypeVal.isProperMap.comp isProperMap_snd_of_compactSpace
  · refine ((finite_univ (α := F)).prod (finite_singleton ‖z‖ |>.preimage
      (Subtype.val_injective (p := (· ∈ Ici (0 : ℝ)))).injOn)).subset fun q hq => ⟨trivial, ?_⟩
    exact (hn q).symm.trans (congrArg norm hq)
  · have h := eq_and_eq_of_mul_circle_eq ((hpos q).1 hq) q'.2.2 e
    exact Prod.ext (Subtype.ext h.2) (Subtype.ext h.1)
  · rintro z ⟨ζ, hζ, r, hr, rfl⟩
    exact ⟨(⟨ζ, hζ⟩, ⟨r, hr.le⟩), ⟨ζ, hζ, r, hr, rfl⟩, rfl⟩
  · rw [hpre]
    refine fun p => mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    have hq : 0 < (p.2 : ℝ) + ε / 2 := add_pos_of_nonneg_of_pos p.2.2 (half_pos hε)
    refine ⟨(p.1, ⟨_, hq.le⟩), hεN ?_, hq⟩
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Subtype.dist_eq, dist_self_add_left,
      Real.norm_of_nonneg (half_pos hε).le]
    exact max_lt hε (half_lt_self hε)
  · obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨{q.1} ×ˢ Metric.ball q.2 ε, prod_mem_nhds (by simp) (Metric.ball_mem_nhds _ hε), ?_, ?_⟩
    · rintro p ⟨hp₁, hp₂⟩
      refine hεN ?_
      rw [Metric.mem_ball, Prod.dist_eq, hp₁, dist_self]
      exact max_lt hε hp₂
    · have h : {q.1} ×ˢ Metric.ball q.2 ε ∩ {q : F × Ici (0 : ℝ) | 0 < (q.2 : ℝ)} =
          {q.1} ×ˢ (Metric.ball q.2 ε ∩ {r | 0 < (r : ℝ)}) := by
        ext
        simp [and_assoc]
      rw [hpre, h]
      refine isPreconnected_singleton.prod (IsInducing.subtypeVal.isPreconnected_image.1 ?_)
      convert! ((convex_ball (q.2 : ℝ) ε).inter (convex_Ioi 0)).isPreconnected using 1
      ext r
      exact ⟨fun ⟨v, hv, h⟩ => h ▸ hv, fun h => ⟨⟨r, show 0 ≤ r from le_of_lt h.2⟩, h, rfl⟩⟩

/-- **A graph cut open at its vertices is a manifold with boundary**, the boundary being what lies
over the vertices. -/
theorem IsGraphIn.isOneManifold {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] [T3Space P]
    {Γ V : Set X} {π : P → X} (h : IsGraphIn Γ V) (hπ : IsCutOpen (Γ \ V) π) :
    IsOneManifold (π ⁻¹' V) := by
  have hΓ (p) : π p ∈ Γ := closure_minimal (fun p hp => hp.1)
    (h.isClosed.preimage hπ.isProperMap.continuous) (hπ.dense p)
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨F, ψ, hF, hψ, hψp, hψF, -, hV, hV0⟩ := h.exists_chart (π p)
    obtain ⟨ζ, ζ', hζ, rfl⟩ := ncard_eq_two.1 (hV (hΓ p) hp)
    have hR (z) : ψ z ∈ Γ \ V ↔ z ∈ range (bentLine ζ ζ') := by
      rcases eq_or_ne z 0 with rfl | hz
      · exact iff_of_true (hψp ▸ ⟨hΓ p, hp⟩) ⟨0, by simp [bentLine]⟩
      · obtain ⟨ξ, r, hr, rfl⟩ := exists_ray hz
        rw [mul_mem_range_bentLine hr, ← hψF ξ r hr]
        exact and_iff_left (hV0 _ hz)
    obtain ⟨f, hf, hfr, hfπ⟩ :=
      (isClosedEmbedding_bentLine hζ).isCutOpen.exists_isOpenEmbedding hπ hψ hR
    exact ⟨f, hf, hfr.ge ⟨0, hψp⟩, fun t ht =>
      ((hR _).2 ⟨t, rfl⟩).2 ((congrFun hfπ t).symm ▸ ht : (ψ ∘ bentLine ζ ζ') t ∈ V)⟩
  · obtain ⟨F, ψ, hF, hψ, hψp, hψF, -, -, hV0⟩ := h.exists_chart (π p)
    have hR (z) : ψ z ∈ Γ \ V ↔ z ∈ {z : ℂ | ∃ ζ ∈ F, ∃ r : ℝ, 0 < r ∧ z = r * ζ} := by
      rcases eq_or_ne z 0 with rfl | hz
      · refine iff_of_false (fun h => h.2 (hψp ▸ hp)) ?_
        rintro ⟨ζ, -, r, hr, e⟩
        exact hr.ne' (by simpa using e)
      · obtain ⟨ξ, r, hr, rfl⟩ := exists_ray hz
        refine (and_iff_left (hV0 _ hz)).trans ((hψF ξ r hr).trans
          ⟨fun h => ⟨ξ, h, r, hr, rfl⟩, ?_⟩)
        rintro ⟨ζ, hζ, r', hr', e⟩
        exact (eq_and_eq_of_mul_circle_eq hr hr'.le e).2 ▸ hζ
    obtain ⟨f, hf, hfr, hfπ⟩ := (isCutOpen_spokes hF).exists_isOpenEmbedding hπ hψ hR
    have hfπ' (q) : π (f q) = ψ ((q.2 : ℝ) * (q.1 : Circle)) := congrFun hfπ q
    obtain ⟨⟨ζ, r⟩, rfl⟩ := hfr.ge ⟨0, hψp⟩
    obtain rfl : r = ⟨0, mem_Ici.2 le_rfl⟩ := by
      have h1 := hψ.injective ((hfπ' (ζ, r)).symm.trans hψp.symm)
      exact Subtype.ext (by simpa using h1)
    have : Finite F := hF
    let ι : ℝ≥0 ≃ₜ Ici (0 : ℝ) :=
      { toFun := fun t => ⟨t, mem_Ici.2 t.coe_nonneg⟩
        invFun := fun t => ⟨t, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hζ : IsOpenEmbedding (Prod.mk ζ : Ici (0 : ℝ) → F × Ici (0 : ℝ)) :=
      .of_continuous_injective_isOpenMap (by fun_prop) (Prod.mk_right_injective ζ) fun U hU => by
        rw [← singleton_prod]
        exact (isOpen_discrete _).prod hU
    refine ⟨_, hf.comp (hζ.comp ι.isOpenEmbedding), rfl, fun t ht h => hV0 ((t : ℝ) * (ζ : Circle))
      (by simp [ht.ne']) ?_⟩
    exact (hfπ' (ζ, ι t)) ▸ h

end Topology
