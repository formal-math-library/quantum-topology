/-
Lemmas only: the local term of a framing change from the boundary class.
-/
import Canon.Lemmas.Homfly.FramedSkein.WindowTurns
import Canon.Lemmas.SkeinCount.Invariance.Nodal
import Canon.Lemmas.SkeinCount.Invariance.Relation
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Linking

/-!
# The local term at a framing change

Through a framing change the boundary class is multiplied by the power of `a` which the linking
number loses, so the contributions of the nearby curves agree modulo the relations
(`SkeinsOnBranes.FramingChangeData.exists_hasLocalTerm`).
-/

open Set Filter Topology Skein Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- A power of the framing variable raises the exponent of a monomial by itself. -/
theorem single_mul_zpow_framingUnit {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (n w j k : ℤ) :
    HahnSeries.single n (w • framing M j) * ((framingUnit M ^ k : (Scalars M)ˣ) : Scalars M) =
      (HahnSeries.single n (w • framing M (j + k)) : Scalars M) := by
  have ha : (framingUnit M : Scalars M) = framingVar M := rfl
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ← mul_assoc, ih, ha, single_mul_framingVar, add_assoc]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ← mul_assoc, ih, Units.mul_inv_eq_iff_eq_mul, ha,
      single_mul_framingVar, show j + (-(i : ℤ) - 1) + 1 = j + -(i : ℤ) by ring]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace FramingChangeData

variable (d : FramingChangeData S γ t₀ c)

/-- **The local term at a framing change.**  When the classes of the nearby framed boundaries are
one class, times `a^e` where `g < 0`, the framing change has a local term. -/
theorem exists_hasLocalTerm (hdim : finrank ℝ E = 6) (hγ : Continuous γ)
    (hclass : ∃ L₀, ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀,
      (S.curve (d.curveAt t)).IsEmbedded →
      (S.curve (d.curveAt t)).IsTransverse B (S.time (γ t)) →
      ∀ L, (S.curve (d.curveAt t)).HasLink B (S.time (γ t)) L →
        Homfly.FramedSkein.ofClass B.orientation (framingVar M) (genusVar M) (unknotValue M) L =
          ((framingUnit M ^ (if d.param t < 0 then d.idx else 0) : (Scalars M)ˣ) : Scalars M) •
            Homfly.FramedSkein.ofClass B.orientation (framingVar M) (genusVar M) (unknotValue M)
              L₀) :
    ∃ P, S.HasLocalTerm γ (Icc 0 1 \ {t₀}) t₀ (insert c (S.nodalOver (γ t₀) c)) P := by
  obtain ⟨K, hK⟩ := d.exists_eventually_chainNumber hdim hγ
  obtain ⟨L₀, hL₀⟩ := hclass
  refine ⟨Finsupp.single L₀
    (HahnSeries.single (-(S.curve c).smoothedEuler) (d.weight • framing M K)), ?_⟩
  rw [S.nodalOver_eq_empty_of_isTransverseOff (singleton_subset_iff.2 d.point_mem_boundary)
    d.isEmbedded d.isTransverseOff, insert_empty_eq]
  have hle : 𝓝[Icc 0 1 \ {t₀}] t₀ ≤ 𝓝[d.times \ {t₀}] t₀ := nhdsWithin_le_iff.2 <| inter_mem
    (nhdsWithin_mono t₀ sdiff_subset d.times_mem)
    (mem_of_superset self_mem_nhdsWithin fun _ h => h.2)
  refine S.hasLocalTerm_of_single d.isOpen_near d.mem_near d.times_mem (fun V hV => ?_)
    (fun t ht => ⟨_, d.inter_moduli t ht, d.weight_eq t ht⟩) ?_
  · filter_upwards [d.tendsto_curveAt hV, self_mem_nhdsWithin] with t ht htT
    rw [d.inter_moduli t htT]
    exact singleton_subset_iff.2 ht
  · filter_upwards [hK.filter_mono hle, hL₀.filter_mono hle, hle self_mem_nhdsWithin] with
      t htK htL htT x hx he htr L hL
    obtain rfl : x = d.curveAt t :=
      singleton_eq_singleton_iff.1 (hx.symm.trans (d.inter_moduli t htT.1))
    have h := Homfly.FramedSkein.single_sub_mem_span (htL he htr L hL)
      (HahnSeries.single (-(S.curve c).smoothedEuler)
        (d.weight • framing M
          ((S.curve (d.curveAt t)).chainNumber B (S.time (γ t)))) : Scalars M)
    rw [single_mul_zpow_framingUnit, htK htr, sub_add_cancel] at h
    rw [htK htr]
    exact h

end FramingChangeData

end SkeinsOnBranes

end
