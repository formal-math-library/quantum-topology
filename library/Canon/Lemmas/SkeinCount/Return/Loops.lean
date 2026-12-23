/-
The classes of loops of the solid torus off the curve in which the chain comes back.
-/
import Canon.Lemmas.SingularHomology.LoopHomotopy
import Canon.Lemmas.SkeinCount.Bands.SolidTorus
import Canon.Lemmas.SkeinCount.Return.OffReturn

/-!
# Nearby loops have one class

Loops of the Lagrangians which are close to a given one, read in the cover of the solid torus, stay
off the curve in which the chain comes back and have the class of the given loop.

## Main results

* `SkeinsOnBranes.BraneFamily.exists_loopClass_eq`.
-/

open AlgebraicTopology Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))

/-- The point of the Lagrangian at the time `s` under `x`, with its time. -/
def trackPoint (q : ℝ × (ℝ × ℂ)) : X × ℝ :=
  (B.map q.1 (Skein.SolidTorus.cover q.2), q.1)

theorem continuous_trackPoint : Continuous B.trackPoint :=
  (B.contMDiff_map.continuous.comp (continuous_fst.prodMk
    (Skein.SolidTorus.contMDiff_cover.continuous.comp continuous_snd))).prodMk continuous_fst

theorem trackPoint_add {s : ℝ} {x z : ℝ × ℂ} (hz : z ∈ Skein.SolidTorus.deck) :
    B.trackPoint (s, x + z) = B.trackPoint (s, x) := by
  have := (Skein.SolidTorus.isLatticeCover_cover.2.2.2 (x + z) x).2 (by simpa using hz)
  simp only [trackPoint, this]

/-- Homotopic loops have one class. -/
theorem loopClass_eq_of_homotopy {Y : Type} [TopologicalSpace Y] {g : unitInterval × ℝ → Y}
    (hg : Continuous g) (hper : ∀ r, Periodic (fun θ => g (r, θ)) 1) {c₀ c₁ : C(Circle, Y)}
    (h0 : ∀ θ, c₀ (Circle.exp (2 * Real.pi * θ)) = g (0, θ))
    (h1 : ∀ θ, c₁ (Circle.exp (2 * Real.pi * θ)) = g (1, θ)) : loopClass c₀ = loopClass c₁ := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  unfold loopClass
  rw [symm_loopChain, symm_loopChain]
  have key : ∀ x : stdSimplex ℝ (Fin 2), (stdSimplexHomeomorphUnitInterval x : ℝ) =
      (x : Fin 2 → ℝ) 1 := fun x => rfl
  refine FurtherTheory.ChargeChern.cycleClass_eq_of_homotopy
    (g := fun p => g (p.1, (2 * Real.pi)⁻¹ * p.2))
    (hg.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))) (fun r t => ?_)
    (fun x => ?_) fun x => ?_
  · show g (r, (2 * Real.pi)⁻¹ * (t + 2 * Real.pi)) = _
    rw [mul_add, inv_mul_cancel₀ hpi]
    exact hper r _
  · show c₀ (Circle.exp (2 * Real.pi * (stdSimplexHomeomorphUnitInterval x : ℝ))) = _
    rw [h0, key, inv_mul_cancel_left₀ hpi]
  · show c₁ (Circle.exp (2 * Real.pi * (stdSimplexHomeomorphUnitInterval x : ℝ))) = _
    rw [h1, key, inv_mul_cancel_left₀ hpi]

/-- **Nearby loops** stay off the curve in which the chain comes back and have one class. -/
theorem exists_loopClass_eq [T2Space X] {s₀ : ℝ} {a₀ : ℝ → ℝ × ℂ} (ha₀ : Continuous a₀)
    (hper : ∀ θ, a₀ (θ + 1) - a₀ θ ∈ Skein.SolidTorus.deck)
    (hoff : ∀ θ, B.trackPoint (s₀, a₀ θ) ∈ B.offReturn) :
    ∃ ε > 0, ∀ s a, |s - s₀| < ε → Continuous a → (∀ θ, a (θ + 1) - a θ = a₀ (θ + 1) - a₀ θ) →
      (∀ θ, ‖a θ - a₀ θ‖ < ε) → (∀ θ, B.trackPoint (s, a θ) ∈ B.offReturn) ∧
        ∀ c c' : C(Circle, B.offReturn),
          (∀ θ, (c (Circle.exp (2 * Real.pi * θ)) : X × ℝ) = B.trackPoint (s, a θ)) →
          (∀ θ, (c' (Circle.exp (2 * Real.pi * θ)) : X × ℝ) = B.trackPoint (s₀, a₀ θ)) →
            loopClass c = loopClass c' := by
  set K := (fun θ => (s₀, a₀ θ)) '' Icc (0 : ℝ) 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.image (continuous_const.prodMk ha₀)
  have hKO : K ⊆ interior (B.trackPoint ⁻¹' B.offReturn) := by
    rintro _ ⟨θ, -, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [B.continuous_trackPoint.continuousAt.eventually
      (eventually_mem_offReturn (hoff θ))] with q hq
    exact hq ⟨_, rfl⟩
  obtain ⟨ε, hε, hεO⟩ := hK.exists_thickening_subset_open isOpen_interior hKO
  refine ⟨ε, hε, fun s a hs ha hinc hclose => ?_⟩
  -- the straight path
  let q : ℝ × ℝ → ℝ × (ℝ × ℂ) := fun p =>
    (s₀ + p.1 * (s - s₀), a₀ p.2 + p.1 • (a p.2 - a₀ p.2))
  have hq : Continuous q := by
    refine (continuous_const.add (continuous_fst.mul continuous_const)).prodMk
      ((ha₀.comp continuous_snd).add (continuous_fst.smul ((ha.comp continuous_snd).sub
        (ha₀.comp continuous_snd))))
  have hqp : ∀ r θ, B.trackPoint (q (r, θ + 1)) = B.trackPoint (q (r, θ)) := fun r θ => by
    have : q (r, θ + 1) = ((q (r, θ)).1, (q (r, θ)).2 + (a₀ (θ + 1) - a₀ θ)) := by
      refine Prod.ext rfl ?_
      show a₀ (θ + 1) + r • (a (θ + 1) - a₀ (θ + 1)) =
        a₀ θ + r • (a θ - a₀ θ) + (a₀ (θ + 1) - a₀ θ)
      rw [show a (θ + 1) - a₀ (θ + 1) = a θ - a₀ θ by
        have := hinc θ
        rw [sub_eq_sub_iff_add_eq_add] at this ⊢
        rw [this, add_comm]]
      abel
    rw [this]
    exact B.trackPoint_add (hper θ)
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ, B.trackPoint (q (r, θ)) ∈ B.offReturn := fun r hr θ => by
    obtain ⟨θ', hθ', he⟩ := Periodic.exists_mem_Ico₀ (f := fun θ => B.trackPoint (q (r, θ)))
      (hqp r) one_pos θ
    have he' : B.trackPoint (q (r, θ)) = B.trackPoint (q (r, θ')) := he
    rw [he']
    refine interior_subset (s := B.trackPoint ⁻¹' B.offReturn)
      (hεO (mem_thickening_iff.2 ⟨_, ⟨θ', Ico_subset_Icc_self hθ', rfl⟩, ?_⟩))
    have h1 : ∀ {x : ℝ}, x < ε → 0 ≤ x → r * x < ε := fun {x} hx hx0 =>
      (mul_le_of_le_one_left hx0 hr.2).trans_lt hx
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    refine max_lt ?_ ?_
    · show ‖s₀ + r * (s - s₀) - s₀‖ < ε
      rw [add_sub_cancel_left, norm_mul, Real.norm_of_nonneg hr.1]
      exact h1 hs (abs_nonneg _)
    · show ‖a₀ θ' + r • (a θ' - a₀ θ') - a₀ θ'‖ < ε
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1]
      exact h1 (hclose θ') (norm_nonneg _)
  have hq1 : ∀ θ, q (1, θ) = (s, a θ) := fun θ => by simp [q]
  have hq0 : ∀ θ, q (0, θ) = (s₀, a₀ θ) := fun θ => by simp [q]
  refine ⟨fun θ => hq1 θ ▸ hmem 1 ⟨zero_le_one, le_rfl⟩ θ, fun c c' hc hc' => Eq.symm ?_⟩
  refine loopClass_eq_of_homotopy (g := fun p : unitInterval × ℝ =>
    (⟨B.trackPoint (q (p.1, p.2)), hmem _ p.1.2 p.2⟩ : B.offReturn))
    ((B.continuous_trackPoint.comp (hq.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd))).subtype_mk _) (fun r θ => Subtype.ext (hqp r θ)) (fun θ => Subtype.ext ?_)
    fun θ => Subtype.ext ?_
  · exact (hc' θ).trans (congrArg B.trackPoint (hq0 θ).symm)
  · exact (hc θ).trans (congrArg B.trackPoint (hq1 θ).symm)

end SkeinsOnBranes.BraneFamily
