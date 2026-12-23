/-
Readings along a curve of solutions of index one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndReading
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchHomotopy

/-!
# Readings along a curve of solutions

Along a family of solutions of index one with kernel vectors on which the auxiliary borders are
positive, the sign along the kernel vector is constant when the switch squares are framed
continuously.  So readings which are positive on the vectors of sign one all increase along a
curve of zeros whose tangent at one point has sign one.

* `FarTopology.InstantonClosed.isIndexOneSign_of_family`: the sign is constant.
* `FarTopology.InstantonClosed.eventually_readings_increase`: the readings increase.
-/

open scoped Manifold ContDiff Topology
open Set Filter Asymptotics InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

section Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {fα fβ : Border (PairPath M) (PairPath M)}

/-- **One sign along a family.**  If the sign along the kernel vector is unique at the start of a
continuously framed family of solutions, the vector at the end has the same sign. -/
theorem isIndexOneSign_of_family {B : ℝ → ℝ → Form M} {k : ℝ → PairPath M}
    {bA c : ℝ → Border (PairPath M) (PairPath M)} {R : ℝ} {σ : ℤ}
    (hL : IsLocallyFramedFamily e fun s t => H.operatorAt t (B s t))
    (hL₀ : IsLocallyFramed e fun t => H.operatorAt t (B 0 t))
    (hL₁ : IsLocallyFramed e fun t => H.operatorAt t (B 1 t))
    (hpair : ∀ s ∈ Icc (0 : ℝ) 1, IsIndexOnePair H (bA s) (c s) (B s) (k s))
    (hE₀ : IsGluedFraming e (fun t => H.operatorAt t (B 0 t)) (bA 0) fα (switchEarly R))
    (hT₀ : IsGluedFraming e (fun t => H.operatorAt t (B 0 t)) (c 0) fβ (switchLate R))
    (hE₁ : IsGluedFraming e (fun t => H.operatorAt t (B 1 t)) (bA 1) fα (switchEarly R))
    (hT₁ : IsGluedFraming e (fun t => H.operatorAt t (B 1 t)) (c 1) fβ (switchLate R))
    {p q : ℝ × ℝ} (hp : p ∈ switchEarly R) (hq : q ∈ switchLate R)
    (hE : IsGluedFamily e (fun s t => H.operatorAt t (B s t)) bA (fun _ => fα) fun _ => p)
    (hT : IsGluedFamily e (fun s t => H.operatorAt t (B s t)) c (fun _ => fβ) fun _ => q)
    (huniq : ∃! τ, IsIndexOneSign H fα fβ (B 0) (k 0) τ ∧ IsUnit τ) (hσ : IsUnit σ)
    (h : IsIndexOneSign H fα fβ (B 0) (k 0) σ) : IsIndexOneSign H fα fβ (B 1) (k 1) σ := by
  obtain ⟨s₀, hu₀, hs₀⟩ := exists_switchSign hL₀ hE₀ hT₀
  obtain ⟨s₁, -, hs₁⟩ := exists_switchSign hL₁ hE₁ hT₁
  have h₀ := isIndexOneSign_of_segments (hpair 0 ⟨le_rfl, zero_le_one⟩) hs₀
  have h₁ := isIndexOneSign_of_segments (hpair 1 ⟨zero_le_one, le_rfl⟩) hs₁
  obtain rfl : σ = s₀ := huniq.unique ⟨h, hσ⟩ ⟨h₀, hu₀⟩
  rwa [transportSign_switch_eq_of_family hL continuous_const continuous_const hE hT
    (hs₀ p hp q hq) (hs₁ p hp q hq)]

end Family

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Readings increase along a curve of zeros**, each one read at a point of the curve, when
their differentials are positive on the kernel vectors bordered by the parameter. -/
theorem eventually_readings_increase (D : E →L[ℝ] F) (q : E →L[ℝ] ℝ) (N : E → F) {v : ℝ → E}
    {N' : ℝ → E →L[ℝ] F} {S : ℝ → F × ℝ →L[ℝ] E} {g : ℝ → E → ℝ} {p : ℝ → E →L[ℝ] ℝ}
    (hv : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt v s ∧ D (v s) + N (v s) = 0 ∧ q (v s) = s)
    (hN : ∀ᶠ s in 𝓝 (0 : ℝ), HasFDerivAt N (N' s) (v s))
    (hS : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u, S s (D u + N' s u, q u) = u)
    (hg : ∀ᶠ s in 𝓝 (0 : ℝ), HasFDerivAt (g s) (p s) (v s) ∧ 0 < p s (S s (0, 1))) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), g s (v s) < g s (v (s + h)) := by
  filter_upwards [hv.eventually_nhds, hN, hS, hg] with s hs hNs hSs hgs
  have hadd : Tendsto (fun h => s + h) (𝓝[>] (0 : ℝ)) (𝓝 s) :=
    ((continuous_const.add continuous_id).tendsto' 0 s (by simp)).mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun h => v (s + h) - v s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hs.self_of_nhds.1.tendsto.comp hadd).sub_const (v s)
  have hrem : (fun w => N (v s + w) - N (v s) - N' s w) =o[𝓝 0] fun w => w :=
    hasFDerivAt_iff_isLittleO_nhds_zero.1 hNs
  have hg' : HasFDerivAt (fun w => g s (v s + w)) (p s) 0 := by
    have h := hgs.1
    rw [← add_zero (v s)] at h
    simpa [Function.comp_def] using h.comp 0 ((hasFDerivAt_id (0 : E)).const_add (v s))
  have key := eventually_reading_zero (D + N' s) q (S s) _ hSs hrem hg' hgs.2 hd ?_ ?_
  · exact key.mono fun h hh => by simpa using hh
  · filter_upwards [hadd.eventually hs] with h hh
    simp only [FunLike.coe_add, Pi.add_apply, map_sub, add_sub_cancel]
    linear_combination (norm := abel) hh.2.1 - hs.self_of_nhds.2.1
  · filter_upwards [hadd.eventually hs, self_mem_nhdsWithin] with h hh hpos
    rw [map_sub, hh.2.2, hs.self_of_nhds.2.2]
    simpa using hpos

end FarTopology.InstantonClosed

end
