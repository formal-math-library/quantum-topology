import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Universal
import Canon.Published5.ManifoldFamily

/-!
# Families of closed submanifolds are continuous

A family of submanifolds whose points form a closed fibrewise submanifold is near each point a
smooth family of graphs, and so a continuous map to the space of closed submanifolds.
-/

open Set Filter HigherBord Canon.Bordism Published5
open scoped ContDiff Topology

noncomputable section

namespace Links5.SubmanifoldSpace

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace P] {d : ℕ}

/-- Near each of its points a fibrewise submanifold is a smooth family of graphs. -/
theorem isGraphFamilyAt_of_isFibrewiseSubmanifold {S : Set (V × P)}
    (hS : IsFibrewiseSubmanifold d S) {p₀ : P} {x₀ : V} (h : (x₀, p₀) ∈ S) :
    IsGraphFamilyAt (fun p => {x | (x, p) ∈ S}) p₀ x₀ := by
  classical
  obtain ⟨T, π, O, W, σ, -, hπ, -, hO, hW, hxW, hσ, hval, huniq⟩ :=
    hS.exists_graph_preserving_map h (0 : V →L[ℝ] (Fin 0 → ℝ)) fun w =>
      ⟨0, zero_mem _, Subsingleton.elim _ _⟩
  have hxO : (π x₀, p₀) ∈ O := (huniq _ hxW h).1
  obtain ⟨B, hB, A, hA, hBA⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hxO)
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  let χ : ContDiffBump (π x₀) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hχ : tsupport χ ⊆ B := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp only [χ]; linarith)).trans hrB
  let G : V × P → V := fun q => χ (π q.1) • (σ (π q.1, q.2) - π q.1)
  let U : Set (V × P) := {q | (π q.1, q.2) ∈ O}
  have hU : IsOpen U := hO.preimage (by fun_prop)
  have hG : IsSmoothAlongFibres G U := by
    have h₁ : ContDiff ℝ ∞ fun y : T × V => χ y.1 • (y.2 - (y.1 : V)) :=
      (χ.contDiff.comp contDiff_fst).smul (contDiff_snd.sub (T.subtypeL.contDiff.comp contDiff_fst))
    exact IsSmoothAlongFibres.comp_contDiff (f := fun q : V × P => (π q.1, σ (π q.1, q.2))) h₁
      ((IsSmoothAlongFibres.of_contDiff π.contDiff).prodMk (hσ.comp_right hO π)) hU
  have hG0 : ∀ x : V, π x ∉ tsupport χ → ∀ᶠ x' in 𝓝 x, ∀ p, G (x', p) = 0 := fun x hx => by
    filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage π.continuous).mem_nhds hx]
      with x' hx' p
    simp [G, image_eq_zero_of_notMem_tsupport hx']
  let g : P → V → V := fun p x => if p ∈ A then G (x, p) else 0
  have hg : ∀ p ∈ A, g p = fun x => G (x, p) := fun p hp => funext fun x => if_pos hp
  have hBO : ∀ x p, p ∈ A → π x ∈ tsupport χ → (π x, p) ∈ O := fun x p hp hx => hBA ⟨hχ hx, hp⟩
  refine ⟨T.subtypeL.comp π, g, fun x => by simp [hπ], fun p x => ?_, ⟨?_, fun k x => ?_⟩, ?_⟩
  · by_cases hp : p ∈ A
    · by_cases hx : π x ∈ tsupport χ
      · simp [hg p hp, G, (hval _ (hBO x p hp hx)).2, hπ]
      · simp [hg p hp, G, image_eq_zero_of_notMem_tsupport hx]
    · simp [g, hp]
  · filter_upwards [hA] with p hp
    rw [hg p hp]
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : π x ∈ tsupport χ
    · exact hG.1 (x, p) (hBO x p hp hx)
    · exact contDiffAt_const.congr_of_eventuallyEq ((hG0 x hx).mono fun x' h => h p)
  · have hA' : ∀ᶠ q : P × V in 𝓝 (p₀, x), q.1 ∈ A := continuousAt_fst.eventually hA
    have hk : ∀ᶠ q : P × V in 𝓝 (p₀, x), iteratedFDeriv ℝ k (fun x' => G (x', q.1)) q.2 =
        iteratedFDeriv ℝ k (g q.1) q.2 := hA'.mono fun q hq => by rw [hg _ hq]
    rw [← hk.self_of_nhds]
    refine Tendsto.congr' hk ?_
    by_cases hx : π x ∈ tsupport χ
    · exact ((hG.2 k).continuousAt (hU.mem_nhds (hBO x p₀ (mem_of_mem_nhds hA) hx))).tendsto.comp
        (continuous_swap.tendsto (p₀, x))
    · have h0 : ∀ᶠ q : P × V in 𝓝 (p₀, x), iteratedFDeriv ℝ k (fun x' => G (x', q.1)) q.2 = 0 :=
        (continuousAt_snd.eventually (hG0 x hx).eventually_nhds).mono fun q hq => by
          rw [(EventuallyEq.iteratedFDeriv ℝ (hq.mono fun x' h => h q.1) k).eq_of_nhds]
          simp [iteratedFDeriv_fun_zero]
      rw [h0.self_of_nhds]
      exact tendsto_const_nhds.congr' (h0.mono fun q hq => hq.symm)
  · have h₁ : Continuous fun q : P × V => π q.2 := by fun_prop
    filter_upwards [continuousAt_fst.eventually hA,
      (continuous_swap.tendsto (p₀, x₀)).eventually (hW.mem_nhds hxW),
      h₁.continuousAt.eventually (Metric.closedBall_mem_nhds (π x₀) χ.rIn_pos)] with q hq hqW hqχ
    have hqO : (π q.2, q.1) ∈ O :=
      hBO _ _ hq (subset_tsupport _ (by simp [χ.one_of_mem_closedBall hqχ]))
    have hgq : T.subtypeL.comp π q.2 + g q.1 (T.subtypeL.comp π q.2) = σ (π q.2, q.1) := by
      simp [hg _ hq, G, hπ, χ.one_of_mem_closedBall hqχ]
    rw [hgq]
    exact ⟨fun hqS => (huniq (q.2, q.1) hqW hqS).2, fun h => h ▸ (hval _ hqO).1⟩

/-- The members of a closed fibrewise submanifold vary continuously in the space of closed
submanifolds. -/
theorem continuous_of_isFibrewiseSubmanifold {f : P → SubmanifoldSpace (univ : Set V) d}
    (hS : IsFibrewiseSubmanifold d {z : V × P | z.1 ∈ (f z.2).1})
    (hcl : IsClosed {z : V × P | z.1 ∈ (f z.2).1}) : Continuous f :=
  continuous_of_isGraphFamilyAt (fun _ _ h => isGraphFamilyAt_of_isFibrewiseSubmanifold hS h)
    fun p₀ x₀ h => (continuous_swap.tendsto (p₀, x₀)).eventually (hcl.isOpen_compl.mem_nhds h)

end Links5.SubmanifoldSpace
