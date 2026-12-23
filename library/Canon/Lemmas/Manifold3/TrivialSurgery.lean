/-
The trivial surgery: the identity as a surgery map.
-/
import Canon.Manifold3.SurgeryMap
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The trivial surgery

Gluing the solid tori of a tube back as they were gives the manifold back.  In the conventions
of `Manifold3.IsSurgeryMap` this is the surgery with coefficients `1 / 0`, in which the meridian
of the tube bounds the new disc.

* `Manifold3.isSurgeryMap_id_one_zero`: the identity is a surgery map with coefficients `1 / 0`
  along every tube that preserves orientation.
* `Manifold3.not_isSurgeryMap_id_zero_one`: the identity is not a surgery map with coefficients
  `0 / 1` along a tube with a component: there the parallel of the tube bounds the new disc, so
  the points of a circle of the core would have one and the same limit.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **The trivial surgery.**  Along a tube that preserves orientation, the identity is a surgery
map with coefficients `1 / 0`: the new solid tori are those of the tube. -/
theorem isSurgeryMap_id_one_zero (oY : Manifold.Orientation (𝓡 3) Y) {L : Knot.Link (𝓡 3) Y n}
    (T : Knot.Tube L) (hT : T.PreservesOrientation oY) : IsSurgeryMap oY T 1 0 oY id := by
  refine ⟨inferInstance, hT, fun i => T i, 0, 1, ?_, ?_, ⟨oY.restrictOpens L.complement,
    Manifold.Orientation.restrictOpens_preserves _ _,
    Manifold.Orientation.restrictOpens_preserves _ _⟩, fun i => T.contMDiff_self i, hT, ?_,
    fun i => by simp, ?_, fun i j t t' w w' h => T.injective h, ?_⟩
  · exact L.complement.isOpen.isOpenEmbedding_subtypeVal
  · exact contMDiff_subtype_val
  · ext m
    simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hm : m ∈ L.complement
    · exact Or.inl ⟨⟨m, hm⟩, rfl⟩
    · rw [Knot.Link.mem_complement] at hm
      push Not at hm
      obtain ⟨i, t, h⟩ := hm
      exact Or.inr ⟨i, (t, 0), (T.core' i t).trans h⟩
  · intro i y t u θ hy
    simpa using hy
  · rintro i t ⟨y, hy⟩
    exact (Knot.Link.mem_complement L _).1 y.2 i t ((T.core' i t).symm.trans hy.symm)

/-- The identity is not a surgery map with coefficients `0 / 1` along a tube with a component:
the surgery along the parallels of a tube is not the trivial surgery. -/
theorem not_isSurgeryMap_id_zero_one (oY oY' : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (i : Fin n) : ¬ IsSurgeryMap oY T 0 1 oY' id := by
  rintro ⟨-, -, h, r, s, -, -, -, hh, -, -, -, hglue, -, -⟩
  have hmem : ∀ θ u : ℝ, T i (θ, Complex.exp (u : ℂ)) ∈ L.complement := fun θ u => by
    rw [Knot.Link.mem_complement]
    intro j t hj
    rw [← T.core' j t] at hj
    exact Complex.exp_ne_zero _ (T.injective hj).2.1.symm
  have key : ∀ θ u : ℝ, T i (θ, Complex.exp (u : ℂ)) =
      h i (0, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := fun θ u =>
    hglue i ⟨_, hmem θ u⟩ 0 u θ (by simp)
  have hexp : Filter.Tendsto (fun u : ℝ => Complex.exp (u : ℂ)) Filter.atBot (𝓝 0) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
    simpa [Function.comp_def] using h1
  have hT : ∀ θ : ℝ, Filter.Tendsto (fun u : ℝ => T i (θ, Complex.exp (u : ℂ))) Filter.atBot
      (𝓝 (T i (θ, 0))) := fun θ =>
    ((T.contMDiff i).continuous.tendsto (θ, 0)).comp (tendsto_const_nhds.prodMk_nhds hexp)
  have hh0 : ∀ θ : ℝ, Filter.Tendsto
      (fun u : ℝ => h i (0, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) Filter.atBot
      (𝓝 (h i (0, 0))) := fun θ => by
    have h2 : Filter.Tendsto (fun u : ℝ => Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))
        Filter.atBot (𝓝 0) := by
      have h3 := hexp.mul_const (Complex.exp ((θ : ℂ) * Complex.I))
      simpa [Complex.exp_add] using h3
    exact ((hh i).continuous.tendsto (0, 0)).comp (tendsto_const_nhds.prodMk_nhds h2)
  have hc : ∀ θ : ℝ, T i (θ, 0) = h i (0, 0) := fun θ =>
    tendsto_nhds_unique (hT θ) ((hh0 θ).congr fun u => (key θ u).symm)
  obtain ⟨-, -, k, hk⟩ := T.injective ((hc 0).trans (hc Real.pi).symm)
  have h1 : (2 * (k : ℝ) + 1) * Real.pi = 0 := by linarith
  have h2 : 2 * (k : ℝ) + 1 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h Real.pi_ne_zero
  have h3 : 2 * k + 1 = 0 := by exact_mod_cast h2
  omega

end Manifold3
