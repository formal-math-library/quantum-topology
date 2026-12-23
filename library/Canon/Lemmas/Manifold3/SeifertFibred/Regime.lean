import Canon.Manifold3.SeifertFibred
import Canon.Lemmas.Manifold.Orientation.Homeomorph

/-!
# Orientable 3-manifolds as topological spaces

General facts about `Manifold3.IsOrientableManifold`, the standing hypothesis of a Seifert
fibration.

* `Manifold3.IsOrientableManifold.of_isOrientable`: a Hausdorff, second countable manifold over
  the half-space of dimension 3 that is orientable in the sense of `Manifold.IsOrientableB`.
* `Manifold3.IsOrientableManifold.of_isEmpty`: the empty space.
* `Manifold3.not_isOrientableManifold_of_subsingleton`: a one-point space is not one.
* `Manifold3.IsOrientableManifold.of_homeomorph`: invariance under homeomorphism.
* `Manifold3.IsOrientableManifold.of_isOpen`, `Manifold3.IsOrientableManifold.of_isOpen_of_subset`:
  open subsets.
-/

open scoped Manifold Topology ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A Hausdorff, second countable `C¹` manifold over the half-space of dimension 3 that is
orientable is an orientable 3-manifold. -/
theorem IsOrientableManifold.of_isOrientable [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    (h : Manifold.IsOrientableB (𝓡∂ 3) M) : IsOrientableManifold M :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, h⟩

/-- An orientable 3-manifold is Hausdorff. -/
theorem IsOrientableManifold.t2Space (h : IsOrientableManifold M) : T2Space M := h.1

/-- An orientable 3-manifold is second countable. -/
theorem IsOrientableManifold.secondCountableTopology (h : IsOrientableManifold M) :
    SecondCountableTopology M := h.2.1

/-- The empty space is an orientable 3-manifold. -/
theorem IsOrientableManifold.of_isEmpty [IsEmpty M] : IsOrientableManifold M := by
  let cs : ChartedSpace (EuclideanHalfSpace 3) M := ChartedSpace.empty _ _
  exact ⟨⟨fun x => isEmptyElim x⟩, inferInstance, cs, inferInstance,
    ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩⟩

/-- A non-empty open subset of the half-space of dimension 3 has more than one point. -/
theorem not_subsingleton_of_isOpen_halfSpace {U : Set (EuclideanHalfSpace 3)} (hU : IsOpen U)
    (hne : U.Nonempty) : ¬ U.Subsingleton := by
  intro hsub
  obtain ⟨a, ha⟩ := hne
  let f : ℝ → EuclideanHalfSpace 3 := fun t =>
    ⟨a.1 + t • EuclideanSpace.single 1 1, by
      have h : (a.1 + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = a.1 0 := by simp
      rw [h]
      exact a.2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hf0 : f 0 = a := Subtype.ext (by simp [f])
  have hmem : f ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (hU.preimage hf).mem_nhds (by rw [Set.mem_preimage, hf0]; exact ha)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have ht : f (ε / 2) ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith)
  have h1 : f (ε / 2) = a := hsub ht ha
  have h2 : a.1 + (ε / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = a.1 :=
    congrArg Subtype.val h1
  have h3 : (ε / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = 0 := by simpa using h2
  have h4 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h3) 1
  simp at h4
  linarith

/-- A space with exactly one point is not an orientable 3-manifold. -/
theorem not_isOrientableManifold_of_subsingleton [Subsingleton M] [Nonempty M] :
    ¬ IsOrientableManifold M := by
  rintro ⟨-, -, cs, -, -⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  refine not_subsingleton_of_isOpen_halfSpace (chartAt (EuclideanHalfSpace 3) x).open_target
    ⟨_, (chartAt (EuclideanHalfSpace 3) x).map_source (mem_chart_source _ x)⟩ ?_
  intro a ha b hb
  rw [← (chartAt (EuclideanHalfSpace 3) x).right_inv ha,
    ← (chartAt (EuclideanHalfSpace 3) x).right_inv hb]
  exact congrArg _ (Subsingleton.elim _ _)

/-- A space homeomorphic to an orientable 3-manifold is an orientable 3-manifold. -/
theorem IsOrientableManifold.of_homeomorph {M' : Type*} [TopologicalSpace M'] (h : M ≃ₜ M')
    (hM : IsOrientableManifold M) : IsOrientableManifold M' := by
  obtain ⟨ht2, hsc, cs, hman, ho⟩ := hM
  exact ⟨h.symm.isEmbedding.t2Space, h.symm.isEmbedding.secondCountableTopology,
    Manifold.exists_isOrientable_of_homeomorph h ho⟩

/-- An open subset of an orientable 3-manifold is an orientable 3-manifold. -/
theorem IsOrientableManifold.of_isOpen (hM : IsOrientableManifold M) {U : Set M}
    (hU : IsOpen U) : IsOrientableManifold U := by
  obtain ⟨ht2, hsc, cs, hman, ho⟩ := hM
  exact ⟨inferInstance, inferInstance, Manifold.exists_isOrientable_of_isOpen ho hU⟩

/-- A subset of an orientable 3-manifold `B`, itself a subspace of a space `M`, that is open in
`M` is an orientable 3-manifold. -/
theorem IsOrientableManifold.of_isOpen_of_subset {A B : Set M} (hB : IsOrientableManifold B)
    (hA : IsOpen A) (hAB : A ⊆ B) : IsOrientableManifold A :=
  (hB.of_isOpen (hA.preimage continuous_subtype_val : IsOpen {b : B | (b : M) ∈ A})).of_homeomorph
    { toFun := fun b => ⟨b.1.1, b.2⟩
      invFun := fun a => ⟨⟨a.1, hAB a.2⟩, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }

end Manifold3
