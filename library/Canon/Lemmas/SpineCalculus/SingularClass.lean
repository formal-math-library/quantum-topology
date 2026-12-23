import Canon.Lemmas.SingularCohomology.LoopClass
import Canon.Lemmas.SpineCalculus.ColouringClass

/-!
# The singular class of a colouring

A colouring of an H-triangulation is a cocycle on the oriented edges. An oriented edge is a
singular simplex of the manifold, and the class of the colouring is that of the singular cocycles
which have its values on the edges. In a connected manifold there is exactly one such class.

## Main results

* `TuraevViro.HTriangulation.Colouring.represents_ofSingular_iff`
* `TuraevViro.HTriangulation.Colouring.existsUnique_singularClass`
-/

open AlgebraicTopology QuantumHyperbolic SpineCalculus

universe u v

namespace TuraevViro.HTriangulation.Colouring

variable {M : Type u} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L} {G : Type v}
  [AddCommGroup G] {Φ : H.Colouring G}

/-- A colouring represents the class `c` of singular cohomology exactly when some singular cocycle
of the class `c` has the values of the colouring on the oriented edges. -/
theorem represents_ofSingular_iff {c : singularCohomologyB ℤ M G 1} :
    Φ.Represents (.ofSingular c) ↔
      ∃ φ : singularCocyclesB ℤ M G 1, Submodule.Quotient.mk φ = c ∧ ∀ t a b,
        (φ : singularCochain M G 1)
          (SingularSimplex.ofPath (edgePath H.tri H.quasiRegular.1 t a b)) = Φ.value t a b := by
  let pathCocycle (φ : singularCocyclesB ℤ M G 1) : PathCocycle M G :=
    { toFun γ := (φ : singularCochain M G 1) (SingularSimplex.ofPath γ)
      homotopic := SingularCochain.map_ofPath_eq_of_homotopic
        (FirstCohomologyClass.mem_oneCocycles_of_singular φ)
      trans := SingularCochain.map_ofPath_trans
        (FirstCohomologyClass.mem_oneCocycles_of_singular φ) }
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    obtain ⟨f, rfl⟩ := exists_gauge_cocycleColouring_eq (ψ := pathCocycle φ) h
    let δf := singularCoboundary ℤ M G 0 fun v => f (SingularSimplex.toMap v default)
    have hδf : δf ∈ singularCoboundariesB ℤ M G 1 := ⟨_, rfl⟩
    refine ⟨φ + ⟨δf, mem_singularCocycles_of_mem_singularCoboundaries ℤ M G 1 hδf⟩,
      singularCohomologyB.mk_eq_mk_iff.2 ?_, fun t a b => congrArg (φ.1 _ + ·) ?_⟩
    · simpa using hδf
    · exact (singularCoboundary_zero_apply ℤ M G _ _).trans (by
        rw [SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath]
        simp [SingularSimplex.vertexAt])
  · rintro ⟨φ, rfl, h⟩
    obtain rfl : cocycleColouring H (pathCocycle φ) = Φ := colouring_ext h
    exact cocycleColouring_represents H rfl

/-- In a connected manifold the singular cocycles with the values of a colouring on the oriented
edges form exactly one class. -/
theorem existsUnique_singularClass [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (Φ : H.Colouring G) :
    ∃! c : singularCohomologyB ℤ M G 1, ∃ φ : singularCocyclesB ℤ M G 1,
      Submodule.Quotient.mk φ = c ∧ ∀ t a b, (φ : singularCochain M G 1)
        (SingularSimplex.ofPath (edgePath H.tri H.quasiRegular.1 t a b)) = Φ.value t a b := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  simp only [← represents_ofSingular_iff]
  obtain ⟨φ, hφ⟩ := exists_represents Φ
  obtain ⟨c, rfl⟩ := FirstCohomologyClass.bijective_ofSingular.2 φ
  exact ⟨c, hφ, fun c' h => FirstCohomologyClass.bijective_ofSingular.1 (eq_of_represents h hφ)⟩

end TuraevViro.HTriangulation.Colouring
