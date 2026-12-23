/-
The degree of a map to the circle and a vector field is a value on a fibre of the map.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.InstantonFloer.Admissible.FibreSurface
import Canon.Lemmas.Manifold.FibreDuality.ClosedForm
import Canon.Lemmas.Manifold.FibreDuality.Parametrisation
import Canon.Lemmas.Manifold.Integral.FundamentalCycleModels
import Canon.Lemmas.FurtherNotions.DirectionClass.Closed

/-!
# The homology class of a fibre

A closed oriented surface in a closed oriented three-manifold `M` is given as the fibre over the
regular value `1` of a map `θ` to the circle.

## Main definitions

* `MonopoleFloer.IsFibreSurfaceClass o R h`: the class `h` in the second homology of `M` is that of
  the surface `R`.

## Main results

* `MonopoleFloer.exists_isFibreSurfaceClass`: each surface has a class.
* `MonopoleFloer.IsFibreSurfaceClass.degree_eq`: the degree of the pair of `θ` and a vector field is
  the value of the class of its direction on the fibre.
-/

open AlgebraicTopology Manifold Module Set Function
open InstantonFloer.Admissible (FibreSurface)
open FurtherNotions.DirectionClass
open scoped Manifold ContDiff

noncomputable section

namespace MonopoleFloer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {R : FibreSurface (𝓡 3) M}

/-- The class `h` in `H₂(M; ℤ)` is that of the closed oriented surface `R` in `M`: the image of the
fundamental class of a surface `F` under an embedding `ι` with the image `R`.  A vector along which
the map to the circle turns anticlockwise, put before a positive basis of the surface, gives the
orientation of `M`. -/
def IsFibreSurfaceClass (o : Manifold.Orientation (𝓡 3) M) (R : FibreSurface (𝓡 3) M)
    (h : (singularHomologyB ℤ 2).obj (TopCat.of M)) : Prop :=
  ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
    (_ : IsManifold (𝓡 2) ∞ F) (_ : T2Space F) (_ : CompactSpace F)
    (oF : Manifold.Orientation (𝓡 2) F) (ι : C(F, M)) (z : singularChain F 2),
    ContMDiff (𝓡 2) (𝓡 3) ∞ ι ∧ Injective ι ∧ (∀ p, Injective (mfderiv (𝓡 2) (𝓡 3) ι p)) ∧
    range ι = R.carrier ∧
    (∀ (p : F) (u : TangentSpace (𝓡 3) (ι p)) (v : Fin 2 → TangentSpace (𝓡 2) p),
      0 < R.dualForm (ι p) (fun _ => u) →
        frameSign (o.toFun (ι p)) (fun i => (Fin.cons u fun l => mfderiv (𝓡 2) (𝓡 3) ι p (v l) :
          Fin 3 → TangentSpace (𝓡 3) (ι p)) (Fin.cast finrank_euclideanSpace_fin i)) =
            frameSign (oF.toFun p) fun i => v (Fin.cast finrank_euclideanSpace_fin i)) ∧
    IsFundamentalCycle oF z ∧ h = cycleClass ℤ (singularChainComplexB ℤ M) 2
      ((singularChainLinearEquivFinsupp ℤ M 2).symm (singularChainPush 2 ι z))

variable [T2Space M] [CompactSpace M]

variable (o R) in
/-- **Every surface has a class.** -/
theorem exists_isFibreSurfaceClass : ∃ h, IsFibreSurfaceClass o R h := by
  obtain ⟨F, _, _, _, _, _, oF, ι, hι, hi, hd, hr, ho⟩ := exists_orientedFibre o (k := 2)
    finrank_euclideanSpace_fin R.2.2.1 R.2.2.2.1 R.2.2.2.2
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace oF (n := 2) (by simp)
  exact ⟨_, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oF,
    ⟨ι, hι.continuous⟩, z, hι, hi, hd, hr.trans R.2.1.symm, ho, hz, rfl⟩

/-- **The degree is a value on the fibre**: the degree of the map to the circle and a vector field
is the value on the class of the surface of the pull-back by the direction of the field of a
generator of the second cohomology of the sphere. -/
theorem IsFibreSurfaceClass.degree_eq {h : (singularHomologyB ℤ 2).obj (TopCat.of M)}
    (hR : IsFibreSurfaceClass o R h) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) (hu0 : ∀ x, u x ≠ 0)
    {μ : singularCohomologyB ℤ S2 ℤ 2} (hμ : IsSphereGenerator μ) :
    SeibergWitten.IsTuraevClass.degree o he R.map u = (singularCohomologyB.kronecker ℤ M ℤ 2
      (singularCohomologyB.map ℤ ℤ 2 (directionMap he hu.continuous hu0) μ) h : ℤ) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq μ
  obtain ⟨F, _, _, _, _, _, oF, ι, z, hι, hi, hd, hrange, ho, hz, rfl⟩ := hR
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hs := SeibergWitten.isSmoothForm_halfChernForm he u hn
  have hF : ∀ p, R.map (ι p) = 1 := fun p => R.2.1.subset (hrange.subset ⟨p, rfl⟩)
  rw [SeibergWitten.IsTuraevClass.degree, integral_angularForm_wedge_eq_integral_fibre (θ := R.map)
    finrank_euclideanSpace_fin hι hi hd (hrange.trans R.2.1) R.2.2.1 R.2.2.2.1
    (fun p => R.2.2.2.2 _ (hF p)) ho hs (SeibergWitten.extDeriv_halfChernForm he u hu0 hn)]
  have : IsManifold (𝓡 2) 1 F := .of_le (n := ∞) (by simp)
  set ψ := singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0) (φ : singularCochain S2 ℤ 2)
  have hψ : singularCoboundary ℤ M ℤ 2 ψ = 0 := by
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles.1 φ.2, map_zero]
  obtain ⟨c, hint⟩ := exists_smoothFundamentalCycle_integral_eq finrank_euclideanSpace_fin oF
  have hc : chainBoundary 1 c.chain = 0 := toSingularChain_injective 1 (by
    rw [← singularChainBoundary_toSingularChain, c.isFundamentalCycle.boundary_eq_zero, map_zero])
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub c.isFundamentalCycle
  have h2 := chainIntegral_halfChernForm he hu hu0 hμ (z := pushChain hι 2 c.chain)
    (by rw [chainBoundary_pushChain, hc, map_zero])
  have h3 := linearCombination_singularCoboundary_eq (R := ℤ) 2 ψ (singularChainPush 3 ι w)
  rw [hψ, singularChainBoundary_singularChainPush, hw, map_sub, map_sub, eq_comm] at h3
  rw [hint _ (hs.pullback hι), ← chainIntegral_pushChain hι, h2, toSingularChain_pushChain]
  refine congrArg Int.cast ((sub_eq_zero.1
    (h3.trans (Finsupp.linearCombination_zero_apply ..))).trans (kronecker_mk_cycleClass_symm
      (singularCocycleMap ℤ ℤ 2 (directionMap he hu.continuous hu0) φ) _ ?_).symm)
  rw [singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero]

end MonopoleFloer
