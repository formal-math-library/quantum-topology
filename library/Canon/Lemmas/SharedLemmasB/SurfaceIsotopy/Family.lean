import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.FamilyInverse

/-!
# The track of a smooth family of diffeomorphisms

Let `θ t`, `t ∈ ℝ`, be diffeomorphisms of a manifold `M` with boundary such that `(t, x) ↦ θ t x` is
smooth.  Then `(t, x) ↦ (t, θ t x)` is a diffeomorphism of `ℝ × M`: the inverses are jointly smooth,
also at the boundary.  The product is charted over a half-space, where the inverse function theorem
holds at boundary points.

## Main results

* `SharedLemmasB.exists_diffeomorph_track`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace SharedLemmasB

variable (n : ℕ) [NeZero n]

/-- The product of the line and a half-space, as a half-space: the coordinate of the line becomes
the last one. -/
def lineProdHalfSpace :
    ModelProd ℝ (EuclideanHalfSpace n) ≃ₜ EuclideanHalfSpace (n + 1) where
  toFun p := ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) p.2.val.ofLp p.1), by
    have h := p.2.property
    rw [← Fin.castSucc_zero']
    simpa using h⟩
  invFun x := (x.val (Fin.last n), ⟨WithLp.toLp 2 (Fin.init (α := fun _ => ℝ) x.val.ofLp), by
    simpa only [Fin.init, Fin.castSucc_zero'] using x.property⟩)
  left_inv p := Prod.ext (by simp) (Subtype.ext (by simp))
  right_inv x := Subtype.ext (by simp)
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using continuous_fst
    · simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _)
    exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val

/-- It is smooth. -/
theorem contMDiffOn_lineProdHalfSpace (k : WithTop ℕ∞)
    (s : Set (ModelProd ℝ (EuclideanHalfSpace n))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ (n + 1)) k (lineProdHalfSpace n) s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) p.2.ofLp p.1))
    (lineProdHalfSpace n).continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact contDiff_fst
  · simp only [Fin.snoc_castSucc]
    exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_snd

/-- Its inverse is smooth. -/
theorem contMDiffOn_lineProdHalfSpace_symm (k : WithTop ℕ∞) (s : Set (EuclideanHalfSpace (n + 1))) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) k (lineProdHalfSpace n).symm s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      (y.ofLp (Fin.last n), (WithLp.toLp 2 (Fin.init (α := fun _ => ℝ) y.ofLp) :
        EuclideanSpace ℝ (Fin n))))
    (lineProdHalfSpace n).symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  exact ContDiff.contDiffOn ((contDiff_piLp_apply 2).prodMk
    (contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2))

variable {n} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

/-- **The track of a smooth family of diffeomorphisms** is a diffeomorphism of the product with
the line. -/
theorem exists_diffeomorph_track {θ : ℝ → M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ M}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ fun q : ℝ × M => θ q.1 q.2) :
    ∃ Φ : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡∂ n), 𝓘(ℝ, ℝ).prod (𝓡∂ n)⟯ (ℝ × M),
      ∀ q, Φ q = (q.1, θ q.1 q.2) := by
  have h : ∀ x : ℝ × M, chartAt (ModelProd ℝ (EuclideanHalfSpace n)) x x ∈
    (lineProdHalfSpace n).toOpenPartialHomeomorph.source := fun _ => mem_univ _
  have hψ := contMDiffOn_lineProdHalfSpace n ∞ (lineProdHalfSpace n).toOpenPartialHomeomorph.source
  have hψ' := contMDiffOn_lineProdHalfSpace_symm n ∞
    (lineProdHalfSpace n).toOpenPartialHomeomorph.target
  have := ModelChange.isManifold (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ (n + 1)) hψ hψ' (ℝ × M) h
  let D := ModelChange.diffeomorph (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ (n + 1)) hψ hψ' (ℝ × M) h
  let f : ℝ × M → ℝ × M := fun q => (q.1, θ q.1 q.2)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) ∞ f := contMDiff_fst.prodMk hθ
  have hbij : Bijective f := by
    refine ⟨?_, fun q => ⟨(q.1, (θ q.1).symm q.2), by simp [f]⟩⟩
    rintro ⟨t, x⟩ ⟨s, y⟩ hpq
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 hpq
    exact Prod.ext rfl ((θ t).injective h2)
  have hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) ∞ f := by
    rw [← D.isLocalDiffeomorph_diffeomorph_comp_iff,
      ← D.symm.isLocalDiffeomorph_comp_diffeomorph_iff]
    intro y
    have hs : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ ((D ∘ f) ∘ D.symm) :=
      (D.contMDiff.comp hf).comp D.symm.contMDiff
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hs ?_
      (Filter.Eventually.of_forall fun z hz => ?_)
    · obtain ⟨x, rfl⟩ : ∃ x, D x = y := ⟨D.symm y, by simp⟩
      refine bijective_mfderiv_of_comp_isLocalDiffeomorphAt (D.isLocalDiffeomorph x)
        (by simp : (∞ : WithTop ℕ∞) ≠ 0) ((hs _).mdifferentiableAt (by simp)) ?_
      have hD : ((D ∘ f) ∘ D.symm) ∘ D = D ∘ f := by
        funext z
        simp
      rw [hD, mfderiv_comp x ((D.contMDiff _).mdifferentiableAt (by simp))
        ((hf x).mdifferentiableAt (by simp))]
      exact ((D.isLocalDiffeomorph (f x)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
        (bijective_mfderiv_prodMk_fst hθ x)
    · rw [← D.image_boundary (by simp)] at hz ⊢
      obtain ⟨x, hx, rfl⟩ := hz
      refine ⟨f x, ?_, by simp⟩
      rw [ModelWithCorners.boundary_of_boundaryless_left] at hx ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [← (θ x.1).image_boundary (by simp)]
      exact mem_image_of_mem _ hx.2
  exact ⟨hloc.diffeomorphOfBijective hbij, fun q => rfl⟩

end SharedLemmasB
