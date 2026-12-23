/-
Tests for smoothly fibred classes.
-/
import Canon.Manifold3.FibersOverCircle.Sanity
import Canon.Manifold3.Models.Standard
import Canon.Manifold3.SmoothlyFibred

/-!
# Tests for `Manifold3.IsSmoothlyFibred`

* Link: on a compact oriented manifold a smoothly fibred class fibers over the circle in the sense
  of `Manifold3.FibersOverCircle`, with compact orientable surfaces as fibres.
* Properties: a class is smoothly fibred exactly when its inverse is; on a compact connected
  oriented manifold the trivial class is not.
* Non-example: no class of a manifold with a ball as a component is smoothly fibred.
* Examples: the projection class of the solid torus, with the disc as fibre, and that of the
  three-torus, with the torus as fibre; two three-tori, with disconnected fibres.
-/

namespace Manifold3.SmoothlyFibredSanity

open Bundle
open scoped Manifold ContDiff

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
  {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}

/-- Link.  On a compact oriented manifold a smoothly fibred class fibers over the circle with
compact orientable surfaces as fibres. -/
theorem fibersOverCircle [T2Space N] [CompactSpace N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (h : IsSmoothlyFibred φ) : FibersOverCircle φ :=
  let ⟨f, hf, hφ⟩ := h
  fibersOverCircle_of_smooth o f hf hφ

/-- Property.  The inverse of a smoothly fibred class is smoothly fibred: compose the bundle with
the conjugation of the circle. -/
theorem isSmoothlyFibred_inv (h : IsSmoothlyFibred φ) : IsSmoothlyFibred φ⁻¹ := by
  obtain ⟨f, hf, hφ⟩ := h
  refine ⟨f⁻¹, fun b => ?_, fun γ => ?_⟩
  · obtain ⟨F, i₁, i₂, i₃, e, hb, he, he'⟩ := hf b⁻¹
    refine ⟨F, i₁, i₂, i₃, e.homeomorphComp (Homeomorph.inv Circle), hb, ?_, ?_⟩
    · exact (ContMDiff.prodMk ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst) contMDiff_snd
        ).comp_contMDiffOn he
    · exact he'.comp (ContMDiff.prodMk ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst)
        contMDiff_snd).contMDiffOn fun p hp => hp
  · rw [Topology.windingNumber_map_continuousMap_inv, hφ γ]
    rfl

/-- Property.  A class is smoothly fibred exactly when its inverse is, so either generator of the
cohomology of the circle may be pulled back. -/
theorem isSmoothlyFibred_inv_iff : IsSmoothlyFibred φ⁻¹ ↔ IsSmoothlyFibred φ :=
  ⟨fun h => by simpa using isSmoothlyFibred_inv h, isSmoothlyFibred_inv⟩

/-- Property.  On a compact connected oriented manifold a smoothly fibred class is not trivial. -/
theorem ne_one [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (h : IsSmoothlyFibred φ) : φ ≠ 1 :=
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  (fibersOverCircle o h).ne_one

/-! ### The solid torus -/

/-- The projection of the solid torus to the circle. -/
noncomputable def angleMap : C(SolidTorus, Circle) :=
  ⟨SolidTorus.angle, SolidTorus.contMDiff_angle.continuous⟩

/-- The trivialisation of the projection over the whole circle. -/
noncomputable def solidTorusTrivialization :
    Trivialization (Manifold.ClosedBall 2) angleMap where
  toOpenPartialHomeomorph := SolidTorus.ofProd.symm.toHomeomorph.toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- Example.  The projection class of the solid torus is smoothly fibred. -/
theorem isSmoothlyFibred_solidTorus (x₀ : SolidTorus) :
    IsSmoothlyFibred ((Circle.windingNumber (angleMap x₀)).comp
      (FundamentalGroup.map angleMap x₀)) :=
  ⟨angleMap, fun b => ⟨Manifold.ClosedBall 2, inferInstance, inferInstance, inferInstance,
    solidTorusTrivialization, Set.mem_univ b, SolidTorus.ofProd.symm.contMDiff.contMDiffOn,
    SolidTorus.ofProd.contMDiff.contMDiffOn⟩, fun _ => rfl⟩

/-- Example.  The projection class of the three-torus is smoothly fibred. -/
theorem isSmoothlyFibred_threeTorus (x₀ : Manifold.ThreeTorusOverHalfSpace) :
    IsSmoothlyFibred ((Circle.windingNumber (Manifold.ThreeTorusOverHalfSpace.proj x₀)).comp
      (FundamentalGroup.map Manifold.ThreeTorusOverHalfSpace.proj x₀)) :=
  ⟨Manifold.ThreeTorusOverHalfSpace.proj, fun b => ⟨Manifold.TorusOverHalfSpace, inferInstance,
    inferInstance, inferInstance, Manifold.ThreeTorusOverHalfSpace.trivialization, Set.mem_univ b,
    Manifold.ThreeTorusOverHalfSpace.contMDiffOn_trivialization⟩, fun _ => rfl⟩

/-! ### Disconnected fibres -/

/-- The three-torus over the half-space. -/
abbrev Torus : Type := Manifold.ThreeTorusOverHalfSpace

/-- The projection of two three-tori to the circle. -/
noncomputable def sumMap : C(Torus ⊕ Torus, Circle) :=
  ⟨Sum.elim Manifold.ThreeTorusOverHalfSpace.proj Manifold.ThreeTorusOverHalfSpace.proj,
    Manifold.ThreeTorusOverHalfSpace.proj.continuous.sumElim
      Manifold.ThreeTorusOverHalfSpace.proj.continuous⟩

/-- The two three-tori as a product of the circle and two tori. -/
noncomputable def sumHomeomorph :
    Torus ⊕ Torus ≃ₜ Circle × (Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace) :=
  (Manifold.ThreeTorusOverHalfSpace.ofProd.symm.toHomeomorph.sumCongr Manifold.ThreeTorusOverHalfSpace.ofProd.symm.toHomeomorph).trans
    Homeomorph.prodSumDistrib.symm

/-- The trivialisation of this projection over the whole circle. -/
noncomputable def sumTrivialization :
    Trivialization (Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace) sumMap where
  toOpenPartialHomeomorph := sumHomeomorph.toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun x _ := by cases x <;> rfl

/-- The trivialisation of this projection is smooth in both directions. -/
theorem contMDiff_sumHomeomorph :
    ContMDiff (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ sumHomeomorph ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ sumHomeomorph.symm := by
  refine ⟨?_, ?_⟩
  · have h1 : ContMDiff (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ (Sum.elim
        (fun p => (((Manifold.ThreeTorusOverHalfSpace.ofProd.symm p).1,
          Sum.inl (Manifold.ThreeTorusOverHalfSpace.ofProd.symm p).2) :
            Circle × (Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace)))
        (fun p => ((Manifold.ThreeTorusOverHalfSpace.ofProd.symm p).1, Sum.inr (Manifold.ThreeTorusOverHalfSpace.ofProd.symm p).2))) :=
      ((contMDiff_fst.comp Manifold.ThreeTorusOverHalfSpace.ofProd.symm.contMDiff).prodMk
        (ContMDiff.inl.comp (contMDiff_snd.comp Manifold.ThreeTorusOverHalfSpace.ofProd.symm.contMDiff))).sumElim
      ((contMDiff_fst.comp Manifold.ThreeTorusOverHalfSpace.ofProd.symm.contMDiff).prodMk
        (ContMDiff.inr.comp (contMDiff_snd.comp Manifold.ThreeTorusOverHalfSpace.ofProd.symm.contMDiff)))
    convert h1 using 1
    funext p
    cases p <;> rfl
  · rintro ⟨z, x | x⟩
    · refine ((ContMDiff.inl.comp (Manifold.ThreeTorusOverHalfSpace.ofProd.contMDiff.comp
        (contMDiff_fst.prodMk ((contMDiff_id.sumElim contMDiff_id).comp
          contMDiff_snd)))).contMDiffAt (x := (z, Sum.inl x))).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_range_inl).preimage continuous_snd).mem_nhds
        (show (z, Sum.inl x).2 ∈ Set.range Sum.inl from ⟨x, rfl⟩)] with p hp
      obtain ⟨y, hy⟩ := hp
      obtain ⟨w, q⟩ := p
      subst hy
      rfl
    · refine ((ContMDiff.inr.comp (Manifold.ThreeTorusOverHalfSpace.ofProd.contMDiff.comp
        (contMDiff_fst.prodMk ((contMDiff_id.sumElim contMDiff_id).comp
          contMDiff_snd)))).contMDiffAt (x := (z, Sum.inr x))).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_range_inr).preimage continuous_snd).mem_nhds
        (show (z, Sum.inr x).2 ∈ Set.range Sum.inr from ⟨x, rfl⟩)] with p hp
      obtain ⟨y, hy⟩ := hp
      obtain ⟨w, q⟩ := p
      subst hy
      rfl

/-- Example.  The projection class of two three-tori is smoothly fibred, with two tori as
fibre: fibres need not be connected. -/
theorem isSmoothlyFibred_sum_threeTorus (x₀ : Torus ⊕ Torus) :
    IsSmoothlyFibred ((Circle.windingNumber (sumMap x₀)).comp (FundamentalGroup.map sumMap x₀)) :=
  ⟨sumMap, fun b => ⟨Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace, inferInstance, inferInstance,
    inferInstance, sumTrivialization, Set.mem_univ b, contMDiff_sumHomeomorph.1.contMDiffOn,
    contMDiff_sumHomeomorph.2.contMDiffOn⟩, fun _ => rfl⟩

/-- Non-example.  The trivial class of the three-torus is not smoothly fibred. -/
theorem not_isSmoothlyFibred_one_threeTorus (x₀ : Torus) :
    ¬ IsSmoothlyFibred (1 : FundamentalGroup Torus x₀ →* Multiplicative ℤ) :=
  fun h => by
    have : ConnectedSpace Torus :=
      Manifold.ThreeTorusOverHalfSpace.homeomorphProd.symm.surjective.connectedSpace
        Manifold.ThreeTorusOverHalfSpace.homeomorphProd.symm.continuous
    exact ne_one Manifold.ThreeTorusOverHalfSpace.orientation h rfl

/-- Non-example.  On two three-tori the trivial class is not smoothly fibred at a point of the
first, whatever the map does on the second. -/
theorem not_isSmoothlyFibred_one_sum_threeTorus (t : Torus) :
    ¬ IsSmoothlyFibred (1 : FundamentalGroup (Torus ⊕ Torus) (Sum.inl t) →* Multiplicative ℤ) := by
  rintro ⟨f, hf, hφ⟩
  have : LocallyPathConnectedSpace Torus :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) _
  have : ConnectedSpace Torus :=
    Manifold.ThreeTorusOverHalfSpace.homeomorphProd.symm.surjective.connectedSpace
      Manifold.ThreeTorusOverHalfSpace.homeomorphProd.symm.continuous
  have : PathConnectedSpace Torus := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let i : C(Torus, Torus ⊕ Torus) := ⟨Sum.inl, continuous_inl⟩
  obtain ⟨y₁, hy₁⟩ := Circle.exists_map_nhds_ne_of_map_eq_one (f.comp i) t fun γ => by
    refine (FundamentalGroup.map_comp_apply f i t γ).trans ?_
    exact (Circle.windingNumber_bijective _).1 ((hφ _).trans (map_one _).symm)
  obtain ⟨F, _, _, _, e, he, -, -⟩ := hf (f (Sum.inl y₁))
  refine hy₁ ?_
  have h := e.map_proj_nhds (e.mem_source.2 he)
  rw [← Topology.IsOpenEmbedding.inl.map_nhds_eq, Filter.map_map] at h
  exact h

/-- Non-example.  The trivial class of the solid torus is not smoothly fibred. -/
theorem not_isSmoothlyFibred_one (x₀ : SolidTorus) :
    ¬ IsSmoothlyFibred (1 : FundamentalGroup SolidTorus x₀ →* Multiplicative ℤ) :=
  fun h => ne_one SolidTorus.orientation h rfl

/-- Non-example.  A manifold with a ball as a component has no smoothly fibred class: on the ball
the bundle projection would lift to a real function, which has a maximum. -/
theorem not_isSmoothlyFibred_sum_closedBall {x₀ : SolidTorus ⊕ Manifold.ClosedBall 3}
    (φ : FundamentalGroup (SolidTorus ⊕ Manifold.ClosedBall 3) x₀ →* Multiplicative ℤ) :
    ¬ IsSmoothlyFibred φ := by
  rintro ⟨f, hf, -⟩
  have : ContractibleSpace (Manifold.ClosedBall 3) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (Manifold.ClosedBall 3) :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) _
  obtain ⟨y⟩ := (inferInstance : Nonempty (Manifold.ClosedBall 3))
  obtain ⟨y₁, hy₁⟩ := Circle.exists_map_nhds_ne_of_map_eq_one
    (f.comp ⟨Sum.inr, continuous_inr⟩) y fun γ => by rw [Subsingleton.elim γ 1, map_one]
  obtain ⟨F, _, _, _, e, he, -, -⟩ := hf (f (Sum.inr y₁))
  refine hy₁ ?_
  have h := e.map_proj_nhds (e.mem_source.2 he)
  rw [← Topology.IsOpenEmbedding.inr.map_nhds_eq, Filter.map_map] at h
  exact h

end Manifold3.SmoothlyFibredSanity
