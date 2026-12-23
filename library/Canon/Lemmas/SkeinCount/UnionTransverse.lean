/-
The union of two curves: transversality and model pieces.
-/
import Canon.Geometry.SkeinCount.Models
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.RiemannSurface.Bordered

/-!
# Transversality and pieces of a union

Two maps of compact Riemann surfaces without nodes give one of the disjoint union. If both are
transverse to a brane, then so is the union. If the part of each in a chart is a model curve, then
that of the union is the pair of them.

## Main definitions and results

* `SkeinsOnBranes.NodalMap.union`: the union.
* `SkeinsOnBranes.NodalMap.IsTransverse.union`, `SkeinsOnBranes.NodalMap.IsModelPiece.union`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- **The union** of two maps, without nodes. -/
abbrev union (u v : NodalMap E X) : NodalMap E X where
  carrier := u.carrier ⊕ v.carrier
  orientation := u.orientation.sum v.orientation
  orientation_eq p := p.rec u.orientation_eq v.orientation_eq
  toFun := Sum.elim u.toFun v.toFun
  contMDiff_toFun := u.contMDiff_toFun.sumElim v.contMDiff_toFun
  nodes := ∅
  isNodeSet := isNodeSet_empty _

/-- The boundary of a union is mapped where those of the two maps are. -/
theorem mapsTo_boundary_union {u v : NodalMap E X} {L : Set X}
    (hu : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) L)
    (hv : MapsTo v.toFun ((𝓡∂ 2).boundary v.carrier) L) :
    MapsTo (u.union v).toFun ((𝓡∂ 2).boundary (u.union v).carrier) L := by
  intro p hp
  change p ∈ (𝓡∂ 2).boundary (u.carrier ⊕ v.carrier) at hp
  rw [ModelWithCorners.boundary_disjointUnion] at hp
  obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hp
  exacts [hu hq, hv hq]

/-- The derivatives of a union are those of the two maps. -/
theorem mfderiv_union (u v : NodalMap E X) (p : u.carrier ⊕ v.carrier) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Sum.elim u.toFun v.toFun) p : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) =
      p.elim (fun p => mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)
        fun p => mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun p := by
  rcases p with p | p
  exacts [(Manifold.mfderiv_comp_inl _ p).symm, (Manifold.mfderiv_comp_inr _ p).symm]

/-- The pieces of two curves are those of their union. -/
theorem IsModelPiece.union {u v : NodalMap E X} {U : Set X} {Φ : X → Fin 3 → ℂ} {D : Set ℂ}
    {f : Bool → ℂ → Fin 3 → ℂ} (hu : u.IsModelPiece U Φ D fun _ : Unit => f false)
    (hv : v.IsModelPiece U Φ D fun _ : Unit => f true) : (u.union v).IsModelPiece U Φ D f := by
  obtain ⟨ψ, hψ, hψU, hψ'⟩ := hu
  obtain ⟨χ, hχ, hχU, hχ'⟩ := hv
  have h1 (g : Unit → ℂ → u.carrier) : ⋃ i, g i '' D = g () '' D := by
    ext
    simp only [mem_iUnion, Unique.exists_iff]
  have h2 (g : Unit → ℂ → v.carrier) : ⋃ i, g i '' D = g () '' D := by
    ext
    simp only [mem_iUnion, Unique.exists_iff]
  rw [h1] at hψU
  rw [h2] at hχU
  let η : Bool → ℂ → u.carrier ⊕ v.carrier :=
    fun b z => bif b then Sum.inr (χ () z) else Sum.inl (ψ () z)
  refine ⟨η, ?_, ?_, fun b => ?_⟩
  · rintro ⟨b, z⟩ hz ⟨c, w⟩ hw h
    rcases b with _ | _ <;> rcases c with _ | _ <;> simp [η] at h
    · exact congrArg (Prod.mk false) (Prod.ext_iff.1 (@hψ ((), z) hz ((), w) hw h)).2
    · exact congrArg (Prod.mk true) (Prod.ext_iff.1 (@hχ ((), z) hz ((), w) hw h)).2
  · ext p
    rw [mem_iUnion, Bool.exists_bool]
    rcases p with p | p
    · refine Iff.trans ?_ (Set.ext_iff.1 hψU p)
      simp [η]
    · refine Iff.trans ?_ (Set.ext_iff.1 hχU p)
      simp [η]
  · rcases b with _ | _
    · obtain ⟨h1, h2, h3⟩ := hψ' ()
      refine ⟨ContMDiff.inl.comp_contMDiffOn h1, h2, fun z hz => ?_⟩
      have h4 : chartAt (EuclideanHalfSpace 2) (η false z) ∘ η false =
          chartAt (EuclideanHalfSpace 2) (ψ () z) ∘ ψ () := by
        funext y
        simp [η, ChartedSpace.sum_chartAt_inl, Sum.inl_injective.extend_apply]
      rw [h4]
      exact h3 z hz
    · obtain ⟨h1, h2, h3⟩ := hχ' ()
      refine ⟨ContMDiff.inr.comp_contMDiffOn h1, h2, fun z hz => ?_⟩
      have h4 : chartAt (EuclideanHalfSpace 2) (η true z) ∘ η true =
          chartAt (EuclideanHalfSpace 2) (χ () z) ∘ χ () := by
        funext y
        simp [η, ChartedSpace.sum_chartAt_inr, Sum.inr_injective.extend_apply]
      rw [h4]
      exact h3 z hz

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ}

/-- The union of two transverse curves is transverse. -/
theorem IsTransverse.union {u v : NodalMap E X} (hu : u.IsTransverse B s)
    (hv : v.IsTransverse B s) :
    (u.union v).IsTransverse B s := by
  have hd := mfderiv_union u v
  have hs (w : B.Chain) (p : u.carrier ⊕ v.carrier) :
      Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (Sum.elim u.toFun v.toFun) (B.chainMap s) p w =
        p.elim (fun p => Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s) p w)
          fun p => Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) v.toFun (B.chainMap s) p w := by
    have h := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => LinearMap.coprod L.toLinearMap
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w : EuclideanSpace ℝ (Fin 4) →L[ℝ] E).toLinearMap)
      (hd p)
    rcases p with p | p <;> exact h
  refine ⟨mapsTo_boundary_union hu.1 hv.1, fun p hp => ?_, fun p hp => ?_⟩
  · have hp' := hp.1
    change p ∈ (𝓡∂ 2).boundary (u.carrier ⊕ v.carrier) at hp'
    rw [ModelWithCorners.boundary_disjointUnion] at hp'
    obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hp'
    · have h := hu.2.1 q ⟨hq, notMem_empty _⟩
      simp only [partialDeriv] at h ⊢
      rw [show mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (u.union v).toFun (Sum.inl q) = _ from hd (Sum.inl q)]
      exact h
    · have h := hv.2.1 q ⟨hq, notMem_empty _⟩
      simp only [partialDeriv] at h ⊢
      rw [show mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (u.union v).toFun (Sum.inr q) = _ from hd (Sum.inr q)]
      exact h
  · have hp' := hp.1
    change p ∈ (𝓡∂ 2).interior (u.carrier ⊕ v.carrier) at hp'
    rw [ModelWithCorners.interior_disjointUnion] at hp'
    obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hp'
    · exact (hu.2.2 q ⟨hq, notMem_empty _⟩).imp_right fun h w hw => (hs w (Sum.inl q)).symm ▸ h w hw
    · exact (hv.2.2 q ⟨hq, notMem_empty _⟩).imp_right fun h w hw => (hs w (Sum.inr q)).symm ▸ h w hw

end SkeinsOnBranes.NodalMap
