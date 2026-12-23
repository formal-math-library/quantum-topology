/-
The relative class of cells of a collar that have the local class of a chain at a point.
-/
import Canon.Lemmas.ExtendedBloch.CuspDegree
import Canon.Lemmas.Ptolemy.CuspBalls

/-!
# The relative class of cells

Let cells of the cover completed at the cusps of a collar cancel in pairs on their faces up to the
action, and let a chain of the manifold over the interior, with boundary in the open collar, have
the image of the cells near a point outside the collar, up to a boundary. Then every invariant of
relative classes takes the same value on the chain and on the cells.

Route: detection of relative cycles at one point outside the ends.

## Main results

* `Ptolemy.Collar.eq_value_of_local`: the value of the cells is that of the chain.
-/

noncomputable section

open Set Topology Finsupp SingularSubdivision CuspChains
open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [ConnectedSpace M] {x₀ : M}

/-- The projection of the cover over the interior to the manifold. -/
def cuspCoverProj (x₀ : M) : C(CuspCover x₀, M) :=
  ⟨fun z => z.1.proj, (isCoveringMap_coverProj x₀).continuous.comp continuous_subtype_val⟩

variable [T2Space M] [CompactSpace M]

/-- **The value of cells is that of a chain with their local class.** -/
theorem Collar.eq_value_of_local (k : Collar M) {ι : Type v} [Fintype ι]
    (σ : ι → C(Splx 3, (k.ballSystem x₀).Hat)) (ε : ι → ℤ) (z : SChain (CuspCover x₀) 3)
    (hz : ∀ τ ∈ (sbdry M 2 (push (cuspCoverProj x₀) 3 z)).support, range τ ⊆ k.nhd)
    {x : M} (hxB : x ∉ (𝓡∂ 3).boundary M) (hx : x ∉ k.nhd)
    (hloc : ∃ (b : SChain (BoundaryCollapse M) 4) (e : SChain (BoundaryCollapse M) 3),
      push ⟨Quot.mk _, continuous_quot_mk⟩ 3 (push (cuspCoverProj x₀) 3 z) -
          ∑ j, single ((k.hatProj x₀).comp (σ j)) (ε j) = sbdry (BoundaryCollapse M) 3 b + e ∧
        ∀ τ ∈ e.support, (Quot.mk _ x : BoundaryCollapse M) ∉ range τ)
    {A : Type*} [AddCommGroup A] (W : SChain ↥((𝓡∂ 3).boundary M)ᶜ 3 →ₗ[ℤ] A)
    (hWe : ∀ c : SChain ↥((𝓡∂ 3).boundary M)ᶜ 3,
      (∀ τ ∈ c.support, range τ ⊆ (k.ballSystem x₀).ends (cuspProj x₀)) → W c = 0)
    (hWb : ∀ b : SChain ↥((𝓡∂ 3).boundary M)ᶜ 4, W (sbdry _ 3 b) = 0)
    (hc : mapDomain (Quotient.mk'' : C(Splx 2, (k.ballSystem x₀).Hat) →
        MulAction.orbitRel.Quotient (FundamentalGroup M x₀) C(Splx 2, (k.ballSystem x₀).Hat))
          (sbdry _ 2 (∑ j, single (σ j) (ε j))) = 0) :
    W (push (cuspProj x₀) 3 z) = W ((k.ballSystem x₀).project (cuspProj x₀) 3
      ((k.ballSystem x₀).toRelative 3 (∑ j, single (σ j) (ε j)))) := by
  classical
  have := t1Space_boundaryCollapse (M := M)
  let inc : C(↥((𝓡∂ 3).boundary M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hp : push (cuspCoverProj x₀) 3 z = push inc 3 (push (cuspProj x₀) 3 z) := by
    suffices h : push (cuspCoverProj x₀) 3 = push inc 3 ∘ₗ push (cuspProj x₀) 3 from
      LinearMap.congr_fun h z
    exact schain_hom_ext fun f => by simp [push_single]; rfl
  obtain ⟨b, e, hbe, he⟩ := hloc
  refine (k.ballSystem x₀).eq_value_of_local (cuspProj x₀) (k.hatProj x₀) (j := toCollapse M)
    (x := ⟨x, hxB⟩) hWe hWb cuspProj_eq_iff k.hatProj_smul isOpenEmbedding_toCollapse
    (fun _ => rfl) cuspCone_notMem_range (fun h => hx (k.mem_ends_iff.1 h))
    (fun w hw hw' => k.exists_eq_add_of_local (fun h => hx (k.mem_ends_iff.1 h)) w hw hw')
    _ _ hc (fun τ hτ => ?_) b e he ?_
  · rintro _ ⟨t, rfl⟩
    refine k.mem_ends_iff.2 (hz (inc.comp τ) ?_ ⟨t, rfl⟩)
    rw [hp, ← push_sbdry, Finsupp.mem_support_iff]
    have hinj : Function.Injective fun f : C(Splx 2, ↥((𝓡∂ 3).boundary M)ᶜ) => inc.comp f :=
      fun f f' h => ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h t)
    rw [push, lmapDomain_apply, mapDomain_apply hinj]
    exact Finsupp.mem_support_iff.1 hτ
  · have hq : push ⟨Quot.mk _, continuous_quot_mk⟩ 3 ∘ₗ push inc 3 = push (toCollapse M) 3 :=
      schain_hom_ext fun f => by simp [push_single]; rfl
    rw [hp, ← LinearMap.comp_apply, hq] at hbe
    rw [map_sum]
    simp only [push_single]
    exact hbe

end Ptolemy

end
