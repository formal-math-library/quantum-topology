/-
The smooth chains of a manifold with boundary and those of simplices smooth on the closed simplex.
-/
import Canon.Lemmas.Manifold.CornerSimplices.FlatteningHomotopy

/-!
# Homology of manifolds with boundary from two kinds of smooth simplices

A smooth simplex of a manifold with boundary may be a map that extends to a smooth map of an open
set, or a map that is smooth on the closed standard simplex.  The second kind is larger: such a
simplex may leave the boundary transversally.  The inclusion of the chains of the first kind in
those of the second is a chain homotopy equivalence, with the flattening of simplices for inverse.
So it induces isomorphisms of all homology and cohomology groups.

## Main definitions

* `Manifold.DeRhamPeriods.closedSmoothChainComplex I M`: the complex of the larger chains.
* `Manifold.DeRhamPeriods.inclClosedSmoothChains I M`: the inclusion of the smooth chains.

## Main results

* `Manifold.DeRhamPeriods.exists_homotopyEquiv_hom_eq_incl`: it is a homotopy equivalence.
-/

open CategoryTheory Finsupp SingularSubdivision
open scoped ContDiff Manifold

universe u

noncomputable section

/-- A homotopy between maps of chain complexes of modules, from linear maps that raise the degree by
one. -/
def ChainComplex.homotopyOfLinearMap {R : Type*} [Ring R] {C D : ChainComplex (ModuleCat.{u} R) ℕ}
    {f g : C ⟶ D} (h : ∀ k, C.X k →ₗ[R] D.X (k + 1))
    (h₀ : ∀ x, (D.d 1 0).hom (h 0 x) = (f.f 0).hom x - (g.f 0).hom x)
    (h₁ : ∀ k x, (D.d (k + 2) (k + 1)).hom (h (k + 1) x) + h k ((C.d (k + 1) k).hom x) =
      (f.f (k + 1)).hom x - (g.f (k + 1)).hom x) : Homotopy f g where
  hom i j := if hij : i + 1 = j then ModuleCat.ofHom (h i) ≫ eqToHom (by rw [hij]) else 0
  zero _ _ hij := dif_neg hij
  comm i := by
    ext x
    rw [Homotopy.prevD_chainComplex]
    cases i with
    | zero => simp [h₀]
    | succ k =>
      rw [Homotopy.dNext_succ_chainComplex]
      simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, ModuleCat.hom_add, ModuleCat.hom_comp,
        ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply]
      rw [add_comm (h k _), h₁, sub_add_cancel]

namespace Manifold.DeRhamPeriods

/-- The homotopy from a chain of points to its flattening. -/
theorem sbdry_flattenHomotopy_zero {X : Type*} [TopologicalSpace X] (c : SChain X 0) :
    sbdry X 0 (flattenHomotopy X 0 c) = flattenChain X 0 c - c := by
  classical
  rw [flattenChain_zero, sub_self, ← (flattenHomotopy X 0 c).sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  obtain ⟨σ, -, φ, -, rfl⟩ := exists_comp_of_mem_support_flattenHomotopy hτ
  rw [← smul_single_one, map_smul, sbdry_single, Fin.sum_univ_two, ContinuousMap.comp_assoc,
    ContinuousMap.comp_assoc, Subsingleton.elim (φ.comp (face 0 0)) (φ.comp (face 0 1))]
  simp

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M] (k : ℕ)

/-- The boundary of the chains of simplices that are smooth on the closed standard simplex. -/
def closedSmoothBoundary : closedSmoothChains I M (k + 1) →ₗ[ℤ] closedSmoothChains I M k :=
  (sbdry M k).restrict fun _ => sbdry_mem_closedSmoothChains

/-- The chain complex of the simplices that are smooth on the closed standard simplex. -/
def closedSmoothChainComplex : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (closedSmoothChains I M k))
    (fun k => ModuleCat.ofHom (closedSmoothBoundary I M k))
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (sbdry_sbdry c.1))

/-- The differential is the boundary. -/
theorem closedSmoothChainComplex_d :
    (closedSmoothChainComplex I M).d (k + 1) k = ModuleCat.ofHom (closedSmoothBoundary I M k) :=
  ChainComplex.of_d (fun k => ModuleCat.of ℤ (closedSmoothChains I M k))
    (fun k => ModuleCat.ofHom (closedSmoothBoundary I M k)) k

/-- The smooth chains, as chains of simplices that are smooth on the closed standard simplex. -/
def smoothToClosed : (SmoothSimplex I M k →₀ ℤ) →ₗ[ℤ] closedSmoothChains I M k :=
  (toSChain k).codRestrict _ fun c => smoothChains_le_closedSmoothChains (toSChain_mem c)

/-- The smooth chains, as chains of continuous maps. -/
def smoothChainsEquiv : (SmoothSimplex I M k →₀ ℤ) ≃ₗ[ℤ] smoothChains I M k :=
  LinearEquiv.ofBijective ((toSChain k).codRestrict _ toSChain_mem)
    ⟨fun _ _ h => toSChain_injective (congrArg Subtype.val h),
      fun c => (exists_toSChain_eq c.2).imp fun _ h => Subtype.ext h⟩

/-- The flattening of a chain of simplices that are smooth on the closed standard simplex, as a
smooth chain. -/
def closedToSmooth : closedSmoothChains I M k →ₗ[ℤ] SmoothSimplex I M k →₀ ℤ :=
  (smoothChainsEquiv I M k).symm.toLinearMap ∘ₗ
    (flattenChain M k).restrict fun _ => flattenChain_mem_smoothChains

/-- The homotopy from a smooth chain to its flattening. -/
def smoothFlattenHomotopy : (SmoothSimplex I M k →₀ ℤ) →ₗ[ℤ] SmoothSimplex I M (k + 1) →₀ ℤ :=
  (smoothChainsEquiv I M (k + 1)).symm.toLinearMap ∘ₗ
    (flattenHomotopy M k).restrict (fun _ => flattenHomotopy_mem_smoothChains) ∘ₗ
      (smoothChainsEquiv I M k).toLinearMap

/-- The homotopy from a chain of simplices that are smooth on the closed standard simplex to its
flattening. -/
def closedFlattenHomotopy : closedSmoothChains I M k →ₗ[ℤ] closedSmoothChains I M (k + 1) :=
  (flattenHomotopy M k).restrict fun _ => flattenHomotopy_mem_closedSmoothChains

variable {I M k}

/-- The flattening of a chain, as a chain of continuous maps. -/
theorem toSChain_closedToSmooth (c : closedSmoothChains I M k) :
    toSChain k (closedToSmooth I M k c) = flattenChain M k c :=
  congrArg Subtype.val ((smoothChainsEquiv I M k).apply_symm_apply _)

/-- The homotopy from a smooth chain to its flattening, as a chain of continuous maps. -/
theorem toSChain_smoothFlattenHomotopy (c : SmoothSimplex I M k →₀ ℤ) :
    toSChain (k + 1) (smoothFlattenHomotopy I M k c) = flattenHomotopy M k (toSChain k c) :=
  congrArg Subtype.val ((smoothChainsEquiv I M (k + 1)).apply_symm_apply _)

/-- The homotopy from a chain to its flattening, for simplices that are smooth on the closed
simplex. -/
theorem closedSmoothBoundary_closedFlattenHomotopy (c : closedSmoothChains I M (k + 1)) :
    closedSmoothBoundary I M (k + 1) (closedFlattenHomotopy I M (k + 1) c) +
      closedFlattenHomotopy I M k (closedSmoothBoundary I M k c) =
        smoothToClosed I M (k + 1) (closedToSmooth I M (k + 1) c) - c :=
  Subtype.ext ((sbdry_flattenHomotopy c.1).trans
    (congrArg (· - c.1) (toSChain_closedToSmooth c).symm))

variable [IsManifold I ∞ M]

/-- The inclusion of the smooth chains commutes with the boundary. -/
theorem closedSmoothBoundary_smoothToClosed (c : SmoothSimplex I M (k + 1) →₀ ℤ) :
    closedSmoothBoundary I M k (smoothToClosed I M (k + 1) c) =
      smoothToClosed I M k (chainBoundary k c) :=
  Subtype.ext (sbdry_toSChain c)

/-- The flattening commutes with the boundary. -/
theorem chainBoundary_closedToSmooth (c : closedSmoothChains I M (k + 1)) :
    chainBoundary k (closedToSmooth I M (k + 1) c) =
      closedToSmooth I M k (closedSmoothBoundary I M k c) :=
  toSChain_injective (by
    rw [← sbdry_toSChain, toSChain_closedToSmooth, toSChain_closedToSmooth, sbdry_flattenChain]
    rfl)

/-- The homotopy from a smooth chain to its flattening. -/
theorem chainBoundary_smoothFlattenHomotopy (c : SmoothSimplex I M (k + 1) →₀ ℤ) :
    chainBoundary (k + 1) (smoothFlattenHomotopy I M (k + 1) c) +
      smoothFlattenHomotopy I M k (chainBoundary k c) =
        closedToSmooth I M (k + 1) (smoothToClosed I M (k + 1) c) - c :=
  toSChain_injective (by
    rw [map_add, map_sub, ← sbdry_toSChain, toSChain_smoothFlattenHomotopy,
      toSChain_smoothFlattenHomotopy, toSChain_closedToSmooth, ← sbdry_toSChain]
    exact sbdry_flattenHomotopy _)

variable (I M)

/-- The inclusion of the smooth chains in those of the simplices that are smooth on the closed
standard simplex. -/
def inclClosedSmoothChains : smoothSingularChainComplex I M ⟶ closedSmoothChainComplex I M :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (smoothToClosed I M k)) fun k => by
    rw [closedSmoothChainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext closedSmoothBoundary_smoothToClosed)

/-- The flattening of the chains of simplices that are smooth on the closed standard simplex. -/
def flattenClosedSmoothChains : closedSmoothChainComplex I M ⟶ smoothSingularChainComplex I M :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (closedToSmooth I M k)) fun k => by
    rw [closedSmoothChainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext chainBoundary_closedToSmooth)

/-- **Smooth simplices of manifolds with boundary**: the inclusion of the chains of the simplices
that extend to smooth maps of open sets in those of the simplices that are smooth on the closed
standard simplex is a chain homotopy equivalence. -/
theorem exists_homotopyEquiv_hom_eq_incl :
    ∃ e : HomotopyEquiv (smoothSingularChainComplex I M) (closedSmoothChainComplex I M),
      e.hom = inclClosedSmoothChains I M := by
  refine ⟨⟨inclClosedSmoothChains I M, flattenClosedSmoothChains I M,
    ChainComplex.homotopyOfLinearMap (smoothFlattenHomotopy I M)
      (fun c => toSChain_injective ?_) fun _ => chainBoundary_smoothFlattenHomotopy,
    ChainComplex.homotopyOfLinearMap (closedFlattenHomotopy I M) (fun c => ?_) fun k c => ?_⟩, rfl⟩
  · refine (sbdry_toSChain _).symm.trans ((congrArg (sbdry M 0)
      (toSChain_smoothFlattenHomotopy c)).trans ((sbdry_flattenHomotopy_zero _).trans ?_))
    exact (congrArg (· - toSChain 0 c)
      (toSChain_closedToSmooth (smoothToClosed I M 0 c)).symm).trans (map_sub (toSChain 0) _ _).symm
  · rw [closedSmoothChainComplex_d]
    exact Subtype.ext ((sbdry_flattenHomotopy_zero c.1).trans
      (congrArg (· - c.1) (toSChain_closedToSmooth c).symm))
  · rw [closedSmoothChainComplex_d, closedSmoothChainComplex_d]
    exact closedSmoothBoundary_closedFlattenHomotopy c

end Manifold.DeRhamPeriods
