/-
Surfaces given by two independent functions are transverse.
-/
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.Links3.Manifold.LevelSubmanifold
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Setting
import Canon.Published3.Manifold.TransverseSurfaces
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Transverse surfaces with global equations

The proof that torus decompositions are unique works with pairs of compact sets in the interior of a
3-manifold that are regular zero sets of two functions on the whole manifold, with independent
differentials at the common points.  The official transverse surfaces are submanifolds, which have
such equations only near each of their points.  The first notion is the second for two-sided
surfaces.

## Main results

* `Published3.Links.TransverseSurfaces.isTransverse_iff`: the two notions agree for two-sided
  surfaces.
-/

open Set Filter Topology Manifold
open scoped ContDiff

namespace Published3.Links.TransverseSurfaces

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A functional that is not zero is surjective. -/
theorem surjective_mfderiv {F : M → ℝ} {x : M} (h : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x ≠ 0) :
    Function.Surjective (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x) :=
  LinearMap.surjective (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x).toLinearMap) fun h0 => h (ContinuousLinearMap.coe_injective h0)

/-- A subset of the interior that is a regular zero set is a surface. -/
theorem exists_isEmbeddedSubmanifold {S U : Set M} {F : M → ℝ} (hi : S ⊆ (𝓡∂ 3).interior M)
    (hU : IsOpen U) (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F) (hSU : S = {x ∈ U | F x = 0})
    (hr : ∀ x ∈ S, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x ≠ 0) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S),
      IsEmbeddedSubmanifold (𝓡 2) (𝓡∂ 3) (Subtype.val : S → M) := by
  refine exists_isEmbeddedSubmanifold_of_equations (F := ℝ) (by simp) hi fun x hx =>
    ⟨F, ?_, surjective_mfderiv (hr x hx)⟩
  filter_upwards [hU.mem_nhds (hSU.le hx).1] with y hy
  exact ⟨hF.contMDiffAt, fun h => (hSU.le h).2, fun h => hSU.ge ⟨hy, h⟩⟩

/-- Two hyperplanes, of which the second one is not contained in the first one, span the space. -/
theorem ker_sup_ker_eq_top {V : Type*} [AddCommGroup V] [Module ℝ V] {f g : V →ₗ[ℝ] ℝ} {v : V}
    (hg : g v = 0) (hf : f v ≠ 0) : LinearMap.ker f ⊔ LinearMap.ker g = ⊤ := by
  refine eq_top_iff.2 fun w _ => Submodule.mem_sup.2 ⟨w - (f w / f v) • v, ?_, (f w / f v) • v, ?_,
    sub_add_cancel _ _⟩
  · simp [div_mul_cancel₀ _ hf]
  · simp [hg]

variable [T2Space M]

/-- A smooth function on a neighbourhood of a compact set agrees near the set with a smooth function
on the whole manifold. -/
theorem exists_contMDiff_eq_nhdsSet {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : M → ℝ} (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U) :
    ∃ F : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F ∧ ∀ᶠ x in 𝓝ˢ K, F x = f x := by
  obtain ⟨χ, hχ, hχU, h1⟩ : ∃ χ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ ∧ tsupport χ ⊆ U ∧
      ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
    refine hK.induction_on (p := fun s => ∃ χ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ ∧
      tsupport χ ⊆ U ∧ ∀ᶠ x in 𝓝ˢ s, χ x = 1) ?_ ?_ ?_ ?_
    · exact ⟨0, contMDiff_const, by simp, by simp⟩
    · rintro s t hst ⟨χ, hχ, hχU, h1⟩
      exact ⟨χ, hχ, hχU, h1.filter_mono (nhdsSet_mono hst)⟩
    · rintro s t ⟨χ, hχ, hχU, h1⟩ ⟨ψ, hψ, hψU, h2⟩
      refine ⟨fun x => χ x + (1 - χ x) * ψ x, hχ.add ((contMDiff_const.sub hχ).mul hψ),
        (closure_minimal (fun x hx => ?_) ((isClosed_tsupport χ).union
          (isClosed_tsupport ψ))).trans (union_subset hχU hψU), ?_⟩
      · by_contra hno
        rw [mem_union, not_or] at hno
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hno.1,
          image_eq_zero_of_notMem_tsupport hno.2])
      · rw [nhdsSet_union, eventually_sup]
        exact ⟨h1.mono fun x hx => by simp [hx], h2.mono fun x hx => by simp [hx]⟩
    · intro x hx
      obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) x).mem_iff.1
        (hU.mem_nhds (hKU hx))
      refine ⟨interior {y | φ y = 1}, mem_nhdsWithin_of_mem_nhds
        (interior_mem_nhds.2 φ.eventuallyEq_one), φ, φ.contMDiff, hφ, ?_⟩
      rw [isOpen_interior.nhdsSet_eq]
      exact interior_subset
  refine ⟨fun x => χ x * f x, contMDiff_of_tsupport fun x hx => ?_, h1.mono fun x hx => by
    simp [hx]⟩
  exact hχ.contMDiffAt.mul (hf.contMDiffAt (hU.mem_nhds (hχU (tsupport_mul_subset_left hx))))

/-- A compact two-sided surface is the regular zero set of a function on the whole manifold. -/
theorem exists_equation {S : Set M} (hS : IsCompact S)
    (h : Canon.IsSmoothTwoSidedSurface S) :
    ∃ (U : Set M) (F : M → ℝ), IsOpen U ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F ∧
      S = {x ∈ U | F x = 0} ∧ ∀ x ∈ S, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x ≠ 0 := by
  obtain ⟨-, U, f, hU, hf, hSU, hreg⟩ := h
  obtain ⟨F, hF, hFf⟩ := exists_contMDiff_eq_nhdsSet hS hU (fun x hx => (hSU.le hx).1) hf
  obtain ⟨V, hV, hSV, hVf⟩ := eventually_nhdsSet_iff_exists.1 hFf
  refine ⟨U ∩ V, F, hU.inter hV, hF, ?_, fun x hx h0 => ?_⟩
  · ext x
    refine ⟨fun hx => ⟨⟨(hSU.le hx).1, hSV hx⟩, (hVf x (hSV hx)).trans (hSU.le hx).2⟩, ?_⟩
    rintro ⟨⟨hxU, hxV⟩, hx0⟩
    exact hSU.ge ⟨hxU, (hVf x hxV).symm.trans hx0⟩
  · obtain ⟨v, -, hv⟩ := hreg x hx
    refine hv ?_
    have he : F =ᶠ[𝓝 x] f := eventually_of_mem (hV.mem_nhds (hSV hx)) hVf
    rw [← he.mfderiv_eq, h0]
    rfl

open NormalSurfaces.TorusUniqueness in
/-- **Transverse surfaces**: two sets are regular zero sets of functions on the whole 3-manifold
with independent differentials exactly when they are transverse closed surfaces in the official
sense and both are two-sided. -/
theorem isTransverse_iff {S B : Set M} :
    IsTransverse S B ↔ AreTransverseSurfaces (𝓡 2) (𝓡 2) (𝓡∂ 3) S B ∧
      Canon.IsSmoothTwoSidedSurface S ∧ Canon.IsSmoothTwoSidedSurface B := by
  constructor
  · intro h
    refine ⟨?_, h.isSmoothTwoSidedSurface, h.symm.isSmoothTwoSidedSurface⟩
    obtain ⟨hS, hB, hSi, hBi, U, V, F, G, hU, hV, hF, hG, hSU, hBV, hFr, hGr, hind⟩ := h
    obtain ⟨_, _, hSe⟩ := exists_isEmbeddedSubmanifold hSi hU hF hSU hFr
    obtain ⟨_, _, hBe⟩ := exists_isEmbeddedSubmanifold hBi hV hG hBV hGr
    refine ⟨hS, hB, hBi, ‹_›, ‹_›, ‹_›, ‹_›, hSe, hBe, ?_,
      ModelWithCorners.Boundaryless.boundary_eq_empty, ?_⟩
    · refine Eq.trans ?_ ModelWithCorners.Boundaryless.boundary_eq_empty.symm
      exact Subtype.preimage_coe_eq_empty.2
        ((𝓡∂ 3).disjoint_interior_boundary.mono_left hSi).inter_eq
    · rw [FurtherTheory.transverse_iff_range_sup_eq_top]
      rintro ⟨x, hxS⟩ ⟨_, hxB⟩ rfl
      obtain ⟨v, hv, hv'⟩ := hind x ⟨hxS, hxB⟩
      rw [range_mfderiv_subtypeVal_eq_ker (by simp) hSe (hF.mdifferentiableAt (by simp))
          (.of_forall fun y hy => (hSU.le hy).2) (surjective_mfderiv (hFr x hxS)),
        range_mfderiv_subtypeVal_eq_ker (by simp) hBe (hG.mdifferentiableAt (by simp))
          (.of_forall fun y hy => (hBV.le hy).2) (surjective_mfderiv (hGr x hxB))]
      exact ker_sup_ker_eq_top hv hv'
  · rintro ⟨⟨hSc, hBc, hBi, _, _, _, _, hSe, hBe, hSb, -, ht⟩, hS, hB⟩
    obtain ⟨U, F, hU, hF, hSU, hFr⟩ := exists_equation hSc hS
    obtain ⟨V, G, hV, hG, hBV, hGr⟩ := exists_equation hBc hB
    have h0 := hSb.trans ModelWithCorners.Boundaryless.boundary_eq_empty
    refine ⟨hSc, hBc, fun x hx => ?_, hBi, U, V, F, G, hU, hV, hF, hG, hSU, hBV, hFr, hGr,
      fun x hx => ?_⟩
    · rw [← ModelWithCorners.compl_boundary]
      exact fun hb => (Subtype.preimage_coe_eq_empty.1 h0).subset ⟨hx, hb⟩
    · by_contra! h0
      rw [FurtherTheory.transverse_iff_range_sup_eq_top] at ht
      have h1 := ht ⟨x, hx.1⟩ ⟨x, hx.2⟩ rfl
      have h2 := range_mfderiv_subtypeVal_le_ker hSe (x := ⟨x, hx.1⟩) (f := F)
        (hF.mdifferentiableAt (by simp)) (.of_forall fun y hy => (hSU.le hy).2)
      have h3 := range_mfderiv_subtypeVal_le_ker hBe (x := ⟨x, hx.2⟩) (f := G)
        (hG.mdifferentiableAt (by simp)) (.of_forall fun y hy => (hBV.le hy).2)
      have h4 := h1.ge.trans (sup_le h2 (h3.trans h0))
      exact hFr x hx.1 (ContinuousLinearMap.ext fun v => h4 (Submodule.mem_top (x := v)))

end Published3.Links.TransverseSurfaces
