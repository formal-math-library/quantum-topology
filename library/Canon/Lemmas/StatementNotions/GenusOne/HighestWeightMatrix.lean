/-
Representations with a given highest weight, as matrices.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Frame
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight

/-!
# Matrices of a given highest weight

An irreducible representation of a reductive group has a basis of weight vectors that begins with
the highest one.  The coefficients in each row are linearly independent functions on the group.

## Main results

* `FDComod.injective_coeffMap`: irreducible comodules embed into the coalgebra.
* `RootPairing.Base.WeightRep.IsSimple.toLinearMap_lt`: the other weights are lower.
* `StatementNotions.GenusOne.exists_comatrix_of_dominant`: the matrix of a dominant weight.
-/

noncomputable section

open CategoryTheory HopfAlgebra

universe u

/-- A nonzero linear form embeds an irreducible comodule into the coalgebra. -/
theorem FDComod.injective_coeffMap {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    [Coalgebra k A] {M : FDComod k A} [Simple M] {ξ : M →ₗ[k] k} (hξ : ξ ≠ 0) :
    Function.Injective (coeffMap M ξ) := by
  refine LinearMap.ker_eq_bot.1 ((eq_bot_or_eq_top_of_simple M _ fun ψ w hw => ?_).resolve_right
    fun h => hξ (LinearMap.ext fun v => ?_))
  · rw [LinearMap.mem_ker, coeffMap_act, LinearMap.mem_ker.1 hw, map_zero]
  · rw [← counit_coeffMap, LinearMap.mem_ker.1 (h ▸ Submodule.mem_top : v ∈ _), map_zero,
      LinearMap.zero_apply]

/-- The weights of an irreducible representation other than the highest one are lower, measured by
any positive functional. -/
theorem RootPairing.Base.WeightRep.IsSimple.toLinearMap_lt {ι X Y k V : Type*} [AddCommGroup X]
    [AddCommGroup Y] {P : RootDatum ι X Y} [Field k] {b : P.Base} [AddCommGroup V] [Module k V]
    {ρ : WeightRep k b V} (hρ : ρ.IsSimple) {μ ν : X} {v : V} (hv : ρ.IsSingular μ v) (hv0 : v ≠ 0)
    (hν : ρ.wt ν ≠ ⊥) (hne : ν ≠ μ) {r : Y} (hr : ∀ i ∈ b.support, 0 < P.root' i r) :
    P.toLinearMap ν r < P.toLinearMap μ r := by
  classical
  by_contra! hle
  have hw : ∀ w, w = [] ∨ 0 < P.toLinearMap (b.rootSum w) r := by
    intro w
    induction w with
    | nil => exact .inl rfl
    | cons i w ih =>
      have h := hr i i.2
      rw [Base.rootSum_cons, map_add, LinearMap.add_apply]
      obtain rfl | ih := ih
      · exact .inr (by simpa using h)
      · exact .inr (add_pos h ih)
  refine hν ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  have h : ρ.lowerSpan v ≤ LinearMap.ker (ρ.component ν) := Submodule.span_le.2 (by
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ρ.component_apply_of_mem ν (ρ.lowerVec_mem hv.mem w),
      if_neg]
    rintro rfl
    obtain rfl | h := hw w
    · simp at hne
    · rw [map_sub, LinearMap.sub_apply] at hle
      linarith)
  rw [hρ.lowerSpan_eq_top hv hv0] at h
  have h1 := LinearMap.mem_ker.1 (h (Submodule.mem_top (x := x)))
  rwa [ρ.component_apply_of_mem ν hx, if_pos rfl] at h1

namespace StatementNotions.GenusOne

/-- Every dominant weight is the highest weight of a representation in which the entries of each row
are independent. -/
theorem exists_comatrix_of_dominant {k H ι X Y : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [Finite ι] [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {P : RootDatum ι X Y} [P.IsReduced]
    (F : RootDecomposition φ P) {b : P.Base} {r : Y} (hr : ∀ i, b.IsPos i → 0 < P.root' i r) {μ : X}
    (hμ : ∀ i ∈ b.support, 0 ≤ P.coroot' i μ) :
    ∃ (d : ℕ) (c : Fin d → Fin d → H) (χ : Fin d → X) (i₀ : Fin d),
      FDComod.IsComatrix (k := k) c ∧
      (∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) ∧ χ i₀ = μ ∧
      (∀ i ≠ i₀, P.toLinearMap (χ i) r < P.toLinearMap μ r) ∧ ∀ i, LinearIndependent k (c i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨T, -, -⟩ := F.exists_triangularFrame b (fun i => F.rootVec i)
    (fun i l => F.lie_torus l i) fun i => F.rootVec_ne_zero i
  obtain ⟨M, hM, v, hv, hv0⟩ := TriangularFrame.exists_simple_of_dominant (F := T) hμ
  have hS := (TriangularFrame.simple_iff_isSimple (F := T)).1 hM
  -- a basis of weight vectors
  obtain ⟨d, e, χ, he⟩ : ∃ (d : ℕ) (e : Module.Basis (Fin d) k M) (χ : Fin d → X),
      ∀ i, e i ∈ FDComod.weightSpace φ M (χ i) := by
    have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (FDComod.iSupIndep_weightSpace φ M) (FDComod.iSup_weightSpace φ M)
    let e := h.collectedBasis fun χ => Module.finBasis k (FDComod.weightSpace φ M χ)
    have := Module.Finite.finite_basis e
    refine ⟨_, e.reindex (Finite.equivFin _), fun i => ((Finite.equivFin _).symm i).1, fun i => ?_⟩
    rw [Module.Basis.reindex_apply]
    exact h.collectedBasis_mem _ _
  have hc (i j) : φ (FDComod.coeff M e i j) =
      if i = j then AddMonoidAlgebra.single (χ i) 1 else 0 := by
    have h := he j
    rw [FDComod.mem_weightSpace, FDComod.coact_basis M e] at h
    have h1 := congrArg (FDComod.coordTensor e (AddMonoidAlgebra k X) i) h
    simp only [map_sum, LinearMap.lTensor_tmul, FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h1
    refine h1.trans ?_
    split_ifs with hij
    exacts [hij ▸ rfl, rfl]
  -- the highest weight occurs once
  have hline (i) (hi : χ i = μ) : ∃ t : k, t • v = e i := by
    obtain h | ⟨-, h⟩ := RootPairing.Base.WeightRep.lowerSpan_component hv.mem le_rfl
      (hS.lowerSpan_eq_top hv hv0 ▸ Submodule.mem_top) (hi ▸ he i)
    exacts [(e.ne_zero i h).elim, Submodule.mem_span_singleton.1 h]
  obtain ⟨i₀, hi₀⟩ : ∃ i, χ i = μ := by
    by_contra! h
    have h1 : (⊤ : Submodule k M) ≤ ⨆ (ν : X) (_ : ν ≠ μ), FDComod.weightSpace φ M ν := by
      rw [← e.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (h i) (he i))
    exact hv0 ((FDComod.iSupIndep_weightSpace φ M μ).le_bot ⟨hv.mem, h1 Submodule.mem_top⟩)
  refine ⟨d, FDComod.coeff M e, χ, i₀, FDComod.isComatrix_coeff M e, hc, hi₀, fun i hi => ?_,
    fun i => ?_⟩
  · refine hS.toLinearMap_lt hv hv0 (fun h => e.ne_zero i ?_) (fun h => ?_) fun j hj =>
      hr j (RootPairing.Base.isPos_of_mem_support hj)
    · exact (Submodule.mem_bot k).1 (h ▸ he i)
    · obtain ⟨s, hs⟩ := hline i₀ hi₀
      obtain ⟨t, ht⟩ := hline i h
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact e.ne_zero i₀ (by rw [← hs, zero_smul])
      have h1 : e i = (t * s⁻¹) • e i₀ := by rw [← hs, ← ht, smul_smul, inv_mul_cancel_right₀ hs0]
      simpa [hi.symm] using congrArg (e.repr · i) h1
  · have h := e.linearIndependent.map' (FDComod.coeffMap M (e.coord i)) (LinearMap.ker_eq_bot.2
      (FDComod.injective_coeffMap fun h => by simpa using LinearMap.congr_fun h (e i)))
    exact h

end StatementNotions.GenusOne
