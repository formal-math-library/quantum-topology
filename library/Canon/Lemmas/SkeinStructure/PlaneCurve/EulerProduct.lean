/-
The Euler characteristic of a product of compact algebraic sets.
-/
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SkeinStructure.PlaneCurve.EulerUnion
import Mathlib.Analysis.Convex.Contractible

/-!
# The Euler characteristic of a product

In a cell decomposition of a contractible space the closure of a cell is a retract of the space,
so it is contractible.  Hence a compact union `K` of cells is built from contractible pieces by
unions, and inclusion and exclusion gives `χ(A × K) = χ(A) χ(K)` for every compact neighbourhood
retract `A`, in particular for two compact real algebraic sets.

## Main results

* `SkeinStructure.PlaneCurve.contractibleSpace_of_retraction`: retracts of contractible spaces.
* `SkeinStructure.PlaneCurve.eulerCharacteristic_eq_one`: contractible spaces have `χ = 1`.
* `SkeinStructure.PlaneCurve.eulerCharacteristic_prod_biUnion`: products with unions of cells.
* `SkeinStructure.PlaneCurve.eulerCharacteristic_prod_zeroSet`: products with algebraic sets.
-/

open Set Topology AlgebraicTopology RealAlgebraic
open scoped ContinuousMap

universe u

namespace SkeinStructure.PlaneCurve

/-- A retract of a contractible space is contractible. -/
theorem contractibleSpace_of_retraction {X : Type*} [TopologicalSpace X] [ContractibleSpace X]
    {A : Set X} {r : X → X} (hr : Continuous r) (hrm : ∀ x, r x ∈ A) (hrid : EqOn r id A) :
    ContractibleSpace A := by
  let ρ : C(X, A) := ⟨fun x => ⟨r x, hrm x⟩, hr.subtype_mk _⟩
  let ι : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have h : ρ.comp ((ContinuousMap.id X).comp ι) = ContinuousMap.id A :=
    ContinuousMap.ext fun x => Subtype.ext (hrid x.2)
  exact (contractible_iff_id_nullhomotopic A).2
    (h ▸ ((id_nullhomotopic X).comp_left ι).comp_right ρ)

/-- A contractible space has the Euler characteristic `1`. -/
theorem eulerCharacteristic_eq_one (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    eulerCharacteristic X = 1 := by
  have h (n : ℕ) (hn : n ≠ 0) : (-1 : ℤ) ^ n * ((bettiNumber n X).toNat : ℤ) = 0 := by
    simp [bettiNumber_of_contractibleSpace hn X]
  rw [eulerCharacteristic, finsum_eq_single _ 0 h, bettiNumber_zero_of_pathConnectedSpace]
  simp

variable {E F : Type u}

/-- The product of two neighbourhood retracts is a neighbourhood retract. -/
theorem isNbhdRetract_prod [MetricSpace E] [MetricSpace F] {A : Set E} {B : Set F}
    (hA : IsNbhdRetract A) (hB : IsNbhdRetract B) : IsNbhdRetract (A ×ˢ B) := by
  obtain ⟨U, hU, hAU, r, hr, hrm, hrid⟩ := hA
  obtain ⟨V, hV, hBV, s, hs, hsm, hsid⟩ := hB
  exact ⟨U ×ˢ V, hU.prod hV, prod_mono hAU hBV, fun p => (r p.1, s p.2),
    (hr.comp continuousOn_fst fun p hp => hp.1).prodMk
      (hs.comp continuousOn_snd fun p hp => hp.2),
    fun p hp => ⟨hrm hp.1, hsm hp.2⟩, fun p hp => Prod.ext (hrid hp.1) (hsid hp.2)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Products with compact unions of cells.**  In a cell decomposition of a normed space, for a
compact union `K` of cells and every compact neighbourhood retract `A`,
`χ(A × K) = χ(A) χ(K)`. -/
theorem eulerCharacteristic_prod_biUnion {A : Set E} (hA : IsCompact A) (hrA : IsNbhdRetract A)
    {𝒞 : Finset (Set F)} (h : IsCellDecomposition 𝒞) (S : Finset (Set F)) (hS : S ⊆ 𝒞)
    (hK : IsCompact (⋃ C ∈ S, C)) :
    eulerCharacteristic ↥(A ×ˢ (⋃ C ∈ S, C)) =
      eulerCharacteristic A * eulerCharacteristic ↥(⋃ C ∈ S, C) := by
  classical
  have : TietzeExtension.{u, u} F := TietzeExtension.of_tvs ℝ
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have h0 : IsEmpty ↥(⋃ C ∈ (∅ : Finset (Set F)), C) := by simp
      have h1 : IsEmpty ↥(A ×ˢ (⋃ C ∈ (∅ : Finset (Set F)), C)) := by simp
      have e0 : eulerCharacteristic ↥(⋃ C ∈ (∅ : Finset (Set F)), C) = 0 :=
        eulerCharacteristic_of_isEmpty
      have e1 : eulerCharacteristic ↥(A ×ˢ (⋃ C ∈ (∅ : Finset (Set F)), C)) = 0 :=
        eulerCharacteristic_of_isEmpty
      rw [e0, e1, mul_zero]
    -- the closures of the cells lie in `K`; we remove a cell in the closure of no other cell
    have hin : ∀ D ∈ S, closure D ⊆ ⋃ C ∈ S, C := fun D hD =>
      hK.isClosed.closure_subset_iff.2
        (subset_biUnion_of_mem (u := fun C : Set F => C) (Finset.mem_coe.2 hD))
    obtain ⟨C, hC, hmax⟩ :=
      S.exists_max_image (fun C => (S.filter fun D => D ⊆ closure C).card) hne
    have htop : ∀ D ∈ S, C ⊆ closure D → D = C := fun D hD hCD => by
      refine (h.antisymm C (hS hC) D (hS hD) ?_ hCD).symm
      have hsub : S.filter (fun B => B ⊆ closure C) ⊆ S.filter (fun B => B ⊆ closure D) :=
        Finset.monotone_filter_right _ fun B _ hB => hB.trans (closure_minimal hCD isClosed_closure)
      have := (Finset.eq_of_subset_of_card_le hsub (hmax D hD)).ge
        (Finset.mem_filter.2 ⟨hD, subset_closure⟩)
      exact (Finset.mem_filter.1 this).2
    set T : Finset (Set F) := S.erase C
    set T' : Finset (Set F) := T.filter fun D => D ⊆ closure C
    have hT : (⋃ D ∈ T, D) = (⋃ D ∈ S, D) \ C := by
      ext x
      simp only [T, mem_iUnion, Finset.mem_erase, mem_sdiff, exists_prop]
      exact ⟨fun ⟨D, ⟨hne, hD⟩, hx⟩ => ⟨⟨D, hD, hx⟩,
          fun hxC => hne (h.eq_of_mem D (hS hD) C (hS hC) x hx hxC)⟩,
        fun ⟨⟨D, hD, hx⟩, hxC⟩ => ⟨D, ⟨fun e => hxC (e ▸ hx), hD⟩, hx⟩⟩
    have hTc : IsClosed (⋃ D ∈ T, D) := by
      refine isClosed_of_closure_subset ?_
      rw [Finset.closure_biUnion]
      refine iUnion₂_subset fun D hD x hx => ?_
      obtain ⟨hne, hDS⟩ := Finset.mem_erase.1 hD
      rw [hT]
      exact ⟨hin D hDS hx, fun hxC =>
        hne (htop D hDS (h.frontier D (hS hDS) C (hS hC) ⟨x, hxC, hx⟩))⟩
    have hT' : (⋃ D ∈ T, D) ∩ closure C = ⋃ D ∈ T', D := by
      ext x
      simp only [T', mem_inter_iff, mem_iUnion, Finset.mem_filter, exists_prop]
      exact ⟨fun ⟨⟨D, hD, hx⟩, hxC⟩ => ⟨D, ⟨hD,
          h.frontier C (hS hC) D (hS (Finset.mem_of_mem_erase hD)) ⟨x, hx, hxC⟩⟩, hx⟩,
        fun ⟨D, ⟨hD, hDC⟩, hx⟩ => ⟨⟨D, hD, hx⟩, hDC hx⟩⟩
    have hsplit : (⋃ D ∈ S, D) = (⋃ D ∈ T, D) ∪ closure C := by
      rw [hT]
      refine subset_antisymm (fun x hx => ?_) (union_subset sdiff_subset (hin C hC))
      by_cases hxC : x ∈ C
      · exact Or.inr (subset_closure hxC)
      · exact Or.inl ⟨hx, hxC⟩
    have hKT : IsCompact (⋃ D ∈ T, D) :=
      hK.of_isClosed_subset hTc (hsplit ▸ subset_union_left)
    have hKC : IsCompact (closure C) := hK.of_isClosed_subset isClosed_closure (hin C hC)
    have hsubT : T ⊂ S := Finset.erase_ssubset hC
    have hsubT' : T' ⊂ S := lt_of_le_of_lt (Finset.filter_subset _ _) hsubT
    have hKT' : IsCompact (⋃ D ∈ T', D) := hT' ▸ hKT.inter_right isClosed_closure
    obtain ⟨r, hr, hrm, hrid⟩ := h.retract C (hS hC)
    have hrC : IsNbhdRetract (closure C) := isNbhdRetract_of_retraction r hr hrm hrid
    have hrT := h.isNbhdRetract_biUnion T (hsubT.subset.trans hS) hTc
    have hrT' := h.isNbhdRetract_biUnion T' (hsubT'.subset.trans hS) hKT'.isClosed
    have := contractibleSpace_of_retraction hr hrm hrid
    have hone : eulerCharacteristic ↥(closure C) = 1 :=
      eulerCharacteristic_eq_one _
    have hprod : eulerCharacteristic ↥(A ×ˢ closure C) = eulerCharacteristic A :=
      (eulerCharacteristic_eq_of_homotopyEquiv
        (Homeomorph.Set.prod A (closure C)).toHomotopyEquiv).trans
        (eulerCharacteristic_eq_of_homotopyEquiv
          (((ContinuousMap.HomotopyEquiv.refl A).prodCongr
            (ContractibleSpace.hequiv_unit (closure C)).some).trans
            (Homeomorph.prodPUnit A).toHomotopyEquiv))
    have h1 := (eulerCharacteristic_union_add_inter hKT hKC hrT hrC (hT' ▸ hrT')).2
    have h2 := (eulerCharacteristic_union_add_inter (hA.prod hKT) (hA.prod hKC)
      (isNbhdRetract_prod hrA hrT) (isNbhdRetract_prod hrA hrC)
      (by rw [← prod_inter, hT']; exact isNbhdRetract_prod hrA hrT')).2
    rw [← hsplit, hT'] at h1
    rw [← prod_union, ← hsplit, ← prod_inter, hT', ih T hsubT (hsubT.subset.trans hS) hKT,
      ih T' hsubT' (hsubT'.subset.trans hS) hKT', hprod] at h2
    linear_combination h2 - eulerCharacteristic A * h1 - eulerCharacteristic A * hone

/-- **Products with compact real algebraic sets.**  `χ(A × B) = χ(A) χ(B)` for a compact
neighbourhood retract `A` and a compact real algebraic set `B`. -/
theorem eulerCharacteristic_prod_zeroSet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (hA : IsCompact A) (hrA : IsNbhdRetract A) {n : ℕ}
    (P : Finset (MvPolynomial (Fin n) ℝ))
    (hP : IsCompact {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0}) :
    eulerCharacteristic ↥(A ×ˢ {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0}) =
      eulerCharacteristic A *
        eulerCharacteristic ↥{x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0} := by
  classical
  obtain ⟨𝒞, h𝒞, hcells⟩ := exists_cellDecomposition n P
  have hZ : ∀ C ∈ 𝒞, (C ∩ {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0}).Nonempty →
      C ⊆ {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0} :=
    fun C hC ⟨x, hxC, hx⟩ y hy p hp =>
      (hcells p hp C hC).elim (fun h => h y hy) fun h => absurd (hx p hp) (h x hxC)
  rw [h𝒞.eq_biUnion hZ] at hP ⊢
  exact eulerCharacteristic_prod_biUnion hA hrA h𝒞 _ (Finset.filter_subset _ _) hP

end SkeinStructure.PlaneCurve
