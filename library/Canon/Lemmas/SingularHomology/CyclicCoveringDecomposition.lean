/-
The homology of an infinite cyclic covering of a space with a book decomposition.
-/
import Canon.Lemmas.SingularHomology.CyclicCoveringCircle

/-!
# Homology of an infinite cyclic covering of a space with a book decomposition

Let `p : E → Y` be a quotient covering map for an action of the integers on `E`.  This file
computes the homology of preimages of open subsets of `Y` that are assembled from contractible
open pieces, by Mayer–Vietoris sequences.

## Main statements

* `CyclicCovering.isThin_biUnion_of_disjoint`: a finite union of pairwise disjoint thin open
  sets is thin.
* `CyclicCovering.isGraphLike_of_isPageLike`: the preimage of a page-like set has no homology
  in degrees at least two, and reduced homology in degree one.
* `CyclicCovering.subsingleton_singularHomology_of_isBookDecomposition`: if `Y` has a book
  decomposition and no second homology, then the homology of a path connected infinite cyclic
  covering of `Y` vanishes in all degrees at least two.
-/

open CategoryTheory

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- A page-like set is open. -/
theorem IsPageLike.isOpen {U : Set Y} (hU : IsPageLike U) : IsOpen U := by
  obtain ⟨m, Z, S, L, R, hZ, hS, -, -, -, -, -, rfl⟩ := hU
  exact hZ.1.union (isOpen_iUnion fun k => (hS k).1)

omit [TopologicalSpace Y] [AddAction ℤ E] in
/-- Homology that vanishes from some degree on vanishes from every larger degree on. -/
theorem VanishesFrom.mono {U : Set Y} {m n : ℕ} (h : VanishesFrom p U m) (hmn : m ≤ n) :
    VanishesFrom p U n :=
  fun k hk => h k (hmn.trans hk)

variable (hp : IsAddQuotientCoveringMap p ℤ)

include hp

/-- The union of two disjoint thin open sets is thin. -/
theorem isThin_union_of_disjoint {U₀ U₁ : Set Y} (h₀ : IsOpen U₀) (h₁ : IsOpen U₁)
    (hd : Disjoint U₀ U₁) (hU₀ : IsThin hp U₀) (hU₁ : IsThin hp U₁) : IsThin hp (U₀ ∪ U₁) :=
  ⟨fun k hk => subsingleton_preimageHomology_union_of_disjoint hp h₀ h₁ hd k (hU₀.1 k hk)
      (hU₁.1 k hk),
    isReducedAt_union_of_disjoint hp h₀ h₁ hd 0 hU₀.2 hU₁.2⟩

/-- The union of two disjoint graph-like open sets is graph-like. -/
theorem isGraphLike_union_of_disjoint {U₀ U₁ : Set Y} (h₀ : IsOpen U₀) (h₁ : IsOpen U₁)
    (hd : Disjoint U₀ U₁) (hU₀ : IsGraphLike hp U₀) (hU₁ : IsGraphLike hp U₁) :
    IsGraphLike hp (U₀ ∪ U₁) :=
  ⟨fun k hk => subsingleton_preimageHomology_union_of_disjoint hp h₀ h₁ hd k (hU₀.1 k hk)
      (hU₁.1 k hk),
    isReducedAt_union_of_disjoint hp h₀ h₁ hd 1 hU₀.2 hU₁.2⟩

/-- A finite union of pairwise disjoint thin open sets is thin. -/
theorem isThin_biUnion_of_disjoint {ι : Type*} (S : ι → Set Y) (hS : ∀ k, IsOpen (S k))
    (hd : ∀ j k, j ≠ k → Disjoint (S j) (S k)) (hthin : ∀ k, IsThin hp (S k)) (s : Finset ι) :
    IsThin hp (⋃ k ∈ s, S k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isThin_empty hp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    refine isThin_union_of_disjoint hp (hS a) (isOpen_biUnion fun k _ => hS k) ?_ (hthin a) ih
    exact Set.disjoint_iUnion₂_right.2 fun k hk => hd a k fun h => ha (h ▸ hk)

/-- **Page-like sets are graph-like.**  The preimage of a page-like set has no homology in
degrees at least two, and the deck transformation is reduced on its homology in degree one. -/
theorem isGraphLike_of_isPageLike {U : Set Y} (hU : IsPageLike U) : IsGraphLike hp U := by
  obtain ⟨m, Z, S, L, R, hZ, hS, hL, hR, hdisj, hZS, hLR, rfl⟩ := hU
  have hSthin : IsThin hp (⋃ k, S k) := by
    have h := isThin_biUnion_of_disjoint hp S (fun k => (hS k).1) hdisj
      (fun k => isThin_of_isSimpleOpen hp (hS k)) Finset.univ
    simpa using h
  have hsub : ∀ k, L k ∪ R k ⊆ S k := fun k => (hZS k) ▸ Set.inter_subset_right
  have hZSthin : IsThin hp (Z ∩ ⋃ k, S k) := by
    have h := isThin_biUnion_of_disjoint hp (fun k => L k ∪ R k)
      (fun k => (hL k).1.union (hR k).1)
      (fun j k hjk => (hdisj j k hjk).mono (hsub j) (hsub k))
      (fun k => isThin_union_of_disjoint hp (hL k).1 (hR k).1 (hLR k)
        (isThin_of_isSimpleOpen hp (hL k)) (isThin_of_isSimpleOpen hp (hR k))) Finset.univ
    have hset : Z ∩ ⋃ k, S k = ⋃ k ∈ (Finset.univ : Finset (Fin m)), (L k ∪ R k) := by
      rw [Set.inter_iUnion]
      simp [hZS]
    rwa [hset]
  have hZthin := isThin_of_isSimpleOpen hp hZ
  have hSopen : IsOpen (⋃ k, S k) := isOpen_iUnion fun k => (hS k).1
  exact ⟨vanishesFrom_union hp hZ.1 hSopen 1 (hZthin.1.mono one_le_two)
      (hSthin.1.mono one_le_two) hZSthin.1,
    isReducedAt_succ_union hp hZ.1 hSopen 0 (hZthin.1 1 le_rfl) (hSthin.1 1 le_rfl) hZSthin.2⟩

/-- **The homology of an infinite cyclic covering of a space with a book decomposition.**  Let
`Y` be a space whose second homology vanishes, with a book decomposition such that the loop
through the two halves `N`, `B` of the neighbourhood of the binding is sent to a prime power, up
to sign, by every homomorphism of the fundamental group onto the infinite cyclic group.  Then
every path connected infinite cyclic covering of `Y` has vanishing homology in the degrees
`k ≥ 2`. -/
theorem subsingleton_singularHomology_of_isBookDecomposition [PathConnectedSpace E]
    {V₁ V₂ S S' N B T T' : Set Y}
    (h : IsBookDecomposition V₁ V₂ S S' N B T T') {a b : Y} (ha : a ∈ T) (hb : b ∈ T')
    (γN : Path a b) (hγN : ∀ t, γN t ∈ N) (γB : Path b a) (hγB : ∀ t, γB t ∈ B) {q e : ℕ}
    (hq : q.Prime)
    (hmon : ∀ ψ : FundamentalGroup Y a →* Multiplicative ℤ, Function.Surjective ψ →
      (Multiplicative.toAdd (ψ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γN.trans γB))))).natAbs = q ^ e)
    (hY : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)))
    (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) := by
  obtain ⟨y₀, y₁, c, hy₀, hy₁, hjN, hjB, hc⟩ :=
    exists_joinedIn_of_path hp γN hγN γB hγB hmon
  -- the neighbourhood of the binding and its intersections with the pages are thin
  have hcircle : ∀ A : Set Y, IsSimpleOpen (A ∩ N) → IsSimpleOpen (A ∩ B) →
      IsSimpleOpen (A ∩ T) → IsSimpleOpen (A ∩ T') → IsThin hp (A ∩ (N ∪ B)) := fun A h₁ h₂ h₃ h₄ =>
    isThin_inter_union_of_joinedIn hp h.isSimpleOpen_N h.isSimpleOpen_B h.isSimpleOpen_T
      h.isSimpleOpen_T' h.inter_binding h.disjoint_binding (hy₀ ▸ ha) (hy₁ ▸ hb) hjN hjB hq hc A
      h₁ h₂ h₃ h₄
  have hW : IsThin hp (N ∪ B) := by
    have h' := hcircle Set.univ (by rw [Set.univ_inter]; exact h.isSimpleOpen_N)
      (by rw [Set.univ_inter]; exact h.isSimpleOpen_B)
      (by rw [Set.univ_inter]; exact h.isSimpleOpen_T)
      (by rw [Set.univ_inter]; exact h.isSimpleOpen_T')
    rwa [Set.univ_inter] at h'
  have hAW : ∀ A ∈ ({V₁, V₂, S, S'} : Set (Set Y)), IsThin hp (A ∩ (N ∪ B)) := fun A hA =>
    hcircle A (h.isSimpleOpen_inter A hA N (by simp)) (h.isSimpleOpen_inter A hA B (by simp))
      (h.isSimpleOpen_inter A hA T (by simp)) (h.isSimpleOpen_inter A hA T' (by simp))
  have hWo : IsOpen (N ∪ B) := h.isSimpleOpen_N.1.union h.isSimpleOpen_B.1
  have hV₁o := h.isPageLike_left.isOpen
  have hV₂o := h.isPageLike_right.isOpen
  have hSo := h.isPageLike_inter.isOpen
  have hS'o := h.isPageLike_inter'.isOpen
  -- the pages and their intersection are graph-like
  have hV₁ := isGraphLike_of_isPageLike hp h.isPageLike_left
  have hV₂ := isGraphLike_of_isPageLike hp h.isPageLike_right
  have hSS' : IsGraphLike hp (S ∪ S') :=
    isGraphLike_union_of_disjoint hp hSo hS'o h.disjoint_inter
      (isGraphLike_of_isPageLike hp h.isPageLike_inter)
      (isGraphLike_of_isPageLike hp h.isPageLike_inter')
  have hSS'W : IsThin hp ((S ∪ S') ∩ (N ∪ B)) := by
    rw [Set.union_inter_distrib_right]
    exact isThin_union_of_disjoint hp (hSo.inter hWo) (hS'o.inter hWo)
      (h.disjoint_inter.mono Set.inter_subset_left Set.inter_subset_left)
      (hAW S (by simp)) (hAW S' (by simp))
  -- the two halves `Vᵢ ∪ (N ∪ B)` of the space and their intersection
  have hU₁ : VanishesFrom p (V₁ ∪ (N ∪ B)) 2 :=
    vanishesFrom_union hp hV₁o hWo 1 hV₁.1 (hW.1.mono one_le_two) (hAW V₁ (by simp)).1
  have hU₂ : VanishesFrom p (V₂ ∪ (N ∪ B)) 2 :=
    vanishesFrom_union hp hV₂o hWo 1 hV₂.1 (hW.1.mono one_le_two) (hAW V₂ (by simp)).1
  have hinter : (V₁ ∪ (N ∪ B)) ∩ (V₂ ∪ (N ∪ B)) = S ∪ S' ∪ (N ∪ B) := by
    rw [← Set.inter_union_distrib_right, h.inter_eq]
  have hQ : VanishesFrom p ((V₁ ∪ (N ∪ B)) ∩ (V₂ ∪ (N ∪ B))) 2 := by
    rw [hinter]
    exact vanishesFrom_union hp (hSo.union hS'o) hWo 1 hSS'.1 (hW.1.mono one_le_two) hSS'W.1
  have hQred : IsReducedAt hp ((V₁ ∪ (N ∪ B)) ∩ (V₂ ∪ (N ∪ B))) 1 := by
    rw [hinter]
    have hW1 : Subsingleton (preimageHomology p (N ∪ B) 1) := hW.1 1 le_rfl
    exact isReducedAt_succ_union_of_subsingleton hp (hSo.union hS'o) hWo 0
      (hSS'W.1 1 le_rfl) hSS'.2 (AddMonoidHom.isReduced_of_subsingleton _) hSS'W.2
  have huniv : (V₁ ∪ (N ∪ B)) ∪ (V₂ ∪ (N ∪ B)) = Set.univ := by
    rw [← Set.union_union_distrib_right, h.union_eq]
  have hvan : VanishesFrom p (Set.univ : Set Y) 3 := by
    rw [← huniv]
    exact vanishesFrom_union hp (hV₁o.union hWo) (hV₂o.union hWo) 2
      (hU₁.mono (by norm_num)) (hU₂.mono (by norm_num)) hQ
  have hred : IsReducedAt hp (Set.univ : Set Y) 2 := by
    rw [← huniv]
    exact isReducedAt_succ_union hp (hV₁o.union hWo) (hV₂o.union hWo) 1 (hU₁ 2 le_rfl)
      (hU₂ 2 le_rfl) hQred
  rcases hk.lt_or_eq with hk3 | rfl
  · exact (subsingleton_preimageHomology_univ_iff hp k).1 (hvan k hk3)
  · exact ((isReducedAt_univ_iff hp 2).1 hred).subsingleton
      (exists_vadd_sub_eq_of_subsingleton hp 2 hY)

end CyclicCovering
