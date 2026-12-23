/-
Examples of abstract simplicial complexes: skeleta of simplices and polygons.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-!
# Examples of abstract simplicial complexes

This file collects small complexes on which notions about simplicial complexes can be tested.
It depends on Mathlib alone.

* `PreAbstractSimplicialComplex.skeleton V d`: the `d`-dimensional skeleton of the simplex with
  vertex set `V`, whose faces are the nonempty sets of at most `d + 1` vertices.  When `V` has
  `d + 2` elements it is the boundary of the `(d + 1)`-simplex, a triangulated `d`-sphere.
* `PreAbstractSimplicialComplex.polygon n`: the closed polygon with corners `ZMod n`.
* `Fin.exists_perm_comp_succ_eq`: every injective map `Fin n → Fin (n + 1)` is the tail
  `(σ 1, …, σ n)` of a permutation `σ` of `Fin (n + 1)`, and `Fin.perm_comp_succ_injective`: this
  permutation is unique.
* `PreAbstractSimplicialComplex.simplexBoundaryOrientation n`: the standard orientation of the
  boundary of the `n`-simplex, the set of the tails of the even permutations.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*}

/-- The `d`-dimensional skeleton of the simplex with vertex set `V`: its faces are the nonempty
finite sets of at most `d + 1` vertices. -/
def skeleton (V : Type*) (d : ℕ) : PreAbstractSimplicialComplex V where
  faces := {t | t.Nonempty ∧ t.card ≤ d + 1}
  isRelLowerSet_faces := fun {_} ht =>
    ⟨ht.1, fun _ hut hu => ⟨hu, (Finset.card_le_card hut).trans ht.2⟩⟩

/-- Membership in a skeleton. -/
theorem mem_faces_skeleton {d : ℕ} {t : Finset V} :
    t ∈ (skeleton V d).faces ↔ t.Nonempty ∧ t.card ≤ d + 1 :=
  Iff.rfl

/-- A bijective renaming of the vertices carries a skeleton of the simplex to the skeleton of
the same dimension. -/
theorem skeleton_map_equiv {W : Type*} [DecidableEq W] (e : V ≃ W) (d : ℕ) :
    (skeleton V d).map e = skeleton W d := by
  classical
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu.1.image e, Finset.card_image_le.trans hu.2⟩
  · intro ht
    refine ⟨t.image e.symm, ⟨ht.1.image e.symm, Finset.card_image_le.trans ht.2⟩, ?_⟩
    change (t.image e.symm).image e = t
    rw [Finset.image_image]
    simp

/-- The image of a skeleton of the simplex on `Fin n` under the inclusion of `Fin n` into
`Fin (n + 1)`: the faces are those of the skeleton on `Fin (n + 1)` that avoid the last
point. -/
theorem mem_faces_map_castSucc_skeleton {n d : ℕ} {t : Finset (Fin (n + 1))} :
    t ∈ ((skeleton (Fin n) d).map Fin.castSucc).faces ↔
      t.Nonempty ∧ t.card ≤ d + 1 ∧ Fin.last n ∉ t := by
  constructor
  · rintro ⟨u, ⟨hne, hcard⟩, rfl⟩
    refine ⟨hne.image _, ?_, ?_⟩
    · rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
    · intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact Fin.castSucc_ne_last i hi
  · rintro ⟨hne, hcard, hlast⟩
    have himg : (Finset.univ.filter fun i : Fin n => i.castSucc ∈ t).image Fin.castSucc = t := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        have hxl : x ≠ Fin.last n := fun h => hlast (h ▸ hx)
        exact ⟨x.castPred hxl, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred x hxl⟩
    refine ⟨_, ⟨?_, ?_⟩, himg⟩
    · rw [← Finset.image_nonempty (f := Fin.castSucc), himg]
      exact hne
    · rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective n), himg]
      exact hcard

/-- The closed polygon with `n` corners: the vertices are the elements of `ZMod n` and the edges
join `i` to `i + 1`. -/
def polygon (n : ℕ) : PreAbstractSimplicialComplex (ZMod n) where
  faces := {t | ∃ i : ZMod n, t = {i} ∨ t = {i, i + 1}}
  isRelLowerSet_faces := by
    rintro t ⟨i, rfl | rfl⟩
    · refine ⟨Finset.singleton_nonempty i, fun u hu hne => ⟨i, Or.inl ?_⟩⟩
      exact (Finset.subset_singleton_iff.mp hu).resolve_left hne.ne_empty
    · refine ⟨Finset.insert_nonempty _ _, fun u hu hne => ?_⟩
      by_cases h1 : i ∈ u
      · by_cases h2 : i + 1 ∈ u
        · refine ⟨i, Or.inr (Finset.Subset.antisymm hu ?_)⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h1
          · rw [Finset.mem_singleton.mp hx]
            exact h2
        · refine ⟨i, Or.inl (Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr h1))⟩
          intro x hx
          rcases Finset.mem_insert.mp (hu hx) with rfl | hx'
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hx'] at hx
            exact absurd hx h2
      · obtain ⟨x, hx⟩ := hne
        have hx1 : x = i + 1 := by
          rcases Finset.mem_insert.mp (hu hx) with rfl | hx'
          · exact absurd hx h1
          · exact Finset.mem_singleton.mp hx'
        refine ⟨i + 1, Or.inl (Finset.Subset.antisymm ?_ ?_)⟩
        · intro y hy
          rcases Finset.mem_insert.mp (hu hy) with rfl | hy'
          · exact absurd hy h1
          · exact hy'
        · rw [Finset.singleton_subset_iff, ← hx1]
          exact hx

end PreAbstractSimplicialComplex

namespace Fin

/-- A permutation of `Fin (n + 1)` is determined by its values at the successors. -/
theorem perm_comp_succ_injective (n : ℕ) :
    Function.Injective fun σ : Equiv.Perm (Fin (n + 1)) =>
      (σ : Fin (n + 1) → Fin (n + 1)) ∘ Fin.succ := by
  intro σ τ h
  have hs : ∀ i : Fin n, σ i.succ = τ i.succ := fun i => congrFun h i
  have h0 : σ 0 = τ 0 := by
    obtain ⟨j, hj⟩ := σ.surjective (τ 0)
    induction j using Fin.cases with
    | zero => exact hj
    | succ k =>
      rw [hs k] at hj
      exact absurd (τ.injective hj) (Fin.succ_ne_zero k)
  ext i
  induction i using Fin.cases with
  | zero => rw [h0]
  | succ k => rw [hs k]

/-- Every injective map `Fin n → Fin (n + 1)` is the tail `(σ 1, …, σ n)` of a permutation `σ` of
`Fin (n + 1)`. -/
theorem exists_perm_comp_succ_eq {n : ℕ} {v : Fin n → Fin (n + 1)} (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), (σ : Fin (n + 1) → Fin (n + 1)) ∘ Fin.succ = v := by
  let Φ : Equiv.Perm (Fin (n + 1)) → (Fin n ↪ Fin (n + 1)) := fun σ =>
    (Fin.succEmb n).trans σ.toEmbedding
  have hΦ : Function.Injective Φ := by
    intro σ τ h
    refine perm_comp_succ_injective n (funext fun i => ?_)
    exact congrArg (fun e : Fin n ↪ Fin (n + 1) => e i) h
  have hcard : Fintype.card (Equiv.Perm (Fin (n + 1))) = Fintype.card (Fin n ↪ Fin (n + 1)) := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_succ n)
    rw [Nat.succ_sub (le_refl n), Nat.sub_self, Nat.factorial_one, one_mul] at h
    rw [Fintype.card_perm, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, h]
  obtain ⟨σ, hσ⟩ := ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ, hcard⟩).2 ⟨v, hv⟩
  exact ⟨σ, funext fun i => congrArg (fun e : Fin n ↪ Fin (n + 1) => e i) hσ⟩

end Fin

namespace PreAbstractSimplicialComplex

open Equiv

/-- The standard orientation of the boundary of the `n`-simplex with vertices `Fin (n + 1)`,
as a set of orderings of its facets: an ordering `(σ 1, …, σ n)` of `n` of the vertices is
positive when the permutation `σ`, whose value `σ 0` is the vertex left out, is even. -/
def simplexBoundaryOrientation (n : ℕ) : Set (Fin n → Fin (n + 1)) :=
  {v | ∃ σ : Perm (Fin (n + 1)), Perm.sign σ = 1 ∧ (σ : Fin (n + 1) → Fin (n + 1)) ∘ Fin.succ = v}

/-- The tail of a permutation is positive exactly when the permutation is even. -/
theorem comp_succ_mem_simplexBoundaryOrientation {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (σ : Fin (n + 1) → Fin (n + 1)) ∘ Fin.succ ∈ simplexBoundaryOrientation n ↔
      Perm.sign σ = 1 := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    rwa [← Fin.perm_comp_succ_injective n h]
  · exact fun h => ⟨σ, h, rfl⟩

/-- Positive orderings are injective. -/
theorem injective_of_mem_simplexBoundaryOrientation {n : ℕ} {v : Fin n → Fin (n + 1)}
    (hv : v ∈ simplexBoundaryOrientation n) : Function.Injective v := by
  obtain ⟨σ, -, rfl⟩ := hv
  exact σ.injective.comp (Fin.succ_injective n)

/-- Permuting the entries of the tail of `σ` by `π` gives the tail of the product of `σ` with
the permutation that fixes `0` and acts as `π` on the successors. -/
theorem comp_succ_comp_perm {n : ℕ} (σ : Perm (Fin (n + 1))) (π : Perm (Fin n)) :
    ((σ : Fin (n + 1) → Fin (n + 1)) ∘ Fin.succ) ∘ π =
      ((σ * Perm.decomposeFin.symm (0, π) : Perm (Fin (n + 1))) : Fin (n + 1) → Fin (n + 1)) ∘
        Fin.succ := by
  funext i
  simp

/-- The permutation that fixes `0` and acts on the successors as the exchange of `a` and `b` is
the exchange of their successors. -/
theorem decomposeFin_symm_zero_swap {n : ℕ} (a b : Fin n) :
    Perm.decomposeFin.symm ((0 : Fin (n + 1)), swap a b) = swap a.succ b.succ := by
  ext x
  induction x using Fin.cases with
  | zero =>
    rw [Perm.decomposeFin_symm_apply_zero,
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
  | succ j =>
    rw [Perm.decomposeFin_symm_apply_succ, swap_self, refl_apply,
      (Fin.succ_injective n).swap_apply]

/-- An odd permutation of the entries of an ordering of a facet of the simplex boundary changes
its sign, an even one keeps it. -/
theorem comp_perm_mem_simplexBoundaryOrientation {n : ℕ} {v : Fin n → Fin (n + 1)}
    (hv : Function.Injective v) (π : Perm (Fin n)) :
    v ∘ π ∈ simplexBoundaryOrientation n ↔
      (v ∈ simplexBoundaryOrientation n ↔ Perm.sign π = 1) := by
  obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq hv
  rw [comp_succ_comp_perm, comp_succ_mem_simplexBoundaryOrientation,
    comp_succ_mem_simplexBoundaryOrientation,
    Perm.sign_mul, Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
  rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Perm.sign π) with h2 | h2 <;> simp [h1, h2]

/-- Renaming the vertices by an odd permutation changes the sign of an ordering of a facet of
the simplex boundary, renaming by an even one keeps it. -/
theorem perm_comp_mem_simplexBoundaryOrientation {n : ℕ} {v : Fin n → Fin (n + 1)}
    (hv : Function.Injective v) (τ : Perm (Fin (n + 1))) :
    (τ : Fin (n + 1) → Fin (n + 1)) ∘ v ∈ simplexBoundaryOrientation n ↔
      (v ∈ simplexBoundaryOrientation n ↔ Perm.sign τ = 1) := by
  obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq hv
  have h : (τ : Fin (n + 1) → Fin (n + 1)) ∘ ((σ : Fin (n + 1) → Fin (n + 1)) ∘ Fin.succ) =
      ((τ * σ : Perm (Fin (n + 1))) : Fin (n + 1) → Fin (n + 1)) ∘ Fin.succ := rfl
  rw [h, comp_succ_mem_simplexBoundaryOrientation, comp_succ_mem_simplexBoundaryOrientation,
    Perm.sign_mul]
  rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Perm.sign τ) with h2 | h2 <;> simp [h1, h2]

/-- Renaming the vertices by an odd permutation carries the standard orientation of the simplex
boundary to the opposite one. -/
theorem image_simplexBoundaryOrientation_of_sign_eq_neg_one {n : ℕ} {τ : Perm (Fin (n + 1))}
    (hτ : Perm.sign τ = -1) :
    (fun v : Fin n → Fin (n + 1) => (τ : Fin (n + 1) → Fin (n + 1)) ∘ v) ''
        simplexBoundaryOrientation n =
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation n} := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hinj := injective_of_mem_simplexBoundaryOrientation hv
    refine ⟨τ.injective.comp hinj, ?_⟩
    rw [perm_comp_mem_simplexBoundaryOrientation hinj, hτ]
    simp [hv]
  · rintro ⟨hw, hnot⟩
    have hinj : Function.Injective ((τ⁻¹ : Perm (Fin (n + 1))) ∘ w) := τ⁻¹.injective.comp hw
    refine ⟨(τ⁻¹ : Perm (Fin (n + 1))) ∘ w, ?_, ?_⟩
    · rw [perm_comp_mem_simplexBoundaryOrientation hw, Perm.sign_inv, hτ]
      simp [hnot]
    · funext i
      simp

/-- Two orderings of facets of the simplex boundary that differ in their first entry only have
opposite signs. -/
theorem mem_simplexBoundaryOrientation_iff_notMem {n : ℕ} {v w : Fin (n + 1) → Fin (n + 2)}
    (hv : Function.Injective v) (hw : Function.Injective w) (h0 : v 0 ≠ w 0)
    (h : ∀ i : Fin (n + 1), i ≠ 0 → v i = w i) :
    v ∈ simplexBoundaryOrientation (n + 1) ↔ w ∉ simplexBoundaryOrientation (n + 1) := by
  obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq hv
  have hw0 : w 0 = σ 0 := by
    obtain ⟨j, hj⟩ := σ.surjective (w 0)
    induction j using Fin.cases with
    | zero => exact hj.symm
    | succ k =>
      by_cases hk : k = 0
      · subst hk
        exact absurd hj h0
      · have := h k hk
        rw [Function.comp_apply, hj] at this
        exact absurd (hw this) (Ne.symm hk)
  have hw' : w = ((σ * swap 0 1 : Perm (Fin (n + 2))) : Fin (n + 2) → Fin (n + 2)) ∘
      Fin.succ := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [hw0]
    · have h1 : i.succ ≠ 0 := Fin.succ_ne_zero i
      have h2 : i.succ ≠ 1 := by
        rw [← Fin.succ_zero_eq_one]
        exact fun h' => hi (Fin.succ_injective _ h')
      rw [← h i hi]
      simp [swap_apply_of_ne_of_ne h1 h2]
  rw [hw', comp_succ_mem_simplexBoundaryOrientation, comp_succ_mem_simplexBoundaryOrientation,
    Perm.sign_mul, Perm.sign_swap (by simp)]
  rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1 <;> simp [h1]

/-- The increasing ordering of the facet opposite to the vertex `m` of the simplex is positive
exactly when `m` is even: the boundary of the simplex `(0 1 … n)` is the alternating sum of its
facets. -/
theorem succAbove_mem_simplexBoundaryOrientation {n : ℕ} (m : Fin (n + 1)) :
    m.succAbove ∈ simplexBoundaryOrientation n ↔ Even (m : ℕ) := by
  have h : (m.succAbove : Fin n → Fin (n + 1)) =
      ((Fin.cycleRange m).symm : Fin (n + 1) → Fin (n + 1)) ∘ Fin.succ := by
    funext j
    simp
  rw [h, comp_succ_mem_simplexBoundaryOrientation, Perm.sign_symm, Fin.sign_cycleRange,
    neg_one_pow_eq_one_iff_even (by decide)]

end PreAbstractSimplicialComplex
