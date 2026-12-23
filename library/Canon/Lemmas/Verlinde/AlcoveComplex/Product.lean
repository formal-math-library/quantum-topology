/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Verlinde.AlcoveComplex.Cube
import Canon.Lemmas.Verlinde.AlcoveComplex.Walls
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option

/-!
# The complex of the alcove of a product of simple groups

Let `C j` be the Cartan data of simple Lie algebras and `ℓ j` positive levels.  The walls of
the product of the alcoves are the pairs of a factor and a wall of its alcove.  The invariants
of the reflections in sets of walls are the groups of the complex of the alcove; this file
proves that they are triangular for the rank, so that the complex is exact in positive degree
and its cokernel in degree zero is free on the weights of the open alcove.

* `Verlinde.AlcoveComplex.isTriangular_invariants`: the triangularity.
* `Verlinde.AlcoveComplex.exact_invariants`: exactness.
* `Verlinde.AlcoveComplex.isCompl_alcove_relations`: the cokernel is free on the open alcove.
* `Verlinde.AlcoveComplex.isTriangular_invariants_comap`: the same for a part of the walls, as
  for the star of a vertex.
-/

noncomputable section

namespace Verlinde.AlcoveComplex

open QuantumGroup QuantumGroup.CartanDatum

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] (C : ∀ j, CartanDatum (I j)) (ℓ : J → ℤ)

/-- The function of a wall of the product of the alcoves. -/
def productWallValue (w : Σ j, Option (I j)) (y : ∀ j, I j → ℤ) : ℤ :=
  wallValue (C w.1) (ℓ w.1) w.2 (y w.1)

/-- The reflection in a wall of the product of the alcoves. -/
def productWallMap (w : Σ j, Option (I j)) (y : ∀ j, I j → ℤ) : ∀ j, I j → ℤ :=
  Function.update y w.1 (wallMap (C w.1) (ℓ w.1) w.2 (y w.1))

/-- The finitely supported functions on the weights invariant under the reflections in a set of
walls. -/
def invariants (P : Finset (Σ j, Option (I j))) : Submodule ℤ ((∀ j, I j → ℤ) →₀ ℤ) where
  carrier := {f | ∀ w ∈ P, ∀ y, f (productWallMap C ℓ w y) = f y}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hf hg w hw y => by
    simp only [Finsupp.add_apply, hf w hw y, hg w hw y]
  smul_mem' := fun a f hf w hw y => by
    simp only [Finsupp.smul_apply, hf w hw y]

/-- The rank of a tuple of weights. -/
def productRank (y : ∀ j, I j → ℤ) : ℕ :=
  ∑ j, rank (C j) (ℓ j) (y j)

/-- The walls that do not leave a weight on the side of the alcove. -/
def outerWalls (y : ∀ j, I j → ℤ) : Finset (Σ j, Option (I j)) :=
  Finset.univ.filter fun w => productWallValue C ℓ w y ≤ 0

/-- The walls of one factor in a set of walls. -/
def factorWalls (P : Finset (Σ j, Option (I j))) (j : J) : Finset (Option (I j)) :=
  Finset.univ.filter fun i => ⟨j, i⟩ ∈ P

variable {C ℓ}

omit [Fintype J] in
/-- Membership in the invariants. -/
theorem mem_invariants_iff {P : Finset (Σ j, Option (I j))} {f : (∀ j, I j → ℤ) →₀ ℤ} :
    f ∈ invariants C ℓ P ↔ ∀ w ∈ P, ∀ y, f (productWallMap C ℓ w y) = f y :=
  Iff.rfl

omit [Fintype J] in
/-- The orbit of a tuple of weights meets every factor in the orbit of that factor. -/
theorem productWallMap_mem_pi_orbit_iff (hC : ∀ j, (C j).IsSimple)
    {P : Finset (Σ j, Option (I j))} {w : Σ j, Option (I j)} (hw : w ∈ P)
    {y z : ∀ j, I j → ℤ} :
    (∀ j, productWallMap C ℓ w z j ∈ orbit (C j) (ℓ j) (factorWalls P j) (y j)) ↔
      ∀ j, z j ∈ orbit (C j) (ℓ j) (factorWalls P j) (y j) := by
  obtain ⟨j₀, i⟩ := w
  have hi : i ∈ factorWalls P j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  refine forall_congr' fun j => ?_
  rcases eq_or_ne j j₀ with rfl | hne
  · rw [productWallMap, Function.update_self]
    exact wallMap_mem_orbit_iff (hC _) _ hi
  · rw [productWallMap, Function.update_of_ne hne]

/-- **Triangularity of the invariants for the rank.** -/
theorem isTriangular_invariants (hC : ∀ j, (C j).IsSimple) (hℓ : ∀ j, 0 < ℓ j) :
    IsTriangular (invariants C ℓ) (productRank C ℓ) (outerWalls C ℓ) where
  antitone := fun hPQ f hf w hw => hf w (hPQ hw)
  mem_empty := fun f w hw => absurd hw (Finset.notMem_empty w)
  top_subset := by
    intro P f y hf hy hmax w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp fun hpos => ?_⟩
    refine absurd (hmax _ (by rw [hf w hw]; exact hy)) (not_le.mpr ?_)
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨w.1, Finset.mem_univ _, ?_⟩
    · rcases eq_or_ne j w.1 with rfl | hne
      · rw [productWallMap, Function.update_self]
        exact (rank_lt_rank_wallMap (hC _) (hℓ _) _ hpos).le
      · rw [productWallMap, Function.update_of_ne hne]
    · rw [productWallMap, Function.update_self]
      exact rank_lt_rank_wallMap (hC _) (hℓ _) _ hpos
  exists_top := by
    classical
    intro P y hP
    have hy : ∀ j, ∀ i ∈ factorWalls P j, wallValue (C j) (ℓ j) i (y j) ≤ 0 := fun j i hi =>
      (Finset.mem_filter.mp (hP (Finset.mem_filter.mp hi).2)).2
    have hproper : ∀ j, factorWalls P j ≠ Finset.univ := fun j h => by
      obtain ⟨i, hi⟩ := exists_wallValue_pos (C := C j) (hℓ j) (y j)
      exact absurd (hy j i (h ▸ Finset.mem_univ i)) (not_le.mpr hi)
    have hfin : {z : ∀ j, I j → ℤ |
        ∀ j, z j ∈ orbit (C j) (ℓ j) (factorWalls P j) (y j)}.Finite :=
      Set.Finite.pi' fun j => finite_orbit (hC j) _ (hproper j) _
    refine ⟨Finsupp.indicator hfin.toFinset fun _ _ => 1, fun w hw z => ?_, ?_, fun z hz => ?_⟩
    · simp only [Finsupp.indicator_apply, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        productWallMap_mem_pi_orbit_iff hC hw]
    · rw [Finsupp.indicator_apply, dif_pos]
      exact hfin.mem_toFinset.mpr fun j => Relation.ReflTransGen.refl
    · rw [Finsupp.indicator_apply] at hz
      have hmem : ∀ j, z j ∈ orbit (C j) (ℓ j) (factorWalls P j) (y j) :=
        hfin.mem_toFinset.mp (by_contra fun h => hz (dif_neg h))
      by_cases h : z = y
      · exact Or.inl h
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        refine Or.inr (Finset.sum_lt_sum (fun j _ => ?_)
          ⟨j, Finset.mem_univ j, (eq_or_rank_lt (hC j) (hℓ j) (hy j) (hmem j)).resolve_left hj⟩)
        rcases eq_or_rank_lt (hC j) (hℓ j) (hy j) (hmem j) with h' | h'
        · rw [h']
        · exact h'.le

/-- **The complex of the alcove is exact in positive degree.** -/
theorem exact_invariants (hC : ∀ j, (C j).IsSimple) (hℓ : ∀ j, 0 < ℓ j)
    {s : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ} (hs : IsSign s) {n : ℕ}
    (hn : 0 < n) (c : Finset (Σ j, Option (I j)) → (∀ j, I j → ℤ) →₀ ℤ)
    (hc : ∀ P, c P ∈ invariants C ℓ P) (hdeg : ∀ P, c P ≠ 0 → P.card = n)
    (hd : ∀ Q, coboundary s c Q = 0) :
    ∃ b, (∀ R, b R ∈ invariants C ℓ R) ∧ (∀ R, b R ≠ 0 → R.card = n + 1) ∧
      coboundary s b = c :=
  exists_coboundary_eq (isTriangular_invariants hC hℓ) hs hn c hc hdeg
    fun Q y _ => by rw [hd, Finsupp.zero_apply]

omit [DecidableEq J] [∀ j, DecidableEq (I j)] in
/-- A weight has no outer wall exactly when it lies in the open alcove. -/
theorem outerWalls_eq_empty_iff (y : ∀ j, I j → ℤ) :
    outerWalls C ℓ y = ∅ ↔
      ∀ j, (∀ i, 0 < y j i) ∧ (C j).corootPairing (C j).highestRoot (y j) < ℓ j := by
  rw [outerWalls, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, not_le, forall_const, Sigma.forall, Option.forall,
    productWallValue, wallValue, sub_pos]
  exact forall_congr' fun j => and_comm

/-- The sum of the invariants of the single walls is the relation module of the top term; the
open alcove is a basis of the quotient. -/
theorem isCompl_alcove_relations (hC : ∀ j, (C j).IsSimple) (hℓ : ∀ j, 0 < ℓ j) :
    IsCompl (Finsupp.supported ℤ ℤ {y | ∀ j, (∀ i, 0 < y j i) ∧
        (C j).corootPairing (C j).highestRoot (y j) < ℓ j})
      (relations (invariants C ℓ)) := by
  classical
  let _ : LinearOrder (Σ j, Option (I j)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  simp only [← outerWalls_eq_empty_iff]
  exact isCompl_supported_relations (isTriangular_invariants hC hℓ)
    (s := orderSign) (by convert isSign_orderSign (ι := Σ j, Option (I j)))

/-- A weight and its reflection in a wall add up to a relation. -/
theorem single_add_single_mem_relations (hC : ∀ j, (C j).IsSimple) (w : Σ j, Option (I j))
    (y : ∀ j, I j → ℤ) :
    Finsupp.single (productWallMap C ℓ w y) 1 + Finsupp.single y 1 ∈
      relations (invariants C ℓ) := by
  classical
  refine Submodule.mem_iSup_of_mem w fun v hv z => ?_
  obtain rfl := Finset.mem_singleton.mp hv
  have hinv : ∀ z, productWallMap C ℓ v (productWallMap C ℓ v z) = z := fun z => by
    rw [productWallMap, productWallMap, Function.update_self, wallMap_wallMap (hC _),
      Function.update_idem, Function.update_eq_self]
  have h1 : productWallMap C ℓ v y = productWallMap C ℓ v z ↔ y = z :=
    ⟨fun h => by rw [← hinv y, h, hinv], fun h => by rw [h]⟩
  have h2 : y = productWallMap C ℓ v z ↔ productWallMap C ℓ v y = z :=
    ⟨fun h => by rw [h, hinv], fun h => by rw [← h, hinv]⟩
  simp only [Finsupp.add_apply, Finsupp.single_apply, h1, h2]
  exact add_comm _ _

/-- A weight on a wall is a relation. -/
theorem single_mem_relations (w : Σ j, Option (I j)) {y : ∀ j, I j → ℤ}
    (hC : ∀ j, (C j).IsSimple) (hy : productWallValue C ℓ w y = 0) :
    Finsupp.single y 1 ∈ relations (invariants C ℓ) := by
  classical
  refine Submodule.mem_iSup_of_mem w fun v hv z => ?_
  obtain rfl := Finset.mem_singleton.mp hv
  have hfix : productWallMap C ℓ v y = y := by
    rw [productWallMap, wallMap, show wallValue (C v.1) (ℓ v.1) v.2 (y v.1) = 0 from hy,
      zero_smul, sub_zero, Function.update_eq_self]
  have hinv : ∀ z, productWallMap C ℓ v (productWallMap C ℓ v z) = z := fun z => by
    rw [productWallMap, productWallMap, Function.update_self, wallMap_wallMap (hC _),
      Function.update_idem, Function.update_eq_self]
  have h : y = productWallMap C ℓ v z ↔ y = z :=
    ⟨fun h => by
      have := congrArg (productWallMap C ℓ v) h
      rwa [hfix, hinv] at this, fun h => by rw [← h, hfix]⟩
  simp only [Finsupp.single_apply, h]

/-- Triangularity restricted to a part of the walls, as for the star of a vertex of the
alcove. -/
theorem isTriangular_invariants_comap (hC : ∀ j, (C j).IsSimple) (hℓ : ∀ j, 0 < ℓ j)
    {κ : Type*} [DecidableEq κ] (e : κ ↪ Σ j, Option (I j)) :
    IsTriangular (fun P => invariants C ℓ (P.map e)) (productRank C ℓ)
      (fun y => (outerWalls C ℓ y).preimage e e.injective.injOn) := by
  have h := isTriangular_invariants hC hℓ
  refine ⟨fun hPQ => h.antitone (Finset.map_subset_map.mpr hPQ), ?_, ?_,
    fun f => by simpa using h.mem_empty f⟩
  · exact fun hf hy hmax k hk => Finset.mem_preimage.mpr
      (h.top_subset hf hy hmax (Finset.mem_map_of_mem e hk))
  · intro P y hP
    refine h.exists_top fun w hw => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hw
    exact Finset.mem_preimage.mp (hP hk)

end Verlinde.AlcoveComplex
