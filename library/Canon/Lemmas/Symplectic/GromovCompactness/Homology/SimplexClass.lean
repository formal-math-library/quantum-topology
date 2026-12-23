/-
Relative classes of singular simplices: homotopy and open covers.
-/
import Canon.Lemmas.SingularHomology.RelativeChainClass
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Canon.Lemmas.SingularHomology.ChainDetection

/-!
# Singular simplices in a pair

A singular simplex of a space `Y` is the image of the identity simplex, so identities between
chains of the standard simplex and of its cylinder, found once, push to every space of every
universe.

## Main results

* `SingularSubdivision.exists_cylinder_chains`: the two ends of the cylinder over the simplex
  differ by a boundary and a chain over the boundary of the simplex.
* `SingularSubdivision.exists_small_chains`: the identity simplex is a chain of small simplices up
  to a boundary and a chain on the boundary of the simplex.
* `SingularSubdivision.exists_eq_sbdry_add_of_cover`: simplices agreeing two by two on the
  members of an open cover of the standard simplex.
* `SingularSubdivision.exists_eq_sbdry_add_of_homotopy`: homotopic simplices.
-/

open Set AlgebraicTopology CategoryTheory Finsupp

noncomputable section

universe u

namespace SingularSubdivision

variable {Y : Type u} [TopologicalSpace Y] {n : ℕ}

/-- Pushed simplices lie in the images of the simplices of the chain. -/
theorem range_subset_of_mem_support_push {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : C(A, B)} {S : Set A} {T : Set B} (hf : MapsTo f S T) {c : SChain A n}
    (hc : ∀ τ ∈ c.support, range τ ⊆ S) : ∀ τ ∈ (push f n c).support, range τ ⊆ T := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  rintro _ ⟨t, rfl⟩
  exact hf (hc σ hσ (mem_range_self t))

/-- Sums of chains in a subset lie in it. -/
theorem range_subset_of_mem_support_add {A : Type*} [TopologicalSpace A] {S : Set A}
    {c d : SChain A n} (hc : ∀ τ ∈ c.support, range τ ⊆ S) (hd : ∀ τ ∈ d.support, range τ ⊆ S) :
    ∀ τ ∈ (c + d).support, range τ ⊆ S := by
  classical
  intro τ hτ
  exact (Finset.mem_union.1 (Finsupp.support_add hτ)).elim (hc τ) (hd τ)

/-- Differences of chains in a subset lie in it. -/
theorem range_subset_of_mem_support_sub {A : Type*} [TopologicalSpace A] {S : Set A}
    {c d : SChain A n} (hc : ∀ τ ∈ c.support, range τ ⊆ S) (hd : ∀ τ ∈ d.support, range τ ⊆ S) :
    ∀ τ ∈ (c - d).support, range τ ⊆ S := by
  classical
  intro τ hτ
  exact (Finset.mem_union.1 (Finsupp.support_sub hτ)).elim (hc τ) (hd τ)

/-- The faces of a simplex whose faces lie in a subset. -/
theorem range_subset_of_mem_support_sbdry_single {A : Type*} [TopologicalSpace A] {S : Set A}
    {σ : C(Splx (n + 1), A)} (hσ : ∀ i, range (σ.comp (face n i)) ⊆ S) :
    ∀ τ ∈ (sbdry A n (single σ 1)).support, range τ ⊆ S := by
  have h : SmallSupp {S} (sbdry A n (single σ 1)) := by
    rw [sbdry_single]
    exact smallSupp_sum _ _ fun i _ => (smallSupp_single (show IsSmall {S} (σ.comp (face n i)) from ⟨S, rfl, hσ i⟩) 1).zsmul _
  intro τ hτ
  obtain ⟨_, rfl, h'⟩ := h τ hτ
  exact h'

variable (B : Set (Splx (n + 1)))

/-- **The cylinder over the simplex.**  If `B` contains the faces, the top and the bottom of the
cylinder differ by a boundary and a chain over `B`. -/
theorem exists_cylinder_chains (hB : ∀ i, range (face n i) ⊆ B) :
    ∃ (b : SChain (Splx (n + 1) × unitInterval) (n + 2))
      (e : SChain (Splx (n + 1) × unitInterval) (n + 1)),
      single ((ContinuousMap.id (Splx (n + 1))).prodMk (ContinuousMap.const _ 1)) 1 -
          single ((ContinuousMap.id (Splx (n + 1))).prodMk (ContinuousMap.const _ 0)) 1 =
        sbdry _ (n + 1) b + e ∧ ∀ τ ∈ e.support, range τ ⊆ B ×ˢ univ := by
  let j : unitInterval → C(Splx (n + 1), Splx (n + 1) × unitInterval) := fun s =>
    (ContinuousMap.id _).prodMk (ContinuousMap.const _ s)
  have hj : ∀ s, MapsTo (j s) B (B ×ˢ univ) := fun s x hx => ⟨hx, mem_univ _⟩
  have hid : ∀ τ ∈ (sbdry _ n (single (ContinuousMap.id (Splx (n + 1))) 1)).support,
      range τ ⊆ B := range_subset_of_mem_support_sbdry_single fun i => by
    rw [ContinuousMap.id_comp]; exact hB i
  have hbd : ∀ s, ∀ τ ∈ (sbdry _ n (single (j s) 1)).support, range τ ⊆ B ×ˢ univ := fun s =>
    range_subset_of_mem_support_sbdry_single fun i => by
      rintro _ ⟨t, rfl⟩
      exact ⟨hB i (mem_range_self t), mem_univ _⟩
  have hmap : relativeHomology.map ℤ (j 0) (subset_univ B) (subset_univ _) (mapsTo_univ _ _)
      (hj 0) (n + 1) = relativeHomology.map ℤ (j 1) (subset_univ B) (subset_univ _)
      (mapsTo_univ _ _) (hj 1) (n + 1) :=
    relativeHomology.map_eq_of_homotopy ℤ (hj 0) (hj 1)
      ⟨fun p => (p.1, p.2), continuous_id⟩ (fun _ => rfl) (fun _ => rfl)
      (fun x hx _ => ⟨hx, mem_univ _⟩) (n + 1)
  have hclass : relativeClass (B ×ˢ univ) (single (j 1) 1) =
      relativeClass (B ×ˢ univ) (single (j 0) 1) := by
    have h : ∀ s, relativeClass (B ×ˢ univ) (single (j s) 1) =
        (relativeHomology.map ℤ (j s) (subset_univ B) (subset_univ _) (mapsTo_univ _ _)
          (hj s) (n + 1)).hom (relativeClass B (single (ContinuousMap.id _) 1)) := fun s => by
      rw [map_relativeClass _ (hj s) _ hid, push_single, ContinuousMap.comp_id]
    rw [h, h, hmap]
  refine (relativeClass_eq_zero_iff _ ?_).1 ?_
  · rw [map_sub]
    exact range_subset_of_mem_support_sub (hbd 1) (hbd 0)
  · rw [relativeClass_sub _ _ (hbd 1) (hbd 0)]
    exact sub_eq_zero.2 hclass

/-- **Small simplices in the simplex.**  The identity simplex is a chain small for an open cover
up to a boundary and a chain in a subset containing the faces. -/
theorem exists_small_chains (hB : ∀ i, range (face n i) ⊆ B) {𝒰 : Set (Set (Splx (n + 1)))}
    (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcover : ⋃₀ 𝒰 = univ) :
    ∃ (z e : SChain (Splx (n + 1)) (n + 1)) (b : SChain (Splx (n + 1)) (n + 2)),
      single (ContinuousMap.id _) 1 = z + (sbdry _ (n + 1) b + e) ∧
        SmallSupp 𝒰 z ∧ ∀ τ ∈ e.support, range τ ⊆ B := by
  have h𝒰 : ⋃ U ∈ 𝒰, interior U = univ := by
    rw [← hcover, sUnion_eq_biUnion]
    exact iUnion₂_congr fun U hU => (hopen U hU).interior_eq
  have hid : SmallSupp {B} (sbdry _ n (single (ContinuousMap.id (Splx (n + 1))) 1)) := fun τ hτ =>
    ⟨B, rfl, range_subset_of_mem_support_sbdry_single
      (fun i => by rw [ContinuousMap.id_comp]; exact hB i) τ hτ⟩
  refine ⟨_, hop 𝒰 n (sbdry _ n (single (ContinuousMap.id _) 1)),
    hop 𝒰 (n + 1) (single (ContinuousMap.id _) 1), (sub_add_cancel _ _).symm,
    by rw [← sub_sub]; exact smallSupp_sub_hop h𝒰 _, fun τ hτ => ?_⟩
  obtain ⟨_, rfl, h⟩ := hid.map_hop τ hτ
  exact h

variable {B} {L : Set Y}

/-- **Simplices agreeing on an open cover.**  If four singular simplices agree two by two, in
either order, on every member of an open cover of the standard simplex, and on the boundary
either agree or all have values in `L`, then the two sums differ by a boundary and a chain in
`L`. -/
theorem exists_eq_sbdry_add_of_cover (hB : ∀ i, range (face n i) ⊆ B)
    {f₀ f₁ g₀ g₁ : C(Splx (n + 1), Y)}
    (hbd : (EqOn f₀ g₀ B ∧ EqOn f₁ g₁ B) ∨
      (MapsTo f₀ B L ∧ MapsTo f₁ B L ∧ MapsTo g₀ B L ∧ MapsTo g₁ B L))
    {𝒰 : Set (Set (Splx (n + 1)))} (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcover : ⋃₀ 𝒰 = univ)
    (heq : ∀ U ∈ 𝒰, (EqOn f₀ g₀ U ∧ EqOn f₁ g₁ U) ∨ (EqOn f₀ g₁ U ∧ EqOn f₁ g₀ U)) :
    ∃ (b : SChain Y (n + 2)) (e : SChain Y (n + 1)),
      single f₀ 1 + single f₁ 1 - (single g₀ 1 + single g₁ 1) = sbdry Y (n + 1) b + e ∧
        ∀ τ ∈ e.support, range τ ⊆ L := by
  obtain ⟨z, e, b, hid, hz, he⟩ := exists_small_chains B hB hopen hcover
  let P : ∀ k, SChain (Splx (n + 1)) k →ₗ[ℤ] SChain Y k := fun k =>
    push f₀ k + push f₁ k - (push g₀ k + push g₁ k)
  have hsingle : ∀ (σ : C(Splx (n + 1), Splx (n + 1))) (U : Set (Splx (n + 1))), range σ ⊆ U →
      ((EqOn f₀ g₀ U ∧ EqOn f₁ g₁ U) ∨ (EqOn f₀ g₁ U ∧ EqOn f₁ g₀ U)) → ∀ a,
      P (n + 1) (single σ a) = 0 := by
    intro σ U hσ h a
    have hc : ∀ {f g : C(Splx (n + 1), Y)}, EqOn f g U → f.comp σ = g.comp σ := fun h =>
      ContinuousMap.ext fun t => h (hσ (mem_range_self t))
    simp only [P, LinearMap.sub_apply, LinearMap.add_apply, push_single]
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [hc h0, hc h1, sub_self]
    · rw [hc h0, hc h1, add_comm (single (g₁.comp σ) a), sub_self]
  have hzero : ∀ c : SChain (Splx (n + 1)) (n + 1),
      (∀ σ ∈ c.support, ∀ a, P (n + 1) (single σ a) = 0) → P (n + 1) c = 0 := fun c hc => by
    rw [← c.sum_single, Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun σ hσ => hc σ hσ _
  have hPz : P (n + 1) z = 0 := hzero z fun σ hσ a => by
    obtain ⟨U, hU, hσU⟩ := hz σ hσ
    exact hsingle σ U hσU (heq U hU) a
  have hPid : P (n + 1) (single (ContinuousMap.id _) 1) =
      single f₀ 1 + single f₁ 1 - (single g₀ 1 + single g₁ 1) := by
    simp only [P, LinearMap.sub_apply, LinearMap.add_apply, push_single, ContinuousMap.comp_id]
  have hPd : P (n + 1) (sbdry _ (n + 1) b) = sbdry Y (n + 1) (P (n + 2) b) := by
    simp only [P, LinearMap.sub_apply, LinearMap.add_apply, push_sbdry, map_sub, map_add]
  refine ⟨P (n + 2) b, P (n + 1) e, ?_, ?_⟩
  · rw [← hPid, hid, map_add, map_add, hPz, zero_add, hPd]
  · rcases hbd with h | ⟨h0, h1, h2, h3⟩
    · rw [hzero e fun σ hσ a => hsingle σ B (he σ hσ) (Or.inl h) a]
      simp
    · simp only [P, LinearMap.sub_apply, LinearMap.add_apply]
      exact range_subset_of_mem_support_sub
        (range_subset_of_mem_support_add (range_subset_of_mem_support_push h0 he)
          (range_subset_of_mem_support_push h1 he))
        (range_subset_of_mem_support_add (range_subset_of_mem_support_push h2 he)
          (range_subset_of_mem_support_push h3 he))

/-- **Homotopic simplices.**  For two homotopies which over the boundary either agree or have
values in `L`, the differences of the two ends differ by a boundary and a chain in `L`. -/
theorem exists_eq_sbdry_add_of_homotopy (hB : ∀ i, range (face n i) ⊆ B)
    (H K : C(Splx (n + 1) × unitInterval, Y))
    (hbd : EqOn H K (B ×ˢ univ) ∨ (MapsTo H (B ×ˢ univ) L ∧ MapsTo K (B ×ˢ univ) L))
    {H₀ H₁ K₀ K₁ : C(Splx (n + 1), Y)} (hH₀ : ∀ x, H (x, 0) = H₀ x) (hH₁ : ∀ x, H (x, 1) = H₁ x)
    (hK₀ : ∀ x, K (x, 0) = K₀ x) (hK₁ : ∀ x, K (x, 1) = K₁ x) :
    ∃ (b : SChain Y (n + 2)) (e : SChain Y (n + 1)),
      single H₁ 1 - single K₁ 1 - (single H₀ 1 - single K₀ 1) = sbdry Y (n + 1) b + e ∧
        ∀ τ ∈ e.support, range τ ⊆ L := by
  obtain ⟨b, e, hbe, he⟩ := exists_cylinder_chains B hB
  refine ⟨push H (n + 2) b - push K (n + 2) b, push H (n + 1) e - push K (n + 1) e, ?_, ?_⟩
  · have key : ∀ (G : C(Splx (n + 1) × unitInterval, Y)) (G₀ G₁ : C(Splx (n + 1), Y)),
        (∀ x, G (x, 0) = G₀ x) → (∀ x, G (x, 1) = G₁ x) →
        single G₁ 1 - single G₀ 1 = sbdry Y (n + 1) (push G (n + 2) b) + push G (n + 1) e := by
      intro G G₀ G₁ h0 h1
      have h := congrArg (push G (n + 1)) hbe
      rw [map_sub, map_add, push_sbdry, push_single, push_single] at h
      rw [← h]
      congr 2
      · exact ContinuousMap.ext fun x => (h1 x).symm
      · exact ContinuousMap.ext fun x => (h0 x).symm
    rw [map_sub, sub_sub_sub_comm, key H H₀ H₁ hH₀ hH₁, key K K₀ K₁ hK₀ hK₁]
    abel
  · rcases hbd with h | ⟨h0, h1⟩
    · have : push H (n + 1) e = push K (n + 1) e := by
        rw [← e.sum_single, Finsupp.sum, map_sum, map_sum]
        exact Finset.sum_congr rfl fun σ hσ => by
          rw [push_single, push_single, show H.comp σ = K.comp σ from
            ContinuousMap.ext fun t => h (he σ hσ (mem_range_self t))]
      rw [this, sub_self]
      simp
    · exact range_subset_of_mem_support_sub (range_subset_of_mem_support_push h0 he)
        (range_subset_of_mem_support_push h1 he)

end SingularSubdivision
