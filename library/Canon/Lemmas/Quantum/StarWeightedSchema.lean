import Canon.Lemmas.Quantum.DiagonalLevels
import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Quantum.SiteOperator

/-!
# A Hamiltonian schema with weights read off the closed stars

The schema puts a qubit on each site and charges a qubit that is not in the state `0` the
energy `1 / N`, where `N` is the number of the sites in the closed star of its site. The
Hamiltonian is diagonal in the basis of configurations. A site with a large closed star has a
small excitation energy, so on triangulations with vertices of large degree the lowest
excitation comes close to the ground level.

## Main declarations

* `Quantum.IsStarIso.card_starSites`: isomorphic closed stars have the same number of sites.
* `Quantum.starWeightedSchema`: the schema.
* `Quantum.starWeightedEnergy`: the energy of a configuration.
* `Quantum.starWeightedSchema_hamiltonian`: the Hamiltonian of a triangulation is diagonal,
  with these energies.
* `Quantum.starWeightedEnergy_single`: the energy of one excited qubit.
-/

namespace Quantum

variable {n m : ℕ} {c : Set ℕ}

/-- Isomorphic closed stars have the same number of sites. -/
theorem IsStarIso.card_starSites {K : AbstractSimplicialComplex (Fin n)}
    {K' : AbstractSimplicialComplex (Fin m)} {s : Finset (Fin n)} {f : Fin n → Fin m}
    (hf : IsStarIso K K' s f) : (starSites c K' (s.image f)).card = (starSites c K s).card := by
  classical
  symm
  refine Finset.card_bij
    (fun t ht => (Classical.choose (hf.exists_starSite (c := c) ⟨t, ht⟩)).1) ?_ ?_ ?_
  · intro t ht
    exact (Classical.choose (hf.exists_starSite (c := c) ⟨t, ht⟩)).2
  · intro t₁ h₁ t₂ h₂ heq
    have e1 := Classical.choose_spec (hf.exists_starSite (c := c) ⟨t₁, h₁⟩)
    have e2 := Classical.choose_spec (hf.exists_starSite (c := c) ⟨t₂, h₂⟩)
    have := hf.starSite_injective (t₁ := ⟨t₁, h₁⟩) (t₂ := ⟨t₂, h₂⟩) (by rw [← e1, ← e2, heq])
    exact congrArg Subtype.val this
  · intro t' ht'
    obtain ⟨t, ht⟩ := hf.exists_starSite_symm (c := c) ⟨t', ht'⟩
    refine ⟨t.1, t.2, ?_⟩
    have e1 := Classical.choose_spec (hf.exists_starSite (c := c) ⟨t.1, t.2⟩)
    exact Subtype.ext (by rw [e1]; exact ht.symm)

/-- An isomorphism of closed stars carries the site `s` itself, when it is one, to the site
that is the image of `s`: the star of `s` has a site equal to `s` with a qubit away from `0`
exactly when the star of the image has one equal to the image. -/
theorem IsStarIso.exists_self_iff {K : AbstractSimplicialComplex (Fin n)}
    {K' : AbstractSimplicialComplex (Fin m)} {s : Finset (Fin n)} {f : Fin n → Fin m}
    (hf : IsStarIso K K' s f) {x : starSites c K s → Fin 2}
    {x' : starSites c K' (s.image f) → Fin 2}
    (h : ∀ (t : starSites c K s) (t' : starSites c K' (s.image f)),
      ((t' : sites c K') : Finset (Fin m)) = ((t : sites c K) : Finset (Fin n)).image f →
        x' t' = x t) :
    (∃ t' : starSites c K' (s.image f),
        ((t' : sites c K') : Finset (Fin m)) = s.image f ∧ x' t' ≠ 0) ↔
      ∃ t : starSites c K s, ((t : sites c K) : Finset (Fin n)) = s ∧ x t ≠ 0 := by
  constructor
  · rintro ⟨t', ht', hx'⟩
    obtain ⟨t, ht⟩ := hf.exists_starSite_symm t'
    have hs : s ∈ K.faces := hf.image_mem_faces_iff.1 (ht' ▸ (mem_sites.1 t'.1.2).1)
    have hss : s ∪ s ∈ K.faces := by rwa [Finset.union_self]
    have hsite : s ∈ sites c K := by
      refine mem_sites.2 ⟨hs, ?_⟩
      rw [← Finset.card_image_of_injOn (hf.injOn_of_union_mem hss), ← ht']
      exact (mem_sites.1 t'.1.2).2
    have hts : t = ⟨⟨s, hsite⟩, mem_starSites.2 hss⟩ :=
      hf.starSite_injective (by rw [← ht, ht'])
    refine ⟨t, by rw [hts], ?_⟩
    rw [← h t t' ht]
    exact hx'
  · rintro ⟨t, ht, hx⟩
    obtain ⟨t', ht'⟩ := hf.exists_starSite t
    refine ⟨t', by rw [ht', ht], ?_⟩
    rw [h t t' ht']
    exact hx

/-- The closed star of a set that is not a simplex has no site equal to the set. -/
theorem not_exists_starSite_eq {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)}
    (hs : s ∉ K.faces) (x : starSites c K s → Fin 2) :
    ¬∃ t : starSites c K s, ((t : sites c K) : Finset (Fin n)) = s ∧ x t ≠ 0 := by
  rintro ⟨t, ht, -⟩
  exact hs (ht ▸ (mem_sites.1 t.1.2).1)

open Classical in
/-- The schema on qubits, one on each simplex whose size is in `c`, that charges a qubit away
from the state `0` the inverse of the number of sites in the closed star of its site: the term
of a site `s` is `(1 - |0⟩⟨0|) / N` on the qubit of `s`, with `N` the number of the sites in the
closed star of `s`, and the other simplices have no term. -/
noncomputable def starWeightedSchema (c : Set ℕ) : HamiltonianSchema 2 c :=
  HamiltonianSchema.ofRule (fun K s => Matrix.diagonal fun x =>
    (if ∃ t : starSites c K s, ((t : sites c K) : Finset (Fin _)) = s ∧ x t ≠ 0
      then (1 : ℂ) else 0) / ((starSites c K s).card : ℂ))
  (fun K s => by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext x
    simp only [Pi.star_apply]
    split_ifs <;> simp)
  (fun K s hs => by
    simp only [not_exists_starSite_eq hs, if_false, zero_div]
    exact Matrix.diagonal_zero)
  fun K K' s f _ _ hf x y x' y' h => by
    have hxy : x' = y' ↔ x = y := hf.config_eq_iff h
    have hex := hf.exists_self_iff (c := c) (x := x) (x' := x') fun t t' ht => (h t t' ht).1
    simp only [Matrix.diagonal_apply, hxy, hex, hf.card_starSites]

open Classical in
/-- The terms of the weighted schema on a triangulation of a closed surface. -/
theorem starWeightedSchema_localTerm (c : Set ℕ) {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) (s : Finset (Fin n)) :
    (starWeightedSchema c).localTerm K s = Matrix.diagonal fun x =>
      (if ∃ t : starSites c K s, ((t : sites c K) : Finset (Fin n)) = s ∧ x t ≠ 0
        then (1 : ℂ) else 0) / ((starSites c K s).card : ℂ) :=
  HamiltonianSchema.ofRule_localTerm hK s

/-- The energy of a configuration of the qubits of `K` in the weighted schema: each qubit away
from the state `0` adds the inverse of the number of the sites in the closed star of its
site. -/
noncomputable def starWeightedEnergy (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (x : sites c K → Fin 2) : ℝ :=
  ∑ t : sites c K, (if x t ≠ 0 then (1 : ℝ) else 0) / (starSites c K (t : Finset (Fin n))).card

/-- The closed star of a site has a site equal to it with a qubit away from `0` exactly when
the qubit of the site itself is away from `0`. -/
theorem exists_starSite_eq_iff {K : AbstractSimplicialComplex (Fin n)} (t : sites c K)
    (x : sites c K → Fin 2) :
    (∃ t' : starSites c K (t : Finset (Fin n)),
        ((t' : sites c K) : Finset (Fin n)) = t ∧ x t' ≠ 0) ↔ x t ≠ 0 := by
  constructor
  · rintro ⟨t', ht', hx⟩
    rwa [← Subtype.ext ht']
  · intro hx
    exact ⟨⟨t, mem_starSites.2 (by rw [Finset.union_self]; exact (mem_sites.1 t.2).1)⟩, rfl, hx⟩

/-- The Hamiltonian of the weighted schema is diagonal in the basis of configurations, with the
energies `starWeightedEnergy`. -/
theorem starWeightedSchema_hamiltonian (c : Set ℕ) {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) :
    (starWeightedSchema c).hamiltonian K = diagonalHamiltonian (starWeightedEnergy c K) := by
  classical
  have hterm : ∀ s : Finset (Fin n),
      localOpOn (starSites c K s) ((starWeightedSchema c).localTerm K s) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x : sites c K → Fin 2 =>
          (if ∃ t : starSites c K s, ((t : sites c K) : Finset (Fin n)) = s ∧ x t ≠ 0
            then (1 : ℂ) else 0) / ((starSites c K s).card : ℂ)) := fun s => by
    rw [starWeightedSchema_localTerm c hK]
    exact localOpOn_diagonal (L := fun _ => Fin 2) _ _
  rw [HamiltonianSchema.hamiltonian, sumLocalTerms]
  simp only [hterm]
  rw [← map_sum]
  congr 1
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, starWeightedEnergy]
    rw [← Finset.sum_subset (Finset.subset_univ (sites c K)) fun s _ hs => by
      rw [if_neg, zero_div]
      rintro ⟨t, ht, -⟩
      exact hs (ht ▸ t.1.2)]
    rw [← Finset.sum_coe_sort (sites c K)]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hx : x t ≠ 0
    · rw [if_pos ((exists_starSite_eq_iff t x).2 hx), if_pos hx, Complex.ofReal_one]
    · rw [if_neg fun h => hx ((exists_starSite_eq_iff t x).1 h), if_neg hx, Complex.ofReal_zero]
  · simp [Matrix.diagonal_apply_ne _ hxy]

/-- The energy of a configuration in the part of the weighted schema made of the terms of the
sets in `F`: a qubit away from the state `0` on a site that belongs to `F` adds the inverse of
the number of the sites in the closed star of its site. -/
noncomputable def starWeightedPartEnergy (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (F : Finset (Finset (Fin n))) (x : sites c K → Fin 2) : ℝ :=
  ∑ t : sites c K, if (t : Finset (Fin n)) ∈ F then
    (if x t ≠ 0 then (1 : ℝ) else 0) / (starSites c K (t : Finset (Fin n))).card else 0

/-- The sum of the terms of the weighted schema over the sets in `F` is diagonal in the basis
of configurations, with the energies `starWeightedPartEnergy`. -/
theorem sum_localOpOn_starWeightedSchema (c : Set ℕ) {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K)
    (F : Finset (Finset (Fin n))) :
    ∑ s ∈ F, localOpOn (L := fun _ : sites c K => Fin 2) (starSites c K s)
        ((starWeightedSchema c).localTerm K s) =
      diagonalHamiltonian (starWeightedPartEnergy c K F) := by
  classical
  have hterm : ∀ s : Finset (Fin n),
      localOpOn (starSites c K s) ((starWeightedSchema c).localTerm K s) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x : sites c K → Fin 2 =>
          (if ∃ t : starSites c K s, ((t : sites c K) : Finset (Fin n)) = s ∧ x t ≠ 0
            then (1 : ℂ) else 0) / ((starSites c K s).card : ℂ)) := fun s => by
    rw [starWeightedSchema_localTerm c hK]
    exact localOpOn_diagonal (L := fun _ => Fin 2) _ _
  simp only [hterm]
  rw [← map_sum]
  congr 1
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, starWeightedPartEnergy]
    rw [← Finset.sum_filter_add_sum_filter_not F fun s => s ∈ sites c K]
    rw [Finset.sum_eq_zero (s := F.filter fun s => s ∉ sites c K) fun s hs => by
      rw [if_neg, zero_div]
      rintro ⟨t, ht, -⟩
      exact (Finset.mem_filter.1 hs).2 (ht ▸ t.1.2), add_zero]
    have hF : F.filter (fun s => s ∈ sites c K) = (sites c K).filter fun s => s ∈ F := by
      ext s
      simp only [Finset.mem_filter]
      tauto
    rw [hF, Finset.sum_filter, ← Finset.sum_coe_sort (sites c K), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases htF : (t : Finset (Fin n)) ∈ F
    · rw [if_pos htF, if_pos htF]
      by_cases hx : x t ≠ 0
      · rw [if_pos ((exists_starSite_eq_iff t x).2 hx), if_pos hx]
        push_cast
        rfl
      · rw [if_neg fun h => hx ((exists_starSite_eq_iff t x).1 h), if_neg hx, zero_div,
          zero_div, Complex.ofReal_zero]
    · rw [if_neg htF, if_neg htF, Complex.ofReal_zero]
  · simp [Matrix.diagonal_apply_ne _ hxy]

/-- The energies of a part of the weighted schema are not negative. -/
theorem starWeightedPartEnergy_nonneg (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (F : Finset (Finset (Fin n))) (x : sites c K → Fin 2) :
    0 ≤ starWeightedPartEnergy c K F x :=
  Finset.sum_nonneg fun t _ => by
    split_ifs <;> positivity

/-- The configuration with all qubits in the state `0` has the energy `0` in every part of the
weighted schema. -/
theorem starWeightedPartEnergy_zero (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (F : Finset (Finset (Fin n))) : starWeightedPartEnergy c K F 0 = 0 :=
  Finset.sum_eq_zero fun t _ => by simp

/-- A configuration with a qubit away from the state `0` on a site that belongs to `F` has a
positive energy in the part of the weighted schema made of the terms of `F`. -/
theorem starWeightedPartEnergy_pos (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (F : Finset (Finset (Fin n))) (x : sites c K → Fin 2) (t : sites c K)
    (htF : (t : Finset (Fin n)) ∈ F) (hx : x t ≠ 0) : 0 < starWeightedPartEnergy c K F x := by
  have hmem : t ∈ starSites c K (t : Finset (Fin n)) :=
    mem_starSites.2 (by rw [Finset.union_self]; exact (mem_sites.1 t.2).1)
  have hcard : 0 < (starSites c K (t : Finset (Fin n))).card := Finset.card_pos.2 ⟨t, hmem⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun t : sites c K =>
    if (t : Finset (Fin n)) ∈ F then
      (if x t ≠ 0 then (1 : ℝ) else 0) / (starSites c K (t : Finset (Fin n))).card else 0)
    (fun t _ => by split_ifs <;> positivity) (Finset.mem_univ t))
  rw [if_pos htF, if_pos hx]
  positivity

/-- A part of the weighted schema that holds the term of no site has all its energies zero. -/
theorem starWeightedPartEnergy_eq_zero (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (F : Finset (Finset (Fin n))) (hF : ∀ t : sites c K, (t : Finset (Fin n)) ∉ F)
    (x : sites c K → Fin 2) : starWeightedPartEnergy c K F x = 0 :=
  Finset.sum_eq_zero fun t _ => if_neg (hF t)

/-- In the whole weighted schema only the configuration with all qubits in the state `0` has
the energy `0`. -/
theorem starWeightedEnergy_pos (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (x : sites c K → Fin 2) (hx : x ≠ 0) : 0 < starWeightedEnergy c K x := by
  obtain ⟨t, ht⟩ : ∃ t, x t ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hmem : t ∈ starSites c K (t : Finset (Fin n)) :=
    mem_starSites.2 (by rw [Finset.union_self]; exact (mem_sites.1 t.2).1)
  have hcard : 0 < (starSites c K (t : Finset (Fin n))).card := Finset.card_pos.2 ⟨t, hmem⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun t : sites c K =>
    (if x t ≠ 0 then (1 : ℝ) else 0) / (starSites c K (t : Finset (Fin n))).card)
    (fun t _ => by split_ifs <;> positivity) (Finset.mem_univ t))
  rw [if_pos ht]
  positivity

/-- The real eigenvalues of the Hamiltonian of the weighted schema are the energies of the
configurations. -/
theorem hasEigenvalue_starWeightedSchema_iff (c : Set ℕ) {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) (E : ℝ) :
    Module.End.HasEigenvalue (((starWeightedSchema c).hamiltonian K :
        EuclideanSpace ℂ (sites c K → Fin 2) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin 2)) :
        EuclideanSpace ℂ (sites c K → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (sites c K → Fin 2))
        (E : ℂ) ↔ E ∈ Set.range (starWeightedEnergy c K) := by
  rw [starWeightedSchema_hamiltonian c hK]
  exact hasEigenvalue_diagonalHamiltonian_iff _ E

/-- The energies of the weighted schema are not negative. -/
theorem starWeightedEnergy_nonneg (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (x : sites c K → Fin 2) : 0 ≤ starWeightedEnergy c K x :=
  Finset.sum_nonneg fun t _ => by
    split_ifs <;> positivity

/-- The configuration with all qubits in the state `0` has the energy `0`. -/
theorem starWeightedEnergy_zero (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n)) :
    starWeightedEnergy c K 0 = 0 :=
  Finset.sum_eq_zero fun t _ => by simp

/-- The configuration with one qubit in the state `1`, on the site `t`, and the others in the
state `0` has the energy `1 / N`, with `N` the number of the sites in the closed star of `t`. -/
theorem starWeightedEnergy_single (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (t : sites c K) :
    starWeightedEnergy c K (Pi.single t 1) =
      1 / ((starSites c K (t : Finset (Fin n))).card : ℝ) := by
  classical
  rw [starWeightedEnergy, Finset.sum_eq_single t]
  · rw [Pi.single_eq_same, if_pos (by decide)]
  · intro t' _ ht'
    rw [Pi.single_eq_of_ne ht', if_neg (by simp), zero_div]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- With a qubit on each vertex, the sites of a complex on `n` vertices are `n` in number. -/
theorem card_sites_one (K : AbstractSimplicialComplex (Fin n)) : (sites {1} K).card = n := by
  classical
  have h : sites {1} K = Finset.univ.map
      ⟨fun v : Fin n => ({v} : Finset (Fin n)), Finset.singleton_injective⟩ := by
    ext t
    rw [mem_sites]
    simp only [Set.mem_singleton_iff, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨K.singleton_mem v, Finset.card_singleton v⟩
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- With a qubit on each vertex, the closed star of a vertex that is joined to every vertex
holds all the `n` qubits. -/
theorem card_starSites_of_forall_mem {K : AbstractSimplicialComplex (Fin n)} {v : Fin n}
    (hv : ∀ w, {v, w} ∈ K.faces) : (starSites {1} K {v}).card = n := by
  classical
  have h : starSites {1} K {v} = Finset.univ := by
    ext t
    simp only [Finset.mem_univ, iff_true]
    rw [mem_starSites]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (mem_sites.1 t.2).2
    rw [hw, Finset.union_comm, ← Finset.insert_eq]
    exact hv w
  rw [h, Finset.card_univ, Fintype.card_coe, card_sites_one]

end Quantum
