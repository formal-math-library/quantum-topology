import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Quantum.DiagonalLevels
import Canon.Lemmas.Quantum.SiteOperator
import Canon.Lemmas.Triangulation.Realization

/-!
# The schema that fixes the qubits of the neighbours

With a qubit on each vertex, the neighbour schema charges one unit at a vertex when the qubit of
one of its neighbours is away from `0`. Every vertex of a closed surface has a neighbour, so the
ground states are the multiples of `|0…0⟩`. The terms whose closed star lies next to one vertex
need not fix the qubit of that vertex, which only the terms of its neighbours do.

## Main definitions

* `Quantum.neighbourSchema`: the schema.

## Main results

* `Quantum.mem_groundSpace_neighbourSchema_iff`: its ground states on a closed surface.
* `Quantum.single_mem_groundSpace_sum_neighbourSchema`: a basis state that the terms of some of
  the vertices do not charge is a ground state of their sum.
-/

namespace Quantum

variable {n : ℕ}

/-- Every vertex of a complex that triangulates a closed surface has a neighbour: a vertex alone
in its simplices would be an open point of the surface. -/
theorem exists_adj_of_isSurfaceComplex {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) (v : Fin n) : ∃ u, (skeleton K).Adj v u := by
  obtain ⟨hC⟩ := hK
  by_contra! h
  have hsingle : K.openStarB v = {K.vertex v} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨K.vertex_mem_openStar_iff.2 rfl, fun y hy => ?_⟩
    obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 y.2
    have hvs := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys (ne_of_gt hy)
    have hzero : ∀ i, i ≠ v → (y : Fin n → ℝ) i = 0 := fun i hi => hys.2 i fun his =>
      h i ⟨hi.symm, subset_mem_faces hs (by simp [Finset.insert_subset_iff, hvs, his]) (by simp)⟩
    refine Subtype.ext (funext fun i => ?_)
    rw [AbstractSimplicialComplex.vertex_apply]
    split_ifs with hi
    · subst hi
      have h1 := (K.realization_subset_stdSimplex y.2).2
      rwa [Finset.sum_eq_single i (fun j _ hj => hzero j hj) (by simp)] at h1
    · exact hzero i hi
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) (K.vertex v)
  have hopen := e.isOpen_image_of_subset_source
    (e.open_source.inter (K.isOpen_openStar v)) Set.inter_subset_left
  rw [hsingle, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (mem_chart_source _ _)),
    Set.image_singleton] at hopen
  exact not_isOpen_singleton _ hopen

/-- The qubit configuration `x` of the closed star of the vertex set `s` has a qubit away from
`0` on a vertex other than `s` itself, `s` being a vertex. -/
def IsCharged {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)}
    (x : starSites {1} K s → Fin 2) : Prop :=
  s ∈ K.faces ∧ s.card = 1 ∧
    ∃ t : starSites {1} K s, ((t : sites {1} K) : Finset (Fin n)) ≠ s ∧ x t ≠ 0

open Classical in
/-- The neighbour schema: with a qubit on each vertex, the term of a vertex is the projector onto
the configurations of its closed star with a neighbour away from the state `0`. -/
noncomputable def neighbourSchema : HamiltonianSchema 2 {1} :=
  HamiltonianSchema.ofRule (fun _ _ => Matrix.diagonal fun x => if IsCharged x then 1 else 0)
    (fun K s => by
      refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
      ext x
      simp only [Pi.star_apply]
      split_ifs <;> simp)
    (fun K s hs => by
      rw [show (fun x : starSites {1} K s → Fin 2 => if IsCharged x then (1 : ℂ) else 0) =
        fun _ => 0 from funext fun x => if_neg fun h => hs h.1]
      exact Matrix.diagonal_zero)
    fun K K' s f _ _ hf x y x' y' h => by
      have hxy : x' = y' ↔ x = y := hf.config_eq_iff h
      have hex : IsCharged x' ↔ IsCharged x := by
        unfold IsCharged
        by_cases hs : s ∈ K.faces
        · have hss : s ∪ s ∈ K.faces := by rwa [Finset.union_self]
          have hcard : (s.image f).card = s.card :=
            Finset.card_image_of_injOn (hf.injOn_of_union_mem hss)
          simp only [hf.image_mem_faces_iff, hcard]
          refine and_congr_right fun _ => and_congr_right fun h1 => ⟨?_, ?_⟩
          · rintro ⟨t', ht', hx'⟩
            obtain ⟨t, ht⟩ := hf.exists_starSite_symm t'
            exact ⟨t, fun e => ht' (by rw [ht, e]), by rwa [← (h t t' ht).1]⟩
          · rintro ⟨t, ht, hx⟩
            obtain ⟨t', ht'⟩ := hf.exists_starSite t
            refine ⟨t', fun e => ht ?_, by rwa [(h t t' ht').1]⟩
            rw [hf.starSite_injective (t₁ := t)
              (t₂ := ⟨⟨s, mem_sites.2 ⟨hs, h1⟩⟩, mem_starSites.2 hss⟩) (by rw [← ht', e])]
        · simp [hf.image_mem_faces_iff, hs]
      simp only [Matrix.diagonal_apply, hxy, hex]

open Classical in
/-- The energy of a configuration in the part of the neighbour schema made of the terms of the
sets in `F`: the number of the vertices in `F` with a neighbour away from the state `0`. -/
noncomputable def neighbourEnergy (K : AbstractSimplicialComplex (Fin n))
    (F : Finset (Finset (Fin n))) (x : sites {1} K → Fin 2) : ℝ :=
  ((F.filter fun s => IsCharged fun t : starSites {1} K s => x t).card : ℝ)

/-- A sum of terms of the neighbour schema is diagonal in the basis of configurations. -/
theorem sum_localOpOn_neighbourSchema {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) (F : Finset (Finset (Fin n))) :
    ∑ s ∈ F, localOpOn (L := fun _ : sites {1} K => Fin 2) (starSites {1} K s)
        (neighbourSchema.localTerm K s) = diagonalHamiltonian (neighbourEnergy K F) := by
  classical
  have hterm : ∀ s : Finset (Fin n),
      localOpOn (L := fun _ : sites {1} K => Fin 2) (starSites {1} K s)
          (neighbourSchema.localTerm K s) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x : sites {1} K → Fin 2 =>
          if IsCharged (fun t : starSites {1} K s => x t) then (1 : ℂ) else 0) := fun s => by
    have h1 : neighbourSchema.localTerm K s = Matrix.diagonal
        fun x : starSites {1} K s → Fin 2 => if IsCharged x then (1 : ℂ) else 0 :=
      HamiltonianSchema.ofRule_localTerm hK s
    rw [h1]
    exact localOpOn_diagonal (L := fun _ => Fin 2) _ _
  simp only [hterm]
  rw [← map_sum]
  congr 1
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, neighbourEnergy]
    rw [Finset.sum_boole]
    push_cast
    rfl
  · simp [Matrix.diagonal_apply_ne _ hxy]

/-- A basis state without charge at the vertices in `F` is a ground state of their terms. -/
theorem single_mem_groundSpace_sum_neighbourSchema {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) (F : Finset (Finset (Fin n))) (x : sites {1} K → Fin 2)
    (hx : ∀ s ∈ F, ¬IsCharged fun t : starSites {1} K s => x t) :
    EuclideanSpace.single x (1 : ℂ) ∈
      groundSpace (∑ s ∈ F, localOpOn (L := fun _ : sites {1} K => Fin 2) (starSites {1} K s)
        (neighbourSchema.localTerm K s)) := by
  classical
  have h0 : neighbourEnergy K F x = 0 := by
    simp [neighbourEnergy, Finset.filter_eq_empty_iff.2 hx]
  rw [sum_localOpOn_neighbourSchema hK, mem_groundSpace_diagonalHamiltonian_iff _ 0
    ⟨⟨x, h0⟩, by rintro _ ⟨w, rfl⟩; exact Nat.cast_nonneg _⟩]
  intro w hw
  have : w ≠ x := fun e => hw (e ▸ h0)
  simp [this]

/-- On a closed surface the ground states of the neighbour schema are the multiples of
`|0…0⟩`. -/
theorem mem_groundSpace_neighbourSchema_iff {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) (ψ : EuclideanSpace ℂ (sites {1} K → Fin 2)) :
    ψ ∈ groundSpace (neighbourSchema.hamiltonian K) ↔ ∀ w, w ≠ 0 → ψ.ofLp w = 0 := by
  classical
  have h0 : neighbourEnergy K Finset.univ 0 = 0 := by simp [neighbourEnergy, IsCharged]
  rw [HamiltonianSchema.hamiltonian, sumLocalTerms, sum_localOpOn_neighbourSchema hK,
    mem_groundSpace_diagonalHamiltonian_iff _ 0
      ⟨⟨0, h0⟩, by rintro _ ⟨w, rfl⟩; exact Nat.cast_nonneg _⟩]
  refine forall_congr' fun w => imp_congr_left ⟨fun hw e => hw (e ▸ h0), fun hw => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := Function.ne_iff.1 hw
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (mem_sites.1 t.2).2
  obtain ⟨z, hz⟩ := exists_adj_of_isSurfaceComplex hK u
  have hmem : t ∈ starSites {1} K {z} :=
    mem_starSites.2 (by rw [hu, Finset.singleton_union]; exact hz.2)
  rw [neighbourEnergy, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  refine ⟨{z}, Finset.mem_filter.2 ⟨Finset.mem_univ _, K.singleton_mem z, Finset.card_singleton z,
    ⟨t, hmem⟩, fun e => hz.1 (Finset.singleton_injective (hu ▸ e)), ht⟩⟩

end Quantum
