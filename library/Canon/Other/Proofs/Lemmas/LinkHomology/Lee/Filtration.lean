import Canon.Other.Proofs.LinkHomology.Lee.Rasmussen
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Lattice

/-!
# The quantum filtration on Lee homology

The filtration is exhaustive and separated, so every non-zero class has exactly one degree, and
`s_min`, `s_max` are the least and greatest of these degrees.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable (D : LinkDiagram)

lemma leeFiltration_antitone : Antitone (leeFiltration D) := fun _ _ hij _ hv g hg =>
  hv g fun h => hg (hij.trans h)

lemma leeHomologyFiltration_antitone : Antitone (leeHomologyFiltration D) := fun _ _ hij =>
  Submodule.map_mono (Submodule.comap_mono (leeFiltration_antitone D hij))

lemma leeClass_surjective : Function.Surjective (leeClass D) := Submodule.mkQ_surjective _

variable {D}

lemma mem_leeHomologyFiltration {a : leeHomology D} {j : ℤ} :
    a ∈ leeHomologyFiltration D j ↔
      ∃ z : LinearMap.ker (leeDifferential D),
        (z : KhovanovGenerator D.toUnorientedDiagram → ℚ) ∈ leeFiltration D j ∧
        leeClass D z = a :=
  Submodule.mem_map

variable (D) in
/-- There is an index with all of the homology above it and one with nothing above it. -/
lemma exists_bounds :
    ∃ m M : ℤ, (∀ j ≤ m, leeHomologyFiltration D j = ⊤) ∧
      ∀ j, M < j → leeHomologyFiltration D j = ⊥ := by
  classical
  obtain ⟨m, hm⟩ := (Set.finite_range fun g : KhovanovGenerator D.toUnorientedDiagram =>
    g.quantumDegree).bddBelow
  obtain ⟨M, hM⟩ := (Set.finite_range fun g : KhovanovGenerator D.toUnorientedDiagram =>
    g.quantumDegree).bddAbove
  refine ⟨m, M, fun j hj => ?_, fun j hj => ?_⟩
  · rw [eq_top_iff]
    intro a _
    obtain ⟨z, rfl⟩ := leeClass_surjective D a
    exact mem_leeHomologyFiltration.2
      ⟨z, fun g hg => absurd (hj.trans (hm ⟨g, rfl⟩)) hg, rfl⟩
  · rw [eq_bot_iff]
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_leeHomologyFiltration.1 ha
    have hz0 : z = 0 := Subtype.ext (funext fun g =>
      hz g fun h => absurd (h.trans (hM ⟨g, rfl⟩)) (not_le.2 hj))
    rw [hz0, map_zero]
    exact zero_mem _

lemma HasFiltrationDegree.ne_zero {a : leeHomology D} {j : ℤ} (h : HasFiltrationDegree D a j) :
    a ≠ 0 := fun h0 => h.2 (h0 ▸ zero_mem _)

/-- A class of degree `j` lies in exactly the pieces of index at most `j`. -/
lemma HasFiltrationDegree.mem_iff {a : leeHomology D} {j : ℤ} (h : HasFiltrationDegree D a j)
    (k : ℤ) : a ∈ leeHomologyFiltration D k ↔ k ≤ j := by
  refine ⟨fun hk => ?_, fun hk => leeHomologyFiltration_antitone D hk h.1⟩
  by_contra hlt
  exact h.2 (leeHomologyFiltration_antitone D (by omega) hk)

/-- A class has at most one degree. -/
lemma HasFiltrationDegree.unique {a : leeHomology D} {j j' : ℤ} (h : HasFiltrationDegree D a j)
    (h' : HasFiltrationDegree D a j') : j = j' :=
  le_antisymm ((h'.mem_iff j).1 h.1) ((h.mem_iff j').1 h'.1)

lemma exists_hasFiltrationDegree {a : leeHomology D} (ha : a ≠ 0) :
    ∃ j, HasFiltrationDegree D a j := by
  obtain ⟨m, M, hm, hM⟩ := exists_bounds D
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun j => a ∈ leeHomologyFiltration D j)
    ⟨M, fun z hz => not_lt.1 fun hlt => ha (by simpa [hM z hlt] using hz)⟩
    ⟨m, by rw [hm m le_rfl]; trivial⟩
  exact ⟨j, hj, fun h => by have := hmax _ h; omega⟩

/-- The degrees of classes form a bounded set. -/
lemma bddBelow_degrees : BddBelow {j | ∃ a, HasFiltrationDegree D a j} := by
  obtain ⟨m, -, hm, -⟩ := exists_bounds D
  refine ⟨m, ?_⟩
  rintro j ⟨a, ha⟩
  exact (ha.mem_iff m).1 (by rw [hm m le_rfl]; trivial)

lemma bddAbove_degrees : BddAbove {j | ∃ a, HasFiltrationDegree D a j} := by
  obtain ⟨-, M, -, hM⟩ := exists_bounds D
  refine ⟨M, ?_⟩
  rintro j ⟨a, ha⟩
  by_contra hlt
  exact ha.ne_zero (by simpa [hM j (not_le.1 hlt)] using ha.1)

lemma sMin_le {a : leeHomology D} {j : ℤ} (h : HasFiltrationDegree D a j) : sMin D ≤ j :=
  csInf_le bddBelow_degrees ⟨a, h⟩

lemma le_sMax {a : leeHomology D} {j : ℤ} (h : HasFiltrationDegree D a j) : j ≤ sMax D :=
  le_csSup bddAbove_degrees ⟨a, h⟩

variable {D' : LinkDiagram}

/-- A map of the cycles that keeps boundaries and moves the filtration by at most `k`. -/
lemma mapQ_mem_leeHomologyFiltration {f : (KhovanovGenerator D.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D'.toUnorientedDiagram → ℚ)}
    {F : leeHomology D →ₗ[ℚ] leeHomology D'} {k : ℤ}
    (hF : ∀ z : LinearMap.ker (leeDifferential D), ∃ z' : LinearMap.ker (leeDifferential D'),
      (z' : KhovanovGenerator D'.toUnorientedDiagram → ℚ) = f z ∧
      F (leeClass D z) = leeClass D' z')
    (hf : ∀ j v, v ∈ leeFiltration D j → f v ∈ leeFiltration D' (j + k))
    {a : leeHomology D} {j : ℤ} (ha : a ∈ leeHomologyFiltration D j) :
    F a ∈ leeHomologyFiltration D' (j + k) := by
  obtain ⟨z, hz, rfl⟩ := mem_leeHomologyFiltration.1 ha
  obtain ⟨z', hz', hFz⟩ := hF z
  exact mem_leeHomologyFiltration.2 ⟨z', hz' ▸ hf j _ hz, hFz.symm⟩

/-- A linear map commuting with Lee's differentials, on homology. -/
noncomputable def leeHomologyMap (f : (KhovanovGenerator D.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D'.toUnorientedDiagram → ℚ))
    (hf : ∀ v, leeDifferential D' (f v) = f (leeDifferential D v)) :
    leeHomology D →ₗ[ℚ] leeHomology D' :=
  Submodule.mapQ _ _
    (f.restrict (p := LinearMap.ker (leeDifferential D)) (q := LinearMap.ker (leeDifferential D'))
      fun v hv => by rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.1 hv, map_zero])
    (by
      rintro ⟨v, hv⟩ ⟨w, hw⟩
      exact ⟨f w, by rw [hf, hw]; rfl⟩)

lemma leeHomologyMap_leeClass (f : (KhovanovGenerator D.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D'.toUnorientedDiagram → ℚ))
    (hf : ∀ v, leeDifferential D' (f v) = f (leeDifferential D v))
    (z : LinearMap.ker (leeDifferential D)) :
    ∃ z' : LinearMap.ker (leeDifferential D'),
      (z' : KhovanovGenerator D'.toUnorientedDiagram → ℚ) = f z ∧
      leeHomologyMap f hf (leeClass D z) = leeClass D' z' :=
  ⟨⟨f z, by rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.1 z.2, map_zero]⟩, rfl, rfl⟩

end Canon.LinkHomology
