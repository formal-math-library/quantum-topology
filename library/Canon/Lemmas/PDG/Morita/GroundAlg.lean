import Canon.Algebra.PDG.Restrict

/-!
# The ground ring as a p-DG algebra

The ground ring in degree zero with the zero differential is a p-DG algebra (`PDG.Ground.alg`),
and its structure map into any p-DG algebra is a morphism (`PDG.Ground.unitHom`). Restriction
along it gives the underlying p-complexes.
-/

noncomputable section

namespace PDG.Ground

universe u

variable (k : Type u) [CommRing k] (p : ℕ) [Fact p.Prime] (δ : ℤ)

/-- The ground ring in degree zero, with the zero differential, as a p-DG algebra. -/
def alg : Alg k p δ where
  carrier := k
  grading i := if i = 0 then ⊤ else ⊥
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := by simp
          mul_mem := fun {i j} a b ha hb => by
            rcases eq_or_ne i 0 with rfl | hi
            · rcases eq_or_ne j 0 with rfl | hj
              · simp
              · simp_all
            · simp_all }
      isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (fun i => by
          rcases eq_or_ne i 0 with rfl | hi
          · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hj])
          · simp [hi])
        (eq_top_iff.2 (le_iSup_of_le 0 (by simp)))
      leibniz := fun a b => by simp
      map_mem := fun i a _ => by simp
      pow_eq_zero := zero_pow (Fact.out : p.Prime).ne_zero }

/-- The algebra map of the ground algebra is bijective. -/
theorem bijective_algebraMap : Function.Bijective (algebraMap k (alg k p δ).carrier) :=
  Function.bijective_id

variable {k p δ}

/-- The structure map of a p-DG algebra as a morphism from the ground algebra. -/
def unitHom (A : Alg k p δ) : AlgHom (alg k p δ) A where
  toNonUnitalAlgHom := (Algebra.ofId k A.carrier).toNonUnitalAlgHom
  map_mem i (c : k) hc := by
    change c ∈ (if i = 0 then (⊤ : Submodule k k) else ⊥) at hc
    change algebraMap k A.carrier c ∈ A.grading i
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c A.isPDGAlgebra.graded.one_mem
    · rw [if_neg hi, Submodule.mem_bot] at hc
      rw [hc, map_zero]
      exact zero_mem _
  map_d (c : k) := by
    change algebraMap k A.carrier 0 = A.d (algebraMap k A.carrier c)
    have h1 : A.d 1 = 0 := by
      have h := A.isPDGAlgebra.leibniz 1 1
      rw [one_mul, one_mul, mul_one] at h
      simpa using h
    rw [map_zero, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

/-- The structure map is unital. -/
theorem unitHom_map_one (A : Alg k p δ) : (unitHom A).toNonUnitalAlgHom 1 = 1 :=
  map_one (Algebra.ofId k A.carrier)

end PDG.Ground
