/-
Lusztig's form of the generic quantum group, with regular coefficients, and its specialisation.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationRelation

/-!
# Lusztig's form with regular coefficients and its specialisation

* `Uq.lusztigRel`: the relation between the combinations of elements of Lusztig's form whose
  coefficients are regular at `ζ` and their images at `ζ`.
-/

noncomputable section

namespace QuantumGroup.Uq

open Subring

section Relation

variable {I : Type*} {k : Type*} [Field k] [CharZero k] (C : CartanDatum I) (ζ : kˣ)

/-- The pairs of an element of Lusztig's form and of its image at `ζ`. -/
def lusztigPairs : Subring (RootLatticeUq C × RestrictedUq (RootDatum.rootLattice C) k ζ) :=
  ((lusztigForm ℤ ℚ (RootDatum.rootLattice C)).val.toRingHom.prod
    (RestrictedUq.ofLusztigForm _ k ζ)).range

/-- The relation between the combinations of elements of Lusztig's form whose coefficients are
regular at `ζ` and their images. -/
def lusztigRel : Subring (RootLatticeUq C × RestrictedUq (RootDatum.rootLattice C) k ζ) :=
  scale (scalarRel k ζ) (lusztigPairs C ζ)

end Relation

variable {I : Type} [Fintype I] {k : Type*} [Field k] [CharZero k]
  {C : CartanDatum I} {ζ : kˣ}

omit [Fintype I] in
/-- The elements of Lusztig's form and their images. -/
theorem mk_mem_lusztigRel (x : lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    (x.1, RestrictedUq.ofLusztigForm _ k ζ x) ∈ lusztigRel C ζ :=
  le_scale ⟨x, rfl⟩

omit [Fintype I] in
/-- The `E_i`. -/
theorem E_mem_lusztigRel (i : I) :
    (E _ _ _ i, RestrictedUq.E (RootDatum.rootLattice C) k ζ i 1) ∈ lusztigRel C ζ := by
  rw [← dividedPower_one (genericParameter ℚ ^ C.d i) (E _ _ _ i)]
  exact mk_mem_lusztigRel ⟨_, dividedPower_E_mem_lusztigForm i 1⟩

omit [Fintype I] in
/-- The `F_i`. -/
theorem F_mem_lusztigRel (i : I) :
    (F _ _ _ i, RestrictedUq.F (RootDatum.rootLattice C) k ζ i 1) ∈ lusztigRel C ζ := by
  rw [← dividedPower_one (genericParameter ℚ ^ C.d i) (F _ _ _ i)]
  exact mk_mem_lusztigRel ⟨_, dividedPower_F_mem_lusztigForm i 1⟩

omit [Fintype I] in
/-- The `K_μ`. -/
theorem K_mem_lusztigRel (μ : I →₀ ℤ) :
    (K _ _ _ μ, RestrictedUq.K (RootDatum.rootLattice C) k ζ μ) ∈ lusztigRel C ζ :=
  mk_mem_lusztigRel ⟨_, K_mem_lusztigForm μ⟩

/-- **Lusztig's form has a basis**, which is one with regular coefficients, too. -/
theorem isLattice_lusztigRel (hC : C.IsFiniteType) :
    IsLattice (scalarRel k ζ) (lusztigRel C ζ) := by
  obtain ⟨ι, b, hb, hspan⟩ := exists_linearIndependent_span_eq_lusztigForm hC
    (RootDatum.rootLattice C)
  have hmem (i : ι) : b i ∈ lusztigForm ℤ ℚ (RootDatum.rootLattice C) := by
    rw [← Subalgebra.mem_toSubmodule, hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  refine IsLattice.scale ⟨ι, b, fun i => RestrictedUq.ofLusztigForm _ k ζ ⟨b i, hmem i⟩, hb, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : x.1 ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range b) := hspan ▸ x.2
  obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  let y (i : ι) : lusztigForm ℤ ℚ (RootDatum.rootLattice C) := ⟨b i, hmem i⟩
  have hy : (a.sum fun i c => c • y i : lusztigForm ℤ ℚ (RootDatum.rootLattice C)).1 =
      a.sum fun i c => c • b i := map_finsuppSum (lusztigForm ℤ ℚ (RootDatum.rootLattice C)).val _ _
  obtain rfl : a.sum (fun i c => c • y i) = x := Subtype.ext (hy.trans ha)
  refine ⟨a.mapRange (fun c : laurentSubalgebra ℤ ℚ =>
    ((c : RatFunc ℚ), RestrictedUq.specializationHom k ζ c)) (by simp), fun i => ?_, ?_⟩
  · rw [Finsupp.mapRange_apply]
    exact specializationHom_mem_scalarRel _
  · rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp)]
    exact Prod.ext hy ((map_finsuppSum (RestrictedUq.ofLusztigForm _ k ζ) _ _).trans
      (Finset.sum_congr rfl fun i _ => RestrictedUq.ofLusztigForm_smul _ _ _ _ _))

end QuantumGroup.Uq

end
