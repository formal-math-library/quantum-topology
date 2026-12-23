import Canon.Lemmas.AlgebraicGeometry.SeparatedEqualiserIdeal
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries

/-!
# Agreement with the entries of a tuple of distinct points

A point in the graphs of a tuple of distinct points agrees with each of the entries over an open
part of the spectrum, and these parts are disjoint.

## Main results

* `SatakeTheory.Tori.eq_of_agrees`: a point agrees with at most one entry.
* `SatakeTheory.Tori.exists_opens_agrees_iff`: agreement is an open condition.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {J : Type u}
  {R : CommAlgCat.{u} k}

/-- A point agrees with at most one entry of a tuple of distinct points. -/
theorem eq_of_agrees [Nontrivial R] {a : (incidenceFunctor X J).obj R}
    (ha : IsDistinctTuple ((incidenceTuple X J).app _ a)) {i j : J} (hi : Agrees a i)
    (hj : Agrees a j) : i = j := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  exact ha (CommAlgCat.of k (R ⧸ m)) (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m))
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm)
    (congrArg (_ ≫ ·) (hi.symm.trans hj))

/-- The reduction of a field is a field. -/
theorem isField_reduction (hR : IsField R) :
    IsField ((CommAlgCat.nilradicalReduction k).obj R) := by
  let := hR.toField
  refine (Ideal.Quotient.maximal_ideal_iff_isField_quotient (nilradical R)).1 ?_
  rw [nilradical_eq_zero]
  exact Ideal.bot_isMaximal

/-- **Agreement with an entry of a tuple of distinct points is an open condition.** -/
theorem exists_opens_agrees_iff [Finite J] [IsSeparated X.hom]
    {a : (incidenceFunctor X J).obj ((CommAlgCat.nilradicalReduction k).obj R)}
    (ha : IsDistinctTuple ((incidenceTuple X J).app _ a)) (i : J) :
    ∃ U : TopologicalSpace.Opens (PrimeSpectrum R), ∀ (R' : CommAlgCat.{u} k) (f : R ⟶ R'),
      Agrees ((incidenceFunctor X J).map ((CommAlgCat.nilradicalReduction k).map f) a) i ↔
        Set.range (PrimeSpectrum.comap f.hom.toRingHom) ⊆ (U : Set _) := by
  choose K hK using fun j => exists_ideal_forall_map_comp_eq_iff a.down.1.2 (a.down.1.1 j)
  let Z : J → Set (PrimeSpectrum R) := fun j =>
    PrimeSpectrum.zeroLocus {x | Ideal.Quotient.mk (nilradical R) x ∈ K j}
  have h₁ (j : J) (R' : CommAlgCat.{u} k) (f : R ⟶ R') :
      Agrees ((incidenceFunctor X J).map ((CommAlgCat.nilradicalReduction k).map f) a) j ↔
        Set.range (PrimeSpectrum.comap f.hom.toRingHom) ⊆ Z j := by
    refine (hK j _ ((CommAlgCat.nilradicalReduction k).map f)).trans ⟨?_, fun h y hy => ?_⟩
    · rintro h _ ⟨q, rfl⟩ x hx
      exact nilradical_le_prime q.asIdeal (Ideal.Quotient.eq_zero_iff_mem.1 (h hx))
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 (nilpotent_iff_mem_prime.2
        fun q hq => h ⟨⟨q, hq⟩, rfl⟩ hy))
  let κ (q : PrimeSpectrum R) : CommAlgCat.{u} k := CommAlgCat.of k q.asIdeal.ResidueField
  let r (q : PrimeSpectrum R) : R ⟶ κ q :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R q.asIdeal.ResidueField)
  have h₂ (j : J) (q : PrimeSpectrum R) : q ∈ Z j ↔
      Agrees ((incidenceFunctor X J).map ((CommAlgCat.nilradicalReduction k).map (r q)) a) j := by
    have hr (q' : PrimeSpectrum (κ q)) : PrimeSpectrum.comap (r q).hom.toRingHom q' = q := by
      obtain rfl : q' = ⊥ := Subsingleton.elim (α := PrimeSpectrum q.asIdeal.ResidueField) _ _
      exact PrimeSpectrum.ext (Ideal.ext fun x => Ideal.algebraMap_residueField_eq_zero)
    refine Iff.trans ⟨?_, fun h => ?_⟩ (h₁ j (κ q) (r q)).symm
    · rintro h _ ⟨q', rfl⟩
      exact (hr q').symm ▸ h
    · exact hr ⊥ ▸ h ⟨⊥, rfl⟩
  have hκ (q : PrimeSpectrum R) : IsField ((CommAlgCat.nilradicalReduction k).obj (κ q)) :=
    isField_reduction (Field.toIsField q.asIdeal.ResidueField)
  have hZ : Z i = (⋃ j : {j // j ≠ i}, Z j)ᶜ := by
    refine Set.ext fun q => ⟨fun h h' => ?_, fun h => ?_⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h'
      have := (hκ q).nontrivial
      have hq := ha.map ((CommAlgCat.nilradicalReduction k).map (r q))
      rw [← NatTrans.naturality_apply] at hq
      exact j.2 (eq_of_agrees hq ((h₂ j q).1 hj) ((h₂ i q).1 h))
    · obtain ⟨j, -, hj⟩ :=
        agreesAmong_univ a _ (hκ q) ((CommAlgCat.nilradicalReduction k).map (r q))
      by_contra hi
      exact h (Set.mem_iUnion.2 ⟨⟨j, fun e => hi (e ▸ (h₂ j q).2 hj)⟩, (h₂ j q).2 hj⟩)
  refine ⟨⟨Z i, ?_⟩, h₁ i⟩
  rw [hZ, isOpen_compl_iff]
  exact isClosed_iUnion_of_finite fun j => PrimeSpectrum.isClosed_zeroLocus _

end SatakeTheory.Tori

end
