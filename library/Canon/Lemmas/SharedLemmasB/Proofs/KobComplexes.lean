/-
Bar-Natan's categories of complexes of cobordisms, in the two forms.
-/
import Canon.BarNatan.Kob
import Canon.Lemmas.SharedLemmasB.Proofs.LocalRelationsWithEnds

/-!
# Bar-Natan's category `Kob(k)`: the two definitions agree

`BarNatan.Kob k` consists of the complexes of formal sums of smoothings whose terms are zero outside
a bounded range of degrees, `Canon.BarNatan.Kob ℤ k` of those with finitely many summands in all
degrees together.  A term outside the range may be a sum of several zero objects, so the conditions
differ, but only up to isomorphism of complexes.

## Main results

* `SharedLemmasB.KobComplexes.isoClosure_finiteSummands`: the two conditions of finite length agree up
  to isomorphism.
* `SharedLemmasB.KobComplexes.equivalence`: the two categories are equivalent, for every number of
  ends, by reading each cobordism in the other form (`equivalenceIso`).
-/

namespace SharedLemmasB.KobComplexes

open CategoryTheory Limits

universe v u

section General

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The complexes of formal sums with finitely many summands in all degrees together. -/
abbrev finiteSummands (C : Type u) [Category.{v} C] [Preadditive C] :
    ObjectProperty (CochainComplex (Mat_ C) ℤ) :=
  fun K => Finite (Σ r, (K.X r).ι)

/-- The formal sum without summands is a zero object. -/
theorem isZero_of_isEmpty (M : Mat_ C) [IsEmpty M.ι] : IsZero M :=
  (IsZero.iff_id_eq_zero M).2 (Mat_.hom_ext _ _ fun i => isEmptyElim i)

/-- A complex with finitely many summands is zero outside a bounded range of degrees. -/
theorem finiteSummands_le : finiteSummands C ≤ BarNatan.finiteLength (Mat_ C) := by
  intro K hK
  have hK : Finite (Σ r, (K.X r).ι) := hK
  obtain ⟨b, hb⟩ := (Set.finite_range fun x : Σ r, (K.X r).ι => x.1).bddAbove
  obtain ⟨a, ha⟩ := (Set.finite_range fun x : Σ r, (K.X r).ι => x.1).bddBelow
  refine ⟨a, b, fun i hi => ?_⟩
  have : IsEmpty (K.X i).ι := ⟨fun x => by
    have h₁ := hb ⟨⟨i, x⟩, rfl⟩
    have h₂ := ha ⟨⟨i, x⟩, rfl⟩
    simp only at h₁ h₂
    omega⟩
  exact isZero_of_isEmpty _

/-- The terms of a complex may be replaced by isomorphic ones. -/
theorem exists_iso_of_forall_iso (K : CochainComplex C ℤ) (X : ℤ → C) (e : ∀ i, X i ≅ K.X i) :
    ∃ L : CochainComplex C ℤ, L.X = X ∧ Nonempty (K ≅ L) := by
  refine ⟨{ X := X, d := fun i j => (e i).hom ≫ K.d i j ≫ (e j).inv, shape := ?_, d_comp_d' := ?_ },
    rfl, ⟨HomologicalComplex.Hom.isoOfComponents (fun i => (e i).symm) ?_⟩⟩
  · intro i j h
    rw [K.shape i j h, zero_comp, comp_zero]
  · intro i j l _ _
    simp
  · intro i j _
    simp

/-- A complex that is zero outside a bounded range of degrees is isomorphic to one with finitely
many summands. -/
theorem finiteLength_le_isoClosure :
    BarNatan.finiteLength (Mat_ C) ≤ (finiteSummands C).isoClosure := by
  classical
  rintro K ⟨a, b, h⟩
  obtain ⟨L, hL, hKL⟩ := exists_iso_of_forall_iso K
    (fun i => if i ∈ Finset.Icc a b then K.X i else ⟨Empty, Empty.elim⟩) fun i => by
      by_cases hi : i ∈ Finset.Icc a b
      · rw [if_pos hi]
      · rw [if_neg hi]
        exact (isZero_of_isEmpty ⟨Empty, Empty.elim⟩).iso (h i (by
          rw [Finset.mem_Icc] at hi
          omega))
  refine ⟨L, ?_, hKL⟩
  refine Finite.of_surjective (α := Σ r : Finset.Icc a b, (L.X r).ι) (fun x => ⟨x.1, x.2⟩) ?_
  rintro ⟨r, x⟩
  by_cases hr : r ∈ Finset.Icc a b
  · exact ⟨⟨⟨r, hr⟩, x⟩, rfl⟩
  · have hX : L.X r = ⟨Empty, Empty.elim⟩ := (congrFun hL r).trans (if_neg hr)
    exact (hX ▸ x : (⟨Empty, Empty.elim⟩ : Mat_ C).ι).elim

instance (C : Type u) [Category.{v} C] [Preadditive C] :
    (BarNatan.finiteLength C).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨a, b, h⟩ => ⟨a, b, fun i hi =>
    (h i hi).of_iso ((HomologicalComplex.eval C _ i).mapIso e).symm⟩

/-- The two conditions of finite length agree up to isomorphism of complexes. -/
theorem isoClosure_finiteSummands :
    (finiteSummands C).isoClosure = BarNatan.finiteLength (Mat_ C) :=
  le_antisymm ((ObjectProperty.isoClosure_le_iff _ _).2 finiteSummands_le)
    finiteLength_le_isoClosure

instance : (ObjectProperty.ιOfLE (finiteSummands_le (C := C))).IsEquivalence :=
  (ObjectProperty.isEquivalence_ιOfLE_iff _).2 finiteLength_le_isoClosure

end General

section Kob

variable {k : ℕ}

instance : (CobordismsWithEnds.toUndotted k).mapMat_.IsEquivalence where
  faithful := ⟨fun h => Mat_.hom_ext _ _ fun i j =>
    (CobordismsWithEnds.toUndotted k).map_injective (congrFun (congrFun h i) j)⟩
  full := ⟨fun f => ⟨fun i j => (CobordismsWithEnds.toUndotted k).preimage (f i j),
    Mat_.hom_ext _ _ fun _ _ => (CobordismsWithEnds.toUndotted k).map_preimage _⟩⟩
  essSurj := ⟨fun M => ⟨⟨M.ι, fun i =>
      BarNatan.Cob3l.of (Smoothings.equiv.symm (M.X i).smoothing)⟩,
    ⟨eqToIso (congrArg (Mat_.mk M.ι) (funext fun i => congrArg Canon.BarNatan.UndottedCob.mk
      (Smoothings.equiv.apply_symm_apply (M.X i).smoothing)))⟩⟩⟩

/-- The complexes of the two kinds of cobordisms correspond. -/
noncomputable abbrev complexes (k : ℕ) : CochainComplex (Mat_ (BarNatan.Cob3l k)) ℤ ≌
    CochainComplex (Mat_ (Canon.BarNatan.UndottedCob ℤ k)) ℤ :=
  (CobordismsWithEnds.toUndotted k).mapMat_.asEquivalence.mapHomologicalComplex _

/-- Under the correspondence of the complexes those of finite length are the same. -/
theorem inverseImage_finiteLength (k : ℕ) :
    (BarNatan.finiteLength (Mat_ (Canon.BarNatan.UndottedCob ℤ k))).inverseImage
        (complexes k).functor = BarNatan.finiteLength (Mat_ (BarNatan.Cob3l k)) := by
  have h : ∀ M, IsZero ((CobordismsWithEnds.toUndotted k).mapMat_.obj M) ↔ IsZero M := fun M =>
    ⟨fun hM => (IsZero.iff_id_eq_zero M).2
      ((CobordismsWithEnds.toUndotted k).mapMat_.map_injective (hM.eq_of_src _ _)),
      Functor.map_isZero _⟩
  ext K
  exact exists_congr fun a => exists_congr fun b => forall_congr' fun i => imp_congr_right fun _ =>
    h (K.X i)

/-- **The two categories `Kob(k)` are equivalent**: the complexes of finite length of formal sums
of smoothings with `k` ends correspond, and so do the chain maps.  The right side is
`Canon.BarNatan.Kob ℤ k` by definition. -/
noncomputable def equivalence (k : ℕ) : BarNatan.Kob k ≌
    (finiteSummands (Canon.BarNatan.UndottedCob ℤ k)).FullSubcategory :=
  ((complexes k).congrFullSubcategory (inverseImage_finiteLength k)).trans
    (ObjectProperty.ιOfLE finiteSummands_le).asEquivalence.symm

/-- The equivalence reads the entries of the differentials and of the chain maps in the other
form. -/
noncomputable def equivalenceIso (k : ℕ) :
    (equivalence k).functor ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ (CobordismsWithEnds.toUndotted k).mapMat_.mapHomologicalComplex _ :=
  Functor.isoWhiskerLeft ((complexes k).congrFullSubcategory (inverseImage_finiteLength k)).functor
    (Functor.isoWhiskerRight (ObjectProperty.ιOfLE finiteSummands_le).asEquivalence.counitIso
      (ObjectProperty.ι _))

end Kob

end SharedLemmasB.KobComplexes
