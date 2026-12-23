import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.FurtherNotions.NilpotentTensor.UnitSums
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.SimpleClassSubcategory

/-!
# Central series of fusion categories

A central series of a fusion category is a sequence of fusion subcategories, from the whole
category to the trivial subcategory, each containing the products of the simple objects of the one
before it with their duals.  The upper central series lies below every central series term by term.

## Main results

* `TensorCat.IsThickMonoidal.isSerreTensorSubcategory`: a fusion subcategory of a fusion category
  is a tensor Serre subcategory, and `TensorCat.isThickMonoidal_of_isSerreTensorSubcategory`
  is the converse;
* `TensorCat.isUpperCentralNilpotent_iff_exists_isCentralSeries`: the upper central series of a
  fusion category over an algebraically closed field reaches the trivial subcategory exactly when
  the category has a central series.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

/-- The classes `Q 0, Q 1, …` of objects form a central series of length `n`: `Q 0` holds all
objects, each `Q (m + 1)` contains the product of every simple object of `Q m` with its right dual,
and the unit object is the only simple object of `Q n`.  The classes contain the unit object and
are closed under tensor products, direct sums and retracts. -/
structure IsCentralSeries {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
    (Q : ℕ → ObjectProperty C) (n : ℕ) : Prop where
  zero (X : C) : Q 0 X
  isThickMonoidal (m : ℕ) : IsThickMonoidal (Q m)
  tensor (m : ℕ) (X Y : C) [ExactPairing X Y] : Simple X → Q m X → Q (m + 1) (X ⊗ Y)
  last (X : C) : Simple X → Q n X → Nonempty (X ≅ 𝟙_ C)

/-- In a fusion category over an algebraically closed field, the unit object is the only simple
object that lies in every fusion subcategory. -/
theorem nonempty_iso_unit_of_forall_isThickMonoidal (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    {X : C} (hs : Simple X) (hX : ∀ P : ObjectProperty C, IsThickMonoidal P → P X) :
    Nonempty (X ≅ 𝟙_ C) := by
  classical
  have hP : IsThickMonoidal (ofSimpleClasses {SimpleClass.unit k C}) := by
    refine isThickMonoidal_ofSimpleClasses k _ rfl fun i j l hi hj hl => ?_
    rw [Set.mem_singleton_iff] at hi hj ⊢
    subst hi hj
    rw [SimpleClass.fusionCoeff_unit_left k (IsLocallyFinite.exists_eq_smul_id_of_simple k)] at hl
    by_contra h
    exact hl (if_neg fun h' => h h'.symm)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  have h : SimpleClass.mk X = SimpleClass.unit k C :=
    hX _ hP _ ⟨e.hom, fun h0 => Simple.not_isZero X (by
      rw [IsZero.iff_id_eq_zero, ← e.inv_hom_id, h0, comp_zero])⟩
  obtain ⟨e'⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  exact ⟨e.symm ≪≫ eqToIso (by rw [h]) ≪≫ e'⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-- A tensor Serre subcategory of an abelian monoidal category contains the unit object and is
closed under tensor products, retracts and direct sums of two objects. -/
theorem isThickMonoidal_of_isSerreTensorSubcategory {Q : ObjectProperty C}
    (hQ : Q.IsSerreTensorSubcategory) : IsThickMonoidal Q := by
  obtain ⟨hS, hm, -⟩ := hQ
  exact { hm with
    of_retract := fun r h => Q.prop_of_mono r.i h
    prop_biprod := fun {X Y} b hb hX hY => by
      have hse : (ShortComplex.mk b.inl b.snd (by simp)).ShortExact :=
        (ShortComplex.Splitting.mk b.fst b.inr b.inl_fst b.inr_snd
          (IsBilimit.binary_total hb)).shortExact
      exact Q.prop_X₂_of_shortExact hse hX hY }

/-- The terms of the upper central series contain the unit object and are closed under tensor
products, direct sums and retracts. -/
theorem isThickMonoidal_adjointSeries (m : ℕ) : IsThickMonoidal (adjointSeries C m) := by
  cases m with
  | zero => exact isThickMonoidal_top
  | succ m =>
    have h : adjointSeries C (m + 1) = sInf {Q | Q.IsSerreTensorSubcategory ∧
        ∀ X : C, Simple X → adjointSeries C m X → Q (X ⊗ Xᘁ)} := by
      ext X
      simp only [sInf_apply, iInf_Prop_eq]
      exact ⟨fun hX Q => hX Q.1 Q.2.1 Q.2.2, fun hX Q h₁ h₂ => hX ⟨Q, h₁, h₂⟩⟩
    rw [h]
    exact IsThickMonoidal.sInf _ fun Q hQ => isThickMonoidal_of_isSerreTensorSubcategory hQ.1

variable (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [IsFusion k C]

include k

/-- A fusion subcategory of a fusion category is a tensor Serre subcategory: monomorphisms and
epimorphisms split, and the duals of its objects lie in it. -/
theorem IsThickMonoidal.isSerreTensorSubcategory (P : ObjectProperty C) [IsThickMonoidal P] :
    P.IsSerreTensorSubcategory := by
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  refine ⟨?_, inferInstance, fun X hX =>
    ⟨IsThickMonoidal.prop_rightDual k P (X := X) hX, IsThickMonoidal.prop_leftDual k P (X := X) hX⟩⟩
  refine
    { toContainsZero := inferInstance
      toIsClosedUnderSubobjects := ⟨fun {X Y} f _ hY => ?_⟩
      toIsClosedUnderQuotients := ⟨fun {X Y} f _ hX => ?_⟩
      toIsClosedUnderExtensions := ⟨fun {S} hS h₁ h₃ => ?_⟩ }
  · have := IsSemisimple.isSplitEpi_of_epi (cokernel.π f)
    have hs : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_cokernel f }
    let s : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).Splitting :=
      ShortComplex.Splitting.ofExactOfSection _ hs.exact (section_ (cokernel.π f))
        (IsSplitEpi.id _) hs.mono_f
    exact P.prop_of_retract ⟨f, s.r, s.f_r⟩ hY
  · have := IsSemisimple.isSplitEpi_of_epi f
    exact P.prop_of_retract ⟨section_ f, f, IsSplitEpi.id f⟩ hX
  · have := hS.epi_g
    have := IsSemisimple.isSplitEpi_of_epi S.g
    let s : S.Splitting :=
      ShortComplex.Splitting.ofExactOfSection _ hS.exact (section_ S.g) (IsSplitEpi.id _) hS.mono_f
    exact IsThickMonoidal.prop_biprod
      { pt := S.X₂, fst := s.r, snd := S.g, inl := S.f, inr := s.s
        inl_fst := s.f_r, inl_snd := S.zero, inr_fst := s.s_r, inr_snd := s.s_g }
      (isBinaryBilimitOfTotal _ s.id) h₁ h₃

/-- The upper central series of a fusion category reaches the trivial subcategory exactly when
the category has a central series. -/
theorem isUpperCentralNilpotent_iff_exists_isCentralSeries :
    IsUpperCentralNilpotent C ↔ ∃ (Q : ℕ → ObjectProperty C) (n : ℕ), IsCentralSeries Q n := by
  let _ : RigidCategory C := {}
  refine (FurtherNotions.isUpperCentralNilpotent_iff_exists_le k).trans ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    refine ⟨adjointSeries C, n, fun _ => trivial, isThickMonoidal_adjointSeries, ?_, ?_⟩
    · intro m X Y _ hs hX Q hQ h
      have := isThickMonoidal_of_isSerreTensorSubcategory hQ
      exact IsThickMonoidal.prop_of_iso Q
        (whiskerLeftIso X (rightDualIso (inferInstance : ExactPairing X Xᘁ) ‹_›)) (h X hs hX)
    · exact fun X hs hX => nonempty_iso_unit_of_forall_isThickMonoidal k hs fun P _ =>
        hn P (IsThickMonoidal.isSerreTensorSubcategory k P) X hX
  · rintro ⟨Q, n, hQ⟩
    have hle : ∀ m, adjointSeries C m ≤ Q m := by
      intro m
      induction m with
      | zero => exact fun X _ => hQ.zero X
      | succ m ih =>
        have := hQ.isThickMonoidal (m + 1)
        exact fun Y hY => hY (Q (m + 1)) (IsThickMonoidal.isSerreTensorSubcategory k (Q (m + 1)))
          fun X hX hXm => hQ.tensor m X Xᘁ hX (ih X hXm)
    refine ⟨n, fun R hR X hX => ?_⟩
    have := isThickMonoidal_of_isSerreTensorSubcategory hR
    have := hQ.isThickMonoidal n
    refine IsThickMonoidal.prop_of_forall_out k R fun a ha => ?_
    obtain ⟨e⟩ := hQ.last a.out inferInstance (prop_out_of_finrank_ne_zero k (Q n)
      (IsLocallyFinite.exists_eq_smul_id_of_simple k) (hle n X hX) a ha)
    exact IsThickMonoidal.prop_of_iso R e.symm R.prop_unit

end TensorCat
