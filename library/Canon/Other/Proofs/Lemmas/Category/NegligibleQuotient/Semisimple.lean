import Canon.Other.Proofs.Lemmas.Category.LocalDecomposition
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Spherical
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.Category.Splitting.Abelian
import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Semisimplification

Let `C` be an idempotent complete additive spherical category over an algebraically closed field in
which every nilpotent endomorphism has trace zero. An object with local endomorphism ring then
becomes zero or simple in the quotient by negligible morphisms, according as its dimension vanishes
or not, and two such objects which are not isomorphic become orthogonal. So a family of
representatives of the objects with local endomorphism rings and non-zero dimension splits the
quotient.

## Main statements

* `Canon.NegligibleQuotient.isSplittingFamily_functor`
* `Canon.NegligibleQuotient.catDim_eq_zero_of_retract_tensor`
* `Canon.NegligibleQuotient.isFiniteSemisimpleSpherical`
* `Canon.NegligibleQuotient.hasFiniteBiproducts`
* `Canon.IsSplittingFamily.isFusionCategory`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.NegligibleQuotient

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A local ring has no idempotents other than zero and one. -/
lemma eq_zero_or_one_of_isIdempotentElem {R : Type*} [Ring R] [IsLocalRing R] {e : R}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel e 1) with hu | hu
  · exact .inr (hu.mul_eq_left.1 he)
  · exact .inl (hu.mul_right_eq_zero.1 (by rw [sub_mul, one_mul, he.eq, sub_self]))

/-- An endomorphism of an object with local endomorphism ring is invertible or nilpotent. -/
lemma isUnit_or_isNilpotent_end {P : C} [IsLocalRing (End P)] [FiniteDimensional k (P ⟶ P)]
    (f : End P) : IsUnit f ∨ IsNilpotent f :=
  have : FiniteDimensional k (End P) := inferInstanceAs (FiniteDimensional k (P ⟶ P))
  isUnit_or_isNilpotent (k := k) (fun _ => eq_zero_or_one_of_isIdempotentElem) f

/-- Over an algebraically closed field an endomorphism of an object with local endomorphism ring is
a scalar plus a nilpotent. -/
lemma exists_isNilpotent_sub_smul [IsAlgClosed k] {P : C} [IsLocalRing (End P)]
    [FiniteDimensional k (P ⟶ P)] (f : End P) :
    ∃ c : k, IsNilpotent (f - c • (1 : End P)) := by
  have : FiniteDimensional k (End P) := inferInstanceAs (FiniteDimensional k (P ⟶ P))
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k f
  refine ⟨c, (isUnit_or_isNilpotent_end (k := k) _).resolve_left fun hu => hc ?_⟩
  rw [spectrum.mem_resolventSet_iff, ← neg_sub, Algebra.algebraMap_eq_smul_one]
  exact hu.neg

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsAdditiveSpherical k C]

include k in
/-- A morphism between objects with local endomorphism rings which are not isomorphic vanishes in
the quotient. -/
lemma map_eq_zero_of_isEmpty_iso (htr : ∀ (X : C) (f : X ⟶ X),
    IsNilpotent (End.of f) → catTrace f = 0) {P Q : C} [IsLocalRing (End P)]
    [IsLocalRing (End Q)] (h : IsEmpty (P ≅ Q)) (f : P ⟶ Q) : (functor C).map f = 0 := by
  have := IsAdditiveSpherical.finiteDimensional (k := k) Q Q
  rw [← (functor C).map_zero, map_eq_map_iff, sub_zero]
  intro g
  refine htr Q _ ((isUnit_or_isNilpotent_end (k := k) (End.of (g ≫ f))).resolve_left fun hu => ?_)
  have : IsIso (g ≫ f) := (isUnit_iff_isIso _).1 hu
  obtain ⟨e⟩ := nonempty_iso_of_retract (P := Q) (Q := P) (inv (g ≫ f) ≫ g) f
    (by rw [Category.assoc, IsIso.inv_hom_id]) (one_ne_zero (α := End Q))
  exact h.false e.symm

/-- Every endomorphism of an object with local endomorphism ring becomes a scalar in the
quotient. -/
lemma exists_map_eq_smul [IsAlgClosed k] (htr : ∀ (X : C) (f : X ⟶ X),
    IsNilpotent (End.of f) → catTrace f = 0) {P : C} [IsLocalRing (End P)]
    (f : P ⟶ P) : ∃ c : k, (functor C).map f = c • 𝟙 ((functor C).obj P) := by
  have := IsAdditiveSpherical.finiteDimensional (k := k) P P
  obtain ⟨c, hc⟩ := exists_isNilpotent_sub_smul (k := k) (End.of f)
  refine ⟨c, ?_⟩
  refine Eq.trans ?_ (congrArg (c • ·) ((functor C).map_id P))
  show (functor C).map f = (functor C).map (c • 𝟙 P)
  rw [map_eq_map_iff]
  intro g
  refine htr P _ ((isUnit_or_isNilpotent_end (k := k) (End.of (g ≫ (f - c • 𝟙 P)))).resolve_left
    fun hu => ?_)
  obtain ⟨n, hn⟩ := hc
  obtain ⟨u, hu⟩ := hu
  have h1 : End.of (f - c • 𝟙 P) * (End.of g * (u⁻¹ : (End P)ˣ)) = 1 := by
    rw [← mul_assoc]
    exact Units.mul_inv_eq_one.2 hu.symm
  have h2 := pow_mul_pow_eq_one n h1
  rw [show End.of (f - c • 𝟙 P) ^ n = 0 from hn, zero_mul] at h2
  exact zero_ne_one h2

/-- An object with local endomorphism ring and dimension zero becomes zero in the quotient. -/
lemma map_id_eq_zero_iff [IsAlgClosed k] (htr : ∀ (X : C) (f : X ⟶ X),
    IsNilpotent (End.of f) → catTrace f = 0) {P : C} [IsLocalRing (End P)] :
    (functor C).map (𝟙 P) = 0 ↔ catDim P = 0 := by
  have := IsAdditiveSpherical.finiteDimensional (k := k) P P
  rw [← (functor C).map_zero, map_eq_map_iff, sub_zero]
  refine ⟨fun h => by simpa [catDim, catTrace] using h (𝟙 P), fun h g => ?_⟩
  obtain ⟨c, hc⟩ := exists_isNilpotent_sub_smul (k := k) (End.of g)
  rw [Category.comp_id, show g = c • 𝟙 P + (g - c • 𝟙 P) by abel, catTrace_add, catTrace_smul,
    show catTrace (g - c • 𝟙 P) = 0 from htr P _ hc]
  rw [show catTrace (𝟙 P) = catDim P by simp [catDim, catTrace], h, smul_zero, add_zero]

/-- An object with local endomorphism ring and dimension zero spreads dimension zero to the
retracts of its tensor products. -/
theorem catDim_eq_zero_of_retract_tensor [IsAlgClosed k]
    (htr : ∀ (X : C) (f : X ⟶ X), IsNilpotent (End.of f) → catTrace f = 0) {P Z W : C}
    [IsLocalRing (End P)] (hP : catDim P = 0) (r : Retract Z (P ⊗ W)) : catDim Z = 0 := by
  have h : IsNegligible (𝟙 P) := by
    have h0 := (map_id_eq_zero_iff (k := k) htr).2 hP
    rwa [← (functor C).map_zero, map_eq_map_iff, sub_zero] at h0
  have h1 : IsNegligible (r.i ≫ (𝟙 P ▷ W) ≫ r.r) :=
    ((h.whiskerRight W).comp_right r.r).comp_left r.i
  rw [id_whiskerRight, Category.id_comp, r.retract] at h1
  simpa [catDim, catTrace] using h1 (𝟙 Z)

variable [IsAlgClosed k] [IsIdempotentComplete C]

/-- Representatives of the objects with local endomorphism rings and non-zero dimension split the
quotient by negligible morphisms. -/
theorem isSplittingFamily_functor
    (htr : ∀ (X : C) (f : X ⟶ X), IsNilpotent (End.of f) → catTrace f = 0) {ι : Type i} (J : ι → C)
    (hloc : ∀ a, IsLocalRing (End (J a))) (hdim : ∀ a, catDim (J a) ≠ 0)
    (hiso : ∀ a b, a ≠ b → IsEmpty (J a ≅ J b))
    (hall : ∀ P : C, IsLocalRing (End P) → catDim P ≠ 0 → ∃ a, Nonempty (P ≅ J a)) :
    IsSplittingFamily k fun a => (functor C).obj (J a) where
  eq_zero a b hab f := by
    obtain ⟨f, rfl⟩ := (functor C).map_surjective f
    have := hloc a; have := hloc b
    exact map_eq_zero_of_isEmpty_iso (k := k) htr (hiso a b hab) f
  exists_smul a f := by
    obtain ⟨f, rfl⟩ := (functor C).map_surjective f
    have := hloc a
    exact exists_map_eq_smul htr f
  id_ne_zero a h := by
    have := hloc a
    refine hdim a ((map_id_eq_zero_iff (k := k) htr).1 ?_)
    rw [(functor C).map_id, h]
  id_mem_span X := by
    have := fun Y Z : C => IsAdditiveSpherical.finiteDimensional (k := k) Y Z
    obtain ⟨n, Y, s, r, -, -, hsum, hY, -⟩ := exists_local_decomposition k X.as
    show 𝟙 ((functor C).obj X.as) ∈ _
    rw [← (functor C).map_id, ← hsum, Functor.map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    have := hY t
    by_cases ht : catDim (Y t) = 0
    · rw [← Category.id_comp (s t), Functor.map_comp, Functor.map_comp,
        (map_id_eq_zero_iff (k := k) htr).2 ht, Limits.zero_comp, Limits.comp_zero]
      exact zero_mem _
    · obtain ⟨a, ⟨e⟩⟩ := hall (Y t) (hY t) ht
      refine Submodule.subset_span ⟨a, (functor C).map (r t ≫ e.hom),
        (functor C).map (e.inv ≫ s t), ?_⟩
      rw [← Functor.map_comp, Category.assoc, e.hom_inv_id_assoc]

/-- The quotient by negligible morphisms is finite semisimple spherical when the objects with local
endomorphism rings and non-zero dimension fall into finitely many classes. -/
theorem isFiniteSemisimpleSpherical
    (htr : ∀ (X : C) (f : X ⟶ X), IsNilpotent (End.of f) → catTrace f = 0) {ι : Type i} [Fintype ι]
    (J : ι → C) (hloc : ∀ a, IsLocalRing (End (J a))) (hdim : ∀ a, catDim (J a) ≠ 0)
    (hiso : ∀ a b, a ≠ b → IsEmpty (J a ≅ J b))
    (hall : ∀ P : C, IsLocalRing (End P) → catDim P ≠ 0 → ∃ a, Nonempty (P ≅ J a)) :
    IsFiniteSemisimpleSpherical k (NegligibleQuotient C) := by
  have := IsAdditiveSpherical.toIsSpherical (k := k) (C := C)
  let e := Fintype.equivFin ι
  have hs := isSplittingFamily_functor (k := k) htr (J ∘ e.symm) (fun a => hloc _) (fun a => hdim _)
    (fun a b hab => hiso _ _ (e.symm.injective.ne hab)) fun P hP hP' => by
      obtain ⟨a, ha⟩ := hall P hP hP'
      exact ⟨e a, by simpa using ha⟩
  exact
    { toIsAdditiveSpherical := isAdditiveSpherical
      nondegenerate := isNondegenerateSpherical C
      exists_completeSimpleFamily := ⟨_, _, hs.isCompleteSimpleFamily k⟩ }

open Limits in
/-- The quotient of a category with finite biproducts by its negligible morphisms has them too. -/
theorem hasFiniteBiproducts {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C] [HasFiniteBiproducts C] :
    HasFiniteBiproducts (NegligibleQuotient C) where
  out _ :=
    { has_biproduct := fun f => HasBiproduct.mk
        ⟨(functor C).mapBicone (biproduct.bicone fun j => (f j).as),
          isBilimitOfPreserves (functor C) (biproduct.isBilimit fun j => (f j).as)⟩ }

end Canon.NegligibleQuotient

namespace Canon

open Limits

universe v' u'

/-- An abelian additive spherical rigid category split by a finite family is a fusion category. -/
theorem IsSplittingFamily.isFusionCategory {k : Type} [Field k] {Q : Type u'} [Category.{v'} Q]
    [Abelian Q] [Linear k Q] [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear k Q]
    [RigidCategory Q] [PivotalCategory Q] [IsAdditiveSpherical k Q] {ι : Type} [Fintype ι]
    {s : ι → Q} (h : IsSplittingFamily k s) : IsFusionCategory k Q where
  isSemisimpleObject X := by
    classical
    obtain ⟨n, idx, b, hb, hpt⟩ := h.exists_fin_bicone X
    exact ⟨n, fun a => s (idx a), fun a => h.simple _, b, hb, ⟨eqToIso hpt.symm⟩⟩
  finiteDimensional_hom := IsAdditiveSpherical.finiteDimensional
  finite_simpleClass := h.finite_simpleClass
  finrank_end_unit :=
    ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ Q)))
      (IsAdditiveSpherical.unit_bijective (k := k) (C := Q))).finrank_eq.symm).trans
        (Module.finrank_self k)

end Canon

end
