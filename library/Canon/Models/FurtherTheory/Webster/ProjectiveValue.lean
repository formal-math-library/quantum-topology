/-
Values of derived tensor products at projective modules.
-/
import Canon.FoamCategories.Webster.DerivedCategory.Sanity
import Canon.Lemmas.FurtherTheory.Webster.FreeCorner
import Canon.Lemmas.KhovanovStudies.WebsterDerived.ProjectiveValue

/-!
# Values of derived tensor products at projective modules

On a projective module in one homological degree the derived tensor product with a bimodule `P` is
the tensor product with `P`, in the same homological degree. So where a corner of `P` is free, the
value is a projective module with shifted degrees.

## Main results

* `FurtherTheory.Webster.nonempty_derivedTensor_single_iso`: the value at a projective module.
* `FurtherTheory.Webster.nonempty_derivedTensor_projObj_iso`: the value at a free corner.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FoamCat.WebsterDerivedSanity (single)
open FloerLinks.Webster (HasUpperResolutions projObj)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- A module that is in homological degree `p` alone is zero in the others. -/
theorem isZero_single_X (M : Mod C Q D ls ν) {p n : ℤ} (h : n ≠ p) :
    IsZero ((single C Q D M p).obj.X n) := by
  show IsZero (if n = p then M else GradedModuleCatB.fdZero k _)
  rw [if_neg h]
  exact KhovanovStudies.WebsterDerived.isZero_fdZero

/-- Complexes without differentials are isomorphic if their terms are. -/
def isoOfZeroDiff {V : Type*} [Category V] [HasZeroMorphisms V] {K L : CochainComplex V ℤ}
    (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0) (e : ∀ n, K.X n ≅ L.X n) : K ≅ L :=
  HomologicalComplex.Hom.isoOfComponents e fun i j _ => by rw [hK, hL, comp_zero, zero_comp]

/-- The term of a module in its homological degree. -/
def singleXIso (M : Mod C Q D ls ν) {p n : ℤ} (h : n = p) : (single C Q D M p).obj.X n ≅ M :=
  eqToIso (if_pos h)

/-- Isomorphic modules in one homological degree. -/
def singleIso {M N : Mod C Q D ls ν} (e : M ≅ N) (p : ℤ) : single C Q D M p ≅ single C Q D N p :=
  ObjectProperty.isoMk _ (isoOfZeroDiff (fun _ _ => rfl) (fun _ _ => rfl) fun n =>
    if h : n = p then singleXIso M h ≪≫ e ≪≫ (singleXIso N h).symm
    else (isZero_single_X M h).iso (isZero_single_X N h))

/-- A functor applied to each term of a module in one homological degree. -/
def termwiseSingleIso (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive]
    (hF : IsDegreeBounded C Q D F) (M : Mod C Q D ls ν) (p : ℤ) :
    (termwise F hF).obj (single C Q D M p) ≅ single C Q D (F.obj M) p :=
  ObjectProperty.isoMk _ (isoOfZeroDiff (fun _ _ => F.map_zero _ _) (fun _ _ => rfl) fun n =>
    if h : n = p then F.mapIso (singleXIso M h) ≪≫ (singleXIso _ h).symm
    else (F.map_isZero (isZero_single_X M h)).iso (isZero_single_X _ h))

/-- A module in one homological degree with shifted degrees. -/
def shiftSingleIso (a : ℤ) (M : Mod C Q D ls ν) (p : ℤ) :
    (shiftComplex C Q D ls ν a 0).obj (single C Q D M p) ≅
      single C Q D ((gradingShift C Q D ls ν (-a)).obj M) p :=
  ObjectProperty.isoMk _ (isoOfZeroDiff
    (fun _ _ => (congrArg (gradingShift C Q D ls ν (-a)).map (smul_zero _)).trans
      ((gradingShift C Q D ls ν (-a)).map_zero _ _)) (fun _ _ => rfl) fun n =>
    if h : n = p then (gradingShift C Q D ls ν (-a)).mapIso
      (singleXIso M ((add_zero n).trans h)) ≪≫ (singleXIso _ h).symm
    else ((gradingShift C Q D ls ν (-a)).map_isZero
      (isZero_single_X M fun h' => h ((add_zero n).symm.trans h'))).iso (isZero_single_X _ h))

variable {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
  {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}

/-- **The value at a projective module** is its tensor product with the bimodule. -/
theorem nonempty_derivedTensor_single_iso (hres : HasUpperResolutions C Q D ls ν)
    (hK : IsDerivedTensor P K) (M : Mod C Q D ls ν) [hM : Projective M] (p : ℤ) :
    Nonempty (K.obj ((scaledQuasiIso C Q D ls ν).Q.obj (single C Q D M p)) ≅
      (scaledQuasiIso C Q D ls' ν').Q.obj (single C Q D ((tensorWith P).obj M) p)) := by
  obtain ⟨e⟩ := ShortProofs.Webster.nonempty_iso_of_isDerivedTensor hres P hK
    (R := single C Q D M p) fun n => by
      by_cases h : n = p
      · exact Projective.of_iso (singleXIso M h).symm hM
      · exact (isZero_single_X M h).projective
  exact ⟨e ≪≫ (scaledQuasiIso C Q D ls' ν').Q.mapIso (termwiseSingleIso _ _ M p)⟩

variable {t : StendhalTriple ls ν} {t' : StendhalTriple ls' ν'}

/-- The projective module of a triple is projective. -/
theorem projective_projObj : Projective (projObj C Q D t) :=
  (FloerLinks.Webster.projective_iff _).2
    (TensorProductAlgebra.projModule (form C D) (symmetrizer C D) Q ls t).property.2

/-- **The value at a free corner** is the projective module of its end with shifted degrees. -/
theorem nonempty_derivedTensor_projObj_iso (hres : HasUpperResolutions C Q D ls ν)
    (hK : IsDerivedTensor P K) {x : P.carrier} (h : IsFreeCorner Q t t' x) {z : ℤ}
    (hz : x ∈ P.deg (-z)) (p : ℤ) :
    Nonempty (K.obj ((scaledQuasiIso C Q D ls ν).Q.obj (single C Q D (projObj C Q D t) p)) ≅
      (shift C Q D ls' ν' z 0).obj
        ((scaledQuasiIso C Q D ls' ν').Q.obj (single C Q D (projObj C Q D t') p))) := by
  have := projective_projObj (C := C) (Q := Q) (D := D) (t := t)
  obtain ⟨e⟩ := nonempty_derivedTensor_single_iso hres hK (projObj C Q D t) p
  obtain ⟨e'⟩ := nonempty_tensorWith_projObj_iso P h hz
  exact ⟨e ≪≫ (scaledQuasiIso C Q D ls' ν').Q.mapIso
    (singleIso e'.symm p ≪≫ (shiftSingleIso z _ p).symm)⟩

end FurtherTheory.Webster

end
