import Canon.Lemmas.MainEquivalence.AffineQuotient.BasisSums
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.InjectiveSections
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.AffineGenerator
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.AffineSections

/-!
# Sheaves over a field as sums

Over the spectrum of a field, a sheaf in degree zero is a sum of copies of the structure sheaf, one
for each member of a basis of its sections.  The sheaf of a representation on a classifying stack is
such a sum over the trivial torsor.

## Main results

* `MainEquivalence.nonempty_isColimit_of_isOverResolution`: sheaves over a field.
* `MainEquivalence.nonempty_isColimit_sections`: sheaves of representations.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftHoPull commShiftToColours

variable {k : Type u} [Field k] [CharZero k]

/-- An initial dg point over an ordinary algebra gives an initial point over it. -/
theorem exists_isStronglyInitial_discreteVertex {T : Prestack k}
    {v : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v) {A : CommAlgCat.{u} k}
    (hA : IsOverResolution v A) :
    ∃ z : T.points _⦋0⦌,
      IsStronglyInitial z ∧ T.proj.app _ z = DerivedGeometry.discreteVertex A := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base T
  have hp : leftFibrations T.proj := T.property
  have hv' : IsStronglyInitial v.1.1 :=
    (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) T).isStronglyInitial_app hv
  have h : T.proj.app _ v.1.1 =
      (toAnimated k).app (op ⦋0⦌) ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm A)) :=
    v.2.trans (congrArg ((toAnimated k).app (op ⦋0⦌)) hA)
  obtain ⟨j, hj⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).exists_edge
    (nerveEquiv.symm A)
  obtain ⟨c, e, hc, he⟩ := hp.exists_edge_lift v.1.1 (j.ofEq h.symm rfl)
  have he' : IsInvertibleEdge e := by
    refine (isInvertibleEdge_iff_edge e).2 (hp.isInvertibleEdge_of_map (e := e.edge) ?_)
    rw [he]
    exact (isInvertibleEdge_iff_edge j).1 hj
  exact ⟨c, hv'.of_invStruct he'.nonempty_invStruct.some, hc⟩

/-- Maps between different shifts of an object vanish if those to the object do. -/
theorem eq_zero_of_subsingleton_shift {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    {O : C} (h : ∀ n : ℤ, n ≠ 0 → Subsingleton (O⟦n⟧ ⟶ O)) {a b : ℤ} (hab : a ≠ b)
    (f : O⟦a⟧ ⟶ O⟦b⟧) : f = 0 := by
  have := h (a + -b) (by lia)
  have : Subsingleton (O⟦a⟧⟦-b⟧ ⟶ O) :=
    (((shiftFunctorAdd C a (-b)).app O).homFromEquiv).symm.subsingleton
  exact (SatakeTheory.MainEquivalence.subsingleton_hom_shift_of_neg this).elim _ _

section Field

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {P : Prestack k} {y : (dgPoints P : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
  (hyk : IsOverResolution y (CommAlgCat.of k k)) {W : ColoursQCoh hm P}
  (hW : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hm P))⟦n⟧ ⟶ W)) {J : Type*}
  {u : J → (𝟙_ _ ⟶ W)}

include hy hyk hW in
/-- **Sheaves over a field** in degree zero are sums of copies of the structure sheaf, one for each
member of a basis of their sections. -/
theorem nonempty_isColimit_of_isOverResolution [Small.{u} J]
    (hu : Function.Bijective fun c : J →₀ k =>
      c.sum fun j a => (colourFunction hm P (algebraMap k _ a) : 𝟙_ _ ⟶ 𝟙_ _) ≫ u j) :
    Nonempty (IsColimit (Cofan.mk W u)) := by
  have := hasCoproductsColours hm P
  obtain ⟨z, hz, hzk⟩ := exists_isStronglyInitial_discreteVertex hy hyk
  obtain ⟨χ, -⟩ := exists_algEquiv_functionAt hy hyk
  have hk : Function.Bijective (algebraMap k (End (SatakeTheory.CoarseFunctor.unitObject P))) :=
    (Function.Bijective.of_comp_iff' χ.bijective _).1
      ((congrArg Function.Bijective (funext χ.commutes)).mpr Function.bijective_id)
  refine nonempty_isColimit_of_bijective_sum
    (ρ := (colourFunction hm P).toRingHom.comp (algebraMap k _))
    ((colourFunction hm P).bijective.comp hk)
    (factorsFiniteSums_unit (isPerfectArtinStack_of_isStronglyInitial hy)).2
    (fun X hX => SatakeTheory.MainEquivalence.isZero_of_forall_unit_hom hz fun m f => ?_)
    (fun a b hab f => eq_zero_of_subsingleton_shift
      (fun n hn => subsingleton_unit_shift_hom_unit hz hzk hn) hab f) hW hu
  exact (SatakeTheory.MainEquivalence.subsingleton_hom_shift_of_neg
    ⟨fun a b => (hX _ a).trans (hX _ b).symm⟩).elim _ _

omit hy hyk hW in
/-- Maps from shifts of the unit to pullbacks. -/
theorem subsingleton_unit_shift_colours {B : Prestack k} {m : P ⟶ B}
    {K : StableHomotopy (isStableCategory_qcoh B)} {O : ColoursQCoh hm B}
    (i : (toColours hm B).obj K ≅ O) {n : ℤ}
    (h : Subsingleton ((SatakeTheory.CoarseFunctor.unitObject P)⟦n⟧ ⟶ (hoPull m).obj K)) :
    Subsingleton ((𝟙_ (ColoursQCoh hm P))⟦n⟧ ⟶ (pullbackColourMap hm m).obj O) :=
  ((Functor.FullyFaithful.ofFullyFaithful (toColours hm P)).homEquiv.trans
    ((((toColours hm P).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso
      (unitColour hm P)).homCongr ((toColoursPull hm m).app K ≪≫
        (pullbackColourMap hm m).mapIso i))).subsingleton_congr.1 h

end Field

section Sections

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {P B : Prestack k} {m : P ⟶ B} {K : StableHomotopy (isStableCategory_qcoh B)}
  {O : ColoursQCoh hm B} (i : (toColours hm B).obj K ≅ O) {V : Type u} [AddCommGroup V] [Module k V]
  (t : V ≃ₗ[k] (SatakeTheory.CoarseFunctor.unitObject P ⟶ (hoPull m).obj K)) {J : Type*}

/-- Combinations of a basis of the sections. -/
theorem sum_colourFunction_comp (e : Module.Basis J k V) (c : J →₀ k) :
    (c.sum fun j a => (colourFunction hm P (algebraMap k _ a) : 𝟙_ _ ⟶ 𝟙_ _) ≫
      sectionVector hm i m (t (e j))) = sectionVector hm i m (t (e.repr.symm c)) := by
  rw [e.repr_symm_apply, Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [← sectionVector_comp, map_smul]
  congr 1
  rw [Algebra.algebraMap_eq_smul_one]
  exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (Category.id_comp _))

end Sections

section Torsor

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {H : Type u}
  [CommRing H] [HopfAlgebra k H] {BG : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)

omit [Quasicategory (DGAlgebra k)] in
/-- The slice under the trivial torsor is the spectrum of the field. -/
theorem exists_isOverResolution_field :
    ∃ y : (dgPoints (pointSlice BG (η.left.app _ (trivialTorsor k H))) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial y ∧ IsOverResolution y (CommAlgCat.of k k) := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift
    (D := nerveMap (TrivialTorsors.toBase k H)) (x := η.left) (Over.w η)
  obtain ⟨y, hy, hpy⟩ := exists_isStronglyInitial_origin hs
  exact ⟨y, hy, isOverResolution_of_map _ hpy (isOverResolution_of_resolved hs.1 _)⟩

variable {η} {V : Comod.{u, u, u} k H} {M : (QCoh BG : SSet.{u + 1}) _⦋0⦌}
  (hM : IsRepresentationClass η (inDegreeZero V) (sheafClass M))

omit [Quasicategory (DGAlgebra k)] in
include hM in
/-- The sheaf of a representation has no cohomology over the trivial torsor. -/
theorem subsingleton_shift_unit_of_isRepresentationClass {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((SatakeTheory.CoarseFunctor.unitObject _)⟦n⟧ ⟶
      (hoPull (trivialTorsorMap η)).obj (hoObj M)) :=
  have h := (((hoPull (trivialTorsorMap η)).commShiftIso (-n)).app
    (hoObj M)).homToEquiv.subsingleton_congr.1
      (subsingleton_unit_shift_of_isRepresentationClass hM hn)
  ((shiftEquiv' _ n (-n) (add_neg_cancel n)).toAdjunction.homEquiv _ _).subsingleton_congr.2 h

include hM in
/-- **The sheaf of a representation over the trivial torsor** is a sum of copies of the structure
sheaf, one for each vector of a basis. -/
theorem nonempty_isColimit_sections {N : ColoursQCoh hm BG}
    (i : (toColours hm BG).obj (hoObj M) ≅ N)
    (t : V.carrier ≃ₗ[k]
      (SatakeTheory.CoarseFunctor.unitObject _ ⟶ (hoPull (trivialTorsorMap η)).obj (hoObj M)))
    {J : Type*} [Small.{u} J] (e : Module.Basis J k V.carrier) :
    Nonempty (IsColimit (Cofan.mk _ fun j =>
      sectionVector hm i (trivialTorsorMap η) (t (e j)))) := by
  obtain ⟨y, hy, hyk⟩ := exists_isOverResolution_field η
  refine nonempty_isColimit_of_isOverResolution hy hyk (fun n hn =>
    subsingleton_unit_shift_colours i (subsingleton_shift_unit_of_isRepresentationClass hM hn)) ?_
  exact (congrArg Function.Bijective (funext fun c => (sum_colourFunction_comp i t e c).symm)).mp
    ((sectionVector hm i (trivialTorsorMap η)).bijective.comp
      (t.bijective.comp e.repr.symm.bijective))

end Torsor

end MainEquivalence
