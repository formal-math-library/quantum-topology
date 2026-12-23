import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.ZeroSectionPerfect

/-!
# The zero section of a perfect stack with quasi-smooth affines

When the affines smooth over an Artin stack are quasi-smooth, a coherent sheaf on the stack with
singular support in the zero section is perfect.  If the stack is perfect, the quasi-coherent
sheaves are therefore the Ind-completion of these sheaves.  Unlike
`LanglandsSpectral.isIndCompletion_supportedCoherent_of_isPerfectArtinStack` this asks nothing of
the values of the stack on general algebras.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 4.2.6.

## Main results

* `SatakeTheory.Tori.isIndCompletion_supportedCoherent_zeroSection`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet hiding fullSubcomplex

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  (h : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    Algebra.FiniteType k (algebraOf ((smoothPoints.algebra Y).app _ y)).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
include h

/-- Coherent sheaves with singular support in the zero section are perfect, when the affines smooth
over the stack are quasi-smooth. -/
theorem isPerfectObject_of_mem_zeroSection (hY : IsArtinStack Y)
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : x ∈ (supportedCoherent Y (zeroSectionCondition Y)).obj (op ⦋0⦌)) :
    IsPerfectObject Y x := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_smoothPoints Y
  refine LanglandsSpectral.isPerfectObject_of_descends_along (fun _ _ h => h.isDualisable) Y
    (smoothPoints Y).ι (descends_smoothPoints Y
      (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y hY)) fun y => ?_
  have hs := (vertex_mem_fullSubcomplex_iff x).1 hx y
  rw [sectionValue_eq_underlyingEvaluation,
    zeroSectionCondition_apply Y (fun y => (h y).1) fun y => (h y).2] at hs
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌)
      (F : (QCohTensor Y : SSet.{u + 1}) ⟶ DerivedGeometry.Mod v) (_ : F ≫ modProj v = qcohProj Y),
      Algebra.FiniteType k (algebraOf v).1.zeroHomology ∧ DG.IsQuasiSmoothAlgebra (algebraOf v) →
      IsCoherentWithSupport (algebraOf v) (DG.zeroSectionLocus (algebraOf v).1)
        ((F ≫ (DerivedGeometry.Mod v).ι).app _ x.1) →
      ∀ a, ((tupleOf ((F ≫ (DerivedGeometry.Mod v).ι).app _ x.1)).obj a).toDGModule.IsPerfect := by
    intro v F hF h hs
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    have : Algebra.FiniteType k R.1.zeroHomology := h.1
    exact LanglandsSpectral.isPerfect_of_isCoherentWithSupport_zeroSection R h.2
      ((underlyingMap F hF).app _ x) hs
  exact key _ _ (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) Y _).1 (h y)
    hs

/-- **The quasi-coherent sheaves on a perfect stack with quasi-smooth affines** are the
Ind-completion of the coherent sheaves with singular support in the zero section. -/
theorem isIndCompletion_supportedCoherent_zeroSection (hY : IsPerfectArtinStack Y) :
    IsIndCompletion.{u} (supportedCoherent Y (zeroSectionCondition Y)).ι := by
  obtain ⟨hA, ⟨hq, hcol, hgen⟩, hdual⟩ := hY
  have hq' : (supportedCoherent Y (zeroSectionCondition Y) : SSet.{u + 1}).Quasicategory :=
    quasicategory_fullSubcomplex _
  refine ⟨hq', hq, fun K hK p _ => hcol K hK p,
    (FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2
      (isFullyFaithful_fullSubcomplex_ι _),
    fun a => (hdual _).2 (isDualisable_of_isPerfectObject Y
      (fun _ _ h => h.isDualisable) (isPerfectObject_of_mem_zeroSection h hA a.2)),
    fun P hP hcl x => ?_⟩
  obtain ⟨S, -, hS, hS'⟩ := hgen.2
  obtain ⟨K, hK, p, c, hf, hp, hc, rfl⟩ := hS' x
  refine hcl K hK p c hf hc fun j => hP ⟨_, mem_supportedCoherent_of_isPerfectObject
    (fun y => ?_)
    (fun y => (zeroSectionCondition_apply Y (fun y => (h y).1) (fun y => (h y).2) y).ge)
      (isPerfectObject_of_isDualisable Y ((hdual _).1 (hS _ (hp j))))⟩
  have := (h y).1
  exact ⟨Algebra.FiniteType.isNoetherianRing k _, isCoherent_self _ (h y).2⟩

end SatakeTheory.Tori

end
