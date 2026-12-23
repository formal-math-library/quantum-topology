/-
Concordance of field theories of dimension 0|1 through their closed forms.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Supergeometry.OddTangentForms
import Canon.Lemmas.Supergeometry.UniversalOddPathEquivalence
import Canon.Manifold.DeRhamMap
import Canon.Supergeometry.Concordance
import Mathlib.Algebra.DirectSum.Basic

/-!
# Concordant field theories have cohomologous forms

A field theory of dimension `0|1` and degree `n` is its closed form of the parity of `n`. A
field theory over `X × ℝ` gives forms on the slices that differ by exact forms, and two forms
that differ by exact forms are slices of a closed form on `X × ℝ`. So concordance classes are
de Rham classes.

## Main definitions

* `Supermanifold.EuclideanFieldTheory.closedForm Φ`: the closed form of a field theory.
* `Supermanifold.EuclideanFieldTheory.deRhamClass Φ`: its class in `⊕ H^q`.

## Main results

* `Supermanifold.EuclideanFieldTheory.isConcordant_iff`: concordant means cohomologous.
* `Supermanifold.EuclideanFieldTheory.concordance_equivalence`: concordance is an equivalence
  relation.
* `Supermanifold.EuclideanFieldTheory.classEquiv`: concordance classes are de Rham classes.
* `Supermanifold.EuclideanFieldTheory.deRhamClass_pullback`: naturality.
-/

open CategoryTheory DirectSum
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH

namespace Supermanifold.EuclideanFieldTheory

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {n : ℤ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X] in
/-- Two values of one field theory agree, a universal family being given. -/
theorem hasValue_inj (U : UniversalOddPath I X) {Φ : EuclideanFieldTheory n I X}
    {η η' : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h : Φ.HasValue η)
    (h' : Φ.HasValue η') : η = η' :=
  (h U).symm.trans (h' U)

theorem exists_closedForm (Φ : EuclideanFieldTheory n I X) :
    ∃ η : closedFormsOfParity I X n, Φ.HasValue η.1 := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  exact ⟨⟨_, (U.isTwistInvariant_iff (OddTangent.nonempty_universalOddPath _ _) _).1
    (Φ.isTwistInvariant_value U)⟩, Φ.hasValue_of_universal U⟩

/-- The closed form that a field theory is. -/
def closedForm (Φ : EuclideanFieldTheory n I X) : closedFormsOfParity I X n :=
  Φ.exists_closedForm.choose

theorem hasValue_closedForm (Φ : EuclideanFieldTheory n I X) : Φ.HasValue Φ.closedForm.1 :=
  Φ.exists_closedForm.choose_spec

theorem closedForm_surjective :
    Function.Surjective (closedForm : EuclideanFieldTheory n I X → _) := by
  intro η
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  obtain ⟨e, he⟩ := exists_equivalence_closedForms (n := n) U
    (OddTangent.nonempty_universalOddPath _ _)
  refine ⟨e.inverse.obj ⟨η⟩, Subtype.ext ?_⟩
  rw [hasValue_inj U (hasValue_closedForm _) (hasValue_of_universal _ U), ← he]
  exact congrArg Subtype.val (Discrete.eq_of_hom (e.counitIso.app ⟨η⟩).hom)

/-- Field theories are isomorphic exactly when they have the same closed form. -/
theorem nonempty_iso_iff {Φ Ψ : EuclideanFieldTheory n I X} :
    Nonempty (Φ ≅ Ψ) ↔ Φ.closedForm = Ψ.closedForm := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  have hΦ := Φ.hasValue_closedForm U
  have hΨ := Ψ.hasValue_closedForm U
  refine ⟨fun ⟨e⟩ => Subtype.ext ?_, fun h => ⟨isoOfOnPath (onPath_eq_of_universal U
    (U.forms.injective (Subtype.ext (hΦ.trans ((congrArg Subtype.val h).trans hΨ.symm)))))⟩⟩
  exact hΦ.symm.trans ((congrArg (fun a => (U.forms a).1) (onPath_eq_of_hom e.hom U.eval)).trans hΨ)

section Pullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
  [SecondCountableTopology Y]

/-- The closed form of a pulled back theory is the pulled back form. -/
theorem closedForm_pullback (g : C^∞⟮J, Y; I, X⟯) (Φ : EuclideanFieldTheory n I X) :
    (Φ.pullback g).closedForm.1 = pullbackForms g Φ.closedForm.1 := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  obtain ⟨V⟩ := OddTangent.nonempty_universalOddPath J Y
  rw [hasValue_inj U Φ.hasValue_closedForm (Φ.hasValue_of_universal U)]
  exact hasValue_inj V (hasValue_closedForm _) (Φ.hasValue_pullback U g)

end Pullback

/-- The forms of two theories differ by exact forms in the degrees of the parity of `n`. -/
def AreCohomologous (Φ Ψ : EuclideanFieldTheory n I X) : Prop :=
  ∀ q : ℕ, Even ((q : ℤ) - n) →
    Ψ.closedForm.1 q - Φ.closedForm.1 q ∈ Manifold.exactForms I X q

/-- **Concordant means cohomologous.** -/
theorem isConcordant_iff {Φ Ψ : EuclideanFieldTheory n I X} :
    IsConcordant Φ Ψ ↔ AreCohomologous Φ Ψ := by
  constructor
  · rintro ⟨Θ, h0, h1⟩ q -
    rw [← nonempty_iso_iff.1 h0, ← nonempty_iso_iff.1 h1, closedForm_pullback,
      closedForm_pullback]
    exact Manifold.pullback_slice_sub_mem_exactForms (Θ.closedForm.2.1 q)
      (Θ.closedForm.2.2 q).1 0 1
  · intro h
    have hex : ∀ q : ℕ, ∃ σ, σ ∈ Manifold.smoothForms (I.prod 𝓘(ℝ)) (X × ℝ) q ∧
        Manifold.extDeriv (I.prod 𝓘(ℝ)) σ = 0 ∧ (¬Even ((q : ℤ) - n) → σ = 0) ∧
        Manifold.pullback I (I.prod 𝓘(ℝ)) (fun y : X => (y, (0 : ℝ))) σ = Φ.closedForm.1 q ∧
        Manifold.pullback I (I.prod 𝓘(ℝ)) (fun y : X => (y, (1 : ℝ))) σ = Ψ.closedForm.1 q := by
      intro q
      by_cases hq : Even ((q : ℤ) - n)
      · obtain ⟨σ, hs, hd, h0, h1⟩ := (Manifold.sub_mem_exactForms_iff_exists_slices
          (Φ.closedForm.2.1 q) (Φ.closedForm.2.2 q).1).1 (h q hq)
        exact ⟨σ, hs, hd, fun h' => absurd hq h', h0, h1⟩
      · refine ⟨0, zero_mem _, map_zero (Manifold.extDerivLinear _ _ q), fun _ => rfl, ?_, ?_⟩
        · rw [Manifold.pullback_zero, (Φ.closedForm.2.2 q).2 hq]
        · rw [Manifold.pullback_zero, (Ψ.closedForm.2.2 q).2 hq]
    choose σ hs hd hp h0 h1 using hex
    obtain ⟨Θ, hΘ⟩ := closedForm_surjective (n := n) (I := I.prod 𝓘(ℝ)) (X := X × ℝ)
      ⟨σ, hs, fun q => ⟨hd q, hp q⟩⟩
    refine ⟨Θ, nonempty_iso_iff.2 (Subtype.ext ?_), nonempty_iso_iff.2 (Subtype.ext ?_)⟩
    · rw [closedForm_pullback, hΘ]
      exact funext h0
    · rw [closedForm_pullback, hΘ]
      exact funext h1

/-- A closed form of a theory in one degree, as an element of the kernel of `d`. -/
def closedPart (Φ : EuclideanFieldTheory n I X) (q : ℕ) :
    LinearMap.ker (Manifold.extDerivLinear I X q) :=
  ⟨⟨Φ.closedForm.1 q, Φ.closedForm.2.1 q⟩, LinearMap.mem_ker.2 (Φ.closedForm.2.2 q).1⟩

set_option backward.inferInstanceAs.wrap false in
/-- The sum of the classes of the form of a field theory. -/
def deRhamClass (Φ : EuclideanFieldTheory n I X) :
    ⨁ q : {q : ℕ // Even ((q : ℤ) - n)}, Manifold.deRhamCohomology I X q :=
  DirectSum.mk _ ((Finset.range (Module.finrank ℝ E + 1)).subtype fun q : ℕ => Even ((q : ℤ) - n))
    fun q => Submodule.Quotient.mk (Φ.closedPart q.1.1)

set_option backward.inferInstanceAs.wrap false in
theorem deRhamClass_apply (Φ : EuclideanFieldTheory n I X) (q : {q : ℕ // Even ((q : ℤ) - n)}) :
    Φ.deRhamClass q = Submodule.Quotient.mk (Φ.closedPart q.1) := by
  by_cases hq : q ∈ (Finset.range (Module.finrank ℝ E + 1)).subtype
      fun q : ℕ => Even ((q : ℤ) - n)
  · exact DirectSum.mk_apply_of_mem hq
  · refine (DirectSum.mk_apply_of_notMem hq).trans ?_
    have h0 : Φ.closedPart q.1 = 0 := Subtype.ext (Subtype.ext (Manifold.eq_zero_of_finrank_lt
      (by simpa using hq) _))
    rw [h0]
    rfl

set_option backward.inferInstanceAs.wrap false in
theorem deRhamClass_eq_iff {Φ Ψ : EuclideanFieldTheory n I X} :
    Φ.deRhamClass = Ψ.deRhamClass ↔ AreCohomologous Φ Ψ := by
  refine ⟨fun h q hq => ?_, fun h => DFinsupp.ext fun q => ?_⟩
  · have h' := congrArg (fun c => c ⟨q, hq⟩) h.symm
    simp only [deRhamClass_apply] at h'
    have h'' := (Submodule.Quotient.eq _).1 h'
    exact h''
  · rw [deRhamClass_apply, deRhamClass_apply]
    symm
    apply (Submodule.Quotient.eq _).2
    exact h q.1 q.2

theorem isConcordant_iff_deRhamClass {Φ Ψ : EuclideanFieldTheory n I X} :
    IsConcordant Φ Ψ ↔ Φ.deRhamClass = Ψ.deRhamClass :=
  isConcordant_iff.trans deRhamClass_eq_iff.symm

/-- Concordance is an equivalence relation. -/
theorem concordance_equivalence : Equivalence (IsConcordant (n := n) (I := I) (X := X)) :=
  ⟨fun _ => isConcordant_iff_deRhamClass.2 rfl,
    fun h => isConcordant_iff_deRhamClass.2 (isConcordant_iff_deRhamClass.1 h).symm,
    fun h h' => isConcordant_iff_deRhamClass.2
      ((isConcordant_iff_deRhamClass.1 h).trans (isConcordant_iff_deRhamClass.1 h'))⟩

set_option backward.inferInstanceAs.wrap false in
theorem deRhamClass_surjective :
    Function.Surjective (deRhamClass : EuclideanFieldTheory n I X → _) := by
  intro c
  choose r hr using fun q : {q : ℕ // Even ((q : ℤ) - n)} =>
      Submodule.Quotient.mk_surjective _ (c q)
  let ζ : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ := fun q =>
    if hq : Even ((q : ℤ) - n) then (r ⟨q, hq⟩).1.1 else 0
  have hζ : ζ ∈ closedFormsOfParity I X n := by
    refine ⟨fun q => ?_, fun q => ⟨?_, fun hq => dif_neg hq⟩⟩
    · simp only [ζ]
      split
      · exact (r _).1.2
      · exact zero_mem _
    · simp only [ζ]
      split
      · rename_i hq
        exact LinearMap.mem_ker.1 (r ⟨q, hq⟩).2
      · exact map_zero (Manifold.extDerivLinear I X q)
  obtain ⟨Φ, hΦ⟩ := closedForm_surjective (⟨ζ, hζ⟩ : closedFormsOfParity I X n)
  refine ⟨Φ, DFinsupp.ext fun q => ?_⟩
  rw [deRhamClass_apply, ← hr q]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext ?_))
  show Φ.closedForm.1 q.1 = _
  rw [hΦ]
  exact dif_pos q.2

/-- Concordance classes are de Rham classes. -/
def classEquiv : Quot (IsConcordant (n := n) (I := I) (X := X)) ≃
    ⨁ q : {q : ℕ // Even ((q : ℤ) - n)}, Manifold.deRhamCohomology I X q :=
  Equiv.ofBijective (Quot.lift deRhamClass fun _ _ h => isConcordant_iff_deRhamClass.1 h)
    ⟨fun a b => Quot.induction_on₂ a b fun _ _ h =>
        Quot.sound (isConcordant_iff_deRhamClass.2 h),
      fun c => ⟨Quot.mk _ (deRhamClass_surjective c).choose,
        (deRhamClass_surjective c).choose_spec⟩⟩

theorem classEquiv_mk (Φ : EuclideanFieldTheory n I X) :
    classEquiv (Quot.mk _ Φ) = Φ.deRhamClass :=
  rfl

set_option backward.inferInstanceAs.wrap false in
/-- The class is natural in smooth maps. -/
theorem deRhamClass_pullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [J.Boundaryless] {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] (g : C^∞⟮J, Y; I, X⟯)
    (Φ : EuclideanFieldTheory n I X) (q : {q : ℕ // Even ((q : ℤ) - n)}) :
    (Φ.pullback g).deRhamClass q = Manifold.deRhamCohomologyMap g q (Φ.deRhamClass q) := by
  rw [deRhamClass_apply, deRhamClass_apply]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (Subtype.ext (congrFun (closedForm_pullback g Φ) q.1)))

end Supermanifold.EuclideanFieldTheory
