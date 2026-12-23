import Canon.Lemmas.MicrolocalSheaf.Assembly.SliceEquivalence
import Canon.Lemmas.MicrolocalSheaf.Geometry.CotangentFamily
import Canon.Lemmas.MicrolocalSheaf.Manifold.Basic
import Canon.Lemmas.MicrolocalSheaf.Manifold.Cotangent

/-!
# The classes of objects compared by the assembly of a sheaf quantisation

A bounded object is in the class of a set `Γ` of covectors if its micro-support lies in `Γ` and
the zero section. A family `A` of transformations of covectors of `M` carries a set of covectors
of `M × P` to one of `M × (P × ℝ)` by the time covariable, and along a time function `σ` on `P` to
one of `M × P`, by the differential of `σ`.

## Main statements

* `MicrolocalSheaf.familySlice_familyLift`: slicing a lift at equal times gives the lift of the
  composite family.
-/

universe w u

open CategoryTheory Limits Set
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

section Bounded

variable {k : Type u} [Ring k] {X : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The stalks of the cohomology sheaves vanish outside a finite range of degrees. -/
def HasBoundedStalks : ObjectProperty (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) :=
  fun F ↦ ∃ a b : ℤ, ∀ (x : X) (i : ℤ), (i < a ∨ b < i) →
    IsZero (((DerivedCategory.homologyFunctor _ i).obj F).presheaf.stalk x)

instance : (HasBoundedStalks (k := k) (X := X)).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨a, b, h⟩ ↦ ⟨a, b, fun x i hi ↦ (h x i hi).of_iso
    ((TopCat.Sheaf.Microlocal.moduleStalk k x).mapIso
      ((DerivedCategory.homologyFunctor _ i).mapIso e.symm))⟩

end Bounded

section MicroClass

variable {k : Type u} [Ring k]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))]

/-- The bounded objects with micro-support in `Γ` and the zero section. -/
def microClass (Γ : Set (Manifold.CotangentBundle I M)) :
    ObjectProperty (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))) :=
  fun F ↦ HasBoundedStalks F ∧ microSupport I F ⊆ Γ ∪ {q | q.2 = 0}

instance (Γ : Set (Manifold.CotangentBundle I M)) :
    (microClass (k := k) I Γ).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨h, h'⟩ ↦
    ⟨(HasBoundedStalks (k := k)).prop_of_iso e h, by rwa [← microSupport_congr e]⟩

end MicroClass

section Families

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

/-- The part along `M` of a covector of `M × P`. -/
def basePart (q : Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P)) :
    Manifold.CotangentBundle 𝓘(ℝ, E) M :=
  ⟨q.proj.1, (q.2 : E × E' →L[ℝ] ℝ).comp (.inl ℝ E E')⟩

/-- The part along `P` of a covector of `M × P`. -/
def parameterPart (q : Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P)) : E' →L[ℝ] ℝ :=
  (q.2 : E × E' →L[ℝ] ℝ).comp (.inr ℝ E E')

/-- A set of covectors of `M × P` none of which vanishes along `M`. -/
def IsAdmissible (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))) : Prop :=
  ∀ q ∈ B, basePart q ∈ puncturedCotangent 𝓘(ℝ, E)

/-- The differential of a time function, as a functional on the model space. -/
def timeDifferential (I' : ModelWithCorners ℝ E' H') (σ : P → ℝ) (p : P) : E' →L[ℝ] ℝ :=
  mfderiv I' 𝓘(ℝ, ℝ) σ p

variable (A : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M)

/-- The lift to `M × (P × ℝ)` of a set of covectors of `M × P` by a family: the part along `M` is
moved by the family and the part along the line is the time covariable. -/
def familyLift (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))) :
    Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (M × (P × ℝ))) :=
  {Q | ∃ q ∈ B, ∃ t : ℝ, Q.proj = ((A (t, basePart q)).proj, q.proj.2, t) ∧
    (Q.2 : E × E' × ℝ →L[ℝ] ℝ) = (covector (A (t, basePart q))).coprod
      ((parameterPart q).coprod (timeCovariable A (t, basePart q) • ContinuousLinearMap.id ℝ ℝ))}

/-- The image of a set of covectors of `M × P` by a family at the time `σ`: the part along `M` is
moved by the family and the part along `P` gains the time covariable times the differential of
`σ`. -/
def familySlice (σ : P → ℝ) (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))) :
    Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P)) :=
  {Q | ∃ q ∈ B, Q.proj = ((A (σ q.proj.2, basePart q)).proj, q.proj.2) ∧
    (Q.2 : E × E' →L[ℝ] ℝ) = (covector (A (σ q.proj.2, basePart q))).coprod
      (parameterPart q + timeCovariable A (σ q.proj.2, basePart q) •
        timeDifferential I' σ q.proj.2)}

variable {A}

omit [FiniteDimensional ℝ E] in
/-- The parts of a covector of a lift. -/
theorem parts_of_mem_familyLift
    {Q : Manifold.CotangentBundle (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (M × (P × ℝ))}
    {q : Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P)} {t : ℝ}
    (h : Q.proj = ((A (t, basePart q)).proj, q.proj.2, t))
    (h' : (Q.2 : E × E' × ℝ →L[ℝ] ℝ) = (covector (A (t, basePart q))).coprod
      ((parameterPart q).coprod (timeCovariable A (t, basePart q) •
        ContinuousLinearMap.id ℝ ℝ))) :
    basePart Q = A (t, basePart q) ∧ parameterPart Q =
      (parameterPart q).coprod (timeCovariable A (t, basePart q) •
        ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨cotangent_ext (congrArg Prod.fst h) ?_, ?_⟩
  · change (Q.2 : E × E' × ℝ →L[ℝ] ℝ).comp (.inl ℝ E (E' × ℝ)) = covector (A (t, basePart q))
    rw [h']
    exact ContinuousLinearMap.coprod_comp_inl _ _
  · change (Q.2 : E × E' × ℝ →L[ℝ] ℝ).comp (.inr ℝ E (E' × ℝ)) = _
    rw [h']
    exact ContinuousLinearMap.coprod_comp_inr _ _

omit [FiniteDimensional ℝ E] in
/-- A lift is admissible when the family preserves non-zero covectors. -/
theorem IsAdmissible.familyLift {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))}
    (hB : IsAdmissible B) (hA : ∀ t, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E),
      A (t, q) ∈ puncturedCotangent 𝓘(ℝ, E)) : IsAdmissible (familyLift A B) := by
  rintro Q ⟨q, hq, t, h₁, h₂⟩
  rw [(parts_of_mem_familyLift h₁ h₂).1]
  exact hA t _ (hB q hq)

omit [FiniteDimensional ℝ E] in
/-- A set of covectors is not moved by the identity family. -/
theorem familySlice_of_eq_id {σ : P → ℝ}
    {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))}
    (hA : ∀ q ∈ B, A (σ q.proj.2, basePart q) = basePart q)
    (hσ : ∀ q ∈ B, timeDifferential I' σ q.proj.2 = 0) : familySlice A σ B = B := by
  have key : ∀ q ∈ B, ((A (σ q.proj.2, basePart q)).proj, q.proj.2) = q.proj ∧
      (covector (A (σ q.proj.2, basePart q))).coprod
        (parameterPart q + timeCovariable A (σ q.proj.2, basePart q) •
          timeDifferential I' σ q.proj.2) = (q.2 : E × E' →L[ℝ] ℝ) := by
    intro q hq
    rw [hA q hq]
    rw [hσ q hq, smul_zero, add_zero]
    exact ⟨rfl, ContinuousLinearMap.coprod_comp_inl_inr _⟩
  ext Q
  constructor
  · rintro ⟨q, hq, h₁, h₂⟩
    convert hq
    exact cotangent_ext (h₁.trans (key q hq).1) (h₂.trans (key q hq).2)
  · exact fun hQ ↦ ⟨Q, hQ, (key Q hQ).1.symm, (key Q hQ).2.symm⟩

/-- Slicing the lift by `B` with the family `A` at equal times gives the lift by the composite. -/
theorem familySlice_familyLift [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold I' 1 P]
    {B : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hA : IsCotangentFamily A univ) (hB : IsCotangentFamily B univ)
    {C : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))} (hC : IsAdmissible C) :
    familySlice A (Prod.snd : P × ℝ → ℝ) (familyLift B C) =
      familyLift (fun z ↦ A (z.1, B z)) C := by
  have hsnd : ∀ x : P × ℝ, timeDifferential (I'.prod 𝓘(ℝ, ℝ)) Prod.snd x =
      ContinuousLinearMap.snd ℝ E' ℝ := fun x ↦ mfderiv_snd
  have key : ∀ (a b : ℝ) (π : E' →L[ℝ] ℝ), π.coprod (b • ContinuousLinearMap.id ℝ ℝ) +
      a • ContinuousLinearMap.snd ℝ E' ℝ = π.coprod ((a + b) • ContinuousLinearMap.id ℝ ℝ) := by
    intro a b π
    ext v <;> simp [add_comm]
  ext Q
  constructor
  · rintro ⟨Q', ⟨q, hq, t, h₁, h₂⟩, h₁', h₂'⟩
    obtain ⟨hb, hp⟩ := parts_of_mem_familyLift h₁ h₂
    have hP : Q'.proj.2 = (q.proj.2, t) := congrArg Prod.snd h₁
    rw [hb, hP] at h₁' h₂'
    refine ⟨q, hq, t, h₁', h₂'.trans ?_⟩
    rw [hp, hsnd, key, ← hA.timeCovariable_comp hB (mem_univ t) (mem_univ t) (hC q hq)]
  · rintro ⟨q, hq, t, h₁, h₂⟩
    let Q' : Manifold.CotangentBundle (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (M × (P × ℝ)) :=
      ⟨((B (t, basePart q)).proj, q.proj.2, t), (covector (B (t, basePart q))).coprod
        ((parameterPart q).coprod (timeCovariable B (t, basePart q) •
          ContinuousLinearMap.id ℝ ℝ))⟩
    obtain ⟨hb, hp⟩ := parts_of_mem_familyLift (Q := Q') (q := q) (t := t) rfl rfl
    refine ⟨Q', ⟨q, hq, t, rfl, rfl⟩, ?_⟩
    rw [hb]
    refine ⟨h₁, h₂.trans ?_⟩
    rw [hp, hsnd, key, ← hA.timeCovariable_comp hB (mem_univ t) (mem_univ t) (hC q hq)]

end Families

end MicrolocalSheaf
