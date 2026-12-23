/-
Lines whose solutions in a region are counted by given maps.
-/
import Canon.Lemmas.MonopoleFloer.Signs.ComplexSign
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLineEquations

/-!
# Normal regions

A line that follows a curve has a region of solutions, which are near a given one in their flux. The
number of solutions in this region which begin at the first generator is that of a map between the
early data and the late ones. We say that this map is, up to a boundary, one of a given kind.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.HasNormalRegion`: this property of a line.
* `FurtherProofs.MonopoleKnot.DataPath.HasNormalRegions`: the same for all lines of a kind.
-/

open Filter Finsupp MonopoleFloer
open FurtherProofs.AdmissibleFloer (mapOfMatrix)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' : ℝ}
  {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}

/-- The solutions in the flux region of the line `L` which begin near its left end are counted by
maps `F` with the property `IsNormal`, up to boundaries.  The late data are those for the
perturbations `p`. -/
def HasNormalRegion (L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q)
    {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n))
    (IsNormal : ℕ → ∀ X X' : (P.datum s).LabelledDatum lab a,
      ((X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) →
        Prop) : Prop :=
  ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {X : ℕ → (P.datum s).LabelledDatum lab a} (S : CurveEquations L X)
    {β : ℕ → ℝ}, (∀ n, (X n).toChange = (P.datum s).lowChange (hp (φ n)) α) →
    Tendsto β atTop (𝓝 0) → ∀ᶠ n in atTop, ∃ F, IsNormal (φ n) (S.early n) (X n) F ∧
      let V := curveEnds L (S.early n) (X n)
      let flux := (P.datum s).velocityFlux L.primitive
      ∀ {η₀ : ℤˣ}, V.IsComplexSign η₀ → ∀ hV : V.IsRegion (S.family n) fun v =>
          (flux (((curvePath L).datum 0).pathEquiv.symm v).2 - flux L.path) ^ 2 - R ^ 2 - β n,
        ∃ w : (X n).toChange.datum.CriticalClass →₀ ℤ,
          (∀ g, w g ≠ 0 → (X n).label g = (l 0).label) ∧ ∀ g, (X n).label g = (l 0).label →
            mapOfMatrix (V.clockEntries hV.isRegularOver.hasRegularEnds.toIsCylindrical
              (fun _ => ()) fun v => (flux (((curvePath L).datum 0).pathEquiv.symm v).2 -
                flux L.path) ^ 2 - R ^ 2 - β n) (single (S.generator n) 1) g =
              η₀ * F (single (S.generator n) 1) g + (X n).counted.differential w g

/-- The lines for the one-forms `ξ` with the property `Φ`, from the label `l₀` to `l₁` one degree
lower, have regions whose solutions are counted by maps `F` with the property `IsNormal`. -/
def HasNormalRegions (P : DataPath Y) (s : ℝ) {Λ : Type} {A : Λ → ℝ}
    (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (R E₀ h a α : ℝ) (l₀ l₁ : Λ)
    (ξ : ℝ → Y → Fin 3 → ℝ) (Φ : (ℝ → MonopoleFloer.Field Y) → Prop)
    {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n))
    (IsNormal : ℕ → ∀ X X' : (P.datum s).LabelledDatum lab a,
      ((X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) →
        Prop) : Prop :=
  ∀ {κ Q : Type} {l : Fin 2 → GradedLabel A} {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ}
    {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ} {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ}
    {r E C v v' : ℝ} {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}
    (L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a (1 / 2) E C v α v' ξ₁ k q),
    (l 0).label = l₀ → (l 1).label = l₁ → (l 0).degree = (l 1).degree + 1 → L.primitive = ξ →
      Φ L.path → HasNormalRegion L hp IsNormal

end FurtherProofs.MonopoleKnot.DataPath
