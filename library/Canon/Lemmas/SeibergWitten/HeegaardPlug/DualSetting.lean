/-
The adjoint of the linearised equation along the surface of a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.DualPart

/-!
# The adjoint equation along the surface of a disc

The linearised equation along the surface of a holomorphic disc has a kernel of finite dimension. It
is controlled by the products with finitely many normal fields, the clocks. They are given by
functions in sheets of the disc, which do not depend on the scale of the handles.

## Main definitions

* `SeibergWitten.HeegaardPlug.DiscSetting.IsDualField`: normal fields that are given in one sheet.
* `SeibergWitten.HeegaardPlug.HasDenseDuals`: discs with enough clocks.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsInvertibleOn`: parts of the surface on which the
  linearised equation and its adjoint can be solved.
-/

open Complex FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

namespace DiscSetting

variable {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ} (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)

/-- The products of the normal field `s` with the normal fields along the surface are given in the
sheet with the coordinates `G₀` by the function `f`, up to the factor `κ'`: a normal field `η` which
is the velocity `h` across the sheet has the product `∫ ⟨f, h⟩`. -/
structure IsDualField (G₀ : ℂ × ℂ → ℂ × S) (f : ℂ → ℂ) (κ' : ℝ) (s : ℝ → M → ℍ[ℝ]) : Prop where
  isTestField : IsTestField univ s
  isNormal (t : ℝ) (y : M) : imQ (D.v t y) * s t y = s t y * imQ (direction D.field.isFrame D.u y)
  mem_region (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hs : s t y ≠ 0) : (t, y) ∈ D.region
  abs_sub_le (η : ℝ → M → ℍ[ℝ]) (h : ℂ → ℂ) (hη : IsTestField univ η)
    (hη' : IsTestField (curveRegion D.σ D.radius D.foot D.region) (spread D.σ D.radius D.foot η))
    (hηh : ∀ z ∈ tsupport f, ∀ h' : ℍ[ℝ],
      let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (G₀ x))
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), h z) =
        tangentVector D.field.frame (G₁ (z, 0)) h' →
          η (G₁ (z, 0)).1 (G₁ (z, 0)).2 = derivMap D.field.frame D.σ (G₁ (z, 0)) h') :
    |curveIntegral D.field.frame D.σ D.foot (fun t y => ⟪s t y, η t y⟫) - ∫ z, ⟪f z, h z⟫| ≤
      κ' * √(curveIntegral D.field.frame D.σ D.foot fun t y => ‖η t y‖ ^ 2)

end DiscSetting

/-- Normal fields along the surface of the disc `q` which are given in one sheet are nearly values
of the adjoint of its linearised equation, up to the clocks, if the handles are small and the
barriers are high. The clocks are given by the functions `f i` in the sheets with the coordinates
`G i`. -/
def HasDenseDuals (F : PlugField o ι a b c thin T L) (H : Handle w d) (P : Fin g ⊕ Fin g → ℂ → S)
    (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ K κ ℓ a₀ a₁ b₁ : ℝ) (q : ℂ → SymmetricProductSpace S g)
    (X : Fin g ⊕ Fin g → ℂ → ℂ) {m : ℕ} (G : Fin m → ℂ × ℂ → ℂ × S) (f : Fin m → ℂ → ℂ) : Prop :=
  ∀ (N₀ : Set (ℂ × ℂ)) (G₀ : ℂ × ℂ → ℂ × S) (J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (f₀ : ℂ → ℂ),
    IsSheetChart q N₀ G₀ J₀ → IsPlaneTest {z | (z, 0) ∈ N₀} f₀ →
    (∀ z ∈ tsupport f₀, (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧ (points (q (G₀ (z, 0)).1)).Nodup ∧
      c.symm 0 ∉ points (q (G₀ (z, 0)).1)) →
    ∀ δ' > 0, ∃ K' : ℝ, ∃ t > 0, ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
      (s₀ : ℝ → M → ℍ[ℝ]) (s : Fin m → ℝ → M → ℍ[ℝ]), D.IsDualField G₀ f₀ 0 s₀ →
        (∀ i, D.IsDualField (G i) (f i) t (s i)) → IsNearlyDualValue D.field.isFrame D.u D.v D.σ
          D.form D.spinor D.radius D.foot s (curveRegion D.σ D.radius D.foot D.region) K' δ' s₀

/-- On the open part `E` of the surface the linearised equation can be solved, with the bound `K'`
and an error with the factor `δ'`. If there are enough clocks, so can its adjoint, up to the clocks.
These are normal fields that are nearly given by the functions `f i` in the sheets with the
coordinates `G i`. -/
def DiscSetting.IsInvertibleOn {F : PlugField o ι a b c thin T L} {H : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) {m : ℕ} (G : Fin m → ℂ × ℂ → ℂ × S)
    (f : Fin m → ℂ → ℂ) (E : Set (ℝ × M)) (K' δ' : ℝ) : Prop :=
  D.IsSolvableOn E K' δ' ∧ (HasDenseDuals F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X G f →
    ∀ s : Fin m → ℝ → M → ℍ[ℝ], (∀ i, D.IsDualField (G i) (f i) t (s i)) → IsDualSolvablePart
      D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot s E D.region K' δ')

end SeibergWitten.HeegaardPlug
