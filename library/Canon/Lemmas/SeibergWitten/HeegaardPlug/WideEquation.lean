/-
The operator on a wide strip along the surface of a holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripWeights
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideWalls

/-!
# The equation on a wide strip

Functions on a wide strip are normal fields along the surface of a holomorphic disc. The linearised
equation of the surface is the operator on the wide strip, whose potential is the one of the disc,
and whose walls are those of the sheets, up to bounded terms behind the edges of the pages.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideLift.isNearWide`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer MeasureTheory Metric FurtherProofs.InstantonKnot Set SymmetricProductSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t K₁ h r₀ : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g} {ξ : StripSections g p}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X t}
  {R : Fin g ⊕ Fin g → RaySheet w d} {Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j}
  {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ℓ' ρ N : ℝ} {K' : ℝ → ℝ} {π : ℝ × M → ℂ}
  {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {V : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {m m' c' c'' : Fin g → ℝ × ℝ →ᵇ ℝ} {K₂ κ' r α β : ℝ} {B : Fin g → Set ℝ}

/-- **The operator on the wide strip** with the potential `V` of the disc and the walls `m` and `c'`
of the sheets is the linearised equation over the pages, and nearly so behind their edges.

That the linearised equation preserves the tests is the hypothesis `hAC`, as `IsNearWide` asks for
it, and the fields of `IsWideLift` do not bound the components of `A` and `C` beyond their sheets. -/
theorem DiscSetting.IsWideLift.isNearWide (hD : D.IsWideLift Z Φ ξ G ℓ' ρ N K' π Λ Λ' A C)
    (hℓ : ℓ ∈ Ioc 0 1) (hℓ' : 0 < ℓ') {s : ℝ}
    (hAC : ∀ f ∈ componentTests (D.stripPart Z s),
      DiscSurface.planeOperator
        (fun _ => -Complex.I • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin g))) A C f ∈
          componentTests (D.stripPart Z s))
    (hV : ∀ z : ℂ, z.re ∈ Icc 0 1 → V (z.re, z.im) =
      widePotential (Transverse.chartRep Φ (complexStructurePath _) (CR.rep ξ)) G
        (-D.μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)) z)
    (hm : ∀ i, IsSlowWall K₂ κ' r α β (B i) (m i) (m' i) (c' i) (c'' i))
    (hmZ : ∀ j (z : ℂ), z.re ∈ Icc α β → (edgeCoord (zeroSign j) z).re < ℓ / 4 →
      m (j.elim id id) (z.re, z.im) = -zeroSign j * (Z j).mass z ∧
        c' (j.elim id id) (z.re, z.im) = (Z j).shear z)
    (hα : ∀ i, α ≤ (Z (.inr i)).back - 8 * D.μ)
    (hβ : ∀ i, 1 - ((Z (.inl i)).back - 8 * D.μ) ≤ β) :
    IsNearWide V m c' K₁ (D.stripPart Z s) A C where
  mem_componentTests := hAC
  page {z} hz := by
    refine ⟨(hD.page_eq z hz).1, (hD.page_eq z hz).2.trans ?_⟩
    have h1 (i : Fin g) : m i (z.re, z.im) = 0 ∧ c' i (z.re, z.im) = 0 :=
      ((hm i).isThinWall z.im).page hz
    have h2 : wallField m c' (z.re, z.im) = 0 :=
      ContinuousLinearMap.ext fun b => PiLp.ext fun i => by
        rw [wallField_apply, wallMap_apply, (h1 i).1, (h1 i).2]
        simp
    rw [wideField, indicator_of_mem (by exact hz), hV z hz, h2, add_zero]
  norm_sub_le {i z} hz hz' b := by
    have h1 : wideField V m c' z =
        wallMap (fun i => m i (z.re, z.im)) fun i => c' i (z.re, z.im) := by
      rw [wideField, indicator_of_notMem (by exact hz'), zero_add, wallField_apply]
    rw [h1]
    refine hD.norm_sub_wallMap_le hℓ.1 hℓ' hz hz' (fun j hj hzj => ?_) b
    have h2 : z.re ∈ Icc α β := by
      have h3 : α ≤ z.re := (hα i).trans hz.1.1.le
      have h4 : z.re ≤ β := hz.1.2.le.trans (hβ i)
      exact ⟨h3, h4⟩
    rw [← hj]
    exact hmZ j z h2 hzj

end SeibergWitten.HeegaardPlug
