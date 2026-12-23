/-
Indices and multiplicities of the images of discs on a nearby surface.
-/
import Canon.Lemmas.FloerApplications.Sutured.RepPushforward
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.FloerAnalysis.CONT.FamilyLift

/-!
# Images of discs on nearby surfaces

The image of a class of discs on a nearby surface has the same index, and at the image of each point
the same multiplicity.

## Main results

* `RefinedNotions.SignedNaturality.isMaslovIndex_classImage_iff`: the indices.
* `RefinedNotions.SignedNaturality.isClassMultiplicity_classImage_iff`: the multiplicities.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
open FarFloer.Sutured (classImage)

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {T : P → Type} [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)]
  [∀ a, RiemannSurface (T a)] [∀ a, Nonempty (T a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {r : ℝ} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
  (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r) {α β : Fin D.d → Circle → T a}
  (hα : α = fun k => h a ∘ D.lower k) (hβ : β = fun k => h a ∘ D.upper k)
  (hα' : Φ a '' torus (range ∘ D.lower) = torus (range ∘ α))
  (hβ' : Φ a '' torus (range ∘ D.upper) = torus (range ∘ β)) {x y : D.Generator}
  {x' y' : SymmetricProductSpace (T a) D.d} (hx : Φ a x.1 = x') (hy : Φ a y.1 = y')
  (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
include hF hWV hr ha

/-- At the common points of the tori the diffeomorphisms are those of the surfaces. -/
theorem apply_generator_eq (x : D.Generator) : Φ a x.1 = symmetricHomeomorph (h a) x.1 := by
  have hoff : x.1 ∉ W := fun hx => disjoint_left.1 A.disjoint_closure (subset_closure (hWV hx))
    (Or.inl x.2.1)
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
  rw [← hp] at hoff ⊢
  exact (hF.apply_of_notMem a (hr ha) p hoff).trans (symmetricMap_mk _ p).symm

/-- The image of a class of discs is the one under the map of the surfaces. -/
theorem classImage_eq_pushClass (hh : IsOrientationPreservingOn (h a) univ)
    (hα' : Φ a '' torus (range ∘ D.lower) = torus (range ∘ (D.pushforward (h a) hh).lower))
    (hβ' : Φ a '' torus (range ∘ D.upper) = torus (range ∘ (D.pushforward (h a) hh).upper))
    (hx : Φ a x.1 = symmetricHomeomorph (h a) x.1) (hy : Φ a y.1 = symmetricHomeomorph (h a) y.1) :
    classImage hα' hβ' hx hy φ = D.pushClass (h a) hh x.1 y.1 φ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  have hlW : Disjoint (torus (range ∘ D.lower)) W := disjoint_left.2 fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) (Or.inl hs)
  have huW : Disjoint (torus (range ∘ D.upper)) W := disjoint_left.2 fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) (Or.inr hs)
  obtain ⟨w, hw, hwW, hwu⟩ := hF.exists_homotopicWith_comparisonMap hr ha hlW huW hu
  have e : (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    x.1 y.1) = Quot.mk _ ⟨w, hwW⟩ := Quot.sound hwu
  refine Eq.trans ?_ (congrArg (D.pushClass (h a) hh x.1 y.1) e).symm
  refine congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => ?_))
  show Φ a (u z) = SymmetricProductSpace.map (h a) (w z)
  rw [hw z, map_comparisonMap]

include hα hβ

/-- **The index of the image of a class of discs.** -/
theorem isMaslovIndex_classImage_iff (μ : ℤ) :
    IsMaslovIndex (range ∘ α) (range ∘ β) (classImage hα' hβ' hx hy φ) μ ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ := by
  have hh := hF.isOrientationPreservingOn (hr ha) A.toNearlySymmetricData.metric_mul_I
  subst hα hβ
  obtain rfl := hx.symm.trans (apply_generator_eq hF hWV hr ha x)
  obtain rfl := hy.symm.trans (apply_generator_eq hF hWV hr ha y)
  rw [← D.isMaslovIndex_pushClass_iff (h a) hh x y φ,
    ← classImage_eq_pushClass hF hWV hr ha φ hh hα' hβ' hx hy]

/-- **The multiplicities of the image of a class of discs.** -/
theorem isClassMultiplicity_classImage_iff (p : D.Surface) (n : ℤ) :
    IsClassMultiplicity (range ∘ α) (range ∘ β) (h a p) (classImage hα' hβ' hx hy φ) n ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n := by
  have hh := hF.isOrientationPreservingOn (hr ha) A.toNearlySymmetricData.metric_mul_I
  subst hα hβ
  obtain rfl := hx.symm.trans (apply_generator_eq hF hWV hr ha x)
  obtain rfl := hy.symm.trans (apply_generator_eq hF hWV hr ha y)
  rw [← D.isClassMultiplicity_pushClass_iff (h a) hh x.1 y.1 φ,
    ← classImage_eq_pushClass hF hWV hr ha φ hh hα' hβ' hx hy]

end RefinedNotions.SignedNaturality
