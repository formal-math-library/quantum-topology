/-
Discs of the structures of nearby surfaces, compared with the first surface.
-/
import Canon.Lemmas.FloerAnalysis.CONT.UniformEnergy

/-!
# Compared discs

In a family of surfaces the symmetric products are identified with the first one, and a comparison
map corrects the identification near the diagonal.  The image of a holomorphic disc of a nearby
surface is a disc of the same class.  So the signed numbers of its intersections with the divisor of
a point are the multiplicity of the class there.

## Main definitions

* `RefinedNotions.SignedNaturality.energyDensity`: the density of the energy.
* `RefinedNotions.SignedNaturality.HasSignedPoints`: intersections whose signed numbers are the
  multiplicities of a class.

## Main results

* `RefinedNotions.SignedNaturality.hasSignedPoints_comparisonMap`: the compared discs have such
  intersections.
* `RefinedNotions.SignedNaturality.sum_sq_le_energyDensity`: the squares of the lifted derivatives.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric MeasureTheory SymmetricProductSpace FloerAnalysis

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

section Density

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The density of the energy of a map of the plane. -/
def energyDensity (f : ℂ → SymmetricProductSpace S d) (z : ℂ) : ℝ :=
  G.inner (f z) (planeDeriv f z 1) (planeDeriv f z 1) +
    G.inner (f z) (planeDeriv f z Complex.I) (planeDeriv f z Complex.I)

variable {G}

/-- The squares of the lifted derivatives are bounded by the density of the energy where they are
bounded for all vectors. -/
theorem sum_sq_le_energyDensity {V : Set (SymmetricProductSpace S d)} {C : ℝ}
    (hC : ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v : Fin d → ℂ,
      ∑ k, g.inner (p k) (v k) (v k) ≤
        C * G.inner (SymmetricProductSpace.mk p) (mkDeriv p v) (mkDeriv p v))
    {f : ℂ → SymmetricProductSpace S d} {z : ℂ} (hz : f z ∉ V) {p : Fin d → S} {v w : Fin d → ℂ}
    (hl : IsVectorLift f z p v w) :
    ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤ C * energyDensity G f z := by
  obtain ⟨hp, -, hv, hw⟩ := hl
  have h1 := hC p (hp ▸ hz) v
  have h2 := hC p (hp ▸ hz) w
  rw [hv, hp] at h1
  rw [hw, hp] at h2
  rw [Finset.sum_add_distrib, energyDensity, mul_add]
  exact add_le_add h1 h2

end Density

/-- The map `w` of the open disc has lifts to the product near all points off a countable set, and
the signed numbers of its intersections with the divisors of points off the sets `a k` and `b k` are
the multiplicities of the class `φ`. -/
structure HasSignedPoints {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) (w : ℂ → SymmetricProductSpace S d) : Prop where
  /-- The points on the diagonal. -/
  countable : {z ∈ ball (0 : ℂ) 1 | ¬ (points (w z)).Nodup}.Countable
  /-- The lifts. -/
  exists_isLocalLift : ∀ z ∈ ball (0 : ℂ) 1, (points (w z)).Nodup → ∃ O P, z ∈ O ∧ IsLocalLift w O P
  /-- The intersections with a divisor. -/
  isCompact : ∀ q ∉ ⋃ k, a k ∪ b k, IsCompact {z ∈ ball (0 : ℂ) 1 | q ∈ points (w z)}
  /-- The signed numbers. -/
  multiplicity : ∀ q ∉ ⋃ k, a k ∪ b k, ∀ (F : Finset ℂ) (ε : ℂ → ℤ),
    (∀ z, z ∈ ball (0 : ℂ) 1 ∧ q ∈ points (w z) ↔ z ∈ F) →
    (∀ z ∈ F, (ε z = 1 ∨ ε z = -1) ∧ ∃ O P k, z ∈ O ∧ IsLocalLift w O P ∧ P z k = q ∧
      0 < (ε z : ℝ) * (derivAt (fun z => P z k) z).det) →
    HasClassMultiplicity SymmetricProductSpace.mk a b q φ (∑ z ∈ F, ε z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ t : E} {V W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)

include hF

/-- Where the comparison map is the identity, lifts of the derivatives of a compared disc are lifts
of those of the disc. -/
theorem isVectorLift_of_comparisonMap (ht : t ∈ U) {f : ℂ → SymmetricProductSpace S d} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f Ω) {z : ℂ} (hz : z ∈ Ω)
    (hW : f z ∉ W) {p : Fin d → S} {v w : Fin d → ℂ}
    (hl : IsVectorLift (fun y => comparisonMap h Φ t (f y)) z p v w) : IsVectorLift f z p v w := by
  obtain ⟨hv, hw⟩ := mfderiv_tupleMap_of_isVectorLift t hΩ hf hz hl
  have hp : SymmetricProductSpace.mk p = f z := hl.1.trans (hF.comparisonMap_of_notMem ht hW)
  rw [hF.mfderiv_tupleMap_of_notMem ht (hp ▸ hW)] at hv hw
  exact ⟨hp, hl.2.1, hv, hw⟩

/-- **Compared discs** of the complex structure of a nearby surface on a neighbourhood of the
diagonal. -/
theorem hasSignedPoints_comparisonMap [CompactSpace S] {a b : Fin d → Set S} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hT : Disjoint V (torus a ∪ torus b)) (hWV : W ⊆ V) {r : ℝ} (hrU : ball a₀ r ⊆ U)
    (ht : t ∈ ball a₀ r) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J s x =
      pullbackPath (Φ t) (complexStructurePath (SymmetricProductSpace (T t) d)) s x)
    {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) :
    HasSignedPoints φ fun z => comparisonMap h Φ t (diskExtension u z) := by
  obtain ⟨-, hW, hφ, hsm, hhol⟩ := hu
  obtain ⟨w, hw, hwd, hwu⟩ := hF.exists_homotopicWith_comparisonMap hrU ht
    (Disjoint.mono_left hWV (hT.mono_right subset_union_left)).symm
    (Disjoint.mono_left hWV (hT.mono_right subset_union_right)).symm hW
  have hwf : (fun z => comparisonMap h Φ t (diskExtension u z)) = diskExtension w := by
    funext z
    simp only [diskExtension]
    split_ifs <;> exact (hw _).symm
  refine ⟨?_, fun z hz hn => ?_, fun q hq => ?_, fun q hq F ε hF' hε => ?_⟩
  · refine hF.countable_diagonalPreimage_comparisonMap (hrU ht) hWV hV hdiag hsm
      (fun z hz hzV => (hhol z hz).trans ?_) ?_
    · rw [hJV _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hzV]
      rfl
    · simpa only [← hwf] using exists_nodup_of_disjoint hdiag hT hwd
  · obtain ⟨p, hp⟩ := mk_surjective (comparisonMap h Φ t (diskExtension u z))
    obtain ⟨O, P, hzO, hP, -, -⟩ := exists_isLocalLift_comparisonMap t isOpen_ball hsm hz hp
      (nodup_points_mk.1 (hp ▸ hn))
    exact ⟨O, P, hzO, hP⟩
  · simpa only [← hwf] using isCompact_setOf_mem_points hwd hq
  · rw [hwf] at hε
    exact ⟨w, hwd, (Quot.sound hwu.symm).trans hφ, hasMultiplicity_sum_sign hwd hq
      (fun z => by simpa only [← hwf] using hF' z) hε⟩

end RefinedNotions.SignedNaturality
