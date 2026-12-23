/-
The counts of a homology S¹ × S² from one count in each class.
-/
import Canon.Lemmas.SeibergWitten.Chambers.OrthonormalFrame
import Canon.Lemmas.SeibergWitten.Chambers.Suitable
import Canon.Lemmas.SeibergWitten.MengTaubes.Assembly
import Canon.Lemmas.SeibergWitten.TorsionSide.ClosedValue
import Canon.Lemmas.SeibergWitten.TorsionSide.StretchedCount

/-!
# The counts from the glued counts

Let `H₁(M)` be infinite cyclic with generator `t`.  The count of one datum in the positive
chamber, for instance a long stretched neck where the count is given by gluing, is that of every
datum of the same structure in the chamber, and every metric has data in the chamber.  So if the
glued counts are the coefficients of the centred value of a surgery presentation, and this value
is read from the Alexander polynomial, the Meng-Taubes formula holds.

## Main results

* `SeibergWitten.MengTaubes.exists_isDatum_suitable`: data in the chamber for every metric.
* `SeibergWitten.MengTaubes.count_of_stretched`: the counts in the chamber from one in each class.
* `SeibergWitten.MengTaubes.exists_count_eq_of_value`: the formula from the centred value.
-/

universe u v w x

open scoped Manifold ContDiff LaurentPolynomial
open AlgebraicTopology CategoryTheory Set Module GroupRing

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- A datum whose count is known and which lies in the positive chamber and is suitable for every
Sobolev index. -/
def HasStretchedCount (o : Manifold.Orientation (𝓡∂ 3) M) (S : SmoothEulerStructure (𝓡∂ 3) M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (n : ℤ) : Prop :=
  ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace (𝓡∂ 3) x)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u)
    (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    SmoothEulerStructure.mk u hu = S ∧
    (∀ k, η ∈ IsChamberInvariant.positiveChamber o he u k t) ∧ (∀ k, IsSuitable he u k η) ∧
    IsMonopoleCount he u η n

variable (o : Manifold.Orientation (𝓡∂ 3) M)
  (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
  (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ j : ℤ, h = j • t)
  (ht' : ∀ j : ℤ, j • t = 0 → j = 0)

omit [SecondCountableTopology M] in
include ht ht' in
/-- **Every metric has suitable data in the positive chamber**, for every structure with a half
Chern class. -/
theorem exists_isDatum_suitable {S : SmoothEulerStructure (𝓡∂ 3) M}
    {c : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))} (hS : IsHalfChernClass o S c)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x)) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x) (k : ℕ)
      (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
      IsDatum o S g he u k ∧ η ∈ IsChamberInvariant.positiveChamber o he u k t ∧
        IsSuitable he u k η := by
  obtain ⟨hb, htor⟩ := Chambers.bettiNumber_one_of_generator ht ht'
  obtain ⟨e₀, he₀, u, hu, -, hS₀, ⟨-, -, ho₀, hus, hu0, -⟩, -⟩ := hS
  obtain ⟨e, he, hg, ho⟩ := exists_orthonormal_frame_orientation g o he₀ ho₀
  obtain ⟨η, -, hη⟩ := Chambers.exists_suitable_mem_positiveChamber (u := u) hb htor o he ho hus hu0
  exact ⟨e, he, u, 2, η, ⟨ho, hg, hus, hu0, ⟨hu, hS₀⟩, le_rfl⟩, (hη 2).1, (hη 2).2⟩

omit [SecondCountableTopology M] in
include ht ht' in
/-- **The counts in the chamber from one count for each structure**: the hypothesis of
`exists_count_eq_sum_alexander_coeff`. -/
theorem count_of_stretched (Δ : ℤ[T;T⁻¹]) (ε : ℤˣ)
    (hdata : ∀ (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M),
      IsHalfChernClass o S (QuotientAddGroup.mk (j • t)) →
      HasStretchedCount o S t (ε * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j)))
    (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M)
    (hS : IsHalfChernClass o S (QuotientAddGroup.mk (j • t)))
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x)) :
    (∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x) (k : ℕ)
      (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
      IsDatum o S g he u k → η ∈ IsChamberInvariant.positiveChamber o he u k t →
        IsSuitable he u k η →
        IsMonopoleCount he u η (ε * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j))) ∧
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x) (k : ℕ)
      (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
      IsDatum o S g he u k ∧ η ∈ IsChamberInvariant.positiveChamber o he u k t ∧
        IsSuitable he u k η := by
  refine ⟨fun e he u k η hD hp hη => ?_, exists_isDatum_suitable o t ht ht' hS g⟩
  obtain ⟨e₀, he₀, u₀, hu₀, η₀, ho₀, hS₀, hp₀, hη₀, hn⟩ := hdata j S hS
  obtain ⟨hb, htor⟩ := Chambers.bettiNumber_one_of_generator ht ht'
  exact isMonopoleCount_of_isDatum hb htor ho₀ hS₀ hp₀ hη₀ hn hD hp hη

include ht ht' in
/-- **The formula from the centred value.**  Let every class `d t` have a structure, let the
piece `N` of a torus system have, at exponent `2 j` of its centred value, a count in the positive
chamber of every structure of class `j t`, and let this value be read from the symmetric
polynomial `Δ` by a surgery presentation.  Then the counts in the chamber of small perturbations
are given by `Δ`. -/
theorem exists_count_eq_of_value
    (hclass : ∀ d : ℕ, 0 < d → ∃ S : SmoothEulerStructure (𝓡∂ 3) M,
      IsHalfChernClass o S (QuotientAddGroup.mk (d • t)))
    {𝒯 : TorusSystem.{v, w, x}} {J : Valuation 𝒯} (Z : Centring 𝒯) {N : 𝒯.Piece}
    {c : 𝒯.H N →+ ℤ} (hN : 𝒯.IsAdmissible N c)
    (hdata : ∀ (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M),
      IsHalfChernClass o S (QuotientAddGroup.mk (j • t)) →
      HasStretchedCount o S t ((Z.value J N c).coeff (2 * j)))
    {P X : LaurentSeries ℤ} (hP : P ≠ 0) (hX : P * Z.value J N c = X) {Δ : ℤ[T;T⁻¹]}
    (hΔ : LaurentPolynomial.invert Δ = Δ) (hΔ0 : Δ ≠ 0) {σ : ℤˣ}
    (hτ : X * Centring.factor 1 ^ 2 = HahnSeries.single 0 (σ : ℤ) * doubleHom Δ * P) :
    ∀ d : ℕ, 0 < d →
      (∃ S : SmoothEulerStructure (𝓡∂ 3) M,
        IsHalfChernClass o S (QuotientAddGroup.mk (d • t))) ∧
      ∀ S : SmoothEulerStructure (𝓡∂ 3) M, IsHalfChernClass o S (QuotientAddGroup.mk (d • t)) →
        ∀ g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M => TangentSpace (𝓡∂ 3) x),
        (∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
          (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (x : M) → TangentSpace (𝓡∂ 3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (k : ℕ)
          (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x, ((he.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
          (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) →
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) →
          SmoothEulerStructure.mk u hu = S → 2 ≤ k →
          η ∈ smallPerturbations he u k → IsSuitable he u k η →
          IsMonopoleCount he u η (σ * ∑ᶠ j : ℕ, (j : ℤ) * Δ.coeff ((d : ℤ) + j))) ∧
        ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
          (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (x : M) → TangentSpace (𝓡∂ 3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (k : ℕ)
          (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x, ((he.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
          (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
          SmoothEulerStructure.mk u hu = S ∧ 2 ≤ k ∧
          η ∈ smallPerturbations he u k ∧ IsSuitable he u k η := by
  refine exists_count_eq_sum_alexander_coeff o t ht ht' hclass Δ σ fun j S hS g =>
    count_of_stretched o t ht ht' Δ σ (fun j S hS => ?_) j S hS g
  rw [← Centring.coeff_value_eq_sum hN hP hX hΔ hΔ0 hτ j]
  exact hdata j S hS

end SeibergWitten.MengTaubes
