/-
The Meng-Taubes formula from the counts in a chamber.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.SeibergWitten.Chambers.Conjugate
import Canon.Lemmas.SeibergWitten.Chambers.HalfChern

/-!
# The Meng-Taubes formula from the counts in the chamber of a generator

Let `H₁(M)` be infinite cyclic with generator `t`.  If the counts of the structures of class
`j t` in the positive chamber of `t` are the coefficients of the expansion of the torsion
`t Δ / (t - 1)²`, then the counts in the chamber of small perturbations of the structures of
class `d t`, `d > 0`, are `a_{d+1} + 2 a_{d+2} + ⋯`: this chamber is the positive chamber of
`-t`, and charge conjugation carries it to the positive chamber of `t` and the class to `-d t`.

## Main results

* `SeibergWitten.MengTaubes.exists_count_eq_sum_alexander_coeff`: the formula.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial
open AlgebraicTopology CategoryTheory Set Module

noncomputable section

namespace SeibergWitten.MengTaubes

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- The data of a count of a structure for a metric: a positive orthonormal frame, a smooth field
of the class and an index at least two. -/
def IsDatum (o : Manifold.Orientation (𝓡∂ 3) M) (S : SmoothEulerStructure (𝓡∂ 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x))
    {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace (𝓡∂ 3) x) (k : ℕ) : Prop :=
  (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
    (∀ x, u x ≠ 0) ∧
    (∃ hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u,
      SmoothEulerStructure.mk u hu = S) ∧ 2 ≤ k

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- The opposite field is a datum of the conjugate structure. -/
theorem IsDatum.neg [TopologicalSpace.MetrizableSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x)}
    {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
    {he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : M) → TangentSpace (𝓡∂ 3) x} {k : ℕ} (h : IsDatum o S g he u k) :
    IsDatum o S.conj g he (-u) k := by
  obtain ⟨ho, hg, hus, hu0, ⟨hu, rfl⟩, hk⟩ := h
  exact ⟨ho, hg, hus.neg_section, fun x => neg_ne_zero.2 (hu0 x),
    ⟨hu.neg, (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm⟩, hk⟩

/-- **The Meng-Taubes formula from the counts in the chamber of the generator.**  Let every class
`d t` have a structure, and let the counts of the structures of class `j t` in the positive
chamber of `t` be defined and `ε ∑ k a_{k-j}`.  Then the counts in the chamber of small
perturbations of the structures of class `d t`, `d > 0`, are `ε ∑ k a_{d+k}`. -/
theorem exists_count_eq_sum_alexander_coeff (o : Manifold.Orientation (𝓡∂ 3) M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0)
    (hclass : ∀ d : ℕ, 0 < d → ∃ S : SmoothEulerStructure (𝓡∂ 3) M,
      IsHalfChernClass o S (QuotientAddGroup.mk (d • t)))
    (Δ : ℤ[T;T⁻¹]) (ε : ℤˣ)
    (hcount : ∀ (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M),
      IsHalfChernClass o S (QuotientAddGroup.mk (j • t)) →
      ∀ g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡∂ 3) x),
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
          IsSuitable he u k η) :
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
          IsMonopoleCount he u η (ε * ∑ᶠ j : ℕ, (j : ℤ) * Δ.coeff ((d : ℤ) + j))) ∧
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
  obtain ⟨hb, htor⟩ := Chambers.bettiNumber_one_of_generator ht ht'
  intro d hd
  refine ⟨hclass d hd, fun S hS g => ?_⟩
  have hS' : IsHalfChernClass o S (QuotientAddGroup.mk ((d : ℤ) • t)) := by
    rwa [natCast_zsmul]
  have hSc : IsHalfChernClass o S.conj (QuotientAddGroup.mk ((-(d : ℤ)) • t)) := by
    rw [neg_zsmul]
    exact hS'.conjugate
  obtain ⟨hall, hex⟩ := hcount _ _ hSc g
  have hsum : ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - -(d : ℤ)) =
      ∑ᶠ j : ℕ, (j : ℤ) * Δ.coeff ((d : ℤ) + j) :=
    finsum_congr fun i => by rw [sub_neg_eq_add, add_comm]
  have hchamber : ∀ {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
      {he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (x : M) → TangentSpace (𝓡∂ 3) x} {k : ℕ}
      {η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ}, IsDatum o S g he u k →
      (η ∈ smallPerturbations he u k ↔
        -η ∈ IsChamberInvariant.positiveChamber o he (-u) k t) := by
    rintro e he u k η ⟨ho, -, hus, hu0, ⟨hu, hS₀⟩, -⟩
    rw [Chambers.smallPerturbations_eq_positiveChamber_neg o hb htor (by exact_mod_cast hd) hS'
      he ho hus hu0 hS₀ k, Chambers.neg_mem_positiveChamber_neg_field_iff hb htor o ho hus hu0]
  refine ⟨fun e he u hu k η ho hg hus hS₀ hk hη hsuit => ?_, ?_⟩
  · have hD : IsDatum o S g he u k := ⟨ho, hg, hus, hsuit.2.2.2.2, ⟨hu, hS₀⟩, hk⟩
    have h := hall e he (-u) k (-η) hD.neg ((hchamber hD).1 hη)
      ((isSuitable_neg_field_iff k η).2 hsuit)
    rw [hsum] at h
    exact (isMonopoleCount_neg_field_iff η _).1 h
  · obtain ⟨e, he, u, k, η, hD, hη, hsuit⟩ := hex
    have hD' : IsDatum o S g he (-u) k := by
      have h := hD.neg
      rwa [SmoothEulerStructure.conj_conj_of_boundaryless] at h
    have hη' : -η ∈ smallPerturbations he (-u) k := by
      rw [hchamber hD', neg_neg, neg_neg]
      exact hη
    obtain ⟨ho, hg, hus, -, ⟨hu, hS₀⟩, hk⟩ := id hD'
    exact ⟨e, he, -u, hu, k, -η, ho, hg, hus, hS₀, hk, hη',
      (isSuitable_neg_field_iff k η).2 hsuit⟩

end SeibergWitten.MengTaubes
