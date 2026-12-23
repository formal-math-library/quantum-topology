import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Braiding

/-!
# The series of an R-matrix braiding

An R-matrix braiding is the flip after every standard series, of which one exists, so it is unique.
A series map with constant term `1` is the flip times the Cartan part on vectors killed by every
`E i`.

## Main results

* `Canon.WeightRepresentation.IsRMatrixBraiding.exists_series`
* `Canon.WeightRepresentation.IsSeriesMap.apply_eq`
* `Canon.WeightRepresentation.IsSeriesMap.apply_singular`
* `Canon.WeightRepresentation.IsRMatrixBraiding.unique`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} {κ : X → X → Sˣ} {V W : WeightRepresentation R q}
  {c d : tensor V W ⟶ tensor W V} {θ : List I → List I →₀ S}

/-- An R-matrix braiding is the series map of a standard series. -/
theorem IsRMatrixBraiding.exists_series (hc : IsRMatrixBraiding κ c) :
    ∃ θ, IsStandardSeries R q κ θ ∧ IsSeriesMap κ θ c :=
  let ⟨θ, hθ⟩ := hc.2.2.2.1
  ⟨θ, hθ, hc.2.2.2.2 θ hθ⟩

/-- A series map is given by the sum over any finite set that contains the words not killing the
first vector. -/
theorem IsSeriesMap.apply_eq (hc : IsSeriesMap κ θ c) {μ ν : X} {x : V.space} {y : W.space}
    (hx : x ∈ V.weightSpace μ) (hy : y ∈ W.weightSpace ν) {t : Finset (List I)}
    (ht : ∀ a ∉ t, V.monomialE a x = 0) :
    c.toLinearMap (x ⊗ₜ[S] y) = ∑ a ∈ t, (θ a).sum fun b r =>
      (r * (κ (μ + (a.map R.root).sum) (ν - (a.map R.root).sum) : S)) •
        (W.monomialF b y ⊗ₜ[S] V.monomialE a x) := by
  classical
  obtain ⟨s, hs, h⟩ := hc μ ν x hx y hy
  rw [h, Finset.sum_subset Finset.subset_union_left fun a _ ha => by simp [Finsupp.sum, hs a ha],
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := t)) fun a _ ha => by
      simp [Finsupp.sum, ht a ha]]

/-- A series map with constant term `1` is the flip times the Cartan part on a vector killed by
every `E i`. -/
theorem IsSeriesMap.apply_singular (hc : IsSeriesMap κ θ c) (h0 : θ [] = Finsupp.single [] 1)
    {μ ν : X} {x : V.space} (hx : x ∈ V.weightSpace μ) (hE : ∀ i, V.E i x = 0) {y : W.space}
    (hy : y ∈ W.weightSpace ν) :
    c.toLinearMap (x ⊗ₜ[S] y) = (κ μ ν : S) • (y ⊗ₜ[S] x) := by
  rw [hc.apply_eq hx hy (t := {[]}) fun a ha => ?_]
  · simp [h0, monomialE, monomialF]
  · obtain ⟨l, i, rfl⟩ := (List.eq_nil_or_concat a).resolve_left fun e => ha (by simp [e])
    simp [monomialE, hE i]

/-- There is at most one R-matrix braiding of a pair, over any ring and at any parameter. -/
theorem IsRMatrixBraiding.unique (hc : IsRMatrixBraiding κ c) (hd : IsRMatrixBraiding κ d) :
    c = d := by
  obtain ⟨θ, hθ, hs⟩ := hc.exists_series
  refine WeightRepresentation.hom_ext (V.ext_tensor W fun μ ν x hx y hy => ?_)
  obtain ⟨t, ht, -⟩ := hs μ ν x hx y hy
  exact (hs.apply_eq hx hy ht).trans ((hd.2.2.2.2 θ hθ).apply_eq hx hy ht).symm

end Canon.WeightRepresentation

end
