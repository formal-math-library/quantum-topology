/-
The weight system of Rozansky and Witten is a map of graded algebras.
-/
import Canon.Lemmas.RozanskyWitten.Orderings
import Canon.Lemmas.RozanskyWitten.Product

/-!
# The weight system and the disjoint union

A weight system sends diagrams of degree `k` to classes of degree `2k`, the empty diagram to the
class of `1` and disjoint unions to products, provided that `Θ` has a representative.

* `RozanskyWitten.IsWeightSystem.exists_eq_lof`: the degrees.
* `RozanskyWitten.IsWeightSystem.exists_apply_one`: the value on the empty diagram.
* `RozanskyWitten.IsWeightSystem.exists_apply_mul`: the product.
* `RozanskyWitten.IsWeightSystem.apply_eq_zero_of_lt`: vanishing above half the dimension.
-/

open scoped Manifold ContDiff DirectSum

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

open Manifold Manifold.DolbeaultCohomology

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℂ (Fin m)) Y]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω Y]
  {σ : (x : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x [⋀^Fin 2]→L[ℂ] ℂ}
  {W : Jacobi.Space ℂ Empty →ₗ[ℂ]
    ⨁ k : ℕ, DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k)}

/-- The weight system sends degree `k` to `H^{0,2k}`. -/
theorem IsWeightSystem.exists_eq_lof (hW : IsWeightSystem σ W)
    (hrep : ∃ Φ, IsThetaRepresentative σ Φ)
    {k : ℕ} {x : Jacobi.Space ℂ Empty} (hx : x ∈ Jacobi.Space.degreePart ℂ k) :
    ∃ a, W x = DirectSum.lof ℂ ℕ
      (fun k : ℕ => DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k)) k a := by
  obtain ⟨Φ, hΦ⟩ := hrep
  have h : Jacobi.Space.degreePart ℂ k ≤
      (LinearMap.range (DirectSum.lof ℂ ℕ
      (fun k : ℕ => DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k)) k)).comap W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, rfl⟩
    obtain ⟨c⟩ := nonempty_choices D
    obtain ⟨a, -, ha⟩ := hW k D Φ c hΦ
    exact ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := h hx
  exact ⟨a, ha.symm⟩

/-- The weight system sends the empty diagram to the class of the constant `1`. -/
theorem IsWeightSystem.exists_apply_one (hW : IsWeightSystem σ W)
    (hrep : ∃ Φ, IsThetaRepresentative σ Φ) :
    ∃ a : DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * 0),
      IsClassOf (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (EuclideanSpace ℂ (Fin m)) (Fin 0) 1) a ∧
      W 1 = DirectSum.lof ℂ ℕ
      (fun k : ℕ => DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k)) 0 a := by
  obtain ⟨Φ, hΦ⟩ := hrep
  obtain ⟨c⟩ := nonempty_choices (k := 0)
    (Jacobi.Diagram.nil (Fin 0) Empty : Jacobi.Diagram (Fin (2 * 0)) Empty)
  obtain ⟨a, ha, hWa⟩ := hW 0 _ Φ c hΦ
  refine ⟨a, ?_, ?_⟩
  · rw [funext fun x => weightForm_of_isEmpty σ Φ c x] at ha
    exact ha
  · rw [Jacobi.Space.one_def, Jacobi.Diagram.cls_fin]
    exact hWa

/-- The weight system sends disjoint unions to products. -/
theorem IsWeightSystem.exists_apply_mul (hW : IsWeightSystem σ W)
    (hrep : ∃ Φ, IsThetaRepresentative σ Φ)
    {k l : ℕ} {x y : Jacobi.Space ℂ Empty}
    {a : DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k)}
    {b : DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * l)}
    (hx : W x = DirectSum.lof ℂ ℕ
      (fun k : ℕ => DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k)) k a)
    (hy : W y = DirectSum.lof ℂ ℕ
      (fun k : ℕ => DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k)) l b) :
    ∃ c : DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * (k + l)),
      IsWedgeProduct a b c ∧ W (x * y) = DirectSum.lof ℂ ℕ
        (fun k : ℕ => DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k)) (k + l) c := by
  obtain ⟨Φ, hΦ⟩ := hrep
  choose cup hcup using fun i j : ℕ => exists_cup (E := EuclideanSpace ℂ (Fin m)) (X := Y)
    (show 2 * i + 2 * j = 2 * (i + j) by omega)
  let ι := DirectSum.lof ℂ ℕ
    (fun k : ℕ => DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k))
  let B : (⨁ i : ℕ, DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * i)) →ₗ[ℂ]
      (⨁ j : ℕ, DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * j)) →ₗ[ℂ]
        ⨁ r : ℕ, DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * r) :=
    DirectSum.toModule ℂ ℕ _ fun i => LinearMap.flip (DirectSum.toModule ℂ ℕ _ fun j =>
      LinearMap.flip ((cup i j).compr₂ (ι (i + j))))
  have hB : ∀ i j u v, B (ι i u) (ι j v) = ι (i + j) (cup i j u v) := fun i j u v => by
    simp [B, ι]
  have key : (LinearMap.mul ℂ (Jacobi.Space ℂ Empty)).compr₂ W = B.compl₁₂ W W := by
    refine Jacobi.Space.hom_ext fun p D => Jacobi.Space.hom_ext fun q D' => ?_
    obtain ⟨i, rfl⟩ := even_iff_exists_two_mul.1 (even_vertices D)
    obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.1 (even_vertices D')
    obtain ⟨c⟩ := nonempty_choices D
    obtain ⟨c'⟩ := nonempty_choices D'
    obtain ⟨c'', hc''⟩ := exists_choices_closedSum σ Φ c c'
    obtain ⟨u, hu, hWu⟩ := hW i D Φ c hΦ
    obtain ⟨v, hv, hWv⟩ := hW j D' Φ c' hΦ
    obtain ⟨e, he, hWe⟩ := hW (i + j) _ Φ c'' hΦ
    rw [hc''] at he
    have hce : cup i j u v = e :=
      (hcup i j u v).unique (isWedgeProduct_of_isClassOf hu hv _ he)
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply]
    rw [hWu, hWv, hB, hce, ← hWe, ← Jacobi.Diagram.cls_fin, ← Jacobi.Diagram.cls_fin,
      Jacobi.Space.cls_mul_cls, Jacobi.Diagram.cls_eq_of]
  refine ⟨cup k l a b, hcup k l a b, ?_⟩
  rw [← hB k l a b, ← hx, ← hy]
  exact congrArg (fun f => f x y) key

/-- Above half the dimension the weight system vanishes. -/
theorem IsWeightSystem.apply_eq_zero_of_lt (hW : IsWeightSystem σ W)
    (hrep : ∃ Φ, IsThetaRepresentative σ Φ)
    {k : ℕ} (hk : m < 2 * k) {x : Jacobi.Space ℂ Empty}
    (hx : x ∈ Jacobi.Space.degreePart ℂ k) : W x = 0 := by
  obtain ⟨a, ha⟩ := hW.exists_eq_lof hrep hx
  have := subsingleton_of_finrank_lt (E := EuclideanSpace ℂ (Fin m)) (X := Y) (q := 2 * k)
    (by rwa [finrank_euclideanSpace_fin])
  rw [ha, Subsingleton.elim a 0, map_zero]

end RozanskyWitten

end
