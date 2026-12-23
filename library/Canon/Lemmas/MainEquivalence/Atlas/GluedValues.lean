import Canon.Lemmas.LanglandsStatement.Whittaker.SimpleRootCoordinate
import Canon.Lemmas.MainEquivalence.Atlas.CocycleAtlas
import Canon.Lemmas.MainEquivalence.VacuumCharacter.OrbitFunctions

/-!
# Linear forms on bundles glued by root elements

Linear forms on the first cohomology of the lines of the simple roots give a function on the bundles
that are glued by products of root elements.  It does not depend on the gluing.

## Main results

* `LanglandsStatement.TorusFrame.map_sum_eq_of_isGluedBy`: **the function is natural.**
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct BunUnipotent BunUnipotent.Cospan
open PositiveGradedBialgebra
open Multiplicative (ofAdd)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} {w : TorusFrame F}

/-- A linear form on the cohomology of the line of a simple root is natural in the bundle. -/
theorem IsSimpleRootCoordinate.rTensor_transition {α : Λ}
    {ξ a : H ⧸ P.borel} (h : IsSimpleRootCoordinate P α ξ a) (hG : IsReductive k H)
    {l : Module.Dual k w.curve.A} (hl : w.coboundaries α ≤ LinearMap.ker l)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {Y Y' : FramedPoint r w.twoCharts} (m : Y.point ⟶ Y'.point) :
    TensorProduct.lid k _ (l.rTensor _ (pointHom Y'.transition (P.radicalRestriction a))) =
      m.borel.map (TensorProduct.lid k _
        (l.rTensor _ (pointHom Y.transition (P.radicalRestriction a)))) := by
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨q, ⟨-, hq⟩, -⟩ := FramedPoint.existsUnique_isArrow hinj hr m
  let K := Y'.point.borel.algebra
  let L : w.curve.A ⊗[k] K →ₗ[k] K := (TensorProduct.lid k K).toLinearMap ∘ₗ l.rTensor K
  let φ {R : Type u} [CommRing R] [Algebra k R] (n : Points k (H ⧸ P.radical) R) : R :=
    pointHom n (P.radicalRestriction a)
  have hφ {R : Type u} [CommRing R] [Algebra k R] (n n' : Points k (H ⧸ P.radical) R) :
      φ (n * n') = φ n + φ n' := h.pointHom_radical_mul hG n n'
  have hl₀ (x : w.curve.A₀) : l (w.curve.i₀ x) = 0 := hl (Submodule.mem_sup_left ⟨x, rfl⟩)
  have hl₁ (x : w.curve.A₁) : l (w.point (ofAdd α) * w.curve.i₁ x) = 0 :=
    hl (Submodule.mem_sup_right ⟨x, rfl⟩)
  have h₀ (z : w.curve.A₀ ⊗[k] K) :
      L (Algebra.TensorProduct.map w.curve.i₀ (AlgHom.id k K) z) = 0 := by
    induction z with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul x y => simp [L, hl₀]
  have h₁ (z : w.curve.A₁ ⊗[k] K) : L ((w.point (ofAdd α) ⊗ₜ 1) *
      Algebra.TensorProduct.map w.curve.i₁ (AlgHom.id k K) z) = 0 := by
    induction z with
    | zero => simp
    | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, add_zero]
    | tmul x y => simp [L, hl₁]
  have h₂ (z : w.curve.A ⊗[k] Y.point.borel.algebra) :
      L (Algebra.TensorProduct.map (AlgHom.id k _) m.borel.map.hom z) =
        m.borel.map (TensorProduct.lid k _ (l.rTensor _ z)) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [L]
  have e := (hφ _ _).symm.trans ((congrArg φ hq).trans (hφ _ _))
  have e₁ := h.pointHom_act hG (BorelTorus.chartCharacter (R := .of k w.curve.A) w.point K)
    (pointsMap k (H ⧸ P.radical) (Algebra.TensorProduct.map w.curve.i₁ (AlgHom.id k K)) q.2)
  have e' := congrArg L e
  have t₁ : L (φ ((P.radicalCospan (CommAlgCat.ofHom w.curve.i₀) (CommAlgCat.ofHom w.curve.i₁)
      w.point).left.app K q.1)) = 0 := h₀ _
  have t₂ : L (φ ((P.radicalCospan (CommAlgCat.ofHom w.curve.i₀) (CommAlgCat.ofHom w.curve.i₁)
      w.point).right.app K q.2)) = 0 := (congrArg L e₁).trans (h₁ _)
  rw [map_add, map_add] at e'
  exact (zero_add _).symm.trans ((congrArg (· + _) t₁.symm).trans (e'.trans
    ((congrArg (_ + ·) t₂).trans ((add_zero _).trans (h₂ _)))))

namespace TorusFrame

variable {ι Y : Type u} [Finite ι] [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {l : ι → Module.Dual k w.curve.A} {n n' : ℕ} {i : Fin n → ι} {i' : Fin n' → ι}
  {f : Fin n → w.curve.A} {f' : Fin n' → w.curve.A}

/-- **The function that linear forms give on glued bundles** is natural, for all gluings. -/
theorem map_sum_eq_of_isGluedBy (hG : IsReductive k H) (hD : D.torus = P.torus)
    (hl : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j))
    (hl' : ∀ j, l j ≠ 0 → D.P.root j ∈ P.simpleRoots)
    (hi : ∀ t, D.P.root (i t) ∈ P.positiveRoots) (hi' : ∀ t, D.P.root (i' t) ∈ P.positiveRoots)
    {a a' d : BunUnipotentPoint P.toBorelTorus X F} {x : Fin n → a.borel.algebra}
    {x' : Fin n' → a'.borel.algebra} (h : w.IsGluedBy a (w.gluing D i f x))
    (h' : w.IsGluedBy a' (w.gluing D i' f' x')) (m : a ⟶ d) (m' : a' ⟶ d) :
    m.borel.map (∑ t, l (i t) (f t) • x t) = m'.borel.map (∑ t, l (i' t) (f' t) • x' t) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨g, hg, hg₀⟩ := exists_radicalPoint_gluing hG hD hi f x
  obtain ⟨g', hg', hg₀'⟩ := exists_radicalPoint_gluing hG hD hi' f' x'
  obtain ⟨e₀, e₁, ht⟩ := h.exists_isTransition hinj hr hg₀
  obtain ⟨e₀', e₁', ht'⟩ := h'.exists_isTransition hinj hr hg₀'
  obtain ⟨Z, rfl⟩ := FramedPoint.exists_point_eq (r := r) (c := w.twoCharts) hA hinj hr d
  have key (j : ι) : m.borel.map (∑ t, if i t = j then l j (f t) • x t else 0) =
      m'.borel.map (∑ t, if i' t = j then l j (f' t) • x' t else 0) := by
    by_cases hj : l j = 0
    · simp [hj]
    obtain ⟨ξ, a₀, ha, -⟩ := exists_isSimpleRootCoordinate P hG (hl' j hj)
    obtain ⟨c, hc, hc'⟩ := ha.exists_pointHom_ofFn hG hD
    have hs {n : ℕ} {i : Fin n → ι} (hi : ∀ t, D.P.root (i t) ∈ P.positiveRoots)
        (f : Fin n → w.curve.A) {K : Type u} [CommRing K] [Algebra k K] (x : Fin n → K) :
        TensorProduct.lid k K ((l j).rTensor K (∑ t, c (i t) • (f t ⊗ₜ[k] x t))) =
          c j • ∑ t, if i t = j then l j (f t) • x t else 0 := by
      rw [map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs with h
      · subst h
        simp
      · rw [not_not.1 fun h' ↦ h (D.P.root.injective ((hc _ (hi t)).1 h')), zero_smul, map_zero,
          map_zero, smul_zero]
    have hcj : c j ≠ 0 := (hc j (P.toBorelTorus.simpleRoots_subset (hl' j hj))).2 rfl
    have e := (ha.rTensor_transition hG (hl j) hr (Y := ⟨a, g, e₀, e₁, ht⟩) m).symm.trans
      (ha.rTensor_transition hG (hl j) hr (Y := ⟨a', g', e₀', e₁', ht'⟩) m')
    dsimp only at e
    rw [hc' hi hg, hc' hi' hg', hs hi, hs hi'] at e
    exact smul_right_injective _ hcj ((map_smul m.borel.map.hom _ _).symm.trans
      (e.trans (map_smul m'.borel.map.hom _ _)))
  have := Fintype.ofFinite ι
  have hs {n : ℕ} (i : Fin n → ι) (f : Fin n → w.curve.A) {K : Type u} [CommRing K] [Algebra k K]
      (x : Fin n → K) : ∑ t, l (i t) (f t) • x t =
        ∑ j, ∑ t, if i t = j then l j (f t) • x t else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ by simp
  rw [hs, hs, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ key j

end TorusFrame

end LanglandsStatement
