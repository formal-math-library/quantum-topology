import Canon.Lemmas.MainEquivalence.Reduced.ReducedDegrees
import Canon.MainEquivalence.BundleDegrees

/-!
# Cohomology of bundles under a subgroup with given degrees

Let `L` be a subgroup of a split reductive group, and let a bundle under `L` on a curve have given
degrees. A representation of `L` that is a part of one of the group is triangular, with lines of
these degrees. So it has no first cohomology if they are large, and no sections if they are
negative.

## Main results

* `HopfAlgebra.CellDatum.HasDegrees.surjective_cech`,
  `HopfAlgebra.CellDatum.HasDegrees.cohomologyLE`: large degrees.
* `HopfAlgebra.CellDatum.HasDegrees.sections_eq_bot`: negative degrees.
* `HopfAlgebra.CellDatum.HasDegrees.lineDegreeLE`: lines.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra Module PositiveGradedBialgebra TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)
open SatakeTheory.CoarseFunctor
open scoped Matrix

namespace FDComod.IsComatrix

variable {k A B : Type*} [Field k] [Ring A] [Bialgebra k A] [Ring B] [Bialgebra k B] {n m : ℕ}
  {c : Fin n → Fin n → A}

/-- Some rows and columns of a matrix of coefficients that have no other entries in a subgroup. -/
theorem map_of_injective (hc : IsComatrix (k := k) c) (φ : A →ₐc[k] B) {e : Fin m → Fin n}
    (he : Function.Injective e) (h : ∀ p, ∀ q ∉ Set.range e, φ (c (e p) q) = 0) :
    IsComatrix (k := k) fun p q ↦ φ (c (e p) (e q)) := by
  refine ⟨fun p q ↦ ?_, fun p q ↦ ?_⟩
  · refine (CoalgHomClass.map_comp_comul_apply φ _).symm.trans ?_
    rw [hc.1, map_sum]
    refine (Fintype.sum_of_injective e he _ _ (fun a ha ↦ ?_) fun a ↦ rfl).symm
    rw [TensorProduct.map_tmul]
    exact (congrArg (· ⊗ₜ _) (h p a ha)).trans (TensorProduct.zero_tmul _ _)
  · refine (CoalgHomClass.counit_comp_apply φ _).trans ?_
    rw [hc.2]
    simp [he.eq_iff]

end FDComod.IsComatrix

namespace CurveField.IsTriangular

variable {k F V : Type*} [Field k] [Field F] [Algebra k F] [AddCommGroup V] [Module k V]
  [Module F V] [IsAlgClosed k] [IsCurveField k F] {L : Place k F → Submodule k V} {n : ℕ}
  {e : V ≃ₗ[F] Fin n → F} {h : Fin n → ℤ} {U : Place k F → Matrix (Fin n) (Fin n) F}
  {D : Fin n → Place k F →₀ ℤ}

/-- A triangular bundle whose lines have negative degrees has no sections. -/
theorem H0_eq_bot (H : IsTriangular L e h U D) (hD : ∀ j, degree (D j) < 0) : H0 L = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  by_contra h0
  obtain ⟨q, hq⟩ := Function.ne_iff.1 (e.map_ne_zero_iff.2 h0)
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j ↦ e v j ≠ 0).exists_max_image h
    ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩⟩
  have key (x : Place k F) : (e v ᵥ* U x) j = e v j := by
    have h1 (p : Fin n) : e v p * U x p j = if p = j then e v p else 0 := by
      by_cases hp : e v p = 0
      · simp [hp]
      · rw [H.apply_of_le x p j (hmax p (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩)),
          Matrix.one_apply]
        split_ifs <;> simp
    simp [Matrix.vecMul, dotProduct, h1]
  have h1 : e v j ∈ H0 (divisorLattice (D j)) :=
    mem_H0.2 fun x ↦ key x ▸ (H.mem_iff x v).1 (mem_H0.1 hv x) j
  rw [H0_divisorLattice_eq_bot (hD j)] at h1
  exact (Finset.mem_filter.1 hj).2 h1

end CurveField.IsTriangular

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field F]
  [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  {s : T.RationalPoint ψ} {g : Place k F → Points k H F} (hg : ∀ x, (s.act (g x)).IsRegularAt x)
  {deg : Fin n → ℕ} (htri : ∀ x p q, pointHom (g x) (c p q) ≠ 0 → p = q ∨ deg p < deg q)

include hψ hc hg htri

/-- A triangular bundle whose lines have negative degrees has no sections. -/
theorem sections_eq_bot_of_triangular {m : ℤ}
    (h : ∀ p, m * degree (poleDivisor (k := k) (ψ (C.coord k))) +
      ∑ᶠ x, ord x (pointHom (g x) (c p p)) < 0) : T.sections c m = ⊥ := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨e, U, D, hD, hdeg⟩ := exists_isTriangular hψ hc hg htri m
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec (k := k) hψ.transcendental
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ T.eq_of_toFibre₀_eq hψ hc hv (zero_mem _) ?_
  have h1 := (T.mem_H0_twist_iff hψ hc hP₀ hP₁ m _).2 ⟨v, hv, rfl⟩
  rw [hD.H0_eq_bot fun p ↦ hdeg p ▸ h p, Submodule.mem_bot] at h1
  rw [h1, Prod.fst_zero, map_zero]

end ClassicalLanglands.BunG.TwoChartTorsor

namespace HopfAlgebra.CellDatum.HasDegrees

variable {k H L F X : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [AddCommGroup X] [AddCommGroup Y] [Field F] [Algebra k F] [Finite ι]
  {D : CellDatum k H ι X Y} [D.P.IsReduced] {b : D.P.Base} {φ : H →ₐc[k] L} {C : TwoChartCurve k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} {W : TwoChartTorsor L C k} {μ : X →+ ℤ} (h : D.HasDegrees b φ ψ W μ)
  {n m : ℕ} {c : Fin n → Fin n → H} {χ : Fin n → X} (hc : FDComod.IsComatrix (k := k) c)
  (hχ : ∀ p q, D.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)
  {e : Fin m → Fin n} (he : Function.Injective e)

include h hc hχ he

/-- Parts of a representation of the group are triangular on the bundle. -/
theorem exists_triangular : ∃ (w : W.RationalPoint ψ) (g : Place k F → Points k L F)
    (deg : Fin m → ℕ), (∀ x, (w.act (g x)).IsRegularAt x) ∧
      (∀ x p q, pointHom (g x) (φ (c (e p) (e q))) ≠ 0 → p = q ∨ deg p < deg q) ∧
      ∀ p, ∑ᶠ x, ord x (pointHom (g x) (φ (c (e p) (e p)))) = -μ (χ (e p)) := by
  obtain ⟨w, β, g, rfl, hg⟩ := h
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  let a (p : Fin m) := D.P.toLinearMap (χ (e p)) r
  obtain ⟨M, hM⟩ := (Set.finite_range a).bddAbove
  have hM' (p) : a p ≤ M := hM ⟨p, rfl⟩
  have h1 (x : Place k F) (p q : Fin m) : pointHom (g x) (φ (c (e p) (e q))) =
      pointMatrix c (β.unipotent x) (e p) (e q) * β.torus x (ofAdd (χ (e q))) := by
    rw [← β.pointHom_point hc hχ, ← (hg x).1]
    rfl
  refine ⟨w, g, fun p ↦ (M - a p).toNat, fun x ↦ (hg x).2, fun x p q hpq ↦ ?_, fun p ↦ ?_⟩
  · by_contra hn
    rw [not_or, not_lt] at hn
    have h2 : a p ≤ a q := by
      have h3 : (M - a q).toNat ≤ (M - a p).toNat := hn.2
      have := hM' p
      have := hM' q
      omega
    rw [h1, D.pointMatrix_apply_of_le hχ hc hr (β.unipotent_mem x) h2,
      Matrix.one_apply_ne (he.ne hn.1), zero_mul] at hpq
    exact hpq rfl
  · have h2 (x : Place k F) : pointHom (g x) (φ (c (e p) (e p))) = β.torus x (ofAdd (χ (e p))) := by
      rw [h1, D.pointMatrix_apply_of_le hχ hc hr (β.unipotent_mem x) le_rfl, Matrix.one_apply_eq,
        one_mul]
    simp only [h2]
    exact (neg_neg _).symm

variable [IsAlgClosed k] [IsCurveField k F] (hψ : TwoChartCurve.IsFunctionField ψ)
  (hc' : FDComod.IsComatrix (k := k) fun p q ↦ φ (c (e p) (e q)))

include hψ hc'

/-- A part of a representation has no sections on the bundle if its lines have negative degrees. -/
theorem sections_eq_bot {t : ℤ}
    (ht : ∀ p, t * degree (poleDivisor (k := k) (ψ (C.coord k))) < μ (χ (e p))) :
    W.sections (fun p q ↦ φ (c (e p) (e q))) t = ⊥ := by
  obtain ⟨w, g, deg, hg, htri, hdeg⟩ := h.exists_triangular hc hχ he
  refine TwoChartTorsor.sections_eq_bot_of_triangular hψ hc' hg htri fun p ↦ ?_
  rw [hdeg]
  linarith [ht p]

variable [CharZero k]

/-- A part of a representation has no first cohomology on the bundle if its lines have large
degrees. -/
theorem surjective_cech {t : ℤ} (ht : ∀ p, 2 * (genus k F : ℤ) - 2 + μ (χ (e p)) <
      t * degree (poleDivisor (k := k) (ψ (C.coord k)))) :
    Function.Surjective (W.cech (fun p q ↦ φ (c (e p) (e q))) t) := by
  obtain ⟨w, g, deg, hg, htri, hdeg⟩ := h.exists_triangular hc hχ he
  refine TwoChartTorsor.surjective_cech_of_triangular hψ hc' hg htri fun p ↦ ?_
  rw [hdeg]
  linarith [ht p]

attribute [local instance] AffineTorsor.rowsModule in
/-- A part of a representation with lines of large degrees has the bound zero. -/
theorem cohomologyLE {t : ℤ} (ht : ∀ p, 2 * (genus k F : ℤ) - 2 + μ (χ (e p)) <
      t * degree (poleDivisor (k := k) (ψ (C.coord k)))) :
    W.CohomologyLE (fun p q ↦ φ (c (e p) (e q))) t 0 := by
  have h1 := W.surjective_cechBase_iff.2 (h.surjective_cech hc hχ he hψ hc' ht)
  intro p
  have := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 h1)
  exact (rank_subsingleton' _ _).le

end HopfAlgebra.CellDatum.HasDegrees

/-- A line that is a part of a representation has the bound that belongs to its degree. -/
theorem HopfAlgebra.CellDatum.HasDegrees.lineDegreeLE {k H L F X : Type u} {ι Y : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
    [AddCommGroup X] [AddCommGroup Y] [Field F] [Algebra k F] [IsCurveField k F] [Finite ι]
    {D : CellDatum k H ι X Y} [D.P.IsReduced] {b : D.P.Base} {φ : H →ₐc[k] L} {C : TwoChartCurve k}
    {ψ : k ⊗[k] C.A →ₐ[k] F} {W : TwoChartTorsor L C k} {μ : X →+ ℤ}
    (h : D.HasDegrees b φ ψ W μ) {n : ℕ} {c : Fin n → Fin n → H} {χ : Fin n → X}
    (hc : FDComod.IsComatrix (k := k) c)
    (hχ : ∀ p q, D.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)
    (hψ : TwoChartCurve.IsFunctionField ψ) {e : Fin n}
    (hc' : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦ φ (c e e)) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) {θ : ℤ} (hθ : μ (χ e) ≤ θ) :
    W.LineDegreeLE (fun _ _ : Fin 1 ↦ φ (c e e)) δ (genus k F) θ := by
  obtain ⟨w, g, deg, hg, htri, hdeg⟩ := h.exists_triangular hc hχ (e := fun _ : Fin 1 ↦ e)
    fun _ _ _ ↦ Subsingleton.elim _ _
  refine TwoChartTorsor.lineDegreeLE_of_triangular hψ hc' hg htri hδ (e := 0)
    (fun p hp ↦ absurd (Subsingleton.elim p 0) hp) ?_
    fun p hp ↦ absurd (Subsingleton.elim p 0) hp
  rwa [hdeg 0, neg_neg]

end
