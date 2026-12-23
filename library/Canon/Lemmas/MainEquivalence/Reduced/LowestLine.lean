import Canon.Lemmas.MainEquivalence.Reduced.ReducedDegrees

/-!
# Bundles with a subbundle of rank one

Let a bundle on a curve be a sum of lines up to unitriangular matrices at the places.  If all lines
but the first subbundle have large degrees, then it has at most the first cohomology of this line.
So the bundle that a representation associates with a bundle for a reductive group has bounded first
cohomology, if one weight is lowest for the Borel subgroup and the degrees of the others are small.

## Main results

* `CurveField.IsTriangular.finrank_H1_le_of_lowest`: the first cohomology.
* `HopfAlgebra.CellDatum.BorelForm.lineDegreeLE_of_lowest`: bundles of representations.
-/

noncomputable section

universe u

open AlgebraicSet Module TensorProduct
open SatakeTheory.CoarseFunctor
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)
open scoped Matrix

namespace CurveField.IsTriangular

variable {k F V : Type*} [Field k] [Field F] [Algebra k F] [AddCommGroup V] [Module k V]
  [Module F V] [IsScalarTower k F V] {L : Place k F → Submodule k V} [IsAlgClosed k]
  [IsCurveField k F] {n : ℕ} {e : V ≃ₗ[F] Fin n → F} {h : Fin n → ℤ}
  {U : Place k F → Matrix (Fin n) (Fin n) F} {D : Fin n → Place k F →₀ ℤ}
  (H : IsTriangular L e h U D) (hL : IsLatticeFamily L)

include H hL

/-- The coordinates of great height of a function may be found in the order of the heights if the
degrees of their lines are large. -/
theorem exists_forall_mem [CharZero k] {a : Place k F → V} (ha : a ∈ adeles L)
    (S : Finset (Fin n)) (hS : ∀ j ∈ S, ∀ p, h j < h p → p ∈ S)
    (hD : ∀ j ∈ S, 2 * (genus k F : ℤ) - 2 < degree (D j)) :
    ∃ w, ∀ x, ∀ j ∈ S, (e (a x - w) ᵥ* U x) j ∈ divisorLattice (D j) x := by
  induction hc : S.card generalizing S with
  | zero => exact ⟨0, fun x j hj ↦ absurd hj (by simp [Finset.card_eq_zero.1 hc])⟩
  | succ m ih =>
    obtain ⟨q, hq, hmin⟩ := S.exists_min_image h (Finset.card_pos.1 (by omega))
    obtain ⟨w, hw⟩ := ih (S.erase q) (fun j hj p hp ↦ Finset.mem_erase.2
      ⟨fun hpq ↦ (hmin j (Finset.mem_of_mem_erase hj)).not_gt (hpq ▸ hp),
        hS j (Finset.mem_of_mem_erase hj) p hp⟩)
      (fun j hj ↦ hD j (Finset.mem_of_mem_erase hj)) (by rw [Finset.card_erase_of_mem hq, hc]; rfl)
    obtain ⟨c, hc'⟩ := Lambda.exists_forall_sub_mem (hD q hq)
      (a := fun x ↦ (e (a x - w) ᵥ* U x) q) <| by
        have h1 := sub_mem ha (diag_mem_adeles hL w)
        exact h1.subset fun x hx h2 ↦ hx ((H.mem_iff x _).1 h2 q)
    refine ⟨w + e.symm (Pi.single q c), fun x j hj ↦ ?_⟩
    have h1 : (e (a x - (w + e.symm (Pi.single q c))) ᵥ* U x) j =
        (e (a x - w) ᵥ* U x) j - c * U x q j := by
      rw [← sub_sub, map_sub, e.apply_symm_apply, Matrix.sub_vecMul, Pi.sub_apply,
        Matrix.single_vecMul]
      rfl
    rw [h1, H.apply_of_le x q j (hmin j hj), Matrix.one_apply]
    split_ifs with hqj
    · subst hqj
      rw [mul_one]
      exact hc' x
    · rw [mul_zero, sub_zero]
      exact hw x j (Finset.mem_erase.2 ⟨Ne.symm hqj, hj⟩)

/-- If all lines but that of least height have large degrees, then the bundle has at most the first
cohomology of this line. -/
theorem finrank_H1_le_of_lowest [CharZero k] {q : Fin n} (hq : ∀ p ≠ q, h q < h p)
    (hD : ∀ j ≠ q, 2 * (genus k F : ℤ) - 2 < degree (D j)) :
    finrank k (H1 L) ≤ finrank k (H1 (divisorLattice (D q))) := by
  have hq' (p) : h q ≤ h p := by
    rcases eq_or_ne p q with rfl | hp
    · rfl
    · exact (hq p hp).le
  have hU (x : Place k F) (c : F) (j : Fin n) :
      (Pi.single q c ᵥ* U x) j = if q = j then c else 0 := by
    rw [Matrix.single_vecMul]
    change c * U x q j = _
    rw [H.apply_of_le x q j (hq' j), Matrix.one_apply]
    split_ifs <;> simp
  let φ : F →ₗ[F] V := e.symm.toLinearMap ∘ₗ LinearMap.single F (fun _ ↦ F) q
  have hφ (x) : φ ∈ Lambda.homLattice (divisorLattice (D q)) L x :=
    Lambda.mem_homLattice.2 fun c hc ↦ (H.mem_iff x _).2 fun j ↦ by
      change (e (e.symm (Pi.single q c)) ᵥ* U x) j ∈ _
      rw [e.apply_symm_apply, hU]
      split_ifs with hj
      · exact hj ▸ hc
      · exact zero_mem _
  have := (isLatticeFamily_divisorLattice (D q)).isFiniteFamily.2
  refine LinearMap.finrank_le_finrank_of_surjective (f := Lambda.mapH1 φ hφ) fun y ↦ ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨w, hw⟩ := H.exists_forall_mem hL ha (Finset.univ.erase q) (fun j _ p hp ↦
    Finset.mem_erase.2 ⟨fun hpq ↦ (hq' j).not_gt (hpq ▸ hp), Finset.mem_univ p⟩)
    fun j hj ↦ hD j (Finset.ne_of_mem_erase hj)
  have h1 := sub_mem ha (diag_mem_adeles hL w)
  let c (x : Place k F) : F := (e (a x - w) ᵥ* U x) q
  have hc : c ∈ adeles (divisorLattice (D q)) :=
    h1.subset fun x hx h2 ↦ hx ((H.mem_iff x _).1 h2 q)
  refine ⟨Submodule.Quotient.mk ⟨c, hc⟩, (Submodule.Quotient.eq _).2 (Submodule.mem_sup.2
    ⟨fun x ↦ φ (c x) - (a x - w), mem_boundedAdeles.2 fun x ↦ (H.mem_iff x _).2 fun j ↦ ?_, _,
      ⟨-w, rfl⟩, funext fun x ↦ ?_⟩)⟩
  · have h2 : (e (φ (c x) - (a x - w)) ᵥ* U x) j =
        (if q = j then c x else 0) - (e (a x - w) ᵥ* U x) j := by
      rw [map_sub, Matrix.sub_vecMul, Pi.sub_apply, ← hU]
      exact congrArg (fun v ↦ (v ᵥ* U x) j - _) (e.apply_symm_apply _)
    rw [h2]
    split_ifs with hj
    · subst hj
      rw [sub_self]
      exact zero_mem _
    · rw [zero_sub]
      exact neg_mem (hw x j (Finset.mem_erase.2 ⟨Ne.symm hj, Finset.mem_univ j⟩))
  · change φ (c x) - (a x - w) + -w = φ (c x) - a x
    abel

end CurveField.IsTriangular

namespace HopfAlgebra.CellDatum.BorelForm

open CurveField ClassicalLanglands.BunG PositiveGradedBialgebra

variable {k H F : Type u} {ι X Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [AddCommGroup Y] [Field F] [Algebra k F] {D : CellDatum k H ι X Y} {b : D.P.Base}
  [IsAlgClosed k] [IsCurveField k F] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ) {T : TwoChartTorsor H C k} {s : T.RationalPoint ψ}
  {β : D.BorelForm F b} (hβ : ∀ x, (s.act (β.point x)).IsRegularAt x) {n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin n → X}
  (hχ : ∀ p q, D.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)

include hψ hβ hc hχ

/-- The bundle of a representation in terms of its weights. -/
theorem exists_isTriangular {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) (m : ℤ) :
    ∃ (e : T.Fibre ψ c ≃ₗ[F] Fin n → F) (U : Place k F → Matrix (Fin n) (Fin n) F)
      (E : Fin n → Place k F →₀ ℤ), IsTriangular
        (twist (T.lattice ψ c) (m • poleDivisor (k := k) (ψ (C.coord k)))) e
        (fun p ↦ D.P.toLinearMap (χ p) r) U E ∧
      ∀ p, CurveField.degree (E p) =
        m * CurveField.degree (poleDivisor (k := k) (ψ (C.coord k))) - β.degree (χ p) := by
  let a (p) := D.P.toLinearMap (χ p) r
  let M : ℤ := ∑ p, |a p|
  have hM (p) : a p ≤ M := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun p ↦ |a p|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p))
  have hu (x : Place k F) (p q) (h : a p ≤ a q) :
      pointHom (β.point x) (c p q) = if p = q then β.torus x (ofAdd (χ q)) else 0 := by
    rw [β.pointHom_point hc hχ, D.pointMatrix_apply_of_le hχ hc hr (β.unipotent_mem x) h,
      Matrix.one_apply]
    split_ifs <;> simp
  obtain ⟨e, U, E, hE, hdeg⟩ := TwoChartTorsor.exists_isTriangular hψ hc hβ
    (deg := fun p ↦ (M - a p).toNat) (fun x p q hpq ↦ by
      by_contra hn
      rw [not_or, not_lt] at hn
      refine hpq ((hu x p q ?_).trans (if_neg hn.1))
      have := hM p
      have := hM q
      omega) m
  refine ⟨e, U, E, ⟨hE.mem_iff, fun x p q hpq ↦ hE.apply_of_le x p q ?_⟩, fun p ↦ ?_⟩
  · have : a p ≤ a q := hpq
    have := hM p
    have := hM q
    omega
  · rw [hdeg]
    simp only [hu _ p p le_rfl, if_true]
    exact (sub_neg_eq_add _ _).symm

variable [CharZero k] {δ : ℕ}
  (hδ : (δ : ℤ) = CurveField.degree (poleDivisor (k := k) (ψ (C.coord k))))

include hδ

/-- The bound for the first cohomology holds if the degrees of all weights are small. -/
theorem lineDegreeLE_of_forall_lt [Finite ι] [D.P.IsReduced] {θ : ℤ}
    (h : ∀ p, 2 * (genus k F : ℤ) - 2 + δ < θ - β.degree (χ p)) :
    T.LineDegreeLE c δ (genus k F) θ := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  obtain ⟨e, U, E, hE, hdeg⟩ := exists_isTriangular hψ hβ hc hχ hr ((θ - 1) / δ)
  have h1 := (poleDivisor_spec (k := k) hψ.transcendental).2.2
  rw [← hδ] at h1
  have h2 := Int.emod_lt_of_pos (θ - 1) h1
  have h3 := Int.mul_ediv_add_emod (θ - 1) δ
  have := hE.subsingleton_H1 ((T.isLatticeFamily_lattice hψ hc).twist _) fun p ↦ by
    rw [hdeg, ← hδ]
    have := h p
    linarith [mul_comm ((θ - 1) / δ) (δ : ℤ)]
  exact (TwoChartTorsor.cohomologyLE_iff hψ hc).2
    (finrank_zero_of_subsingleton.trans_le (Nat.zero_le _))

/-- The bound for the first cohomology holds if the degree of the lowest weight has it and the
degrees of the other weights are small. -/
theorem lineDegreeLE_of_lowest {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {q : Fin n}
    (hq : ∀ p ≠ q, D.P.toLinearMap (χ q) r < D.P.toLinearMap (χ p) r) {θ : ℤ}
    (h : β.degree (χ q) ≤ θ)
    (h' : ∀ p ≠ q, 2 * (genus k F : ℤ) - 2 + δ < θ - β.degree (χ p)) :
    T.LineDegreeLE c δ (genus k F) θ := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨e, U, E, hE, hdeg⟩ := exists_isTriangular hψ hβ hc hχ hr ((θ - 1) / δ)
  have h1 := (poleDivisor_spec (k := k) hψ.transcendental).2.2
  rw [← hδ] at h1
  have h2 := Int.emod_lt_of_pos (θ - 1) h1
  have h3 := Int.emod_nonneg (θ - 1) h1.ne'
  have h4 := Int.mul_ediv_add_emod (θ - 1) δ
  refine (TwoChartTorsor.cohomologyLE_iff hψ hc).2 ((hE.finrank_H1_le_of_lowest
    ((T.isLatticeFamily_lattice hψ hc).twist _) hq fun p hp ↦ ?_).trans
      (finrank_H1_divisorLattice_le ?_))
  · rw [hdeg, ← hδ]
    have := h' p hp
    linarith [mul_comm ((θ - 1) / δ) (δ : ℤ)]
  · rw [hdeg, ← hδ, Int.toNat_of_nonneg h3]
    linarith [mul_comm ((θ - 1) / δ) (δ : ℤ)]

end HopfAlgebra.CellDatum.BorelForm

end
