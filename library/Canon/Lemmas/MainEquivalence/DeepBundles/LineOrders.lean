import Canon.Lemmas.MainEquivalence.DeepBundles.LineCohomology

/-!
# The degree of a line in terms of a rational point

A rational point of a torsor of a split torus on a curve has translates that are regular at the
places. The orders of a character at these translates add up to minus the degree of the line that
the character associates with the torsor.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.degree_eq_of_lattice`: the degree of a line does not
  depend on the field of functions.
* `MainEquivalence.finsum_ord_eq_of_hasFibreDegree`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet CurveField HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation
open Multiplicative (ofAdd)
open scoped Matrix

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H F F' : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field F]
  [Algebra k F] [IsCurveField k F] [Field F'] [Algebra k F'] [IsCurveField k F']
  {C : TwoChartCurve k} {T : TwoChartTorsor H C k} {n : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c) {ψ : k ⊗[k] C.A →ₐ[k] F} {ψ' : k ⊗[k] C.A →ₐ[k] F'}
  (hψ : TwoChartCurve.IsFunctionField ψ)

include hc hψ

/-- The first cohomology of a line of negative degree. -/
theorem finrank_coker_cechBase_eq {D : Place k F →₀ ℤ} {Φ : F ≃ₗ[F] T.Fibre ψ c}
    (hΦ : ∀ x a, Φ a ∈ T.lattice ψ c x ↔ a ∈ divisorLattice D x) {m : ℤ}
    (hm : degree D + m * degree (poleDivisor (k := k) (ψ (C.coord k))) < 0) :
    (Module.finrank k (T.P.rows c ⧸ LinearMap.range (T.cechBase c m)) : ℤ) =
      genus k F - 1 - degree D - m * degree (poleDivisor (k := k) (ψ (C.coord k))) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  let P := poleDivisor (k := k) (ψ (C.coord k))
  obtain ⟨ε⟩ := T.nonempty_coker_cechBase_equiv_H1 hψ hc m
  have h1 : degree (D + m • P) = degree D + m * degree P := by
    rw [Lambda.degree_add, degree_zsmul]
  have h2 := chi_divisorLattice (D + m • P)
  rw [chi, H0_divisorLattice_eq_bot (h1.trans_lt hm), finrank_bot, h1] at h2
  rw [ε.finrank_eq, finrank_H1_twist hΦ]
  push_cast at h2
  linarith

/-- **The degree of a line** does not depend on the field of functions. -/
theorem degree_eq_of_lattice (hψ' : TwoChartCurve.IsFunctionField ψ') {D : Place k F →₀ ℤ}
    {Φ : F ≃ₗ[F] T.Fibre ψ c} (hΦ : ∀ x a, Φ a ∈ T.lattice ψ c x ↔ a ∈ divisorLattice D x)
    {D' : Place k F' →₀ ℤ} {Φ' : F' ≃ₗ[F'] T.Fibre ψ' c}
    (hΦ' : ∀ x a, Φ' a ∈ T.lattice ψ' c x ↔ a ∈ divisorLattice D' x) : degree D = degree D' := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have hg : genus k F = genus k F' :=
    (hψ.genus_eq (FractionRing C.A)).trans (hψ'.genus_eq (FractionRing C.A)).symm
  have hδ := (hψ.degree_poleDivisor 1).trans (hψ'.degree_poleDivisor 1).symm
  rw [one_smul, one_smul, hg, sub_left_inj, add_left_inj] at hδ
  have hδ' := (poleDivisor_spec (k := k) hψ.transcendental).2.2
  obtain ⟨m, h, h'⟩ : ∃ m : ℤ, degree D + m * degree (poleDivisor (k := k) (ψ (C.coord k))) < 0 ∧
      degree D' + m * degree (poleDivisor (k := k) (ψ (C.coord k))) < 0 := by
    refine ⟨-(|degree D| + |degree D'| + 1), ?_, ?_⟩ <;>
      nlinarith [abs_nonneg (degree D), abs_nonneg (degree D'), le_abs_self (degree D),
        le_abs_self (degree D')]
  have h1 := finrank_coker_cechBase_eq hc hψ hΦ h
  rw [finrank_coker_cechBase_eq hc hψ' hΦ' (hδ ▸ h'), ← hδ, hg] at h1
  linarith

end ClassicalLanglands.BunG.TwoChartTorsor

namespace MainEquivalence

variable {k Λ F : Type u} [Field k] [IsAlgClosed k] [AddCommGroup Λ] [Field F] [Algebra k F]
  [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ)

include hψ in
/-- **The degree of a line in terms of a rational point.** -/
theorem finsum_ord_eq_of_hasFibreDegree [Algebra.FinitePresentation k (AddMonoidAlgebra k Λ)]
    {V : BunPoint X ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (.of k)))}
    {W : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k} {f : V.algebra →ₐ[k] k}
    (w : TwoChartTorsor.Hom f (restriction C V).family W) {χ : Λ} {e : ℤ}
    (he : HasFibreDegree (V.torsor.associatedBundle (FDComod.character k χ)) e)
    {s : W.RationalPoint ψ} {t : Place k F → Multiplicative Λ →* F} (ht : {x | t x ≠ 1}.Finite)
    (hs : ∀ x, (s.act (torusPoint (AlgHom.id k _) (t x))).IsRegularAt x) :
    ∑ᶠ x, ord x (t x (ofAdd χ)) = -e := by
  let c (_ _ : Fin 1) : AddMonoidAlgebra k Λ := .single (-χ) 1
  have hc : FDComod.IsComatrix (k := k) c :=
    ⟨fun i j ↦ by simp [c], fun i j ↦ by simp [c, Subsingleton.elim i j]⟩
  obtain ⟨F', _, _, _, ψ', D', Φ', hψ', rfl, hΦ'⟩ :=
    exists_divisorLattice_equiv (restriction C V) w χ he (c := c) fun _ _ ↦ rfl
  obtain ⟨v, hv⟩ := s.exists_fibre_equiv hψ hc
  have hfin : (Function.support fun x ↦ -ord x (t x (ofAdd χ))).Finite := by
    refine ht.subset fun x hx h ↦ hx ?_
    simp [h, ord_one]
  let Φ : F ≃ₗ[F] W.Fibre ψ c := (LinearEquiv.funUnique (Fin 1) F F).symm ≪≫ₗ v.symm
  have hΦ (x a) : Φ a ∈ W.lattice ψ c x ↔ a ∈ divisorLattice (.ofSupportFinite _ hfin) x := by
    have h : t x (ofAdd χ) * t x (ofAdd (-χ)) = 1 := by
      rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
    have h1 := ord_mul x (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h)
    rw [h, ord_one] at h1
    have h2 : (v (Φ a) ᵥ* CellDatum.pointMatrix c (torusPoint (AlgHom.id k _) (t x))) 0 =
        a * t x (ofAdd (-χ)) := by
      have h3 : v (Φ a) = fun _ ↦ a := v.apply_symm_apply _
      rw [h3, Matrix.vecMul, dotProduct, Fin.sum_univ_one]
      simp [CellDatum.pointMatrix, c, torusPoint]
    rw [hv x _ (hs x), Fin.forall_fin_one, h2, ← mem_regular, ← ordGE_zero,
      mul_mem_ordGE_iff (right_ne_zero_of_mul_eq_one h)]
    exact (congrArg (a ∈ ordGE x ·) (by
      change _ = -(-ord x (t x (ofAdd χ)))
      omega)).to_iff
  rw [← degree_eq_of_lattice hc hψ hψ' hΦ hΦ', degree_eq_finsum, ← finsum_neg_distrib]
  exact finsum_congr fun x ↦ (neg_neg _).symm

end MainEquivalence
