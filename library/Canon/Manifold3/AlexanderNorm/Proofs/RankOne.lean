/-
McMullen's bound for first Betti number one.
-/
import Canon.Lemmas.Alexander.McMullen.UniversalCrossed
import Canon.Lemmas.LaurentPolynomial.SummandBreadth
import Canon.Lemmas.Manifold3.FreeFirstHomology
import Canon.Lemmas.SingularHomology.SumBetti
import Canon.Manifold3.AlexanderNorm.Statements
import Canon.Manifold3.ThurstonNorm.Proofs.AlexanderInequalityRankOne
import Canon.Manifold3.ThurstonNorm.Proofs.Finiteness

/-!
# McMullen's bound for first Betti number one

For first Betti number one a generator `φ` of the integral classes identifies first homology
modulo torsion with `ℤ`, carrying Alexander polynomials to orders of the Alexander module in one
variable and the Alexander norm of `φ` to their breadth.

* `Manifold3.bettiNumber_three_eq_ite`: the third Betti number.
* `Manifold3.exists_equiv_int_deckClass`: the identification.
* `Manifold3.alexanderNorm_le_thurstonNormOfHom_add_proved`: the theorem.
-/

open scoped Manifold ContDiff
open AddMonoidAlgebra

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [SecondCountableTopology M] in
/-- The third Betti number of a compact connected oriented 3-manifold bounded by `k` tori. -/
theorem bettiNumber_three_eq_ite (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) :
    AlgebraicTopology.bettiNumber 3 M = (if k = 0 then 1 else 0) := by
  have hfin := AlgebraicTopology.bettiNumber_lt_aleph0_of_compactSpace (𝓡∂ 3) 3 M
  rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [if_pos rfl, toNat_bettiNumber_three_of_boundary_eq_empty o
      (by rw [← τ.iUnion_range, Set.iUnion_of_empty]), Nat.cast_one]
  · rw [if_neg hk, toNat_bettiNumber_three_of_boundary_nonempty, Nat.cast_zero]
    rw [← τ.iUnion_range]
    exact ⟨τ.torus ⟨0, Nat.pos_of_ne_zero hk⟩ (1, 1),
      Set.mem_iUnion.2 ⟨_, Set.mem_range_self _⟩⟩

/-- If first homology modulo torsion has rank one, a generator of the integral classes is an
isomorphism of it onto `ℤ`, read along `deckClass`. -/
theorem exists_equiv_int_deckClass {X : Type*} [TopologicalSpace X] {x₀ : X}
    [Module.Free ℤ (FreeFirstHomology X x₀)] [Module.Finite ℤ (FreeFirstHomology X x₀)]
    (hn : Module.finrank ℤ (FreeFirstHomology X x₀) = 1)
    {φ : FundamentalGroup X x₀ →* Multiplicative ℤ} (hφ : Subgroup.zpowers φ = ⊤) :
    ∃ e : FreeFirstHomology X x₀ ≃+ ℤ, ∀ g, e (deckClass X x₀ g).toAdd = (φ g).toAdd := by
  obtain ⟨ψ, hψ⟩ := exists_deckClass_lift φ
  let β : FreeFirstHomology X x₀ ≃+ ℤ :=
    ((Module.finBasisOfFinrankEq ℤ _ hn).equivFun.trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ)).toAddEquiv
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
    (hφ ▸ Subgroup.mem_top ((AddMonoidHom.toMultiplicative β.toAddMonoidHom).comp
      (deckClass X x₀)))
  have key : ∀ a, β a = m * ψ a := fun a => by
    obtain ⟨g, hg⟩ := deckClass_surjective (X := X) (x₀ := x₀) (Multiplicative.ofAdd a)
    have h := congrArg Multiplicative.toAdd (DFunLike.congr_fun hm g)
    rw [MonoidHom.zpow_apply, toAdd_zpow, smul_eq_mul, ← hψ g, hg] at h
    simp [hg] at h
    exact h.symm
  refine ⟨AddEquiv.ofBijective ψ ⟨fun a b hab => β.injective (by rw [key, key, hab]),
    fun k => ?_⟩, fun g => hψ g⟩
  obtain ⟨a, ha⟩ := β.surjective 1
  rw [key] at ha
  refine ⟨(k * m) • a, ?_⟩
  rw [map_zsmul, smul_eq_mul, mul_assoc, ha, mul_one]

/-- **McMullen's bound for first Betti number one.**

Route: McMullen's proof.  A dual surface bounds the rank of the first homology of the infinite
cyclic cover (`Manifold3.finrank_le_thurstonNormOfHom_add_two`, and
`Manifold3.finrank_le_thurstonNormOfHom_add_one` when a torus meets it, by half lives, half dies,
`Manifold3.BoundaryTori.exists_class_ne_one_on_torus`); the breadth of an order is at most this
rank (`Alexander.McMullen.finiteDimensional_and_breadth_le_of_isOrder`). -/
theorem alexanderNorm_le_thurstonNormOfHom_add_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ} (hbd : Nonempty (BoundaryTori M k)) (x₀ : M)
    (hb : AlgebraicTopology.bettiNumber 1 M = 1)
    (φ : FundamentalGroup M x₀ →* Multiplicative ℤ) (hφ : Subgroup.zpowers φ = ⊤) :
    (Module.Free ℤ (FreeFirstHomology M x₀) ∧ Module.Finite ℤ (FreeFirstHomology M x₀) ∧
      (Module.finrank ℤ (FreeFirstHomology M x₀) : Cardinal) = AlgebraicTopology.bettiNumber 1 M) ∧
    AlgebraicTopology.bettiNumber 3 M = (if k = 0 then 1 else 0) ∧
    (∃ Δ, IsAlexanderPolynomial x₀ Δ) ∧
    ∀ Δ, ∀ hΔ : IsAlexanderPolynomial x₀ Δ,
      (∀ Δ', IsAlexanderPolynomial x₀ Δ' ↔ Associated Δ Δ') ∧
      (∀ Δ', ∀ hΔ' : IsAlexanderPolynomial x₀ Δ', alexanderNorm hΔ' = alexanderNorm hΔ) ∧
      ∃ m : ℕ, thurstonNormOfHom φ = m ∧
        alexanderNorm hΔ (realClass φ) ≤
          (m : ℝ) + 1 + (AlgebraicTopology.bettiNumber 3 M).toNat := by
  obtain ⟨τ⟩ := hbd
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Group.FG (FundamentalGroup M x₀) :=
    ChartedSpace.fundamentalGroup_fg_of_modelWithCorners (𝓡∂ 3) M x₀
  obtain ⟨_, _⟩ := free_finite_freeFirstHomology (X := M) (x₀ := x₀)
  have hn : Module.finrank ℤ (FreeFirstHomology M x₀) = 1 := by
    have h := bettiNumber_one_eq_finrank (X := M) (x₀ := x₀)
    rw [hb] at h
    exact_mod_cast h.symm
  obtain ⟨e, he⟩ := exists_equiv_int_deckClass hn hφ
  have hsurj : Function.Surjective φ := fun a => by
    obtain ⟨g, hg⟩ := deckClass_surjective (X := M) (x₀ := x₀)
      (Multiplicative.ofAdd (e.symm a.toAdd))
    exact ⟨g, Multiplicative.toAdd.injective (by rw [← he g, hg]; simp)⟩
  have := uniqueFactorizationMonoid_int_of_free (FreeFirstHomology M x₀)
  have : IsDomain (AddMonoidAlgebra ℤ (FreeFirstHomology M x₀)) :=
    (mapDomainRingEquiv ℤ e).toMulEquiv.isDomain (AddMonoidAlgebra ℤ ℤ)
  have : IsGCDMonoid (AddMonoidAlgebra ℤ (FreeFirstHomology M x₀)) :=
    nonempty_normalizedGCDMonoid_iff_isGCDMonoid.1 inferInstance
  refine ⟨⟨‹_›, ‹_›, (bettiNumber_one_eq_finrank (X := M) (x₀ := x₀)).symm⟩,
    bettiNumber_three_eq_ite o τ, Module.exists_isOrder, fun Δ hΔ =>
    ⟨fun Δ' => Module.IsOrderB.iff_associated hΔ,
      fun Δ' hΔ' => supportWidth_congr (Module.IsOrderB.associated hΔ hΔ'), ?_⟩⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (thurstonNormOfHom_ne_top_of_compact o φ)
  refine ⟨m, hm.symm, ?_⟩
  -- the image of `Δ` is an order of the Alexander module of `φ`
  have hΔφ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.Module φ hsurj)
      (mapDomainRingEquiv ℤ e Δ) :=
    (Alexander.isOrder_multiModule_congr (deckClass M x₀) deckClass_surjective φ hsurj
      (MulEquiv.refl _) e (fun g => (he g).symm) Δ).2 hΔ
  have hle := breadth_le_thurstonNormOfHom_add o τ hsurj
    (fun χ => by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hφ ▸ Subgroup.mem_top χ)
      exact ⟨j, hj.symm⟩) hΔφ
  rw [← hm] at hle
  have heval : ∀ a, freeEval (realClass φ) a = -((e a : ℤ) : ℝ) := fun a => by
    obtain ⟨g, hg⟩ := deckClass_surjective (X := M) (x₀ := x₀) (Multiplicative.ofAdd a)
    have h := neg_freeEval_deckClass (realClass φ) g
    rw [hg, AddMonoidHom.neg_apply] at h
    simp only [toAdd_ofAdd] at h
    rw [← neg_neg (freeEval (realClass φ) a), h]
    have h2 := he g
    rw [hg, toAdd_ofAdd] at h2
    simp [realClass, h2]
  unfold alexanderNorm supportWidth
  split_ifs with h0
  · refine Finset.sup'_le _ _ fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have hsupp : ∀ x ∈ Δ.coeff.support, (mapDomainRingEquiv ℤ e Δ).coeff (e x) ≠ 0 :=
      fun x hx => by
        simpa [Finsupp.mapDomain_apply e.injective] using Finsupp.mem_support_iff.1 hx
    obtain ⟨r, s, -, -, -, hall, hbr⟩ := LaurentPolynomial.exists_extremes_breadth
      (f := mapDomainRingEquiv ℤ e Δ) (fun hz => hsupp _ h1 (by simp [hz]))
    rw [hbr] at hle
    replace hle : (((s - r).toNat : ℕ) : ℕ∞) ≤
        (m : ℕ∞) + ((1 + (AlgebraicTopology.bettiNumber 3 M).toNat : ℕ) : ℕ∞) :=
      WithBot.coe_le_coe.1 hle
    have hs : ((s - r).toNat : ℕ) ≤ m + (1 + (AlgebraicTopology.bettiNumber 3 M).toNat) := by
      exact_mod_cast hle
    have h3 := hall _ (hsupp _ h1)
    have h4 := hall _ (hsupp _ h2)
    have h5 : e p.2 - e p.1 ≤ (m : ℤ) + 1 + (AlgebraicTopology.bettiNumber 3 M).toNat := by
      omega
    rw [heval, heval]
    calc -((e p.1 : ℤ) : ℝ) - -((e p.2 : ℤ) : ℝ) = ((e p.2 - e p.1 : ℤ) : ℝ) := by
          push_cast; ring
      _ ≤ _ := by exact_mod_cast h5
  · positivity

end Manifold3
