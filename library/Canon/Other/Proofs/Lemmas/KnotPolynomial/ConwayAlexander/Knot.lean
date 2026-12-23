import Canon.Other.Proofs.KnotPolynomial.Alexander
import Canon.Other.Proofs.Knot.Sphere.KnotGroup
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderTransport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Diagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Wirtinger
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LaurentSpan

/-!
# The Conway polynomial gives the Alexander polynomial

A knot whose group is the Wirtinger group of one of its diagrams has an Alexander polynomial, and
every one of them, at `t = T²`, is `±T^(2k)` times its Conway polynomial in `z = T - T⁻¹`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

open LaurentPolynomial

/-- The substitution `t = T²`. -/
abbrev sqVar : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 2).unit

lemma coeff_sqVar (p : ℤ[T;T⁻¹]) (n : ℤ) : (sqVar p).coeff (2 * n) = p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T m a =>
    rw [eval₂_C_mul_T, unit_T_zpow, ← single_eq_C_mul_T,
      show Int.castRingHom ℤ[T;T⁻¹] a * T (m * 2) = AddMonoidAlgebra.single (m * 2) a by
        rw [single_eq_C_mul_T, eq_intCast, eq_intCast]]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> omega

lemma sqVar_injective : Function.Injective sqVar := fun p q h =>
  LaurentPolynomial.ext fun n => by rw [← coeff_sqVar, h, coeff_sqVar]

lemma sqVar_T (n : ℤ) : sqVar (T n) = T (2 * n) := by
  rw [eval₂_T, unit_T_zpow, mul_comm]

lemma invert_sqVar (p : ℤ[T;T⁻¹]) : invert (sqVar p) = sqVar (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T m a =>
    simp only [map_mul, invert_T, sqVar_T, eq_intCast, map_intCast, mul_neg]

namespace LinkDiagram

/-- The group of a knot diagram has an element of degree one that generates the abelianisation,
at which a symmetric polynomial generates the Fitting ideal of the Alexander module and is, at
`t = T²`, an even power of `T` times the Conway polynomial of the knot. -/
theorem exists_generator_conway {C : NonemptyLinkType → Polynomial ℤ} (hC : IsConwayInvariant C)
    (K : Knot) (hK : K.1.numComponents ≠ 0) {D : LinkDiagram} (hD : D.Represents K.1) :
    ∃ (t : D.WirtingerGroup) (d : ℤ[T;T⁻¹]), D.wirtingerDegree t = Multiplicative.ofAdd 1 ∧
      Subgroup.zpowers (Abelianization.of t) = ⊤ ∧
      fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) = Ideal.span {d} ∧
      Ideal.span {invert d} = Ideal.span {d} ∧
      ∃ k : ℤ, conwayToAlexander (C (.of K.1 hK)) = T (2 * k) * sqVar d := by
  have hknot : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 K.2
  rcases isEmpty_or_nonempty (Fin D.numCrossings × Bool) with he | ⟨⟨v₀⟩⟩
  · have hn : D.numCrossings = 0 := by
      by_contra h
      exact he.false (⟨0, Nat.pos_of_ne_zero h⟩, false)
    have hc : D.numFreeCircles = 1 := by
      have h : SkeinState.numCycles D.visitPerm + D.numFreeCircles = 1 :=
        D.numComponents_eq_numCycles.symm.trans hknot
      rwa [SkeinState.numCycles, Nat.card_of_isEmpty, zero_add] at h
    let k₀ : Fin D.numFreeCircles := ⟨0, hc ▸ one_pos⟩
    have hcyc : ∀ z, z ∈ Subgroup.zpowers (D.circleGen k₀) := fun z => by
      induction z using PresentedGroup.induction_on with
      | H w =>
        induction w using FreeGroup.induction_on with
        | C1 => rw [map_one]; exact one_mem _
        | of i =>
          rcases i with ⟨c, -⟩ | j
          · exact Fin.elim0 (Fin.cast hn c)
          · rw [show j = k₀ from Fin.ext (by omega)]
            exact Subgroup.mem_zpowers _
        | inv_of i ih => rw [map_inv]; exact inv_mem ih
        | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
    refine ⟨D.circleGen k₀, 1, IsWirtingerLabelling.hom_circleGen _ _ _,
      (Subgroup.eq_top_iff' _).2 fun a => ?_,
      (AlexanderModule.fittingIdeal_eq_top_of_cyclic _ hcyc _).trans
        Ideal.span_singleton_one.symm, by simp, 0, ?_⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
      obtain ⟨i, rfl⟩ := hcyc g
      exact ⟨i, (map_zpow Abelianization.of _ i).symm⟩
    · rw [hC.conwayToAlexander_eq_skeinValue hK hD, skeinValue_of_numCrossings_eq_zero _ hn]
      simp [conwayTrivialValue, hc]
  obtain ⟨k, hk⟩ := hC.exists_eq_det_cutMatrix K hK hD v₀
  set d :=
    (SkeinState.cutMatrix (isUnit_T (R := ℤ) 1).unit v₀ D.visitPerm Finset.univ D.upperVisit).det
  refine ⟨D.arcGen (D.visitIn v₀), d, wirtingerDegree_arcGen _ _,
    (Subgroup.eq_top_iff' _).2 fun a => ?_,
    fittingIdeal_alexanderModule_arcGen hknot hD.isPlanar v₀, ?_, k, hk⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
    refine ⟨(D.wirtingerDegree g).toAdd, ?_⟩
    show Abelianization.of _ ^ _ = Abelianization.of g
    rw [← map_zpow, ← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker,
      Abelianization.ker_of]
    refine ker_wirtingerDegree_le hknot (D.visitIn v₀) (MonoidHom.mem_ker.2 ?_)
    rw [map_mul, map_zpow, map_inv, wirtingerDegree_arcGen, ← ofAdd_zsmul, zsmul_one]
    simp
  · have hs := hC.invert_conwayToAlexander K hK
    change conwayToAlexander _ = T (2 * k) * sqVar d at hk
    rw [hk, map_mul, invert_T, invert_sqVar, ← mul_neg, ← sqVar_T, ← sqVar_T, ← map_mul,
      ← map_mul] at hs
    refine Ideal.span_singleton_eq_span_singleton.2 ⟨(isUnit_T (-(2 * k))).unit, ?_⟩
    rw [IsUnit.unit_spec, show -(2 * k) = -k + -k by ring, T_add, mul_left_comm,
      mul_comm _ (T (-k)),
      sqVar_injective hs, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

end LinkDiagram

/-- If the group of a knot at every base point is the Wirtinger group of a diagram of the knot,
the knot has an Alexander polynomial and every one is, at `t = T²`, `± T ^ (2k)` times the Conway
polynomial. -/
theorem IsConwayInvariant.alexander_of_mulEquiv {C : NonemptyLinkType → Polynomial ℤ}
    (hC : IsConwayInvariant C) (K : Knot) (hK : K.1.numComponents ≠ 0) {D : LinkDiagram}
    (hD : D.Represents K.1)
    (hgroup : ∀ x, Nonempty (knotGroup K.1.sphereImage x ≃* D.WirtingerGroup)) :
    (∃ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial K Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial K Δ →
        ∃ (e : ℤˣ) (k : ℤ), conwayToAlexander (C (.of K.1 hK)) =
          (e : ℤ) • (T (2 * k) * sqVar Δ) := by
  obtain ⟨t₀, d, hdeg, hgen, hfit, hsym, k, hk⟩ := LinkDiagram.exists_generator_conway hC K hK hD
  refine ⟨?_, fun Δ hΔ => ?_⟩
  · let x : ↥(K.1.sphereImage)ᶜ :=
      ⟨SphereThree.northPole, Link.northPole_notMem_sphereImage K.1⟩
    obtain ⟨e⟩ := hgroup x
    refine ⟨d, x, e.symm t₀, ?_, isModuleOrder_of_fittingIdeal_eq
      ((AlexanderModule.fittingIdeal_mulEquiv e.symm t₀).trans hfit)⟩
    rw [Subgroup.eq_top_iff']
    intro a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
      (hgen ▸ Subgroup.mem_top (Abelianization.of (e g)) : Abelianization.of (e g) ∈ _)
    refine ⟨i, ?_⟩
    have := congrArg (Abelianization.map e.symm.toMonoidHom) hi
    simp only [map_zpow, Abelianization.map_of, MulEquiv.coe_toMonoidHom,
      e.symm_apply_apply] at this
    exact this
  · obtain ⟨x, t, ht, hord⟩ := hΔ
    obtain ⟨e⟩ := hgroup x
    have ht' : Subgroup.zpowers (Abelianization.of (e t)) = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
        (ht ▸ Subgroup.mem_top (Abelianization.of (e.symm g)) :
          Abelianization.of (e.symm g) ∈ _)
      refine ⟨i, ?_⟩
      have := congrArg (Abelianization.map e.toMonoidHom) hi
      simp only [map_zpow, Abelianization.map_of, MulEquiv.coe_toMonoidHom,
        e.apply_symm_apply] at this
      exact this
    have hd : fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) = Ideal.span {d} :=
      (AlexanderModule.fittingIdeal_mulEquiv e t).symm.trans
        (AlexanderModule.fittingIdeal_eq_of_generator hdeg hfit hsym ht')
    obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.1
      (hord.span_eq (isModuleOrder_of_fittingIdeal_eq hd))
    obtain ⟨r, n, hr, hu⟩ := exists_eq_C_mul_T_of_isUnit w.isUnit
    obtain ⟨ε, rfl⟩ := hr
    refine ⟨ε, k + n, ?_⟩
    rw [hk, ← hw, map_mul, hu, map_mul, sqVar_T, eval₂_C, eq_intCast, mul_add, T_add, zsmul_eq_mul]
    ring

end Canon
