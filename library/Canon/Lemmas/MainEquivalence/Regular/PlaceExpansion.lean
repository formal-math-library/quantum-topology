import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.Lemmas.MainEquivalence.Regular.WeakApproximation

/-!
# Expansions at the places of a curve

The field of functions of a curve over an algebraically closed field embeds in the field of Laurent
series at each place, such that orders are preserved.

## Main results

* `CurveField.exists_laurentExpansion`: the expansion at a place.
* `CurveField.apply_mem_ring`: integral functions are regular.
* `CurveField.finite_setOf_exists_notMem`: functions that generate an algebra of finite type have
  finitely many poles together.
-/

noncomputable section

open AlgebraicSet LaurentSeries IsLocalRing Polynomial

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The maximal ideal of a place consists of the functions with a zero. -/
theorem mem_maximalIdeal_iff (x : Place k K) {f : x.ring} (hf : f ≠ 0) :
    f ∈ maximalIdeal x.ring ↔ 0 < ord x f := by
  have hf0 : (f : K) ≠ 0 := fun h ↦ hf (Subtype.ext h)
  have h0 := (mem_ring_iff x hf0).1 f.2
  rw [mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not]
  constructor
  · rintro ⟨u, rfl⟩
    have h := (mem_ring_iff x (inv_ne_zero hf0)).1 (by
      rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val u.mul_inv)]
      exact (u⁻¹ : x.ringˣ).1.2)
    rw [ord_inv] at h
    omega
  · intro h
    have hinv : (f : K)⁻¹ ∈ x.ring := (mem_ring_iff x (inv_ne_zero hf0)).2 (by
      rw [ord_inv]
      omega)
    exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hf0))

/-- The functions regular at a place are those whose expansions have no polar part. -/
theorem mem_ring_iff_of_order {x : Place k K} {e : K →ₐ[k] LaurentSeries k}
    (he : ∀ f ≠ 0, (e f).order = ord x f) {f : K} : f ∈ x.ring ↔ e f ∈ degreeGE (k := k) 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [zero_mem]
  rw [mem_ring_iff x hf, ← he f hf]
  refine ⟨fun h m hm => HahnSeries.coeff_eq_zero_of_lt_order (hm.trans_le h), fun h => ?_⟩
  exact le_of_not_gt fun h' => (map_ne_zero e).2 hf (HahnSeries.coeff_order_eq_zero.1 (h _ h'))

/-- The values of functions that are integral over a coordinate are regular where it is. -/
theorem apply_mem_ring {k F B : Type*} [Field k] [Field F] [Algebra k F]
    [CommRing B] [Algebra k B] {t : B} (ht : (aeval t : k[X] →ₐ[k] B).toRingHom.Finite)
    (φ : B →ₐ[k] F) {x : Place k F} (h : φ t ∈ x.ring) (b : B) : φ b ∈ x.ring := by
  obtain ⟨p, hp, hb⟩ := ht.to_isIntegral b
  let y : x.ring := ⟨φ t, h⟩
  have hφ : φ.toRingHom.comp (aeval t : k[X] →ₐ[k] B).toRingHom =
      (algebraMap x.ring F).comp (aeval y : k[X] →ₐ[k] x.ring).toRingHom :=
    congrArg AlgHom.toRingHom (Polynomial.algHom_ext (by simp [y]) :
      φ.comp (aeval t) = (IsScalarTower.toAlgHom k x.ring F).comp (aeval y))
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (⟨p.map (aeval y : k[X] →ₐ[k] x.ring).toRingHom, hp.map _, by
      rw [eval₂_map, ← hφ]
      exact (hom_eval₂ p _ φ.toRingHom b).symm.trans ((congrArg φ hb).trans (map_zero φ))⟩ :
        IsIntegral x.ring (φ b))
  exact hc ▸ c.2

variable [IsAlgClosed k] [IsCurveField k K]

/-- The values of the functions regular at a place. -/
theorem exists_evaluation (x : Place k K) :
    ∃ ε : x.ring →ₐ[k] k, RingHom.ker ε = maximalIdeal x.ring := by
  have h : Function.Bijective (algebraMap k (x.ring ⧸ maximalIdeal x.ring)) := by
    refine ⟨(algebraMap k _).injective, fun y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_maximalIdeal x a
    exact ⟨c, ((Ideal.Quotient.eq).2 hc).symm⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId k (x.ring ⧸ maximalIdeal x.ring)) h
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k _), Ideal.ext fun a ↦ ?_⟩
  rw [RingHom.mem_ker]
  exact (map_eq_zero_iff e.symm e.symm.injective).trans Ideal.Quotient.eq_zero_iff_mem

/-- **Expansions**: the functions are Laurent series at every place, of the same order. -/
theorem exists_laurentExpansion (x : Place k K) :
    ∃ e : K →ₐ[k] LaurentSeries k, ∀ f ≠ 0, (e f).order = ord x f := by
  obtain ⟨ε, hε⟩ := exists_evaluation x
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have hπx : π ∈ x.ring := (mem_ring_iff x hπ0).2 (by omega)
  let π' : x.ring := ⟨π, hπx⟩
  have hπ0' : π' ≠ 0 := fun h ↦ hπ0 (congrArg Subtype.val h)
  have hεπ : RingHom.ker ε = Ideal.span {π'} := by
    rw [hε]
    refine le_antisymm (fun f hf ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).2
      ((mem_maximalIdeal_iff x hπ0').2 (by simp [π', hπ])))
    rcases eq_or_ne f 0 with rfl | hf0
    · exact zero_mem _
    have h := (mem_maximalIdeal_iff x hf0).1 hf
    have hf0' : (f : K) ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
    have hq : f / π ∈ x.ring := (mem_ring_iff x (div_ne_zero hf0' hπ0)).2 (by
      rw [div_eq_mul_inv, ord_mul x hf0' (inv_ne_zero hπ0), ord_inv]
      omega)
    exact Ideal.mem_span_singleton'.2 ⟨⟨_, hq⟩, Subtype.ext (div_mul_cancel₀ _ hπ0)⟩
  have hπn := mem_nonZeroDivisors_of_ne_zero hπ0'
  let p := (ofPowerSeriesAlgHom k k).comp (ε.expansionAt π' hεπ hπn)
  have hp : p π' = HahnSeries.single 1 1 := by
    have h0 : ε π' = 0 := (hεπ ▸ Ideal.mem_span_singleton_self π' : π' ∈ RingHom.ker ε)
    have h : ε.expansionAt π' hεπ hπn π' = PowerSeries.X := by
      refine (AlgHom.expansionSeries_eq ε π' hεπ π').trans ?_
      rw [AlgHom.eq_divAt ε π' hεπ hπn (g := 1) (by simp [h0]), h0,
        show AlgHom.expansionSeries ε π' hεπ 1 = 1 from map_one (ε.expansionAt π' hεπ hπn)]
      simp
    rw [AlgHom.comp_apply, h]
    exact HahnSeries.ofPowerSeries_X
  have hinj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun f hf ↦ by
    by_contra hf0
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf0
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer π').2 (hε.symm.trans hεπ))
    rw [map_mul, map_pow, hp] at hf
    exact mul_ne_zero (u.isUnit.map p).ne_zero (pow_ne_zero n (by simp)) hf
  let e : K →ₐ[k] LaurentSeries k := IsFractionRing.liftAlgHom hinj
  have he (f : x.ring) : e f = p f := IsFractionRing.lift_algebraMap hinj f
  refine ⟨e, fun f hf ↦ ?_⟩
  have h0 (g : K) (hg : g ≠ 0) (h : ord x g = 0) : 0 ≤ (e g).order := by
    have hgx := (mem_ring_iff x hg).2 h.ge
    refine le_of_not_gt fun h' ↦ (map_ne_zero e).2 hg (HahnSeries.coeff_order_eq_zero.1 ?_)
    exact mem_degreeGE_zero_iff.2 ⟨_, (he ⟨g, hgx⟩).symm⟩ _ h'
  have hu0 := mul_ne_zero hf (zpow_ne_zero (-ord x f) hπ0)
  have hu := ord_mul_zpow_neg x hf hπ0 hπ
  have h1 := h0 _ hu0 hu
  have h2 := h0 _ (inv_ne_zero hu0) (by rw [ord_inv, hu, neg_zero])
  have h3 := HahnSeries.order_mul ((map_ne_zero e).2 hu0) ((map_ne_zero e).2 (inv_ne_zero hu0))
  rw [← map_mul, mul_inv_cancel₀ hu0, map_one, HahnSeries.order_one] at h3
  have hπe : e (π ^ (-ord x f)) = HahnSeries.single (-ord x f) 1 := by
    rw [map_zpow₀, he π', hp, ← coe_unitT_zpow (-ord x f), Units.val_zpow_eq_zpow_val]
    rfl
  have h4 := HahnSeries.order_mul ((map_ne_zero e).2 hf)
    ((map_ne_zero e).2 (zpow_ne_zero (-ord x f) hπ0))
  rw [← map_mul, hπe, HahnSeries.order_single one_ne_zero] at h4
  omega

/-- The values of an algebra of finite type are regular at almost all places. -/
theorem finite_setOf_exists_notMem {k F B : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    [IsCurveField k F] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (φ : B →ₐ[k] F) :
    {x : Place k F | ∃ b, φ b ∉ x.ring}.Finite := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := B)
  refine (s.finite_toSet.biUnion fun b _ ↦ finite_setOf_notMem (k := k) (φ b)).subset
    fun x ⟨b, hb⟩ ↦ ?_
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
  have hb' : b ∈ Algebra.adjoin k (s : Set B) := hs ▸ Algebra.mem_top
  refine hb ?_
  clear hb
  induction hb' using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap c => exact φ.commutes c ▸ x.algebraMap_mem c
  | add a c _ _ ha hc => exact map_add φ a c ▸ add_mem ha hc
  | mul a c _ _ ha hc => exact map_mul φ a c ▸ mul_mem ha hc

end CurveField
