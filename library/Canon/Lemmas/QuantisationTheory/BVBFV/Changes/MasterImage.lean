/-
Formal images under the master operator are linear.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Linearity
import Canon.Lemmas.QuantisationTheory.BVBFV.NormalisedMaster
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState

/-!
# Formal images under the master operator

The operator is a finite combination of values up to each order, so formal images add, and on
functionals of bounded order they commute with Laurent series in `ħ`.  The image under
`ħ² Δ + Ω` is that under `Ω` plus `ħ²` times the Laplacian.

## Main results

* `QuantisationTheory.BVBFV.isFormalImage_add`
* `QuantisationTheory.BVBFV.isFormalImage_masterOperator_series_smul`
* `QuantisationTheory.BVBFV.isFormalImage_masterOperator_iff_boundary`
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section General

variable {W : GradedSpace.{0}} {T : (List W.Point → StateRing) → List W.Point → StateRing}

/-- The part of an order is additive. -/
theorem orderPart_add (F G : List W.Point → LaurentSeries ℂ) (p : ℤ) :
    orderPart (F + G) p = orderPart F p + orderPart G p :=
  funext fun l => by simp [orderPart, constantCoefficient, hbarMonomial, add_mul]

/-- **Formal images add.** -/
theorem isFormalImage_add (hT : HasCombinations T) {F F' G G' : List W.Point → LaurentSeries ℂ}
    (hF : IsFormalImage T F F') (hG : IsFormalImage T G G') :
    IsFormalImage T (F + G) (F' + G') := by
  intro l e
  have hsum : ∀ p : ℤ, T (orderPart (F + G) p) l = T (orderPart F p) l + T (orderPart G p) l :=
    fun p => by
      have := hT.apply_sum (Finset.univ : Finset Bool) (fun _ => 1)
        (fun b => if b then orderPart F p else orderPart G p) l
      simpa [Fintype.sum_bool, orderPart_add] using this
  simp only [hsum, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Pi.add_apply,
    HahnSeries.coeff_add]
  refine ⟨((hF l e).1.union (hG l e).1).subset fun p hp => ?_, ?_⟩
  · by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hp (by rw [h.1, h.2, add_zero])
  · rw [(hF l e).2, (hG l e).2]
    exact (finsum_add_distrib (hF l e).1 (hG l e).1).symm

/-- **Formal images commute with series in `ħ`**, when at each power of `ħ` only orders bounded
above contribute, from lists on which the orders are bounded below. -/
theorem isFormalImage_series_smul (hT : HasCombinations T) {f f' : List W.Point → LaurentSeries ℂ}
    (hf : IsFormalImage T f f') (κ : LaurentSeries ℂ)
    (hf' : f ∈ formalFunctionals W (LaurentSeries ℂ))
    (hbound : ∀ l, ∃ (S : Set (List W.Point)) (e₀ : ℤ) (N : ℕ),
      (∀ m ∈ S, ∀ a < e₀, (f m).coeff a = 0) ∧
      ∀ F ∈ formalFunctionals W (LaurentSeries ℂ), ∀ (p : ℤ) (i : ℕ) (e : ℤ),
        (PowerSeries.coeff i (T (orderPart F p) l)).coeff e ≠ 0 →
          (∃ m ∈ S, (F m).coeff p ≠ 0) ∧ p ≤ e + N) :
    IsFormalImage T (κ • f) (κ • f') := by
  intro l e
  obtain ⟨S, e₀, N, hlow, hS⟩ := hbound l
  set A := Finset.Icc κ.order (e + N - e₀)
  set κ₁ : LaurentSeries ℂ := ∑ a ∈ A, HahnSeries.single a (κ.coeff a)
  have hκ₂ : ∀ b : ℤ, b ≤ e + N - e₀ → (κ - κ₁).coeff b = 0 := by
    intro b hb
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    by_cases h : κ.order ≤ b
    · rw [Finset.sum_eq_single b (fun x _ hx => HahnSeries.coeff_single_of_ne hx.symm)
        (fun hb' => absurd (Finset.mem_Icc.2 ⟨h, hb⟩) hb'), HahnSeries.coeff_single_same, sub_self]
    · rw [Finset.sum_eq_zero fun x hx => HahnSeries.coeff_single_of_ne
        (fun (h' : b = x) => h (h'.symm ▸ (Finset.mem_Icc.1 hx).1)), sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (not_le.1 h)
  have hzero : ∀ (p : ℤ) (i : ℕ),
      (PowerSeries.coeff i (T (orderPart ((κ - κ₁) • f) p) l)).coeff e = 0 := by
    intro p i
    by_contra hne
    obtain ⟨⟨m, hm, hm'⟩, hp⟩ := hS _ (Submodule.smul_mem _ _ hf') p i e hne
    rw [Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_mul] at hm'
    obtain ⟨x, hx, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
    have h1 : x.1 + x.2 = p := (Finset.mem_antidiagonal.1 hx).2.2
    have h2 : e + N - e₀ < x.1 := not_le.1 fun h => left_ne_zero_of_mul hx' (hκ₂ _ h)
    have h3 : e₀ ≤ x.2 := not_lt.1 fun h => right_ne_zero_of_mul hx' (hlow m hm _ h)
    omega
  have hκ : ∀ (p : ℤ) (i : ℕ), (PowerSeries.coeff i (T (orderPart (κ • f) p) l)).coeff e =
      ∑ a ∈ A, κ.coeff a *
        (PowerSeries.coeff i (T (orderPart f (p - a)) l)).coeff (e - a) := by
    intro p i
    have hsplit : orderPart (κ • f) p = ∑ a ∈ A, constantCoefficient (κ.coeff a) a •
        orderPart f (p - a) + orderPart ((κ - κ₁) • f) p := by
      have h1 : orderPart (κ₁ • f) p =
          ∑ a ∈ A, constantCoefficient (κ.coeff a) a • orderPart f (p - a) := by
        funext m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, orderPart,
          constantCoefficient_mul, add_sub_cancel]
        rw [show κ₁ = ∑ a ∈ A, HahnSeries.single a (κ.coeff a) from rfl, Finset.sum_mul,
          HahnSeries.coeff_sum]
        simp [HahnSeries.coeff_single_mul, constantCoefficient, hbarMonomial, map_sum,
          Finset.sum_mul]
      rw [← h1, ← orderPart_add, ← add_smul, add_sub_cancel]
    have hsum := hT.apply_sum (insert none (A.map Function.Embedding.some))
      (fun o => o.elim 1 fun a => constantCoefficient (κ.coeff a) a)
      (fun o => o.elim (orderPart ((κ - κ₁) • f) p) fun a => orderPart f (p - a)) l
    simp only [Finset.mem_map, Function.Embedding.some_apply, reduceCtorEq, and_false,
      exists_false, not_false_eq_true, Finset.sum_insert, Finset.sum_map, Option.elim, one_smul,
      one_mul] at hsum
    rw [hsplit, add_comm, hsum, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hzero,
      zero_add, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [constantCoefficient, PowerSeries.coeff_C_mul, hbarMonomial,
      ← LaurentPolynomial.single_eq_C_mul_T]
    exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (e - a) fun m _ =>
      ⟨fun h => by omega, fun h => by omega⟩
  have hfin : ∀ a ∈ A, (Function.support fun x : ℤ × ℕ => κ.coeff a *
      (PowerSeries.coeff x.2 (T (orderPart f (x.1 - a)) l)).coeff (e - a)).Finite := fun a _ =>
    ((hf l (e - a)).1.preimage (f := fun x : ℤ × ℕ => (x.1 - a, x.2))
      (fun x _ y _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2)).subset
        fun x hx => right_ne_zero_of_mul hx
  refine ⟨((Finset.finite_toSet A).biUnion hfin).subset fun x hx => ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, hκ] at hx
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact Set.mem_biUnion ha hne
  have hval : ∀ a, e + N - e₀ < a → (f' l).coeff (e - a) = 0 := fun a ha => by
    rw [(hf l (e - a)).2]
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    by_contra hne
    obtain ⟨⟨m, hm, hm'⟩, hp⟩ := hS f hf' x.1 x.2 (e - a) hne
    have := not_lt.1 fun h => hm' (hlow m hm _ h)
    omega
  rw [show ((κ • f') l).coeff e = ∑ a ∈ A, κ.coeff a * (f' l).coeff (e - a) from
    QuantisationTheory.BVBFV.coeff_mul_eq_sum_Icc κ (f' l) e _ _
      (fun a ha => HahnSeries.coeff_eq_zero_of_lt_order ha) hval,
    finsum_congr fun x : ℤ × ℕ => hκ x.1 x.2,
    finsum_sum_comm A (fun (x : ℤ × ℕ) (a : ℤ) => κ.coeff a *
      (PowerSeries.coeff x.2 (T (orderPart f (x.1 - a)) l)).coeff (e - a)) hfin]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(hf l (e - a)).2]
  set g : ℤ × ℕ → ℂ := fun x =>
    (PowerSeries.coeff x.2 (T (orderPart f x.1) l)).coeff (e - a) with hg
  set τ : ℤ × ℕ ≃ ℤ × ℕ := (Equiv.subRight a).prodCongr (Equiv.refl ℕ) with hτ
  show κ.coeff a * ∑ᶠ x, g x = ∑ᶠ x, κ.coeff a * g (τ x)
  rw [← finsum_comp_equiv τ, mul_finsum' (fun x => g (τ x)) (κ.coeff a)
    (((hf l (e - a)).1.preimage τ.injective.injOn).subset fun x hx => hx)]

end General

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n} {V : Interaction n P.M ι}
  (W : ResidualSpace P) (η : P.PairForm n)

/-- On functionals of bounded order formal images under the master operator commute with Laurent
series in `ħ`. -/
theorem isFormalImage_masterOperator_series_smul (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V { W.gaugeData with eta := η })
    {f f' : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hfb : f ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation)
    (hf : IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation)
      f f') (κ : LaurentSeries ℂ) :
    IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation)
      (κ • f) (κ • f') := by
  obtain ⟨⟨hff, -, -⟩, c, hc⟩ := hfb
  refine isFormalImage_series_smul
    (hasCombinations_masterOperator P.boundaryOrientation hn P.isClopen_aPart) hf κ hff fun l => ?_
  obtain ⟨Ws, hfin, hWs⟩ := exists_shapes_masterOperator P.boundaryOrientation hn h3 hwords l
  obtain ⟨B, hB⟩ := (hfin.image fun s : List (Option (Bool × List ι)) =>
    ((s.map fun o => o.elim 1 fun b => b.2.length).sum : ℕ)).bddAbove
  refine ⟨{m | wordShape m ∈ Ws}, min ((c - B) / 2) 0, letterCount l, fun m hm a ha => ?_,
    fun F hF p i e hne => ?_⟩
  · refine hc m a ?_
    have h1 : listWeight m ≤ (((m.map variableWeight).sum : ℕ) : ℤ) := by
      clear hm
      induction m with
      | nil => simp [listWeight]
      | cons x m ih =>
        simp only [listWeight, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
        refine add_le_add ?_ ih
        obtain ⟨r | ⟨b, I, q⟩, α⟩ := x <;> simp [variableWeight]
    have h2 : (m.map variableWeight).sum ≤ B :=
      (sum_variableWeight_eq_of_wordShape rfl).le.trans (hB ⟨_, hm, rfl⟩)
    omega
  · obtain ⟨⟨m, hm, hm'⟩, hK⟩ := hWs F hF p i e hne
    exact ⟨⟨m, hm, hm'⟩, by omega⟩

/-- **The image under `ħ² Δ + Ω`** is the image under `Ω` plus `ħ²` times the Laplacian. -/
theorem isFormalImage_masterOperator_iff_boundary
    (F F' : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) :
    IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation) F F' ↔
      IsFormalImage (boundaryOperator V { W.gaugeData with eta := η } P.boundaryOrientation) F
        (F' - (HahnSeries.single 2 1 : LaurentSeries ℂ) • NormalisedMaster.laplacian W F) := by
  have hval : ∀ l (e : ℤ) (p : ℤ × ℕ),
      (PowerSeries.coeff p.2 (masterOperator V { W.gaugeData with eta := η }
        P.boundaryOrientation (orderPart F p.1) l)).coeff e =
      (if p = (e - 2, 0) then (NormalisedMaster.laplacian W F l).coeff (e - 2) else 0) +
        (PowerSeries.coeff p.2 (boundaryOperator V { W.gaugeData with eta := η }
          P.boundaryOrientation (orderPart F p.1) l)).coeff e := fun l e p => by
    rw [masterOperator, Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    congr 1
    show (PowerSeries.coeff p.2 (constantCoefficient 1 2 *
      residualLaplacian W.gaugeData (orderPart F p.1) l)).coeff e = _
    rw [NormalisedMaster.residualLaplacian_orderPart]
    show (PowerSeries.coeff p.2 (constantCoefficient 1 2 *
      constantCoefficient ((NormalisedMaster.laplacian W F l).coeff p.1) p.1)).coeff e = _
    rw [constantCoefficient_mul, coeff_coeff_constantCoefficient, one_mul]
    refine ite_congr (propext ⟨fun h => Prod.ext (by omega) h.1,
      fun h => ⟨congrArg Prod.snd h, by rw [h]; ring⟩⟩) (fun h => by rw [h]) fun _ => rfl
  have hfin : ∀ l (e : ℤ), (Function.support fun p : ℤ × ℕ =>
      if p = (e - 2, 0) then (NormalisedMaster.laplacian W F l).coeff (e - 2) else 0).Finite :=
    fun l e => (Set.finite_singleton (e - 2, 0)).subset fun p hp => by
      by_contra h
      exact hp (if_neg h)
  have hlap : ∀ l (e : ℤ), ((F' - (HahnSeries.single 2 1 : LaurentSeries ℂ) •
      NormalisedMaster.laplacian W F) l).coeff e =
      (F' l).coeff e - (NormalisedMaster.laplacian W F l).coeff (e - 2) := fun l e => by
    simp [HahnSeries.coeff_single_mul]
  refine forall_congr' fun l => forall_congr' fun e => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hb : {p : ℤ × ℕ | (PowerSeries.coeff p.2
        (boundaryOperator V { W.gaugeData with eta := η } P.boundaryOrientation (orderPart F p.1)
          l)).coeff e ≠ 0}.Finite := (h1.union (hfin l e)).subset fun p hp => by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_support, not_or, not_not] at h
      have hp' := hval l e p
      rw [h.2, zero_add] at hp'
      exact hp (hp'.symm.trans h.1)
    refine ⟨hb, ?_⟩
    rw [hlap, h2, finsum_congr (hval l e), finsum_add_distrib (hfin l e) hb,
      finsum_eq_single _ ((e - 2 : ℤ), (0 : ℕ)) fun p hp => if_neg hp, if_pos rfl,
      add_sub_cancel_left]
  · refine ⟨((hfin l e).union h1).subset fun p hp => ?_, ?_⟩
    · by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_support, not_or, not_not] at h
      exact hp (by rw [hval, h.1, h.2, add_zero])
    · rw [hlap] at h2
      rw [finsum_congr (hval l e), finsum_add_distrib (hfin l e) h1,
        finsum_eq_single _ ((e - 2 : ℤ), (0 : ℕ)) fun p hp => if_neg hp, if_pos rfl, ← h2,
        add_sub_cancel]

end QuantisationTheory.BVBFV
