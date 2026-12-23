/-
Elements of a Lie algebra with two dimensions of brackets.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.TangentBound

/-!
# Elements with few brackets

Let `L` be a Lie algebra with a non-degenerate Killing form. An element that is not zero has at
least two dimensions of brackets. If there are only two and the element is not isotropic, then it
lies in an ideal of dimension three.

## Main results

* `StatementNotions.SurfaceRelations.finrank_range_add_two_le_or`: a better bound for tangent vectors.
* `StatementNotions.SurfaceRelations.exists_lieIdeal_finrank_eq_three`: the ideal.
-/

open Module LieAlgebra

noncomputable section

namespace StatementNotions.SurfaceRelations

variable {E L : Type*} [Field E] [LieRing L] [LieAlgebra E L] {z : L}

private theorem killingForm_lie (x y : L) :
    killingForm E L ⁅z, x⁆ y = -killingForm E L x ⁅z, y⁆ :=
  LieModule.traceForm_apply_lie_apply' E L L z x y

variable [CharZero E]

private theorem killingForm_lie_self (x : L) : killingForm E L x ⁅z, x⁆ = 0 := by
  have h : killingForm E L x ⁅z, x⁆ = killingForm E L ⁅z, x⁆ x := LieModule.traceForm_comm E L L _ _
  exact self_eq_neg.1 (h.trans (killingForm_lie x x))

variable [FiniteDimensional E L] [LieAlgebra.IsKilling E L]

/-- If the adjoint operator of `z` has rank two and is not nilpotent, its range is spanned by an
element that is not isotropic and its bracket with `z`. -/
private theorem exists_span_brackets (h : finrank E (LinearMap.range (ad E L z)) = 2)
    (hz : ¬IsNilpotent (ad E L z)) : ∃ x, killingForm E L ⁅z, ⁅z, x⁆⁆ ⁅z, ⁅z, x⁆⁆ ≠ 0 ∧
      ∀ y, ∃ a b : E, a • ⁅z, ⁅z, x⁆⁆ + b • ⁅z, ⁅z, ⁅z, x⁆⁆⁆ = ⁅z, y⁆ := by
  have hB := LieAlgebra.IsKilling.killingForm_nondegenerate E L
  have hsym (x y : L) : killingForm E L x y = killingForm E L y x :=
    LieModule.traceForm_comm E L L x y
  obtain ⟨x, hx⟩ : ∃ x, killingForm E L ⁅z, ⁅z, x⁆⁆ ⁅z, ⁅z, x⁆⁆ ≠ 0 := by
    by_contra! h0
    have h1 (x y : L) : killingForm E L ⁅z, ⁅z, x⁆⁆ ⁅z, ⁅z, y⁆⁆ = 0 := by
      have h2 := h0 (x + y)
      simp only [lie_add, map_add, LinearMap.add_apply, h0, hsym ⁅z, ⁅z, y⁆⁆ ⁅z, ⁅z, x⁆⁆, zero_add,
        add_zero] at h2
      exact self_eq_neg.1 (eq_neg_of_add_eq_zero_left h2)
    refine hz ⟨4, LinearMap.ext fun y => hB.1 _ fun x => ?_⟩
    have h3 := h1 x y
    rw [killingForm_lie, killingForm_lie, neg_neg] at h3
    rw [hsym]
    exact h3
  refine ⟨x, hx, fun y => ?_⟩
  set f : L := ⁅z, ⁅z, x⁆⁆
  have hg : ⁅z, f⁆ ≠ 0 := fun h1 => hx (by
    rw [killingForm_lie, h1, map_zero, neg_zero])
  have h1 : LinearIndependent E ![f, ⁅z, f⁆] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h2 := congrArg (killingForm E L f) hab
    rw [map_add, map_smul, map_smul, killingForm_lie_self, smul_zero, add_zero, map_zero,
      smul_eq_zero] at h2
    obtain rfl := h2.resolve_right hx
    rw [zero_smul, zero_add, smul_eq_zero] at hab
    exact ⟨rfl, hab.resolve_right hg⟩
  have h2 : Submodule.span E {f, ⁅z, f⁆} = LinearMap.range (ad E L z) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ (rfl | rfl)
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    · have h3 := finrank_span_eq_card h1
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union] at h3
      rw [h, h3, Fintype.card_fin]
  exact Submodule.mem_span_pair.1 (h2 ▸ ⟨y, rfl⟩ : ⁅z, y⁆ ∈ Submodule.span E {f, ⁅z, f⁆})

/-- An element that is not zero does not have just one dimension of brackets. -/
theorem two_le_finrank_range_ad (hz : z ≠ 0) :
    2 ≤ finrank E (LinearMap.range (ad E L z)) := by
  have hB := LieAlgebra.IsKilling.killingForm_nondegenerate E L
  by_contra! h
  obtain ⟨⟨_, x, rfl⟩, hx⟩ := (finrank_le_one_iff (K := E)).1 (Nat.le_of_lt_succ h)
  replace hx (y : L) : ∃ a : E, a • ⁅z, x⁆ = ⁅z, y⁆ :=
    (hx ⟨_, y, rfl⟩).imp fun _ ha => congrArg Subtype.val ha
  have h1 : ⁅z, x⁆ = 0 := hB.1 _ fun y => by
    obtain ⟨a, ha⟩ := hx y
    rw [killingForm_lie, ← ha, map_smul, killingForm_lie_self, smul_zero, neg_zero]
  have h2 : z ∈ LieAlgebra.center E L := fun y => by
    obtain ⟨a, ha⟩ := hx y
    rw [← lie_skew, ← ha, h1, smul_zero, neg_zero]
  exact hz (by simpa using h2)

/-- An element with two dimensions of brackets is nilpotent or not isotropic. -/
private theorem killingForm_self_ne_zero (h : finrank E (LinearMap.range (ad E L z)) = 2)
    (hz : ¬IsNilpotent (ad E L z)) : killingForm E L z z ≠ 0 := by
  obtain ⟨x, hx, hR⟩ := exists_span_brackets h hz
  obtain ⟨a, b, hab⟩ := hR x
  have h1 := congrArg (killingForm E L ⁅z, ⁅z, x⁆⁆) hab
  rw [map_add, map_smul, map_smul, killingForm_lie_self, smul_zero, add_zero,
    (LieModule.traceForm_comm E L L _ _).trans (killingForm_lie_self ⁅z, x⁆), smul_eq_zero] at h1
  rw [h1.resolve_right hx, zero_smul, zero_add] at hab
  have h2 (y : L) : b • ⁅z, ⁅z, ⁅z, y⁆⁆⁆ = ⁅z, y⁆ := by
    obtain ⟨c, d, hcd⟩ := hR y
    have h3 := congrArg (fun w => c • ⁅z, w⁆ + d • ⁅z, ⁅z, w⁆⁆) hab
    simp only [lie_smul, smul_comm _ b] at h3
    rw [← hcd]
    simpa only [lie_add, lie_smul, smul_add] using h3
  -- a multiple of the square of the adjoint operator is a projection that is not zero
  have h3 : IsIdempotentElem (b • (ad E L z ∘ₗ ad E L z)) := LinearMap.ext fun y => by
    change b • ⁅z, ⁅z, b • ⁅z, ⁅z, y⁆⁆⁆⁆ = b • ⁅z, ⁅z, y⁆⁆
    rw [lie_smul, lie_smul, h2]
  intro h4
  have h5 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero h3 (by
    rw [map_smul, ← killingForm_apply_apply, h4, smul_zero])
  have h6 : b • ⁅z, ⁅z, x⁆⁆ = 0 := LinearMap.congr_fun h5 x
  have h7 : ⁅z, ⁅z, x⁆⁆ = 0 := by rw [← h2, ← lie_smul, ← lie_smul, h6, lie_zero, lie_zero]
  exact hx (by rw [h7, map_zero])

/-- The bound `finrank_range_lt_two_mul` with one dimension less, unless the element has two
dimensions of brackets and is not isotropic. -/
theorem finrank_range_add_two_le_or {R Θ : Type*} [CommRing R] [Algebra R E] [AddCommGroup Θ]
    [Module E Θ] (δ : Θ →ₗ[E] Derivation R E E) (n : Θ → L →+ L)
    (hn : ∀ t e l, n t (e • l) = δ t e • l + e • n t l)
    (hlie : ∀ t l m, n t ⁅l, m⁆ = ⁅n t l, m⁆ + ⁅l, n t m⁆) (hz : z ≠ 0) (v : Θ →ₗ[E] L)
    (hv : ∀ t, v t = n t z) :
    finrank E (LinearMap.range v) + 2 ≤ 2 * finrank E (LinearMap.range (ad E L z)) ∨
      finrank E (LinearMap.range (ad E L z)) = 2 ∧ killingForm E L z z ≠ 0 := by
  have h := two_le_finrank_range_ad (E := E) hz
  by_cases hN : IsNilpotent (ad E L z)
  · have h1 := finrank_range_le_add_card δ n hn hlie v hv ∅ fun i _ t => by
      rw [hN.charpoly_eq_X_pow_finrank, Polynomial.coeff_X_pow]
      split_ifs
      exacts [Derivation.map_one_eq_zero _, map_zero _]
    rw [Finset.card_empty] at h1
    exact .inl (by lia)
  · have h1 := finrank_range_le_add_half δ n hn hlie v hv
    rcases h.lt_or_eq with h2 | h2
    exacts [.inl (by lia), .inr ⟨h2.symm, killingForm_self_ne_zero h2.symm hN⟩]

/-- An element with two dimensions of brackets that is not isotropic lies in an ideal of dimension
three. -/
theorem exists_lieIdeal_finrank_eq_three (h : finrank E (LinearMap.range (ad E L z)) = 2)
    (hz : killingForm E L z z ≠ 0) : ∃ S : LieIdeal E L, z ∈ S ∧ finrank E S = 3 := by
  have hB := LieAlgebra.IsKilling.killingForm_nondegenerate E L
  have hsym (x y : L) : killingForm E L x y = killingForm E L y x :=
    LieModule.traceForm_comm E L L x y
  obtain ⟨x, hx, hR⟩ := exists_span_brackets h fun h0 => hz
    ((killingForm_apply_apply E L z z).trans (LinearMap.isNilpotent_trace_of_isNilpotent
      ((Commute.refl (ad E L z)).isNilpotent_mul_right h0)).eq_zero)
  set f : L := ⁅z, ⁅z, x⁆⁆
  set g : L := ⁅z, f⁆
  have hfg : killingForm E L f g = 0 := killingForm_lie_self f
  have hg : g ≠ 0 := fun h1 => hx (by
    rw [killingForm_lie]
    exact neg_eq_zero.2 ((congrArg _ h1).trans (map_zero _)))
  -- elements that commute with `z` act on them as its multiples
  have hC (c : L) (hc : ⁅z, c⁆ = 0) : ∃ b : E, ⁅c, f⁆ = b • g := by
    obtain ⟨a, b, hab⟩ := hR ⁅c, ⁅z, x⁆⁆
    have h1 : ⁅z, ⁅c, ⁅z, x⁆⁆⁆ = ⁅c, f⁆ := by
      rw [leibniz_lie, hc, zero_lie, zero_add]
    have h2 : killingForm E L f ⁅c, f⁆ = 0 := by
      have h3 := LieModule.traceForm_apply_lie_apply' E L L c f f
      change killingForm E L _ _ = -killingForm E L _ _ at h3
      rw [hsym] at h3
      exact self_eq_neg.1 h3
    rw [h1] at hab
    rw [← hab, map_add, map_smul, map_smul, hfg, smul_zero, add_zero, smul_eq_zero] at h2
    refine ⟨b, ?_⟩
    rw [← hab, h2.resolve_right hx, zero_smul, zero_add]
  have hCR {c : L} (hc : ⁅z, c⁆ = 0 ∧ ⁅c, f⁆ = 0) (y : L) : ⁅⁅z, y⁆, c⁆ = 0 := by
    obtain ⟨a, b, hab⟩ := hR y
    have h1 : ⁅f, c⁆ = 0 := by rw [← lie_skew, hc.2, neg_zero]
    rw [← hab, add_lie, smul_lie, smul_lie, h1, lie_lie, h1, hc.1]
    simp
  -- they are an ideal
  let C : LieIdeal E L :=
    { carrier := {c | ⁅z, c⁆ = 0 ∧ ⁅c, f⁆ = 0}
      add_mem' := fun ha hb => ⟨by rw [lie_add, ha.1, hb.1, add_zero],
        by rw [add_lie, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨lie_zero _, zero_lie _⟩
      smul_mem' := fun a c hc => ⟨by rw [lie_smul, hc.1, smul_zero],
        by rw [smul_lie, hc.2, smul_zero]⟩
      lie_mem := fun {y c} hc => by
        obtain ⟨a, b, hab⟩ := hR y
        have h1 : ⁅z, y - ⁅z, a • x + b • ⁅z, x⁆⁆⁆ = 0 := by
          rw [lie_sub, ← hab, lie_add, lie_smul, lie_smul, lie_add, lie_smul, lie_smul, sub_self]
        have h2 : ⁅y, c⁆ = ⁅y - ⁅z, a • x + b • ⁅z, x⁆⁆, c⁆ := by
          rw [sub_lie, hCR hc, sub_zero]
        obtain ⟨b', hb'⟩ := hC _ h1
        refine ⟨?_, ?_⟩
        · rw [h2, leibniz_lie, h1, hc.1, zero_lie, lie_zero, add_zero]
        · have h3 : ⁅c, g⁆ = 0 := by rw [← lie_skew, hCR hc, neg_zero]
          rw [h2, lie_lie, hc.2, hb', lie_smul, h3, lie_zero, smul_zero, sub_zero] }
  have hCf : finrank E C + 3 = finrank E L := by
    let K := LinearMap.ker (ad E L z)
    let ψ : K →ₗ[E] L := (ad E L f).domRestrict K
    have h1 := (ad E L z).finrank_range_add_finrank_ker
    have h2 := ψ.finrank_range_add_finrank_ker
    have h3 : LinearMap.range ψ = Submodule.span E {g} := by
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨⟨-z, ?_⟩, ?_⟩)
      · rintro _ ⟨c, rfl⟩
        obtain ⟨b, hb⟩ := hC c c.2
        refine Submodule.mem_span_singleton.2 ⟨-b, ?_⟩
        rw [neg_smul, ← hb, lie_skew]
        rfl
      · simp [K]
      · exact (lie_neg f z).trans (lie_skew z f)
    have h4 : (LinearMap.ker ψ).map K.subtype = C.toSubmodule := by
      ext c
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c.2, (lie_skew _ _).symm.trans (neg_eq_zero.2 hc)⟩
      · exact fun hc => ⟨⟨c, hc.1⟩, (lie_skew _ _).symm.trans (neg_eq_zero.2 hc.2), rfl⟩
    have h5 : finrank E C = finrank E C.toSubmodule := rfl
    have h6 : finrank E K = finrank E (LinearMap.ker (ad E L z)) := rfl
    rw [h3, finrank_span_singleton hg, ← Submodule.finrank_map_subtype_eq, h4, ← h5, h6] at h2
    omega
  refine ⟨C.killingCompl E L, (LieIdeal.mem_killingCompl E L C).2 fun c hc => ?_, ?_⟩
  · refine (killingForm_apply_apply E L c z).trans ?_
    have h1 : ad E L c ∘ₗ ad E L z = 0 := by
      ext y
      exact (lie_skew _ _).symm.trans (neg_eq_zero.2 (hCR hc y))
    rw [h1, map_zero]
  · have h1 := LinearMap.BilinForm.finrank_orthogonal hB C.toSubmodule
    have h2 : finrank E C.toSubmodule = finrank E C := rfl
    have h3 : finrank E (C.killingCompl E L) =
      finrank E ((killingForm E L).orthogonal C.toSubmodule) := rfl
    rw [h3, h1, h2]
    omega

end StatementNotions.SurfaceRelations
