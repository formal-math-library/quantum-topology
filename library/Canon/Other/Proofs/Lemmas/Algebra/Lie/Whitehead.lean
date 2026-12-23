import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Cochain
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Whitehead's lemmas

For a Lie algebra with non-degenerate Killing form over a field of characteristic zero, one-cocycles
and two-cocycles with values in a finite-dimensional module are coboundaries, and likewise for a
locally finite module. An irreducible non-trivial module is killed by both cohomologies, as a
Casimir operator of its trace form is invertible; the general case follows by induction along
submodules.

## Main results

* `Canon.Whitehead.exists_casimir`
* `Canon.Whitehead.exists_lie_eq`: the first lemma.
* `Canon.Whitehead.exists_d₁₂_eq`: the second lemma.
* `Canon.Whitehead.exists_lie_eq_of_locallyFinite`,
  `Canon.Whitehead.exists_d₁₂_eq_of_locallyFinite`: both lemmas for locally finite modules.
-/

namespace Canon.Whitehead

open LieModule LieModule.Cohomology Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]

omit [CharZero K] in
/-- An ideal of a Lie algebra with non-degenerate Killing form is its own derived ideal. -/
theorem lie_self (I : LieIdeal K L) : ⁅I, I⁆ = I := by
  refine le_antisymm (LieSubmodule.lie_le_left I I) ?_
  set D : LieIdeal K L := ⁅I, I⁆
  have h : IsLieAbelian (I ⊓ D.killingCompl : LieIdeal K L) := by
    rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, eq_bot_iff,
      ← D.isCompl_killingCompl.inf_eq_bot]
    exact le_inf (LieSubmodule.mono_lie inf_le_left inf_le_left)
      ((LieSubmodule.lie_le_right _ _).trans inf_le_right)
  have hb : (I ⊓ D.killingCompl : LieIdeal K L) = ⊥ :=
    LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian _
  calc I = I ⊓ (D ⊔ D.killingCompl) := by rw [D.isCompl_killingCompl.sup_eq_top, inf_top_eq]
    _ = D ⊔ D.killingCompl ⊓ I := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ (LieSubmodule.lie_le_left I I)]
    _ ≤ D := by rw [inf_comm, hb, sup_bot_eq]

universe v

variable {M : Type v} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- An ideal on which the trace form of an irreducible module vanishes acts by zero. -/
theorem lie_eq_zero_of_traceForm_eq_zero [FiniteDimensional K M] [IsIrreducible K L M]
    (I : LieIdeal K L) (h : ∀ x ∈ I, ∀ y ∈ I, traceForm K L M x y = 0) {x : L} (hx : x ∈ I)
    (m : M) : ⁅x, m⁆ = 0 := by
  have htf : traceForm K I M = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    exact h a ha b hb
  have hD := isNilpotent_derivedSeries_of_traceForm_eq_zero htf
  have htop : LieAlgebra.derivedSeries K I 1 = ⊤ := by
    rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero, lie_self]
    exact LieIdeal.comap_incl_self I
  have hn : IsNilpotent I M := (isNilpotent_iff_forall' (R := K)).2 fun a ↦ by
    have hm : a ∈ LieAlgebra.derivedSeries K I 1 := htop ▸ LieSubmodule.mem_top a
    exact (isNilpotent_iff_forall' (R := K)).1 hD ⟨a, hm⟩
  obtain ⟨n, hn⟩ := (isNilpotent_iff K I M).1 hn
  have hlcs : I.lcs M n = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, LieIdeal.coe_lcs_eq, hn]; rfl
  rcases eq_or_ne (⁅I, (⊤ : LieSubmodule K L M)⁆) ⊥ with h0 | h0
  · exact (LieSubmodule.lie_eq_bot_iff _ _).1 h0 x hx m (LieSubmodule.mem_top m)
  have h1 := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left h0
  have h2 : ∀ j, I.lcs M j = ⊤ := fun j ↦ by
    induction j with
    | zero => exact LieIdeal.lcs_zero _ _
    | succ j ih => rw [LieIdeal.lcs_succ, ih, h1]
  have : (⊥ : LieSubmodule K L M) = ⊤ := hlcs.symm.trans (h2 n)
  exact absurd this bot_ne_top

/-- An irreducible module with non-trivial action has an invertible Casimir operator: there are
`a i`, `b i` in the Lie algebra whose tensor `∑ a i ⊗ b i` is invariant and acts invertibly. -/
theorem exists_casimir [FiniteDimensional K M] [IsIrreducible K L M]
    (h : ∃ (x : L) (m : M), ⁅x, m⁆ ≠ 0) :
    ∃ (n : ℕ) (a b : Fin n → L),
      (∀ (u : L) (φ : L →ₗ[K] L →ₗ[K] M),
          ∑ i, (φ ⁅u, a i⁆ (b i) + φ (a i) ⁅u, b i⁆) = 0) ∧
        Function.Bijective
          ((∑ i, toEnd K L M (a i) * toEnd K L M (b i) : Module.End K M) : M → M) := by
  classical
  let P : LieIdeal K L :=
    { LinearMap.ker (toEnd K L M : L →ₗ[K] Module.End K M) with
      lie_mem := fun {u x} hx ↦ by
        change toEnd K L M ⁅u, x⁆ = 0
        rw [LieHom.map_lie, show toEnd K L M x = 0 from hx, lie_zero] }
  have hP : ∀ x, x ∈ P ↔ ∀ m : M, ⁅x, m⁆ = 0 := fun x ↦ LinearMap.ext_iff
  set J : LieIdeal K L := P.killingCompl
  have hc : IsCompl P J := P.isCompl_killingCompl
  -- the trace form on the complement of the kernel of the action
  set B : LinearMap.BilinForm K J.toSubmodule :=
    (traceForm K L M).restrict J.toSubmodule with hB
  have hsym : B.IsSymm := ⟨fun x y ↦ traceForm_comm K L M x y⟩
  have hnd : B.Nondegenerate := by
    refine hsym.isRefl.nondegenerate_iff_separatingLeft.2 fun x hx ↦ ?_
    let R : LieIdeal K L :=
      { carrier := {y | y ∈ J ∧ ∀ z ∈ J, traceForm K L M y z = 0}
        add_mem' := fun ha hb ↦
          ⟨add_mem ha.1 hb.1, fun z hz ↦ by simp [ha.2 z hz, hb.2 z hz]⟩
        zero_mem' := ⟨zero_mem J, fun z _ ↦ by simp⟩
        smul_mem' := fun c _ ha ↦
          ⟨J.smul_mem c ha.1, fun z hz ↦ by simp [ha.2 z hz]⟩
        lie_mem := fun {u y} hy ↦ ⟨J.lie_mem hy.1, fun z hz ↦ by
          rw [traceForm_apply_lie_apply', hy.2 _ (J.lie_mem hz), neg_zero]⟩ }
    have hxR : (x : L) ∈ R := ⟨x.2, fun z hz ↦ hx ⟨z, hz⟩⟩
    have hxP : (x : L) ∈ P := (hP _).2 fun m ↦
      lie_eq_zero_of_traceForm_eq_zero R (fun a ha b hb ↦ ha.2 b hb.1) hxR m
    have : (x : L) ∈ (P ⊓ J : LieIdeal K L) := ⟨hxP, x.2⟩
    rw [hc.inf_eq_bot, LieSubmodule.mem_bot] at this
    exact Subtype.ext this
  let e := Module.finBasis K J.toSubmodule
  let e' := B.dualBasis hnd e
  have hinv : ∀ (u : L) (φ : L →ₗ[K] L →ₗ[K] M),
      ∑ i, (φ ⁅u, (e i : L)⁆ (e' i : L) + φ (e i : L) ⁅u, (e' i : L)⁆) = 0 := fun u φ ↦ by
    have hx : ∀ y : J.toSubmodule, y = ∑ j, B y (e' j) • e j := fun y ↦ by
      conv_lhs => rw [← (B.dualBasis hnd e').sum_repr y]
      simp only [LinearMap.BilinForm.dualBasis_repr_apply]
      simp [e', LinearMap.BilinForm.dualBasis_dualBasis hnd hsym]
    have hy : ∀ y : J.toSubmodule, y = ∑ j, B (e j) y • e' j := fun y ↦ by
      conv_lhs => rw [← e'.sum_repr y]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.BilinForm.dualBasis_repr_apply, hsym.eq]
    let ad' : J.toSubmodule → J.toSubmodule := fun y ↦ ⟨⁅u, (y : L)⁆, J.lie_mem y.2⟩
    have e1 : ∀ i, φ ⁅u, (e i : L)⁆ (e' i : L) =
        ∑ j, B (ad' (e i)) (e' j) • φ (e j : L) (e' i : L) := fun i ↦ by
      change φ (ad' (e i) : L) _ = _
      conv_lhs => rw [hx (ad' (e i))]
      simp
    have e2 : ∀ i, φ (e i : L) ⁅u, (e' i : L)⁆ =
        ∑ j, B (e j) (ad' (e' i)) • φ (e i : L) (e' j : L) := fun i ↦ by
      change φ _ (ad' (e' i) : L) = _
      conv_lhs => rw [hy (ad' (e' i))]
      simp
    simp only [Finset.sum_add_distrib, e1, e2]
    rw [Finset.sum_comm (f := fun i j ↦ B (e j) (ad' (e' i)) • φ (e i : L) (e' j : L)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← add_smul]
    have : B (ad' (e i)) (e' j) = - B (e i) (ad' (e' j)) :=
      traceForm_apply_lie_apply' K L M u _ _
    rw [this, neg_add_cancel, zero_smul]
  refine ⟨_, fun i ↦ (e i : L), fun i ↦ (e' i : L), hinv, ?_⟩
  set Γ := ∑ i, toEnd K L M (e i : L) * toEnd K L M (e' i : L) with hΓ
  have htr : LinearMap.trace K M Γ = finrank K J.toSubmodule := by
    have : ∀ i, LinearMap.trace K M (toEnd K L M (e i : L) * toEnd K L M (e' i : L)) = 1 :=
      fun i ↦ by
      rw [Module.End.mul_eq_comp, ← traceForm_apply_apply]
      change B (e i) (e' i) = 1
      simp [e', LinearMap.BilinForm.apply_dualBasis_right hnd hsym]
    simp [hΓ, map_sum, this]
  have hJ : J.toSubmodule ≠ ⊥ := fun hJ ↦ by
    have hJ' : J = ⊥ := (LieSubmodule.toSubmodule_inj _ _).1 (by simpa using hJ)
    obtain ⟨x, m, hxm⟩ := h
    have : P = ⊤ := by simpa [hJ'] using hc.sup_eq_top
    exact hxm ((hP x).1 (this ▸ LieSubmodule.mem_top x) m)
  have hne : Γ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at htr
    exact hJ (Submodule.finrank_eq_zero.1 (by exact_mod_cast htr.symm))
  have hcomm : ∀ (u : L) (m : M), ⁅u, Γ m⁆ = Γ ⁅u, m⁆ := fun u m ↦ by
    let φ : L →ₗ[K] L →ₗ[K] M :=
      LinearMap.mk₂ K (fun a b ↦ ⁅a, ⁅b, m⁆⁆) (by simp) (by simp) (by simp) (by simp)
    have h0 := hinv u φ
    simp only [hΓ, LinearMap.sum_apply, Module.End.mul_apply, toEnd_apply_apply, lie_sum]
    refine sub_eq_zero.1 ?_
    rw [← Finset.sum_sub_distrib, ← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [φ, LinearMap.mk₂_apply]
    rw [leibniz_lie u (e i : L), leibniz_lie u (e' i : L), lie_add]
    abel
  let Z : LieSubmodule K L M :=
    { LinearMap.ker Γ with
      lie_mem := fun {u m} hm ↦ by
        change Γ ⁅u, m⁆ = 0
        rw [← hcomm, show Γ m = 0 from hm, lie_zero] }
  have hZ : Z = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top Z).resolve_right fun hZ ↦
    hne (LinearMap.ext fun m ↦ show m ∈ Z from hZ ▸ LieSubmodule.mem_top m)
  have hinj : Function.Injective Γ := (injective_iff_map_eq_zero _).2 fun m hm ↦ by
    have : m ∈ Z := hm
    simpa [hZ] using this
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- The first lemma for an irreducible module. -/
private theorem exists_lie_eq_of_isIrreducible [FiniteDimensional K M] [IsIrreducible K L M]
    (z : L →ₗ[K] M) (hz : ∀ x y, z ⁅x, y⁆ = ⁅x, z y⁆ - ⁅y, z x⁆) :
    ∃ m, ∀ x, z x = ⁅x, m⁆ := by
  by_cases h : ∃ (x : L) (m : M), ⁅x, m⁆ ≠ 0
  · obtain ⟨n, a, b, hinv, hb⟩ := exists_casimir (K := K) h
    set Γ : Module.End K M := ∑ i, toEnd K L M (a i) * toEnd K L M (b i) with hΓ
    let e := LinearEquiv.ofBijective Γ hb
    have hcomm : ∀ (u : L) (m : M), ⁅u, Γ m⁆ = Γ ⁅u, m⁆ := fun u m ↦ by
      have h0 := hinv u (LinearMap.mk₂ K (fun p q ↦ ⁅p, ⁅q, m⁆⁆)
        (by simp) (by simp) (by simp) (by simp))
      simp only [hΓ, LinearMap.sum_apply, Module.End.mul_apply, toEnd_apply_apply, lie_sum]
      refine sub_eq_zero.1 ?_
      rw [← Finset.sum_sub_distrib, ← h0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [LinearMap.mk₂_apply]
      rw [leibniz_lie u (a i), leibniz_lie u (b i), lie_add]
      abel
    set m₁ := ∑ i, ⁅a i, z (b i)⁆ with hm₁
    refine ⟨e.symm m₁, fun x ↦ hb.1 ?_⟩
    rw [← hcomm, show Γ (e.symm m₁) = m₁ from e.apply_symm_apply m₁]
    have h0 := hinv x (LinearMap.mk₂ K (fun p q ↦ ⁅p, z q⁆) (by simp) (by simp) (by simp)
      (by simp))
    simp only [hΓ, hm₁, LinearMap.sum_apply, Module.End.mul_apply, toEnd_apply_apply, lie_sum]
    refine (sub_eq_zero.1 ?_).symm
    rw [← Finset.sum_sub_distrib, ← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.mk₂_apply]
    rw [leibniz_lie x (a i), hz x (b i), lie_sub]
    abel
  · push Not at h
    refine ⟨0, fun x ↦ ?_⟩
    have hx : x ∈ (⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ : LieIdeal K L) := by
      rw [lie_self]; exact LieSubmodule.mem_top x
    rw [lie_zero]
    have : (⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ : LieIdeal K L).toSubmodule ≤
        LinearMap.ker z := by
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
      rintro _ ⟨u, -, v, -, rfl⟩
      simp [hz, h]
    exact this hx

/-- The second lemma for an irreducible module. -/
private theorem exists_d₁₂_eq_of_isIrreducible [FiniteDimensional K M] [IsIrreducible K L M]
    (c : twoCochain K L M) (hc : c ∈ twoCocycle K L M) : ∃ f, d₁₂ K L M f = c := by
  by_cases h : ∃ (x : L) (m : M), ⁅x, m⁆ ≠ 0
  · obtain ⟨n, a, b, hinv, hb⟩ := exists_casimir (K := K) h
    set Γ : Module.End K M := ∑ i, toEnd K L M (a i) * toEnd K L M (b i) with hΓ
    let e := LinearEquiv.ofBijective Γ hb
    have hcomm : ∀ (u : L) (m : M), ⁅u, Γ m⁆ = Γ ⁅u, m⁆ := fun u m ↦ by
      have h0 := hinv u (LinearMap.mk₂ K (fun p q ↦ ⁅p, ⁅q, m⁆⁆)
        (by simp) (by simp) (by simp) (by simp))
      simp only [hΓ, LinearMap.sum_apply, Module.End.mul_apply, toEnd_apply_apply, lie_sum]
      refine sub_eq_zero.1 ?_
      rw [← Finset.sum_sub_distrib, ← h0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [LinearMap.mk₂_apply]
      rw [leibniz_lie u (a i), leibniz_lie u (b i), lie_add]
      abel
    let g : L →ₗ[K] M := ∑ i, toEnd K L M (a i) ∘ₗ c (b i)
    refine ⟨e.symm.toLinearMap ∘ₗ g, ?_⟩
    ext x y
    refine hb.1 ?_
    have hΓe : ∀ w, Γ (e.symm w) = w := e.apply_symm_apply
    simp only [d₁₂_apply_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub,
      ← hcomm, hΓe, g, LinearMap.sum_apply, toEnd_apply_apply, lie_sum, twoCochain_val_apply]
    have h1 := hinv x (LinearMap.mk₂ K (fun p q ↦ ⁅p, c q y⁆) (by simp) (by simp) (by simp)
      (by simp))
    have h2 := hinv y (LinearMap.mk₂ K (fun p q ↦ ⁅p, c q x⁆) (by simp) (by simp) (by simp)
      (by simp))
    simp only [hΓ, LinearMap.sum_apply, Module.End.mul_apply, toEnd_apply_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine sub_eq_zero.1 ?_
    rw [← Finset.sum_sub_distrib, ← sub_zero (0 : M)]
    conv_rhs => arg 1; rw [← h1]
    conv_rhs => arg 2; rw [← h2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.mk₂_apply]
    have hd : d₂₃ K L M c (b i) x y = 0 := by rw [(mem_twoCocycle_iff K L M c).1 hc]; rfl
    rw [d₂₃_apply] at hd
    have hskew : ∀ u v, c u v = - c v u := fun u v ↦ (twoCochain_skew c v u).symm
    rw [hskew ⁅x, y⁆ (b i), ← lie_skew (b i) x, ← lie_skew (b i) y] at hd
    simp only [map_neg, LinearMap.neg_apply] at hd
    rw [leibniz_lie x (a i), leibniz_lie y (a i)]
    have hd' := congrArg (fun m ↦ ⁅a i, m⁆) hd
    simp only [lie_sub, lie_add, lie_neg, lie_zero] at hd'
    linear_combination (norm := abel) -hd'
  · push Not at h
    have : LieModule.IsTrivial L M := ⟨h⟩
    have hc' := (mem_twoCocycle_iff_of_trivial K L M c).1 hc
    let κ := killingForm K L
    have hκ := LieAlgebra.IsKilling.killingForm_nondegenerate K L
    let bM := Module.finBasis K M
    have hl : ∀ l, ∃ a : L, ∀ x y, bM.coord l (c x y) = κ a ⁅x, y⁆ := fun l ↦ by
      let D₀ : L →ₗ[K] L :=
        (LinearMap.BilinForm.toDual κ hκ).symm.toLinearMap ∘ₗ (c.1.compr₂ (bM.coord l))
      have hD : ∀ x y, κ (D₀ x) y = bM.coord l (c x y) := fun x y ↦ by
        simp [D₀, κ, LinearMap.BilinForm.apply_toDual_symm_apply]
      let D : LieDerivation K L L :=
        { D₀ with
          leibniz' := fun x y ↦ by
            refine sub_eq_zero.1 (hκ.1 _ fun w ↦ ?_)
            have e1 : κ ⁅x, D₀ y⁆ w = - κ (D₀ y) ⁅x, w⁆ :=
              traceForm_apply_lie_apply' K L L x (D₀ y) w
            have e2 : κ ⁅y, D₀ x⁆ w = - κ (D₀ x) ⁅y, w⁆ :=
              traceForm_apply_lie_apply' K L L y (D₀ x) w
            rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, e1, e2, hD, hD, hD,
              hc' x y w, map_add]
            ring }
      obtain ⟨a, ha⟩ := LieDerivation.IsKilling.exists_eq_ad D
      refine ⟨a, fun x y ↦ ?_⟩
      rw [← hD]
      have : D₀ x = ⁅a, x⁆ := by
        have e := congr($ha x)
        simp only [LieDerivation.ad_apply_apply] at e
        exact e.symm
      rw [this]
      exact traceForm_apply_lie_apply K L L a x y
    choose a ha using hl
    refine ⟨-(∑ l, (κ (a l)).smulRight (bM l)), ?_⟩
    ext x y
    simp only [twoCochain_val_apply, d₁₂_apply_apply_ofTrivial, LinearMap.neg_apply, neg_neg,
      LinearMap.sum_apply, LinearMap.smulRight_apply, ← ha]
    exact bM.sum_repr _

omit [CharZero K] [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
/-- Induction on the dimension along submodules. -/
private theorem induction_submodule {motive : ∀ (M : Type v) [AddCommGroup M] [Module K M]
      [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M], Prop}
    (zero : ∀ (M : Type v) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
      [FiniteDimensional K M] [Subsingleton M], motive M)
    (irreducible : ∀ (M : Type v) [AddCommGroup M] [Module K M] [LieRingModule L M]
      [LieModule K L M] [FiniteDimensional K M] [IsIrreducible K L M], motive M)
    (extension : ∀ (M : Type v) [AddCommGroup M] [Module K M] [LieRingModule L M]
      [LieModule K L M] [FiniteDimensional K M] (N : LieSubmodule K L M),
      motive N → motive (M ⧸ N) → motive M)
    (M : Type v) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] : motive M := by
  induction h : finrank K M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact zero M
    by_cases hirr : ∀ N : LieSubmodule K L M, N ≠ ⊥ → N = ⊤
    · have := IsIrreducible.mk hirr
      exact irreducible M
    · push Not at hirr
      obtain ⟨N, h0, h1⟩ := hirr
      have hlt : finrank K N < n := h ▸ Submodule.finrank_lt (by simpa using h1)
      have hpos : 0 < finrank K N := by
        rw [Nat.pos_iff_ne_zero]
        exact fun hz ↦ h0 (by simpa using (Submodule.finrank_eq_zero (S := N.toSubmodule)).1 hz)
      have hq : finrank K (M ⧸ N) < n := by
        have := Submodule.finrank_quotient_add_finrank N.toSubmodule
        change finrank K (M ⧸ N.toSubmodule) < n
        change 0 < finrank K N.toSubmodule at hpos
        omega
      exact extension M N (ih _ hlt N rfl) (ih _ hq (M ⧸ N) rfl)

omit [FiniteDimensional K L] [LieAlgebra.IsKilling K L] [CharZero K] in
/-- A two-cocycle with values in a submodule is a two-cocycle of that submodule. -/
private theorem exists_restrict_twoCocycle (N : LieSubmodule K L M) (c : twoCochain K L M)
    (hc : c ∈ twoCocycle K L M) (hN : ∀ x y, c x y ∈ N) :
    ∃ cN ∈ twoCocycle K L N, ∀ x y, (cN x y : M) = c x y := by
  let cN : twoCochain K L N :=
    ⟨LinearMap.mk₂ K (fun x y ↦ (⟨c x y, hN x y⟩ : N))
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp)),
      fun x ↦ Subtype.ext (by simp)⟩
  have hval : ∀ x y, (cN x y : M) = c x y := fun _ _ ↦ rfl
  refine ⟨cN, (mem_twoCocycle_iff K L N cN).2 ?_, hval⟩
  ext x y w
  simpa [hval] using congr($((mem_twoCocycle_iff K L M c).1 hc) x y w)

/-- Whitehead's first lemma: a one-cocycle with values in a finite-dimensional module is a
coboundary. -/
theorem exists_lie_eq [FiniteDimensional K M] (z : L →ₗ[K] M)
    (hz : ∀ x y, z ⁅x, y⁆ = ⁅x, z y⁆ - ⁅y, z x⁆) : ∃ m, ∀ x, z x = ⁅x, m⁆ := by
  refine induction_submodule (K := K) (L := L) (motive := fun M _ _ _ _ _ ↦ ∀ z : L →ₗ[K] M,
    (∀ x y, z ⁅x, y⁆ = ⁅x, z y⁆ - ⁅y, z x⁆) → ∃ m, ∀ x, z x = ⁅x, m⁆)
    ?_ ?_ ?_ M z hz
  · intro M _ _ _ _ _ _ z _
    exact ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  · intro M _ _ _ _ _ _ z hz
    exact exists_lie_eq_of_isIrreducible z hz
  · intro M _ _ _ _ _ N hN hQ z hz
    obtain ⟨q, hq⟩ := hQ ((LieSubmodule.Quotient.mk' N).toLinearMap ∘ₗ z) fun x y ↦ by
      simp only [LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, hz, map_sub,
        LieModuleHom.map_lie]
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N q
    let z' : L →ₗ[K] N := LinearMap.codRestrict N.toSubmodule
      (z - LinearMap.flip (toEnd K L M).toLinearMap m) fun x ↦ by
        refine (Submodule.Quotient.eq _).1 ((hq x).trans ?_)
        rw [← LieModuleHom.map_lie]; rfl
    have hz' : ∀ x, (z' x : M) = z x - ⁅x, m⁆ := fun _ ↦ rfl
    obtain ⟨m', hm'⟩ := hN z' fun x y ↦ Subtype.ext (by simp [hz', hz, lie_lie]; abel)
    refine ⟨m + m', fun x ↦ ?_⟩
    have e : z x - ⁅x, m⁆ = ⁅x, (m' : M)⁆ := (hz' x).symm.trans (congrArg Subtype.val (hm' x))
    rw [lie_add, ← e, add_sub_cancel]

/-- Whitehead's second lemma: a two-cocycle with values in a finite-dimensional module is a
coboundary. -/
theorem exists_d₁₂_eq [FiniteDimensional K M] (c : twoCochain K L M)
    (hc : c ∈ twoCocycle K L M) : ∃ f, d₁₂ K L M f = c := by
  refine induction_submodule (K := K) (L := L) (motive := fun M _ _ _ _ _ ↦
    ∀ c : twoCochain K L M, c ∈ twoCocycle K L M → ∃ f, d₁₂ K L M f = c) ?_ ?_ ?_ M c hc
  · intro M _ _ _ _ _ _ c _
    exact ⟨0, by ext x y; exact Subsingleton.elim _ _⟩
  · intro M _ _ _ _ _ _ c hc
    exact exists_d₁₂_eq_of_isIrreducible c hc
  · intro M _ _ _ _ _ N hN hQ c hc
    let π := (LieSubmodule.Quotient.mk' N).toLinearMap
    let cQ : twoCochain K L (M ⧸ N) := ⟨c.1.compr₂ π, fun x ↦ by simp⟩
    have hcQ : ∀ x y, cQ x y = LieSubmodule.Quotient.mk' N (c x y) := fun _ _ ↦ rfl
    have hd := fun x y w ↦ congr($((mem_twoCocycle_iff K L M c).1 hc) x y w)
    obtain ⟨fQ, hfQ⟩ := hQ cQ ((mem_twoCocycle_iff K L _ cQ).2 (by
      ext x y w
      have e := congrArg (LieSubmodule.Quotient.mk' N) (hd x y w)
      simp only [d₂₃_apply, LinearMap.zero_apply, map_add, map_sub, map_zero,
        LieModuleHom.map_lie] at e
      simp only [d₂₃_apply, LinearMap.zero_apply, hcQ]
      exact e))
    obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (LieSubmodule.Quotient.surjective_mk' N))
    let r : twoCochain K L M := c - d₁₂ K L M (σ ∘ₗ fQ)
    have hrx : ∀ x y, r x y = c x y - d₁₂ K L M (σ ∘ₗ fQ) x y := fun _ _ ↦ rfl
    have hr : ∀ x y, r x y ∈ N := fun x y ↦ by
      refine (LieSubmodule.Quotient.mk_eq_zero').1 ?_
      have e := congr($hfQ x y)
      have hσ' : ∀ q, LieSubmodule.Quotient.mk' N (σ q) = q := fun q ↦ congr($hσ q)
      change LieSubmodule.Quotient.mk' N (r x y) = 0
      simp only [d₁₂_apply_apply, hcQ] at e
      simp only [hrx, d₁₂_apply_apply, map_sub, LieModuleHom.map_lie, LinearMap.comp_apply, hσ',
        sub_eq_zero]
      exact e.symm
    have hr0 : r ∈ twoCocycle K L M := by
      rw [mem_twoCocycle_iff]
      ext x y w
      have h1 := hd x y w
      have h2 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
        (LinearMap.congr_fun (d₂₃_comp_d₁₂ K L M) (σ ∘ₗ fQ)) x) y) w
      simp only [LinearMap.comp_apply (d₂₃ K L M), d₂₃_apply, LinearMap.zero_apply] at h1 h2
      simp only [d₂₃_apply, LinearMap.zero_apply, hrx, lie_sub]
      linear_combination (norm := abel) h1 - h2
    obtain ⟨cN, hcN, hval⟩ := exists_restrict_twoCocycle N r hr0 hr
    obtain ⟨fN, hfN⟩ := hN cN hcN
    refine ⟨σ ∘ₗ fQ + N.toSubmodule.subtype ∘ₗ fN, ?_⟩
    ext x y
    have e := congrArg Subtype.val congr($hfN x y)
    rw [hval] at e
    simp [hrx] at e ⊢
    linear_combination (norm := abel) e

/-- Both lemmas hold for a locally finite module: here the first. -/
theorem exists_lie_eq_of_locallyFinite
    (hM : ∀ m : M, ∃ N : LieSubmodule K L M, FiniteDimensional K N ∧ m ∈ N)
    (z : L →ₗ[K] M) (hz : ∀ x y, z ⁅x, y⁆ = ⁅x, z y⁆ - ⁅y, z x⁆) :
    ∃ m, ∀ x, z x = ⁅x, m⁆ := by
  choose N hN hmem using fun i ↦ hM (z (Module.finBasis K L i))
  have := hN
  let S : LieSubmodule K L M := ⨆ i, N i
  have : FiniteDimensional K S := by
    change FiniteDimensional K S.toSubmodule
    rw [LieSubmodule.iSup_toSubmodule]; infer_instance
  have hS : ∀ x, z x ∈ S.toSubmodule := fun x ↦ by
    have hle : LinearMap.range z ≤ S.toSubmodule := by
      rw [← Submodule.map_top, ← (Module.finBasis K L).span_eq, Submodule.map_span,
        Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact (le_iSup N i : N i ≤ S) (hmem i)
    exact hle ⟨x, rfl⟩
  obtain ⟨m, hm⟩ := exists_lie_eq (M := S) (z.codRestrict S.toSubmodule hS)
    fun x y ↦ Subtype.ext (hz x y)
  exact ⟨m, fun x ↦ congrArg Subtype.val (hm x)⟩

/-- Both lemmas hold for a locally finite module: here the second. -/
theorem exists_d₁₂_eq_of_locallyFinite
    (hM : ∀ m : M, ∃ N : LieSubmodule K L M, FiniteDimensional K N ∧ m ∈ N)
    (c : twoCochain K L M) (hc : c ∈ twoCocycle K L M) : ∃ f, d₁₂ K L M f = c := by
  let e := Module.finBasis K L
  choose N hN hmem using fun p : Fin (finrank K L) × Fin (finrank K L) ↦ hM (c (e p.1) (e p.2))
  have := hN
  let S : LieSubmodule K L M := ⨆ p, N p
  have : FiniteDimensional K S := by
    change FiniteDimensional K S.toSubmodule
    rw [LieSubmodule.iSup_toSubmodule]; infer_instance
  have hS : ∀ x y, c x y ∈ S.toSubmodule := fun x y ↦ by
    rw [← e.sum_repr x, ← e.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_mem fun j _ ↦ S.toSubmodule.smul_mem _ <| sum_mem fun i _ ↦
      S.toSubmodule.smul_mem _ <| (le_iSup N (i, j) : N (i, j) ≤ S) (hmem (i, j))
  obtain ⟨cS, hcS, hval⟩ := exists_restrict_twoCocycle S c hc hS
  obtain ⟨f, hf⟩ := exists_d₁₂_eq (M := S) cS hcS
  refine ⟨S.toSubmodule.subtype ∘ₗ f, ?_⟩
  ext x y
  simpa [← hval] using congrArg Subtype.val congr($hf x y)

end Canon.Whitehead
