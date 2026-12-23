/-
The classes on which the trace of a standard generator has a given value are a null set.
-/
import Canon.Lemmas.Goldman.Ergodicity.FixedNullTools
import Canon.Lemmas.SU2Rep.Ergodicity.NullSets
import Canon.Lemmas.SU2Rep.Ergodicity.TwistAutomorphism
import Canon.Lemmas.SU2Rep.GoldmanNondegenerate
import Canon.Lemmas.SU2Rep.LiouvilleInvariance

/-!
# The level sets of the trace of a standard generator are null

At an irreducible representation the twists along a second generator pair with a crossed
homomorphism through its value at that generator, and a twist is principal only if the
representation is reducible.  By the nondegeneracy of Goldman's pairing some crossed homomorphism
therefore moves the trace of the generator when its value is not central, and its value when it
is; so the levels of the trace are regular zero sets.  An automorphism gives the first generators.

## Main results

* `SU2Rep.IsStandardGenerators.exists_twistCocycle`: the twist cocycle.
* `SU2Rep.IsStandardGenerators.measure_setOf_trace_eq`: the level sets are null.
-/

open Matrix MeasureTheory Set Topology
open scoped ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}
  {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- A product of commutators with at most one factor different from `1`. -/
theorem commutatorProd_eq_of_forall_ne {i : Fin g} {x y : Fin g → Γ}
    (h : ∀ j, j ≠ i → x j * y j * (x j)⁻¹ * (y j)⁻¹ = 1) :
    commutatorProd x y g = x i * y i * (x i)⁻¹ * (y i)⁻¹ := by
  have hk : ∀ k : ℕ, k ≤ g → commutatorProd x y k =
      if (i : ℕ) < k then x i * y i * (x i)⁻¹ * (y i)⁻¹ else 1 := by
    intro k
    induction k with
    | zero => exact fun _ => by simp [commutatorProd]
    | succ k ih =>
      intro hk
      have h1 := commutatorProd_succ x y ⟨k, hk⟩
      simp only at h1
      rw [h1, ih (by omega)]
      by_cases hki : k = i
      · subst hki
        simp
      · rw [h ⟨k, hk⟩ (fun e => hki (congrArg Fin.val e)), mul_one]
        congr 1
        exact propext (by omega)
  rw [hk g le_rfl, if_pos i.isLt]

/-- **The twist cocycle**: for `X` in `su(2)` fixed by the value of `b i`, there is a crossed
homomorphism that is `Ad (ρ (a i)) X` at `a i` and zero at the other generators. -/
theorem IsStandardGenerators.exists_twistCocycle (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (i : Fin g) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ su2) (hfix : (ρ (b i)).1 * X * (ρ (b i))⁻¹.1 = X) :
    ∃ u ∈ cocycles ρ, (∀ j, u (b j) = 0) ∧ ∀ j, u (a j) =
      (ρ (a j)).1 * (if j = i then X else 0) * (ρ (a j))⁻¹.1 := by
  set π : FreeGroup (Fin g ⊕ Fin g) →* Γ := FreeGroup.lift (Sum.elim a b) with hπ
  set W : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ := Sum.elim
    (fun j => (ρ (a j)).1 * (if j = i then X else 0) * (ρ (a j))⁻¹.1) fun _ => 0
  set A : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun j => FreeGroup.of (Sum.inl j)
  set B : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun j => FreeGroup.of (Sum.inr j)
  set F := freeCocycle (ρ.comp π) W
  have hW : ∀ k, W k ∈ su2 := by
    rintro (j | j)
    · refine conj_mem_su2 _ ?_
      split_ifs
      exacts [hX, su2.zero_mem]
    · exact su2.zero_mem
  have hR : ∀ k : ℕ, k ≤ g → F (commutatorProd A B k) = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => by simp [commutatorProd, F, freeCocycle_one]
    | succ k ih =>
      intro hk
      have h1 := commutatorProd_succ A B ⟨k, hk⟩
      simp only at h1
      rw [h1, show F _ = _ from freeCocycle_mul _ W _ _,
        show freeCocycle _ W _ = 0 from ih (by omega),
        crossed_commutator_eq_zero (ρ.comp π) (freeCocycle_mul _ W)
          (Z := if (⟨k, hk⟩ : Fin g) = i then X else 0)]
      · simp
      · simp [B, W, freeCocycle_of]
      · simp [A, W, π, freeCocycle_of]
      · split_ifs with hki
        · simpa [B, π, hki] using hfix
        · simp
  obtain ⟨u, hu, huW⟩ := (hab.exists_mem_cocycles_iff ρ W).2 ⟨hW, hR g le_rfl⟩
  exact ⟨u, hu, fun j => huW (Sum.inr j), fun j => huW (Sum.inl j)⟩

/-- If the twist cocycle of `X` along `b i` is principal at an irreducible representation, the
value of `b i` is central and `X` lies on one line. -/
theorem IsStandardGenerators.exists_line_of_twistCocycle_principal
    (hab : IsStandardGenerators a b) (hρ : IsIrreducible ρ) (i : Fin g) :
    ∃ D : Matrix (Fin 2) (Fin 2) ℂ, ∀ X ξ, ξ ∈ su2 →
      (∀ j, (ρ (b j)).1 * ξ * (ρ (b j))⁻¹.1 - ξ = 0) →
      (∀ j, (ρ (a j)).1 * ξ * (ρ (a j))⁻¹.1 - ξ =
        (ρ (a j)).1 * (if j = i then X else 0) * (ρ (a j))⁻¹.1) →
      X ≠ 0 → vecPart (ρ (b i)).1 = 0 ∧ ∃ r : ℝ, X = r • D := by
  obtain ⟨k, l, hkl⟩ := hab.exists_not_commute hρ
  by_cases hall : ∀ m, m ≠ Sum.inl i → vecPart (ρ (Sum.elim a b m)).1 = 0
  · exact absurd (Subtype.ext (by
      by_cases hk : k = Sum.inl i
      · by_cases hl : l = Sum.inl i
        · rw [hk, hl]
        · exact ((commute_iff_commute_vecPart _ _).2 (by rw [hall l hl, zero_mul, mul_zero])).symm
      · exact (commute_iff_commute_vecPart _ _).2 (by rw [hall k hk, zero_mul, mul_zero]))) hkl
  push Not at hall
  obtain ⟨m₀, hm₀, hm₀'⟩ := hall
  set C := vecPart (ρ (Sum.elim a b m₀)).1
  refine ⟨C - (ρ (a i))⁻¹.1 * C * (ρ (a i)).1, fun X ξ hξ hb ha hX => ?_⟩
  have hfix : ∀ m, m ≠ Sum.inl i →
      (ρ (Sum.elim a b m)).1 * ξ = ξ * (ρ (Sum.elim a b m)).1 := by
    rintro (j | j) hm <;> refine (conj_eq_iff _ _).1 (sub_eq_zero.1 ?_)
    · have hji : j ≠ i := fun e => hm (congrArg Sum.inl e)
      simpa [hji] using ha j
    · exact hb j
  obtain ⟨r, hr⟩ := exists_smul_vecPart_of_commute _ hm₀' hξ (hfix m₀ hm₀)
  have hA := ha i
  rw [if_pos rfl, sub_eq_iff_eq_add] at hA
  have hXr : X = r • (C - (ρ (a i))⁻¹.1 * C * (ρ (a i)).1) := by
    have h1 := congrArg (fun M => (ρ (a i))⁻¹.1 * M * (ρ (a i)).1) hA
    simp only [mul_add, add_mul, ← mul_assoc, coe_inv_mul_self, one_mul] at h1
    simp only [mul_assoc, coe_inv_mul_self, mul_one] at h1
    rw [hr] at h1
    rw [eq_sub_of_add_eq h1.symm, smul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
  refine ⟨by_contra fun hB => ?_, r, hXr⟩
  have hr0 : r ≠ 0 := fun h0 => hX (by rw [hXr, h0, zero_smul])
  have hξ0 : ξ ≠ 0 := by rw [hr]; exact smul_ne_zero hr0 hm₀'
  -- away from `a i` all values commute with one another
  have hcomm : ∀ m n, m ≠ Sum.inl i → n ≠ Sum.inl i → ρ (Sum.elim a b m) * ρ (Sum.elim a b n) =
      ρ (Sum.elim a b n) * ρ (Sum.elim a b m) := by
    intro m n hm hn
    by_contra hne
    have hmem : ξ ∈ invariants (ρ.comp (FreeGroup.lift ![Sum.elim a b m, Sum.elim a b n])) := by
      refine (mem_invariants_iff _).2 ⟨hξ, fun w => ?_⟩
      induction w using FreeGroup.induction_on with
      | C1 => simp
      | of p => fin_cases p <;> simp [hfix m hm, hfix n hn]
      | inv_of p hp =>
        refine (conj_eq_iff _ _).1 ?_
        have h := (conj_eq_iff _ _).2 hp
        simp only [map_inv, inv_inv]
        conv_lhs => rw [← h]
        simp [← mul_assoc, coe_inv_mul_self]
        simp [mul_assoc, coe_inv_mul_self]
      | mul v w hv hw =>
        simp only [map_mul, Submonoid.coe_mul]
        rw [mul_assoc, hw, ← mul_assoc, hv, mul_assoc]
    rw [invariants_eq_bot_of_not_commute _ (g := FreeGroup.of 0) (h := FreeGroup.of 1)
      (fun e => hne (Subtype.ext (by simpa using e))), Submodule.mem_bot] at hmem
    exact hξ0 hmem
  -- so the relation makes the values of `a i` and `b i` commute
  have hone : ρ (a i) * ρ (b i) * (ρ (a i))⁻¹ * (ρ (b i))⁻¹ = 1 := by
    rw [← commutatorProd_eq_of_forall_ne (x := fun j => ρ (a j)) (y := fun j => ρ (b j))
      fun j hj => ?_, ← map_commutatorProd, hab.commutatorProd_eq_one, map_one]
    have h := hcomm (Sum.inl j) (Sum.inr j) (fun e => hj (Sum.inl_injective e)) Sum.inr_ne_inl
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [h]
    group
  have hab' : ρ (a i) * ρ (b i) = ρ (b i) * ρ (a i) :=
    mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 hone)
  have hcb : ∀ m, ρ (Sum.elim a b m) * ρ (b i) = ρ (b i) * ρ (Sum.elim a b m) := fun m => by
    by_cases hm : m = Sum.inl i
    · subst hm; exact hab'
    · exact hcomm m (Sum.inr i) hm Sum.inr_ne_inl
  have hvec : ∀ m, ∃ t : ℝ, vecPart (ρ (Sum.elim a b m)).1 = t • vecPart (ρ (b i)).1 := fun m =>
    exists_smul_vecPart_of_commute _ hB (vecPart_mem _)
      ((commute_iff_commute_vecPart _ _).2 ((commute_iff_vecPart_commute _ _).1
        (congrArg Subtype.val (hcb m)).symm))
  obtain ⟨s, hs⟩ := hvec k
  obtain ⟨t, ht⟩ := hvec l
  refine hkl (Subtype.ext ((commute_iff_vecPart_commute _ _).2 ?_))
  rw [hs, ht, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm t s]

/-- Some crossed homomorphism moves the trace of `b i` at an irreducible representation with
non-central value there, and the value of `b i` itself if that is central. -/
theorem IsStandardGenerators.exists_cocycle_apply_ne_zero (hab : IsStandardGenerators a b)
    (hρ : IsIrreducible ρ) (i : Fin g) :
    (vecPart (ρ (b i)).1 ≠ 0 →
      ∃ v ∈ cocycles ρ, ((v (b i) * (ρ (b i)).1).trace).re ≠ 0) ∧
    ∃ v ∈ cocycles ρ, v (b i) ≠ 0 := by
  obtain ⟨D, hD⟩ := hab.exists_line_of_twistCocycle_principal hρ i
  have key : ∀ X ∈ su2, (ρ (b i)).1 * X * (ρ (b i))⁻¹.1 = X → X ≠ 0 →
      (∀ v ∈ cocycles ρ, ((X * v (b i)).trace).re = 0) →
      vecPart (ρ (b i)).1 = 0 ∧ ∃ r : ℝ, X = r • D := by
    intro X hX hfix hX0 hall
    obtain ⟨u, hu, hub, hua⟩ := hab.exists_twistCocycle ρ i hX hfix
    obtain ⟨ξ, hξ, rfl⟩ := Casson.mem_coboundaries_of_forall_goldmanForm_eq_zero hab hu
      fun v hv => by
        rw [goldmanForm_twist ρ a b v hu.2 _ hub hua fun j => ?_]
        · refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hj
          · subst hj; rw [hall v hv, neg_zero]
          · simp
        · split_ifs with hj
          · subst hj; exact hfix
          · simp
    exact hD X ξ hξ hub hua hX0
  refine ⟨fun hB => ?_, ?_⟩
  · by_contra h
    push Not at h
    refine hB (key _ (vecPart_mem _) ((conj_eq_iff _ _).2
      ((commute_iff_commute_vecPart _ _).2 rfl)) hB fun v hv => ?_).1
    have h1 := h v hv
    have h2 : (v (b i)).trace = 0 := by
      obtain ⟨p, q, r, e⟩ := mem_su2_iff_exists.1 (hv.1 (b i))
      simp [e, su2Mat, Matrix.trace_fin_two]
    rw [eq_smul_one_add_vecPart (ρ (b i)), mul_add, mul_smul_comm, mul_one, Matrix.trace_add,
      Matrix.trace_smul, h2, smul_zero, zero_add,
      Matrix.trace_mul_comm] at h1
    exact h1
  · by_cases hB : vecPart (ρ (b i)).1 = 0
    · by_contra h
      push Not at h
      have hline : ∀ X ∈ su2, X ≠ 0 → ∃ r : ℝ, X = r • D := fun X hX hX0 =>
        (key X hX ((conj_eq_iff _ _).2 ((commute_iff_commute_vecPart _ _).2
          (by rw [hB, zero_mul, mul_zero]))) hX0
            fun v hv => by rw [h v hv, mul_zero]; simp).2
      obtain ⟨r, hr⟩ := hline (su2Mat 1 0 0) (su2Mat_mem _ _ _)
        (fun e => one_ne_zero (su2Mat_eq_zero_iff.1 e).1)
      obtain ⟨s, hs⟩ := hline (su2Mat 0 1 0) (su2Mat_mem _ _ _)
        (fun e => one_ne_zero (su2Mat_eq_zero_iff.1 e).2.1)
      have h1 : s • su2Mat 1 0 0 = r • su2Mat 0 1 0 := by rw [hr, hs, smul_comm]
      rw [smul_su2Mat, smul_su2Mat] at h1
      have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h1
      simp [su2Mat] at h2
      rw [← h2, zero_smul] at hr
      exact one_ne_zero (su2Mat_eq_zero_iff.1 hr).1
    · by_contra h
      push Not at h
      exact hB (key _ (vecPart_mem _) ((conj_eq_iff _ _).2
        ((commute_iff_commute_vecPart _ _).2 rfl)) hB fun v hv => by rw [h v hv, mul_zero]; simp).1

/-- Near every parameter of a chart the parameters at which the trace of `b i` has a given value
form a null set. -/
theorem IsStandardGenerators.exists_nhds_volume_trace_eq_zero (hab : IsStandardGenerators a b)
    (c : TraceChart Γ (6 * g - 6)) (i : Fin g) (t : ℝ)
    {y : EuclideanSpace ℝ (Fin (6 * g - 6))} (hy : y ∈ c.V)
    (hyt : ((c.σ y (b i)).1.trace).re = t) :
    ∃ N ∈ 𝓝 y, volume (N ∩ {z | ((c.σ z (b i)).1.trace).re = t}) = 0 := by
  classical
  obtain ⟨hnc, v, hv, hv0⟩ := hab.exists_cocycle_apply_ne_zero (c.isIrreducible y hy) i
  by_cases hB : vecPart (c.σ y (b i)).1 = 0
  · -- a central value is a regular value of some entry
    obtain ⟨j, hj⟩ : ∃ j, tangentCocycle c.σ y j (b i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨X, -, hX⟩ := c.sub_sum_smul_tangentCocycle_mem hab.hasTangentCharts hy hv
      have h1 := congrFun hX (b i)
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hcon, smul_zero,
        Finset.sum_const_zero, sub_zero] at h1
      refine hv0 (h1 ▸ sub_eq_zero.2 ((conj_eq_iff _ _).2
        ((commute_iff_commute_vecPart _ _).2 (by rw [hB, zero_mul, mul_zero]))))
    obtain ⟨p, q, hpq⟩ : ∃ p q, fderiv ℝ (fun z => (c.σ z (b i)).1 p q) y
        (EuclideanSpace.single j 1) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hj ?_
      rw [tangentCocycle, show (Matrix.of fun p q => fderiv ℝ (fun z => (c.σ z (b i)).1 p q) y
        (EuclideanSpace.single j 1)) = 0 from Matrix.ext fun p q => hcon p q, zero_mul]
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, L (fderiv ℝ (fun z => (c.σ z (b i)).1 p q) y
        (EuclideanSpace.single j 1)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hpq (Complex.ext (hcon Complex.reCLM) (hcon Complex.imCLM))
    set U₀ := c.σ y (b i)
    set f : EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ :=
      fun z => L ((c.σ z (b i)).1 p q) - L (U₀.1 p q)
    have hcd : ContDiffAt ℝ ∞ (fun z => (c.σ z (b i)).1 p q) y :=
      (c.contDiffOn (b i) p q).contDiffAt (c.isOpen_V.mem_nhds hy)
    have hdf : fderiv ℝ f y ≠ 0 := by
      intro h0
      refine hL ?_
      have h1 := ((L.hasFDerivAt.comp y (hcd.differentiableAt (by simp)).hasFDerivAt).sub_const
        (L (U₀.1 p q))).fderiv
      rw [show f = fun z => (L ∘ fun z => (c.σ z (b i)).1 p q) z - L (U₀.1 p q) from rfl, h1] at h0
      exact congrArg (fun M : EuclideanSpace ℝ (Fin (6 * g - 6)) →L[ℝ] ℝ =>
        M (EuclideanSpace.single j 1)) h0
    obtain ⟨N, hN, hN0⟩ := Goldman.exists_nhds_measure_zeroSet_eq_zero
      ((L.contDiff.contDiffAt.comp y hcd).sub contDiffAt_const) hdf
    refine ⟨N, hN, measure_mono_null ?_ (hN0 volume inferInstance)⟩
    rintro z ⟨hzN, hz⟩
    refine ⟨hzN, ?_⟩
    have hUz : (c.σ z (b i)).1 = U₀.1 := by
      have hre : ((c.σ z (b i)).1 0 0).re = (U₀.1 0 0).re := by
        have h1 := hz.trans hyt.symm
        rw [trace_su2, trace_su2, Complex.ofReal_re, Complex.ofReal_re] at h1
        linarith
      have hzv : vecPart (c.σ z (b i)).1 = 0 := by
        have h1 : (U₀.1 0 0).re ^ 2 = 1 := by
          rcases (vecPart_eq_zero_iff U₀).1 hB with e | e <;> simp [e]
        obtain ⟨-, -, hn⟩ := su2_normal_form (c.σ z (b i))
        simp only [Complex.normSq_apply, hre] at hn
        rw [vecPart, su2Mat_eq_zero_iff]
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith
      rw [eq_smul_one_add_vecPart (c.σ z (b i)), eq_smul_one_add_vecPart U₀, hre, hzv, hB]
    simp [hUz]
  · -- a non-central value is a regular point of the trace
    obtain ⟨w, hw, hw0⟩ := hnc hB
    have hcd : ContDiffAt ℝ ∞ (fun z => ((c.σ z (b i)).1.trace).re - t) y :=
      ((contDiffOn_re_trace c.contDiffOn (b i)).contDiffAt (c.isOpen_V.mem_nhds hy)).sub
        contDiffAt_const
    have hdf : fderiv ℝ (fun z => ((c.σ z (b i)).1.trace).re - t) y ≠ 0 := by
      intro h0
      rw [fderiv_sub_const] at h0
      refine hw0 ?_
      rw [c.re_trace_eq_fderiv hab.hasTangentCharts hy hw, h0]
      rfl
    obtain ⟨N, hN, hN0⟩ := Goldman.exists_nhds_measure_zeroSet_eq_zero hcd hdf
    refine ⟨N, hN, measure_mono_null ?_ (hN0 volume inferInstance)⟩
    exact fun z hz => ⟨hz.1, sub_eq_zero.2 hz.2⟩

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]

/-- The classes on which the trace of a second generator has a given value form a null set. -/
theorem IsStandardGenerators.measure_setOf_trace_snd_eq (hab : IsStandardGenerators a b)
    (i : Fin g) (t : ℝ) :
    liouvilleMeasure g Γ {x | RepSpace.trace (b i) x = t} = 0 := by
  by_contra h0
  obtain ⟨c, hc⟩ := hab.exists_volume_preimage_ne_zero
    ((continuous_repSpaceTrace (b i)).measurable (measurableSet_singleton t)) h0
  refine hc (measure_null_of_locally_null _ fun y hy => ?_)
  obtain ⟨N, hN, hN0⟩ := hab.exists_nhds_volume_trace_eq_zero c i t hy.1
    (by simpa [repSpaceTrace_mk] using hy.2)
  refine ⟨_, Filter.inter_mem (nhdsWithin_le_nhds hN) self_mem_nhdsWithin,
    measure_mono_null ?_ hN0⟩
  exact fun z hz => ⟨hz.1, by simpa [repSpaceTrace_mk] using hz.2.2⟩

/-- **The classes on which the trace of a first generator has a given value form a null set.** -/
theorem IsStandardGenerators.measure_setOf_trace_eq (hab : IsStandardGenerators a b)
    (i : Fin g) (t : ℝ) :
    liouvilleMeasure g Γ {x | RepSpace.trace (a i) x = t} = 0 := by
  obtain ⟨α, hα⟩ := hab.exists_mulAut_apply_eq i
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_comp α
  refine measure_mono_null ?_ ((hab.measure_image_comp_liouvilleMeasure α hΦ _).trans
    (hab.measure_setOf_trace_snd_eq i t))
  intro x hx
  refine ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, RepSpace.mk σ = Φ.symm x := Quotient.exists_rep _
  have hx' : x = RepSpace.mk (σ.comp α.toMonoidHom) := by rw [← hΦ, hσ, Φ.apply_symm_apply]
  rw [Set.mem_ofPred_eq, hx', repSpaceTrace_mk] at hx
  rw [Set.mem_ofPred_eq, ← hσ, repSpaceTrace_mk, ← hx]
  simp [hα]

end SU2Rep
