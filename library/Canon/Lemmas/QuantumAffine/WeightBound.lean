/-
The weight spaces of Kirillov–Reshetikhin modules at a fixed depth have bounded dimension.
-/
import Canon.Lemmas.QuantumAffine.DrinfeldTuple
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Weight spaces at a fixed depth

The Cartan difference series at the highest vector of `W^{(i)}_{k,a}` satisfies a recursion of
length one at `i` and vanishes elsewhere, so all `x^-_{j,l} v` are multiples of `x^-_{i,0} v`; the
quadratic relation then spans the words of length `n` by boundedly many, independently of `k`.

## Main statements

* `QuantumGroup.QuantumAffine.exists_eq_sub_toWeight`: the weights below the highest one.
* `QuantumGroup.QuantumAffine.finrank_weightSpace_le`: the bound.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} [Fintype I] {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V]
  [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

omit [Fintype I] in
/-- A lowering mode lowers the weight by a simple root. -/
theorem x_smul_mem_weightSpace {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace C q V μ) (j : I) (l : ℤ) :
    x C q (-1) j l • v ∈ weightSpace C q V (μ - C.simpleRoot j) := by
  intro i
  rw [← mul_smul, k_mul_x, smul_assoc, mul_smul, hv i, smul_comm (x C q (-1) j l), smul_smul,
    ← Units.val_mul, ← zpow_add]
  congr 3
  simp [CartanDatum.simpleRoot]
  ring

omit [Fintype I] in
/-- The exchange relation of two lowering currents on a module. -/
theorem xMinus_exchange (i j : I) (a l : ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v : V,
      x C q (-1) i (a + 1) • x C q (-1) j l • v -
          c • (x C q (-1) j l • x C q (-1) i (a + 1) • v) =
        c • (x C q (-1) i a • x C q (-1) j (l + 1) • v) -
          x C q (-1) j (l + 1) • x C q (-1) i a • v := by
  refine ⟨((qPow C q i ^ (((-1 : ℤˣ) : ℤ) * C.cartan i j) : ℂˣ) : ℂ), Units.ne_zero _, fun v => ?_⟩
  have hrel := congrArg (fun e : QuantumAffine C q => e • v) (mk_eq_of_rel (C := C) (q := q)
    (u := freeX (-1) i (a + 1) * freeX (-1) j l -
      ((qPow C q i ^ (((-1 : ℤˣ) : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
        (freeX (-1) j l * freeX (-1) i (a + 1)))
    (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨-1, i, j, a, l, rfl, rfl⟩))
  simp only [map_sub, map_mul, map_smul, sub_smul, smul_assoc, mul_smul] at hrel
  exact hrel

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- The weights of the words of a length. -/
theorem layer_le_iSup_weightSpace (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) {μ : I → ℤ} {v : V}
    (hv : v ∈ weightSpace C q V μ) (n : ℕ) :
    (loopAction C q V hc hq).layer v n ≤
      ⨆ (β : I → ℤ) (_ : 0 ≤ β ∧ ∑ j, β j = n), weightSpace C q V (μ - C.toWeight β) := by
  classical
  induction n with
  | zero =>
    refine le_trans ?_ (le_iSup₂_of_le (0 : I → ℤ) ⟨le_rfl, by simp⟩ le_rfl)
    show Submodule.span ℂ {v} ≤ _
    rw [Submodule.span_singleton_le_iff_mem, C.toWeight_zero, sub_zero]
    exact hv
  | succ n ih =>
    refine (loopAction C q V hc hq).lowered_le fun j l u hu => ?_
    refine (iSup₂_le fun β hβ => ?_ : (⨆ (β : I → ℤ) (_ : 0 ≤ β ∧ ∑ j, β j = n),
      weightSpace C q V (μ - C.toWeight β)) ≤ (⨆ (β : I → ℤ) (_ : 0 ≤ β ∧ ∑ j, β j = (n + 1 : ℕ)),
        weightSpace C q V (μ - C.toWeight β)).comap ((loopAction C q V hc hq).xMinus j l)) (ih hu)
    intro w hw
    refine Submodule.mem_iSup_of_mem (β + Pi.single j 1) (Submodule.mem_iSup_of_mem ⟨?_, ?_⟩ ?_)
    · exact add_nonneg hβ.1 (Pi.single_nonneg.2 zero_le_one)
    · simp [Pi.add_apply, Finset.sum_add_distrib, hβ.2]
    · rw [C.toWeight_add, C.toWeight_single, ← sub_sub]
      exact x_smul_mem_weightSpace hw j l

omit [Fintype I] [FiniteDimensional ℂ V] in
/-- If every lowering mode at the highest vector is a combination of the zero modes, the quadratic
relation puts the words of length `n + 1` into a window of width `2 n + 1`. -/
theorem layer_succ_le_window (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) {v : V}
    (h : ∀ j l, x C q (-1) j l • v ∈
      Submodule.span ℂ (Set.range fun p : I => x C q (-1) p 0 • v)) (n : ℕ) :
    (loopAction C q V hc hq).layer v (n + 1) ≤
      ⨆ p : I × Finset.Icc (-(n : ℤ)) n,
        ((loopAction C q V hc hq).layer v n).map ((loopAction C q V hc hq).xMinus p.1 p.2) := by
  set A := loopAction C q V hc hq
  induction n with
  | zero =>
    refine A.lowered_le fun j l u hu => ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul]
    refine Submodule.smul_mem _ _ ((Submodule.span_le.2 ?_) (h j l))
    rintro _ ⟨p, rfl⟩
    exact Submodule.mem_iSup_of_mem (p, ⟨0, by simp⟩)
      ⟨v, Submodule.mem_span_singleton_self v, rfl⟩
  | succ n ih =>
    set M := ⨆ p : I × Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ),
      (A.layer v (n + 1)).map (A.xMinus p.1 p.2)
    have hwin : ∀ (j : I) (l : ℤ), -((n + 1 : ℕ) : ℤ) ≤ l → l ≤ (n + 1 : ℕ) →
        ∀ z ∈ A.layer v (n + 1), A.xMinus j l z ∈ M := fun j l h1 h2 z hz =>
      le_iSup (fun p : I × Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) =>
        (A.layer v (n + 1)).map (A.xMinus p.1 p.2)) (j, ⟨l, Finset.mem_Icc.2 ⟨h1, h2⟩⟩)
        (Submodule.mem_map_of_mem hz)
    have key : ∀ (r : ℤ) (i : I) (z : V), z ∈ A.layer v (n + 1) → A.xMinus i r z ∈ M := by
      intro r
      induction r using Int.induction_on with
      | zero => exact fun i z hz => hwin i 0 (by omega) (by omega) z hz
      | succ r ihr =>
        intro i z hz
        refine (iSup_le fun p => ?_ : _ ≤ M.comap (A.xMinus i ((r : ℤ) + 1))) (ih hz)
        rintro _ ⟨u, hu, rfl⟩
        have hp := Finset.mem_Icc.1 p.2.2
        obtain ⟨c, -, hex⟩ := xMinus_exchange (C := C) (q := q) (V := V) i p.1 r p.2
        have he := hex u
        rw [sub_eq_iff_eq_add] at he
        show x C q (-1) i ((r : ℤ) + 1) • x C q (-1) p.1 p.2 • u ∈ M
        rw [he]
        exact add_mem (sub_mem (Submodule.smul_mem _ _ (ihr i _ (A.xMinus_mem_lowered hu _ _)))
          (hwin _ _ (by omega) (by omega) _ (A.xMinus_mem_lowered hu _ _)))
          (Submodule.smul_mem _ _ (hwin _ _ (by omega) (by omega) _ (A.xMinus_mem_lowered hu _ _)))
      | pred r ihr =>
        intro i z hz
        refine (iSup_le fun p => ?_ : _ ≤ M.comap (A.xMinus i (-(r : ℤ) - 1))) (ih hz)
        rintro _ ⟨u, hu, rfl⟩
        have hp := Finset.mem_Icc.1 p.2.2
        obtain ⟨c, hc0, hex⟩ := xMinus_exchange (C := C) (q := q) (V := V) i p.1 (-(r : ℤ) - 1)
          ((p.2 : ℤ) - 1)
        have he := hex u
        rw [sub_add_cancel, sub_add_cancel, eq_sub_iff_add_eq] at he
        show x C q (-1) i (-(r : ℤ) - 1) • x C q (-1) p.1 p.2 • u ∈ M
        refine (Submodule.smul_mem_iff _ hc0).1 ?_
        rw [← he]
        exact add_mem (sub_mem (ihr i _ (A.xMinus_mem_lowered hu _ _)) (Submodule.smul_mem _ _
          (hwin _ _ (by omega) (by omega) _ (A.xMinus_mem_lowered hu _ _))))
          (hwin _ _ (by omega) (by omega) _ (A.xMinus_mem_lowered hu _ _))
    exact A.lowered_le fun j l z hz => key l j z hz

/-- The words of a length span a space of dimension bounded by the window. -/
theorem finrank_layer_le (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) {v : V}
    (h : ∀ j l, x C q (-1) j l • v ∈
      Submodule.span ℂ (Set.range fun p : I => x C q (-1) p 0 • v)) (n : ℕ) :
    finrank ℂ ((loopAction C q V hc hq).layer v n) ≤
      ∏ m ∈ Finset.range n, Fintype.card I * (2 * m + 1) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty]
    show finrank ℂ (Submodule.span ℂ ({v} : Set V)) ≤ 1
    exact (finrank_span_le_card ({v} : Set V)).trans (by simp)
  | succ n ih =>
    rw [Finset.prod_range_succ]
    refine (Submodule.finrank_mono (layer_succ_le_window hc hq h n)).trans ?_
    have hsup : ∀ {ι : Type _} (s : Finset ι) (N : ι → Submodule ℂ V) (b : ℕ),
        (∀ p, finrank ℂ (N p) ≤ b) → finrank ℂ (s.sup N : Submodule ℂ V) ≤ s.card * b := by
      intro ι s N b hb
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ihs =>
        rw [Finset.sup_insert, Finset.card_insert_of_notMem hp, add_one_mul, add_comm]
        exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add (hb p) ihs)
    rw [← Finset.sup_univ_eq_iSup]
    refine (hsup _ _ _ fun p => (Submodule.finrank_map_le _ _).trans ih).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Int.card_Icc,
      show ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 by omega]
    ring

/-- **The weight spaces below a highest vector.** If the lowering modes at the highest vector are
combinations of the zero modes, the weights are below the highest and each weight space is bounded
by the window of its depth. -/
theorem finrank_weightSpace_le_of_span (h1 : IsTypeOne C q V) (hq : ¬ IsOfFinOrder q)
    [IsSimpleModule (QuantumAffine C q) V] (hC : C.IsFiniteType) {v : V} (hne : v ≠ 0)
    (hplus : ∀ j l, x C q 1 j l • v = 0) {p : CartanIndex I → ℂ}
    (hp : ∀ y, (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).cartan y v = p y • v)
    {μ : I → ℤ} (hv : v ∈ weightSpace C q V μ) :
    (∀ y, (∀ β, 0 ≤ β → y ≠ μ - C.toWeight β) → weightSpace C q V y = ⊥) ∧
      finrank ℂ (weightSpace C q V μ) = 1 ∧
        ((∀ j l, x C q (-1) j l • v ∈
          Submodule.span ℂ (Set.range fun r : I => x C q (-1) r 0 • v)) →
          ∀ β, 0 ≤ β → finrank ℂ (weightSpace C q V (μ - C.toWeight β)) ≤
            ∏ m ∈ Finset.range (∑ j, β j).toNat, Fintype.card I * (2 * m + 1)) := by
  classical
  have hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V h1.1 hq'
  have hd : ∀ i, (q : ℂ) ^ C.d i - ((q : ℂ) ^ C.d i)⁻¹ ≠ 0 := fun i =>
    sub_inv_pow_ne_zero hq (C.d_pos i)
  have htop := A.iSup_layer_eq_top hd hp hplus hne (isSimple_loopAction h1.1 hq')
  have hind := iSupIndep_weightSpace (V := V) fun i h => hq (h.of_pow (C.d_pos i).ne')
  -- the spaces of the other depths together with one layer span everything
  have hdec : ∀ y : I → ℤ, ∀ n : ℕ, (∀ β, 0 ≤ β → y = μ - C.toWeight β → ∑ j, β j = n) →
      finrank ℂ (weightSpace C q V y) ≤ finrank ℂ (A.layer v n) := by
    intro y n hn
    set W := ⨆ (z : I → ℤ) (_ : z ≠ y), weightSpace C q V z
    have hcover : (⊤ : Submodule ℂ V) ≤ A.layer v n ⊔ W := by
      rw [← htop]
      refine iSup_le fun m => ?_
      rcases eq_or_ne m n with rfl | hm
      · exact le_sup_left
      · refine le_trans (layer_le_iSup_weightSpace h1.1 hq' hv m) (le_trans ?_ le_sup_right)
        refine iSup₂_le fun β hβ => le_iSup₂_of_le (μ - C.toWeight β) (fun he => hm ?_) le_rfl
        have := hn β hβ.1 he.symm
        omega
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (weightSpace C q V y) W
    rw [disjoint_iff.1 (hind y), finrank_bot, add_zero] at h2
    have h3 := Submodule.finrank_add_le_finrank_add_finrank (A.layer v n) W
    have h4 := Submodule.finrank_mono hcover
    have h5 := Submodule.finrank_le (weightSpace C q V y ⊔ W)
    rw [finrank_top] at h4
    omega
  refine ⟨fun y hy => ?_, ?_, fun h β hβ => ?_⟩
  · have hbound : ⨆ m, A.layer v m ≤ ⨆ (z : I → ℤ) (_ : z ≠ y), weightSpace C q V z :=
      iSup_le fun m => (layer_le_iSup_weightSpace h1.1 hq' hv m).trans
        (iSup₂_le fun β hβ => le_iSup₂_of_le _ (hy β hβ.1).symm le_rfl)
    rw [htop] at hbound
    exact eq_bot_iff.2 fun z hz =>
      (Submodule.mem_bot ℂ).2 (Submodule.disjoint_def.1 (hind y) z hz (hbound trivial))
  · refine le_antisymm ((hdec μ 0 fun β hβ he => ?_).trans ?_) ?_
    · have h0 : β = 0 := hC.toWeight_injective (by
        rw [C.toWeight_zero]
        exact sub_eq_self.1 he.symm)
      simp [h0]
    · exact (finrank_span_singleton hne).le
    · exact Submodule.one_le_finrank_iff.2 fun hbot => hne ((Submodule.mem_bot ℂ).1 (hbot ▸ hv))
  · refine (hdec _ (∑ j, β j).toNat fun γ hγ he => ?_).trans (finrank_layer_le h1.1 hq' h _)
    rw [hC.toWeight_injective (sub_right_injective he).symm,
      Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ => hβ j)]

omit [Fintype I] [FiniteDimensional ℂ V] in
/-- The coefficients of a series that a linear polynomial turns into a linear polynomial. -/
theorem coeff_of_mul_linear {Ψ : PowerSeries ℂ} {s t e f : ℂ}
    (h : Ψ * ((Polynomial.C s + Polynomial.C t * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) =
      ((Polynomial.C e + Polynomial.C f * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ)) :
    s * PowerSeries.coeff 0 Ψ = e ∧
      s * PowerSeries.coeff 1 Ψ + t * PowerSeries.coeff 0 Ψ = f ∧
        ∀ n, s * PowerSeries.coeff (n + 2) Ψ + t * PowerSeries.coeff (n + 1) Ψ = 0 := by
  rw [Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X,
    mul_add, ← mul_assoc] at h
  have hn := fun n => congrArg (PowerSeries.coeff n) h
  simp only [map_add] at hn
  refine ⟨?_, ?_, fun n => ?_⟩
  · have := hn 0
    simp [mul_comm] at this
    simpa [mul_comm] using this
  · have := hn 1
    simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_C] at this
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    linear_combination this
  · have := hn (n + 2)
    simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C] at this
    linear_combination this

/-- **The lowering modes at the highest vector of a Kirillov–Reshetikhin module** are combinations
of its zero modes. -/
theorem x_smul_mem_span_of_kr [IsSimpleModule (QuantumAffine C q) V] [DecidableEq I]
    (h1 : IsTypeOne C q V) (hq : ¬ IsOfFinOrder q) (hC : C.IsFiniteType) {i : I} {k : ℕ} {a : ℂˣ}
    {v : V} (hv : IsHighestLWeightVector C q V
      (fun j => if j = i then krPolynomial C q i k a else 1) v) (j : I) (l : ℤ) :
    x C q (-1) j l • v ∈ Submodule.span ℂ (Set.range fun p : I => x C q (-1) p 0 • v) := by
  have hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V h1.1 hq' with hA
  obtain ⟨p, hp⟩ := exists_eigen_of_isHighestLWeightVector h1.1 hq' hv
  obtain ⟨m, -, rfl⟩ := exists_dominant_of_singular h1 hq (N := ⊥)
    ⟨fun _ _ => bot_le, fun _ _ => bot_le, fun _ => bot_le⟩ (by simpa using hv.1)
    (by simpa using hv.2.2.1) (p := p) fun y => by simp [hp y]
  choose Ψ hΨ using fun j => (hv.2.2.2 j).2
  -- the value of the difference of the two series
  set ψ : I → ℤ → ℂ := fun j n => (if 0 ≤ n then PowerSeries.coeff n.toNat (Ψ j 1) else 0) -
    if n ≤ 0 then PowerSeries.coeff (-n).toNat (Ψ j (-1)) else 0 with hψ
  have hdiff : ∀ (j : I) (n : ℤ), cartanDifference A.cartan j n v = ψ j n • v := by
    intro j n
    rw [cartanDifference, LinearMap.sub_apply, hψ, sub_smul]
    congr 1 <;> split_ifs with h
    · exact (hΨ j).1 1 n.toNat
    · exact (zero_smul ℂ v).symm
    · exact (hΨ j).1 (-1) (-n).toNat
    · exact (zero_smul ℂ v).symm
  have hsingle : ∀ (c : ℂ) (j : I) (l : ℤ), (∀ n, ψ j n = c * ψ j (n - 1)) →
      x C q (-1) j l • v - c • x C q (-1) j (l - 1) • v = 0 := by
    intro c j l hrec
    set u := x C q (-1) j l • v - c • x C q (-1) j (l - 1) • v
    have hmem : ∀ t, x C q (-1) j t • v ∈ A.layer v 1 := fun t =>
      A.xMinus_mem_lowered (Submodule.mem_span_singleton_self v) j t
    have hu : u ∈ ⨆ r, A.layer v (r + 1) := le_iSup (fun r => A.layer v (r + 1)) 0
      (sub_mem (hmem l) (Submodule.smul_mem _ c (hmem _)))
    have hsing : u ∈ A.singularVectors := A.mem_singularVectors.2 fun r t => by
      have hact : ∀ s, A.xPlus r t (x C q (-1) j s • v) =
          if r = j then ((qPow C q r : ℂ) - (qPow C q r : ℂ)⁻¹)⁻¹ • (ψ r (t + s) • v) else 0 := by
        intro s
        show Algebra.lsmul ℂ ℂ V (x C q 1 r t) (Algebra.lsmul ℂ ℂ V (x C q (-1) j s) v) = _
        rw [← Module.End.mul_apply]
        split_ifs with hrj
        · subst hrj
          rw [sub_eq_iff_eq_add.1 (lsmul_x_commutator h1.1 r t s), LinearMap.add_apply,
            LinearMap.smul_apply, Module.End.mul_apply]
          rw [show Algebra.lsmul ℂ ℂ V (x C q 1 r t) v = 0 from hv.2.2.1 r t, map_zero, add_zero,
            ← hdiff r (t + s)]
          rfl
        · rw [show Algebra.lsmul ℂ ℂ V (x C q 1 r t) * Algebra.lsmul ℂ ℂ V (x C q (-1) j s) =
              Algebra.lsmul ℂ ℂ V (x C q (-1) j s) * Algebra.lsmul ℂ ℂ V (x C q 1 r t) from
              (A.commutator_ne r j t s hrj).eq, Module.End.mul_apply,
            show Algebra.lsmul ℂ ℂ V (x C q 1 r t) v = 0 from hv.2.2.1 r t, map_zero]
      show A.xPlus r t (x C q (-1) j l • v - c • x C q (-1) j (l - 1) • v) = 0
      rw [(A.xPlus r t).map_sub, (A.xPlus r t).map_smul, hact, hact]
      split_ifs with hrj
      · subst hrj
        have := hrec (t + l)
        rw [add_sub_assoc] at this
        rw [this]
        module
      · simp
    have h0 : u ∈ (⨆ r, A.layer v (r + 1)) ⊓ A.singularVectors := ⟨hu, hsing⟩
    rwa [A.iSup_layer_succ_inf_singularVectors C.cartan_diag C.cartan_nonpos C.d_pos hq
      hC.shortStrings hp hv.1 (isSimple_loopAction h1.1 hq'), Submodule.mem_bot] at h0
  -- the polynomials that are one
  have hone : ∀ j, (if j = i then krPolynomial C q i k a else 1) = 1 → ∀ n, ψ j n = 0 := by
    intro j hj n
    obtain ⟨-, h1', h2'⟩ := hΨ j
    have hr1 : (1 : Polynomial ℂ).reverse = 1 := by
      rw [← Polynomial.C_1, Polynomial.reverse_C]
    simp only [hj, Polynomial.one_comp, Polynomial.natDegree_one, pow_zero, map_one,
      hr1, Polynomial.coe_one, mul_one] at h1' h2'
    simp only [hψ, h1', h2', PowerSeries.coeff_one]
    split_ifs <;> first | omega | simp
  by_cases hj : j = i ∧ k ≠ 0
  · obtain ⟨rfl, hk⟩ := hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨-, h1', h2'⟩ := hΨ j
    simp only [if_true] at h1' h2'
    set v₀ : ℂ := (qPow C q j : ℂ) with hv₀
    have hv0 : v₀ ≠ 0 := Units.ne_zero _
    set b : ℂ := (a : ℂ) * v₀ ^ (2 * k + 1) with hb
    set b' : ℂ := (a : ℂ) * v₀⁻¹ with hb'
    set M : Polynomial ℂ := ∏ t ∈ Finset.range k,
      (1 - Polynomial.C ((a : ℂ) * v₀ ^ (2 * t + 1)) * Polynomial.X) with hM
    have hb0 : b ≠ 0 := mul_ne_zero a.ne_zero (pow_ne_zero _ hv0)
    have hb'0 : b' ≠ 0 := mul_ne_zero a.ne_zero (inv_ne_zero hv0)
    have hkr : ∀ c : ℂ, (krPolynomial C q j (k + 1) a).comp (Polynomial.C c * Polynomial.X) =
        ∏ t ∈ Finset.range (k + 1),
          (1 - Polynomial.C ((a : ℂ) * v₀ ^ (2 * t) * c) * Polynomial.X) := fun c => by
      rw [krPolynomial, Polynomial.prod_comp]
      simp [mul_assoc, hv₀]
    have hA' : (krPolynomial C q j (k + 1) a).comp (Polynomial.C v₀ * Polynomial.X) =
        M * (1 - Polynomial.C b * Polynomial.X) := by
      rw [hkr, Finset.prod_range_succ, hM]
      congr 1
      · exact Finset.prod_congr rfl fun t _ => by rw [pow_succ, mul_assoc]
      · rw [hb, pow_succ, mul_assoc]
    have hB' : (krPolynomial C q j (k + 1) a).comp
          (Polynomial.C (((qPow C q j)⁻¹ : ℂˣ) : ℂ) * Polynomial.X) =
        M * (1 - Polynomial.C b' * Polynomial.X) := by
      rw [hkr, Finset.prod_range_succ', hM, Units.val_inv_eq_inv_val, ← hv₀]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        rw [show (a : ℂ) * v₀ ^ (2 * (t + 1)) * v₀⁻¹ = (a : ℂ) * v₀ ^ (2 * t + 1) by
          rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, pow_succ v₀ (2 * t + 1)]
          field_simp]
      · simp [hb']
    have hM0 : M ≠ 0 := fun h => by
      simpa [hM, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod] using
        congrArg (Polynomial.coeff · 0) h
    have hlin : ∀ c : ℂ, c ≠ 0 →
        ((1 : Polynomial ℂ) - Polynomial.C c * Polynomial.X).reverse =
          Polynomial.C (-c) + Polynomial.C 1 * Polynomial.X := fun c hc => by
      have hd : ((1 : Polynomial ℂ) - Polynomial.C c * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
          simp [Polynomial.natDegree_C_mul_X _ hc]
      ext n
      rw [Polynomial.coeff_reverse, hd]
      rcases n with _ | _ | n
      · simp [Polynomial.revAt_le, Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.revAt_le, Polynomial.coeff_one, Polynomial.coeff_X]
      · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
        simp [Polynomial.coeff_one, Polynomial.coeff_X]
    set e : ℂ := v₀ ^ (krPolynomial C q j (k + 1) a).natDegree
    rw [hA', hB', Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, mul_left_comm,
      mul_left_comm ((Polynomial.C e : Polynomial ℂ) : PowerSeries ℂ),
      mul_right_inj' (Polynomial.coe_eq_zero_iff.not.2 hM0), ← Polynomial.coe_mul] at h1'
    have hMr : M.reverse ≠ 0 := mt Polynomial.reverse_eq_zero.1 hM0
    rw [hA', hB', Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain,
      hlin b hb0, hlin b' hb'0, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
      mul_left_comm, mul_left_comm ((Polynomial.C e : Polynomial ℂ) : PowerSeries ℂ),
      mul_right_inj' (Polynomial.coe_eq_zero_iff.not.2 hMr), ← Polynomial.coe_mul] at h2'
    have hP0 : Ψ j 1 * ((Polynomial.C 1 + Polynomial.C (-b) * Polynomial.X : Polynomial ℂ) :
        PowerSeries ℂ) = ((Polynomial.C e + Polynomial.C (-(e * b')) * Polynomial.X :
        Polynomial ℂ) : PowerSeries ℂ) := by
      convert h1' using 2 <;>
        simp [map_neg, Polynomial.C_1, Polynomial.C_mul, mul_add, sub_eq_add_neg, mul_assoc]
    have hN0 : Ψ j (-1) * ((Polynomial.C (-b) + Polynomial.C 1 * Polynomial.X : Polynomial ℂ) :
        PowerSeries ℂ) = ((Polynomial.C (-(e * b')) + Polynomial.C e * Polynomial.X :
        Polynomial ℂ) : PowerSeries ℂ) := by
      convert h2' using 2
      simp [map_neg, Polynomial.C_mul, mul_add]
    obtain ⟨hp0, hp1, hp2⟩ := coeff_of_mul_linear hP0
    obtain ⟨hn0, hn1, hn2⟩ := coeff_of_mul_linear hN0
    have hrec : ∀ n, ψ j n = b * ψ j (n - 1) := by
      intro n
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -((r : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
        simp only [hψ, if_neg (show ¬ (0 ≤ -((r : ℤ) + 1)) by omega),
          if_neg (show ¬ (0 ≤ -((r : ℤ) + 1) - 1) by omega),
          if_pos (show -((r : ℤ) + 1) ≤ 0 by omega), if_pos (show -((r : ℤ) + 1) - 1 ≤ 0 by omega),
          show (- -((r : ℤ) + 1)).toNat = r + 1 by omega,
          show (-(-((r : ℤ) + 1) - 1)).toNat = r + 2 by omega]
        linear_combination -hn2 r
      · simp [hψ]
        simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hp0 hn1 ⊢
        linear_combination hp0 - hn1
      · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = (r : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
        rcases r with - | r
        · simp [hψ]
          simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hp1 hn0 ⊢
          linear_combination hp1 - hn0
        · simp only [hψ, if_pos (show (0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) + 1 by omega),
            if_pos (show (0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) + 1 - 1 by omega),
            if_neg (show ¬ (((r + 1 : ℕ) : ℤ) + 1 ≤ 0) by omega),
            if_neg (show ¬ (((r + 1 : ℕ) : ℤ) + 1 - 1 ≤ 0) by omega),
            show (((r + 1 : ℕ) : ℤ) + 1).toNat = r + 2 by omega,
            show (((r + 1 : ℕ) : ℤ) + 1 - 1).toNat = r + 1 by omega]
          linear_combination hp2 r
    have hgen : ∀ l : ℤ, x C q (-1) j l • v = b ^ l • x C q (-1) j 0 • v := by
      intro l
      induction l using Int.induction_on with
      | zero => simp
      | succ l ih =>
        have h := hsingle b j ((l : ℤ) + 1) hrec
        rw [sub_eq_zero, add_sub_cancel_right, ih, smul_smul] at h
        rw [h, zpow_add_one₀ hb0, mul_comm]
      | pred l ih =>
        have h := hsingle b j (-(l : ℤ)) hrec
        rw [sub_eq_zero, ih] at h
        rw [zpow_sub_one₀ hb0, mul_comm, mul_smul, h, smul_smul, inv_mul_cancel₀ hb0, one_smul]
    rw [hgen l]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have hpoly : (if j = i then krPolynomial C q i k a else 1) = 1 := by
      split_ifs with hji
      · rw [not_and, not_not] at hj
        simp [hj hji, krPolynomial]
      · rfl
    have h := hsingle 0 j l fun n => by rw [hone j hpoly, zero_mul]
    rw [zero_smul, sub_zero] at h
    rw [h]
    exact zero_mem _

/-- **The weight spaces of a Kirillov–Reshetikhin module**: the weights are below the highest one,
which has multiplicity one, and the multiplicities at a fixed depth are bounded independently of
the module. -/
theorem finrank_weightSpace_le [DecidableEq I] (hq : ¬ IsOfFinOrder q) (hC : C.IsFiniteType)
    {i : I} {k : ℕ} {a : ℂˣ} (hV : IsKirillovReshetikhin C q V i k a) :
    (∀ y, (∀ β, 0 ≤ β → y ≠ Pi.single i (k : ℤ) - C.toWeight β) → weightSpace C q V y = ⊥) ∧
      finrank ℂ (weightSpace C q V (Pi.single i (k : ℤ))) = 1 ∧
        ∀ β, 0 ≤ β → finrank ℂ (weightSpace C q V (Pi.single i (k : ℤ) - C.toWeight β)) ≤
          ∏ m ∈ Finset.range (∑ j, β j).toNat, Fintype.card I * (2 * m + 1) := by
  obtain ⟨-, h1, hs, v, hv⟩ := hV
  have hv' : IsHighestLWeightVector C q V (fun j => if j = i then krPolynomial C q i k a else 1) v := by
    convert hv
  obtain ⟨p, hp⟩ := exists_eigen_of_isHighestLWeightVector h1.1 (qPow_sub_inv_ne_zero hq) hv'
  have hw : v ∈ weightSpace C q V (Pi.single i (k : ℤ)) := by
    intro j
    obtain ⟨hP0, Ψ, hΨ, hΨ1, -⟩ := hv'.2.2.2 j
    have h0 := congrArg PowerSeries.constantCoeff hΨ1
    simp only [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff, pow_zero, mul_one, hP0] at h0
    have := hΨ 1 0
    rw [Nat.cast_zero, mul_zero, phi_zero, h0] at this
    rw [this, ← zpow_natCast]
    congr 1
    rw [Units.val_zpow_eq_zpow_val]
    congr 1
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, Pi.single_eq_same, krPolynomial, Polynomial.natDegree_prod]
      · rw [Finset.sum_congr rfl fun t _ => show _ = 1 from ?_, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_one]
        have hd := Polynomial.natDegree_C_mul_X (R := ℂ) _ (Units.ne_zero (a * qPow C q j ^ (2 * t)))
        rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt, hd]
        rw [hd, Polynomial.natDegree_one]
        exact one_pos
      · intro t _ h
        simpa using congrArg (Polynomial.coeff · 0) h
    · simp [hji]
  have hb := finrank_weightSpace_le_of_span h1 hq hC hv'.1 hv'.2.2.1 hp hw
  exact ⟨hb.1, hb.2.1, hb.2.2 (x_smul_mem_span_of_kr h1 hq hC hv')⟩

end QuantumGroup.QuantumAffine
