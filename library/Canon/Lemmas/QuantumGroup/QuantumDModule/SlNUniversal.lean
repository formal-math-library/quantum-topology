/-
The standard ribbon structure of `U_t(sl_N)` is that of the universal R-matrix.
-/
import Canon.Hopf.FDRep.Braided
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNUnique
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The standard ribbon structure and the universal R-matrix

The universal R-matrix of `U_t(sl_N)` is `R = t ^ (H ⊗ H) Θ`, where `Θ - 1` is a sum of tensors of
words in the `E_i` with words in the `F_i`, and its ribbon element is `(K_{2ρ})⁻¹ u`, with `u` the
Drinfeld element. For `q` no root of unity these formulas give the standard ribbon structure.

## Main definitions

* `QuantumGroup.Uq.wordTensors`: the tensors of words in the `E_i` with words in the `F_i`.
* `QuantumGroup.SlN.IsCartanPart`: the operator `t ^ (H ⊗ H)`.

## Main results

* `QuantumGroup.Uq.exists_mul_legQuasi`: the inverse of the quasi-R-matrix as such a sum.
* `QuantumGroup.SlN.isStandard_iff_universal`: the comparison.
-/

open TensorProduct

universe u

noncomputable section

namespace QuantumGroup

namespace Uq

variable {I Λ k : Type*} [AddCommGroup Λ] [Field k] (q : kˣ) {C : CartanDatum I}
  (R : LatticeDatum C Λ)

/-- The span in `U ⊗ U` of the tensors `E_{i₁} ⋯ E_{iₙ} ⊗ F_{j₁} ⋯ F_{jₙ}`, where `j₁, …, jₙ` is a
rearrangement of `i₁, …, iₙ`. -/
def wordTensors (n : ℕ) : Submodule k (Uq k q R ⊗[k] Uq k q R) :=
  Submodule.span k {t | ∃ v w : List I, v.length = n ∧ v.Perm w ∧
    t = (v.map (E k q R)).prod ⊗ₜ[k] (w.map (F k q R)).prod}

variable {q R}

/-- The word tensors multiply. -/
theorem mul_mem_wordTensors {a b : ℕ} {s t : Uq k q R ⊗[k] Uq k q R} (hs : s ∈ wordTensors q R a)
    (ht : t ∈ wordTensors q R b) : s * t ∈ wordTensors q R (a + b) := by
  have h := Submodule.mul_mem_mul hs ht
  rw [wordTensors, wordTensors, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨v, w, hv, hvw, rfl⟩, _, ⟨v', w', hv', hvw', rfl⟩, rfl⟩
  exact ⟨v ++ v', w ++ w', by simp [hv, hv'], hvw.append hvw', by simp⟩

variable [Fintype I] [DecidableEq I]

/-- The parts of the quasi-R-matrix are made of word tensors. -/
theorem legQuasi_mem_wordTensors (n : ℕ) :
    legQuasi (Algebra.TensorProduct.includeLeft : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R)
      Algebra.TensorProduct.includeRight n ∈ wordTensors q R n := by
  have key {ν : Multiset I} (hν : ν.card = n) {x y : List I →₀ k} (hx : x ∈ Words.wt k ν)
      (hy : y ∈ Words.wt k ν) : Words.evalRev (fun i => E k q R i ⊗ₜ[k] (1 : Uq k q R)) x *
        Words.evalRev (fun i => (1 : Uq k q R) ⊗ₜ[k] F k q R i) y ∈ wordTensors q R n := by
    rw [Words.evalRev_tmul_one, Words.evalRev_one_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
    refine (Words.wt_le_comap ((TensorProduct.mk k _ _).flip _ ∘ₗ Words.evalRev (E k q R))
      (wordTensors q R n) ν fun v hv => ?_) hx
    refine (Words.wt_le_comap (TensorProduct.mk k _ _ _ ∘ₗ Words.evalRev (F k q R))
      (wordTensors q R n) ν fun w hw => ?_) hy
    refine Submodule.subset_span ⟨v.reverse, w.reverse, by simp [← hν, ← hv], ?_, by simp⟩
    exact (v.reverse_perm.trans (Multiset.coe_eq_coe.1 (hv.trans hw.symm))).trans
      w.reverse_perm.symm
  refine Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ => ?_)
  have hb := (Words.exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec
  exact key (Words.mem_level.1 hν) (hb.mem s) (hb.mem' s)

/-- **The inverse of the quasi-R-matrix** is made of word tensors as well. -/
theorem exists_mul_legQuasi : ∃ Θ : ℕ → Uq k q R ⊗[k] Uq k q R, Θ 0 = 1 ∧
    (∀ n, Θ n ∈ wordTensors q R n) ∧ ∀ n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      legQuasi Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight p.1 * Θ p.2 =
        if n = 0 then 1 else 0 := by
  set A : PowerSeries (Uq k q R ⊗[k] Uq k q R) := PowerSeries.mk fun n =>
    legQuasi Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight n with hA
  have h1 : PowerSeries.constantCoeff A = ((1 : (Uq k q R ⊗[k] Uq k q R)ˣ) : _) := by
    simp [hA, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine ⟨fun n => PowerSeries.coeff n (PowerSeries.invOfUnit A 1), by simp, fun n => ?_,
    fun n => ?_⟩
  · induction n using Nat.strong_induction_on with | _ n ih => ?_
    dsimp only at ih ⊢
    rw [PowerSeries.coeff_invOfUnit]
    split_ifs with hn
    · exact Submodule.subset_span ⟨[], [], by simp [hn, Algebra.TensorProduct.one_def]⟩
    · simp only [inv_one, Units.val_one, neg_mul, one_mul]
      refine neg_mem (Submodule.sum_mem _ fun p hp => ?_)
      split_ifs with hp'
      · rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, hA, PowerSeries.coeff_mk]
        exact mul_mem_wordTensors (legQuasi_mem_wordTensors _) (ih _ hp')
      · exact zero_mem _
  · have h := congrArg (PowerSeries.coeff n) (PowerSeries.mul_invOfUnit A 1 h1)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
    simpa [hA] using h

end Uq

namespace SlN

variable {k : Type u} [Field k] {m : ℕ} {q : kˣ}

variable (m q) in
/-- The operator `t ^ (H ⊗ H)` on a tensor product of modules: it multiplies the product of two
weight vectors of weights `x` and `y` by `t ^ (x, y) = q ^ (N (x, y))`. -/
def IsCartanPart (V W : Hopf.FDRep k (Algebra m (q ^ (m + 1))))
    (D : Module.End k (V.V ⊗[k] W.V)) : Prop :=
  ∀ x y v w, IsWeightVector m q V x v → IsWeightVector m q W y w →
    D (v ⊗ₜ[k] w) = ((q ^ form m x y : kˣ) : k) • v ⊗ₜ[k] w

/-- Word tensors of great length act by zero. -/
private theorem tensorAction_eq_zero {V W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} {N n : ℕ}
    (hN : ∀ w : List (Fin m), N ≤ w.length →
      (w.map fun i => V.ρ (CartanDatum.simplyConnectedQuantumGroup.E _ k _ i)).prod = 0)
    (hn : N ≤ n) {t : Algebra m (q ^ (m + 1)) ⊗[k] Algebra m (q ^ (m + 1))}
    (ht : t ∈ Uq.wordTensors _ _ n) : Hopf.FDRep.tensorAction V W t = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Hopf.FDRep.tensorAction V W).toLinearMap)).2 ?_ ht
  rintro _ ⟨v, w, hv, -, rfl⟩
  have h := hN v (hv ▸ hn)
  refine TensorProduct.ext' fun x y => ?_
  change V.ρ (v.map (Uq.E k _ _)).prod x ⊗ₜ[k] _ = _
  rw [map_list_prod, List.map_map, show (v.map (V.ρ ∘ Uq.E k _ _)).prod = 0 from h]
  simp

/-- A product of operators that kill a vector kills it. -/
private theorem list_prod_apply_eq_zero {M : Type*} [AddCommGroup M] [Module k M] {v : M} :
    ∀ {l : List (Module.End k M)}, (∀ f ∈ l, f v = 0) → l ≠ [] → l.prod v = 0
  | [], _, h => absurd rfl h
  | [f], hf, _ => by simpa using hf f (by simp)
  | f :: g :: l, hf, _ => by
    rw [List.prod_cons, Module.End.mul_apply, list_prod_apply_eq_zero (l := g :: l)
      (fun a ha => hf a (List.mem_cons_of_mem f ha)) (by simp), map_zero]

/-- The word tensors of positive length kill the products with a highest weight vector on the left
or a lowest weight vector on the right. -/
private theorem tensorAction_apply_eq_zero {V W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} {n : ℕ}
    (hn : n ≠ 0) {t : Algebra m (q ^ (m + 1)) ⊗[k] Algebra m (q ^ (m + 1))}
    (ht : t ∈ Uq.wordTensors _ _ n) {v : V.V} {w : W.V}
    (h : (∀ i, V.ρ (CartanDatum.simplyConnectedQuantumGroup.E _ k _ i) v = 0) ∨
      ∀ i, W.ρ (CartanDatum.simplyConnectedQuantumGroup.F _ k _ i) w = 0) :
    Hopf.FDRep.tensorAction V W t (v ⊗ₜ w) = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker ((LinearMap.applyₗ (R := k) (v ⊗ₜ[k] w)) ∘ₗ
    (Hopf.FDRep.tensorAction V W).toLinearMap))).2 ?_ ht
  rintro _ ⟨a, b, ha, hab, rfl⟩
  change V.ρ (a.map (Uq.E k _ _)).prod v ⊗ₜ[k] W.ρ (b.map (Uq.F k _ _)).prod w = 0
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  rcases h with h | h
  · rw [list_prod_apply_eq_zero (v := v), TensorProduct.zero_tmul]
    · simpa using fun i _ => h i
    · exact fun h => hn (by rw [← ha, List.map_eq_nil_iff.1 h, List.length_nil])
  · rw [list_prod_apply_eq_zero (v := w), TensorProduct.tmul_zero]
    · simpa using fun i _ => h i
    · exact fun h => hn (by rw [← ha, hab.length_eq, List.map_eq_nil_iff.1 h, List.length_nil])

/-- The R-matrix of the L-operators on two modules of type 1 is `t ^ (H ⊗ H) Θ`. -/
private theorem exists_actOn_lPlusUnit (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    ∃ Θ : ℕ → Algebra m (q ^ (m + 1)) ⊗[k] Algebra m (q ^ (m + 1)), Θ 0 = 1 ∧
      (∀ n, Θ n ∈ Uq.wordTensors _ _ n) ∧ ∀ V W (hV : IsTypeOne m q V), ∃ D,
        IsCartanPart m q V W D ∧ Hopf.actOn k V.V _ W.ρ
          (lPlusUnit hgen hV : Module.End k V.V ⊗[k] Algebra m (q ^ (m + 1))) =
            D * ∑ᶠ n, Hopf.FDRep.tensorAction V W (Θ n) := by
  have hC := CartanDatum.isFiniteType_typeA m
  have hq := pow_ne_one (m := m) hgen
  have hχ := isTorusForm_torusForm (m := m) hgen
  obtain ⟨Θ, h0, hΘ, hmul⟩ := Uq.exists_mul_legQuasi (k := k) (q := q ^ (m + 1))
    (R := (CartanDatum.typeA m).weightDatum)
  refine ⟨Θ, h0, hΘ, fun V W hV => ⟨Hopf.actOn k V.V _ W.ρ
    (Uq.torusFactor hχ ((isTypeOne_iff V).1 hV)), fun x y v w hv hw => ?_, ?_⟩⟩
  · refine (Uq.endTensor_map_torusElement hχ ((isTypeOne_iff V).1 hV) W.ρ _
      ((isWeightVector_iff V x v).1 hv) w).trans ?_
    rw [← TensorProduct.tmul_smul]
    exact congrArg (v ⊗ₜ[k] ·) (hw x)
  · obtain ⟨N, hN⟩ := Uq.exists_word_bound hC hq V.ρ
    have hcomm (x y) : Commute ((Hopf.actOn k V.V _ W.ρ).comp (Uq.leftLeg V.ρ) x)
        ((Hopf.actOn k V.V _ W.ρ).comp Algebra.TensorProduct.includeRight y) :=
      (Uq.commute_leftLeg V.ρ x y).map (Hopf.actOn k V.V _ W.ρ)
    have hA (n : ℕ) : Uq.legQuasi ((Hopf.actOn k V.V _ W.ρ).comp (Uq.leftLeg V.ρ))
        ((Hopf.actOn k V.V _ W.ρ).comp Algebra.TensorProduct.includeRight) n =
          Hopf.FDRep.tensorAction V W (Uq.legQuasi Algebra.TensorProduct.includeLeft
            Algebra.TensorProduct.includeRight n) := by
      refine Eq.trans ?_ (Words.map_quasiLevel (Hopf.FDRep.tensorAction V W) _ _ n).symm
      refine congrArg (Words.quasiLevel _ _ _ · n) (funext fun i => ?_)
      exact congrArg (fun f : Module.End k V.V => Module.endTensorEndAlgHom (R := k) (S := k)
        (A := k) (f ⊗ₜ[k] W.ρ (Uq.F k _ _ i))) (map_one V.ρ).symm
    have hE (w : List (Fin m)) (hw : N ≤ w.length) : (w.map fun i =>
        (Hopf.actOn k V.V _ W.ρ).comp (Uq.leftLeg V.ρ) (Uq.E k _ _ i)).prod = 0 := by
      have h := congrArg ((Hopf.actOn k V.V _ W.ρ).comp Algebra.TensorProduct.includeLeft)
        (hN w hw).1
      rwa [map_list_prod, List.map_map, map_zero] at h
    have h : Uq.legQuasiSum ((Hopf.actOn k V.V _ W.ρ).comp (Uq.leftLeg V.ρ))
        ((Hopf.actOn k V.V _ W.ρ).comp Algebra.TensorProduct.includeRight) *
          ∑ᶠ n, Hopf.FDRep.tensorAction V W (Θ n) = 1 := by
      rw [Uq.legQuasiSum, ← finsum_eq_finsum_mul_finsum (N := N)
        (c := fun n => if n = 0 then 1 else 0) (fun n hn => Uq.legQuasi_eq_zero hcomm hE hn)
        (fun n hn => tensorAction_eq_zero (fun w hw => (hN w hw).1) hn (hΘ n)) (fun n => ?_),
        finsum_eq_single _ 0 fun n hn => if_neg hn, if_pos rfl]
      simp only [hA, ← map_mul, ← map_sum, hmul]
      split_ifs <;> simp
    refine (Uq.map_legRMatrix hC hq (Uq.commute_leftLeg V.ρ)
      (Uq.exists_isLegNilpotent hC hq V.ρ).choose_spec.1 (Hopf.actOn k V.V _ W.ρ)).trans
        (congrArg (_ * ·) ?_)
    rw [← Ring.inverse_mul_cancel_left _ (∑ᶠ n, Hopf.FDRep.tensorAction V W (Θ n))
      (Uq.isUnit_legQuasiSum hcomm hE), h, mul_one]

/-- An operator `t ^ (H ⊗ H) Θ` has the values of the standard R-matrix on the extreme vectors. -/
private theorem hasStandardRMatrix_of_cartanPart (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    {V W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} (hV : IsTypeOne m q V) (hW : IsTypeOne m q W)
    {D : Module.End k (V.V ⊗[k] W.V)} (hD : IsCartanPart m q V W D)
    {Θ : ℕ → Algebra m (q ^ (m + 1)) ⊗[k] Algebra m (q ^ (m + 1))} (h0 : Θ 0 = 1)
    (hΘ : ∀ n, Θ n ∈ Uq.wordTensors _ _ n) :
    HasStandardRMatrix m q V W (D * ∑ᶠ n, Hopf.FDRep.tensorAction V W (Θ n)) := by
  obtain ⟨N, hN⟩ := Uq.exists_word_bound (CartanDatum.isFiniteType_typeA m)
    (pow_ne_one (m := m) hgen) V.ρ
  have key {v : V.V} {w : W.V}
      (h : (∀ i, V.ρ (CartanDatum.simplyConnectedQuantumGroup.E _ k _ i) v = 0) ∨
        ∀ i, W.ρ (CartanDatum.simplyConnectedQuantumGroup.F _ k _ i) w = 0) :
      (D * ∑ᶠ n, Hopf.FDRep.tensorAction V W (Θ n)) (v ⊗ₜ w) = D (v ⊗ₜ w) := by
    rw [Module.End.mul_apply, finsum_eq_sum_range (N := N + 1) fun n hn =>
      tensorAction_eq_zero (fun w hw => (hN w hw).1) (Nat.le_of_succ_le hn) (hΘ n),
      Finset.sum_range_succ', LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_eq_zero
        fun n _ => tensorAction_apply_eq_zero n.succ_ne_zero (hΘ _) h, zero_add, h0, map_one,
      Module.End.one_apply]
  refine fun v w => ⟨fun x hv => (key (Or.inl hv.2)).trans ?_,
    fun y hw => (key (Or.inr hw.2)).trans ?_⟩
  · refine LinearMap.congr_fun (LinearMap.ext_on hW (f := D ∘ₗ TensorProduct.mk k V.V W.V v)
      (g := TensorProduct.mk k V.V W.V v ∘ₗ W.ρ _) ?_) w
    rintro w ⟨y, hy⟩
    simp [hD x y v w hv.1 hy, hy x]
  · refine LinearMap.congr_fun (LinearMap.ext_on hV (f := D ∘ₗ (TensorProduct.mk k V.V W.V).flip w)
      (g := (TensorProduct.mk k V.V W.V).flip w ∘ₗ V.ρ _) ?_) v
    rintro v ⟨x, hx⟩
    simp [hD x y v w hx hw.1, hx y, TensorProduct.smul_tmul',
      CartanDatum.scaledWeightForm_comm _ x y]

/-- The operator `(K_{2ρ})⁻¹ u` of a module of type 1 has the values of the standard ribbon
element. -/
private theorem hasStandardRibbon_twistOp (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    {V : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} (hV : IsTypeOne m q V) :
    HasStandardRibbon m q V
      (Hopf.twistOp (CartanDatum.simplyConnectedQuantumGroup.K _ k _ fun _ => 2) V.ρ
        (lPlusUnit hgen hV : Module.End k V.V ⊗[k] Algebra m (q ^ (m + 1)))) := fun x v hv => by
  have hχ := isTorusForm_torusForm (m := m) hgen
  refine (Uq.ribbonOp_apply_of_highest (CartanDatum.isFiniteType_typeA m) (pow_ne_one hgen) hχ
    (fun _ => 2) ((isTypeOne_iff V).1 hV) ((isWeightVector_iff V x v).1 hv.1) hv.2).trans ?_
  rw [Uq.ribbonVal, ← hχ.add_right, zpow_neg]
  rfl

/-- An R-matrix with the standard values is that of the L-operators. -/
private theorem rMatrix_eq_actOn (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    {𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1)))}
    {V W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} (hV : 𝓡.category V) (hW : 𝓡.category W)
    (hV' : IsTypeOne m q V) (h : HasStandardRMatrix m q V W (𝓡.rMatrix V W hV hW)) :
    (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) = Hopf.actOn k V.V _ W.ρ
      (lPlusUnit hgen hV' : Module.End k V.V ⊗[k] Algebra m (q ^ (m + 1))) := by
  have hC := CartanDatum.isFiniteType_typeA m
  have hq := pow_ne_one (m := m) hgen
  have hχ := isTorusForm_torusForm (m := m) hgen
  refine Uq.eq_of_tmul_highest hC hq hχ (μ := fun _ => 2) (fun i => ?_) ((isTypeOne_iff V).1 hV')
    (𝓡.rMatrix_comul V W hV hW) (fun x => Hopf.RibbonCompletion.actOn_mul_tensorRep
      (Uq.lPlusOp_mul_comul hC hq hχ _ x) W) fun x v hv hE w => ?_
  · simp [CartanDatum.weightDatum, LatticeDatum.weightLattice, mul_comm]
  · have hv' : IsHighestVector m q V x v := ⟨(isWeightVector_iff V x v).2 hv, hE⟩
    refine ((h v w).1 x hv').trans ?_
    refine Eq.trans ?_ (Hopf.RibbonCompletion.actOn_apply_tmul W.ρ _ v w).symm
    rw [rTensor_applyₗ_lPlusUnit hgen _ hv'.1 hv'.2]
    rfl

/-- A central operator with the values of the standard ribbon element is `(K_{2ρ})⁻¹ u`. -/
private theorem eq_twistOp (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    {V : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} (hV : IsTypeOne m q V) {ν : Module.End k V.V}
    (hν : Hopf.IsRepHom V.ρ V.ρ ν) (h : HasStandardRibbon m q V ν) :
    ν = Hopf.twistOp (CartanDatum.simplyConnectedQuantumGroup.K _ k _ fun _ => 2) V.ρ
      (lPlusUnit hgen hV : Module.End k V.V ⊗[k] Algebra m (q ^ (m + 1))) := by
  have hC := CartanDatum.isFiniteType_typeA m
  have hq := pow_ne_one (m := m) hgen
  have hχ := isTorusForm_torusForm (m := m) hgen
  have hμ (i) : (CartanDatum.typeA m).weightDatum.pairing i (fun _ => 2) =
      2 * ((CartanDatum.typeA m).d i : ℤ) := by
    simp [CartanDatum.weightDatum, LatticeDatum.weightLattice, mul_comm]
  have hV' := (isTypeOne_iff V).1 hV
  have hν' := Uq.isRepHom_ribbonOp hC hq hχ _ hμ hV'
  refine LinearMap.ext fun v => LinearMap.mem_eqLocus.1 ((Uq.wordSpan_highest_eq_top hC hq hχ hμ
    hV').ge.trans (Submodule.span_le.2 ?_) trivial)
  rintro _ ⟨w, v, ⟨x, hx, hE⟩, rfl⟩
  have hv : IsHighestVector m q V x v := ⟨(isWeightVector_iff V x v).2 hx, hE⟩
  refine LinearMap.mem_eqLocus.2 (Eq.trans ?_ (hν'.apply _ v).symm)
  rw [hν.apply, h x v hv]
  exact congrArg (V.ρ _) (hasStandardRibbon_twistOp hgen hV x v hv).symm

/-- **The standard ribbon structure is that of the universal R-matrix** when `q` is no root of
unity: `R` acts on the modules of type 1 as `t ^ (H ⊗ H) Θ`, for a sum `Θ = 1 + Θ₁ + Θ₂ + ⋯` of
tensors of words in the `E_i` with words in the `F_i`, and the ribbon element as `(K_{2ρ})⁻¹ u`,
for the Drinfeld element `u` of `R`. -/
theorem isStandard_iff_universal (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    (𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1)))) :
    IsStandard m q 𝓡 ↔ (∀ W, 𝓡.category W ↔ IsTypeOne m q W) ∧
      (∃ Θ : ℕ → Algebra m (q ^ (m + 1)) ⊗[k] Algebra m (q ^ (m + 1)), Θ 0 = 1 ∧
        (∀ n, Θ n ∈ Uq.wordTensors _ _ n) ∧ ∀ V W hV hW, ∃ D, IsCartanPart m q V W D ∧
          (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) =
            D * ∑ᶠ n, Hopf.FDRep.tensorAction V W (Θ n)) ∧
      ∀ V hV, ∃ L : Module.End k V.V ⊗[k] Algebra m (q ^ (m + 1)),
        (∀ W hW, Hopf.actOn k V.V _ W.ρ L = 𝓡.rMatrix V W hV hW) ∧
          (𝓡.ribbon V hV : Module.End k V.V) =
            Hopf.twistOp (CartanDatum.simplyConnectedQuantumGroup.K _ k _ fun _ => 2) V.ρ L := by
  refine and_congr_right fun hcat => ?_
  have hL (h : ∀ V W hV hW, HasStandardRMatrix m q V W (𝓡.rMatrix V W hV hW)) (V hV)
      (L : Module.End k V.V ⊗[k] Algebra m (q ^ (m + 1)))
      (hL : ∀ W hW, Hopf.actOn k V.V _ W.ρ L = 𝓡.rMatrix V W hV hW) :
      L = lPlusUnit hgen ((hcat V).1 hV) := by
    have hsep : 𝓡.HasEnoughModules := fun x hx =>
      FurtherTheory.RibbonCompletion.eq_zero_of_forall_isTypeOne_slN hgen
        fun W hW => hx W ((hcat W).2 hW)
    refine hsep.ext_of_actOn fun W hW => ?_
    have e := rMatrix_eq_actOn hgen hV hW ((hcat V).1 hV) (h V W hV hW)
    exact (hL W hW).trans e
  constructor
  · rintro ⟨h, hν⟩
    obtain ⟨Θ, h0, hΘ, hD⟩ := exists_actOn_lPlusUnit (m := m) hgen
    have hR (V W hV hW) := rMatrix_eq_actOn hgen hV hW ((hcat V).1 hV) (h V W hV hW)
    refine ⟨⟨Θ, h0, hΘ, fun V W hV hW => ?_⟩, fun V hV => ⟨lPlusUnit hgen ((hcat V).1 hV),
      fun W hW => (hR V W hV hW).symm,
      eq_twistOp hgen ((hcat V).1 hV) (𝓡.ribbon_isRepHom V hV) (hν V hV)⟩⟩
    obtain ⟨D, hD, e⟩ := hD V W ((hcat V).1 hV)
    exact ⟨D, hD, (hR V W hV hW).trans e⟩
  · rintro ⟨⟨Θ, h0, hΘ, h⟩, hν⟩
    have h' (V W hV hW) : HasStandardRMatrix m q V W (𝓡.rMatrix V W hV hW) := by
      obtain ⟨D, hD, e⟩ := h V W hV hW
      exact e ▸ hasStandardRMatrix_of_cartanPart hgen ((hcat V).1 hV) ((hcat W).1 hW) hD h0 hΘ
    refine ⟨h', fun V hV => ?_⟩
    obtain ⟨L, hL', e⟩ := hν V hV
    rw [e, hL h' V hV L hL']
    exact hasStandardRibbon_twistOp hgen _

end SlN

end QuantumGroup
