/-
Jets of the right hand side of a quasilinear system along fields.
-/
import Canon.Lemmas.Parabolic.Torus.Composition
import Canon.Lemmas.Parabolic.Torus.FieldJet
import Canon.Lemmas.Parabolic.Torus.Integral

/-!
# The derivatives of the right hand side

A derivative of the right hand side is the principal part applied to that derivative, up to an
error bounded linearly by the jets of the same order of the tuple and of its derivatives along
the fields, as soon as the low derivatives are bounded.

* `Parabolic.QuasilinearSystem.exists_jet_coeff_lower_le`: jets of the coefficients.
* `Parabolic.QuasilinearSystem.exists_abs_pdl_rhs_sub_le`: the error.
-/

open scoped ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace Parabolic

variable {d m L : ℕ}

/-- Iterated partial derivatives of a finite sum. -/
theorem pdl_sum' {κ : Type*} (l : List (Fin d)) (s : Finset κ) {f : κ → (Fin d → ℝ) → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a)) : pdl l (∑ a ∈ s, f a) = ∑ a ∈ s, pdl l (f a) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih, pd_sum s fun a ha => contDiff_pdl (hf a ha) l]

/-- A sum over a finite type of smooth functions is smooth. -/
theorem contDiff_sum' {κ : Type*} [Fintype κ] {f : κ → (Fin d → ℝ) → ℝ}
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) : ContDiff ℝ ∞ (∑ a, f a) := by
  simpa [Finset.sum_fn] using ContDiff.sum (s := Finset.univ) fun a _ => hf a

namespace QuasilinearSystem

variable (S : QuasilinearSystem d m L)

/-- The coefficient `A_ab(t, ·, U)` as a function on the torus. -/
def coeff (t : ℝ) (U : Fin m → (Fin d → ℝ) → ℝ) (a b : Fin L) : (Fin d → ℝ) → ℝ :=
  fun x => S.A t x (fun j => U j x) a b

/-- The lower order part `f_i(t, ·, U, X U)` as a function on the torus. -/
def lower (t : ℝ) (U : Fin m → (Fin d → ℝ) → ℝ) (i : Fin m) : (Fin d → ℝ) → ℝ :=
  fun x => S.f t x (fun j => U j x) (fun a j => alongField (S.X a) (U j) x) i

/-- The right hand side in terms of the coefficients and the lower order part. -/
theorem rhs_eq (t : ℝ) (U : Fin m → (Fin d → ℝ) → ℝ) (i : Fin m) :
    S.rhs t U i = (∑ a, ∑ b, S.coeff t U a b * alongFields (S.X a) (S.X b) (U i)) +
      S.lower t U i := by
  funext x
  simp [rhs, coeff, lower, Finset.sum_apply]

end QuasilinearSystem

namespace QuasilinearSystem

variable {S : QuasilinearSystem d m L}

/-- The sum of the dissipation jets of a tuple. -/
def fieldJetTuple (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ)
    (U : Fin m → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, fieldJet X k (U i) x

/-- The jet of a component is at most that of the tuple. -/
theorem jet_le_jetTuple (k : ℕ) (U : Fin m → (Fin d → ℝ) → ℝ) (i : Fin m) (x : Fin d → ℝ) :
    jet k (U i) x ≤ jetTuple k U x :=
  Finset.single_le_sum (f := fun j => jet k (U j) x) (fun j _ => jet_nonneg _ _ _)
    (Finset.mem_univ i)

/-- The dissipation jet of a component is at most that of the tuple. -/
theorem fieldJet_le_fieldJetTuple (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ)
    (U : Fin m → (Fin d → ℝ) → ℝ) (i : Fin m) (x : Fin d → ℝ) :
    fieldJet X k (U i) x ≤ fieldJetTuple X k U x :=
  Finset.single_le_sum (f := fun q => fieldJet X k (U q) x) (fun _ _ => fieldJet_nonneg _ _ _ _)
    (Finset.mem_univ i)

/-- The jet of a tuple is non-negative. -/
theorem jetTuple_nonneg (k : ℕ) (U : Fin m → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    0 ≤ jetTuple k U x :=
  Finset.sum_nonneg fun _ _ => jet_nonneg _ _ _

/-- The dissipation jet of a tuple is non-negative. -/
theorem fieldJetTuple_nonneg (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ)
    (U : Fin m → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : 0 ≤ fieldJetTuple X k U x :=
  Finset.sum_nonneg fun _ _ => fieldJet_nonneg _ _ _ _

/-- The jet of a tuple increases with the order. -/
theorem jetTuple_mono {j k : ℕ} (h : j ≤ k) (U : Fin m → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    jetTuple j U x ≤ jetTuple k U x :=
  Finset.sum_le_sum fun _ _ => jet_mono h _ _

/-- The value of a tuple is bounded by its jet. -/
theorem norm_le_jetTuple (k : ℕ) (U : Fin m → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ‖fun i => U i x‖ ≤ jetTuple k U x :=
  (pi_norm_le_iff_of_nonneg (jetTuple_nonneg k U x)).2 fun i =>
    (abs_le_jet k (U i) x).trans (jet_le_jetTuple k U i x)

/-- The value and the derivatives along the fields of a tuple: the arguments of the lower order
part. -/
def arg (S : QuasilinearSystem d m L) (U : Fin m → (Fin d → ℝ) → ℝ) :
    Fin m ⊕ Fin L × Fin m → (Fin d → ℝ) → ℝ :=
  Sum.elim U fun ai => alongField (S.X ai.1) (U ai.2)

/-- The arguments at a smooth tuple are smooth. -/
theorem contDiff_arg (hS : S.IsAdmissible) {U : Fin m → (Fin d → ℝ) → ℝ}
    (hU : ∀ i, ContDiff ℝ ∞ (U i)) : ∀ b, ContDiff ℝ ∞ (arg S U b)
  | .inl i => hU i
  | .inr _ => contDiff_alongField (hS.contDiff_X _) (hU _)

/-- The jets of the arguments are bounded by those of the tuple and of its derivatives along the
fields. -/
theorem sum_jet_arg_le (hS : S.IsAdmissible) (k : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ U : Fin m → (Fin d → ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (U i)) → ∀ x,
      ∑ b, jet k (arg S U b) x ≤ C * (jetTuple k U x + fieldJetTuple S.X k U x) := by
  choose C hC h using fun a => exists_jet_alongField_le hS.contDiff_X hS.periodic_X a k
  refine ⟨1 + ∑ a, C a, add_nonneg zero_le_one (Finset.sum_nonneg fun a _ => hC a),
    fun U hU x => ?_⟩
  have h2 : ∑ ai : Fin L × Fin m, jet k (alongField (S.X ai.1) (U ai.2)) x ≤
      (∑ a, C a) * (jetTuple k U x + fieldJetTuple S.X k U x) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [fieldJetTuple, jetTuple, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h a _ (hU i) x).trans (le_of_eq (by rw [add_comm]))
  have hD := jetTuple_nonneg k U x
  have hG := fieldJetTuple_nonneg S.X k U x
  simp only [Fintype.sum_sum_type, arg, Sum.elim_inl, Sum.elim_inr]
  have : ∑ i, jet k (U i) x = jetTuple k U x := rfl
  rw [this]
  nlinarith

/-- The composed coefficients and their composition bounds: both the principal coefficient and
the lower order part have jets bounded by the jets of the tuple and of its derivatives along the
fields. -/
theorem exists_jet_coeff_lower_le (hS : S.IsAdmissible) {k j : ℕ} (hkj : k ≤ 2 * j + 1)
    (R τ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) τ, ∀ U : Fin m → (Fin d → ℝ) → ℝ,
      (∀ i, ContDiff ℝ ∞ (U i)) → ∀ x, jetTuple (j + 1) U x ≤ R →
        (∀ i, jet k (S.lower t U i) x ≤
          C * (1 + jetTuple k U x + fieldJetTuple S.X k U x)) ∧
        (∀ a b, jet k (S.coeff t U a b) x ≤
          C * (1 + jetTuple k U x + fieldJetTuple S.X k U x)) ∧
        (∀ a b, jet j (S.coeff t U a b) x ≤ C) := by
  set R' := max R 0 with hR'
  obtain ⟨CA, hCA, hA⟩ := sum_jet_arg_le hS k
  obtain ⟨CA', hCA', hA'⟩ := sum_jet_arg_le hS j
  choose CF hCF hF using fun a =>
    exists_jet_alongField_le_succ (hS.contDiff_X a) (hS.periodic_X a) j
  set R₁ := R' + (∑ a, CF a) * R' with hR₁
  set Gf : Fin m → ℝ → (Fin d → ℝ) → (Fin m ⊕ Fin L × Fin m → ℝ) → ℝ := fun i t y z =>
    S.f t y (fun q => z (.inl q)) (fun a q => z (.inr (a, q))) i with hGfd
  set GA : Fin L → Fin L → ℝ → (Fin d → ℝ) → (Fin m ⊕ Fin L × Fin m → ℝ) → ℝ := fun a b t y z =>
    S.A t y (fun q => z (.inl q)) a b with hGAd
  have hap : ∀ b : Fin m ⊕ Fin L × Fin m, ContDiff ℝ ∞
      fun z : ℝ × (Fin d → ℝ) × (Fin m ⊕ Fin L × Fin m → ℝ) => z.2.2 b :=
    fun b => (contDiff_apply ℝ ℝ b).comp (contDiff_snd.comp contDiff_snd)
  have hGf : ∀ i, ContDiff ℝ ∞
      fun z : ℝ × (Fin d → ℝ) × (Fin m ⊕ Fin L × Fin m → ℝ) => Gf i z.1 z.2.1 z.2.2 := fun i =>
    (hS.contDiff_f i).comp (f := fun z : ℝ × (Fin d → ℝ) × (Fin m ⊕ Fin L × Fin m → ℝ) =>
      (z.1, z.2.1, fun q => z.2.2 (.inl q), fun a q => z.2.2 (.inr (a, q))))
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_pi.2 fun q => hap _).prodMk
          (contDiff_pi.2 fun a => contDiff_pi.2 fun q => hap _))))
  have hGA : ∀ a b, ContDiff ℝ ∞
      fun z : ℝ × (Fin d → ℝ) × (Fin m ⊕ Fin L × Fin m → ℝ) => GA a b z.1 z.2.1 z.2.2 := fun a b =>
    (hS.contDiff_A a b).comp (f := fun z : ℝ × (Fin d → ℝ) × (Fin m ⊕ Fin L × Fin m → ℝ) =>
      (z.1, z.2.1, fun q => z.2.2 (.inl q)))
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_pi.2 fun q => hap _)))
  choose Cf hCf0 hCf using fun i => exists_jet_comp_le_of_periodic hkj (hGf i)
    (fun t y p z => by simp only [hGfd, hS.periodic_f]) |τ| R₁
  choose Ca hCa0 hCa using fun ab : Fin L × Fin L => exists_jet_comp_le_of_periodic hkj
    (hGA ab.1 ab.2) (fun t y p z => by simp only [hGAd, hS.periodic_A]) |τ| R₁
  choose Cl hCl0 hCl using fun ab : Fin L × Fin L => exists_jet_comp_le_of_periodic
    (k := j) (j := j) (by omega) (hGA ab.1 ab.2)
    (fun t y p z => by simp only [hGAd, hS.periodic_A]) |τ| R₁
  set Cs := ∑ i, Cf i + ∑ ab, Ca ab + ∑ ab, Cl ab with hCs
  have hsf : 0 ≤ ∑ i, Cf i := Finset.sum_nonneg fun i _ => hCf0 i
  have hsa : 0 ≤ ∑ ab, Ca ab := Finset.sum_nonneg fun i _ => hCa0 i
  have hsl : 0 ≤ ∑ ab, Cl ab := Finset.sum_nonneg fun i _ => hCl0 i
  have hsF : 0 ≤ ∑ a, CF a := Finset.sum_nonneg fun a _ => hCF a
  refine ⟨Cs * (1 + CA) + Cs * (1 + |R₁|), by positivity, fun t ht U hU x hR => ?_⟩
  have htt : |t| ≤ |τ| := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans (le_abs_self τ)
  have hRx : jetTuple (j + 1) U x ≤ R' := hR.trans (le_max_left _ _)
  have hlow : ∑ b, jet j (arg S U b) x ≤ R₁ := by
    simp only [Fintype.sum_sum_type, arg, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    refine add_le_add ((jetTuple_mono (Nat.le_succ j) U x).trans hRx) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    calc ∑ i, jet j (alongField (S.X a) (U i)) x ≤ ∑ i, CF a * jet (j + 1) (U i) x :=
          Finset.sum_le_sum fun i _ => hF a _ (hU i) x
      _ = CF a * jetTuple (j + 1) U x := by rw [jetTuple, Finset.mul_sum]
      _ ≤ CF a * R' := mul_le_mul_of_nonneg_left hRx (hCF a)
  have hD := jetTuple_nonneg k U x
  have hG := fieldJetTuple_nonneg S.X k U x
  have harg : 1 + ∑ b, jet k (arg S U b) x ≤
      (1 + CA) * (1 + jetTuple k U x + fieldJetTuple S.X k U x) := by
    nlinarith [hA U hU x]
  have hbig : ∀ {C q : ℝ}, 0 ≤ C → C ≤ Cs →
      q ≤ C * (1 + ∑ b, jet k (arg S U b) x) →
      q ≤ (Cs * (1 + CA) + Cs * (1 + |R₁|)) *
        (1 + jetTuple k U x + fieldJetTuple S.X k U x) := by
    intro C q hC hCle hq
    refine hq.trans ((mul_le_mul hCle harg ?_ (hC.trans hCle)).trans ?_)
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun b _ => jet_nonneg _ _ _)
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) (by positivity)
      positivity
  refine ⟨fun i => ?_, fun a b => ?_, fun a b => ?_⟩
  · refine hbig (hCf0 i) ?_ (hCf i t htt (arg S U) (contDiff_arg hS hU) x hlow)
    linarith [Finset.single_le_sum (fun i _ => hCf0 i) (Finset.mem_univ i)]
  · refine hbig (hCa0 (a, b)) ?_ (hCa (a, b) t htt (arg S U) (contDiff_arg hS hU) x hlow)
    linarith [Finset.single_le_sum (fun i _ => hCa0 i) (Finset.mem_univ (a, b))]
  · refine (hCl (a, b) t htt (arg S U) (contDiff_arg hS hU) x hlow).trans ?_
    have : Cl (a, b) ≤ Cs := by
      linarith [Finset.single_le_sum (fun i _ => hCl0 i) (Finset.mem_univ (a, b))]
    refine (mul_le_mul this (add_le_add le_rfl (hlow.trans (le_abs_self R₁)))
      (add_nonneg zero_le_one (Finset.sum_nonneg fun b _ => jet_nonneg _ _ _))
      ((hCl0 _).trans this)).trans (le_add_of_nonneg_left (by positivity))

/-- A derivative of the right hand side is the principal part applied to that derivative of the
tuple, up to an error bounded by the jets of order `k` of the tuple and of its derivatives along
the fields. -/
theorem exists_abs_pdl_rhs_sub_le (hS : S.IsAdmissible) {k j : ℕ} (hkj : k ≤ 2 * j + 1)
    (R τ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) τ, ∀ U : Fin m → (Fin d → ℝ) → ℝ,
      (∀ i, ContDiff ℝ ∞ (U i)) → ∀ x, jetTuple (j + 2) U x ≤ R →
        ∀ i, ∀ l : List (Fin d), l.length ≤ k →
          |pdl l (S.rhs t U i) x -
              ∑ a, ∑ b, S.coeff t U a b x * alongFields (S.X a) (S.X b) (pdl l (U i)) x| ≤
            C * (1 + jetTuple k U x + fieldJetTuple S.X k U x) := by
  set R' := max R 0 with hR'
  obtain ⟨C0, hC0, h0⟩ := exists_jet_coeff_lower_le hS hkj R' τ
  set C1 : ℝ := (k : ℝ) ^ 2 * 3 ^ k with hC1d
  have hC1 : 0 ≤ C1 := by positivity
  obtain ⟨C2, hC2, h2⟩ := exists_abs_pdl_alongFields_sub_le hS.contDiff_X hS.periodic_X k
  obtain ⟨C4, hC4, h4⟩ := exists_jet_alongFields_le hS.contDiff_X hS.periodic_X (k - 1)
  obtain ⟨C5, hC5, h5⟩ := exists_jet_alongFields_le_add_two hS.contDiff_X hS.periodic_X j
  set B := C1 * (C0 * (C4 + 1) + C0 * (C5 * R') + C0) + C0 * C2 with hB
  refine ⟨C0 + L * L * (B + C1 * C0 * C4), by positivity, fun t ht U hU x hR i l hl => ?_⟩
  have hRx : jetTuple (j + 2) U x ≤ R' := hR.trans (le_max_left _ _)
  obtain ⟨hlo, hco, hco'⟩ := h0 t ht U hU x
    (((jetTuple_mono (Nat.le_succ (j + 1)) U x).trans hR).trans (le_max_left _ _))
  set N := 1 + jetTuple k U x + fieldJetTuple S.X k U x with hN
  have hD := jetTuple_nonneg k U x
  have hG := fieldJetTuple_nonneg S.X k U x
  have hcs : ∀ a b, ContDiff ℝ ∞ (S.coeff t U a b) := fun a b =>
    (hS.contDiff_A a b).comp (f := fun y : Fin d → ℝ => (t, y, fun q => U q y))
      (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_pi.2 fun q => hU q)))
  have hls : ContDiff ℝ ∞ (S.lower t U i) :=
    (hS.contDiff_f i).comp
      (f := fun y : Fin d → ℝ => (t, y, fun q => U q y, fun a q => alongField (S.X a) (U q) y))
      (contDiff_const.prodMk (contDiff_id.prodMk ((contDiff_pi.2 fun q => hU q).prodMk
        (contDiff_pi.2 fun a => contDiff_pi.2 fun q =>
          contDiff_alongField (hS.contDiff_X a) (hU q)))))
  have hZ : ∀ a b, ContDiff ℝ ∞ (alongFields (S.X a) (S.X b) (U i)) := fun a b =>
    contDiff_alongField (hS.contDiff_X a) (contDiff_alongField (hS.contDiff_X b) (hU i))
  have hterm : ∀ a b, |pdl l (S.coeff t U a b * alongFields (S.X a) (S.X b) (U i)) x -
      S.coeff t U a b x * alongFields (S.X a) (S.X b) (pdl l (U i)) x| ≤
        (B + C1 * C0 * C4) * N := by
    intro a b
    have e1 : jet j (alongFields (S.X a) (S.X b) (U i)) x ≤ C5 * R' :=
      (h5 a b _ (hU i) x).trans
        (mul_le_mul_of_nonneg_left ((jet_le_jetTuple _ U i x).trans hRx) hC5)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl), pdl_nil, pdl_nil, Pi.mul_apply, sub_self,
        abs_zero]
      positivity
    have e2 : jet (k - 1) (alongFields (S.X a) (S.X b) (U i)) x ≤ C4 * N := by
      refine (h4 a b _ (hU i) x).trans (mul_le_mul_of_nonneg_left ?_ hC4)
      rw [Nat.sub_add_cancel hk, hN]
      linarith [fieldJet_le_fieldJetTuple S.X k U i x, jet_le_jetTuple k U i x]
    have e3 : jet k (S.coeff t U a b) x ≤ C0 * N := hco a b
    have e4 : |S.coeff t U a b x| ≤ C0 :=
      le_trans (abs_le_jet j _ x)
        (hco' a b)
    have p1 : |pdl l (S.coeff t U a b * alongFields (S.X a) (S.X b) (U i)) x -
        S.coeff t U a b x * pdl l (alongFields (S.X a) (S.X b) (U i)) x| ≤
          C1 * (C0 * (C4 * N) + C0 * N * (C5 * R')) := by
      refine (abs_pdl_mul_sub_le hkj hl (hcs a b) (hZ a b) x).trans (mul_le_mul_of_nonneg_left ?_ hC1)
      exact add_le_add (mul_le_mul (hco' a b) e2 (jet_nonneg _ _ _) hC0)
        (mul_le_mul e3 e1 (jet_nonneg _ _ _) (by positivity))
    have p2 : |S.coeff t U a b x * (pdl l (alongFields (S.X a) (S.X b) (U i)) x -
        alongFields (S.X a) (S.X b) (pdl l (U i)) x)| ≤ C0 * (C2 * N) := by
      rw [abs_mul]
      refine mul_le_mul e4 ((h2 a b l hl _ (hU i) x).trans (mul_le_mul_of_nonneg_left ?_ hC2))
        (abs_nonneg _) hC0
      rw [hN]
      linarith [fieldJet_le_fieldJetTuple S.X k U i x, jet_le_jetTuple k U i x]
    calc _ = |(pdl l (S.coeff t U a b * alongFields (S.X a) (S.X b) (U i)) x -
          S.coeff t U a b x * pdl l (alongFields (S.X a) (S.X b) (U i)) x) +
          S.coeff t U a b x * (pdl l (alongFields (S.X a) (S.X b) (U i)) x -
            alongFields (S.X a) (S.X b) (pdl l (U i)) x)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add p1 p2)
      _ ≤ _ := by
        rw [hB]
        have : (0 : ℝ) ≤ N := by positivity
        nlinarith [mul_nonneg (mul_nonneg hC1 hC0) this,
          mul_nonneg (mul_nonneg (mul_nonneg hC1 hC0) hC4) this]
  have hab : ∀ a b, ContDiff ℝ ∞ (S.coeff t U a b * alongFields (S.X a) (S.X b) (U i)) :=
    fun a b => (hcs a b).mul (hZ a b)
  have ha : ∀ a, ContDiff ℝ ∞ (∑ b, S.coeff t U a b * alongFields (S.X a) (S.X b) (U i)) :=
    fun a => contDiff_sum' fun b => hab a b
  have hexp : pdl l (S.rhs t U i) x =
      (∑ a, ∑ b, pdl l (S.coeff t U a b * alongFields (S.X a) (S.X b) (U i)) x) +
        pdl l (S.lower t U i) x := by
    rw [S.rhs_eq, pdl_add (contDiff_sum' ha) hls l, Pi.add_apply,
      pdl_sum' l _ (fun a _ => ha a), Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pdl_sum' l _ (fun b _ => hab a b), Finset.sum_apply]
  rw [hexp, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm, add_mul]
  refine add_le_add ((abs_pdl_le_jet hl _ x).trans (hlo i)) ?_
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)).trans
    (b := ∑ _a : Fin L, ∑ _b : Fin L, (B + C1 * C0 * C4) * N) (le_of_eq (by simp; ring))
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hterm a b)

end QuasilinearSystem

end Parabolic
