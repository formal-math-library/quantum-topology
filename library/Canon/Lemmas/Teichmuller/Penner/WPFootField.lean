/-
How feet of perpendiculars move along a twist field.
-/
import Canon.Lemmas.Teichmuller.Penner.WPGauge

/-!
# Feet along a twist field

The foot of a deck element `h` on the axis of `g` is read from the matrix of `h` and the two ends
of the axis, cut out of the vector of one cusp.  Along a twist field all these move by one motion,
up to the scales of the ends, which are the same for all `h`, and up to the shift between an end
of the axis and its translate by `h`.

## Main statements

* `Teichmuller.Penner.exists_fderiv_footCoord`: the derivative of a foot.
* `Teichmuller.Penner.fderiv_footCoord_sub_of_forall`, `fderiv_footCoord_sub_own`: the rates of
  the difference of two feet along the twist of another axis and of the same axis.
-/

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped ContDiff

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι}
  {B : BaseFace T}

/-- The logarithmic height of the foot of `h` on the axis of `g`, in the scale of the cusp `b`. -/
noncomputable def footCoord (T : FareySet.IdealTriangulation G p cusp ι) (B : BaseFace T)
    (ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (g : G) (b : C) (h : G) (y : ι → ℝ) : ℝ :=
  (Real.log |det (of ![ρ h y *ᵥ endMinus (axisMat (ρ g y)) (logVec T B y b),
      endMinus (axisMat (ρ g y)) (logVec T B y b)])| -
    Real.log |det (of ![endPlus (axisMat (ρ g y)) (logVec T B y b),
      ρ h y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b)])|) / 2

/-- The side of a vector with respect to a translate of an axis. -/
def vecSide (ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (g : G) (y : ι → ℝ)
    (k : G ⧸ Subgroup.zpowers g) (x : Fin 2 → ℝ) : Prop :=
  0 < axisForm (axisAt ρ g y k) x

section Vectors

variable {A : Matrix (Fin 2) (Fin 2) ℝ}

/-- All vectors cut out the same two ends. -/
theorem exists_endPlus_eq_smul (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1)
    {u : Fin 2 → ℝ} (h : axisForm A u ≠ 0) (x : Fin 2 → ℝ) :
    ∃ α β : ℝ, endPlus A x = α • endPlus A u ∧ endMinus A x = β • endMinus A u := by
  have h11 : A 1 1 = -A 0 0 := by linear_combination hA
  rw [Matrix.det_fin_two, h11] at hA2
  have prop : ∀ a b : Fin 2 → ℝ, b ≠ 0 → det (of ![a, b]) = 0 → ∃ t : ℝ, a = t • b := by
    intro a b hb hd
    rw [det_pair] at hd
    by_cases h0 : b 0 = 0
    · have h1 : b 1 ≠ 0 := fun h1 => hb (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨a 1 / b 1, funext fun i => ?_⟩
      have ha : a 0 = 0 := by simpa [h0, h1] using hd
      fin_cases i <;> simp [ha, h0, h1]
    · refine ⟨a 0 / b 0, funext fun i => ?_⟩
      fin_cases i <;> simp <;> field_simp
      linear_combination -hd
  obtain ⟨α, hα⟩ := prop (endPlus A x) (endPlus A u) (endPlus_ne_zero h).1 (by
    simp only [endPlus, det_pair, mulVec_pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h11]
    linear_combination (x 0 * u 1 - x 1 * u 0) / 4 * hA2)
  obtain ⟨β, hβ⟩ := prop (endMinus A x) (endMinus A u) (endPlus_ne_zero h).2 (by
    simp only [endMinus, det_pair, mulVec_pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h11]
    linear_combination (x 0 * u 1 - x 1 * u 0) / 4 * hA2)
  exact ⟨α, β, hα, hβ⟩

/-- The sign of a crossing depends only on the two sides. -/
theorem crossSign_congr {P X P' X' : Type*} {left : P → X → Prop} {left' : P' → X' → Prop}
    {k : P} {x z : X} {k' : P'} {x' z' : X'} (hx : left k x ↔ left' k' x')
    (hz : left k z ↔ left' k' z') :
    crossSign (K := ℝ) left k x z = crossSign left' k' x' z' := by
  classical
  unfold crossSign
  congr 1 <;> exact if_congr ‹_› rfl rfl

/-- A crossing between two points on one side has sign zero. -/
theorem crossSign_eq_zero {P X : Type*} {left : P → X → Prop} {k : P} {x z : X}
    (h : left k x ↔ left k z) : crossSign (K := ℝ) left k x z = 0 := by
  rw [crossSign_congr (left' := left) (Iff.refl (left k x)) h.symm]
  simp [crossSign]

/-- Sums of shifts need finiteness only between the points that occur. -/
theorem shift_add_of_finite {P X : Type*} (A : P → Matrix (Fin 2) (Fin 2) ℝ)
    (left : P → X → Prop) {x y z : X} (h₁ : {k | ¬(left k x ↔ left k y)}.Finite)
    (h₂ : {k | ¬(left k y ↔ left k z)}.Finite) :
    shift A left x y + shift A left y z = shift A left x z := by
  have hs : ∀ {x y : X}, {k | ¬(left k x ↔ left k y)}.Finite →
      (Function.support fun k => crossSign (K := ℝ) left k x y • A k).Finite :=
    fun hf => hf.subset fun k hk h => hk (by simp only [crossSign]; split_ifs <;> simp_all)
  rw [shift, shift, ← finsum_add_distrib (hs h₁) (hs h₂)]
  exact finsum_congr fun k => by rw [← add_smul, crossSign_add]

end Vectors

variable [Fintype ι] {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1) (hsm : ∀ g i j, ContDiff ℝ ∞ fun y => ρ g y i j)
  (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))

include hdet hsgn in
omit [Fintype ι] in
/-- The coset of the element itself carries its own axis. -/
theorem axisAt_one (g : G) (y : ι → ℝ) :
    axisAt ρ g y ((1 : G) : G ⧸ Subgroup.zpowers g) = axisMat (ρ g y) := by
  set k₀ : G ⧸ Subgroup.zpowers g := ((1 : G) : G ⧸ Subgroup.zpowers g) with hk₀
  obtain ⟨⟨z, hz⟩, hz'⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers g) (1 : G)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  rw [axisAt, hk₀, hz', one_mul, ← axisMat_holonomy_conj hdet hsgn (g ^ m) g g
    ((Commute.refl g).zpow_right m).eq y]

include hdet hsgn in
omit [Fintype ι] in
/-- The sides of vectors move with the deck group. -/
theorem vecSide_smul {g : G} (y : ι → ℝ) (h : G) (k : G ⧸ Subgroup.zpowers g) (x : Fin 2 → ℝ) :
    vecSide ρ g y (h • k) (ρ h y *ᵥ x) ↔ vecSide ρ g y k x := by
  have e := axisForm_conj (hdet h y) (axisAt ρ g y k) x (one_mul (1 : ℝ))
  rw [one_smul] at e
  rw [vecSide, vecSide, axisAt_smul hdet hsgn y h k, e]

variable {g gk : G} (hyp : ∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|)
  (hypk : ∀ y, 2 < |ρ gk y 0 0 + ρ gk y 1 1|)

include hdet hsm hsgn hyp hypk

/-- Only finitely many axes separate a cusp from an end of an axis, when only finitely many
separate or meet the two ends. -/
theorem finite_vecSide_endPlus (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) {y : ι → ℝ}
    (b₀ : C)
    (hone : {k : G ⧸ Subgroup.zpowers gk | ¬0 <
      axisForm (axisAt ρ gk y k) (endPlus (axisMat (ρ g y)) (logVec T B y b₀)) *
      axisForm (axisAt ρ gk y k) (endMinus (axisMat (ρ g y)) (logVec T B y b₀))}.Finite) :
    {k : G ⧸ Subgroup.zpowers gk | ¬(vecSide ρ gk y k (logVec T B y b₀) ↔
      vecSide ρ gk y k (endPlus (axisMat (ρ g y)) (logVec T B y b₀)))}.Finite := by
  classical
  have hcont : ∀ g i j, Continuous fun y => ρ g y i j := fun g i j => (hsm g i j).continuous
  have hfin := finite_separating hdet hsgn hypk hin b₀ (g • b₀)
  obtain ⟨ε, μ, hεε, hμ, hp, hm, hiter⟩ := exists_orbit hdet hsgn hyp y b₀
  set u := logVec T B y b₀
  set ep := endPlus (axisMat (ρ g y)) u
  set em := endMinus (axisMat (ρ g y)) u
  have hne : ε ≠ 0 := left_ne_zero_of_mul_eq_one hεε
  have hμ0 : μ ≠ 0 := (zero_lt_one.trans hμ).ne'
  -- the element keeps the signs at its two ends
  have hmove : ∀ {x : Fin 2 → ℝ} {t : ℝ}, ρ g y *ᵥ x = t • x → ∀ k,
      axisForm (axisAt ρ gk y k) x = t * t * axisForm (axisAt ρ gk y (g • k)) x :=
    fun {x t} hx k => by
      have e := axisForm_conj (hdet g y) (axisAt ρ gk y k) x (one_mul (1 : ℝ))
      rw [one_smul, hx, ← axisAt_smul hdet hsgn y g k] at e
      rw [← e]
      simp only [axisForm, mulVec_smul, det_pair, Pi.smul_apply, smul_eq_mul]
      ring
  have hpp : 0 < ε * μ * (ε * μ) := mul_self_pos.2 (mul_ne_zero hne hμ0)
  have hmm : 0 < ε * μ⁻¹ * (ε * μ⁻¹) := mul_self_pos.2 (mul_ne_zero hne (inv_ne_zero hμ0))
  have hsideg : ∀ (n : ℕ) k, vecSide ρ gk y (g ^ n • k) ep ↔ vecSide ρ gk y k ep := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro k
      rw [pow_succ, mul_smul, ih]
      simp only [vecSide]
      rw [hmove hp k, mul_pos_iff_of_pos_left hpp]
  have hprodg : ∀ (n : ℕ) k,
      (0 < axisForm (axisAt ρ gk y (g ^ n • k)) ep * axisForm (axisAt ρ gk y (g ^ n • k)) em ↔
        0 < axisForm (axisAt ρ gk y k) ep * axisForm (axisAt ρ gk y k) em) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro k
      rw [pow_succ, mul_smul, ih, hmove hp k, hmove hm k, mul_mul_mul_comm,
        mul_pos_iff_of_pos_left (mul_pos hpp hmm)]
  have hgood : ∀ k, 0 < axisForm (axisAt ρ gk y k) ep * axisForm (axisAt ρ gk y k) em →
      ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ |i| →
        (axisSide T B ρ gk k (g ^ i • b₀) ↔ vecSide ρ gk y k ep) := by
    intro k hk
    obtain ⟨N, hN⟩ := exists_sign_eventually _ hk hμ
    refine ⟨N, fun i hi => ?_⟩
    obtain ⟨t, ht, e⟩ := hiter i
    rw [axisSide_iff hdet hsgn hypk hcont y k, e, axisForm_smul _ _ ht]
    exact hN i hi
  choose! N hN using hgood
  have hside : ∀ k, vecSide ρ gk y k u ↔ axisSide T B ρ gk k b₀ := fun k =>
    (axisSide_iff hdet hsgn hypk hcont y k b₀).symm
  refine (hone.union (hfin.biUnion fun k' _ =>
    (Set.finite_Iic (N k')).image fun j : ℕ => g ^ j • k')).subset fun k hk => ?_
  by_cases hk0 : 0 < axisForm (axisAt ρ gk y k) ep * axisForm (axisAt ρ gk y k) em
  swap
  · exact Or.inl hk0
  rw [Set.mem_ofPred_eq, hside] at hk
  have hn := hN k hk0 (N k) (le_abs_self _)
  rw [zpow_natCast] at hn
  obtain ⟨j, hj, hjs⟩ : ∃ j < N k, ¬(axisSide T B ρ gk k (g ^ j • b₀) ↔
      axisSide T B ρ gk k (g ^ (j + 1) • b₀)) := by
    by_contra! h
    have hall : ∀ j ≤ N k, (axisSide T B ρ gk k b₀ ↔ axisSide T B ρ gk k (g ^ j • b₀)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => intro hj; exact (ih (by omega)).trans (h j (by omega))
    exact hk ((hall (N k) le_rfl).trans hn)
  set k' := (g ^ j)⁻¹ • k with hk'
  have hkk : g ^ j • k' = k := smul_inv_smul _ _
  have hmv : ∀ x, axisSide T B ρ gk k (g ^ j • x) ↔ axisSide T B ρ gk k' x := fun x => by
    rw [← hkk]
    exact axisSide_smul hdet hsgn (g ^ j) k' x
  have hmem : ¬(axisSide T B ρ gk k' b₀ ↔ axisSide T B ρ gk k' (g • b₀)) := by
    rwa [← hmv, ← hmv, smul_smul, ← pow_succ]
  refine Or.inr (Set.mem_biUnion hmem ⟨j, Set.mem_Iic.2 ?_, hkk⟩)
  by_contra hout
  have hk0' : 0 < axisForm (axisAt ρ gk y k') ep * axisForm (axisAt ρ gk y k') em :=
    (hprodg j k').1 (by rwa [hkk])
  have hb := hN k' hk0' (-(j : ℤ)) (by rw [abs_neg, Nat.abs_cast]; omega)
  rw [_root_.zpow_neg, zpow_natCast, ← hmv, smul_inv_smul, ← hsideg j k', hkk] at hb
  exact hk hb

omit hypk hyp in
/-- The generator of an axis is smooth. -/
theorem contDiff_axisMat (hyp : ∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|) (i j : Fin 2) :
    ContDiff ℝ ∞ fun y => axisMat (ρ g y) i j := by
  have h := contDiff_axisAt hsm hyp ((1 : G) : G ⧸ Subgroup.zpowers g) i j
  simpa only [axisAt_one hdet hsgn] using h

omit hypk in
/-- The foot is smooth where it is defined. -/
theorem contDiff_footCoord (b : C) {h : G}
    (hnd : ∀ y, det (of ![ρ h y *ᵥ endMinus (axisMat (ρ g y)) (logVec T B y b),
        endMinus (axisMat (ρ g y)) (logVec T B y b)]) ≠ 0 ∧
      det (of ![endPlus (axisMat (ρ g y)) (logVec T B y b),
        ρ h y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b)]) ≠ 0) :
    ContDiff ℝ ∞ (footCoord T B ρ g b h) := by
  have hA := contDiff_axisMat hdet hsm hsgn hyp
  have hu := fun i => contDiff_logVec (T := T) (B := B) b i
  have hm := hsm h
  have hep : ∀ i, ContDiff ℝ ∞ fun y => endPlus (axisMat (ρ g y)) (logVec T B y b) i := fun i => by
    simp only [endPlus, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_pair]
    exact (((hA i 0).mul (hu 0)).add ((hA i 1).mul (hu 1))).add (contDiff_const.mul (hu i))
  have hem : ∀ i, ContDiff ℝ ∞ fun y => endMinus (axisMat (ρ g y)) (logVec T B y b) i := fun i => by
    simp only [endMinus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_pair]
    exact (((hA i 0).mul (hu 0)).add ((hA i 1).mul (hu 1))).sub (contDiff_const.mul (hu i))
  have hMm : ∀ i, ContDiff ℝ ∞ fun y =>
      (ρ h y *ᵥ endMinus (axisMat (ρ g y)) (logVec T B y b)) i := fun i => by
    simp only [mulVec_pair]
    exact ((hm i 0).mul (hem 0)).add ((hm i 1).mul (hem 1))
  have hMp : ∀ i, ContDiff ℝ ∞ fun y =>
      (ρ h y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b)) i := fun i => by
    simp only [mulVec_pair]
    exact ((hm i 0).mul (hep 0)).add ((hm i 1).mul (hep 1))
  have key : ∀ {a c : (ι → ℝ) → Fin 2 → ℝ}, (∀ i, ContDiff ℝ ∞ fun y => a y i) →
      (∀ i, ContDiff ℝ ∞ fun y => c y i) → (∀ y, det (of ![a y, c y]) ≠ 0) →
      ContDiff ℝ ∞ fun y => Real.log |det (of ![a y, c y])| := fun {a c} ha hc h0 => by
    simp only [det_pair, Real.log_abs] at h0 ⊢
    exact (((ha 0).mul (hc 1)).sub ((ha 1).mul (hc 0))).log h0
  exact ((key hMm hem fun y => (hnd y).1).sub (key hep hMp fun y => (hnd y).2)).div_const 2

omit hdet hsm hsgn hyp hypk [Fintype ι] in
/-- A side does not see the scale of a vector. -/
theorem vecSide_smul_vec (ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (g : G) (y : ι → ℝ)
    (k : G ⧸ Subgroup.zpowers g) {t : ℝ} (ht : t ≠ 0) (x : Fin 2 → ℝ) :
    vecSide ρ g y k (t • x) ↔ vecSide ρ g y k x := by
  have : axisForm (axisAt ρ g y k) (t • x) = t * t * axisForm (axisAt ρ g y k) x := by
    simp only [axisForm, mulVec_smul, det_pair, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [vecSide, this, mul_pos_iff_of_pos_left (mul_self_pos.2 ht)]

omit hyp in
/-- The shift between a vector and its translate, from the shift between a cusp and its
translate. -/
theorem shift_mul_endPlus (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) {y : ι → ℝ}
    (h : G) (b : C) {x : Fin 2 → ℝ}
    (hF : {k : G ⧸ Subgroup.zpowers gk |
      ¬(vecSide ρ gk y k (logVec T B y b) ↔ vecSide ρ gk y k x)}.Finite) :
    (shift (axisAt ρ gk y) (axisSide T B ρ gk) b (h • b) -
        shift (axisAt ρ gk y) (vecSide ρ gk y) (logVec T B y b) x) * ρ h y +
      ρ h y * shift (axisAt ρ gk y) (vecSide ρ gk y) (logVec T B y b) x =
    shift (axisAt ρ gk y) (vecSide ρ gk y) x (ρ h y *ᵥ x) * ρ h y := by
  have hcont : ∀ g i j, Continuous fun y => ρ g y i j := fun g i j => (hsm g i j).continuous
  set u := logVec T B y b
  set L := vecSide ρ gk y
  obtain ⟨s, hs, hh⟩ := hsgn h b
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : ∀ k, (axisSide T B ρ gk k b ↔ L k u) ∧
      (axisSide T B ρ gk k (h • b) ↔ L k (ρ h y *ᵥ u)) := fun k =>
    ⟨axisSide_iff hdet hsgn hypk hcont y k b, by
      rw [axisSide_iff hdet hsgn hypk hcont y k, hh y]
      exact vecSide_smul_vec ρ gk y k hs0 _⟩
  have hC : shift (axisAt ρ gk y) (axisSide T B ρ gk) b (h • b) =
      shift (axisAt ρ gk y) L u (ρ h y *ᵥ u) := by
    exact finsum_congr fun k => by rw [crossSign_congr (h1 k).1 (h1 k).2]
  have hsC : {k | ¬(L k u ↔ L k (ρ h y *ᵥ u))}.Finite :=
    (finite_separating hdet hsgn hypk hin b (h • b)).subset fun k hk h' => hk
      ((h1 k).1.symm.trans (h'.trans (h1 k).2))
  have hf1 : {k | ¬(L k x ↔ L k u)}.Finite := hF.subset fun k hk e => hk e.symm
  have hf2 : {k | ¬(L k (ρ h y *ᵥ u) ↔ L k (ρ h y *ᵥ x))}.Finite := by
    refine (hF.image (h • ·)).subset fun k hk => ⟨h⁻¹ • k, fun e => hk ?_, smul_inv_smul h k⟩
    rw [← smul_inv_smul h k]
    exact (vecSide_smul hdet hsgn y h _ u).trans (e.trans (vecSide_smul hdet hsgn y h _ x).symm)
  have hf3 : {k | ¬(L k x ↔ L k (ρ h y *ᵥ u))}.Finite :=
    (hf1.union hsC).subset fun k hk => by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hk (hnot.1.trans hnot.2)
  have hsupp : (Function.support fun k =>
      crossSign (K := ℝ) L k u x • axisAt ρ gk y k).Finite :=
    hF.subset fun k hk h => hk (by simp only [crossSign_eq_zero h, zero_smul])
  let f : Matrix (Fin 2) (Fin 2) ℝ →+ Matrix (Fin 2) (Fin 2) ℝ :=
    AddMonoidHom.mk' (fun Z => ρ h y * Z * (ρ h y).adjugate) fun Z Z' => by
      rw [Matrix.mul_add, Matrix.add_mul]
  have hm : shift (axisAt ρ gk y) L (ρ h y *ᵥ u) (ρ h y *ᵥ x) =
      ρ h y * shift (axisAt ρ gk y) L u x * (ρ h y).adjugate := by
    have e : ρ h y * shift (axisAt ρ gk y) L u x * (ρ h y).adjugate =
        f (∑ᶠ k, crossSign (K := ℝ) L k u x • axisAt ρ gk y k) := rfl
    rw [e, f.map_finsum hsupp, shift, ← finsum_comp_equiv (MulAction.toPerm h)]
    refine finsum_congr fun k => ?_
    show crossSign L (h • k) _ _ • axisAt ρ gk y (h • k) =
      ρ h y * (crossSign L k u x • axisAt ρ gk y k) * (ρ h y).adjugate
    have h' : ∀ x, L (h • k) (ρ h y *ᵥ x) ↔ L k x := vecSide_smul hdet hsgn y h k
    rw [axisAt_smul hdet hsgn y h k, Matrix.mul_smul, Matrix.smul_mul,
      crossSign_congr (h' u) (h' x)]
  have hswap : shift (axisAt ρ gk y) L x u = -shift (axisAt ρ gk y) L u x := by
    simp only [shift, crossSign, ← finsum_neg_distrib, ← neg_smul, neg_sub]
  rw [hC, ← shift_add_of_finite _ L hf3 hf2, ← shift_add_of_finite _ L hf1 hsC, hm, hswap,
    Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc (ρ h y * shift (axisAt ρ gk y) L u x),
    Matrix.adjugate_mul, hdet, one_smul, Matrix.mul_one]
  simp only [Matrix.neg_mul, Matrix.sub_mul]
  abel

omit hdet hsm hsgn hyp hypk [Fintype ι] in
/-- An infinitesimal motion of a hyperbolic matrix moves the generator of its axis alike. -/
theorem hasDerivAt_axisMat {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Z : Matrix (Fin 2) (Fin 2) ℝ}
    (h2 : 2 < |M 0 0 0 + M 0 1 1|)
    (hd : ∀ i j, HasDerivAt (fun t => M t i j) ((Z * M 0 - M 0 * Z) i j) 0) (i j : Fin 2) :
    HasDerivAt (fun t => axisMat (M t) i j) ((Z * axisMat (M 0) - axisMat (M 0) * Z) i j) 0 := by
  have htr : (Z * M 0 - M 0 * Z) 0 0 + (Z * M 0 - M 0 * Z) 1 1 = 0 := by
    rw [← Matrix.trace_fin_two, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have ht : HasDerivAt (fun t : ℝ => M t 0 0 + M t 1 1) 0 0 :=
    ((hd 0 0).add (hd 1 1)).congr_deriv htr
  set φ : ℝ → ℝ := fun x => x / |x| / √(x ^ 2 - 4)
  have hx : DifferentiableAt ℝ φ (M 0 0 0 + M 0 1 1) := by
    have hne : M 0 0 0 + M 0 1 1 ≠ 0 := fun h => by rw [h, abs_zero] at h2; linarith
    have hsq : 0 < (M 0 0 0 + M 0 1 1) ^ 2 - 4 := by nlinarith [sq_abs (M 0 0 0 + M 0 1 1)]
    exact (differentiableAt_id.div (differentiableAt_abs hne) (abs_ne_zero.2 hne)).div
      (((differentiableAt_id.pow 2).sub_const 4).sqrt hsq.ne') (Real.sqrt_ne_zero'.2 hsq)
  have hκ : HasDerivAt (fun t : ℝ => φ (M t 0 0 + M t 1 1)) 0 0 := by
    exact (HasDerivAt.comp (h := fun t : ℝ => M t 0 0 + M t 1 1) (0 : ℝ) hx.hasDerivAt
      ht).congr_deriv (mul_zero _)
  have := hκ.mul ((hd i j).sub ((ht.div_const 2).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)))
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · simp only [axisMat, φ, Pi.sub_apply, zero_div, zero_mul,
      sub_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [axisMat, φ, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Pi.mul_apply,
      Pi.sub_apply]

/-- **The derivative of a foot along a twist field**: a part common to all deck elements and the
variation made by the shift between the end of the axis and its translate. -/
theorem exists_fderiv_footCoord (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) {y : ι → ℝ}
    {b : C} {v : ι → ℝ} (hv : IsEdgeVariation T (logVec T B y)
      (fun c => shift (axisAt ρ gk y) (axisSide T B ρ gk) b c *ᵥ logVec T B y c) v)
    (hone : {k : G ⧸ Subgroup.zpowers gk | ¬0 <
      axisForm (axisAt ρ gk y k) (endPlus (axisMat (ρ g y)) (logVec T B y b)) *
      axisForm (axisAt ρ gk y k) (endMinus (axisMat (ρ g y)) (logVec T B y b))}.Finite) :
    ∃ γ : ℝ, ∀ h : G,
      (∀ y, det (of ![ρ h y *ᵥ endMinus (axisMat (ρ g y)) (logVec T B y b),
          endMinus (axisMat (ρ g y)) (logVec T B y b)]) ≠ 0 ∧
        det (of ![endPlus (axisMat (ρ g y)) (logVec T B y b),
          ρ h y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b)]) ≠ 0) →
      fderiv ℝ (footCoord T B ρ g b h) y v = γ + axisFootVar (ρ h y)
        (shift (axisAt ρ gk y) (vecSide ρ gk y) (endPlus (axisMat (ρ g y)) (logVec T B y b))
          (ρ h y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b)) * ρ h y)
        (endPlus (axisMat (ρ g y)) (logVec T B y b))
        (endMinus (axisMat (ρ g y)) (logVec T B y b)) 0 0 := by
  have hcont : ∀ g i j, Continuous fun y => ρ g y i j := fun g i j => (hsm g i j).continuous
  have hF₁ := finite_vecSide_endPlus hdet hsm hsgn hyp hypk hin b hone
  obtain ⟨W, hW, hWv, hWρ⟩ := fderiv_logVec_eq hdet hsm hsgn hypk hin hv
  obtain ⟨ε, μ, hεε, hμ, hMep, hMem, -⟩ := exists_orbit hdet hsgn hyp y b
  obtain ⟨-, -, -, -, -, -, -, hA2, -⟩ := exists_hyperbolic_decomp (hdet g y) (hyp y)
  set A := axisMat (ρ g y) with hAdef
  set u := logVec T B y b with hudef
  set ep := endPlus A u
  set em := endMinus A u
  set M := ρ g y with hMdef
  have hA := axisMat_trace M
  set L := vecSide ρ gk y with hL
  set sh := shift (axisAt ρ gk y) L with hsh
  set Z := sh u ep + W with hZdef
  have hAk : ∀ k, axisAt ρ gk y k 0 0 + axisAt ρ gk y k 1 1 = 0 := fun k =>
    (axisAt_trace_det hdet hypk y k).1
  have hZ : Z 0 0 + Z 1 1 = 0 := by
    have h1 : sh u ep 0 0 + sh u ep 1 1 = 0 := shift_trace _ _ hAk u ep
    simp only [hZdef, Matrix.add_apply]
    linear_combination h1 + hW
  have hscale : ∀ k {x : Fin 2 → ℝ} {t : ℝ}, t ≠ 0 → (L k (t • x) ↔ L k x) :=
    fun k {x t} ht => vecSide_smul_vec ρ gk y k ht x
  have hδ : ∀ h : G, (of fun i j => fderiv ℝ (fun y => ρ h y i j) y v) =
      (Z * ρ h y - ρ h y * Z) + sh ep (ρ h y *ᵥ ep) * ρ h y := fun h => by
    rw [hWρ h, ← shift_mul_endPlus hdet hsm hsgn hypk hin h b hF₁, hZdef]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul]
    abel
  have hMs : sh ep (M *ᵥ ep) = 0 := by
    rw [hMep, hsh, shift]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    have := hscale k (x := ep) (t := ε * μ) (mul_ne_zero (left_ne_zero_of_mul_eq_one hεε)
      (zero_lt_one.trans hμ).ne')
    rw [crossSign_eq_zero this.symm, zero_smul]
  -- the variation of the generator of the axis
  have hδA : ∀ i j, HasDerivAt (fun t : ℝ => axisMat (ρ g (y + t • v)) i j)
      ((Z * A - A * Z) i j) 0 := by
    have hδM : (of fun i j => fderiv ℝ (fun y => ρ g y i j) y v) = Z * M - M * Z := by
      rw [hδ g, ← hMdef, hMs, Matrix.zero_mul, add_zero]
    intro i j
    have h := hasDerivAt_axisMat (M := fun t : ℝ => ρ g (y + t • v)) (Z := Z)
      (by simpa [hMdef] using hyp y) (fun i j => by
        have := hasDerivAt_line (hsm g i j) y v
        simp only [zero_smul, add_zero, ← hMdef]
        rw [← hδM]
        exact this) i j
    simpa only [zero_smul, add_zero, ← hMdef, ← hAdef] using h
  have hδu : ∀ i, HasDerivAt (fun t : ℝ => logVec T B (y + t • v) b i) ((W *ᵥ u) i) 0 := fun i => by
    have h := hasDerivAt_line (contDiff_logVec (T := T) (B := B) b i) y v
    rw [hWv b i, shift] at h
    simpa [crossSign] using h
  have hQ : axisForm A u ≠ 0 := axisForm_ne_zero hdet hsgn hyp y b
  obtain ⟨α, β, hα, hβ⟩ := exists_endPlus_eq_smul hA hA2 hQ ((W - Z) *ᵥ u)
  have hAu : ∀ i, HasDerivAt (fun t : ℝ =>
      (axisMat (ρ g (y + t • v)) *ᵥ logVec T B (y + t • v) b) i)
      (((Z * A - A * Z) *ᵥ u + A *ᵥ (W *ᵥ u)) i) 0 := fun i => by
    have h := hasDerivAt_smul_mulVec (M := fun t => axisMat (ρ g (y + t • v)))
      (v := fun t => logVec T B (y + t • v) b) 1 hδA hδu i
    simpa only [one_smul, zero_smul, add_zero, ← hudef, ← hMdef, ← hAdef] using h
  have hdp : ∀ i, HasDerivAt (fun t : ℝ =>
      endPlus (axisMat (ρ g (y + t • v))) (logVec T B (y + t • v) b) i)
      ((Z *ᵥ ep + α • ep) i) 0 := fun i => by
    refine ((hAu i).add ((hδu i).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    rw [← hα]
    simp only [ep, endPlus, sub_mulVec, mulVec_sub, mulVec_add, mulVec_smul, ← mulVec_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdm : ∀ i, HasDerivAt (fun t : ℝ =>
      endMinus (axisMat (ρ g (y + t • v))) (logVec T B (y + t • v) b) i)
      ((Z *ᵥ em + β • em) i) 0 := fun i => by
    refine ((hAu i).sub ((hδu i).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    rw [← hβ]
    simp only [em, endMinus, sub_mulVec, mulVec_sub, mulVec_smul, ← mulVec_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨β - α, fun h hnd => ?_⟩
  set N := ρ h y
  set δN : Matrix (Fin 2) (Fin 2) ℝ := of fun i j => fderiv ℝ (fun y => ρ h y i j) y v
  have hdN : ∀ i j, HasDerivAt (fun t : ℝ => ρ h (y + t • v) i j) (δN i j) 0 :=
    fun i j => hasDerivAt_line (hsm h i j) y v
  have hline := hasDerivAt_line (contDiff_footCoord hdet hsm hsgn hyp b hnd) y v
  have hNm : ∀ i, HasDerivAt (fun t : ℝ => (ρ h (y + t • v) *ᵥ
      endMinus (axisMat (ρ g (y + t • v))) (logVec T B (y + t • v) b)) i)
      ((δN *ᵥ em + N *ᵥ (Z *ᵥ em + β • em)) i) 0 := fun i => by
    have h1 := hasDerivAt_smul_mulVec (M := fun t => ρ h (y + t • v))
      (v := fun t => endMinus (axisMat (ρ g (y + t • v))) (logVec T B (y + t • v) b)) 1 hdN hdm i
    simpa only [one_smul, zero_smul, add_zero] using h1
  have hNp : ∀ i, HasDerivAt (fun t : ℝ => (ρ h (y + t • v) *ᵥ
      endPlus (axisMat (ρ g (y + t • v))) (logVec T B (y + t • v) b)) i)
      ((δN *ᵥ ep + N *ᵥ (Z *ᵥ ep + α • ep)) i) 0 := fun i => by
    have h1 := hasDerivAt_smul_mulVec (M := fun t => ρ h (y + t • v))
      (v := fun t => endPlus (axisMat (ρ g (y + t • v))) (logVec T B (y + t • v) b)) 1 hdN hdp i
    simpa only [one_smul, zero_smul, add_zero] using h1
  have h1 := hasDerivAt_log_abs_det hNm hdm (by simpa using (hnd y).1)
  have h2 := hasDerivAt_log_abs_det hdp hNp (by simpa using (hnd y).2)
  simp only [zero_smul, add_zero] at h1 h2
  have hval : fderiv ℝ (footCoord T B ρ g b h) y v =
      axisFootVar N δN ep em (Z *ᵥ ep + α • ep) (Z *ᵥ em + β • em) :=
    hline.unique (((h1.sub h2).div_const 2).congr_of_eventuallyEq (.of_forall fun t => rfl))
  rw [hval, show δN = (Z * N - N * Z) + sh ep (N *ᵥ ep) * N from hδ h]
  have hzero : axisFootVar N (0 : Matrix (Fin 2) (Fin 2) ℝ) ep em (α • ep) (β • em) = β - α := by
    have n1 := (hnd y).1
    have n2 := (hnd y).2
    have d1 : ∀ (a c : Fin 2 → ℝ) (t : ℝ),
        det (of ![t • a, c]) + det (of ![a, t • c]) = 2 * t * det (of ![a, c]) := fun a c t => by
      simp only [det_pair, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [axisFootVar, dlogDet, zero_mulVec, zero_add, mulVec_smul]
    rw [d1, d1, mul_div_cancel_right₀ _ n1, mul_div_cancel_right₀ _ n2]
    ring
  have e1 : axisFootVar N ((Z * N - N * Z) + sh ep (N *ᵥ ep) * N) ep em
      (Z *ᵥ ep + α • ep) (Z *ᵥ em + β • em) =
      axisFootVar N (Z * N - N * Z) ep em (Z *ᵥ ep) (Z *ᵥ em) +
        (axisFootVar N 0 ep em (α • ep) (β • em) +
          axisFootVar N (sh ep (N *ᵥ ep) * N) ep em 0 0) := by
    rw [← axisFootVar_add, ← axisFootVar_add, zero_add, add_zero, add_zero]
  rw [e1, axisFootVar_mulVec hZ, hzero, zero_add]

/-- The twist along another axis keeps the difference of two feet, when no axis separates an end
from its translates. -/
theorem fderiv_footCoord_sub_of_forall (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    {y : ι → ℝ} {b : C} {v : ι → ℝ} (hv : IsEdgeVariation T (logVec T B y)
      (fun c => shift (axisAt ρ gk y) (axisSide T B ρ gk) b c *ᵥ logVec T B y c) v)
    (hone : {k : G ⧸ Subgroup.zpowers gk | ¬0 <
      axisForm (axisAt ρ gk y k) (endPlus (axisMat (ρ g y)) (logVec T B y b)) *
      axisForm (axisAt ρ gk y k) (endMinus (axisMat (ρ g y)) (logVec T B y b))}.Finite)
    {hl hr : G} (hnd : ∀ h ∈ ({hl, hr} : Set G), ∀ y,
      det (of ![ρ h y *ᵥ endMinus (axisMat (ρ g y)) (logVec T B y b),
          endMinus (axisMat (ρ g y)) (logVec T B y b)]) ≠ 0 ∧
        det (of ![endPlus (axisMat (ρ g y)) (logVec T B y b),
          ρ h y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b)]) ≠ 0)
    (hsame : ∀ h ∈ ({hl, hr} : Set G), ∀ k,
      (vecSide ρ gk y k (endPlus (axisMat (ρ g y)) (logVec T B y b)) ↔
        vecSide ρ gk y k (ρ h y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b)))) :
    fderiv ℝ (fun y => footCoord T B ρ g b hl y - footCoord T B ρ g b hr y) y v = 0 := by
  obtain ⟨γ, hγ⟩ := exists_fderiv_footCoord hdet hsm hsgn hyp hypk hin hv hone
  have hz : ∀ h ∈ ({hl, hr} : Set G), fderiv ℝ (footCoord T B ρ g b h) y v = γ := by
    intro h hh
    rw [hγ h (hnd h hh), shift, finsum_eq_zero_of_forall_eq_zero fun k => by
      rw [crossSign_eq_zero (hsame h hh k), zero_smul], Matrix.zero_mul]
    simp [axisFootVar, dlogDet, det_pair]
  rw [fderiv_fun_sub ((contDiff_footCoord hdet hsm hsgn hyp b (hnd hl (by simp))).differentiable
      (by simp) y)
    ((contDiff_footCoord hdet hsm hsgn hyp b (hnd hr (by simp))).differentiable (by simp) y),
    _root_.sub_apply, hz hl (by simp), hz hr (by simp), sub_self]

omit hypk in
/-- **The twist along the axis itself moves the foot on the left against the one on the right at
unit speed.** -/
theorem fderiv_footCoord_sub_own (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    {y : ι → ℝ} {b : C} {v : ι → ℝ} (hv : IsEdgeVariation T (logVec T B y)
      (fun c => shift (axisAt ρ g y) (axisSide T B ρ g) b c *ᵥ logVec T B y c) v)
    (hone : ∀ k : G ⧸ Subgroup.zpowers g, k ≠ ((1 : G) : G ⧸ Subgroup.zpowers g) → 0 <
      axisForm (axisAt ρ g y k) (endPlus (axisMat (ρ g y)) (logVec T B y b)) *
      axisForm (axisAt ρ g y k) (endMinus (axisMat (ρ g y)) (logVec T B y b)))
    {hl hr : G} (hnd : ∀ h ∈ ({hl, hr} : Set G), ∀ y,
      det (of ![ρ h y *ᵥ endMinus (axisMat (ρ g y)) (logVec T B y b),
          endMinus (axisMat (ρ g y)) (logVec T B y b)]) ≠ 0 ∧
        det (of ![endPlus (axisMat (ρ g y)) (logVec T B y b),
          ρ h y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b)]) ≠ 0)
    (hsame : ∀ h ∈ ({hl, hr} : Set G), ∀ k, k ≠ ((1 : G) : G ⧸ Subgroup.zpowers g) →
      k ≠ h • ((1 : G) : G ⧸ Subgroup.zpowers g) →
      (vecSide ρ g y k (endPlus (axisMat (ρ g y)) (logVec T B y b)) ↔
        vecSide ρ g y k (ρ h y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b))))
    (hne : ∀ h ∈ ({hl, hr} : Set G),
      h • ((1 : G) : G ⧸ Subgroup.zpowers g) ≠ ((1 : G) : G ⧸ Subgroup.zpowers g))
    (hleft : vecSide ρ g y ((1 : G) : G ⧸ Subgroup.zpowers g)
        (ρ hl y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b)) ∧
      vecSide ρ g y (hl • ((1 : G) : G ⧸ Subgroup.zpowers g))
        (endPlus (axisMat (ρ g y)) (logVec T B y b)))
    (hright : ¬vecSide ρ g y ((1 : G) : G ⧸ Subgroup.zpowers g)
        (ρ hr y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b)) ∧
      ¬vecSide ρ g y (hr • ((1 : G) : G ⧸ Subgroup.zpowers g))
        (endPlus (axisMat (ρ g y)) (logVec T B y b))) :
    fderiv ℝ (fun y => footCoord T B ρ g b hl y - footCoord T B ρ g b hr y) y v = 1 := by
  classical
  set k₀ : G ⧸ Subgroup.zpowers g := ((1 : G) : G ⧸ Subgroup.zpowers g)
  have hone' : {k : G ⧸ Subgroup.zpowers g | ¬0 <
      axisForm (axisAt ρ g y k) (endPlus (axisMat (ρ g y)) (logVec T B y b)) *
      axisForm (axisAt ρ g y k) (endMinus (axisMat (ρ g y)) (logVec T B y b))}.Finite :=
    (Set.finite_singleton k₀).subset fun k hk => Classical.byContradiction fun h => hk (hone k h)
  obtain ⟨γ, hγ⟩ := exists_fderiv_footCoord hdet hsm hsgn hyp hyp hin hv hone'
  obtain ⟨-, -, -, -, -, -, -, hA2, -⟩ := exists_hyperbolic_decomp (hdet g y) (hyp y)
  set A := axisMat (ρ g y)
  set ep := endPlus A (logVec T B y b)
  set em := endMinus A (logVec T B y b)
  have hA := axisMat_trace (ρ g y)
  have hA0 : axisAt ρ g y k₀ = A := axisAt_one hdet hsgn g y
  have hown : ¬vecSide ρ g y k₀ ep := by
    rw [vecSide, hA0, axisForm, mulVec_endPlus hA hA2]
    simp [det_pair]
    exact le_of_eq (by ring)
  have hown' : ∀ h, ¬vecSide ρ g y (h • k₀) (ρ h y *ᵥ ep) := fun h =>
    fun hh => hown ((vecSide_smul hdet hsgn y h k₀ ep).1 hh)
  have hsum : ∀ h ∈ ({hl, hr} : Set G), shift (axisAt ρ g y) (vecSide ρ g y) ep (ρ h y *ᵥ ep) =
      crossSign (K := ℝ) (vecSide ρ g y) k₀ ep (ρ h y *ᵥ ep) • A +
        crossSign (K := ℝ) (vecSide ρ g y) (h • k₀) ep (ρ h y *ᵥ ep) •
          (ρ h y * A * (ρ h y).adjugate) := by
    intro h hh
    rw [shift, finsum_eq_sum_of_support_subset _ (s := {k₀, h • k₀}) fun k hk => by
      by_contra hnot
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hnot
      exact hk (by simp only [crossSign_eq_zero (hsame h hh k hnot.1 hnot.2), zero_smul]),
      Finset.sum_pair (hne h hh).symm, axisAt_smul hdet hsgn y h k₀, hA0]
  have hml : fderiv ℝ (footCoord T B ρ g b hl) y v = γ + 1 := by
    rw [hγ hl (hnd hl (by simp)), hsum hl (by simp)]
    simp only [crossSign, hown, hown' hl, hleft.1, hleft.2, if_true, if_false, sub_zero,
      zero_sub, one_smul, neg_smul]
    rw [← sub_eq_add_neg, Matrix.sub_mul, Matrix.mul_assoc (ρ hl y * A), Matrix.adjugate_mul,
      hdet, one_smul, Matrix.mul_one,
      axisFootVar_twist hA _ (by simpa using mulVec_endPlus hA hA2 _)
        (by simpa using mulVec_endMinus hA hA2 _) (hnd hl (by simp) y).1 (hnd hl (by simp) y).2]
  have hmr : fderiv ℝ (footCoord T B ρ g b hr) y v = γ := by
    rw [hγ hr (hnd hr (by simp)), hsum hr (by simp)]
    simp only [crossSign, hown, hown' hr, hright.1, hright.2, if_false, sub_self, zero_smul,
      add_zero, Matrix.zero_mul]
    simp [axisFootVar, dlogDet, det_pair]
  rw [fderiv_fun_sub ((contDiff_footCoord hdet hsm hsgn hyp b (hnd hl (by simp))).differentiable
      (by simp) y)
    ((contDiff_footCoord hdet hsm hsgn hyp b (hnd hr (by simp))).differentiable (by simp) y),
    _root_.sub_apply, hml, hmr, add_sub_cancel_left]

end Teichmuller.Penner
