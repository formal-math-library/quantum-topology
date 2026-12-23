/-
The twisted Hamiltonian with the fluxes through one line in each direction.
-/
import Canon.Lemmas.Quantum.HallConductance.Assembly

/-!
# Fluxes through one line in each direction

In the form of Hastings and Michalakis the fluxes of a torus pass through the lines `1` of the two
coordinates: the terms next to such a line are turned by the charge of a half torus.  At zero flux
the derivative of this family along a cycle is minus the sum of the currents across the near
boundary of the cut at the line.  So its Hall conductance is `i` times the expectation of the
commutator of the averaged currents of one pair of cuts.

* `Quantum.HallTorus.contDiff_lineTwisted`, `isSelfAdjoint_lineTwisted`, `lineTwisted_zero`: the
  family is smooth and self-adjoint and starts at the Hamiltonian.
* `Quantum.HallTorus.lineDeriv_lineTwisted_eq_cut`: the derivative is a current.
* `Quantum.HallTorus.hallConductance_lineTwisted`: the conductance is that of a pair of cuts.
* `Quantum.HallTorus.norm_hallConductance_lineTwisted_le`: the bound by the linear size alone.
-/

open Finset MeasureTheory LatticeDynamics
open scoped ContDiff

/-- The commutator of a local element with a charge only sees the part of the set of the charge in
the support. -/
theorem LatticeDynamics.HallSystem.commutator_chargeOn_congr {V A ι : Type*} [DecidableEq V]
    [CStarAlgebra A] (d : HallSystem V A ι) {S T T' : Finset V} {a : A} (ha : a ∈ d.P S)
    (h : ∀ x ∈ S, x ∈ T ↔ x ∈ T') :
    d.chargeOn T * a - a * d.chargeOn T = d.chargeOn T' * a - a * d.chargeOn T' := by
  have hS : T ∩ S = T' ∩ S := by
    ext x
    simp only [mem_inter]
    exact and_congr_left fun hx => h x hx
  have key : ∀ U, d.chargeOn U * a - a * d.chargeOn U =
      d.chargeOn (U ∩ S) * a - a * d.chargeOn (U ∩ S) := fun U => by
    have hU : d.chargeOn U = d.chargeOn (U ∩ S) + d.chargeOn (U \ S) :=
      (sum_inter_add_sum_sdiff U S d.q).symm
    have hc : Commute (d.chargeOn (U \ S)) a := d.commute_chargeOn ha (.inr disjoint_sdiff)
    rw [hU, add_mul, mul_add, hc.eq, add_sub_add_right_eq_sub]
  rw [key T, key T', hS]

/-- The expectations in two gapped vectors of one operator at one level agree. -/
theorem LatticeDynamics.IsGappedVector.expectation_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} {ψ ψ' : E}
    {e Δ : ℝ} (h : IsGappedVector H ψ e Δ) (hΔ : 0 < Δ) (h' : IsGappedVector H ψ' e Δ)
    (X : E →L[ℂ] E) : expectation ψ' X = expectation ψ X := by
  have hψ : ψ ≠ 0 := fun h0 => by simpa [h0] using h.norm_eq_one
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 (h.mem_span_of_eigen hΔ h.isSelfAdjoint
    (by rw [sub_self, norm_zero]; positivity) hψ h.eigen (by linarith) h'.eigen (by linarith))
  have hz : ‖z‖ = 1 := by simpa [norm_smul, h.norm_eq_one] using h'.norm_eq_one
  rw [expectation, expectation, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', hz, Complex.ofReal_one, one_pow, one_mul]

namespace Quantum.HallTorus

variable {L m : ℕ} [NeZero L] {h : Finset (Fin 2 → ZMod L) → Observable L m}

/-- The Hamiltonian with the fluxes `θ` through the lines `1` of the two coordinates, for terms of
range `r`. -/
noncomputable abbrev lineTwisted (r : ℝ) (h : Finset (Fin 2 → ZMod L) → Observable L m)
    (θ : Fin 2 → ℝ) : Observable L m :=
  twistedHamiltonian r h (θ 0) 0 (θ 1) 0

/-- The charge of the half torus of the direction `k`. -/
noncomputable abbrev halfCharge (k : Fin 2) : Observable L m :=
  Fermion.charge (siteModes {x | coordinate x k ≤ L / 2})

omit [NeZero L] in
/-- Without the flux through the second line a term is turned if it is next to the first one. -/
theorem twistAngle_zero_right (r : ℝ) (X : Finset (Fin 2 → ZMod L)) (k : Fin 2) (θ : ℝ)
    [Decidable (∃ s ∈ X, |(coordinate s k : ℝ) - 1| < r)] :
    twistAngle r X k θ 0 = if ∃ s ∈ X, |(coordinate s k : ℝ) - 1| < r then θ else 0 := by
  rw [twistAngle]
  split_ifs <;> simp

/-- The twist by the angle zero is trivial. -/
theorem halfTwist_zero (k : Fin 2) (A : Observable L m) : halfTwist k 0 A = A := by
  have h : (Complex.I * ((0 : ℝ) : ℂ)) • halfCharge (L := L) (m := m) k = 0 := by
    rw [Complex.ofReal_zero, mul_zero]
    exact zero_smul ℂ (halfCharge k)
  rw [halfTwist, h]
  simp

/-- The half twist is a smooth function of the angle and the observable. -/
theorem contDiff_halfTwist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : Fin 2)
    {a : E → ℝ} {A : E → Observable L m} (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ fun x => halfTwist k (a x) (A x) := by
  let +nondep : NormedAlgebra ℚ (Observable L m) := .restrictScalars ℚ ℂ _
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : Observable L m → Observable L m) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hgen : ContDiff ℝ ∞ fun x => (Complex.I * (a x : ℂ)) • halfCharge (L := L) (m := m) k :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ha)).smul contDiff_const
  exact ((hexp.comp hgen).mul hA).mul (hexp.comp hgen.neg)

/-- The half twist keeps self-adjoint observables self-adjoint. -/
theorem isSelfAdjoint_halfTwist (k : Fin 2) (a : ℝ) {A : Observable L m} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (halfTwist k a A) := by
  have hs : star ((Complex.I * (a : ℂ)) • halfCharge (L := L) (m := m) k) =
      -((Complex.I * (a : ℂ)) • halfCharge (L := L) (m := m) k) := by
    rw [star_smul, (Fermion.isSelfAdjoint_charge _).star_eq,
      show star (Complex.I * (a : ℂ)) = -(Complex.I * a) by simp]
    exact neg_smul (R := ℂ) (M := Observable L m) _ _
  have h1 : NormedSpace.exp (-((Complex.I * (a : ℂ)) • halfCharge (L := L) (m := m) k)) =
      star (NormedSpace.exp ((Complex.I * (a : ℂ)) • halfCharge (L := L) (m := m) k)) := by
    rw [NormedSpace.star_exp, hs]
  rw [halfTwist, h1]
  exact hA.conjugate _

/-- The derivative of the half twist at the angle zero. -/
theorem hasDerivAt_halfTwist (k : Fin 2) (A : Observable L m) :
    HasDerivAt (fun t : ℝ => halfTwist k t A)
      (Complex.I • (halfCharge k * A - A * halfCharge k)) 0 := by
  refine (hasDerivAt_exp_conj (R := Observable L m) (halfCharge k) A).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [halfTwist, mul_smul]

variable (r : ℝ) (h)

/-- The family with fluxes through lines is smooth. -/
theorem contDiff_lineTwisted : ContDiff ℝ ∞ (lineTwisted r h) := by
  classical
  refine ContDiff.sum fun X _ => contDiff_halfTwist 0 ?_ (contDiff_halfTwist 1 ?_ contDiff_const)
  all_goals
    simp only [twistAngle_zero_right]
    split_ifs
    exacts [contDiff_apply ℝ ℝ _, contDiff_const]

variable {h} in
/-- The family with fluxes through lines is self-adjoint when the terms are. -/
theorem isSelfAdjoint_lineTwisted (hh : ∀ X, IsSelfAdjoint (h X)) (θ : Fin 2 → ℝ) :
    IsSelfAdjoint (lineTwisted r h θ) :=
  isSelfAdjoint_sum (R := Observable L m) _ fun X _ =>
    isSelfAdjoint_halfTwist 0 _ (isSelfAdjoint_halfTwist 1 _ (hh X))

/-- At zero flux the family with fluxes through lines is the sum of the terms. -/
theorem lineTwisted_zero : lineTwisted r h 0 = ∑ X, h X := by
  refine sum_congr rfl fun X _ => ?_
  have h0 : ∀ k, twistAngle r X k 0 0 = 0 := fun k => by
    classical
    simp [twistAngle_zero_right]
  simp only [Pi.zero_apply, h0, halfTwist_zero]

open Classical in
/-- The derivative at zero flux along a cycle: the commutators of the charge of a half torus with
the terms next to the line. -/
theorem lineDeriv_lineTwisted (k : Fin 2) :
    lineDeriv ℝ (lineTwisted r h) 0 (Pi.single k 1) =
      ∑ X, if ∃ s ∈ X, |(coordinate s k : ℝ) - 1| < r then
        Complex.I • (halfCharge k * h X - h X * halfCharge k) else 0 := by
  refine HasLineDerivAt.lineDeriv (HasDerivAt.fun_sum fun X _ => ?_)
  have h0 : ∀ k, twistAngle r X k 0 0 = 0 := fun k => by simp [twistAngle_zero_right]
  have key : ∀ t : ℝ, halfTwist 0 (twistAngle r X 0 ((0 + t • (Pi.single k 1 : Fin 2 → ℝ)) 0) 0)
      (halfTwist 1 (twistAngle r X 1 ((0 + t • (Pi.single k 1 : Fin 2 → ℝ)) 1) 0) (h X)) =
      halfTwist k (twistAngle r X k t 0) (h X) := by
    intro t
    fin_cases k <;> simp [h0, halfTwist_zero]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall key)
  simp only [twistAngle_zero_right]
  split_ifs
  · exact hasDerivAt_halfTwist k (h X)
  · exact hasDerivAt_const _ _

/-- The coordinates of a site are at least `1`. -/
theorem one_le_coordinate (x : Fin 2 → ZMod L) (k : Fin 2) : 1 ≤ coordinate x k := by
  have := Nat.pos_of_ne_zero (NeZero.ne L)
  rw [coordinate]
  split_ifs <;> omega

/-- The coordinates of a site are at most `L`. -/
theorem coordinate_le (x : Fin 2 → ZMod L) (k : Fin 2) : coordinate x k ≤ L := by
  have := (x k).val_lt
  rw [coordinate]
  split_ifs <;> omega

/-- The signed distance from the line `1` is the coordinate less one, reduced modulo `L`. -/
theorem torusCut_one (x : Fin 2 → ZMod L) (k : Fin 2) :
    torusCut k 1 x = if 2 * (coordinate x k - 1) ≤ L then (coordinate x k : ℤ) - 1
      else (coordinate x k : ℤ) - 1 - L := by
  have h1 := one_le_coordinate x k
  have h2 := coordinate_le x k
  have h3 : ((coordinate x k : ℕ) : ZMod L) = x k := by
    rw [coordinate]
    split_ifs with h0
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero _).1 h0).symm
    · exact ZMod.natCast_zmod_val _
  refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_⟩
  · split_ifs <;> push_cast <;> simp [h3]
  · split_ifs <;> constructor <;> omega

open Classical in
/-- The terms that are turned next to a line carry minus the current across the near boundary of
the cut at the line. -/
theorem ite_commutator_halfCharge_eq (hh : ∀ X, IsChargeConservingTerm X (h X)) {R : ℕ} {r : ℝ}
    (hRr : R ≤ r) (hrR : r ≤ R + 1) (hL : 16 * (R + 1) < L) (k : Fin 2) (X : ShortSet L R) :
    (if ∃ s ∈ X.1, |(coordinate s k : ℝ) - 1| < r then
        Complex.I • (halfCharge k * h X.1 - h X.1 * halfCharge k) else 0) =
      -(if (torusSystem h hh R).anchor X ∈ nearCut (torusCut k 1) (3 * R) then
        (torusSystem h hh R).cutCurrent (torusCut k 1) X else 0) := by
  set d := torusSystem h hh R
  set u := torusCut (L := L) k 1
  have hclose : ∀ x ∈ X.1, ∀ y ∈ X.1, (u x).natAbs ≤ 4 * (R + 1) → (u y - u x).natAbs ≤ R := by
    intro x hx y hy hux
    have hδ := (torusDist_le_iff y x R).1 (X.2 y hy x hx) k
    have := torusCut_add (w := 4 * (R + 1)) (by omega) (k := k) (c := 1) (x := x) (y := y)
      (δ := (y k - x k).valMinAbs) (by omega) (by simp) hux
    simp only [u]
    omega
  have hreal : ∀ x : Fin 2 → ZMod L, |(coordinate x k : ℝ) - 1| < r → coordinate x k - 1 ≤ R := by
    intro x hx
    have h1 := (abs_lt.1 hx).2.trans_le hrR
    have h2 : (coordinate x k : ℝ) < ((R + 2 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 h2
    omega
  have hreal' : ∀ x : Fin 2 → ZMod L, ¬ |(coordinate x k : ℝ) - 1| < r →
      R ≤ coordinate x k - 1 := by
    intro x hx
    have h0 : (1 : ℝ) ≤ coordinate x k := by exact_mod_cast one_le_coordinate x k
    rw [abs_of_nonneg (by linarith), not_lt] at hx
    have h2 : ((R + 1 : ℕ) : ℝ) ≤ (coordinate x k : ℝ) := by push_cast; linarith
    have := Nat.cast_le.1 h2
    omega
  have hmem : h X.1 ∈ d.P X.1 := d.term_mem X
  split_ifs with h1 h2 h2
  · have hhalf : halfCharge k = d.chargeOn (univ.filter fun x => coordinate x k ≤ L / 2) :=
      charge_siteModes _
    obtain ⟨s, hs, hsr⟩ := h1
    have hs1 := hreal s hsr
    have hus : u s = (coordinate s k : ℤ) - 1 := by
      simp only [u, torusCut_one]
      rw [if_pos (by omega)]
    have h1s := one_le_coordinate s k
    rw [HallSystem.cutCurrent, hhalf, d.commutator_chargeOn_congr hmem (T' := posCut u)
      fun x hx => ?_]
    · exact (congrArg (Complex.I • ·) (neg_sub _ _).symm).trans
        (smul_neg (A := Observable L m) Complex.I _)
    have hx1 := hclose s hs x hx (by omega)
    have h1x := one_le_coordinate x k
    have h2x := coordinate_le x k
    have hux : u x = _ := torusCut_one x k
    simp only [mem_filter, mem_univ, true_and, mem_posCut]
    split_ifs at hux <;> omega
  · refine absurd ?_ h2
    obtain ⟨s, hs, hsr⟩ := h1
    have hs1 := hreal s hsr
    have h1s := one_le_coordinate s k
    have hus : u s = (coordinate s k : ℤ) - 1 := by
      simp only [u, torusCut_one]
      rw [if_pos (by omega)]
    have hx1 := hclose s hs _ (X.anchor_mem ⟨s, hs⟩) (by omega)
    rw [mem_nearCut]
    show (u X.anchor).natAbs ≤ 3 * R
    omega
  · rw [zero_eq_neg, HallSystem.cutCurrent]
    have hc : Commute (d.chargeOn (posCut u)) (h X.1) := by
      refine d.commute_chargeOn hmem ?_
      rw [or_iff_not_imp_left, not_subset]
      rintro ⟨z, hz, hzu⟩
      rw [disjoint_left]
      intro y hy hyu
      rw [mem_posCut] at hzu hyu
      have ha := X.anchor_mem ⟨y, hy⟩
      rw [mem_nearCut] at h2
      replace h2 : (u X.anchor).natAbs ≤ 3 * R := h2
      have hya := hclose _ ha y hy (by omega)
      have hyz := hclose y hy z hz (by omega)
      have hy1 := hreal' y fun hlt => h1 ⟨y, hy, hlt⟩
      have h1y := one_le_coordinate y k
      have h2y := coordinate_le y k
      have huy : u y = _ := torusCut_one y k
      split_ifs at huy <;> omega
    show Complex.I • (h X.1 * d.chargeOn (posCut u) - d.chargeOn (posCut u) * h X.1) = 0
    rw [hc.eq, sub_self, smul_zero]
  · rw [neg_zero]

/-- **The derivative of the fluxes through lines is a current.**  At zero flux the derivative along
a cycle is minus the sum of the currents across the near boundary of the cut at the line. -/
theorem lineDeriv_lineTwisted_eq_cut (hh : ∀ X, IsChargeConservingTerm X (h X)) {R : ℕ}
    (hsupp : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) {r : ℝ} (hRr : R ≤ r)
    (hrR : r ≤ R + 1) (hL : 16 * (R + 1) < L) (k : Fin 2) :
    lineDeriv ℝ (lineTwisted r h) 0 (Pi.single k 1) =
      -∑ i ∈ univ.filter
        (fun i => (torusSystem h hh R).anchor i ∈ nearCut (torusCut k 1) (3 * R)),
        (torusSystem h hh R).cutCurrent (torusCut k 1) i := by
  classical
  rw [lineDeriv_lineTwisted, ← sum_shortSet h hsupp _ fun X hX => by simp [hX], sum_filter,
    ← sum_neg_distrib]
  exact sum_congr rfl fun X _ => ite_commutator_halfCharge_eq h hh hRr hrR hL k X

variable {h} {R : ℕ} (hsupp : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) {r : ℝ}
  {W : ℝ → ℝ} (hW : Integrable W) {ψ : EuclideanSpace ℂ (Finset (Mode L m))}
  (hσ : hallConductance (lineTwisted r h) = Complex.I * expectation ψ
    (smearedEvolution W (∑ X, h X) (lineDeriv ℝ (lineTwisted r h) 0 (Pi.single 0 1)) *
        smearedEvolution W (∑ X, h X) (lineDeriv ℝ (lineTwisted r h) 0 (Pi.single 1 1)) -
      smearedEvolution W (∑ X, h X) (lineDeriv ℝ (lineTwisted r h) 0 (Pi.single 1 1)) *
        smearedEvolution W (∑ X, h X) (lineDeriv ℝ (lineTwisted r h) 0 (Pi.single 0 1))))

include hsupp hσ in
/-- **The Hall conductance for fluxes through lines is that of one pair of cuts.** -/
theorem hallConductance_lineTwisted (hh : ∀ X, IsChargeConservingTerm X (h X)) (hRr : R ≤ r)
    (hrR : r ≤ R + 1) (hL : 16 * (R + 1) < L) :
    hallConductance (lineTwisted r h) =
      Complex.I * (torusSystem h hh R).torusCurrentPair W ψ (1, 1) := by
  set d := torusSystem h hh R
  have hH : d.hamiltonian = ∑ X, h X := hamiltonian_torusSystem h hh hsupp
  have hD : ∀ k, smearedEvolution W (∑ X, h X)
      (lineDeriv ℝ (lineTwisted r h) 0 (Pi.single k 1)) = -d.nearCurrent W (torusCut k 1) := by
    intro k
    rw [lineDeriv_lineTwisted_eq_cut h hh hsupp hRr hrR hL k, ← hH, ← one_smul ℂ (Finset.sum _ _)]
    refine (smearedEvolution_neg_smul W d.hamiltonian _ _).trans ?_
    rw [neg_smul, one_smul]
    rfl
  have hneg : ∀ a b : Observable L m, -a * -b = a * b := fun a b =>
    ContinuousLinearMap.ext fun v => by simp [mul_apply_eq_comp]
  rw [hσ, hD, hD, hneg, hneg]
  rfl

include hW hσ in
/-- The Hall conductance for fluxes through lines is bounded by the linear size and the bounds of
the model. -/
theorem norm_hallConductance_lineTwisted_le (hψ : ‖ψ‖ = 1) {J : ℝ} (hJ : 0 ≤ J)
    (hh : ∀ X, IsChargeConservingTerm X (h X)) (hJh : ∀ X, ‖h X‖ ≤ J) {L₀ : ℕ} (hL₀ : L ≤ L₀) :
    ‖hallConductance (lineTwisted r h)‖ ≤
      2 * ((∫ t, |W t|) * (2 ^ L₀ ^ 2 * (2 * J * (L₀ ^ 2 * m)))) ^ 2 := by
  classical
  have hHsa : IsSelfAdjoint (∑ X, h X : Observable L m) :=
    isSelfAdjoint_sum (R := Observable L m) _ fun X _ => (hh X).1
  set T : ℝ := (∫ t, |W t|) * (2 ^ L₀ ^ 2 * (2 * J * ((L₀ : ℝ) ^ 2 * m)))
  have hcard : (Fintype.card (Finset (Fin 2 → ZMod L)) : ℝ) ≤ 2 ^ L₀ ^ 2 := by
    simp only [Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    exact pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_left hL₀ 2)
  have hQ : ∀ k, ‖halfCharge (L := L) (m := m) k‖ ≤ (L₀ : ℝ) ^ 2 * m := by
    intro k
    rw [halfCharge, charge_siteModes]
    refine (norm_sum_le_of_le _ fun x _ => norm_charge_site_le x).trans ?_
    rw [sum_const, nsmul_eq_mul]
    gcongr
    have hc : (univ.filter fun x : Fin 2 → ZMod L => coordinate x k ≤ L / 2).card ≤ L₀ ^ 2 :=
      (card_le_univ _).trans (by simpa [ZMod.card] using Nat.pow_le_pow_left hL₀ 2)
    exact_mod_cast hc
  have hK : ∀ k, ‖smearedEvolution W (∑ X, h X)
      (lineDeriv ℝ (lineTwisted r h) 0 (Pi.single k 1))‖ ≤ T := by
    intro k
    refine (norm_smearedEvolution_le hW hHsa _).trans
      (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun t => abs_nonneg _))
    rw [lineDeriv_lineTwisted]
    refine (norm_sum_le_of_le _ (n := fun _ => 2 * J * ((L₀ : ℝ) ^ 2 * m)) fun X _ => ?_).trans ?_
    · split_ifs
      · rw [norm_smul, Complex.norm_I, one_mul]
        refine (norm_commutator_le _ _).trans ?_
        rw [mul_assoc, mul_assoc, mul_comm J]
        gcongr
        exacts [hQ k, hJh X]
      · rw [norm_zero]
        positivity
    · rw [sum_const, nsmul_eq_mul, card_univ]
      gcongr
  rw [hσ, norm_mul, Complex.norm_I, one_mul]
  refine (norm_expectation_le hψ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [hψ, mul_one]
  refine (norm_commutator_le _ _).trans ?_
  rw [sq, ← mul_assoc]
  have hT : 0 ≤ T := (norm_nonneg _).trans (hK 0)
  gcongr
  · exact hK 0
  · exact hK 1

end Quantum.HallTorus
