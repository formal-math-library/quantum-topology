/-
The values of small circles round a surface in a commutative group.
-/
import Canon.Bridge.Proofs.SimplyConnectedFour.PuncturedPlane
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.PlaneLinear
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The values of small circles round a surface

For a map `E` of `P × ℂ` to a space, a homomorphism of the fundamental group of a subset `S` to a
commutative group has one value on the small circles `t ↦ E (x, r e^{2πit})` as long as `x` moves
in a path along which the punctured small discs stay in `S`.  In a punctured disc every closed
curve has value one if a circle does, and the image of a circle under an invertible linear map has
the value of the circle to the power of the sign of the determinant.

## Main results

* `SimplyConnectedFour.transport_circle_eq_of_path`: circles along a path.
* `SimplyConnectedFour.transport_linearCircle`: the image of a circle under a linear map.
* `SimplyConnectedFour.transport_eq_one_of_circle`: closed curves in a punctured disc.
-/

open Set Metric Topology Function Canon.Skein
open HandleCalculus.Wall (planeSign exists_planePath)
open scoped Real ComplexConjugate

noncomputable section

namespace SimplyConnectedFour

/-- The point of the unit circle at the time `t`, of period one. -/
def turn (t : ℝ) : ℂ := Complex.exp ((2 * π * t : ℝ) * Complex.I)

theorem continuous_turn : Continuous turn := by
  unfold turn; fun_prop

theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem turn_ne_zero (t : ℝ) : turn t ≠ 0 := Complex.exp_ne_zero _

theorem periodic_turn : Periodic turn 1 := fun t => by
  simp only [turn]
  rw [show ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
    ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- The circle runs backwards as the conjugate. -/
theorem turn_neg (t : ℝ) : turn (-t) = conj (turn t) := by
  simp only [turn, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  congr 1
  ring

variable {M : Type*} [TopologicalSpace M] {S : Set M} [PathConnectedSpace ↥S] {x₀ : ↥S}
  {G : Type*} [CommGroup G] {ρ : FundamentalGroup ↥S x₀ →* G}

/-- The start of a closed curve does not matter. -/
theorem transport_comp_addRight {c : C(ℝ, ↥S)} (hc : Periodic c 1) (a : ℝ) :
    transport ρ (c.comp ⟨(· + a), continuous_add_const a⟩) 0 1 = transport ρ c 0 1 := by
  rw [transport_comp]
  simp only [ContinuousMap.coe_mk, zero_add]
  have h := transport_add_one (ρ := ρ) hc 0 a
  rw [zero_add, add_comm a] at h
  rw [← transport_mul c a 0 (1 + a), ← transport_mul c 0 1 (1 + a), h, mul_left_comm,
    transport_mul, transport_self, mul_one]

/-- A closed curve run backwards has the inverse value. -/
theorem transport_comp_neg {c : C(ℝ, ↥S)} (hc : Periodic c 1) :
    transport ρ (c.comp ⟨Neg.neg, continuous_neg⟩) 0 1 = (transport ρ c 0 1)⁻¹ := by
  rw [transport_comp, transport_inv]
  simp only [ContinuousMap.coe_mk, neg_zero]
  have h := transport_add_one (ρ := ρ) hc 0 (-1)
  simpa using h.symm

variable {P : Type*} [TopologicalSpace P] {E : P × ℂ → M}

/-- A radius about `x` for which the punctured disc lies in `S`. -/
def IsGoodRadius (S : Set M) (E : P × ℂ → M) (x : P) (r : ℝ) : Prop :=
  0 < r ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r → E (x, w) ∈ S

omit [TopologicalSpace M] [PathConnectedSpace ↥S] [TopologicalSpace P] in
/-- Smaller radii are good. -/
theorem IsGoodRadius.mono {x : P} {r s : ℝ} (h : IsGoodRadius S E x r) (hs : 0 < s) (hsr : s ≤ r) :
    IsGoodRadius S E x s :=
  ⟨hs, fun w hw hws => h.2 w hw (hws.trans hsr)⟩

omit [PathConnectedSpace ↥S] in
/-- Along a compact set with an open neighbourhood whose points off the zero section go to `S`
there is a good radius. -/
theorem exists_goodRadius (hE : Continuous E) {K : Set P} (hK : IsCompact K) {U : Set M}
    (hU : IsOpen U) (h0 : ∀ x ∈ K, E (x, 0) ∈ U)
    (hUS : ∀ x ∈ K, ∀ w : ℂ, w ≠ 0 → E (x, w) ∈ U → E (x, w) ∈ S) :
    ∃ r > 0, ∀ x ∈ K, IsGoodRadius S E x r := by
  obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : ℂ)))
    (hU.preimage hE) fun z hz => by
      obtain ⟨x, w⟩ := z
      obtain ⟨hx, rfl : w = 0⟩ := hz
      exact h0 x hx
  obtain ⟨r, hr, hrv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (h0v rfl))
  exact ⟨r, hr, fun x hx => ⟨hr, fun w hw hwr => hUS x hx w hw
    (huv (mk_mem_prod (hKu hx) (hrv (mem_closedBall_zero_iff.2 hwr))))⟩⟩

omit [PathConnectedSpace ↥S] in
/-- A good radius gives a circle. -/
theorem IsGoodRadius.exists_circle {x : P} {r : ℝ} (h : IsGoodRadius S E x r) (hE : Continuous E) :
    ∃ c : C(ℝ, ↥S), ∀ t, (c t : M) = E (x, r * turn t) :=
  ⟨⟨fun t => ⟨E (x, r * turn t), h.2 _ (mul_ne_zero (Complex.ofReal_ne_zero.2 h.1.ne')
      (turn_ne_zero t)) (by rw [norm_mul, norm_turn, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h.1.le])⟩,
    (hE.comp (continuous_const.prodMk (continuous_const.mul continuous_turn))).subtype_mk _⟩,
    fun _ => rfl⟩

/-- **Circles along a path have one value.** -/
theorem transport_circle_eq_of_path (hE : Continuous E) {x y : P} (γ : Path x y) {U : Set M}
    (hU : IsOpen U) (h0 : ∀ s, E (γ s, 0) ∈ U)
    (hUS : ∀ s, ∀ w : ℂ, w ≠ 0 → E (γ s, w) ∈ U → E (γ s, w) ∈ S) {r r' : ℝ}
    (hr : IsGoodRadius S E x r) (hr' : IsGoodRadius S E y r') {c c' : C(ℝ, ↥S)}
    (hc : ∀ t, (c t : M) = E (x, r * turn t)) (hc' : ∀ t, (c' t : M) = E (y, r' * turn t)) :
    transport ρ c 0 1 = transport ρ c' 0 1 := by
  obtain ⟨ε, hε, hgood⟩ := exists_goodRadius (S := S) hE
    (isCompact_range γ.continuous) hU (by rintro _ ⟨s, rfl⟩; exact h0 s)
    (by rintro _ ⟨s, rfl⟩; exact hUS s)
  set δ := min ε (min r r')
  have hδ : 0 < δ := lt_min hε (lt_min hr.1 hr'.1)
  let σ : ℝ → ℝ := fun s => max 0 (min 1 s)
  let m : ℝ → ℝ := fun s => max δ (max (r * (1 - 3 * σ s)) (r' * (3 * σ s - 2)))
  let X : ℝ → P := fun s => γ.extend (3 * σ s - 1)
  have hσ : ∀ s, 0 ≤ σ s ∧ σ s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hm0 : ∀ s, 0 < m s := fun s => hδ.trans_le (le_max_left _ _)
  have hgd : ∀ s, IsGoodRadius S E (X s) (m s) := fun s => by
    obtain ⟨h1, h2⟩ := hσ s
    rcases le_or_gt (σ s) (1 / 3) with h | h
    · have hX : X s = x := γ.extend_of_le_zero (by linarith)
      rw [hX]
      refine hr.mono (hm0 s) (max_le ((min_le_right _ _).trans (min_le_left _ _)) (max_le ?_ ?_))
      · nlinarith [hr.1]
      · nlinarith [hr.1, hr'.1]
    rcases le_or_gt (2 / 3) (σ s) with h' | h'
    · have hX : X s = y := γ.extend_of_one_le (by linarith)
      rw [hX]
      refine hr'.mono (hm0 s) (max_le ((min_le_right _ _).trans (min_le_right _ _)) (max_le ?_ ?_))
      · nlinarith [hr.1, hr'.1]
      · nlinarith [hr'.1]
    · refine (hgood (X s) ?_).mono (hm0 s) (max_le (min_le_left _ _) (max_le ?_ ?_))
      · exact γ.extend_range ▸ mem_range_self _
      · nlinarith [hr.1, hε]
      · nlinarith [hr'.1, hε]
  have hmem : ∀ q : ℝ × ℝ, E (X q.1, m q.1 * turn q.2) ∈ S := fun q =>
    (hgd q.1).2 _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hm0 _).ne') (turn_ne_zero _))
      (by rw [norm_mul, norm_turn, mul_one, Complex.norm_real, Real.norm_of_nonneg (hm0 _).le])
  let F : C(ℝ × ℝ, ↥S) := ⟨fun q => ⟨_, hmem q⟩, by
    refine Continuous.subtype_mk (hE.comp (Continuous.prodMk ?_ ?_)) _
    · exact γ.continuous_extend.comp (by fun_prop)
    · exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
        (continuous_turn.comp continuous_snd)⟩
  refine loopTransport_eq_of_homotopy F (fun s => Subtype.ext ?_) (fun t => Subtype.ext ?_)
    fun t => Subtype.ext ?_
  · show E (X s, m s * turn 1) = E (X s, m s * turn 0)
    rw [← periodic_turn 0, zero_add]
  · show _ = E (X 0, m 0 * turn t)
    have hs : σ 0 = 0 := by simp [σ]
    have hm : m 0 = r := by
      simp only [m, hs, mul_zero, sub_zero, mul_one, zero_sub]
      rw [max_eq_left (by nlinarith [hr.1, hr'.1] : r' * -2 ≤ r),
        max_eq_right ((min_le_right _ _).trans (min_le_left _ _))]
    rw [hc, hm, show X 0 = x from γ.extend_of_le_zero (by rw [hs]; norm_num)]
  · show _ = E (X 1, m 1 * turn t)
    have hs : σ 1 = 1 := by simp [σ]
    have hm : m 1 = r' := by
      simp only [m, hs, mul_one]
      norm_num
      rw [max_eq_right (by nlinarith [hr.1, hr'.1] : -(r * 2) ≤ r'),
        max_eq_right ((min_le_right _ _).trans (min_le_right _ _))]
    rw [hc', hm, show X 1 = y from γ.extend_of_one_le (by rw [hs]; norm_num)]

/-- The two circles about one point have one value. -/
theorem transport_circle_eq (hE : Continuous E) {x : P} {U : Set M} (hU : IsOpen U)
    (h0 : E (x, 0) ∈ U) (hUS : ∀ w : ℂ, w ≠ 0 → E (x, w) ∈ U → E (x, w) ∈ S) {r r' : ℝ}
    (hr : IsGoodRadius S E x r) (hr' : IsGoodRadius S E x r') {c c' : C(ℝ, ↥S)}
    (hc : ∀ t, (c t : M) = E (x, r * turn t)) (hc' : ∀ t, (c' t : M) = E (x, r' * turn t)) :
    transport ρ c 0 1 = transport ρ c' 0 1 :=
  transport_circle_eq_of_path hE (Path.refl x) hU (fun _ => h0) (fun _ => hUS) hr hr' hc hc'

/-- A nonzero point goes to a nonzero point under an invertible map of the plane. -/
theorem planeMap_ne_zero {A : ℂ →L[ℝ] ℂ} (hA : A.det ≠ 0) {w : ℂ} (hw : w ≠ 0) : A w ≠ 0 :=
  fun h => hw ((LinearMap.equivOfDetNeZero (A : ℂ →ₗ[ℝ] ℂ) hA).map_eq_zero_iff.1 h)

variable {φ : ℂ → M} {R : ℝ}

/-- **The image of a circle under an invertible linear map** has the value of the circle to the
power of the sign of the determinant. -/
theorem transport_linearCircle (hφ : Continuous φ) {U : Set M} (hU : IsOpen U) (h0 : φ 0 ∈ U)
    (hUS : ∀ w : ℂ, w ≠ 0 → φ w ∈ U → φ w ∈ S) {A : ℂ →L[ℝ] ℂ} (hA : A.det ≠ 0) {r : ℝ}
    (hr : 0 < r) (hrA : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r → φ (A w) ∈ S) (hR : 0 < R)
    (hRS : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ R → φ w ∈ S) {c c₀ : C(ℝ, ↥S)}
    (hc : ∀ t, (c t : M) = φ (A (r * turn t))) (hc₀ : ∀ t, (c₀ t : M) = φ (R * turn t)) :
    transport ρ c 0 1 = transport ρ c₀ 0 1 ^ planeSign A := by
  let N : ℂ × (ℂ →L[ℝ] ℂ) → ℂ := fun q => q.2 q.1
  let E' : (ℂ →L[ℝ] ℂ) × ℂ → M := fun q => φ (q.1 q.2)
  have hE' : Continuous E' := hφ.comp (continuous_fst.clm_apply continuous_snd)
  obtain ⟨B, hB, hsign, hval⟩ : ∃ B : ℂ →L[ℝ] ℂ, (0 < A.det * B.det) ∧ (∀ w, ‖B w‖ = ‖w‖) ∧
      ∀ c' : C(ℝ, ↥S), (∀ t, (c' t : M) = φ (B (R * turn t))) →
        transport ρ c' 0 1 = transport ρ c₀ 0 1 ^ planeSign A := by
    rcases lt_or_gt_of_ne hA with h | h
    · refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ), ?_, fun w => by simp, fun c' hc' => ?_⟩
      · have : ((Complex.conjCLE : ℂ →L[ℝ] ℂ)).det = -1 := Complex.det_conjAe
        rw [this]; linarith
      · rw [planeSign, if_neg h.not_gt, zpow_neg_one, ← transport_comp_neg (ρ := ρ)
          (c := c₀) fun t => Subtype.ext (by rw [hc₀, hc₀, periodic_turn])]
        refine congrArg (fun c => transport ρ c 0 1) (ContinuousMap.ext fun t => Subtype.ext ?_)
        refine (hc' t).trans (Eq.trans ?_ (hc₀ (-t)).symm)
        simp [turn_neg]
    · refine ⟨ContinuousLinearMap.id ℝ ℂ, ?_, fun w => rfl, fun c' hc' => ?_⟩
      · rwa [show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id, mul_one]
      rw [planeSign, if_pos h, zpow_one]
      exact congrArg (fun c => transport ρ c 0 1)
        (ContinuousMap.ext fun t => Subtype.ext ((hc' t).trans (hc₀ t).symm))
  obtain ⟨L, hL, hLdet, hL0, hL1⟩ := exists_planePath hB
  let γ : Path A B :=
    { toFun := fun s => L s
      continuous_toFun := hL.continuous.comp continuous_subtype_val
      source' := hL0 0 le_rfl
      target' := hL1 1 le_rfl }
  have hRB : IsGoodRadius S E' B R := ⟨hR, fun w hw hwR => hRS _
    (norm_ne_zero_iff.1 (hsign w ▸ norm_ne_zero_iff.2 hw)) ((hsign w).symm ▸ hwR)⟩
  obtain ⟨c', hc'⟩ := hRB.exists_circle hE'
  rw [← hval c' hc']
  refine transport_circle_eq_of_path hE' γ hU (fun s => ?_) (fun s w hw => hUS _ ?_)
    ⟨hr, hrA⟩ hRB hc hc'
  · show φ ((γ s) 0) ∈ U
    rwa [map_zero]
  · exact planeMap_ne_zero (hLdet _) hw

/-- **In a punctured disc every closed curve has value one if a circle does.** -/
theorem transport_eq_one_of_circle (hφ : Continuous φ) (hR : 0 < R)
    (hRS : ∀ w : ℂ, w ≠ 0 → ‖w‖ < R → φ w ∈ S) {c₀ : C(ℝ, ↥S)}
    (hc₀ : ∀ t, (c₀ t : M) = φ ((R / 2 : ℝ) * turn t)) (h₀ : transport ρ c₀ 0 1 = 1)
    {c : C(ℝ, ↥S)} {u : ℝ → ℂ} (hu : Continuous u) (hu0 : ∀ t, u t ≠ 0) (huR : ∀ t, ‖u t‖ < R)
    (hu1 : u 1 = u 0) (hc : ∀ t, (c t : M) = φ (u t)) :
    transport ρ c 0 1 = 1 := by
  let q : ℂ → ℂ := fun L => (R / (1 + ‖Complex.exp L‖) : ℝ) * Complex.exp L
  have hq : ∀ L, q L ≠ 0 ∧ ‖q L‖ < R := fun L => by
    have h1 : 0 < 1 + ‖Complex.exp L‖ := by positivity
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Complex.exp_ne_zero L), ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ h1]
    nlinarith [norm_nonneg (Complex.exp L)]
  have hqc : Continuous q := by
    refine (Complex.continuous_ofReal.comp (continuous_const.div ?_ fun L => ?_)).mul
      Complex.continuous_exp
    · exact continuous_const.add Complex.continuous_exp.norm
    · positivity
  let Φ : C(ℂ, ↥S) := ⟨fun L => ⟨φ (q L), hRS _ (hq L).1 (hq L).2⟩,
    (hφ.comp hqc).subtype_mk _⟩
  set p : ℂ := 2 * π * Complex.I
  have hper : ∀ L, Φ (L + p) = Φ L := fun L => Subtype.ext (congrArg φ (by
    simp only [q, p, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]))
  have hshift : ∀ a b, transport ρ Φ (a + p) (b + p) = transport ρ Φ a b := fun a b => by
    have h : Φ.comp ⟨fun L => L + p, by fun_prop⟩ = Φ := ContinuousMap.ext hper
    conv_rhs => rw [← h, transport_comp]
    rfl
  have hone : transport ρ Φ 0 p = 1 := by
    have h := transport_comp (ρ := ρ) Φ ⟨fun t : ℝ => (t : ℂ) * p, by fun_prop⟩ 0 1
    simp only [ContinuousMap.coe_mk, Complex.ofReal_zero, zero_mul, Complex.ofReal_one,
      one_mul] at h
    rw [← h, ← h₀]
    refine congrArg (fun c => transport ρ c 0 1) (ContinuousMap.ext fun t => Subtype.ext ?_)
    rw [hc₀]
    show φ (q ((t : ℂ) * p)) = _
    congr 1
    have he : (t : ℂ) * p = ((2 * π * t : ℝ) : ℂ) * Complex.I := by
      simp only [p]; push_cast; ring
    simp only [q, he, turn, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hstep : ∀ a, transport ρ Φ a (a + p) = 1 := fun a => by
    have h := hshift 0 a
    rw [zero_add] at h
    rw [← transport_mul Φ a 0 (a + p), ← transport_mul Φ 0 p (a + p), h, hone, one_mul,
      transport_mul, transport_self]
  have hint : ∀ (a : ℂ) (n : ℤ), transport ρ Φ a (a + n * p) = 1 := fun a n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show a + ((k + 1 : ℤ) : ℂ) * p = a + (k : ℤ) * p + p by push_cast; ring,
        ← transport_mul Φ a (a + (k : ℤ) * p), ih, hstep, one_mul]
    | pred k ih =>
      rw [← transport_mul Φ a (a + (-k : ℤ) * p), ih, one_mul, ← transport_inv, inv_eq_one]
      have h := hstep (a + ((-k - 1 : ℤ) : ℂ) * p)
      rwa [show a + ((-k - 1 : ℤ) : ℂ) * p + p = a + ((-k : ℤ) : ℂ) * p by push_cast; ring] at h
  -- the lift
  have hpos : ∀ t, 0 < R - ‖u t‖ := fun t => sub_pos.2 (huR t)
  let v : C(ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨((R - ‖u t‖)⁻¹ : ℝ) * u t,
      mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (hpos t).ne')) (hu0 t)⟩,
      ((Complex.continuous_ofReal.comp ((continuous_const.sub hu.norm).inv₀
        fun t => (hpos t).ne')).mul hu).subtype_mk _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts v 0
    (Complex.log (v 0)) (Subtype.ext (Complex.exp_log (v 0).2))
  have hLv : ∀ t, Complex.exp (L t) = v t := fun t => congrArg Subtype.val (congrFun hL t)
  have hqL : ∀ t, q (L t) = u t := fun t => by
    simp only [q, hLv]
    show ((R / (1 + ‖((R - ‖u t‖)⁻¹ : ℝ) * u t‖) : ℝ) : ℂ) * (((R - ‖u t‖)⁻¹ : ℝ) * u t) = u t
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hpos t).le), ← mul_assoc,
      ← Complex.ofReal_mul]
    have : R / (1 + (R - ‖u t‖)⁻¹ * ‖u t‖) * (R - ‖u t‖)⁻¹ = 1 := by
      have := (hpos t).ne'
      field_simp
      ring_nf
      exact div_self hR.ne'
    rw [this, Complex.ofReal_one, one_mul]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (L 1) = Complex.exp (L 0) by
      rw [hLv, hLv]; exact congrArg Subtype.val (Subtype.ext (by simp [v, hu1])))
  rw [show c = Φ.comp L from ContinuousMap.ext fun t => Subtype.ext
    ((hc t).trans (congrArg φ (hqL t)).symm), transport_comp, hn]
  exact hint (L 0) n

end SimplyConnectedFour
