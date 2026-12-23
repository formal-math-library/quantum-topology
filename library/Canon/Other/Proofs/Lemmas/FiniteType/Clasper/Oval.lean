import Canon.Other.Proofs.FiniteType.Clasper.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Charts
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Reparametrisation

/-!
# The oval through a half of an edge

In the coordinates at a constituent the half of an edge runs along the oval made of the hairpin
and of its mirror in `a = 5`. The oval is the image of the round circle of centre `5` and radius
`13/2` under a diffeomorphism of space which fixes the plane `c = 0`, so a round tube gives a
tube about it whose real annulus lies in that plane.

## Main results

* `Canon.Clasper.exists_goodSet`: an open set about the hairpin with disjoint turned copies;
* `Canon.Clasper.exists_ovalTube`: tubes about the oval in any neighbourhood of it.
-/

noncomputable section

open Set Topology Module Filter
open scoped Manifold ContDiff

namespace Canon.Clasper

open UnknotTube (V)

/-! ### The profile -/

theorem profile_eq_of_le {a : ℝ} (h : a ≤ -1) : hairpinProfile a = a + 3 / 2 := by
  rw [hairpinProfile, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem profile_eq_one {a : ℝ} (h : -1 / 2 ≤ a) : hairpinProfile a = 1 := by
  rw [hairpinProfile, Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem half_le_profile {a : ℝ} (h : -1 ≤ a) : 1 / 2 ≤ hairpinProfile a := by
  have h₀ := Real.smoothTransition.nonneg (2 * a + 2)
  have h₁ := Real.smoothTransition.le_one (2 * a + 2)
  rw [hairpinProfile]
  nlinarith

theorem profile_le_one (a : ℝ) : hairpinProfile a ≤ 1 := by
  rcases le_or_gt a (-1 / 2) with h | h
  · have h₀ := Real.smoothTransition.nonneg (2 * a + 2)
    have h₁ := Real.smoothTransition.le_one (2 * a + 2)
    rw [hairpinProfile]
    nlinarith
  · exact (profile_eq_one h.le).le

theorem neg_three_half_le_of_mem {p : V} (h : p ∈ hairpin) : -3 / 2 ≤ p 0 := by
  by_contra hlt
  have := profile_eq_of_le (a := p 0) (by linarith)
  nlinarith [h.2.1, sq_nonneg (p 1)]

/-- The hairpin meets its axis only where it turns. -/
theorem eq_of_mem_of_height_eq_zero {p : V} (h : p ∈ hairpin) (h1 : p 1 = 0) : p 0 = -3 / 2 := by
  obtain ⟨-, hb, -⟩ := h
  rw [h1] at hb
  rcases le_or_gt (p 0) (-1) with ha | ha
  · rw [profile_eq_of_le ha] at hb; linarith
  · linarith [half_le_profile ha.le]

/-- The hairpins at two different places of a node do not meet. -/
theorem nodeTurn_ne_of_mem {j k : Fin 3} (hjk : j ≠ k) {p q : V} (hp : p ∈ hairpin)
    (hq : q ∈ hairpin) : nodeTurn j p ≠ nodeTurn k q := by
  intro h
  have h0 := congrArg (fun r : V => r 0) h
  have h1 := congrArg (fun r : V => r 1) h
  have h2 := congrArg (fun r : V => r 2) h
  have hpz := hp.2.2
  have hqz := hq.2.2
  have key : ∀ a b : V, a ∈ hairpin → b ∈ hairpin → a 0 = 0 → a 1 = b 0 → b 1 = 0 → False := by
    intro a b ha hb h0 h1 h2
    have h3 := eq_of_mem_of_height_eq_zero hb h2
    have h4 := ha.2.1
    rw [h0, h1, h3, profile_eq_one (by norm_num)] at h4
    norm_num at h4
  fin_cases j <;> fin_cases k <;>
    simp [nodeTurn, show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl,
      show (1 : Fin 3) - 2 = 2 from rfl] at h0 h1 h2 <;>
    first
      | exact hjk rfl
      | exact key p q hp hq (by linarith) (by linarith) (by linarith)
      | exact key q p hq hp (by linarith) (by linarith) (by linarith)

/-- The two hairpins in the middle of an edge do not meet. -/
theorem edgeTurn_ne_of_mem {p q : V} (hp : p ∈ hairpin) (hq : q ∈ hairpin) :
    edgeTurn false p ≠ edgeTurn true q := by
  intro h
  have h0 := congrArg (fun r : V => r 0) h
  have h1 := congrArg (fun r : V => r 1) h
  have h2 := congrArg (fun r : V => r 2) h
  simp [edgeTurn, hp.2.2, hq.2.2] at h0 h1 h2
  rw [eq_of_mem_of_height_eq_zero hp h1,
    eq_of_mem_of_height_eq_zero hq h2.symm] at h0
  norm_num at h0

/-! ### Flattening the oval to a round circle -/

/-- The quotient of the profile by `a + 3/2`. -/
def profileQuot (a : ℝ) : ℝ :=
  (1 - Real.smoothTransition (2 * a + 2)) + Real.smoothTransition (2 * a + 2) / (a + 3 / 2)

theorem profileQuot_mul (a : ℝ) : profileQuot a * (a + 3 / 2) = hairpinProfile a := by
  rcases eq_or_ne (a + 3 / 2) 0 with h | h
  · rw [h, mul_zero, profile_eq_of_le (by linarith)]; linarith
  · rw [profileQuot, hairpinProfile, add_mul, div_mul_cancel₀ _ h]

theorem profileQuot_eq_inv {a : ℝ} (h : -1 / 2 ≤ a) : profileQuot a = (a + 3 / 2)⁻¹ := by
  rw [profileQuot, Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem profileQuot_pos (a : ℝ) : 0 < profileQuot a := by
  rcases le_or_gt a (-1) with h | h
  · rw [profileQuot, Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · exact pos_of_mul_pos_left
      (by rw [profileQuot_mul]; linarith [half_le_profile h.le]) (by linarith)

theorem contDiff_profileQuot : ContDiff ℝ ∞ profileQuot := by
  have hχ : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (2 * a + 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  refine contDiff_iff_contDiffAt.2 fun a => ?_
  rcases eq_or_ne (a + 3 / 2) 0 with h | h
  · refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show a < -1 by linarith)] with b hb
    rw [profileQuot, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  · exact (contDiffAt_const.sub hχ.contDiffAt).add
      (hχ.contDiffAt.div (contDiffAt_id.add contDiffAt_const) h)

/-- The factor by which the oval is wider than the round circle, squared. -/
def ovalFactor (a : ℝ) : ℝ := profileQuot a * profileQuot (10 - a)

theorem ovalFactor_symm (a : ℝ) : ovalFactor (10 - a) = ovalFactor a := by
  rw [ovalFactor, ovalFactor, sub_sub_cancel, mul_comm]

theorem ovalFactor_mul {a : ℝ} (h : a ≤ 6) :
    ovalFactor a * (169 / 4 - (a - 5) ^ 2) = hairpinProfile a := by
  have h' : (10 - a + 3 / 2) ≠ 0 := by linarith
  rw [ovalFactor, profileQuot_eq_inv (a := 10 - a) (by linarith), ← profileQuot_mul]
  rw [show profileQuot a * (10 - a + 3 / 2)⁻¹ * (169 / 4 - (a - 5) ^ 2) =
    profileQuot a * (a + 3 / 2) * ((10 - a + 3 / 2)⁻¹ * (10 - a + 3 / 2)) by ring,
    inv_mul_cancel₀ h', mul_one]

theorem ovalFactor_pos (a : ℝ) : 0 < ovalFactor a :=
  mul_pos (profileQuot_pos _) (profileQuot_pos _)

theorem contDiff_sqrt_ovalFactor : ContDiff ℝ ∞ fun a => √(ovalFactor a) :=
  (contDiff_profileQuot.mul (contDiff_profileQuot.comp (contDiff_const.sub contDiff_id))).sqrt
    fun a => (ovalFactor_pos a).ne'

/-- The diffeomorphism of space that carries the round circle to the oval. -/
def widen : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun p := !₂[p 0, √(ovalFactor (p 0)) * p 1, p 2]
  invFun p := !₂[p 0, (√(ovalFactor (p 0)))⁻¹ * p 1, p 2]
  left_inv p := by
    ext i; fin_cases i <;> simp [(Real.sqrt_pos.2 (ovalFactor_pos (p 0))).ne']
  right_inv p := by
    ext i; fin_cases i <;> simp [(Real.sqrt_pos.2 (ovalFactor_pos (p 0))).ne']
  contMDiff_toFun := by
    refine ContDiff.contMDiff ?_
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp
    · exact UnknotTube.contDiff_coord 0
    · exact (contDiff_sqrt_ovalFactor.comp (UnknotTube.contDiff_coord 0)).mul
        (UnknotTube.contDiff_coord 1)
    · exact UnknotTube.contDiff_coord 2
  contMDiff_invFun := by
    refine ContDiff.contMDiff ?_
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp
    · exact UnknotTube.contDiff_coord 0
    · exact ((contDiff_sqrt_ovalFactor.comp (UnknotTube.contDiff_coord 0)).inv
        fun p => (Real.sqrt_pos.2 (ovalFactor_pos _)).ne').mul (UnknotTube.contDiff_coord 1)
    · exact UnknotTube.contDiff_coord 2

theorem widen_apply (p : V) : widen p = !₂[p 0, √(ovalFactor (p 0)) * p 1, p 2] := rfl

theorem preservesOrientationAt_widen (p : V) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) widen p := by
  have hb : ∀ q, Function.Bijective (differential (𝓡 3) (𝓡 3) widen q) := fun q =>
    bijective_differential (widen.isLocalDiffeomorph q) (by simp)
  refine PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
    (fun q _ => (widen.contMDiff q).of_le (by simp)) (fun q _ => hb q) (mem_univ (0 : V)) ?_
    (mem_univ p)
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, √(ovalFactor 0) * v 1, v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm] }
  refine preservesOrientationAt_affine (L := L) ?_ ?_
  · have hc : ∀ i : Fin 3, HasFDerivAt (fun v : V => v i) (UnknotTube.coord i) 0 :=
      fun i => (UnknotTube.coord i).hasFDerivAt
    have hs : HasFDerivAt (fun v : V => √(ovalFactor (v 0))) _ 0 :=
      ((contDiff_sqrt_ovalFactor.differentiable (by simp) 0).hasDerivAt.comp_hasFDerivAt (0 : V)
        (hc 0) :)
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · exact ((hc 0).congr_fderiv (by ext v; simp [L])).congr_of_eventuallyEq
        (.of_forall fun v => by simp [widen_apply])
    · exact ((hs.mul (hc 1)).congr_fderiv (by ext v; simp [L])).congr_of_eventuallyEq
        (.of_forall fun v => by simp [widen_apply])
    · exact ((hc 2).congr_fderiv (by ext v; simp [L])).congr_of_eventuallyEq
        (.of_forall fun v => by simp [widen_apply])
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply, Real.sqrt_pos.2 (ovalFactor_pos 0)]

/-- The round circle of centre `5` and radius `13/2` in the plane. -/
def roundOval : Set V := {p | p 2 = 0 ∧ (p 0 - 5) ^ 2 + p 1 ^ 2 = 169 / 4}

/-- Left of `6` the oval is the hairpin. -/
theorem mem_hairpin_iff_widen {p : V} (h : p 0 ≤ 6) : p ∈ hairpin ↔ widen.symm p ∈ roundOval := by
  have hg := ovalFactor_pos (p 0)
  have hsq : ((√(ovalFactor (p 0)))⁻¹ * p 1) ^ 2 = p 1 ^ 2 / ovalFactor (p 0) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hg.le]; ring
  show _ ↔ (!₂[p 0, (√(ovalFactor (p 0)))⁻¹ * p 1, p 2] : V) ∈ roundOval
  simp only [hairpin, roundOval, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hsq, ← ovalFactor_mul h, and_iff_right h]
  rw [and_comm, ← eq_sub_iff_add_eq', div_eq_iff hg.ne', mul_comm]

/-- The reversal of a band at a joint is an involution. -/
theorem joinMap_joinMap (s : Bool) (p : V) : joinMap s (joinMap s p) = p := by
  cases s <;> ext i <;> fin_cases i <;> simp [joinMap]

/-- Right of `4` the oval is the mirrored hairpin. -/
theorem joinMap_mem_hairpin_iff_widen (s : Bool) {p : V} (h : 4 ≤ p 0) :
    joinMap s p ∈ hairpin ↔ widen.symm p ∈ roundOval := by
  rw [mem_hairpin_iff_widen (by simp [joinMap]; linarith)]
  show (!₂[_, _, _] : V) ∈ roundOval ↔ (!₂[_, _, _] : V) ∈ roundOval
  simp only [roundOval, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  cases s <;> simp [joinMap, ovalFactor_symm, mul_pow] <;>
    (intro; constructor <;> intro h' <;> linarith)

theorem isCompact_hairpin : IsCompact hairpin := by
  have h : hairpin = widen.symm ⁻¹' roundOval ∩ {p | p 0 ≤ 6} := by
    ext p
    exact ⟨fun hp => ⟨(mem_hairpin_iff_widen hp.1).1 hp, hp.1⟩,
      fun hp => (mem_hairpin_iff_widen hp.2).2 hp.1⟩
  have hr : roundOval ⊆ Metric.closedBall !₂[5, 0, 0] (13 / 2) := fun p hp => by
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine (Real.sqrt_le_left (by norm_num)).2 (le_of_eq ?_)
    simp [hp.1]
    linarith [hp.2]
  have hc : IsClosed roundOval :=
    (isClosed_eq (UnknotTube.contDiff_coord 2).continuous continuous_const).inter
      (isClosed_eq (((UnknotTube.contDiff_coord 0).continuous.sub continuous_const).pow 2 |>.add
        ((UnknotTube.contDiff_coord 1).continuous.pow 2)) continuous_const)
  rw [h]
  exact (widen.symm.toHomeomorph.isCompact_preimage.2
    ((isCompact_closedBall _ _).of_isClosed_subset hc hr)).inter_right
    (isClosed_le (UnknotTube.contDiff_coord 0).continuous continuous_const)

/-- An open set about the hairpin, inside the box but for its end and off the axis, with disjoint
turned copies at a node and in an edge. -/
theorem exists_goodSet : ∃ W : Set V, IsOpen W ∧ hairpin ⊆ W ∧
    (∀ p ∈ W, -3 < p 0 ∧ |p 1| < 2 ∧ |p 2| < 2 ∧ 1 / 4 < p 0 ^ 2 + p 1 ^ 2) ∧
    (∀ j k : Fin 3, j ≠ k → ∀ p ∈ W, ∀ q ∈ W, nodeTurn j p ≠ nodeTurn k q) ∧
    ∀ p ∈ W, ∀ q ∈ W, edgeTurn false p ≠ edgeTurn true q := by
  have hn : ∀ j, Continuous (nodeTurn j) := fun j => by
    obtain ⟨L, hL, -⟩ := exists_nodeTurn_linear j
    exact hL ▸ L.continuous
  have he : ∀ b, Continuous (edgeTurn b) := fun b => by
    obtain ⟨L, hL, -⟩ := exists_edgeTurn_linear b
    exact hL ▸ L.continuous
  have hdis : ∀ᶠ pq in 𝓝ˢ (hairpin ×ˢ hairpin),
      (∀ j k : Fin 3, j ≠ k → nodeTurn j pq.1 ≠ nodeTurn k pq.2) ∧
        edgeTurn false pq.1 ≠ edgeTurn true pq.2 := by
    refine eventually_nhdsSet_iff_forall.2 fun pq hpq => ?_
    rw [eventually_and]
    refine ⟨eventually_all.2 fun j => eventually_all.2 fun k => ?_, ?_⟩
    · by_cases hjk : j = k
      · simp [hjk]
      · exact ((((hn j).comp continuous_fst).continuousAt.ne_iff_eventually_ne
          ((hn k).comp continuous_snd).continuousAt).1 (nodeTurn_ne_of_mem hjk hpq.1 hpq.2)).mono
            fun _ h _ => h
    · exact (((he false).comp continuous_fst).continuousAt.ne_iff_eventually_ne
        ((he true).comp continuous_snd).continuousAt).1 (edgeTurn_ne_of_mem hpq.1 hpq.2)
  rw [isCompact_hairpin.nhdsSet_prod_eq isCompact_hairpin] at hdis
  obtain ⟨T, hT, hdis⟩ := mem_prod_self_iff.1 hdis
  obtain ⟨U, hU, hsub, hUT⟩ := mem_nhdsSet_iff_exists.1 hT
  have c := fun i : Fin 3 => (UnknotTube.contDiff_coord i).continuous
  refine ⟨U ∩ {p | -3 < p 0 ∧ |p 1| < 2 ∧ |p 2| < 2 ∧ 1 / 4 < p 0 ^ 2 + p 1 ^ 2}, hU.inter
    (((isOpen_lt continuous_const (c 0)).inter (((isOpen_lt (c 1).abs continuous_const).inter
      ((isOpen_lt (c 2).abs continuous_const).inter
        (isOpen_lt continuous_const (by fun_prop : Continuous fun p : V => p 0 ^ 2 + p 1 ^ 2))))))),
    fun p hp => ⟨hsub hp, ?_⟩, fun p hp => hp.2,
    fun j k hjk p hp q hq => (hdis (mk_mem_prod (hUT hp.1) (hUT hq.1))).1 j k hjk,
    fun p hp q hq => (hdis (mk_mem_prod (hUT hp.1) (hUT hq.1))).2⟩
  have h1 : p 1 ^ 2 ≤ 1 := hp.2.1 ▸ profile_le_one _
  have := neg_three_half_le_of_mem hp
  refine ⟨by linarith, by rw [abs_lt]; constructor <;> nlinarith, by simp [hp.2.2], ?_⟩
  rcases le_or_gt (p 0) (-1) with ha | ha
  · nlinarith [sq_nonneg (p 1)]
  · nlinarith [half_le_profile ha.le, hp.2.1, sq_nonneg (p 0)]

/-- Multiplication of the disc factor by `I`. -/
def discTurn : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1, Complex.I * p.2)
  invFun p := (p.1, -Complex.I * p.2)
  left_inv p := by simp [← mul_assoc]
  right_inv p := by simp [← mul_assoc]
  contMDiff_toFun :=
    contMDiff_fst.prodMk ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    contMDiff_fst.prodMk ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)

theorem discTurn_apply (p : Circle × ℂ) : discTurn p = (p.1, Complex.I * p.2) := rfl

/-- Tubes about the oval: inside any neighbourhood of it there is one whose real annulus lies in
its plane. -/
theorem exists_ovalTube {U : Set V} (hU : IsOpen U) (hsub : widen '' roundOval ⊆ U) :
    ∃ K : Circle × ℂ → V,
      IsOrientedTube (standardOrientation 3) (widen '' roundOval) K ∧ range K ⊆ U ∧
        ∀ q, K q 2 = 0 ↔ q.2.im = 0 := by
  let A : V ≃L[ℝ] V := ContinuousLinearEquiv.smulLeft (Units.mk0 (13 / 2 : ℝ) (by norm_num))
  let b : V := !₂[5, 0, 0]
  have hA : 0 < LinearMap.det A.toLinearEquiv.toLinearMap := by
    rw [show A.toLinearEquiv.toLinearMap = (13 / 2 : ℝ) • LinearMap.id from
      LinearMap.ext fun v => by simp [A, Units.smul_def], LinearMap.det_smul]
    simp
  have hcircle : {p : V | A.symm (p - b) ∈ UnknotTube.knot} = roundOval := by
    ext p
    have e : ∀ i, A.symm (p - b) i = 2 / 13 * (p i - b i) := fun i => by
      rw [show A.symm (p - b) = (2 / 13 : ℝ) • (p - b) from A.injective (by
        rw [A.apply_symm_apply]
        simp [A, Units.smul_def, smul_smul])]
      simp
    simp only [UnknotTube.knot, roundOval, mem_ofPred_eq, e]
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [e, Real.norm_eq_abs, sq_abs]
    simp [b]
    intro h
    rw [h]
    constructor <;> intro h' <;> linarith
  -- a radius
  let R : Circle × ℂ → V := fun q => widen (b + A (UnknotTube.tube q))
  have hR : Continuous R := widen.continuous.comp
    (continuous_const.add (A.continuous.comp UnknotTube.contMDiff_tube.continuous))
  obtain ⟨u, v, -, hv, hu', hv', huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : ℂ))) (hU.preimage hR)
    (fun q hq => hsub ⟨b + A (UnknotTube.tube q), by
      rw [← hcircle, mem_ofPred_eq, add_sub_cancel_left, A.symm_apply_apply,
        UnknotTube.tube_mem_knot_iff]
      exact hq.2, rfl⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv' rfl)
  have hT := BorromeanTubes.isOrientedTube_affineTube hδ b A hA
  rw [hcircle] at hT
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, -v 2, v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  have hT' := hT.reparametrise discTurn L L.differentiable
    (fun v => by
      simp only [discTurn_apply, solidTorusCoord, L]
      exact Prod.ext (by simp) (Complex.ext (by simp) (by simp)))
    (fun v => by
      rw [L.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [L, LinearMap.toMatrix_apply])
  have hT2 := hT'.comp_of_subset (o₁ := standardOrientation 3) (ψ := widen) (subset_univ _)
    widen.injective.injOn (fun p _ => widen.isLocalDiffeomorph p)
    fun p _ => preservesOrientationAt_widen p
  refine ⟨widen ∘ BorromeanTubes.affineTube δ b A ∘ discTurn, ?_, ?_, fun q => ?_⟩
  · convert hT2 using 1
    rw [← hT.range_core, coreCircle, ← range_comp]
    congr 1
    funext z
    simp [discTurn_apply]
  · rintro _ ⟨⟨z, w⟩, rfl⟩
    exact huv (mk_mem_prod (hu' (mem_univ z))
      (hball (mem_ball_zero_iff.2 (BorromeanTubes.norm_squeeze_lt hδ (Complex.I * w)))))
  · have hs : √(1 + ‖q.2‖ ^ 2) ≠ 0 := by positivity
    simp [hs, discTurn_apply, BorromeanTubes.affineTube, widen_apply, A, b, Units.smul_def,
      UnknotTube.tube_two, BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply,
      (UnknotTube.den_pos _).ne', hδ.ne']

end Canon.Clasper
