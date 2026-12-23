import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SphereCoordinates
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The twist of the sphere that undoes a surgery on the unit circle

Off the circle `w = 0` the map `(z, w) ↦ (w, z w / |w|)`, with conjugations, is a diffeomorphism
onto the complement of `z = 0`; the missing circle is covered by a solid torus.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Complex Real Canon.SphereThree

namespace Canon.CircleSurgery

/-- Complex conjugation applied when `b` holds. -/
def conjIf (b : Bool) : ℂ →L[ℝ] ℂ := if b then conjCLE.toContinuousLinearMap else .id ℝ ℂ

lemma conjIf_conjIf (b : Bool) (z : ℂ) : conjIf b (conjIf b z) = z := by
  cases b <;> simp [conjIf]

lemma normSq_conjIf (b : Bool) (z : ℂ) : normSq (conjIf b z) = normSq z := by
  cases b <;> simp [conjIf]

lemma norm_conjIf (b : Bool) (z : ℂ) : ‖conjIf b z‖ = ‖z‖ := by
  cases b <;> simp [conjIf]

lemma conjIf_eq_zero {b : Bool} {z : ℂ} : conjIf b z = 0 ↔ z = 0 := by
  cases b <;> simp [conjIf]

lemma conjIf_mul (b : Bool) (z w : ℂ) : conjIf b (z * w) = conjIf b z * conjIf b w := by
  cases b <;> simp [conjIf]

lemma conjIf_ofReal (b : Bool) (r : ℝ) : conjIf b r = r := by
  cases b <;> simp [conjIf]

/-- The framing of the twist: `1` for `true` and `-1` for `false`. -/
def twistFraming (b : Bool) : ℤ := if b then 1 else -1

/-- The twist `(z, w) ↦ (w, z w / |w|)` of the complement of `{w = 0}`, with conjugations. -/
def twist (b : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  (conjIf b p.2, conjIf b p.1 * p.2 / (‖p.2‖ : ℂ))

/-- The inverse of `twist` on the complement of `{z = 0}`. -/
def twistInverse (b : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  (conjIf b (p.2 * starRingEnd ℂ (conjIf b p.1) / (‖p.1‖ : ℂ)), conjIf b p.1)

lemma contDiffOn_twist (b : Bool) : ContDiffOn ℝ ∞ (twist b) {p | p.2 ≠ 0} := fun p hp => by
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (‖q.2‖ : ℂ)) p :=
    ofRealCLM.contDiff.contDiffAt.comp p ((contDiffAt_norm ℝ hp).comp p contDiffAt_snd)
  have hp0 : (‖p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)
  unfold twist
  simp only [div_eq_mul_inv]
  exact (((conjIf b).contDiff.contDiffAt.comp p contDiffAt_snd).prodMk
    ((((conjIf b).contDiff.contDiffAt.comp p contDiffAt_fst).mul contDiffAt_snd).mul
      (hn.inv hp0))).contDiffWithinAt

lemma contDiffOn_twistInverse (b : Bool) : ContDiffOn ℝ ∞ (twistInverse b) {p | p.1 ≠ 0} :=
  fun p hp => by
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (‖q.1‖ : ℂ)) p :=
    ofRealCLM.contDiff.contDiffAt.comp p ((contDiffAt_norm ℝ hp).comp p contDiffAt_fst)
  have hc := (conjIf b).contDiff.contDiffAt.comp p (contDiffAt_fst (n := ∞))
  have hp0 : (‖p.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)
  unfold twistInverse
  simp only [div_eq_mul_inv]
  exact (((conjIf b).contDiff.contDiffAt.comp p
    ((contDiffAt_snd.mul (conjCLE.contDiff.contDiffAt.comp p hc)).mul
      (hn.inv hp0))).prodMk hc).contDiffWithinAt

lemma mul_conj_div_norm {w : ℂ} (hw : w ≠ 0) :
    w / (‖w‖ : ℂ) * (starRingEnd ℂ w / (‖w‖ : ℂ)) = 1 := by
  have : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  field_simp
  simpa [mul_comm] using Complex.mul_conj' w

lemma twistInverse_twist (b : Bool) {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    twistInverse b (twist b p) = p := by
  refine Prod.ext ?_ (by simp [twistInverse, twist, conjIf_conjIf])
  simp only [twistInverse, twist, conjIf_conjIf, norm_conjIf]
  rw [show conjIf b p.1 * p.2 / (‖p.2‖ : ℂ) * starRingEnd ℂ p.2 / (‖p.2‖ : ℂ) =
    conjIf b p.1 * (p.2 / (‖p.2‖ : ℂ) * (starRingEnd ℂ p.2 / (‖p.2‖ : ℂ))) by ring,
    mul_conj_div_norm hp, mul_one, conjIf_conjIf]

lemma twist_twistInverse (b : Bool) {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    twist b (twistInverse b p) = p := by
  refine Prod.ext (by simp [twistInverse, twist, conjIf_conjIf]) ?_
  have h := mul_conj_div_norm (w := conjIf b p.1) (mt conjIf_eq_zero.1 hp)
  rw [norm_conjIf] at h
  simp only [twistInverse, twist, conjIf_conjIf, norm_conjIf]
  linear_combination p.2 * h

lemma normSq_twist (b : Bool) {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    normSq (twist b p).1 + normSq (twist b p).2 = normSq p.1 + normSq p.2 := by
  have : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hN : normSq p.2 = ‖p.2‖ * ‖p.2‖ := by rw [normSq_eq_norm_sq, sq]
  simp only [twist, map_mul, map_div₀, normSq_conjIf, normSq_ofReal]
  rw [hN]
  field_simp
  ring

lemma normSq_twistInverse (b : Bool) {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    normSq (twistInverse b p).1 + normSq (twistInverse b p).2 = normSq p.1 + normSq p.2 := by
  have : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hN : normSq p.1 = ‖p.1‖ * ‖p.1‖ := by rw [normSq_eq_norm_sq, sq]
  simp only [twistInverse, normSq_conjIf, map_mul, map_div₀, normSq_conj, normSq_ofReal]
  rw [hN]
  field_simp
  ring

/-- The complement of the circle `w = 0` is carried diffeomorphically onto that of `z = 0`. -/
def twistDiffeomorph (b : Bool) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) SphereThree SphereThree ∞ where
  toFun := ofCoordMap (twist b)
  invFun := ofCoordMap (twistInverse b)
  source := {q | q.wCoord ≠ 0}
  target := {q | q.zCoord ≠ 0}
  map_source' q hq := by
    have h := coords_ofCoordMap (F := twist b) (q := q)
      ((normSq_twist b (p := (q.zCoord, q.wCoord)) hq).trans q.normSq_coords)
    show (ofCoordMap (twist b) q).zCoord ≠ 0
    rw [show (ofCoordMap (twist b) q).zCoord = _ from congrArg Prod.fst h]
    simpa [twist, conjIf_eq_zero] using hq
  map_target' q hq := by
    have h := coords_ofCoordMap (F := twistInverse b) (q := q)
      ((normSq_twistInverse b (p := (q.zCoord, q.wCoord)) hq).trans q.normSq_coords)
    show (ofCoordMap (twistInverse b) q).wCoord ≠ 0
    rw [show (ofCoordMap (twistInverse b) q).wCoord = _ from congrArg Prod.snd h]
    simpa [twistInverse, conjIf_eq_zero] using hq
  left_inv' q hq := by
    have h := coords_ofCoordMap (F := twist b) (q := q)
      ((normSq_twist b (p := (q.zCoord, q.wCoord)) hq).trans q.normSq_coords)
    have e := twistInverse_twist b (p := (q.zCoord, q.wCoord)) hq
    have h' := coords_ofCoordMap (F := twistInverse b) (q := ofCoordMap (twist b) q)
      (by rw [h, e]; exact q.normSq_coords)
    rw [h, e] at h'
    apply Subtype.ext
    rw [← ofPair_coords q, ← ofPair_coords (ofCoordMap _ _), h']
  right_inv' q hq := by
    have h := coords_ofCoordMap (F := twistInverse b) (q := q)
      ((normSq_twistInverse b (p := (q.zCoord, q.wCoord)) hq).trans q.normSq_coords)
    have e := twist_twistInverse b (p := (q.zCoord, q.wCoord)) hq
    have h' := coords_ofCoordMap (F := twist b) (q := ofCoordMap (twistInverse b) q)
      (by rw [h, e]; exact q.normSq_coords)
    rw [h, e] at h'
    apply Subtype.ext
    rw [← ofPair_coords q, ← ofPair_coords (ofCoordMap _ _), h']
  open_source := isOpen_setOf_wCoord_ne_zero
  open_target := by
    have : Continuous zCoord := by
      have e : zCoord = fun q : SphereThree => ((q.1 0 : ℝ) : ℂ) + ((q.1 1 : ℝ) : ℂ) * I := by
        funext q; simp [zCoord, Complex.ext_iff]
      rw [e]; fun_prop
    exact isOpen_ne_fun this continuous_const
  contMDiffOn_toFun := contMDiffOn_ofCoordMap (isOpen_ne_fun continuous_snd continuous_const)
    (contDiffOn_twist b) fun p hp h => (normSq_twist b hp).trans h
  contMDiffOn_invFun := contMDiffOn_ofCoordMap (isOpen_ne_fun continuous_fst continuous_const)
    (contDiffOn_twistInverse b) fun p hp h => (normSq_twistInverse b hp).trans h

/-- The new solid torus of the twist, in coordinates. -/
def twistCore (b : Bool) (p : ℝ × ℂ) : ℂ × ℂ :=
  ((√(1 + normSq p.2))⁻¹ • (starRingEnd ℂ p.2 *
      conjIf b (Complex.exp ((2 * π * p.1 : ℝ) * I))),
    (√(1 + normSq p.2))⁻¹ • Complex.exp ((2 * π * p.1 : ℝ) * I))

/-- The new solid torus of the twist. -/
def twistSolid (b : Bool) (p : ℝ × ℂ) : SphereThree :=
  mk' (ofPair (twistCore b p)) (by
    have h : normSq (twistCore b p).1 + normSq (twistCore b p).2 = 1 := by
      have : 0 < 1 + normSq p.2 := by linarith [normSq_nonneg p.2]
      simp only [twistCore, Complex.real_smul, map_mul, normSq_conj, normSq_conjIf, normSq_ofReal]
      rw [normSq_eq_norm_sq (Complex.exp _), norm_exp_ofReal_mul_I]
      field_simp
      rw [Real.sq_sqrt this.le]
      ring
    simp only [normSq_apply] at h
    simp [ofPair]
    linarith)

lemma coords_twistSolid (b : Bool) (p : ℝ × ℂ) :
    ((twistSolid b p).zCoord, (twistSolid b p).wCoord) = twistCore b p := by
  simp [zCoord, wCoord, twistSolid, mk', ofPair]

lemma contMDiff_twistSolid (b : Bool) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (twistSolid b) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hexp : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp ((2 * π * p.1 : ℝ) * I) :=
    ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const).cexp
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => (√(1 + normSq p.2))⁻¹ := by
    refine ((contDiff_const.add ?_).sqrt fun p => ?_).inv fun p => ?_
    · simp only [normSq_eq_norm_sq]; exact contDiff_snd.norm_sq ℝ
    · linarith [normSq_nonneg p.2]
    · exact (Real.sqrt_pos.2 (by linarith [normSq_nonneg p.2])).ne'
  have hco : ContDiff ℝ ∞ (twistCore b) :=
    (hs.smul ((conjCLE.contDiff.comp contDiff_snd).mul ((conjIf b).contDiff.comp hexp))).prodMk
      (hs.smul hexp)
  have hpair : ContDiff ℝ ∞ fun p => ofPair (twistCore b p) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [ofPair]
    exacts [reCLM.contDiff.comp hco.fst, imCLM.contDiff.comp hco.fst,
      reCLM.contDiff.comp hco.snd, imCLM.contDiff.comp hco.snd]
  exact hpair.contMDiff.codRestrict_sphere (fun p => (twistSolid b p).2)

lemma wCoord_twistSolid_mul (b : Bool) (c : ℝ) (p : ℝ × ℂ) :
    (twistSolid b p).wCoord * starRingEnd ℂ (Complex.exp ((2 * π * c : ℝ) * I)) =
      Complex.exp ((-Real.log (√(1 + normSq p.2)) : ℝ) + (2 * π * (p.1 - c) : ℝ) * I) := by
  have hs : 0 < √(1 + normSq p.2) := Real.sqrt_pos.2 (by linarith [normSq_nonneg p.2])
  rw [show (twistSolid b p).wCoord = _ from congrArg Prod.snd (coords_twistSolid b p),
    Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_neg, Real.exp_log hs, ← Complex.exp_conj]
  simp only [twistCore, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma recover_twistSolid (b : Bool) (p : ℝ × ℂ) :
    starRingEnd ℂ ((twistSolid b p).zCoord / (‖(twistSolid b p).wCoord‖ : ℂ) *
      starRingEnd ℂ (conjIf b (Complex.exp ((2 * π * p.1 : ℝ) * I)))) = p.2 := by
  rw [show (twistSolid b p).zCoord = _ from congrArg Prod.fst (coords_twistSolid b p),
    show (twistSolid b p).wCoord = _ from congrArg Prod.snd (coords_twistSolid b p)]
  have hs : 0 < √(1 + normSq p.2) := Real.sqrt_pos.2 (by linarith [normSq_nonneg p.2])
  have hn : ‖(twistCore b p).2‖ = (√(1 + normSq p.2))⁻¹ := by
    simp [twistCore, Complex.norm_exp, abs_of_pos hs]
  rw [hn]
  set E := conjIf b (Complex.exp ((2 * π * p.1 : ℝ) * I))
  have hE : E * starRingEnd ℂ E = 1 := by
    rw [Complex.mul_conj, normSq_conjIf, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp
  have hne : (√(1 + normSq p.2) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [twistCore, Complex.real_smul, map_mul, map_div₀, Complex.conj_conj,
    Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
  simp only [E] at hE ⊢
  field_simp
  linear_combination p.2 * hE

lemma twistSolid_recover (b : Bool) (q : SphereThree) (T : ℝ) (hs : 0 < ‖q.wCoord‖)
    (hwT : q.wCoord = (‖q.wCoord‖ : ℂ) * Complex.exp ((2 * π * T : ℝ) * I)) :
    twistSolid b (T, starRingEnd ℂ (q.zCoord / (‖q.wCoord‖ : ℂ) *
      starRingEnd ℂ (conjIf b (Complex.exp ((2 * π * T : ℝ) * I))))) = q := by
  set s := ‖q.wCoord‖
  set u := starRingEnd ℂ (q.zCoord / (s : ℂ) *
      starRingEnd ℂ (conjIf b (Complex.exp ((2 * π * T : ℝ) * I)))) with hu
  have h1 : normSq q.zCoord = 1 - s ^ 2 := by
    have := q.normSq_coords
    rw [normSq_eq_norm_sq q.wCoord] at this
    linarith
  set E := conjIf b (Complex.exp ((2 * π * T : ℝ) * I))
  have hE : E * starRingEnd ℂ E = 1 := by
    rw [Complex.mul_conj, normSq_conjIf, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp
  have hn2 : √(1 + normSq u) = s⁻¹ := by
    rw [hu]
    rw [normSq_conj, map_mul, normSq_conj, map_div₀, normSq_ofReal,
      show normSq E = 1 by simpa [Complex.mul_conj] using congrArg re hE, h1]
    rw [show 1 + (1 - s ^ 2) / (s * s) * 1 = (s⁻¹) ^ 2 by field_simp; ring,
      Real.sqrt_sq (inv_nonneg.2 hs.le)]
  apply Subtype.ext
  rw [← ofPair_coords q, ← ofPair_coords (twistSolid b (T, u)), coords_twistSolid]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [twistCore]
    rw [hn2, inv_inv, Complex.real_smul]
    show (s : ℂ) * (starRingEnd ℂ (starRingEnd ℂ (q.zCoord / (s : ℂ) * starRingEnd ℂ E)) * E) = _
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [Complex.conj_conj]
    field_simp
    linear_combination q.zCoord * hE
  · simp only [twistCore]
    rw [hn2, inv_inv, Complex.real_smul]
    exact hwT.symm

/-- A nonzero number from its norm and an argument taken relative to the angle `2πc`. -/
lemma eq_norm_mul_exp (c : ℝ) {w : ℂ} (hw : w ≠ 0) :
    w = (‖w‖ : ℂ) * Complex.exp ((2 * π * (c + (Complex.log (w *
      starRingEnd ℂ (Complex.exp ((2 * π * c : ℝ) * I)))).im / (2 * π)) : ℝ) * I) := by
  set e := starRingEnd ℂ (Complex.exp ((2 * π * c : ℝ) * I)) with he
  have hne : w * e ≠ 0 := mul_ne_zero hw (by simp [he, Complex.exp_ne_zero])
  have h := (Complex.exp_log hne).symm
  rw [← re_add_im (Complex.log (w * e)), Complex.exp_add, Complex.log_re, ← Complex.ofReal_exp,
    norm_mul, show ‖e‖ = 1 by rw [he, Complex.norm_conj, norm_exp_ofReal_mul_I], mul_one,
    Real.exp_log (norm_pos_iff.2 hw)] at h
  have hc : e * Complex.exp ((2 * π * c : ℝ) * I) = 1 := by
    rw [he, ← Complex.exp_conj, ← Complex.exp_add]; simp [Complex.conj_ofNat]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  calc w = w * e * Complex.exp ((2 * π * c : ℝ) * I) := by rw [mul_assoc, hc, mul_one]
    _ = (‖w‖ : ℂ) * Complex.exp (((Complex.log (w * e)).im : ℝ) * I) *
          Complex.exp ((2 * π * c : ℝ) * I) := congrArg (· * _) h
    _ = _ := by
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        field_simp
        ring

/-- The inverse of `twistSolid` near the angle `2πc`, in coordinates. -/
def twistTorusInverse (b : Bool) (c : ℝ) (p : ℂ × ℂ) : ℝ × ℂ :=
  let t := c + (Complex.log (p.2 * starRingEnd ℂ (Complex.exp ((2 * π * c : ℝ) * I)))).im / (2 * π)
  (t, starRingEnd ℂ (p.1 / (‖p.2‖ : ℂ) *
    starRingEnd ℂ (conjIf b (Complex.exp ((2 * π * t : ℝ) * I)))))

lemma contDiffOn_twistTorusInverse (b : Bool) (c : ℝ) :
    ContDiffOn ℝ ∞ (twistTorusInverse b c)
      {p | p.2 * starRingEnd ℂ (Complex.exp ((2 * π * c : ℝ) * I)) ∈ slitPlane} := fun p hp => by
  unfold twistTorusInverse
  simp only [div_eq_mul_inv]
  have hc2 : p.2 ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero hp)
  have hl : ContDiffAt ℝ ∞ (fun d : ℂ × ℂ => c + (Complex.log (d.2 *
      starRingEnd ℂ (Complex.exp ((2 * π * c : ℝ) * I)))).im * (2 * π)⁻¹) p :=
    contDiffAt_const.add ((imCLM.contDiff.contDiffAt.comp p
      (((Complex.contDiffAt_log hp).restrict_scalars ℝ).comp p
        (contDiffAt_snd.mul contDiffAt_const))).mul contDiffAt_const)
  have hn : ContDiffAt ℝ ∞ (fun d : ℂ × ℂ => (‖d.2‖ : ℂ)) p :=
    ofRealCLM.contDiff.contDiffAt.comp p ((contDiffAt_norm ℝ hc2).comp p contDiffAt_snd)
  exact (hl.prodMk (conjCLE.contDiff.contDiffAt.comp p
    ((contDiffAt_fst.mul (hn.inv (by simpa using hc2))).mul (conjCLE.contDiff.contDiffAt.comp p
      ((conjIf b).contDiff.contDiffAt.comp p
        ((ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_const.mul hl)).mul
          contDiffAt_const).cexp))))).contDiffWithinAt

lemma twistTorusInverse_fst_mem (c : ℝ) {w : ℂ}
    (hq : w * starRingEnd ℂ (Complex.exp ((2 * π * c : ℝ) * I)) ∈ slitPlane) :
    |c + (Complex.log (w * starRingEnd ℂ (Complex.exp ((2 * π * c : ℝ) * I)))).im / (2 * π) - c| <
      1 / 2 := by
  have him := Complex.arg_lt_pi_iff.2 ((Complex.mem_slitPlane_iff).1 hq |>.imp le_of_lt id)
  have hlo := Complex.neg_pi_lt_arg (w * starRingEnd ℂ (Complex.exp ((2 * π * c : ℝ) * I)))
  rw [Complex.log_im, add_sub_cancel_left, abs_lt]
  have : (0 : ℝ) < 2 * π := by positivity
  constructor
  · rw [lt_div_iff₀ this]; linarith
  · rw [div_lt_iff₀ this]; linarith

lemma exp_mem_slitPlane_of_abs_lt (r : ℝ) {x : ℝ} (hx : |x| < 1 / 2) :
    Complex.exp ((r : ℂ) + (2 * π * x : ℝ) * I) ∈ slitPlane := by
  have hb := abs_lt.1 hx
  rw [Complex.exp_mem_slitPlane]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
    add_zero]
  intro h
  rw [(toIocMod_eq_self _).2 (by constructor <;> nlinarith [Real.pi_pos])] at h
  nlinarith [Real.pi_pos]

lemma isLocalDiffeomorphAt_twistSolid (b : Bool) (p₀ : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (twistSolid b) p₀ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  set e₀ := starRingEnd ℂ (Complex.exp ((2 * π * p₀.1 : ℝ) * I)) with he₀
  let inv : SphereThree → ℝ × ℂ := fun q => twistTorusInverse b p₀.1 (q.zCoord, q.wCoord)
  have hw := wCoord_twistSolid_mul b p₀.1
  have hinv : ∀ p : ℝ × ℂ, |p.1 - p₀.1| < 1 / 2 → inv (twistSolid b p) = p := by
    intro p hp
    have ht : p₀.1 + (Complex.log ((twistSolid b p).wCoord * e₀)).im / (2 * π) = p.1 := by
      have hb := abs_lt.1 hp
      rw [hw, Complex.log_exp (by simp; nlinarith [Real.pi_pos])
        (by simp; nlinarith [Real.pi_pos])]
      simp
    refine Prod.ext ht ?_
    simp only [inv, twistTorusInverse]
    rw [← he₀, ht]
    exact recover_twistSolid b p
  let W : Set SphereThree := {q | q.wCoord * e₀ ∈ slitPlane}
  have hre : ∀ p : ℝ × ℂ, |p.1 - p₀.1| < 1 / 2 → twistSolid b p ∈ W := by
    intro p hp
    show _ ∈ slitPlane
    rw [hw]
    exact exp_mem_slitPlane_of_abs_lt _ hp
  have hWopen : IsOpen W := by
    have : Continuous fun q : SphereThree => q.wCoord := by
      have e : wCoord = fun q : SphereThree => ((q.1 2 : ℝ) : ℂ) + ((q.1 3 : ℝ) : ℂ) * I := by
        funext q; simp [wCoord, Complex.ext_iff]
      rw [e]; fun_prop
    exact isOpen_slitPlane.preimage (this.mul continuous_const)
  have hwne : ∀ q ∈ W, q.wCoord ≠ 0 := fun q hq h => by simp [W, h] at hq
  have hrange : ∀ q ∈ W, |(inv q).1 - p₀.1| < 1 / 2 ∧ twistSolid b (inv q) = q := by
    intro q hq
    have hlt : |(inv q).1 - p₀.1| < 1 / 2 := twistTorusInverse_fst_mem p₀.1 hq
    refine ⟨hlt, ?_⟩
    set s := ‖q.wCoord‖
    have hs : 0 < s := norm_pos_iff.2 (hwne q hq)
    exact twistSolid_recover b q _ hs (eq_norm_mul_exp p₀.1 (hwne q hq))
  refine ⟨{ toFun := twistSolid b
            invFun := inv
            source := {p | |p.1 - p₀.1| < 1 / 2}
            target := W
            map_source' := hre
            map_target' := fun q hq => (hrange q hq).1
            left_inv' := hinv
            right_inv' := fun q hq => (hrange q hq).2
            open_source := isOpen_lt (by fun_prop) continuous_const
            open_target := hWopen
            contMDiffOn_toFun := (contMDiff_twistSolid b).contMDiffOn
            contMDiffOn_invFun := ?_ },
    show |p₀.1 - p₀.1| < 1 / 2 by norm_num, Set.eqOn_refl _ _⟩
  exact (contDiffOn_twistTorusInverse b p₀.1).contMDiffOn.comp contMDiff_coords.contMDiffOn fun q hq => hq

end Canon.CircleSurgery
