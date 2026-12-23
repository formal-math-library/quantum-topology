import Canon.KhovanovRozansky.MarkedTangleDiagram
import Canon.Lemmas.Port.Analysis.DiffeomorphStep
import Canon.Tangle.Basic

/-!
# Tangles in a box and tangles in a ball

A tangle of Chmutov, Duzhin and Mostovoy lies in a box and ends on two segments of its top and
bottom faces (`TangleB`); a tangle of Khovanov and Rozansky lies in the unit ball and ends on a
great circle (`KhovanovRozansky.TangleInBall`). A smooth embedding of the box without its side faces
into the ball takes the open box onto the open ball and the two segments onto the great circle
without its two points in the plane `z = 0`. So the tangles in a box of given size are the tangles
in the ball that do not end at these two points.

* `SharedLemmasB.BoxTangles.toBall`: the embedding.
* `SharedLemmasB.BoxTangles.exists_tangleInBall`: the image of a tangle in a box.
* `SharedLemmasB.BoxTangles.exists_tangleB`: the tangles in the ball that are images.
-/

open Set Filter
open scoped ContDiff Topology

namespace SharedLemmasB.BoxTangles

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ Ψ : E → E} {U : Set E}

/-- An invertible map keeps immersed curves immersed. -/
theorem deriv_ne_zero (hU : IsOpen U) (hΨ : ∀ p ∈ U, DifferentiableAt ℝ Ψ (Φ p))
    (h : ∀ p ∈ U, Ψ (Φ p) = p) {γ δ : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    (hδ : DifferentiableAt ℝ δ t) (hm : γ t ∈ U) (hd : deriv γ t ≠ 0)
    (he : δ =ᶠ[𝓝 t] fun u => Φ (γ u)) : deriv δ t ≠ 0 := fun h0 => hd (by
  have h1 : γ =ᶠ[𝓝 t] Ψ ∘ δ := by
    filter_upwards [he, hγ.preimage_mem_nhds (hU.mem_nhds hm)] with u hu hu'
    rw [Function.comp_apply, hu, h _ hu']
  have h2 := he.self_of_nhds
  rw [h1.deriv_eq, fderiv_comp_deriv _ (by rw [h2]; exact hΨ _ hm) hδ, h0, map_zero])

/-- The image of an immersed curve with the parameters `[0, 1]`. -/
theorem exists_curve (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hΨ : ∀ p ∈ U, DifferentiableAt ℝ Ψ (Φ p)) (h : ∀ p ∈ U, Ψ (Φ p) = p) {γ : ℝ → E}
    (hγ : ContDiff ℝ ∞ γ) (hm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) :
    ∃ δ : ℝ → E, ContDiff ℝ ∞ δ ∧ ∀ t ∈ Icc (0 : ℝ) 1, δ t = Φ (γ t) ∧ deriv δ t ≠ 0 := by
  obtain ⟨χ, hχ, h1, -, h2⟩ := Port.exists_contDiff_bump isCompact_Icc
    (hU.preimage hγ.continuous) hm
  have hs : ContDiff ℝ ∞ fun t => χ t • Φ (γ t) := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : γ t ∈ U
    · exact hχ.contDiffAt.smul ((hΦ.contDiffAt (hU.mem_nhds ht)).comp t hγ.contDiffAt)
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => ht (h2 h)] with u hu
      rw [image_eq_zero_of_notMem_tsupport hu, zero_smul]
  refine ⟨_, hs, fun t ht => ⟨?_, deriv_ne_zero hU hΨ h hγ.continuous.continuousAt
    (hs.differentiable (by simp) t) (hm t ht) (hd t ht) ?_⟩⟩
  · rw [(eventually_nhdsSet_iff_forall.1 h1 t ht).self_of_nhds, one_smul]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 h1 t ht] with u hu
    rw [hu, one_smul]

variable {a c : ℕ}

/-- Finitely many intervals and circles, embedded as in the definitions of tangles. -/
structure IsEmbedded (arc : Fin a → ℝ → E) (circle : Fin c → ℝ → E) : Prop where
  arc_contDiff : ∀ i, ContDiff ℝ ∞ (arc i)
  circle_contDiff : ∀ j, ContDiff ℝ ∞ (circle j)
  circle_periodic : ∀ j, Function.Periodic (circle j) 1
  arc_deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0
  circle_deriv_ne_zero : ∀ j t, deriv (circle j) t ≠ 0
  arc_injective : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    arc i t = arc i' t' → i = i' ∧ t = t'
  circle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    circle j t = circle j' t' → j = j' ∧ t = t'
  arc_ne_circle : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', arc i t ≠ circle j t'

/-- The image of embedded intervals and circles. -/
theorem IsEmbedded.exists_image (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hΨ : ∀ p ∈ U, DifferentiableAt ℝ Ψ (Φ p)) (h : ∀ p ∈ U, Ψ (Φ p) = p)
    {arc : Fin a → ℝ → E} {circle : Fin c → ℝ → E} (hγ : IsEmbedded arc circle)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arc i t ∈ U) (hcircle : ∀ j t, circle j t ∈ U) :
    ∃ arc' : Fin a → ℝ → E, IsEmbedded arc' (fun j t => Φ (circle j t)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arc' i t = Φ (arc i t) := by
  have hinj : InjOn Φ U := LeftInvOn.injOn fun p hp => h p hp
  choose arc' h1 h2 using fun i => exists_curve hU hΦ hΨ h (hγ.arc_contDiff i) (harc i)
    (hγ.arc_deriv_ne_zero i)
  have hs : ∀ j, ContDiff ℝ ∞ fun t => Φ (circle j t) := fun j =>
    contDiff_iff_contDiffAt.2 fun t => (hΦ.contDiffAt (hU.mem_nhds (hcircle j t))).comp t
      (hγ.circle_contDiff j).contDiffAt
  refine ⟨arc', ⟨h1, hs, fun j t => congrArg Φ (hγ.circle_periodic j t),
    fun i t ht => (h2 i t ht).2,
    fun j t => deriv_ne_zero hU hΨ h (hγ.circle_contDiff j).continuous.continuousAt
      ((hs j).differentiable (by simp) t) (hcircle j t) (hγ.circle_deriv_ne_zero j t) .rfl,
    fun i i' t ht t' ht' e => ?_, fun j j' t ht t' ht' e => hγ.circle_injective j j' t ht t' ht'
      (hinj (hcircle j t) (hcircle j' t') e), fun i j t ht t' e => hγ.arc_ne_circle i j t ht t'
      (hinj (harc i t ht) (hcircle j t') ((h2 i t ht).1.symm.trans e))⟩,
    fun i t ht => (h2 i t ht).1⟩
  exact hγ.arc_injective i i' t ht t' ht' (hinj (harc i t ht) (harc i' t' ht')
    (by rw [← (h2 i t ht).1, e, (h2 i' t' ht').1]))

end Curves

section Map

/-- The interval `(-1, 1)` is mapped onto the line. -/
noncomputable def toLine (t : ℝ) : ℝ := t / √(1 - t ^ 2)

/-- The line is mapped onto the interval `(-1, 1)`. -/
noncomputable def ofLine (t : ℝ) : ℝ := t / √(1 + t ^ 2)

/-- The map of the interval to the line is smooth. -/
theorem contDiffOn_toLine : ContDiffOn ℝ ∞ toLine (Ioo (-1) 1) := fun t ht => by
  have h : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact (contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h.ne')
    (Real.sqrt_pos.2 h).ne').contDiffWithinAt

/-- The map of the line to the interval is smooth. -/
theorem contDiff_ofLine : ContDiff ℝ ∞ ofLine :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity)
    fun t => by positivity

/-- The second map is a left inverse of the first. -/
theorem ofLine_toLine {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : ofLine (toLine t) = t := by
  have h : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : 1 + toLine t ^ 2 = (1 - t ^ 2)⁻¹ := by
    rw [toLine, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  rw [ofLine, h1, Real.sqrt_inv, toLine, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 h).ne']

/-- The second map is a right inverse of the first. -/
theorem toLine_ofLine (t : ℝ) : toLine (ofLine t) = t := by
  have h : 0 < 1 + t ^ 2 := by positivity
  have h1 : 1 - ofLine t ^ 2 = (1 + t ^ 2)⁻¹ := by
    rw [ofLine, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  rw [toLine, h1, Real.sqrt_inv, ofLine, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 h).ne']

/-- The line goes into the interval. -/
theorem ofLine_mem (t : ℝ) : ofLine t ∈ Ioo (-1 : ℝ) 1 := by
  have h : 0 < 1 + t ^ 2 := by positivity
  rw [ofLine, mem_Ioo, ← abs_lt, abs_div, abs_of_pos (Real.sqrt_pos.2 h),
    div_lt_one (Real.sqrt_pos.2 h)]
  exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

/-- The space is mapped onto the open cylinder over the unit disc. -/
noncomputable def toCylinder (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (√(1 + p.1 ^ 2 + p.2.1 ^ 2))⁻¹ • p

/-- The open cylinder over the unit disc is mapped onto the space. -/
noncomputable def ofCylinder (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (√(1 - q.1 ^ 2 - q.2.1 ^ 2))⁻¹ • q

/-- The map of the space to the cylinder is smooth. -/
theorem contDiff_toCylinder : ContDiff ℝ ∞ toCylinder :=
  (((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 1 + p.1 ^ 2 + p.2.1 ^ 2).sqrt
    fun p => by positivity).inv fun p => by positivity).smul contDiff_id

/-- The map of the cylinder to the space is smooth. -/
theorem contDiffAt_ofCylinder {q : ℝ × ℝ × ℝ} (hq : q.1 ^ 2 + q.2.1 ^ 2 < 1) :
    ContDiffAt ℝ ∞ ofCylinder q := by
  have h : 0 < 1 - q.1 ^ 2 - q.2.1 ^ 2 := by linarith
  exact (((by fun_prop : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => 1 - p.1 ^ 2 - p.2.1 ^ 2) q).sqrt
    h.ne').inv (Real.sqrt_pos.2 h).ne').smul contDiffAt_id

/-- The space goes into the cylinder. -/
theorem toCylinder_mem (p : ℝ × ℝ × ℝ) :
    (toCylinder p).1 ^ 2 + (toCylinder p).2.1 ^ 2 < 1 := by
  have h : 0 < 1 + p.1 ^ 2 + p.2.1 ^ 2 := by positivity
  simp only [toCylinder, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt h.le]
  rw [← mul_add, inv_mul_lt_one₀ h]
  linarith

/-- The map of the cylinder is a left inverse of the map of the space. -/
theorem ofCylinder_toCylinder (p : ℝ × ℝ × ℝ) : ofCylinder (toCylinder p) = p := by
  have h : 0 < 1 + p.1 ^ 2 + p.2.1 ^ 2 := by positivity
  have h1 : 1 - (toCylinder p).1 ^ 2 - (toCylinder p).2.1 ^ 2 = (1 + p.1 ^ 2 + p.2.1 ^ 2)⁻¹ := by
    simp only [toCylinder, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, inv_pow,
      Real.sq_sqrt h.le]
    field_simp
    ring
  rw [ofCylinder, h1, Real.sqrt_inv, inv_inv, toCylinder, smul_inv_smul₀ (Real.sqrt_pos.2 h).ne']

/-- The map of the cylinder is a right inverse of the map of the space. -/
theorem toCylinder_ofCylinder {q : ℝ × ℝ × ℝ} (hq : q.1 ^ 2 + q.2.1 ^ 2 < 1) :
    toCylinder (ofCylinder q) = q := by
  have h : 0 < 1 - q.1 ^ 2 - q.2.1 ^ 2 := by linarith
  have h1 : 1 + (ofCylinder q).1 ^ 2 + (ofCylinder q).2.1 ^ 2 = (1 - q.1 ^ 2 - q.2.1 ^ 2)⁻¹ := by
    simp only [ofCylinder, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, inv_pow,
      Real.sq_sqrt h.le]
    field_simp
    ring
  rw [toCylinder, h1, Real.sqrt_inv, inv_inv, ofCylinder, smul_inv_smul₀ (Real.sqrt_pos.2 h).ne']

/-- The map of a box to the ball: the open box goes onto the open ball, and the segments on which
tangles end go to the great circle. -/
noncomputable def toBall (w h : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  toCylinder (toLine (2 * p.1 / w - 1), toLine p.2.1, 2 * p.2.2 / h - 1)

/-- The inverse map. -/
noncomputable def ofBall (w h : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w * (ofLine (ofCylinder q).1 + 1) / 2, ofLine (ofCylinder q).2.1,
    h * ((ofCylinder q).2.2 + 1) / 2)

/-- The points over the open base of the box. -/
def slab (w : ℝ) : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ Ioo 0 w ∧ p.2.1 ∈ Ioo (-1 : ℝ) 1}

/-- The points over the open unit disc. -/
def cylinder : Set (ℝ × ℝ × ℝ) := {q | q.1 ^ 2 + q.2.1 ^ 2 < 1}

/-- The points over the open base form an open set. -/
theorem isOpen_slab (w : ℝ) : IsOpen (slab w) :=
  (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd.fst)

/-- The points over the open disc form an open set. -/
theorem isOpen_cylinder : IsOpen cylinder :=
  isOpen_lt (by fun_prop) continuous_const

variable {w h : ℝ} (hw : 0 < w) (hh : 0 < h)

include hw in
/-- The interval `(0, w)` is rescaled to `(-1, 1)`. -/
theorem rescale_mem_iff {x : ℝ} : 2 * x / w - 1 ∈ Ioo (-1 : ℝ) 1 ↔ x ∈ Ioo 0 w := by
  rw [mem_Ioo, mem_Ioo, neg_lt_sub_iff_lt_add, lt_add_iff_pos_right, div_pos_iff_of_pos_right hw,
    sub_lt_iff_lt_add, div_lt_iff₀ hw]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

include hw in
/-- The map of the box is smooth over its open base. -/
theorem contDiffOn_toBall : ContDiffOn ℝ ∞ (toBall w h) (slab w) := by
  refine contDiff_toCylinder.comp_contDiffOn (ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_))
  · exact contDiffOn_toLine.comp (by fun_prop) fun p hp => (rescale_mem_iff hw).2 hp.1
  · exact contDiffOn_toLine.comp (by fun_prop) fun p hp => hp.2
  · fun_prop

/-- The inverse map is smooth over the open disc. -/
theorem contDiffOn_ofBall : ContDiffOn ℝ ∞ (ofBall w h) cylinder := fun q hq => by
  have h1 := contDiffAt_ofCylinder hq
  have h2 := contDiff_ofLine.contDiffAt.comp q h1.fst
  have h3 := contDiff_ofLine.contDiffAt.comp q h1.snd.fst
  exact ((((contDiffAt_const.mul (h2.add contDiffAt_const)).div_const 2).prodMk (h3.prodMk
    ((contDiffAt_const.mul (h1.snd.snd.add contDiffAt_const)).div_const 2)))).contDiffWithinAt

include hw hh in
/-- The inverse map is a left inverse. -/
theorem ofBall_toBall {p : ℝ × ℝ × ℝ} (hp : p ∈ slab w) : ofBall w h (toBall w h p) = p := by
  rw [ofBall, toBall, ofCylinder_toCylinder, ofLine_toLine ((rescale_mem_iff hw).2 hp.1),
    ofLine_toLine hp.2]
  ext
  · simp; field_simp
  · rfl
  · simp; field_simp

include hw hh in
/-- The inverse map is a right inverse. -/
theorem toBall_ofBall {q : ℝ × ℝ × ℝ} (hq : q ∈ cylinder) : toBall w h (ofBall w h q) = q := by
  have h1 : 2 * (ofBall w h q).1 / w - 1 = ofLine (ofCylinder q).1 := by
    simp only [ofBall]; field_simp; ring
  have h2 : 2 * (ofBall w h q).2.2 / h - 1 = (ofCylinder q).2.2 := by
    simp only [ofBall]; field_simp; ring
  rw [toBall, h1, h2, toLine_ofLine, ofBall, toLine_ofLine]
  exact toCylinder_ofCylinder hq

include hw in
/-- The values of the inverse map lie over the open base of the box. -/
theorem ofBall_mem {q : ℝ × ℝ × ℝ} : ofBall w h q ∈ slab w := by
  obtain ⟨h1, h2⟩ := ofLine_mem (ofCylinder q).1
  exact ⟨⟨div_pos (mul_pos hw (by linarith)) two_pos, by
    change w * (ofLine (ofCylinder q).1 + 1) / 2 < w
    nlinarith⟩, ofLine_mem _⟩

/-- The points between two planes go to the open ball. -/
theorem toCylinder_mem_openBall {p : ℝ × ℝ × ℝ} :
    toCylinder p ∈ KhovanovRozansky.openBall ↔ p.2.2 ∈ Ioo (-1 : ℝ) 1 := by
  have h : 0 < 1 + p.1 ^ 2 + p.2.1 ^ 2 := by positivity
  simp only [KhovanovRozansky.openBall, mem_ofPred_eq, toCylinder, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt h.le]
  rw [← mul_add, ← mul_add, inv_mul_lt_one₀ h, mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one]
  constructor <;> intro <;> linarith

/-- The points of two lines go to the great circle. -/
theorem toCylinder_mem_greatCircle {p : ℝ × ℝ × ℝ} :
    toCylinder p ∈ KhovanovRozansky.greatCircle ↔ p.2.1 = 0 ∧ (p.2.2 = -1 ∨ p.2.2 = 1) := by
  have h : 0 < 1 + p.1 ^ 2 + p.2.1 ^ 2 := by positivity
  simp only [KhovanovRozansky.greatCircle, mem_ofPred_eq, toCylinder, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt h.le, mul_eq_zero, inv_eq_zero,
    (Real.sqrt_pos.2 h).ne', false_or]
  refine and_congr_right fun h0 => ?_
  rw [← mul_add, ← mul_add, inv_mul_eq_one₀ h.ne', or_comm, ← sq_eq_one_iff]
  constructor <;> intro <;> linarith

include hh in
/-- Exactly the points of the open box go to the open ball. -/
theorem toBall_mem_openBall {p : ℝ × ℝ × ℝ} (hp : p ∈ slab w) :
    toBall w h p ∈ KhovanovRozansky.openBall ↔ p ∈ TangleB.openBox w h := by
  rw [toBall, toCylinder_mem_openBall, rescale_mem_iff hh]
  exact ⟨fun h1 => ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2, h1.1, h1.2⟩, fun h1 => h1.2.2.2.2⟩

include hh in
/-- Exactly the points on which tangles may end go to the great circle. -/
theorem toBall_mem_greatCircle {p : ℝ × ℝ × ℝ} (hp : p ∈ slab w) :
    toBall w h p ∈ KhovanovRozansky.greatCircle ↔ p ∈ TangleB.endLines w h := by
  have h1 : toLine p.2.1 = 0 ↔ p.2.1 = 0 := by
    refine div_eq_zero_iff.trans (or_iff_left (Real.sqrt_pos.2 ?_).ne')
    nlinarith [hp.2.1, hp.2.2]
  have h2 : 2 * p.2.2 / h - 1 = -1 ↔ p.2.2 = 0 := by
    rw [sub_eq_neg_self, div_eq_zero_iff, or_iff_left hh.ne', mul_eq_zero, or_iff_right two_ne_zero]
  have h3 : 2 * p.2.2 / h - 1 = 1 ↔ p.2.2 = h := by
    rw [sub_eq_iff_eq_add, div_eq_iff hh.ne', one_add_one_eq_two, mul_right_inj' two_ne_zero]
  rw [toBall, toCylinder_mem_greatCircle, h1, h2, h3]
  exact ⟨fun h4 => ⟨hp.1.1, hp.1.2, h4⟩, fun h4 => h4.2.2⟩

end Map

open KhovanovRozansky

variable {a c : ℕ}

/-- The image of a tangle in a box is a tangle in the ball. -/
theorem exists_tangleInBall (T : TangleB a c) : ∃ L : TangleInBall a c,
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.arc i t = toBall T.width T.height (T.arc i t)) ∧
      ∀ j t, L.circle j t = toBall T.width T.height (T.circle j t) := by
  have hbox : ∀ p ∈ TangleB.openBox T.width T.height, p ∈ slab T.width := fun p hp =>
    ⟨⟨hp.1, hp.2.1⟩, hp.2.2.1, hp.2.2.2.1⟩
  have hend : ∀ p ∈ TangleB.endLines T.width T.height, p ∈ slab T.width := fun p hp =>
    ⟨⟨hp.1, hp.2.1⟩, by rw [hp.2.2.1]; simp⟩
  have harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ slab T.width := fun i t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    exacts [hend _ (T.arc_zero_mem i), hend _ (T.arc_one_mem i), hbox _ (T.arc_mem_openBox i t ht)]
  have hcircle : ∀ j t, T.circle j t ∈ slab T.width := fun j t => hbox _ (T.circle_mem_openBox j t)
  obtain ⟨arc, h1, h2⟩ := IsEmbedded.exists_image (isOpen_slab T.width)
    (contDiffOn_toBall T.width_pos)
    (fun p hp => ((contDiffOn_ofBall (w := T.width) (h := T.height)).contDiffAt
      (isOpen_cylinder.mem_nhds (toCylinder_mem _))).differentiableAt (by simp))
    (fun p hp => ofBall_toBall T.width_pos T.height_pos hp)
    ⟨T.arc_contDiff, T.circle_contDiff, T.circle_periodic, T.arc_deriv_ne_zero,
      T.circle_deriv_ne_zero, T.arc_injective, T.circle_injective, T.arc_ne_circle⟩ harc hcircle
  refine ⟨{ h1 with
    arc := arc
    circle := fun j t => toBall T.width T.height (T.circle j t)
    arc_mem_openBall := fun i t ht => ?_
    circle_mem_openBall := fun j t =>
      (toBall_mem_openBall T.height_pos (hcircle j t)).2 (T.circle_mem_openBox j t)
    arc_zero_mem := fun i => ?_
    arc_one_mem := fun i => ?_ }, h2, fun _ _ => rfl⟩
  · rw [h2 i t (Ioo_subset_Icc_self ht),
      toBall_mem_openBall T.height_pos (harc i t (Ioo_subset_Icc_self ht))]
    exact T.arc_mem_openBox i t ht
  · rw [h2 i 0 (by simp), toBall_mem_greatCircle T.height_pos (harc i 0 (by simp))]
    exact T.arc_zero_mem i
  · rw [h2 i 1 (by simp), toBall_mem_greatCircle T.height_pos (harc i 1 (by simp))]
    exact T.arc_one_mem i

/-- A tangle in the ball with no end point in the plane `z = 0` is the image of a tangle in a box of
any given width and height. -/
theorem exists_tangleB (L : TangleInBall a c)
    (hL : ∀ i, (L.arc i 0).2.2 ≠ 0 ∧ (L.arc i 1).2.2 ≠ 0) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    ∃ T : TangleB a c, T.width = w ∧ T.height = h ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.arc i t = toBall w h (T.arc i t)) ∧
      ∀ j t, L.circle j t = toBall w h (T.circle j t) := by
  have hball : ∀ q ∈ openBall, q ∈ cylinder := fun q hq => by
    have h1 : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 1 := hq
    change q.1 ^ 2 + q.2.1 ^ 2 < 1
    nlinarith [sq_nonneg q.2.2]
  have hend : ∀ q ∈ greatCircle, q.2.2 ≠ 0 → q ∈ cylinder := fun q hq h0 => by
    have h1 := hq.2
    change q.1 ^ 2 + q.2.1 ^ 2 < 1
    linarith [sq_pos_of_ne_zero h0]
  have harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.arc i t ∈ cylinder := fun i t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    exacts [hend _ (L.arc_zero_mem i) (hL i).1, hend _ (L.arc_one_mem i) (hL i).2,
      hball _ (L.arc_mem_openBall i t ht)]
  have hcircle : ∀ j t, L.circle j t ∈ cylinder := fun j t => hball _ (L.circle_mem_openBall j t)
  obtain ⟨arc, h1, h2⟩ := IsEmbedded.exists_image isOpen_cylinder
    (contDiffOn_ofBall (w := w) (h := h))
    (fun q _ => ((contDiffOn_toBall (h := h) hw).contDiffAt
      ((isOpen_slab w).mem_nhds (ofBall_mem hw))).differentiableAt (by simp))
    (fun q hq => toBall_ofBall hw hh hq)
    ⟨L.arc_contDiff, L.circle_contDiff, L.circle_periodic, L.arc_deriv_ne_zero,
      L.circle_deriv_ne_zero, L.arc_injective, L.circle_injective, L.arc_ne_circle⟩ harc hcircle
  have h3 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.arc i t = toBall w h (arc i t) := fun i t ht => by
    rw [h2 i t ht, toBall_ofBall hw hh (harc i t ht)]
  have h4 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arc i t ∈ slab w := fun i t ht => by
    rw [h2 i t ht]
    exact ofBall_mem hw
  have h5 : ∀ j t, L.circle j t = toBall w h (ofBall w h (L.circle j t)) := fun j t =>
    (toBall_ofBall hw hh (hcircle j t)).symm
  exact ⟨{ h1 with
    width := w
    height := h
    width_pos := hw
    height_pos := hh
    arc := arc
    circle := fun j t => ofBall w h (L.circle j t)
    arc_mem_openBox := fun i t ht => (toBall_mem_openBall hh (h4 i t (Ioo_subset_Icc_self ht))).1
      (h3 i t (Ioo_subset_Icc_self ht) ▸ L.arc_mem_openBall i t ht)
    circle_mem_openBox := fun j t =>
      (toBall_mem_openBall hh (ofBall_mem hw)).1 (h5 j t ▸ L.circle_mem_openBall j t)
    arc_zero_mem := fun i => (toBall_mem_greatCircle hh (h4 i 0 (by simp))).1
      (h3 i 0 (by simp) ▸ L.arc_zero_mem i)
    arc_one_mem := fun i => (toBall_mem_greatCircle hh (h4 i 1 (by simp))).1
      (h3 i 1 (by simp) ▸ L.arc_one_mem i) }, rfl, rfl, h3, h5⟩

end SharedLemmasB.BoxTangles
