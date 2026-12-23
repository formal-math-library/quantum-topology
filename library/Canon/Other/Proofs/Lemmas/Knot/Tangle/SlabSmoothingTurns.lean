import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabPieces
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SmoothingPush

/-!
# Turns of bands that differ by a smoothing in a straight box

A straight band that is the crossing in a clear straight box is cut at the four points where the
arms reach the sides of the box. Outside, its pieces are those of the band with a smoothing there
instead; inside, the field is the line of sight and does not turn, so the two bands have the same
turns.

## Main results

* `Canon.turns_eq_of_smoothing`
-/

noncomputable section

open scoped ContDiff Real Topology
open Set Filter Complex Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

open Skein (modelBox modelPoint bend crossingModel smoothingModelOf smoothingStrand)

/-- The points where the models of a crossing and of its smoothings reach the sides of the cube. -/
def armEnds : Set E :=
  {modelPoint 1 0 0, modelPoint (-1) 0 0, modelPoint 0 1 0, modelPoint 0 (-1) 0}

/-- The two strands of the model of a crossing. -/
def crossingStrand (i : Fin 2) (w : ℝ) : E :=
  if i = 0 then modelPoint w 0 (bend (w ^ 2)) else modelPoint 0 w 0

/-- The two arcs of the model of a smoothing. -/
def smoothingArms (β : Bool) (i : Fin 2) (w : ℝ) : E :=
  smoothingStrand β (if i = 0 then 1 else -1) w

/-- Two strands that make up the model `S` in the cube, apart from each other, immersed seen from
above and ending at the arm ends. -/
structure IsStrandPair (S : Set E) (str : Fin 2 → ℝ → E) : Prop where
  differentiable : ∀ i, Differentiable ℝ (str i)
  deriv_ne : ∀ i w, deriv (str i) w 0 ≠ 0 ∨ deriv (str i) w 1 ≠ 0
  inj : ∀ i j, ∀ w ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1, str i w = str j v → i = j ∧ w = v
  inter_box : S ∩ modelBox = ⋃ i, str i '' Ioo (-1) 1
  end_mem : ∀ i, str i (-1) ∈ armEnds ∧ str i 1 ∈ armEnds
  exists_end : ∀ u ∈ armEnds, ∃ i, str i (-1) = u ∨ str i 1 = u

private lemma differentiable_modelPoint {f g h : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) :
    Differentiable ℝ fun w => modelPoint (f w) (g w) (h w) := by
  refine differentiable_euclidean.2 fun j => ?_
  fin_cases j <;> simpa [modelPoint]

private lemma deriv_eq_of_coord {f : ℝ → E} {g : ℝ → ℝ} {w : ℝ} (hf : Differentiable ℝ f)
    (j : Fin 3)
    (h : ∀ v, f v j = g v) : deriv f w j = deriv g w := by
  have e : g = (EuclideanSpace.proj (𝕜 := ℝ) j) ∘ f := funext fun v => (h v).symm
  rw [e]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt w
    (hf w).hasDerivAt).deriv).symm

lemma isStrandPair_crossing : IsStrandPair crossingModel crossingStrand := by
  have hd : ∀ i, Differentiable ℝ (crossingStrand i) := fun i => by
    fin_cases i
    · exact differentiable_modelPoint differentiable_id (differentiable_const _)
        ((Skein.contDiff_bend.differentiable (by simp)).comp (differentiable_pow 2))
    · exact differentiable_modelPoint (differentiable_const _) differentiable_id
        (differentiable_const _)
  have hb : ∀ w : ℝ, |bend (w ^ 2)| < 1 := fun w => by
    rw [abs_of_nonneg (Skein.bend_nonneg _)]
    linarith [Skein.bend_le (w ^ 2)]
  refine ⟨hd, fun i w => ?_, fun i j w _ v _ e => ?_, ?_, fun i => ?_, ?_⟩
  · fin_cases i
    · refine .inl ?_
      rw [deriv_eq_of_coord (hd _) 0 (g := id) fun v => by simp [crossingStrand]]
      simp
    · refine .inr ?_
      rw [deriv_eq_of_coord (hd _) 1 (g := id) fun v => by simp [crossingStrand]]
      simp
  · have e0 := congrArg (fun z : E => z 0) e
    have e1 := congrArg (fun z : E => z 1) e
    have e2 := congrArg (fun z : E => z 2) e
    fin_cases i <;> fin_cases j <;> simp [crossingStrand] at e0 e1 e2 ⊢
    · exact e0
    · subst e0
      simp [bend, Real.smoothTransition.one_of_one_le] at e2
    · subst e0
      simp [bend, Real.smoothTransition.one_of_one_le] at e2
    · exact e1
  · ext u
    constructor
    · rintro ⟨⟨h1, h2⟩ | ⟨h0, h2⟩, hbox⟩
      · refine mem_iUnion.2 ⟨0, u 0, abs_lt.1 (hbox 0), ?_⟩
        ext j; fin_cases j <;> simp [crossingStrand, h1, h2]
      · refine mem_iUnion.2 ⟨1, u 1, abs_lt.1 (hbox 1), ?_⟩
        ext j; fin_cases j <;> simp [crossingStrand, h0, h2]
    · intro hu
      obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hu
      fin_cases i <;> simp [crossingStrand, crossingModel, Skein.modelPoint_mem_modelBox,
        abs_lt.2 hw, hb]
  · have h1 : bend 1 = 0 := Skein.bend_eq_zero (by norm_num)
    fin_cases i <;> simp [crossingStrand, armEnds, h1]
  · have h1 : bend 1 = 0 := Skein.bend_eq_zero (by norm_num)
    rintro u (rfl | rfl | rfl | rfl)
    exacts [⟨0, .inr (by simp [crossingStrand, h1])⟩, ⟨0, .inl (by simp [crossingStrand, h1])⟩,
      ⟨1, .inr rfl⟩, ⟨1, .inl rfl⟩]

lemma isStrandPair_smoothing (β : Bool) : IsStrandPair (smoothingModelOf β) (smoothingArms β) := by
  have hd : ∀ i, Differentiable ℝ (smoothingArms β i) := fun i =>
    (Skein.smoothingTurn β).differentiable.comp
      ((Skein.contDiff_smoothingPoint _).differentiable (by simp))
  have hone : ∀ x : ℝ, |x| = 1 → Skein.smoothingWidth x = 1 := fun x hx => by
    rw [Skein.smoothingWidth_of_half_le_abs (by rw [hx]; norm_num), hx]
  have hsum : ∀ i w, smoothingArms β i w 0 + Skein.smoothingFlip β * smoothingArms β i w 1 = w :=
    fun i w => by
      have e := Skein.smoothingFlip_mul_self β
      simp only [smoothingArms, smoothingStrand, Skein.smoothingTurn_zero, Skein.smoothingTurn_one,
        Skein.smoothingPoint_zero, Skein.smoothingPoint_one]
      linear_combination ((w - (if i = 0 then 1 else -1) * Skein.smoothingWidth w) / 2) * e
  refine ⟨hd, fun i w => ?_, fun i j w _ v _ e => ?_, ?_, fun i => ?_, ?_⟩
  · by_contra! h
    have h0 : HasDerivAt (fun v => smoothingArms β i v 0) 0 w := by
      simpa [h.1, Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt w (hd i w).hasDerivAt
    have h1 : HasDerivAt (fun v => smoothingArms β i v 1) 0 w := by
      simpa [h.2, Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt w (hd i w).hasDerivAt
    have h2 := h0.add (h1.const_mul (Skein.smoothingFlip β))
    rw [show (fun v => smoothingArms β i v 0) + (fun v =>
      Skein.smoothingFlip β * smoothingArms β i v 1) = id from funext (hsum i)] at h2
    simpa using h2.unique (hasDerivAt_id w)
  · obtain ⟨hσ, hw⟩ := Skein.smoothingStrand_inj (σ := if i = 0 then 1 else -1)
      (τ := if j = 0 then 1 else -1) (by split_ifs <;> simp) (by split_ifs <;> simp) e
    refine ⟨?_, hw⟩
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at hσ)
  · ext u
    constructor
    · intro hu
      obtain ⟨σ, w, hσ, hw, rfl⟩ := Skein.exists_smoothingStrand_eq hu
      refine mem_iUnion.2 ⟨if σ = 1 then 0 else 1, w, abs_lt.1 hw, ?_⟩
      rcases hσ with rfl | rfl <;> norm_num [smoothingArms]
    · intro hu
      obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hu
      exact Skein.smoothingStrand_mem (by split_ifs <;> simp) (abs_lt.2 hw)
  · have h1 := hone 1 (by simp)
    have h2 := hone (-1) (by simp)
    constructor <;> fin_cases i <;> cases β <;>
      norm_num [smoothingArms, smoothingStrand, Skein.smoothingTurn, armEnds, PiLp.ext_iff,
        Fin.forall_fin_succ, h1, h2]
  · have h1 := hone 1 (by simp)
    have h2 := hone (-1) (by simp)
    rintro u (rfl | rfl | rfl | rfl) <;> cases β <;>
      norm_num [smoothingArms, smoothingStrand, Skein.smoothingTurn, PiLp.ext_iff,
        Fin.forall_fin_succ, Fin.exists_fin_two, h1, h2]

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- The framed points of a slab band form a closed set. -/
lemma IsStraightBand.isClosed_framedPoints (h : IsStraightBand e γ W) :
    IsClosed (slabFramedPoints γ W) := by
  have : slabFramedPoints γ W = ⋃ c, (fun t => (γ c t, W c t)) '' Icc (0 : ℝ) 1 := by
    refine subset_antisymm (fun q hq => ?_) (iUnion_mono fun c => image_mono
      (Icc_subset_slabTimes c))
    obtain ⟨c, s, hs, rfl⟩ := h.exists_mem_Icc hq
    exact mem_iUnion.2 ⟨c, s, hs, rfl⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun c => (isCompact_Icc.image
    ((h.contDiff c).continuous.prodMk (h.contDiff_field c).continuous)).isClosed

/-- A point of a slab band has one field. -/
lemma IsSlabBand.field_eq (h : IsSlabBand e γ W) {x y : E × E} (hx : x ∈ slabFramedPoints γ W)
    (hy : y ∈ slabFramedPoints γ W) (he : x.1 = y.1) : x.2 = y.2 := by
  obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨rfl, rfl | ⟨⟨i, rfl⟩, j, rfl⟩⟩ := h.eq_imp c d s hs t ht he
  · rfl
  · have := (h.periodic_field i).int_mul j s
    rw [mul_one] at this
    exact this.symm

/-- Scaling the velocity moves no normal coordinate onto a negative multiple of itself. -/
lemma frontNormalCoord_smul_div_mem {v w : E} {r : ℝ} (hr : 0 < r)
    (hz : frontNormalCoord v w ≠ 0) :
    frontNormalCoord (r • v) w / frontNormalCoord v w ∈ slitPlane := by
  set z := frontNormalCoord v w
  set z' := frontNormalCoord (r • v) w
  have hre : z'.re = r⁻¹ * z.re := by
    simp [z, z', frontNormalCoord, div_ofReal_re, -ofReal_pow, -ofReal_add]
    field_simp
  have him : z'.im = z.im := by
    simp [z, z', frontNormalCoord, div_ofReal_im, -ofReal_pow, -ofReal_add]
    field_simp
  refine .inl ?_
  rw [div_re, hre, him, ← add_div]
  refine div_pos ?_ (normSq_pos.2 hz)
  by_cases h0 : z.re = 0
  · have : z.im ≠ 0 := fun h => hz (Complex.ext h0 h)
    rw [h0]
    nlinarith [mul_self_pos.2 this]
  · nlinarith [mul_pos (inv_pos.2 hr) (mul_self_pos.2 h0), mul_self_nonneg z.im]

section Box

variable {p : E} {ε : ℝ} {S : Set E} {K : Set (E × E)}

/-- The differential of a straight box carries the vertical of the model to the line of sight. -/
lemma fderiv_slabBoxPoint_vertical (p : E) (ε : ℝ) (q : E) :
    fderiv ℝ (slabBoxPoint p ε) q Skein.vertical = ε • sightVector := by
  have hd : Differentiable ℝ (slabBoxPoint p ε) :=
    differentiable_euclidean.2 fun j => by fin_cases j <;> simp [slabBoxPoint] <;> fun_prop
  have h := (hd q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const Skein.vertical).const_add q) (by simp)
  rw [one_smul] at h
  refine h.unique ?_
  have := (((hasDerivAt_id (0 : ℝ)).smul_const (ε • sightVector)).const_add (slabBoxPoint p ε q))
  rw [one_smul] at this
  refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
  ext j
  fin_cases j <;> simp [sightVector, Skein.vertical, mul_add, sub_eq_add_neg]
  ring

/-- The point is seen over the open square of the box. -/
def IsOverSquare (p : E) (ε : ℝ) (x : E) : Prop := |x 0 - p 0| < ε ∧ |x 2 - p 2| < ε

lemma isOverSquare_boxPoint (hε : 0 < ε) {u : E} (hu : u ∈ modelBox) :
    IsOverSquare p ε (slabBoxPoint p ε u) := by
  constructor <;> simp [abs_mul, abs_of_pos hε]
  exacts [(mul_lt_iff_lt_one_right hε).2 (hu 0), (mul_lt_iff_lt_one_right hε).2 (hu 1)]

lemma not_isOverSquare_armEnd (hε : 0 < ε) {u : E} (hu : u ∈ armEnds) :
    ¬ IsOverSquare p ε (slabBoxPoint p ε u) := by
  rintro ⟨h0, h1⟩
  rcases hu with rfl | rfl | rfl | rfl <;> simp [abs_of_pos hε] at h0 h1

/-- With the crossing in a clear box the arm ends are among the points outside, framed by the line
of sight. -/
lemma IsSlabModel.armEnd_mem (hX : IsSlabModel (slabBoxPoint p ε) crossingModel K γ W)
    (h : IsStraightBand e γ W) (hε : 0 < ε) {u : E} (hu : u ∈ armEnds) :
    (slabBoxPoint p ε u, ε • sightVector) ∈ K := by
  obtain ⟨i, hi⟩ := isStrandPair_crossing.exists_end u hu
  set g : ℝ → E × E := fun w => (slabBoxPoint p ε (crossingStrand i w), ε • sightVector)
  have hg : Continuous g := by
    have : Continuous (slabBoxPoint p ε) := by unfold slabBoxPoint; fun_prop
    exact (this.comp (isStrandPair_crossing.differentiable i).continuous).prodMk continuous_const
  have hsub : g '' Ioo (-1) 1 ⊆ slabFramedPoints γ W := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hX.framedPoints_eq]
    exact .inr ⟨crossingStrand i w,
      isStrandPair_crossing.inter_box.superset (mem_iUnion.2 ⟨i, mem_image_of_mem _ hw⟩),
      by simp [g, fderiv_slabBoxPoint_vertical]⟩
  have hcl : g '' Icc (-1) 1 ⊆ slabFramedPoints γ W := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact (image_closure_subset_closure_image hg).trans
      (h.isClosed_framedPoints.closure_subset_iff.2 hsub)
  have hmem : (slabBoxPoint p ε u, ε • sightVector) ∈ slabFramedPoints γ W := by
    rcases hi with hi | hi <;> rw [← hi]
    exacts [hcl ⟨-1, by simp, rfl⟩, hcl ⟨1, by simp, rfl⟩]
  refine (hX.framedPoints_eq.subset hmem).resolve_right fun ⟨v, hv, e⟩ =>
    not_isOverSquare_armEnd (p := p) hε hu ?_
  have e1 : slabBoxPoint p ε v = slabBoxPoint p ε u := congrArg Prod.fst e
  exact e1 ▸ isOverSquare_boxPoint hε hv.2

/-- Consecutive points of a finite set that have a given time between them. -/
private lemma exists_consecutive_mem {T : Finset ℝ} {α β t : ℝ} (hα : α ∈ T) (hβ : β ∈ T)
    (hαβ : α < β)
    (ht : t ∈ Icc α β) :
    ∃ u ∈ T, ∃ v ∈ T, u < v ∧ t ∈ Icc u v ∧ ∀ z ∈ T, z ∉ Ioo u v := by
  set A := T.filter fun z => z ≤ t ∧ z < β
  have hA : A.Nonempty := ⟨α, by simp [A, hα, ht.1, hαβ]⟩
  obtain ⟨hu, hut, huβ⟩ := Finset.mem_filter.1 (A.max'_mem hA)
  set B := T.filter fun z => A.max' hA < z
  have hB : B.Nonempty := ⟨β, Finset.mem_filter.2 ⟨hβ, huβ⟩⟩
  obtain ⟨hv, huv⟩ := Finset.mem_filter.1 (B.min'_mem hB)
  refine ⟨_, hu, _, hv, huv, ⟨hut, ?_⟩, fun z hz hz' => ?_⟩
  · rcases lt_or_ge (B.min' hB) β with hlt | hge
    · exact le_of_not_gt fun h => (A.le_max' _ (Finset.mem_filter.2 ⟨hv, h.le, hlt⟩)).not_gt huv
    · exact ht.2.trans hge
  · exact (B.min'_le z (Finset.mem_filter.2 ⟨hz, hz'.1⟩)).not_gt hz'.2

/-- Angles of the field along a straight band seen from the front: a quarter turn where the field
is along the line of sight. -/
lemma IsStraightBand.exists_angles (h : IsStraightBand e γ W) (hg : h.tangle.IsGeneric) :
    ∃ ψ : Fin a ⊕ Fin l → ℝ → ℂ, ∀ c, Continuous (ψ c) ∧
      (∀ t ∈ slabTimes c, ∀ r : ℝ, 0 < r →
        frontNormalCoord (r • deriv (γ c) t) (W c t) / exp (ψ c t) ∈ slitPlane) ∧
      (∀ t ∈ slabTimes c, ∀ r : ℝ, 0 < r → W c t = r • sightVector → exp (ψ c t) = I) ∧
      ∀ i, c = .inr i → ∀ t, exp (ψ c (t + 1)) = exp (ψ c t) := by
  obtain ⟨F, hF⟩ : ∃ F, Tangle.HasTurns (T := h.tangle) γ W F := by
    obtain ⟨δ, hδ, hW⟩ := h.exists_isEndFramed
    have hc : h.tangle.curve = γ := funext fun c => by cases c <;> rfl
    have hA := h.tangle.admits_curve
    rw [hc] at hA
    exact hW.exists_hasTurns hδ hA fun c t ht =>
      h.frontProjection_deriv_ne_zero hg c (Icc_subset_slabTimes c ht)
  obtain ⟨θ, f, -, hθ⟩ := h.exists_lifts hF
  refine ⟨fun c t => ((θ c t).im : ℂ) * I, fun c => ?_⟩
  obtain ⟨hc, hexp, -, hshift⟩ := hθ c
  have hψ : ∀ t ∈ slabTimes c, exp (((θ c t).im : ℂ) * I) =
      (‖exp (θ c t)‖⁻¹ : ℝ) • frontNormalCoord (deriv (γ c) t) (W c t) := by
    intro t ht
    rw [← hexp t ht]
    simp only [Complex.norm_exp, Complex.real_smul, ← Real.exp_neg, ofReal_exp, ← exp_add]
    congr 1
    apply Complex.ext <;> simp
  refine ⟨(continuous_ofReal.comp (continuous_im.comp hc)).mul continuous_const,
    fun t ht r hr => ?_, fun t ht r hr e' => ?_, fun i hi t => ?_⟩
  · have hz : frontNormalCoord (deriv (γ c) t) (W c t) ≠ 0 := hexp t ht ▸ exp_ne_zero _
    rw [hψ t ht, Complex.real_smul, mul_comm, ← div_div, div_eq_mul_inv, mul_comm, ← ofReal_inv,
      ← Complex.real_smul]
    exact mem_slitPlane_of_pos_smul (inv_pos.2 (inv_pos.2 (norm_pos_iff.2 (exp_ne_zero _))))
      (frontNormalCoord_smul_div_mem hr hz)
  · rw [hψ t ht, hexp t ht, e',
      frontNormalCoord_smul_sightVector (h.frontProjection_deriv_ne_zero hg c ht), norm_smul,
      Complex.norm_I, Real.norm_of_nonneg hr.le, mul_one, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul]
  · have := hshift i hi 1 t
    push_cast at this
    simp only [this]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨f c, by apply Complex.ext <;> simp⟩

/-- Windows of a period along the components of a straight band and, in them, cuts at the ends and
at the times on a finite set, which starts the windows of the circles through it. -/
lemma IsStraightBand.exists_cuts (h : IsStraightBand e γ W) {B : Set E} (hB : B.Finite) :
    ∃ (a₀ : Fin a ⊕ Fin l → ℝ) (cuts : Fin a ⊕ Fin l → Finset ℝ), ∀ c,
      Icc (a₀ c) (a₀ c + 1) ⊆ slabTimes c ∧ (∀ i, c = .inl i → a₀ c = 0) ∧
      ((∃ t ∈ slabTimes c, γ c t ∈ B) → c.isLeft = false → γ c (a₀ c) ∈ B) ∧
      ∀ t, t ∈ cuts c ↔ t = a₀ c ∨ t = a₀ c + 1 ∨
        (t ∈ Icc (a₀ c) (a₀ c + 1) ∧ γ c t ∈ B) := by
  classical
  let a₀ : Fin a ⊕ Fin l → ℝ := fun c =>
    if hc : c.isLeft = false ∧ ∃ t, γ c t ∈ B then hc.2.choose else 0
  have hwin : ∀ c, Icc (a₀ c) (a₀ c + 1) ⊆ slabTimes c := by
    rintro (i | i)
    · simp [a₀, slabTimes]
    · exact subset_univ _
  have hfin : ∀ c, {t ∈ Icc (a₀ c) (a₀ c + 1) | γ c t ∈ B}.Finite := by
    intro c
    refine (hB.biUnion fun b _ =>
      (?_ : {t ∈ Icc (a₀ c) (a₀ c + 1) | γ c t = b}.Finite)).subset fun t ht =>
        mem_iUnion₂.2 ⟨_, ht.2, ht.1, rfl⟩
    by_cases hne : ∃ t₀ ∈ Icc (a₀ c) (a₀ c + 1), γ c t₀ = b
    · obtain ⟨t₀, ht₀, e₀⟩ := hne
      refine (Set.toFinite ({t₀ - 1, t₀, t₀ + 1} : Set ℝ)).subset fun t ⟨ht, e'⟩ => ?_
      rcases (h.eq_imp c c t₀ (hwin c ht₀) t (hwin c ht) (e₀.trans e'.symm)).2 with
        rfl | ⟨-, j, rfl⟩
      · simp
      · have h1 : (-1 : ℝ) ≤ j := by linarith [ht.1, ht₀.2]
        have h2 : (j : ℝ) ≤ 1 := by linarith [ht.2, ht₀.1]
        have h1' : -1 ≤ j := by exact_mod_cast h1
        have h2' : j ≤ 1 := by exact_mod_cast h2
        interval_cases j <;> simp [sub_eq_add_neg]
    · exact Set.finite_empty.subset fun t ⟨ht, e'⟩ => hne ⟨t, ht, e'⟩
  refine ⟨a₀, fun c => insert (a₀ c) (insert (a₀ c + 1) (hfin c).toFinset), fun c =>
    ⟨hwin c, fun i hi => by subst hi; simp [a₀], fun ⟨t, _, ht⟩ hc => ?_, fun t => by simp⟩⟩
  have hc' : c.isLeft = false ∧ ∃ t, γ c t ∈ B := ⟨hc, t, ht⟩
  simp only [a₀, dif_pos hc']
  exact hc'.2.choose_spec

/-- A point of the band is among the points outside exactly when it is not seen over the square of
the box. -/
lemma IsSlabModel.mem_iff (hX : IsSlabModel (slabBoxPoint p ε) crossingModel K γ W) (hε : 0 < ε)
    (hK : IsClearBox p ε K) {q : E × E} (hq : q ∈ slabFramedPoints γ W) :
    q ∈ K ↔ ¬ IsOverSquare p ε q.1 := by
  refine ⟨fun hk ⟨h0, h1⟩ => ?_, fun hn => (hX.framedPoints_eq.subset hq).resolve_right ?_⟩
  · rcases hK _ hk with hh | hh <;> linarith
  · rintro ⟨u, hu, rfl⟩
    exact hn (isOverSquare_boxPoint hε hu.2)

/-- Between two times without arm ends a band is among the points outside, or it runs in the box
from arm end to arm end. -/
lemma IsSlabModel.inside_or_outside (hX : IsSlabModel (slabBoxPoint p ε) crossingModel K γ W)
    (h : IsStraightBand e γ W) (hε : 0 < ε) (hK : IsClearBox p ε K) {c : Fin a ⊕ Fin l}
    {u v : ℝ} (huv : u < v) (hsub : Icc u v ⊆ slabTimes c)
    (hno : ∀ t ∈ Ioo u v, γ c t ∉ slabBoxPoint p ε '' armEnds) :
    (∀ t ∈ Icc u v, (γ c t, W c t) ∈ K) ∨
      ∀ t ∈ Icc u v, IsOverSquare p ε (γ c t) ∨ γ c t ∈ slabBoxPoint p ε '' armEnds := by
  let C : Set E := slabBoxPoint p ε '' ⋃ i, crossingStrand i '' Icc (-1) 1
  have hC : IsClosed C := by
    have : Continuous (slabBoxPoint p ε) := by unfold slabBoxPoint; fun_prop
    exact ((isCompact_iUnion fun i => isCompact_Icc.image
      (isStrandPair_crossing.differentiable i).continuous).image this).isClosed
  have hCseen : ∀ x ∈ C, IsOverSquare p ε x ∨ x ∈ slabBoxPoint p ε '' armEnds := by
    rintro _ ⟨w', hw', rfl⟩
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hw'
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hw with rfl | rfl | hw'
    exacts [.inr ⟨_, (isStrandPair_crossing.end_mem i).1, rfl⟩,
      .inr ⟨_, (isStrandPair_crossing.end_mem i).2, rfl⟩,
      .inl (isOverSquare_boxPoint hε (isStrandPair_crossing.inter_box.superset
        (mem_iUnion.2 ⟨i, mem_image_of_mem _ hw'⟩)).2)]
  have hmem : ∀ t ∈ Icc u v, (γ c t, W c t) ∈ slabFramedPoints γ W := fun t ht =>
    mem_iUnion.2 ⟨c, t, hsub ht, rfl⟩
  have hcont : Continuous (γ c) := (h.contDiff c).continuous
  set N : Set ℝ := {t | ¬ IsOverSquare p ε (γ c t)}
  have hN : IsClosed N := by
    have : N = {t | ε ≤ |γ c t 0 - p 0|} ∪ {t | ε ≤ |γ c t 2 - p 2|} := by
      ext t; simp only [N, IsOverSquare, not_and_or, not_lt, mem_ofPred_eq, mem_union]
    rw [this]
    exact (isClosed_le continuous_const (by fun_prop)).union
      (isClosed_le continuous_const (by fun_prop))
  have hM : IsClosed (γ c ⁻¹' C) := hC.preimage hcont
  have hsplit : Ioo u v ⊆ γ c ⁻¹' C ∪ N := fun t ht => by
    by_cases ho : IsOverSquare p ε (γ c t)
    · rcases hX.framedPoints_eq.subset (hmem t (Ioo_subset_Icc_self ht)) with hk | ⟨w', hw', e'⟩
      · exact absurd ho ((hX.mem_iff hε hK (hmem t (Ioo_subset_Icc_self ht))).1 hk)
      · obtain ⟨i, w, hw, e''⟩ := mem_iUnion.1 (isStrandPair_crossing.inter_box.subset hw')
        exact .inl ⟨w', mem_iUnion.2 ⟨i, w, Ioo_subset_Icc_self hw, e''⟩,
          congrArg Prod.fst e'⟩
    · exact .inr ho
  have hmeet : Ioo u v ∩ (γ c ⁻¹' C ∩ N) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun t ⟨ht, htC, htN⟩ =>
      hno t ht ((hCseen _ htC).resolve_left htN)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Ioo _ _ hM hN hsplit
    hmeet with h' | h'
  · exact .inr fun t ht => by
      rw [← closure_Ioo huv.ne] at ht
      exact hCseen _ (hM.closure_subset_iff.2 h' ht)
  · exact .inl fun t ht => by
      refine (hX.mem_iff hε hK (hmem t ht)).2 ?_
      rw [← closure_Ioo huv.ne] at ht
      exact hN.closure_subset_iff.2 h' ht

/-- The pieces of the band outside the box: they are among the points outside, have all of them
other than the arm ends, reach the arm ends only with their ends and meet only there. -/
lemma IsSlabModel.exists_pieces (hX : IsSlabModel (slabBoxPoint p ε) crossingModel K γ W)
    (h : IsStraightBand e γ W) (hg : h.tangle.IsGeneric) (hε : 0 < ε)
    (hK : IsClearBox p ε K) :
    ∃ (ι : Type) (_ : Fintype ι) (β U : ι → ℝ → E) (η : ι → ℝ → ℂ) (closed : ι → Bool),
      (∀ x, Differentiable ℝ (β x)) ∧
      (∀ x, ∀ s ∈ Icc (0 : ℝ) 1, frontProjection (deriv (β x) s) ≠ 0) ∧
      (∀ x, ∀ s ∈ Icc (0 : ℝ) 1, (β x s, U x s) ∈ K) ∧
      (∀ q ∈ K, q.1 ∈ slabBoxPoint p ε '' armEnds ∨ ∃ x, ∃ s ∈ Icc (0 : ℝ) 1, β x s = q.1) ∧
      (∀ x y, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β x s = β y t →
        (x = y ∧ s = t) ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1))) ∧
      (∀ x, ∀ s ∈ Icc (0 : ℝ) 1, β x s ∈ slabBoxPoint p ε '' armEnds → s = 0 ∨ s = 1) ∧
      (∀ x, ContinuousOn (η x) (Icc 0 1)) ∧
      (∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
        frontNormalCoord (r • deriv (β x) s) (U x s) / exp (η x s) ∈ slitPlane) ∧
      (∀ x, closed x = false → ∀ b : Fin 2, (∃ t : ℝ, 0 < t ∧
        U x ((b : ℕ) : ℝ) = t • sightVector) ∧ exp (η x ((b : ℕ) : ℝ)) = I) ∧
      ∀ x, closed x = true → β x 1 = β x 0 ∧ exp (η x 1) = exp (η x 0) := by
  classical
  obtain ⟨ψ, hψ⟩ := h.exists_angles hg
  set B := slabBoxPoint p ε '' armEnds
  obtain ⟨a₀, cuts, hc⟩ :=
    h.exists_cuts (B := B) ((by simp [armEnds] : armEnds.Finite).image _)
  have hIcc : ∀ c, ∀ t ∈ cuts c, t ∈ Icc (a₀ c) (a₀ c + 1) := fun c t ht => by
    rcases ((hc c).2.2.2 t).1 ht with rfl | rfl | h'
    exacts [⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, h'.1]
  have hfield : ∀ c, ∀ t ∈ slabTimes c, γ c t ∈ B → W c t = ε • sightVector := by
    rintro c t ht ⟨u, hu, e'⟩
    exact h.field_eq (mem_iUnion.2 ⟨c, t, ht, rfl⟩)
      (hX.framedPoints_eq.superset (.inl (hX.armEnd_mem h hε hu))) e'.symm
  let ι := {x : Σ c, ↥(cuts c) × ↥(cuts c) // x.2.1.1 < x.2.2.1 ∧
    (∀ z ∈ cuts x.1, z ∉ Ioo x.2.1.1 x.2.2.1) ∧
    ∀ t ∈ Icc x.2.1.1 x.2.2.1, (γ x.1 t, W x.1 t) ∈ K}
  let len : ι → ℝ := fun x => x.1.2.2.1 - x.1.2.1.1
  let τ : ι → ℝ → ℝ := fun x s => x.1.2.1.1 + s * len x
  have hlen : ∀ x, 0 < len x := fun x => sub_pos.2 x.2.1
  have hτ : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, τ x s ∈ Icc x.1.2.1.1 x.1.2.2.1 := fun x s hs =>
    ⟨by nlinarith [hs.1, hlen x], by
      have : s * len x ≤ 1 * len x := mul_le_mul_of_nonneg_right hs.2 (hlen x).le
      simp only [len, τ] at this ⊢
      linarith⟩
  have hτw : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, τ x s ∈ Icc (a₀ x.1.1) (a₀ x.1.1 + 1) := fun x s hs =>
    ⟨(hIcc _ _ x.1.2.1.2).1.trans (hτ x s hs).1, (hτ x s hs).2.trans (hIcc _ _ x.1.2.2.2).2⟩
  have hτt : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, τ x s ∈ slabTimes x.1.1 := fun x s hs =>
    (hc _).1 (hτw x s hs)
  have hinner : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, τ x s ∈ cuts x.1.1 → s = 0 ∨ s = 1 := by
    intro x s hs hcut
    by_contra! hne
    refine x.2.2.1 _ hcut ⟨?_, ?_⟩
    · have : 0 < s * len x := mul_pos (hs.1.lt_of_ne hne.1.symm) (hlen x)
      simp only [τ]; linarith
    · have : s * len x < 1 * len x := mul_lt_mul_of_pos_right (hs.2.lt_of_ne hne.2) (hlen x)
      simp only [τ, len] at this ⊢; linarith
  have hderiv : ∀ x : ι, ∀ s, HasDerivAt (fun s => γ x.1.1 (τ x s))
      (len x • deriv (γ x.1.1) (τ x s)) s := fun x s => by
    have h1 : HasDerivAt (τ x) (len x) s := by
      simpa [τ] using ((hasDerivAt_id s).mul_const (len x)).const_add x.1.2.1.1
    exact (((h.contDiff x.1.1).differentiable (by simp)) _).hasDerivAt.scomp s h1
  refine ⟨ι, inferInstance, fun x s => γ x.1.1 (τ x s), fun x s => W x.1.1 (τ x s),
    fun x s => ψ x.1.1 (τ x s),
    fun x => !x.1.1.isLeft && decide (∀ t ∈ slabTimes x.1.1, γ x.1.1 t ∉ B),
    fun x s => (hderiv x s).differentiableAt, fun x s hs => ?_,
    fun x s hs => x.2.2.2 _ (hτ x s hs),
    fun q hq => ?_, fun x y s hs t ht he => ?_, fun x s hs hb => hinner x s hs
      (((hc _).2.2.2 _).2 (.inr (.inr ⟨hτw x s hs, hb⟩))),
    fun x => ((hψ _).1.comp (by fun_prop)).continuousOn,
    fun x s hs r hr => ?_, fun x hx b => ?_, fun x hx => ?_⟩
  · rw [(hderiv x s).deriv, map_smul, smul_ne_zero_iff]
    exact ⟨(hlen x).ne', h.frontProjection_deriv_ne_zero hg _ (hτt x s hs)⟩
  · have hqX : q ∈ slabFramedPoints γ W := hX.framedPoints_eq.superset (.inl hq)
    have hno := (hX.mem_iff hε hK hqX).1 hq
    obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hqX
    obtain ⟨t', ht', e'⟩ : ∃ t' ∈ Icc (a₀ c) (a₀ c + 1), γ c t' = γ c t := by
      rcases c with i | i
      · refine ⟨t, ?_, rfl⟩
        rw [(hc (.inl i)).2.1 i rfl, zero_add]
        exact ht
      · refine ⟨t - ⌊t - a₀ (.inr i)⌋, ⟨by linarith [Int.floor_le (t - a₀ (.inr i))],
          by linarith [Int.lt_floor_add_one (t - a₀ (.inr i))]⟩, ?_⟩
        simpa using (h.periodic i).sub_int_mul_eq (x := t) ⌊t - a₀ (.inr i)⌋
    obtain ⟨u, hu, v, hv, huv, htuv, hno'⟩ := exists_consecutive_mem (((hc c).2.2.2 _).2 (.inl rfl))
      (((hc c).2.2.2 _).2 (.inr (.inl rfl))) (by linarith) ht'
    rcases hX.inside_or_outside h hε hK huv
      ((Icc_subset_Icc (hIcc c u hu).1 (hIcc c v hv).2).trans (hc c).1)
      (fun z hz hzB => hno' z (((hc c).2.2.2 z).2 (.inr (.inr
        ⟨⟨(hIcc c u hu).1.trans hz.1.le, hz.2.le.trans (hIcc c v hv).2⟩, hzB⟩))) hz) with hs | hs
    · refine .inr ⟨⟨⟨c, ⟨u, hu⟩, ⟨v, hv⟩⟩, huv, hno', hs⟩, (t' - u) / (v - u),
        ⟨div_nonneg (sub_nonneg.2 htuv.1) (sub_pos.2 huv).le,
          (div_le_one (sub_pos.2 huv)).2 (by linarith [htuv.2])⟩, ?_⟩
      simp only [τ, len]
      rw [div_mul_cancel₀ _ (sub_pos.2 huv).ne', add_sub_cancel]
      exact e'
    · exact .inl ((e' ▸ hs t' htuv).resolve_left hno)
  · obtain ⟨hc', hcase⟩ := h.eq_imp _ _ _ (hτt x s hs) _ (hτt y t ht) he
    obtain ⟨⟨c, ⟨u, hu⟩, ⟨v, hv⟩⟩, huv, hn, hk⟩ := x
    obtain ⟨⟨c', ⟨u', hu'⟩, ⟨v', hv'⟩⟩, huv', hn', hk'⟩ := y
    obtain rfl : c = c' := hc'
    set x : ι := ⟨⟨c, ⟨u, hu⟩, ⟨v, hv⟩⟩, huv, hn, hk⟩
    set y : ι := ⟨⟨c, ⟨u', hu'⟩, ⟨v', hv'⟩⟩, huv', hn', hk'⟩
    by_cases hcut : τ x s ∈ cuts c ∧ τ y t ∈ cuts c
    · exact .inr ⟨hinner x s hs hcut.1, hinner y t ht hcut.2⟩
    obtain e' : τ x s = τ y t := by
      rcases hcase with e' | ⟨-, j, e'⟩
      · exact e'
      rcases eq_or_ne j 0 with rfl | hj
      · simpa using e'.symm
      refine absurd ?_ hcut
      have w1 := hτw x s hs
      have w2 := hτw y t ht
      have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      rcases abs_cases (j : ℝ) with ⟨ha, -⟩ | ⟨ha, -⟩
      · refine ⟨((hc c).2.2.2 _).2 (.inl ?_), ((hc c).2.2.2 _).2 (.inr (.inl ?_))⟩ <;>
          linarith [w1.1, w2.2]
      · refine ⟨((hc c).2.2.2 _).2 (.inr (.inl ?_)), ((hc c).2.2.2 _).2 (.inl ?_)⟩ <;>
          linarith [w1.2, w2.1]
    have hz : τ x s ∉ cuts c := fun hz => hcut ⟨hz, e' ▸ hz⟩
    have h1 := hτ x s hs
    have h2 := hτ y t ht
    have h1a : u < τ x s := h1.1.lt_of_ne fun e'' => hz (e'' ▸ hu)
    have h1b : τ x s < v := h1.2.lt_of_ne fun e'' => hz (e''.symm ▸ hv)
    have h2a : u' < τ x s := e' ▸ h2.1.lt_of_ne fun e'' => hz (e'.symm ▸ e'' ▸ hu')
    have h2b : τ x s < v' := e' ▸ h2.2.lt_of_ne fun e'' => hz (e'.symm ▸ e''.symm ▸ hv')
    obtain rfl : u = u' := le_antisymm (le_of_not_gt fun hh => hn' u hu ⟨hh, h1a.trans h2b⟩)
      (le_of_not_gt fun hh => hn u' hu' ⟨hh, h2a.trans h1b⟩)
    obtain rfl : v = v' := le_antisymm (le_of_not_gt fun hh => hn v' hv' ⟨h1a.trans h2b, hh⟩)
      (le_of_not_gt fun hh => hn' v hv ⟨h1a.trans h1b, hh⟩)
    exact .inl ⟨rfl, mul_right_cancel₀ (hlen x).ne' (add_left_cancel e')⟩
  · rw [(hderiv x s).deriv, smul_smul]
    exact (hψ _).2.1 _ (hτt x s hs) _ (mul_pos hr (hlen x))
  · have hs : ((b : ℕ) : ℝ) = 0 ∨ ((b : ℕ) : ℝ) = 1 := by fin_cases b <;> simp
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have hcut : τ x ((b : ℕ) : ℝ) ∈ cuts x.1.1 := by
      rcases hs with hs | hs <;> rw [hs] <;> simp [τ, len]
    suffices hw : ∃ r : ℝ, 0 < r ∧ W x.1.1 (τ x ((b : ℕ) : ℝ)) = r • sightVector from
      ⟨hw, hw.elim fun r hr => (hψ _).2.2.1 _ (hτt x _ hb) r hr.1 hr.2⟩
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, not_forall,
      not_not, exists_prop] at hx
    rcases ((hc _).2.2.2 _).1 hcut with e' | e' | ⟨-, hB⟩
    rotate_left 2
    · exact ⟨ε, hε, hfield _ _ (hτt x _ hb) hB⟩
    all_goals
      rcases hd : x.1.1 with i | i
      all_goals rw [hd] at e' hx
    · refine ⟨1, one_pos, ?_⟩
      rw [e', (hc _).2.1 i rfl, one_smul]
      simpa using (h.end_vertical i 0).2.2
    · exact ⟨ε, hε, hfield _ _ (mem_univ _) (e' ▸ (hc _).2.2.1 (by simpa using hx) rfl)⟩
    · refine ⟨1, one_pos, ?_⟩
      rw [e', (hc _).2.1 i rfl, zero_add, one_smul]
      simpa using (h.end_vertical i 1).2.2
    · refine ⟨ε, hε, hfield _ _ (mem_univ _) ?_⟩
      rw [e', h.periodic i]
      exact (hc _).2.2.1 (by simpa using hx) rfl
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
    obtain ⟨hl, hnoB⟩ := hx
    have hend : ∀ z ∈ cuts x.1.1, z = a₀ x.1.1 ∨ z = a₀ x.1.1 + 1 := fun z hz => by
      rcases ((hc _).2.2.2 z).1 hz with e' | e' | ⟨hh, hb⟩
      exacts [.inl e', .inr e', absurd hb (hnoB _ ((hc _).1 hh))]
    have hu : x.1.2.1.1 = a₀ x.1.1 := (hend _ x.1.2.1.2).resolve_right fun e' => by
      linarith [x.2.1, (hIcc _ _ x.1.2.2.2).2]
    have hv : x.1.2.2.1 = a₀ x.1.1 + 1 := (hend _ x.1.2.2.2).resolve_left fun e' => by
      linarith [x.2.1, (hIcc _ _ x.1.2.1.2).1]
    obtain ⟨i, hi⟩ := Sum.isRight_iff.1 (show x.1.1.isRight = true by
      cases hd : x.1.1 <;> simp [hd] at hl ⊢)
    have h0 : τ x 0 = a₀ x.1.1 := by simp [τ, hu]
    have h1 : τ x 1 = a₀ x.1.1 + 1 := by simp [τ, len, hu, hv]
    simp only [h0, h1]
    exact ⟨by rw [hi]; exact h.periodic i _, (hψ _).2.2.2 i hi _⟩

/-- A band with the model `S` in a clear box is tiled by the pieces outside and two strands, so it
turns as the pieces outside. -/
lemma turns_eq_sum_pieces (hS : IsSlabModel (slabBoxPoint p ε) S K γ W) (h : IsStraightBand e γ W)
    (hg : h.tangle.IsGeneric) (hε : 0 < ε) (hK : IsClearBox p ε K) {str : Fin 2 → ℝ → E}
    (hstr : IsStrandPair S str) (harm : ∀ u ∈ armEnds, (slabBoxPoint p ε u, ε • sightVector) ∈ K)
    {ι : Type} [Fintype ι] {β U : ι → ℝ → E} {η : ι → ℝ → ℂ} {closed : ι → Bool}
    (hd : ∀ x, Differentiable ℝ (β x))
    (hfr : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, frontProjection (deriv (β x) s) ≠ 0)
    (hmem : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, (β x s, U x s) ∈ K)
    (hcover : ∀ q ∈ K, q.1 ∈ slabBoxPoint p ε '' armEnds ∨
      ∃ x, ∃ s ∈ Icc (0 : ℝ) 1, β x s = q.1)
    (hmeet : ∀ x y, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β x s = β y t →
      (x = y ∧ s = t) ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)))
    (harmend : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, β x s ∈ slabBoxPoint p ε '' armEnds → s = 0 ∨ s = 1)
    (hη : ∀ x, ContinuousOn (η x) (Icc 0 1))
    (hrep : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      frontNormalCoord (r • deriv (β x) s) (U x s) / exp (η x s) ∈ slitPlane)
    (hopen : ∀ x, closed x = false → ∀ b : Fin 2, (∃ t : ℝ, 0 < t ∧
      U x ((b : ℕ) : ℝ) = t • sightVector) ∧ exp (η x ((b : ℕ) : ℝ)) = I)
    (hclosed : ∀ x, closed x = true → β x 1 = β x 0 ∧ exp (η x 1) = exp (η x 0))
    {F : ℤ} (hF : Tangle.HasTurns (T := h.tangle) γ W F) :
    (F : ℂ) * (2 * π * I) = ∑ x, (η x 1 - η x 0) := by
  let pos : Fin 2 → ℝ → E := fun i s => slabBoxPoint p ε (str i (2 * s - 1))
  have hI : exp (π / 2 * I) = I := exp_pi_div_two_mul_I
  have hpar : ∀ s ∈ Icc (0 : ℝ) 1, 2 * s - 1 ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hposd : ∀ i s, HasDerivAt (pos i)
      (ε • !₂[2 * deriv (str i) (2 * s - 1) 0, -(2 * deriv (str i) (2 * s - 1) 2),
        2 * deriv (str i) (2 * s - 1) 1]) s := by
    intro i s
    have h1 : HasDerivAt (fun s => str i (2 * s - 1)) ((2 : ℝ) • deriv (str i) (2 * s - 1)) s :=
      (hstr.differentiable i _).hasDerivAt.scomp s
        (by simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1)
    rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro j
    rw [hasFDerivWithinAt_univ]
    suffices hj : HasDerivAt (fun s => pos i s j) ((ε • !₂[2 * deriv (str i) (2 * s - 1) 0,
        -(2 * deriv (str i) (2 * s - 1) 2), 2 * deriv (str i) (2 * s - 1) 1]) j) s by
      refine hj.hasFDerivAt.congr_fderiv ?_
      ext; simp
    have hj := fun k : Fin 3 =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s h1
    fin_cases j
    · simpa [pos, Function.comp_def] using ((hj 0).const_mul ε).const_add (p 0)
    · simpa [pos, Function.comp_def] using ((hj 2).const_mul ε).const_sub (p 1)
    · simpa [pos, Function.comp_def] using ((hj 1).const_mul ε).const_add (p 2)
  have hposfr : ∀ i s, frontProjection (deriv (pos i) s) ≠ 0 := fun i s e' => by
    rw [(hposd i s).deriv] at e'
    simp [frontProjection_apply, hε.ne'] at e'
    rcases hstr.deriv_ne i (2 * s - 1) with h' | h'
    exacts [h' e'.1, h' e'.2]
  have hin : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      str i (2 * s - 1) ∈ S ∩ modelBox ∨ ((s = 0 ∨ s = 1) ∧ str i (2 * s - 1) ∈ armEnds) := by
    intro i s hs
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · exact .inr ⟨.inl rfl, by norm_num; exact (hstr.end_mem i).1⟩
    · exact .inr ⟨.inr rfl, by norm_num; exact (hstr.end_mem i).2⟩
    · exact .inl (hstr.inter_box.superset (mem_iUnion.2
        ⟨i, _, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, rfl⟩))
  have hnoK : ∀ q ∈ K, ∀ u ∈ modelBox, q.1 ≠ slabBoxPoint p ε u := fun q hq u hu e' => by
    have ho := e' ▸ isOverSquare_boxPoint (p := p) hε hu
    rcases hK _ hq with hh | hh <;> linarith [ho.1, ho.2]
  have H : IsFramedTiling γ W (Sum.elim β pos) (Sum.elim U fun _ _ => ε • sightVector)
      (Sum.elim η fun _ _ => π / 2 * I) (Sum.elim closed fun _ => false) := by
    refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | i)
      exacts [hd x, fun s => (hposd i s).differentiableAt]
    · rintro (x | i) s hs
      exacts [hfr x s hs, hposfr i s]
    · rintro (x | i) s hs <;> rw [hS.framedPoints_eq]
      · exact .inl (hmem x s hs)
      · rcases hin i s hs with h' | ⟨-, h'⟩
        · exact .inr ⟨_, h', by simp [pos, fderiv_slabBoxPoint_vertical]⟩
        · exact .inl (harm _ h')
    · rcases hS.framedPoints_eq.subset hq with hk | ⟨u, hu, rfl⟩
      · rcases hcover q hk with ⟨u, hu, e'⟩ | ⟨x, s, hs, e'⟩
        · obtain ⟨i, hi⟩ := hstr.exists_end u hu
          rcases hi with hi | hi
          · exact ⟨.inr i, 0, by simp, by norm_num [pos]; rw [hi, e']⟩
          · exact ⟨.inr i, 1, by simp, by norm_num [pos]; rw [hi, e']⟩
        · exact ⟨.inl x, s, hs, e'⟩
      · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 (hstr.inter_box.subset hu)
        refine ⟨.inr i, (w + 1) / 2, ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_⟩
        simp [pos, show 2 * ((w + 1) / 2) - 1 = w by ring]
    · rintro (x | i) (y | j) s hs t ht he
      · exact (hmeet x y s hs t ht he).imp_left fun ⟨e₁, e₂⟩ => ⟨congrArg _ e₁, e₂⟩
      · rcases hin j t ht with h' | ⟨ht', h'⟩
        · exact absurd he (hnoK _ (hmem x s hs) _ h'.2)
        · exact .inr ⟨harmend x s hs ⟨_, h', he.symm⟩, ht'⟩
      · rcases hin i s hs with h' | ⟨hs', h'⟩
        · exact absurd he.symm (hnoK _ (hmem y t ht) _ h'.2)
        · exact .inr ⟨hs', harmend y t ht ⟨_, h', he⟩⟩
      · have hinj : Injective (slabBoxPoint p ε) := fun u v e' => by
          have e0 := congrArg (fun z : E => z 0) e'
          have e1 := congrArg (fun z : E => z 1) e'
          have e2 := congrArg (fun z : E => z 2) e'
          simp [hε.ne'] at e0 e1 e2
          ext k; fin_cases k <;> assumption
        obtain ⟨rfl, h'⟩ := hstr.inj i j _ (hpar s hs) _ (hpar t ht) (hinj he)
        exact .inl ⟨rfl, by linarith⟩
    · rintro (x | i)
      exacts [hη x, continuousOn_const]
    · rintro (x | i) s hs r hr
      · exact hrep x s hs r hr
      · simp only [Sum.elim_inr, hI]
        rw [frontNormalCoord_smul_sightVector (by
          rw [map_smul, smul_ne_zero_iff]; exact ⟨hr.ne', hposfr i s⟩), Complex.real_smul,
          mul_div_assoc, div_self I_ne_zero, mul_one]
        exact .inl (by simpa using hε)
    · rintro (x | i) hx b
      exacts [hopen x hx b, ⟨⟨ε, hε, rfl⟩, hI⟩]
    · rintro (x | i) hx
      exacts [hclosed x hx, absurd hx Bool.false_ne_true]
  simpa [Fintype.sum_sum_type] using H.turns_eq h hg hF

end Box

/-- **Turns do not see a smoothing.** Straight bands that are the crossing and one of its
smoothings in a clear straight box, with the same framed points outside, have the same turns. -/
theorem turns_eq_of_smoothing {p : E} {ε : ℝ} {K : Set (E × E)} {a' l' : ℕ}
    {e' : Fin a' × Fin 2 ≃ Fin n ⊕ Fin m} {γ' W' : Fin a' ⊕ Fin l' → ℝ → E}
    (h : IsStraightBand e γ W) (h' : IsStraightBand e' γ' W') (hg : h.tangle.IsGeneric)
    (hg' : h'.tangle.IsGeneric) (hε : 0 < ε) (hK : IsClearBox p ε K) (β : Bool)
    (hX : IsSlabModel (slabBoxPoint p ε) crossingModel K γ W)
    (hY : IsSlabModel (slabBoxPoint p ε) (smoothingModelOf β) K γ' W') {F F' : ℤ}
    (hF : Tangle.HasTurns (T := h.tangle) γ W F)
    (hF' : Tangle.HasTurns (T := h'.tangle) γ' W' F') : F = F' := by
  obtain ⟨ι, _, b, U, η, closed, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    hX.exists_pieces h hg hε hK
  have hb : ∀ u ∈ armEnds, _ := fun u hu => hX.armEnd_mem h hε hu
  have e1 := turns_eq_sum_pieces hX h hg hε hK isStrandPair_crossing hb h1 h2 h3 h4 h5 h6 h7 h8 h9
    h10 hF
  have e2 := turns_eq_sum_pieces hY h' hg' hε hK (isStrandPair_smoothing β) hb h1 h2 h3 h4 h5 h6
    h7 h8 h9 h10 hF'
  exact_mod_cast mul_right_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]) (e1.trans e2.symm)

end Canon
