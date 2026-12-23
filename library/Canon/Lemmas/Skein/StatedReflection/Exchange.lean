/-
The mirror image of an exchange of states at the boundary.
-/
import Canon.Lemmas.Skein.Cut.HeightExchange
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.StatedReflection.Arc
import Canon.Lemmas.Skein.StatedReflection.CapSlide
import Canon.Lemmas.Skein.Wall.GraphStrandsLine

/-!
# The mirror image of an exchange of states

The mirror image of the standard strands at the boundary is two strands with their ends in
negative order, and that of the standard cap is the cap at the height `1`.  Moved into a half-ball
nearer to the boundary, the strands become `Skein.endStrandsNeg` there and the cap becomes the
standard cap there.  The height exchange and the exchange of states in this smaller half-ball
then give the relation between the three mirror images.

## Main results

* `Skein.StatedSkein.mk_reflect_stateExchange`: the mirror images of the tangles of an exchange of
  states satisfy the exchange relation at the inverse parameter.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

open KRel (graphRibbon graphRibbonEnd)

/-! ### The smaller half-ball -/

/-- The shrinking `x ↦ x / 4` is smooth. -/
theorem contDiff_quarterStretch : ContDiff ℝ ∞ quarterStretch :=
  contDiff_id.div_const 4

/-- The shrinking `x ↦ x / 4` has positive derivative. -/
theorem deriv_quarterStretch_pos (x : ℝ) : 0 < deriv quarterStretch x := by
  have h : HasDerivAt quarterStretch (1 / 4) x := (hasDerivAt_id x).div_const 4
  rw [h.deriv]
  norm_num

/-- The shrinking `x ↦ x / 4` fixes `0`. -/
theorem quarterStretch_zero : quarterStretch 0 = 0 :=
  zero_div 4

/-- The shrinking `x ↦ x / 4` keeps `[0, 3]` in itself. -/
theorem quarterStretch_three_le : quarterStretch 3 ≤ 3 := by
  norm_num [quarterStretch]

variable {S : Type*} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- The half-ball of the shrunk chart is the part `x₀ ≤ 3/4` of the half-ball. -/
theorem image_comp_quarterStretch_standardHalfBall :
    Prod.map (ψ ∘ KRel.halfPlaneStretch quarterStretch) f '' standardHalfBall =
      Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 3 / 4}) := by
  rw [KRel.image_comp_halfPlaneStretch_standardHalfBall contDiff_quarterStretch
    deriv_quarterStretch_pos quarterStretch_zero quarterStretch_three_le]
  rfl

/-- A picture in the shrunk chart, as a picture in the chart. -/
theorem image_comp_quarterStretch_inter {A B : Set (EuclideanHalfSpace 2 × ℝ)}
    (h : ∀ x t, x.1 0 ≤ 3 → ((KRel.halfPlaneStretch quarterStretch x, t) ∈ B ↔ (x, t) ∈ A)) :
    Prod.map (ψ ∘ KRel.halfPlaneStretch quarterStretch) f '' (A ∩ standardHalfBall) =
      Prod.map ψ f '' (B ∩ (standardHalfBall ∩ {p | p.1.1 0 ≤ 3 / 4})) := by
  rw [KRel.image_comp_halfPlaneStretch]
  congr 1
  ext ⟨y, t⟩
  constructor
  · rintro ⟨⟨x, t'⟩, ⟨hA, hx, ht⟩, hxy⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    obtain ⟨hx', hx''⟩ := KRel.halfPlaneStretch_mem_standardHalfDisc deriv_quarterStretch_pos
      quarterStretch_zero quarterStretch_three_le hx
    exact ⟨(h x t' (le_of_abs_le (hx 0))).2 hA, ⟨hx', ht⟩, hx''⟩
  · rintro ⟨hB, ⟨hy, ht⟩, hy'⟩
    obtain ⟨x, hx, rfl⟩ := KRel.exists_halfPlaneStretch_eq contDiff_quarterStretch.continuous
      deriv_quarterStretch_pos quarterStretch_zero hy hy'
    exact ⟨(x, t), ⟨(h x t (le_of_abs_le (hx 0))).1 hB, hx, ht⟩, rfl⟩

/-- The ends over boundary points in the shrunk chart. -/
theorem image_comp_quarterStretch_of_boundary {Q : Set (EuclideanHalfSpace 2 × ℝ)}
    (hQ : ∀ p ∈ Q, p.1.1 0 = 0) :
    Prod.map (ψ ∘ KRel.halfPlaneStretch quarterStretch) f '' Q = Prod.map ψ f '' Q := by
  refine image_congr fun p hp => Prod.ext (congrArg ψ ?_) rfl
  refine halfPlane_ext ?_ rfl
  rw [KRel.halfPlaneStretch_val_zero deriv_quarterStretch_pos quarterStretch_zero, hQ p hp,
    quarterStretch_zero]

/-! ### The flipped pictures -/

/-- The middle heights of the two flipped strands after the move. -/
def movedHeight : Fin 2 → ℝ → ℝ :=
  ![fun x => Real.smoothTransition (1 - 4 * x) + Real.smoothTransition (2 * x - 2),
    fun x => Real.smoothTransition (2 * x - 2)]

/-- The flip of the standard strands is two strands with their ends in negative order. -/
theorem flipHeight_endStrands :
    flipHeight endStrands = graphRibbon (fun _ => 1) (fun _ => 1) ∪
      graphRibbon (fun _ => -1) (fun x => 1 - Real.smoothTransition (1 - x)) := by
  ext ⟨x, t⟩
  simp only [flipHeight, endStrands, graphRibbon, mem_union, mem_ofPred_eq]
  rw [abs_sub_comm t 1, show |t - (1 - Real.smoothTransition (1 - x.1 0))| =
    |1 - t - Real.smoothTransition (1 - x.1 0)| by rw [← abs_neg]; ring_nf, or_comm]

/-- The flip of the standard cap is the raised cap. -/
theorem flipHeight_endCap : flipHeight endCap = raisedCap := by
  ext ⟨x, t⟩
  simp only [flipHeight, endCap, raisedCap, mem_ofPred_eq]
  rw [abs_sub_comm 1 t]

/-- The flip of the upper end. -/
theorem flipHeight_upperEnd : flipHeight upperEnd = turnEndLower 1 := by
  ext ⟨x, t⟩
  simp only [flipHeight, upperEnd, turnEndLower, mem_ofPred_eq]
  rw [show 1 - t - 1 = -t by ring, abs_neg]

/-- The flip of the lower end. -/
theorem flipHeight_lowerEnd : flipHeight lowerEnd = turnEndUpper 1 := by
  ext ⟨x, t⟩
  simp only [flipHeight, lowerEnd, turnEndUpper, mem_ofPred_eq]
  rw [abs_sub_comm 1 t]

/-- The standard strands and the standard cap have their heights in `[-1/4, 5/4]`. -/
theorem abs_sub_half_le_of_mem {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ endStrands ∨ p ∈ endCap) : |p.2 - 1 / 2| ≤ 3 / 4 := by
  have h0 := Real.smoothTransition.nonneg (1 - p.1.1 0)
  have h1 := Real.smoothTransition.le_one (1 - p.1.1 0)
  rcases hp with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩ <;> rw [abs_le] at h ⊢ <;> constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}

/-- The order of the two added ends does not matter. -/
theorem addEnds_swap {M L : Type*} (e : L → Set M) (U V : Set M) (μ ν : L) :
    addEnds e U V μ ν = addEnds e V U ν μ :=
  funext fun _ => union_right_comm _ _ _

/-- The algebra of the mirrored exchange relation. -/
theorem reflectedExchange_algebra {M : Type*} [AddCommGroup M] [Module R M] (x y : R)
    (hxy : x * y = 1) (A B C Ppm Pmp : M)
    (hA : A = (y ^ 2 - x ^ 6) • Ppm + x ^ 2 • Pmp) (hB : B = x ^ 2 • Ppm)
    (hrel : Pmp = x ^ 4 • Ppm + y • C) : A = y ^ 4 • B + x • C := by
  subst hA hB hrel
  have e1 : y ^ 2 - x ^ 6 + x ^ 2 * x ^ 4 = y ^ 4 * x ^ 2 := by
    calc y ^ 2 - x ^ 6 + x ^ 2 * x ^ 4 = y ^ 2 * (x * y) ^ 2 := by rw [hxy]; ring
      _ = y ^ 4 * x ^ 2 := by ring
  have e2 : x ^ 2 * y = x := by rw [pow_two, mul_assoc, hxy, mul_one]
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, e1, e2, smul_smul]

namespace StatedSkein

/-- **The mirror images of the tangles of an exchange of states** satisfy the exchange relation
at the inverse parameter. -/
theorem mk_reflect_stateExchange [T2Space S] {T₁ T₂ T₃ : StatedSurfaceTangle I S}
    (h : StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃) :
    mk o R r T₁.reflect = ((r⁻¹ ^ 4 : Rˣ) : R) • mk o R r T₂.reflect +
      (r : R) • mk o R r T₃.reflect := by
  obtain ⟨ψ, f, hψ, hf, h1, h3, hd, hb, hno, he1, he2⟩ := h
  set F := mirrorHeight f with hFdef
  have hF : IsHeightChange F := isHeightChange_mirrorHeight hf
  set ψs := ψ ∘ KRel.halfPlaneStretch quarterStretch with hψs_def
  have hψs : IsOrientedHalfDisc o ψs := hψ.comp_halfPlaneStretch contDiff_quarterStretch
    deriv_quarterStretch_pos quarterStretch_zero quarterStretch_three_le
  have hinj := KRel.injOn_prodMap hψ hF
  have hstr : ∀ p ∈ endStrands, |p.2 - 1 / 2| ≤ 3 / 4 := fun p hp =>
    abs_sub_half_le_of_mem (Or.inl hp)
  have hcap : ∀ p ∈ endCap, |p.2 - 1 / 2| ≤ 3 / 4 := fun p hp =>
    abs_sub_half_le_of_mem (Or.inr hp)
  -- the three mirror images in the mirrored chart
  have hR1 : T₁.reflect.1.1 ∩ Prod.map ψ F '' standardHalfBall = Prod.map ψ F ''
      ((graphRibbon (fun _ => 1) (fun _ => 1) ∪
        graphRibbon (fun _ => -1) (fun x => 1 - Real.smoothTransition (1 - x))) ∩
          standardHalfBall) := by
    rw [StatedTangle.reflect_fst, heightMirror_image_inter_halfBall hstr h1, flipHeight_endStrands]
  have hR3 : T₃.reflect.1.1 ∩ Prod.map ψ F '' standardHalfBall =
      Prod.map ψ F '' (raisedCap ∩ standardHalfBall) := by
    rw [StatedTangle.reflect_fst, heightMirror_image_inter_halfBall hcap h3, flipHeight_endCap]
  have hRout3 : T₃.reflect.1.1 \ Prod.map ψ F '' standardHalfBall =
      heightMirror '' (T₃.1.1 \ Prod.map ψ f '' standardHalfBall) :=
    heightMirror_image_diff_halfBall hcap h3
  have hR13 : T₁.reflect.1.1 \ Prod.map ψ F '' standardHalfBall =
      T₃.reflect.1.1 \ Prod.map ψ F '' standardHalfBall := by
    rw [hRout3, StatedTangle.reflect_fst, heightMirror_image_diff_halfBall hstr h1, hd]
  set E' : ℤˣ → Set (S × ℝ) := T₃.reflect.1.2 with hE'
  have hup : heightMirror '' (Prod.map ψ f '' upperEnd) = Prod.map ψ F '' turnEndLower 1 := by
    rw [← flipHeight_upperEnd, hFdef, image_mirrorHeight_flipHeight]
    rintro p ⟨-, -, hp⟩
    rw [abs_le] at hp ⊢
    constructor <;> linarith
  have hlo : heightMirror '' (Prod.map ψ f '' lowerEnd) = Prod.map ψ F '' turnEndUpper 1 := by
    rw [← flipHeight_lowerEnd, hFdef, image_mirrorHeight_flipHeight]
    rintro p ⟨-, -, hp⟩
    rw [abs_le] at hp ⊢
    constructor <;> linarith
  have hends : ∀ (T : StatedSurfaceTangle I S) (μ ν : ℤˣ), T.1.2 =
      addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν →
      T.reflect.1.2 =
        addEnds E' (Prod.map ψ F '' turnEndUpper 1) (Prod.map ψ F '' turnEndLower 1) ν μ := by
    intro T μ ν hT
    funext l
    rw [StatedTangle.reflect_snd, hT, image_addEnds, hup, hlo, addEnds_swap]
    rfl
  have hRe1 := hends T₁ (-1) 1 he1
  have hRe2 := hends T₂ 1 (-1) he2
  -- no end of the cap is in the half-ball
  have hEout : ∀ l, Disjoint (E' l) (Prod.map ψ F '' standardHalfBall) := by
    intro l
    rw [Set.disjoint_left]
    intro y hy hyB
    obtain ⟨hy1, hy2⟩ := StatedTangle.ends_subset_inter_boundary _ _ hy
    have hy' : y ∈ Prod.map ψ F '' (raisedCap ∩ standardHalfBall) := hR3 ▸ ⟨hy1, hyB⟩
    obtain ⟨p, ⟨⟨hc, -⟩, -⟩, rfl⟩ := hy'
    have h0 : p.1.1 0 = 0 := (hψ.2.2.2 p.1).1 (TangleStack.mem_boundary_prod_real_iff.1 hy2)
    rw [h0, Real.smoothTransition.one_of_one_le (by norm_num)] at hc
    nlinarith [mul_self_nonneg (p.1.1 1)]
  -- step a: move the heights of the two strands
  have hZ : ∀ k, ContDiff ℝ ∞ (movedHeight k) := by
    have e : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (2 * x - 2) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    rw [Fin.forall_fin_two]
    exact ⟨(Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).add e, e⟩
  have hmove : ∀ (T : StatedSurfaceTangle I S) (μ ν : ℤˣ), T.1.1 = T₁.reflect.1.1 →
      T.1.2 = addEnds E' (Prod.map ψ F '' turnEndUpper 1) (Prod.map ψ F '' turnEndLower 1) μ ν →
      ∃ T' : StatedSurfaceTangle I S, T.IsotopicB T' ∧
        T'.1.1 = T₃.reflect.1.1 \ Prod.map ψ F '' standardHalfBall ∪
          Prod.map ψ F '' ((graphRibbon (fun _ => 1) (movedHeight 0) ∪
            graphRibbon (fun _ => -1) (movedHeight 1)) ∩ standardHalfBall) ∧
        T'.1.2 =
          addEnds E' (Prod.map ψ F '' turnEndUpper 1) (Prod.map ψ F '' turnEndLower 1) μ ν := by
    intro T μ ν hT1 hT2
    set Y : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun _ => -1] with hY
    set Z : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun x => 1 - Real.smoothTransition (1 - x)] with hZd
    have hYs : ∀ k, ContDiff ℝ ∞ (Y k) := by
      rw [Fin.forall_fin_two]
      exact ⟨contDiff_const, contDiff_const⟩
    have hZs : ∀ k, ContDiff ℝ ∞ (Z k) := by
      rw [Fin.forall_fin_two]
      exact ⟨contDiff_const,
        contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))⟩
    have hb : ∀ x : ℝ, 0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 := fun x =>
      ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
    obtain ⟨T', hiso, hin, hout, hst, -⟩ :=
      KRel.exists_isotopicB_graphRibbons_of_line hψ hF hYs hZs hYs hZ
        (by
          rw [Fin.forall_fin_two]
          refine ⟨fun x hx => ⟨rfl, ?_⟩, fun x hx => ⟨rfl, ?_⟩⟩
          · simp [hZd, movedHeight, Real.smoothTransition.zero_of_nonpos,
              Real.smoothTransition.one_of_one_le, show 1 - 4 * x ≤ 0 by linarith,
              show 1 ≤ 2 * x - 2 by linarith]
          · simp [hZd, movedHeight, Real.smoothTransition.zero_of_nonpos,
              Real.smoothTransition.one_of_one_le, show 1 ≤ 2 * x - 2 by linarith,
              show x ≥ 1 by linarith])
        (by
          rw [Fin.forall_fin_two]
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hY])
        (by
          rw [Fin.forall_fin_two]
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
            simp only [hZd, movedHeight, Matrix.cons_val_zero, Matrix.cons_val_one, abs_lt]
          · have := hb (1 - 4 * x)
            have := hb (2 * x - 2)
            refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> linarith
          · have := hb (1 - x)
            have := hb (2 * x - 2)
            refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
        (by
          rw [Fin.forall_fin_two]
          constructor <;> simp [hZd, movedHeight, Real.smoothTransition.zero_of_nonpos,
            Real.smoothTransition.one_of_one_le])
        (fun u hu x hx h => by
          simp only [hY, Matrix.cons_val_zero, Matrix.cons_val_one] at h
          linarith)
        (T := T) (by rw [hT1, hR1]; rfl)
    have eU : graphRibbonEnd (Y 0 0) (Z 0 0) = turnEndUpper 1 ∧
        graphRibbonEnd (Y 0 0) (movedHeight 0 0) = turnEndUpper 1 := by
      constructor <;> ext p <;> simp [graphRibbonEnd, hY, hZd, movedHeight, turnEndUpper,
        Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le]
    have eL : graphRibbonEnd (Y 1 0) (Z 1 0) = turnEndLower 1 ∧
        graphRibbonEnd (Y 1 0) (movedHeight 1 0) = turnEndLower 1 := by
      constructor <;> ext p <;> simp [graphRibbonEnd, hY, hZd, movedHeight, turnEndLower,
        Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le]
    refine ⟨T', hiso, ?_, ?_⟩
    · rw [← sdiff_union_inter T'.1.1 (Prod.map ψ F '' standardHalfBall), hout, hin, hT1, hR13]
      rfl
    · have := hst E' μ ν hEout (by rw [eU.1, eL.1]; exact hT2)
      rwa [eU.2, eL.2] at this
  obtain ⟨A₁, hA₁iso, hA₁, hA₁e⟩ := hmove T₁.reflect 1 (-1) rfl hRe1
  obtain ⟨A₂, hA₂iso, hA₂, hA₂e⟩ := hmove T₂.reflect (-1) 1
    (by rw [StatedTangle.reflect_fst, hb, StatedTangle.reflect_fst]) hRe2
  -- the picture in the smaller half-ball and outside it
  set GR : Set (EuclideanHalfSpace 2 × ℝ) :=
    graphRibbon (fun _ => 1) (movedHeight 0) ∪ graphRibbon (fun _ => -1) (movedHeight 1) with hGR
  set Hs : Set (EuclideanHalfSpace 2 × ℝ) := standardHalfBall ∩ {p | p.1.1 0 ≤ 3 / 4} with hHs
  have hsmall : Prod.map ψs F '' standardHalfBall = Prod.map ψ F '' Hs :=
    image_comp_quarterStretch_standardHalfBall
  have hsub : Prod.map ψ F '' Hs ⊆ Prod.map ψ F '' standardHalfBall :=
    image_mono inter_subset_left
  have hGRs : Prod.map ψs F '' (endStrandsNeg ∩ standardHalfBall) =
      Prod.map ψ F '' (GR ∩ Hs) := by
    refine image_comp_quarterStretch_inter fun x t hx => ?_
    have e0 : (KRel.halfPlaneStretch quarterStretch x).1 0 = x.1 0 / 4 :=
      KRel.halfPlaneStretch_val_zero deriv_quarterStretch_pos quarterStretch_zero x
    have e2 : Real.smoothTransition (2 * (x.1 0 / 4) - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [hGR, graphRibbon, movedHeight, mem_union, mem_ofPred_eq, endStrandsNeg,
      Matrix.cons_val_zero, Matrix.cons_val_one, e0, e2, KRel.halfPlaneStretch_val_one,
      add_zero, sub_zero, show 1 - 4 * (x.1 0 / 4) = 1 - x.1 0 by ring]
  have hboxA : A₁.1.1 ∩ Prod.map ψs F '' standardHalfBall =
      Prod.map ψs F '' (endStrandsNeg ∩ standardHalfBall) := by
    rw [hsmall, hGRs, hA₁, union_inter_distrib_right, ← hinj.image_inter inter_subset_right
      inter_subset_left, inter_assoc, inter_eq_right.2 (inter_subset_left : Hs ⊆ _)]
    refine union_eq_self_of_subset_left ?_
    rintro y ⟨⟨-, hy⟩, hy'⟩
    exact absurd (hsub hy') hy
  have houtA : A₁.1.1 \ Prod.map ψs F '' standardHalfBall =
      T₃.reflect.1.1 \ Prod.map ψ F '' standardHalfBall ∪
        Prod.map ψ F '' (loweredCap ∩ (standardHalfBall \ Hs)) := by
    have e : (GR ∩ standardHalfBall) \ Hs = loweredCap ∩ (standardHalfBall \ Hs) := by
      ext p
      constructor
      · rintro ⟨⟨hp, hb⟩, hn⟩
        have h34 : 3 / 4 < p.1.1 0 := not_le.1 fun hle => hn ⟨hb, hle⟩
        refine ⟨Or.inr ⟨h34, ?_⟩, hb, hn⟩
        have e1 : Real.smoothTransition (1 - 4 * p.1.1 0) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        rcases hp with ⟨hx, ht⟩ | ⟨hx, ht⟩
        · refine ⟨Or.inl hx, ?_⟩
          simpa [movedHeight, e1] using ht
        · exact ⟨Or.inr hx, by simpa [movedHeight] using ht⟩
      · rintro ⟨hp, hb, hn⟩
        have h34 : 3 / 4 < p.1.1 0 := not_le.1 fun hle => hn ⟨hb, hle⟩
        refine ⟨⟨?_, hb⟩, hn⟩
        have e1 : Real.smoothTransition (1 - 4 * p.1.1 0) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        rcases hp with ⟨hle, -⟩ | ⟨-, hx | hx, ht⟩
        · exact absurd hle h34.not_ge
        · exact Or.inl ⟨hx, by simpa [movedHeight, e1] using ht⟩
        · exact Or.inr ⟨hx, by simpa [movedHeight] using ht⟩
    have himg : Prod.map ψ F '' ((GR ∩ standardHalfBall) \ Hs) =
        Prod.map ψ F '' (GR ∩ standardHalfBall) \ Prod.map ψ F '' Hs := by
      ext y
      constructor
      · rintro ⟨p, ⟨hp, hn⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hp,
          fun ⟨q, hq, he⟩ => hn (hinj hq.1 hp.2 he ▸ hq)⟩
      · rintro ⟨⟨p, hp, rfl⟩, hn⟩
        exact mem_image_of_mem _ ⟨hp, fun h => hn (mem_image_of_mem _ h)⟩
    rw [hsmall, hA₁, union_sdiff_distrib, ← himg, e, sdiff_sdiff,
      union_eq_self_of_subset_right hsub]
  -- no end between the two ends
  have hnoN : NoEndBetween I (A₁.1.1 \ Prod.map ψs F '' standardHalfBall) (ψs 0)
      (Prod.map ψs F '' turnEndLower 1) (Prod.map ψs F '' turnEndUpper 1) := by
    rw [houtA, image_comp_quarterStretch_of_boundary fun p hp => hp.1,
      image_comp_quarterStretch_of_boundary fun p hp => hp.1,
      show ψs 0 = ψ 0 from congrArg ψ (halfPlane_ext
        (by rw [KRel.halfPlaneStretch_val_zero deriv_quarterStretch_pos quarterStretch_zero]
            exact quarterStretch_zero) rfl)]
    rintro p (hp | ⟨y, ⟨-, hyH, hyn⟩, rfl⟩) hpb hpc
    · rw [hRout3] at hp
      obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hp
      rintro _ ⟨⟨x, t⟩, ⟨hx0, hx1, ht⟩, rfl⟩ _ ⟨⟨x', t'⟩, ⟨hx0', hx1', ht'⟩, rfl⟩ ⟨hl, hu⟩
      have hh := hno q hq hpb hpc (Prod.map ψ f (x', 1 - t'))
        (mem_image_of_mem _ ⟨hx0', hx1', by rwa [abs_sub_comm]⟩)
        (Prod.map ψ f (x, 1 - t))
        (mem_image_of_mem _ ⟨hx0, hx1, by rwa [show 1 - t - 1 = -t by ring, abs_neg]⟩)
      simp only [Prod.map_snd, heightMirror] at hl hu hh
      rw [abs_le] at ht ht'
      rw [hFdef, mirrorHeight_of_abs_le f (by rw [abs_le]; constructor <;> linarith)] at hl hu
      exact hh ⟨by linarith, by linarith⟩
    · have h0 : y.1.1 0 = 0 := (hψ.2.2.2 y.1).1 hpb
      exact absurd ⟨hyH, show y.1.1 0 ≤ 3 / 4 by rw [h0]; norm_num⟩ hyn
  have hEs : ∀ l, Disjoint (E' l) (Prod.map ψs F '' standardHalfBall) := fun l => by
    rw [hsmall]
    exact (hEout l).mono_right hsub
  have eU : Prod.map ψs F '' turnEndUpper 1 = Prod.map ψ F '' turnEndUpper 1 :=
    image_comp_quarterStretch_of_boundary fun p hp => hp.1
  have eL : Prod.map ψs F '' turnEndLower 1 = Prod.map ψ F '' turnEndLower 1 :=
    image_comp_quarterStretch_of_boundary fun p hp => hp.1
  obtain ⟨P, hP1, hP2, hP⟩ := StatedSkein.exists_endStrands_of_endStrandsNeg o R r hψs hF hboxA
    hnoN ⟨1, -1, by rw [eU, eL]; exact hA₁e⟩ hEs
  have hin : ∀ μ ν, (P μ ν).1.1 ∩ Prod.map ψs F '' standardHalfBall =
      Prod.map ψs F '' (endStrands ∩ standardHalfBall) := fun μ ν => by
    rw [hP1, union_inter_distrib_right, sdiff_inter_self, empty_union]
    exact inter_eq_left.2 (image_mono inter_subset_right)
  have hPout : ∀ μ ν, (P μ ν).1.1 \ Prod.map ψs F '' standardHalfBall =
      A₁.1.1 \ Prod.map ψs F '' standardHalfBall := fun μ ν => by
    rw [hP1, union_sdiff_distrib, sdiff_sdiff, union_self,
      sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
  obtain ⟨C, hC1, hC2⟩ := StatedTangle.exists_endCap_of_endStrands hψs hF (T := P 1 1) (hin 1 1)
    ⟨1, 1, hP2 1 1⟩ hEs
  rw [hPout] at hC1
  -- the exchange of states in the smaller half-ball
  have hnoP : ∀ p ∈ A₁.1.1 \ Prod.map ψs F '' standardHalfBall, p.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) (ψs 0) →
      ∀ q ∈ Prod.map ψs F '' lowerEnd, ∀ q' ∈ Prod.map ψs F '' upperEnd,
        p.2 ∉ Icc q.2 q'.2 := by
    rintro p hp hpb hpc _ ⟨⟨y, t⟩, ⟨-, -, ht⟩, rfl⟩ _ ⟨⟨y', t'⟩, ⟨-, -, ht'⟩, rfl⟩
    exact hnoN p hp hpb hpc (Prod.map ψs F (HalfPlaneBoundary.bpt (-1), t))
      (mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero (-1),
        HalfPlaneBoundary.bpt_val_one (-1), ht⟩)
      (Prod.map ψs F (HalfPlaneBoundary.bpt 1, t'))
      (mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero 1,
        HalfPlaneBoundary.bpt_val_one 1, ht'⟩)
  have hSX : StatedTangle.IsStateExchange o (-1) 1 (P (-1) 1) (P 1 (-1)) C := by
    refine ⟨ψs, F, hψs, hF, hin _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hC1, union_inter_distrib_right, sdiff_inter_self, empty_union]
      exact inter_eq_left.2 (image_mono inter_subset_right)
    · rw [hPout, hC1, union_sdiff_distrib, sdiff_sdiff, union_self,
        sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
    · rw [hP1, hP1]
    · intro p hp hpb hpc
      rw [hC1] at hp
      rcases hp with hp | ⟨y, ⟨⟨hy, -⟩, -⟩, rfl⟩
      · exact hnoP p hp hpb hpc
      · exfalso
        rw [(hψs.2.2.2 y.1).1 hpb, Real.smoothTransition.one_of_one_le (by norm_num)] at hy
        nlinarith [mul_self_nonneg (y.1.1 1)]
    · rw [hP2, hC2]
    · rw [hP2, hC2]
  -- the mirror image of the cap is isotopic to the cap of the smaller half-ball
  obtain ⟨C', hC'iso, hC'1, hC'2⟩ :=
    StatedTangle.exists_isotopicB_loweredCap (C := T₃.reflect) hψ hF hR3
  have hCC' : C' = C := by
    refine Subtype.ext (Prod.ext ?_ (hC'2.trans hC2.symm))
    have e : Prod.map ψs F '' (endCap ∩ standardHalfBall) =
        Prod.map ψ F '' (loweredCap ∩ Hs) := by
      refine image_comp_quarterStretch_inter fun x t hx => ?_
      have e0 : (KRel.halfPlaneStretch quarterStretch x).1 0 = x.1 0 / 4 :=
        KRel.halfPlaneStretch_val_zero deriv_quarterStretch_pos quarterStretch_zero x
      simp only [loweredCap, endCap, mem_union, mem_ofPred_eq, e0,
        KRel.halfPlaneStretch_val_one, show 4 * (x.1 0 / 4) = x.1 0 by ring]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · linarith
      · exact fun h => Or.inl ⟨by linarith, h⟩
    rw [hC'1, hC1, houtA, e, union_assoc, ← image_union, ← inter_union_distrib_left,
      sdiff_union_of_subset (inter_subset_left : Hs ⊆ _)]
  -- the relation
  have hrel := StatedSkein.mk_stateExchange (R := R) (r := r) hSX
  have hm1 := (hP A₁ rfl).2.2.2 (by rw [eU, eL]; exact hA₁e)
  have hm2 := (hP A₂ (by rw [hA₂, hA₁])).2.2.1 (by rw [eU, eL]; exact hA₂e)
  rw [← StatedSkein.mk_eq_of_isotopic hA₁iso] at hm1
  rw [← StatedSkein.mk_eq_of_isotopic hA₂iso] at hm2
  rw [← hCC', ← StatedSkein.mk_eq_of_isotopic hC'iso] at hrel
  have e2' : (((r ^ 2)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  simp only [Units.val_pow_eq_pow_val, e2'] at hm1 hm2 hrel ⊢
  exact reflectedExchange_algebra (r : R) ((r⁻¹ : Rˣ) : R) r.mul_inv _ _ _ _ _ hm1 hm2 hrel

end StatedSkein

end Skein
