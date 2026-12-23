/-
A band which is a graph over the plan of a slab cell is a strand with a good plan.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellPlanSlide
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapCells
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapFloor

/-!
# Graph strands of a slab cell

Let `Γ = triangularChart R (betweenHeight (f ∘ R) (g ∘ R))` be the slab cell over the plan `R`
between the floor `f` and the ceiling `g`.  The band `(t, s) ↦ (R (t, s / 4), h t)`, the image
under `R` of the plan of the flat strip at the height `h t`, is a strand with a good plan of the
cell (`Skein.KCF.isPlanStrand_graph`) as soon as `h` is half-way between the floor and the
ceiling near the two ends and lies between them over the rectangle: its plan velocity is the
image of the first vector of the basis under the differential of `R`, and the plan of its
transverse derivative a quarter of the image of the second one.

The bands of the three cells which undo the swap of the corner model
(`Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapModel`) are graph strands: the upper band of the
standard crossing and the arch in the cell of the first move
(`Skein.KCF.isPlanStrand_unswapOverStrip`, `Skein.KCF.isPlanStrand_unswapArchStrip_one`), the
lower band of the crossing in the cell of the second move
(`Skein.KCF.isPlanStrand_unswapUnderStrip`), and the arch in the cell of the third move
(`Skein.KCF.isPlanStrand_unswapArchStrip_three`).
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSlide

variable {R : ℝ × ℝ → ℝ × ℝ} {f g : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {δ : ℝ}

/-- The differential of a map of the plane with nonzero Jacobian determinant is injective. -/
theorem injective_fderiv_of_plane_det_ne_zero {q : ℝ × ℝ}
    (hdet : (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1 ≠ 0) :
    Function.Injective (fderiv ℝ R q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [← Prod.mk.eta (p := v), fderiv_plane_apply] at hv
  obtain ⟨a, b⟩ := eq_zero_of_plane_det_ne_zero hdet hv
  exact Prod.ext a b

/-- The band over the image under `R` of the plan of the flat strip, at the height `h t`, is
smooth. -/
theorem contDiff_graphStrand (hR : ContDiff ℝ ∞ R) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (!₂[(R (q.1, q.2 / 4)).1, (R (q.1, q.2 / 4)).2, h q.1] : EuclideanSpace ℝ (Fin 3)) := by
  have hP : ContDiff ℝ ∞ fun q : ℝ × ℝ => R (q.1, q.2 / 4) :=
    hR.comp (contDiff_fst.prodMk (contDiff_snd.div_const 4))
  exact contDiff_vec (contDiff_fst.comp hP) (contDiff_snd.comp hP) (hh.comp contDiff_fst)

/-- The plan of the differential of the band over the image under `R` of the plan of the flat
strip. -/
theorem fderiv_graphStrand_plan (hR : ContDiff ℝ ∞ R) (hh : ContDiff ℝ ∞ h) (t s a b : ℝ) :
    (fderiv ℝ (fun q : ℝ × ℝ => (!₂[(R (q.1, q.2 / 4)).1, (R (q.1, q.2 / 4)).2, h q.1] :
        EuclideanSpace ℝ (Fin 3))) (t, s) (a, b) 0,
      fderiv ℝ (fun q : ℝ × ℝ => (!₂[(R (q.1, q.2 / 4)).1, (R (q.1, q.2 / 4)).2, h q.1] :
        EuclideanSpace ℝ (Fin 3))) (t, s) (a, b) 1) = fderiv ℝ R (t, s / 4) (a, b / 4) := by
  have hσ := ((contDiff_graphStrand hR hh).differentiable (by simp) (t, s)).hasFDerivAt
  have h1 := planProj.hasFDerivAt.comp (t, s) hσ
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) with hLdef
  have hL : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 / 4)) L (t, s) := by
    have e : (fun q : ℝ × ℝ => (q.1, q.2 / 4)) = L := by
      funext p
      simp [hLdef, div_eq_inv_mul]
    rw [e]
    exact L.hasFDerivAt
  have h2 := (hR.differentiable (by simp) (t, s / 4)).hasFDerivAt.comp (t, s) hL
  have h3 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A (a, b)) (h1.unique h2)
  simpa [hLdef, div_eq_inv_mul] using h3

/-- **A graph over the plan of a slab cell is a strand with a good plan.**  Let `R` be an
injective immersion of the plane and `f < g` two smooth functions of the plane.  The band
`(t, s) ↦ (R (t, s / 4), h t)` is a strand with a good plan of the slab cell over `R` between
the floor `f` and the ceiling `g`, if the smooth height `h` is half-way between the floor and
the ceiling near the two ends and lies between them over the rectangle `[-3, 3] × [-1, 1]`. -/
theorem isPlanStrand_graph {R : ℝ × ℝ → ℝ × ℝ} {f g : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {δ : ℝ}
    (hR : ContDiff ℝ ∞ R) (hRinj : Function.Injective R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfg : ∀ q, f q < g q)
    (hh : ContDiff ℝ ∞ h) (hδ : 0 < δ)
    (hflat : ∀ t s, 2 ≤ |t| → |t| ≤ 3 → |s| ≤ 1 + δ →
      h t = (f (R (t, s / 4)) + g (R (t, s / 4))) / 2)
    (hmem : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      f (R (t, s / 4)) ≤ h t ∧ h t ≤ g (R (t, s / 4))) :
    IsPlanStrand R (betweenHeight (f ∘ R) (g ∘ R))
      (fun q => !₂[(R (q.1, q.2 / 4)).1, (R (q.1, q.2 / 4)).2, h q.1]) δ := by
  set σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => !₂[(R (q.1, q.2 / 4)).1, (R (q.1, q.2 / 4)).2, h q.1] with hσdef
  have hσ : ContDiff ℝ ∞ σ := contDiff_graphStrand hR hh
  have hplan : ∀ t s : ℝ, (σ (t, s) 0, σ (t, s) 1) = R (t, s / 4) := fun t s => rfl
  have hfd : ∀ t s a b : ℝ, (fderiv ℝ σ (t, s) (a, b) 0, fderiv ℝ σ (t, s) (a, b) 1) =
      fderiv ℝ R (t, s / 4) (a, b / 4) := fderiv_graphStrand_plan hR hh
  -- the velocity of the core and the transverse derivative along the core, in the plan
  have hcore : ∀ t : ℝ, (deriv (fun τ => σ (τ, 0) 0) t, deriv (fun τ => σ (τ, 0) 1) t) =
      fderiv ℝ R (t, 0) (1, 0) := fun t => by
    have hd := hasDerivAt_fst_coord (hσ.differentiable (by simp) (t, 0))
    have e := hfd t 0 1 0
    rw [zero_div] at e
    rw [← e]
    exact Prod.ext (hd 0).deriv (hd 1).deriv
  have htrans : ∀ t : ℝ, (fderiv ℝ σ (t, 0) (0, 1) 0, fderiv ℝ σ (t, 0) (0, 1) 1) =
      (1 / 4 : ℝ) • fderiv ℝ R (t, 0) (0, 1) := fun t => by
    have e := hfd t 0 0 1
    rw [zero_div] at e
    rw [e, fderiv_plane_apply, zero_smul, zero_add]
  have hcore0 : ∀ t : ℝ, deriv (fun τ => σ (τ, 0) 0) t = (fderiv ℝ R (t, 0) (1, 0)).1 :=
    fun t => congrArg Prod.fst (hcore t)
  have hcore1 : ∀ t : ℝ, deriv (fun τ => σ (τ, 0) 1) t = (fderiv ℝ R (t, 0) (1, 0)).2 :=
    fun t => congrArg Prod.snd (hcore t)
  have htrans0 : ∀ t : ℝ, fderiv ℝ σ (t, 0) (0, 1) 0 = 1 / 4 * (fderiv ℝ R (t, 0) (0, 1)).1 :=
    fun t => congrArg Prod.fst (htrans t)
  have htrans1 : ∀ t : ℝ, fderiv ℝ σ (t, 0) (0, 1) 1 = 1 / 4 * (fderiv ℝ R (t, 0) (0, 1)).2 :=
    fun t => congrArg Prod.snd (htrans t)
  refine ⟨hδ, hσ, fun t s ht ht3 hs => ?_, fun t ht s hs => ?_, fun t _ t' _ s _ s' _ heq => ?_,
    fun t _ s _ v v' hvv' => ?_, fun t _ q hq => Or.inl ?_, fun t _ => ?_,
    fun t₁ _ t₂ _ e0 e1 => ?_⟩
  · show (!₂[(R (t, s / 4)).1, (R (t, s / 4)).2, h t] : EuclideanSpace ℝ (Fin 3)) =
      !₂[(R (t, s / 4)).1, (R (t, s / 4)).2, betweenHeight (f ∘ R) (g ∘ R) !₂[t, s / 4, 0]]
    rw [betweenHeight_middle, hflat t s ht ht3 hs]
    rfl
  · refine ((isOrientedBall_slab hR hRinj hRdet hf hg hfg).2.2 _).2 ⟨⟨(t, s / 4), ⟨ht, ?_⟩, rfl⟩,
      hmem t ht s hs⟩
    constructor <;> linarith [hs.1, hs.2]
  · have e : R (t, s / 4) = R (t', s' / 4) := by
      rw [← hplan t s, ← hplan t' s', heq]
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hRinj e)
    exact ⟨e1, by linarith⟩
  · have e : fderiv ℝ R (t, s / 4) (v.1, v.2 / 4) = fderiv ℝ R (t, s / 4) (v'.1, v'.2 / 4) := by
      rw [← hfd t s v.1 v.2, ← hfd t s v'.1 v'.2, Prod.mk.eta, Prod.mk.eta, hvv']
    obtain ⟨e1, e2⟩ := Prod.mk.inj (injective_fderiv_of_plane_det_ne_zero (hRdet (t, s / 4)).ne' e)
    exact Prod.ext e1 (by linarith)
  · have hq' : q = (t, 0) := hRinj (hq.trans (by rw [hplan, zero_div]))
    rw [hq', hcore0, hcore1]
    exact hRdet (t, 0)
  · rw [hcore0, hcore1, htrans0, htrans1]
    linarith [hRdet (t, 0)]
  · have e : R (t₁, 0) = R (t₂, 0) := by
      have : (σ (t₁, 0) 0, σ (t₁, 0) 1) = (σ (t₂, 0) 0, σ (t₂, 0) 1) := by rw [e0, e1]
      rwa [hplan, hplan, zero_div] at this
    exact (Prod.mk.inj (hRinj e)).1

/-! ### The bands of the three cells which undo the swap -/

section Unswap

open SmoothReparam
open Skein.DiscArc (plateau plateau_nonneg plateau_le_one plateau_of_le plateau_of_ge
  plateau_of_mem)

/-- The hill is below the arch. -/
theorem hill_le_unswapArch (x : ℝ) : hill x ≤ unswapArch x := by
  rcases le_or_gt |x| (14 / 5) with h | h
  · rw [unswapArch_of_abs_le h]
    exact Skein.hill_le_one x
  · rw [Skein.hill_of_one_le (by linarith)]
    exact unswapArch_nonneg x

/-- The upper band of the standard crossing is a strand with a good plan in the cell of the
first move: its height `hill x` lies between the floor and the ceiling of the cell. -/
theorem isPlanStrand_unswapOverStrip :
    IsPlanStrand unswapAxisPlan unswapHeightOne unswapOverStrip (1 / 4) := by
  refine isPlanStrand_graph (h := fun t => hill (unswapLength t)) contDiff_unswapAxisPlan
    injective_unswapAxisPlan unswapAxisPlan_det_pos contDiff_unswapFloorOne contDiff_unswapCeilOne
    unswapFloorOne_lt_unswapCeilOne (Skein.contDiff_hill.comp contDiff_unswapLength) (by norm_num)
    ?_ ?_
  · intro t s ht _ _
    have hx := le_abs_unswapLength_iff.2 ht
    simp only [unswapAxisPlan, unswapFloorOne, unswapCeilOne]
    rw [Skein.hill_of_one_le (by linarith), unswapArch_of_le_abs hx]
    ring
  · intro t _ s _
    simp only [unswapAxisPlan, unswapFloorOne, unswapCeilOne]
    have h1 := Skein.hill_nonneg (unswapLength t)
    have h2 := Skein.hill_nonneg (s / 4)
    have h3 := unswapArch_nonneg (unswapLength t)
    constructor <;> linarith

/-- The arch is a strand with a good plan in the cell of the first move: it lies above the
upper band of the standard crossing, hence above the floor of the cell, and below its
ceiling. -/
theorem isPlanStrand_unswapArchStrip_one :
    IsPlanStrand unswapAxisPlan unswapHeightOne unswapArchStrip (1 / 4) := by
  refine isPlanStrand_graph (h := fun t => unswapArch (unswapLength t)) contDiff_unswapAxisPlan
    injective_unswapAxisPlan unswapAxisPlan_det_pos contDiff_unswapFloorOne contDiff_unswapCeilOne
    unswapFloorOne_lt_unswapCeilOne (contDiff_unswapArch.comp contDiff_unswapLength) (by norm_num)
    ?_ ?_
  · intro t s ht _ _
    have hx := le_abs_unswapLength_iff.2 ht
    simp only [unswapAxisPlan, unswapFloorOne, unswapCeilOne]
    rw [Skein.hill_of_one_le (by linarith), unswapArch_of_le_abs hx]
    ring
  · intro t _ s _
    simp only [unswapAxisPlan, unswapFloorOne, unswapCeilOne]
    have h1 := Skein.hill_nonneg (unswapLength t)
    have h2 := Skein.hill_nonneg (s / 4)
    have h3 := hill_le_unswapArch (unswapLength t)
    constructor <;> linarith

/-- The lower band of the standard crossing is a strand with a good plan in the cell of the
second move: its height `-hill y` lies above the floor `-2`, and below the ceiling, which over
the band `|x| ≤ 1/4` is a convex combination of `2` and `1/2`. -/
theorem isPlanStrand_unswapUnderStrip :
    IsPlanStrand unswapTurnPlan unswapHeightTwo unswapUnderStrip (1 / 4) := by
  have key := isPlanStrand_graph (h := fun t => -hill (unswapLength t)) (δ := 1 / 4)
    contDiff_unswapTurnPlan injective_unswapTurnPlan unswapTurnPlan_det_pos
    (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (-2 : ℝ)) contDiff_unswapCeilTwo
    neg_two_lt_unswapCeilTwo (Skein.contDiff_hill.comp contDiff_unswapLength).neg (by norm_num)
    ?_ ?_
  · have e : unswapUnderStrip = fun q : ℝ × ℝ =>
        (!₂[(unswapTurnPlan (q.1, q.2 / 4)).1, (unswapTurnPlan (q.1, q.2 / 4)).2,
          -hill (unswapLength q.1)] : EuclideanSpace ℝ (Fin 3)) := by
      funext q
      simp only [unswapUnderStrip, underStrip, unswapTurnPlan, neg_div]
    rw [e]
    exact key
  · intro t s ht _ _
    have hx := le_abs_unswapLength_iff.2 ht
    simp only [unswapTurnPlan, unswapCeilTwo]
    have hP : plateau (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) (unswapLength t) = 0 := by
      rcases le_abs.1 hx with h | h
      · exact plateau_of_ge (by norm_num) (by linarith)
      · exact plateau_of_le (by norm_num) (by linarith)
    rw [Skein.hill_of_one_le (by linarith), hP]
    ring
  · intro t _ s hs
    simp only [unswapTurnPlan, unswapCeilTwo]
    have h1 := Skein.hill_nonneg (unswapLength t)
    have h2 := Skein.hill_le_one (unswapLength t)
    have hx : |-(s / 4)| ≤ 1 / 4 := by
      rw [abs_neg, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    have hA : unswapArch (-(s / 4)) = 1 := unswapArch_of_abs_le (by linarith)
    have hQ : plateau (-(14 / 5)) (-(11 / 4)) (11 / 4) (14 / 5) (-(s / 4)) = 1 :=
      plateau_of_mem (by norm_num) (by norm_num) (by linarith [(abs_le.1 hx).1])
        (by linarith [(abs_le.1 hx).2])
    have hP0 := plateau_nonneg (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) (unswapLength t)
    have hP1 := plateau_le_one (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) (unswapLength t)
    rw [hA, hQ]
    constructor <;> nlinarith

/-- Near the first axis the separating floor is below half the height of the arch. -/
theorem unswapSep_le_half_unswapArch {x y : ℝ} (hy : |y| ≤ 1 / 4) :
    unswapSep (x, y) ≤ unswapArch x / 2 := by
  rcases le_or_gt |x| (14 / 5) with h | h
  · rw [unswapArch_of_abs_le h]
    linarith [(unswapSep_mem (x, y)).2]
  · have h0 := unswapArch_nonneg x
    rcases lt_abs.1 h with h' | h'
    · have := unswapSep_le_of_le_fst (q := (x, y)) h'.le (by linarith)
      linarith
    · rw [unswapSep_of_le_fst (q := (x, y)) (by linarith) (by linarith [(abs_le.1 hy).1])]
      linarith

/-- The arch is a strand with a good plan in the cell of the third move: near the first axis
the separating floor is at most `1/100` where the arch is at height `1`, and negative over the
two ends of the square. -/
theorem isPlanStrand_unswapArchStrip_three :
    IsPlanStrand unswapAxisPlan unswapHeightThree unswapArchStrip (1 / 4) := by
  refine isPlanStrand_graph (h := fun t => unswapArch (unswapLength t)) contDiff_unswapAxisPlan
    injective_unswapAxisPlan unswapAxisPlan_det_pos contDiff_unswapSep contDiff_unswapCeilThree
    unswapSep_lt_unswapCeilThree (contDiff_unswapArch.comp contDiff_unswapLength) (by norm_num)
    ?_ ?_
  · intro t s ht _ hs
    have hx := le_abs_unswapLength_iff.2 ht
    have hs' := abs_le.1 hs
    have h0 := unswapSep_add_unswapCeilThree (q := (unswapLength t, s / 4)) hx
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [unswapArch_of_le_abs hx]
    simp only [unswapAxisPlan]
    rw [h0, zero_div]
  · intro t _ s hs
    simp only [unswapAxisPlan, unswapCeilThree]
    have hy : |s / 4| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    have hP : plateau (-(1 / 2)) (-(3 / 8)) (3 / 8) (1 / 2) (s / 4) = 1 :=
      plateau_of_mem (by norm_num) (by norm_num) (by linarith [(abs_le.1 hy).1])
        (by linarith [(abs_le.1 hy).2])
    have h1 := unswapSep_le_half_unswapArch (x := unswapLength t) hy
    have h0 := unswapArch_nonneg (unswapLength t)
    rw [hP]
    constructor <;> linarith

end Unswap

end Skein.KCF
