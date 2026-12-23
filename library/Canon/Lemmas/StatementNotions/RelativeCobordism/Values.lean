/-
The cobordisms presented by one arc.
-/
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCube
import Canon.Lemmas.FiniteTypeFoundations.Examples.LagrangianCups
import Canon.Lemmas.FiniteTypeFoundations.Examples.TunnelCube
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BottomArcValue
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugUnique
import Canon.Lemmas.StatementNotions.RelativeCobordism.EmptyDiagram
import Canon.Lemmas.Tangle.FramedFlip
import Canon.Lemmas.Tangle.Ribbon.SlabClass

/-!
# The simplest presented cobordisms

One arc, a maximum or a minimum, presents the cube with one tunnel, whose square and tunnel side form
the surface of genus one: the half circles over the bottom face and under the top face are members of
the classes that these diagrams draw.

## Main results

* `StatementNotions.exists_homeomorph_tunnelCube_bottom`: digging along the lower half circle.
* `StatementNotions.PresentsCobordism.exists_homeomorph_of_cup`: the value of a minimum.
-/

open Autonomous.WordCat CategoryTheory FiniteTypeFoundations Kirby Metric Set TangleB Topology
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions

/-! ### The half circles -/

open LMOExamples in
/-- The half circle over the bottom face has the diagram with one maximum. -/
theorem isMorseWord_halfArc : halfArc.toTangleB.IsMorseWord [⟨[], .cap false, []⟩] := by
  obtain ⟨zs, ws, h1, h2, h3, h4, h5⟩ := window_top
  refine ⟨zs, ws, h1, fun z hz => ⟨by linarith [(h2 z hz).1], ?_⟩, h3, h4, fun z hz hn => ?_⟩
  · change z < 2
    linarith [(h2 z hz).2]
  · by_cases h : 1 / 8 ≤ z ∧ z ≤ 1
    · exact h5 z h hn
    · refine ⟨regular_arc (fun e => h ?_) hz.1, fun m hm => absurd hm List.not_mem_nil⟩
      rw [e]; norm_num

open LMOExamples in
/-- A maximum is isotopic to the half circle over the bottom face. -/
theorem freeEndIsotopic_cap_halfArc : (FramedTangleB.cap false).FreeEndIsotopic halfArc :=
  FramedTangleB.freeEndIsotopic_of_isMorseWord_of_length_le_one
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
    ⟨fun _ t _ => by show halfCircleFrame 0 t = _; simp [halfCircleFrame], fun j => j.elim0⟩
    (w := [⟨[], .cap false, []⟩]) (by simp) (isMorseWord_cap false) isMorseWord_halfArc (by simp)

open LMOExamples in
/-- The half circle over the bottom face is a member of the class of a maximum. -/
theorem isMember_halfArc :
    FT.IsMember (FramedHom.cap false : FT.of [true, false] ⟶ FT.of []) halfArc :=
  FramedHom.IsClassOf.of_freeEndIsotopic (FramedHom.isClassOf_mk _ _) freeEndIsotopic_cap_halfArc

/-- The half turn of three-space that exchanges the top and the bottom of the cube. -/
def halfTurn : Space →ₗ[ℝ] Space where
  toFun q := !₂[-q 0, q 1, -q 2]
  map_add' p q := PiLp.ext fun k => by fin_cases k <;> simp <;> ring
  map_smul' c q := PiLp.ext fun k => by fin_cases k <;> simp

/-- The half circle under the top face. -/
def topArcTangle : FramedTangleB 1 0 :=
  (twistedArcTangle 0).flip true true

/-- The half circle under the top face is a member of the class of a minimum. -/
theorem isMember_topArcTangle :
    FT.IsMember (FramedHom.cup true : FT.of [] ⟶ FT.of [true, false]) topArcTangle := by
  have h : (FramedTangleB.cup true).FreeEndIsotopic topArcTangle := by
    have h := freeEndIsotopic_cap_halfArc.flip true true
    rwa [show (FramedTangleB.cap false).flip true true = FramedTangleB.cup true from ?_] at h
    refine FramedTangleB.ext_of (flip_true_cap true false) (fun _ _ => ?_) fun j => j.elim0
    change flipVec true true (0, -1, 0) = _
    exact flipVec_blackboard true true
  exact FramedHom.IsClassOf.of_freeEndIsotopic (FramedHom.isClassOf_mk _ _) h

/-- The tube around the half circle under the top face. -/
def topArcTube (p : ℝ × ℂ) : Space :=
  halfTurn (arcTube 0 p)

theorem contDiff_topArcTube : ContDiff ℝ ∞ topArcTube :=
  halfTurn.toContinuousLinearMap.contDiff.comp (contDiff_arcTube 0)

theorem fderiv_topArcTube (t : ℝ) :
    fderiv ℝ topArcTube (t, 0) (0, 1) = (1 / 12 : ℝ) • !₂[(0 : ℝ), -1, 0] := by
  have h := (halfTurn.toContinuousLinearMap.hasFDerivAt.comp (t, (0 : ℂ))
    ((contDiff_arcTube 0).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt).fderiv
  change fderiv ℝ topArcTube (t, 0) = _ at h
  rw [h]
  change halfTurn (fderiv ℝ (arcTube 0) (t, 0) (0, 1)) = _
  rw [fderiv_arcTube, map_smul]
  refine congrArg _ (PiLp.ext fun k => ?_)
  fin_cases k <;> simp [halfTurn, halfCircleFrame]

theorem topArcTube_eq (p : TubeDomain) :
    topArcTube ((p.1 : ℝ), (p.2 : ℂ)) = (cubeTurn (bottomArc p) : Space) := by
  have h := arcTube_eq 0 p.1 p.2
  rw [show twistDisc 0 (p.1, p.2) = p from
    Prod.ext rfl (Subtype.ext (by simp [twistDisc]))] at h
  rw [topArcTube, h]
  rfl

/-- Without surgery the half circle under the top face gives the unknotted top tangle. -/
theorem isSurgeryOn_topArcTangle :
    IsSurgeryOn (g := 1) (f := 0) topArcTangle unknottedTopTangle := by
  have ha : ∀ a : ArcIndex 1 0, a = .inl 0
    | .inl a => congrArg _ (Subsingleton.elim _ _)
    | .inr a => a.elim0
  refine ⟨fun _ => topArcTube, fun j => j.elim0, ⟨fun a => ⟨contDiff_topArcTube, fun t _ =>
      ⟨?_, 1 / 12, 0, by norm_num, ?_⟩⟩, fun j => j.elim0, fun a w hw => ⟨?_, ?_⟩,
      fun a t ht w hw => ?_, fun j => j.elim0, ?_, fun p => p.1.elim0, fun a j => j.elim0⟩,
    ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩, fun j => j.elim0,
    fun q q' e => Subtype.ext (congrArg (fun x : ↥standardCube => (x : Space)) e),
    fun p => p.1.elim0, ?_, fun q j => j.elim0, fun q q' e => Subtype.ext e,
    fun q a p e => Subtype.ext (e.trans (topArcTube_eq p)), fun q j => j.elim0⟩
  · change halfTurn (arcTube 0 (t, 0)) = _
    rw [arcTube_core]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [halfTurn, boxToCube, topArcTangle, FramedTangleB.flip, TangleB.flip,
      flipPoint, flipCoord, twistedArcTangle, halfCircleCurve] <;> ring
  · rw [fderiv_topArcTube, zero_smul, add_zero]
    refine congrArg _ (PiLp.ext fun k => ?_)
    fin_cases k <;> simp [boxToCubeLinear, topArcTangle, FramedTangleB.flip, flipVec,
      negParam, twistedArcTangle, halfCircleFrame]
  · obtain rfl := ha a
    have h := topArcTube_eq (0, ⟨w, mem_closedBall_zero_iff.2 hw⟩)
    rw [bottomArc_zero, cubeTurn_endPoint] at h
    exact h
  · obtain rfl := ha a
    have h := topArcTube_eq (1, ⟨w, mem_closedBall_zero_iff.2 hw⟩)
    rw [bottomArc_one, cubeTurn_endPoint] at h
    exact h
  · obtain ⟨h0, h1, h2⟩ := arcTube_interior 0 ht hw
    refine ⟨?_, h1, ?_⟩
    · change |-_| < 1
      rwa [abs_neg]
    · change |-_| < 1
      rwa [abs_neg]
  · rintro ⟨a, p⟩ hp ⟨a', p'⟩ hp' e
    refine Prod.ext ((ha a).trans (ha a').symm) (arcTube_injOn 0 hp hp' ?_)
    have h : ∀ q, halfTurn (halfTurn q) = q := fun q => PiLp.ext fun k => by
      fin_cases k <;> simp [halfTurn]
    exact (h _).symm.trans ((congrArg halfTurn e).trans (h _))
  · exact eq_univ_of_forall fun (x : ↥standardCube) => Or.inl ⟨⟨(x : Space), x.2, by simp⟩, rfl⟩

/-! ### The cube with one tunnel -/

/-- The points of the open tube around the half circle over the bottom face are those near the core
of the handle. -/
theorem exists_bottomArc_eq_iff (q : ↥standardCube) :
    (∃ p : ArcParam, ‖(p.2 : ℂ)‖ < 1 ∧ bottomArc p = q) ↔
      coreDistSq 1 0 (q + vertical) < (1 / 12) ^ 2 := by
  rw [coreDistSq_one]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨-, hR, -, -⟩ := bottomArcPoint_bounds p
    have e : (((bottomArc p : Space) + vertical : Space) 0) ^ 2 +
        (((bottomArc p : Space) + vertical : Space) 2) ^ 2 = (1 / 4 + (p.2 : ℂ).im / 12) ^ 2 := by
      simp only [bottomArc, bottomArcPoint, vertical, ContinuousMap.coe_mk, PiLp.add_apply]
      simp
      linear_combination (1 / 4 + (p.2 : ℂ).im / 12) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * p.1)
    rw [e, Real.sqrt_sq (by linarith)]
    have hw : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 < 1 := by
      have := Complex.sq_norm (p.2 : ℂ)
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg (p.2 : ℂ)]
    simp [bottomArc, bottomArcPoint, vertical]
    nlinarith
  · intro h
    set x := ((q : Space) + vertical : Space) 0
    set z := ((q : Space) + vertical : Space) 2 with hz
    set r := √(x ^ 2 + z ^ 2)
    have hz0 : 0 ≤ z := by
      have := (abs_le.1 q.2.2.2).1
      simp only [hz, PiLp.add_apply, vertical]
      simp
      linarith
    have hy : ((q : Space) + vertical : Space) 1 = (q : Space) 1 := by simp [vertical]
    rw [hy] at h
    have hr : 0 < r := by
      by_contra hr
      have : r = 0 := le_antisymm (not_lt.1 hr) (Real.sqrt_nonneg _)
      rw [this] at h
      nlinarith [sq_nonneg ((q : Space) 1)]
    have hr2 : r ^ 2 = x ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
    have hxr : -1 ≤ x / r ∧ x / r ≤ 1 := abs_le.1 (by
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z]) hr.le)
    let t : I := ⟨Real.arccos (x / r) / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
    have ht : Real.pi * t = Real.arccos (x / r) := mul_div_cancel₀ _ Real.pi_ne_zero
    have hcos : Real.cos (Real.pi * t) = x / r := by rw [ht, Real.cos_arccos hxr.1 hxr.2]
    have hsin : Real.sin (Real.pi * t) = z / r := by
      rw [ht, Real.sin_arccos, show 1 - (x / r) ^ 2 = (z / r) ^ 2 by field_simp; linarith,
        Real.sqrt_sq (div_nonneg hz0 hr.le)]
    let w : ℂ := ⟨-(12 * (q : Space) 1), 12 * (r - 1 / 4)⟩
    have hw : ‖w‖ < 1 := by
      rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      simp only [w]
      nlinarith
    refine ⟨(t, ⟨w, mem_closedBall_zero_iff.2 (hw.le.trans one_le_two)⟩), hw,
      Subtype.ext (PiLp.ext fun k => ?_)⟩
    have hR : 1 / 4 + w.im / 12 = r := by simp only [w]; ring
    fin_cases k
    · change (1 / 4 + w.im / 12) * Real.cos (Real.pi * t) = (q : Space) 0
      rw [hR, hcos, mul_div_cancel₀ _ hr.ne']
      simp [x, vertical]
    · change -(w.re / 12) = (q : Space) 1
      simp only [w]
      ring
    · change -1 + (1 / 4 + w.im / 12) * Real.sin (Real.pi * t) = (q : Space) 2
      rw [hR, hsin, mul_div_cancel₀ _ hr.ne', hz]
      simp [vertical]

/-- A point of the cube lies outside the tube around the half circle over the bottom face just when
it lies in the cube with one tunnel. -/
theorem mem_exterior_bottom_iff (q : ↥standardCube) :
    q ∈ (twistedBottomTangle 0).exterior ↔ (q : Space) + vertical ∈ tunnelCube 1 := by
  have hd : ∀ p, twistDisc 0 p = p := fun p => Prod.ext rfl (Subtype.ext (by simp [twistDisc]))
  have h : q ∉ (twistedBottomTangle 0).exterior ↔
      ∃ p : ArcParam, ‖(p.2 : ℂ)‖ < 1 ∧ bottomArc p = q := by
    refine notMem_compl_iff.trans (mem_iUnion.trans ⟨?_, ?_⟩)
    · rintro ⟨_, p, hp, e⟩
      exact ⟨p, hp, (congrArg bottomArc (hd p)).symm.trans e⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨theArc, p, hp, (congrArg bottomArc (hd p)).trans e⟩
  rw [← not_iff_not, h, exists_bottomArc_eq_iff]
  have h2 := abs_le.1 q.2.2.2
  have e : ((q : Space) + vertical : Space) 2 ∈ Icc (0 : ℝ) 2 := by
    simp only [PiLp.add_apply, vertical]
    constructor <;> simp <;> linarith
  have h0 : |((q : Space) + vertical : Space) 0| ≤ 1 := by simpa [vertical] using q.2.1
  have h1 : |((q : Space) + vertical : Space) 1| ≤ 1 := by simpa [vertical] using q.2.2.1
  constructor
  · exact fun h ht => absurd (ht.2.2.2 0) (not_le.2 h)
  · exact fun h => not_le.1 fun h' => h ⟨h0, h1, e, fun i => by rwa [Subsingleton.elim i 0]⟩

/-- What is dug from the half circle over the bottom face is the cube with one tunnel, the surface
of genus one lying at its bottom. -/
theorem exists_homeomorph_tunnelCube_bottom {M : Cobordism 0 1}
    (h : IsDugFrom M (twistedBottomTangle 0)) :
    ∃ e : M.carrier ≃ₜ tunnelCube 1, ∀ q, (e (M.bottom q) : Space) = q := by
  obtain ⟨j, hj, hr, -, hflat, -, htube, -⟩ := h
  let u : M.carrier → Space := fun x => (show ↥standardCube from j x) + vertical
  have hu : IsEmbedding u :=
    (Homeomorph.addRight vertical).isEmbedding.comp (IsEmbedding.subtypeVal.comp hj)
  have hur : range u = tunnelCube 1 := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact (mem_exterior_bottom_iff _).1 (hr.le (mem_range_self x))
    · intro hp
      have hq : p - vertical ∈ standardCube := by
        obtain ⟨h0, h1, h2, -⟩ := hp
        refine ⟨by simpa [vertical] using h0, by simpa [vertical] using h1, abs_le.2 ?_⟩
        simp only [PiLp.sub_apply, vertical]
        constructor <;> simp <;> linarith [h2.1, h2.2]
      obtain ⟨x, hx⟩ := hr.ge ((mem_exterior_bottom_iff ⟨_, hq⟩).2 (by simpa using hp))
      refine ⟨x, ?_⟩
      change ((show ↥standardCube from j x) : Space) + vertical = p
      rw [hx]
      exact sub_add_cancel _ _
  refine ⟨hu.toHomeomorph.trans (Homeomorph.setCongr hur), fun q => ?_⟩
  change u (M.bottom q) = q
  rcases (range_handleTube_union_flatPart 1).ge (mem_univ q) with ⟨⟨i, x, ζ⟩, rfl⟩ | hq
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    change ((show ↥standardCube from j (M.bottom _)) : Space) + vertical = _
    rw [htube i x θ _ (by rw [handleTube_exp, coe_tubeStrip i x.2]), handleTube_exp,
      coe_tubeStrip i x.2]
    change bottomArcPoint (twistDisc 0 (x, ⟨Circle.exp θ, _⟩)) + vertical = _
    rw [Subsingleton.elim i 0]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [bottomArcPoint, twistDisc, vertical, handleTubePoint, handlePoint,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  · have hq' := square_mem q.2.1 q.2.2.1 hq
    change ((show ↥standardCube from j (M.bottom q)) : Space) + vertical = _
    rw [hflat q ⟨q, hq'⟩ rfl]
    exact sub_add_cancel _ _

/-- The cube with its top face moved to the square, upside down. -/
def upsideDown : Space ≃ₜ Space where
  toFun q := !₂[q 0, q 1, 1 - q 2]
  invFun q := !₂[q 0, q 1, 1 - q 2]
  left_inv q := PiLp.ext fun k => by fin_cases k <;> simp
  right_inv q := PiLp.ext fun k => by fin_cases k <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The cube with one tunnel is symmetric. -/
theorem mem_tunnelCube_neg {p q : Space} (h0 : p 0 = -q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) :
    p ∈ tunnelCube 1 ↔ q ∈ tunnelCube 1 := by
  simp only [tunnelCube, mem_ofPred_eq, coreDistSq_one, h0, h1, h2, abs_neg, neg_sq]

/-- A point of the cube lies outside the tube around the half circle under the top face just when,
upside down, it lies in the cube with one tunnel. -/
theorem mem_exterior_top_iff (q : ↥standardCube) :
    q ∈ unknottedTopTangle.exterior ↔ upsideDown q ∈ tunnelCube 1 := by
  have hd : ∀ p, twistDisc 0 p = p := fun p => Prod.ext rfl (Subtype.ext (by simp [twistDisc]))
  have h : q ∈ unknottedTopTangle.exterior ↔ cubeTurn q ∈ (twistedBottomTangle 0).exterior := by
    refine not_congr (mem_iUnion.trans (Iff.trans ⟨?_, ?_⟩ mem_iUnion.symm))
    · rintro ⟨_, p, hp, e⟩
      exact ⟨theArc, p, hp, (congrArg bottomArc (hd p)).trans
        ((cubeTurn_cubeTurn _).symm.trans (congrArg cubeTurn e))⟩
    · rintro ⟨_, p, hp, e⟩
      exact ⟨.inl 0, p, hp, (congrArg cubeTurn ((congrArg bottomArc (hd p)).symm.trans e)).trans
        (cubeTurn_cubeTurn q)⟩
  rw [h, mem_exterior_bottom_iff]
  refine mem_tunnelCube_neg ?_ ?_ ?_
  · simp [cubeTurn, upsideDown, vertical]
  · simp [cubeTurn, upsideDown, vertical]
  · simp [cubeTurn, upsideDown, vertical]
    ring

/-- What is dug from the half circle under the top face is the cube with one tunnel, the surface of
genus one on top of it being the bottom of the cube upside down. -/
theorem exists_homeomorph_tunnelCube_top {M : Cobordism 1 0}
    (h : IsDugFrom M unknottedTopTangle) :
    ∃ e : M.carrier ≃ₜ tunnelCube 1, ∀ q, (e (M.top q) : Space) = q := by
  obtain ⟨j, hj, hr, -, -, hflat, -, htube⟩ := h
  let u : M.carrier → Space := fun x => upsideDown (show ↥standardCube from j x)
  have hu : IsEmbedding u := upsideDown.isEmbedding.comp (IsEmbedding.subtypeVal.comp hj)
  have hur : range u = tunnelCube 1 := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact (mem_exterior_top_iff _).1 (hr.le (mem_range_self x))
    · intro hp
      have hq : upsideDown.symm p ∈ standardCube := by
        obtain ⟨h0, h1, h2, -⟩ := hp
        refine ⟨h0, h1, abs_le.2 ?_⟩
        change -1 ≤ 1 - p 2 ∧ 1 - p 2 ≤ 1
        constructor <;> linarith [h2.1, h2.2]
      obtain ⟨x, hx⟩ := hr.ge ((mem_exterior_top_iff ⟨_, hq⟩).2 (by simpa using hp))
      refine ⟨x, ?_⟩
      change upsideDown (show ↥standardCube from j x) = p
      rw [hx]
      exact upsideDown.apply_symm_apply p
  refine ⟨hu.toHomeomorph.trans (Homeomorph.setCongr hur), fun q => ?_⟩
  change u (M.top q) = q
  rcases (range_handleTube_union_flatPart 1).ge (mem_univ q) with ⟨⟨i, x, ζ⟩, rfl⟩ | hq
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    change upsideDown (show ↥standardCube from j (M.top _)) = _
    rw [htube i x θ _ (by rw [handleTube_exp, coe_tubeStrip i x.2]), handleTube_exp,
      coe_tubeStrip i x.2]
    change upsideDown (cubeTurn (bottomArc (σ x, ⟨Circle.exp θ, _⟩))) = _
    rw [Subsingleton.elim i 0]
    have h1 : Real.cos (Real.pi * (σ x : I)) = -Real.cos (Real.pi * x) := by
      rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Real.cos_pi_sub]
    have h2 : Real.sin (Real.pi * (σ x : I)) = Real.sin (Real.pi * x) := by
      rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Real.sin_pi_sub]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [upsideDown, cubeTurn, bottomArc, bottomArcPoint, handleTubePoint,
      handlePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h1, h2,
      -unitInterval.coe_symm_eq]
    ring
  · have hq' := square_mem q.2.1 q.2.2.1 hq
    change upsideDown (show ↥standardCube from j (M.top q)) = _
    rw [hflat q ⟨q, hq'⟩ rfl]
    change upsideDown ((q : Space) + vertical) = q
    have hz : (q : Space) 2 = 0 := hq
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [upsideDown, vertical, hz]

/-- **A minimum presents the cube with one tunnel**, under the surface of genus one. -/
theorem PresentsCobordism.exists_homeomorph_of_cup {M : Cobordism 1 0}
    (h : PresentsCobordism (s := 0) (t := 1) KirbyDiagram.cup (CobordismClass.mk M)) :
    ∃ e : M.carrier ≃ₜ tunnelCube 1, ∀ q, (e (M.top q) : Space) = q := by
  obtain ⟨N, hN⟩ := exists_digging unknottedTopTangle
  obtain ⟨E, hE, -⟩ := Cobordism.equivalent_of_mk_eq (h.unique (presentsCobordism_iff.2
    ⟨_, _, _, .cup true, 0, _, _, N, isMember_topArcTangle, isSurgeryOn_topArcTangle, hN, rfl⟩))
  obtain ⟨e, he⟩ := exists_homeomorph_tunnelCube_top hN
  exact ⟨E.trans e, fun q => (congrArg (fun x => (e x : Space)) (hE _)).trans (he q)⟩

end StatementNotions

end
