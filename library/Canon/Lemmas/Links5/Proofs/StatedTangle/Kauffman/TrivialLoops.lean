/-
Trivial loops of stated tangles given by framed curves and by bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.TrivialLoop
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.MatchedPush
import Canon.Lemmas.Links5.Proofs.StatedTangle.Stack
import Canon.Lemmas.Skein.Wall.ExchangeParam
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations

/-!
# Trivial loops of stated tangles

A trivial loop is put beside a tangle of framed curves as a vertically framed circle in a free
column, and beside a tangle of bands as the flat annulus of a free ball.  The two relations
correspond under the bijection of the isotopy classes.  The annulus of the ball in a column runs
along the circle of the column, and every ball can be moved to one in a column, where it stays
while the heights of the tangle are squeezed and its ends are made transverse.

## Main definitions and results

* `Links5.loopBall`, `Links5.loopBand`: the ball and the annulus in a column.
* `Links5.exists_isTrivialLoopUnion_of_isStatedTrivialLoop`: from framed curves to bands.
* `Links5.exists_isStatedTrivialLoop_of_isTrivialLoopUnion`: from bands to framed curves.
-/

noncomputable section

open Set Function Skein
open Canon (curveVelocity)
open Canon.Skein (FramedPoint IsColumn IsPositivePlaneChart IsStatedTrivialLoop TangleClass
  arcVelocity column columnEnds endTime modelBox planePoint thickeningModel)
open Canon.Skein.DiscCircle (planeCircle)
open Canon.Skein.StatedClosed (abs_squeeze_lt squeeze_eq_self)
open Skein.MarkedBridge (squashMap trivialBall unknotLoop)
open scoped Manifold ContDiff Topology

namespace Links5

/-- A vertical vector is beside every horizontal one. -/
theorem isBeside_vertical {u w : EuclideanSpace ℝ (Fin 2) × ℝ} (h : LinearIndependent ℝ ![u, w])
    (hu : u.2 = 0) (hw : w.2 = 0) {k : ℝ} (hk : k ≠ 0) : IsBeside u (0, k) w := by
  intro θ hθ
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y e
  have e2 : y * ((1 - θ) * k) = 0 := by
    have := congrArg Prod.snd e
    simpa [hu, hw] using this
  rcases eq_or_ne θ 1 with rfl | hθ1
  · exact h x y (by simpa using e)
  · have hy : y = 0 := (mul_eq_zero.1 e2).resolve_right
      (mul_ne_zero (sub_ne_zero.2 hθ1.symm) hk)
    subst hy
    exact ⟨(h x 0 (by simpa using e)).1, rfl⟩

section Germs

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {n k m : ℕ} {c c' : Fin n → ℝ × ℝ → F × ℝ} {a a' : Fin m → ℝ × ℝ → F × ℝ}

/-- Some of the closed bands of a germ of a tangle may be left out. -/
theorem _root_.Skein.KRel.IsTangleGerm.comp_closed {X : Set F}
    (h : KRel.IsTangleGerm (𝓡∂ 2) X c a) {e : Fin k → Fin n} (he : Injective e) :
    KRel.IsTangleGerm (𝓡∂ 2) X (fun i => c (e i)) a :=
  { h with
    closed := ⟨fun _ => h.closed.1 _, fun _ => h.closed.2.1 _, fun _ => h.closed.2.2.1 _,
      fun _ _ s s' hs => (h.closed.2.2.2.1 _ _ s s' hs).imp_left fun h => he h,
      fun _ => h.closed.2.2.2.2 _⟩
    closed_ne_arc := fun _ => h.closed_ne_arc _ }

/-- Some of the closed bands of joined germs may be left out. -/
theorem AreJoined.comp_closed (h : AreJoined c c' a a') {e : Fin k → Fin n} (he : Injective e) :
    AreJoined (fun i => c (e i)) (fun i => c' (e i)) a a' := by
  obtain ⟨C, A, hf, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨fun u i => C u (e i), A, ⟨fun _ => hf.1 _, hf.2.1, fun u hu =>
    (hf.2.2 u hu).comp_closed he⟩, rfl, rfl, rfl, rfl⟩

/-- Squeezed into the heights between `0` and `1`, transverse bands have inner cores. -/
theorem isInner_squashMap (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (ht : ∀ j b, (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0) :
    KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i q => squashMap (c i q))
        (fun j q => squashMap (a j q)) ∧
      IsInner (fun i q => squashMap (c i q)) (fun j q => squashMap (a j q)) ∧
      AreJoined c (fun i q => squashMap (c i q)) a fun j q => squashMap (a j q) := by
  have e : (squashMap : F × ℝ → F × ℝ) = Prod.map id (squeeze 1) :=
    funext fun x => Prod.ext rfl (by simp [squashMap, squeeze])
  have hf := isTangleGermFamily_squeeze hg.isTangleGermFamily_const contDiff_id (mapsTo_id _)
  rw [e]
  exact ⟨hf.isTangleGerm ⟨zero_le_one, le_rfl⟩, ⟨fun i t => squeeze_one_mem _,
    fun j t _ => squeeze_one_mem _, fun j b => by
      rw [arcVelocity_squeeze_fst hg]
      exact ht j b⟩,
    ⟨_, _, hf, funext₂ fun i q => by simp, funext₂ fun j q => by simp, rfl, rfl⟩⟩

end Germs

/-! ### The annulus in a column -/

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The ball in the column over a plane chart, with the heights squeezed into the column. -/
def loopBall (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : F × ℝ :=
  (ψ (planePoint ((1 / 3 : ℝ) • q)), c + r * Canon.Skein.StatedClosed.squeeze (((1 / 3 : ℝ) • q) 2))

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- An oriented ball with its heights squeezed between `0` and `1` is an oriented ball. -/
theorem isOrientedBall_squashMap (o : Manifold.Orientation (𝓡∂ 2) F)
    {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    IsOrientedBall (thickenedOrientation o) fun q => squashMap (φ q) := by
  have hs : (thickenedOrientation o).Preserves (thickenedOrientation o) squashMap :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id o)
      (fun t => Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
        (Real.hasDerivAt_sigmoid t) (MarkedBridge.squashSpeed_pos t) _)
      mdifferentiable_id fun t => (Real.hasDerivAt_sigmoid t).differentiableAt.mdifferentiableAt
  exact ⟨MarkedBridge.contMDiff_squashMap.comp hφ.1, fun q =>
    Manifold.Orientation.PreservesAt.comp (hs (φ q)) (hφ.2.1 q)
      (MarkedBridge.contMDiff_squashMap.mdifferentiableAt (by simp))
      (hφ.1.mdifferentiableAt (by simp)),
    fun x hx y hy e => hφ.2.2 hx hy (MarkedBridge.injective_squashMap e)⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The ball in a column is the squeezed ball of the column chart. -/
theorem squashMap_trivialBall {U : TopologicalSpace.Opens F} (ψ : EuclideanSpace ℝ (Fin 2) → U)
    {c r : ℝ} (hr : 0 < r) (h0 : 0 ≤ c - r) (h1 : c + r ≤ 1) (q : EuclideanSpace ℝ (Fin 3)) :
    squashMap (trivialBall ψ c r q) = loopBall (Subtype.val ∘ ψ) c r q := by
  obtain ⟨a, b⟩ := abs_lt.1 (abs_squeeze_lt (((1 / 3 : ℝ) • q) 2))
  exact Prod.ext rfl (MarkedBridge.sigmoid_log_div ⟨by nlinarith, by nlinarith⟩)

/-- The ball in a column is an oriented ball. -/
theorem isOrientedBall_loopBall (o : Manifold.Orientation (𝓡∂ 2) F)
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : IsPositivePlaneChart o.toOther ψ) {c r : ℝ}
    (hr : 0 < r) (h0 : 0 ≤ c - r) (h1 : c + r ≤ 1) :
    IsOrientedBall (thickenedOrientation o) (loopBall ψ c r) := by
  obtain ⟨ψ', rfl, hψ'⟩ := (hψ.part (U := ⊤) isClosed_univ).resolve_right fun h => h 0 trivial
  have := isOrientedBall_squashMap o (MarkedBridge.isOrientedBall_trivialBall o
    (MarkedBridge.isVerticalChart_columnChart o hψ' hr h0 h1))
  exact (funext (squashMap_trivialBall ψ' hr h0 h1)) ▸ this

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A column of a fifth of the height lies in the ball of a column. -/
theorem column_subset_loopBall (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) :
    column (ψ ∘ planePoint) c (r / 5) '' modelBox ⊆ loopBall ψ c r '' standardBall := by
  rintro _ ⟨p, hp, rfl⟩
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  refine ⟨!₂[3 * p 0, 3 * p 1, 3 / 5 * p 2], fun i => ?_, Prod.ext (congrArg ψ ?_) ?_⟩
  · fin_cases i
    · simpa [abs_mul] using h0.le
    · simpa [abs_mul] using h1.le
    · show |3 / 5 * p 2| ≤ 3
      rw [abs_mul]
      norm_num
      linarith
  · ext i
    fin_cases i <;> simp [planePoint]
  · have h3 : |1 / 5 * p 2| < 1 / 4 := by
      rw [abs_mul]
      norm_num
      linarith
    have e : ((1 / 3 : ℝ) • (!₂[3 * p 0, 3 * p 1, 3 / 5 * p 2] : EuclideanSpace ℝ (Fin 3))) 2 =
        1 / 5 * p 2 := by
      simp
      ring
    show c + r * Canon.Skein.StatedClosed.squeeze _ = c + r / 5 * p 2
    rw [e, squeeze_eq_self h3]
    ring

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The ball of a column of half the size lies in a column. -/
theorem loopBall_subset_column (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) :
    loopBall (fun v => ψ (0 + (1 / 2 : ℝ) • v)) (c + r * 0) (r * (1 / 2)) '' standardBall ⊆
      column (ψ ∘ planePoint) c r '' modelBox := by
  rintro _ ⟨q, hq, rfl⟩
  have hs := abs_squeeze_lt (((1 / 3 : ℝ) • q) 2)
  set z := Canon.Skein.StatedClosed.squeeze (((1 / 3 : ℝ) • q) 2)
  refine ⟨!₂[1 / 6 * q 0, 1 / 6 * q 1, 1 / 2 * z], fun i => ?_, Prod.ext (congrArg ψ ?_) ?_⟩
  · fin_cases i
    · simpa [abs_mul] using (by linarith [hq 0] : 1 / 6 * |q 0| < 1)
    · simpa [abs_mul] using (by linarith [hq 1] : 1 / 6 * |q 1| < 1)
    · simpa [abs_mul] using (by linarith : 1 / 2 * |z| < 1)
  · ext i
    fin_cases i <;> simp [planePoint] <;> ring
  · show c + r * (1 / 2 * z) = c + r * 0 + r * (1 / 2) * z
    ring

/-- The annulus in the ball of a column. -/
def loopBand (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (_ : Fin 1) (p : ℝ × ℝ) : F × ℝ :=
  loopBall ψ c r (tiltedBand 0 p)

variable {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The annulus in a column is horizontal. -/
theorem loopBand_snd (i : Fin 1) (p : ℝ × ℝ) : (loopBand ψ c r i p).2 = c := by
  simp [loopBand, loopBall, tiltedBand, squeeze_eq_self (x := 0)]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The core of the annulus in a column is the circle of the column. -/
theorem loopBand_core (i : Fin 1) (k t : ℝ) :
    loopBand ψ c r i (t, 0) = (unknotLoop ψ c k t).proj := by
  refine Prod.ext (congrArg ψ ?_) (loopBand_snd i _)
  ext j
  fin_cases j <;> simp [planePoint, planeCircle, tiltedBand, Canon.planePoint] <;> ring

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The annulus in a column is the flat annulus of the ball. -/
theorem bandSet_loopBand : bandSet (loopBand ψ c r) = loopBall ψ c r '' standardAnnulus := by
  rw [← bandSet_tiltedBand_zero, ← bandSet_comp]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The annulus in a column is on the side of the vertical framing of the circle. -/
theorem isBeside_loopBand (hg : IsBandFamily thickeningModel (loopBand ψ c r)) (i : Fin 1) {k : ℝ}
    (hk : k ≠ 0) (t : ℝ) :
    IsBeside (curveVelocity thickeningModel (fun u => (unknotLoop ψ c k u).proj) t)
      (unknotLoop ψ c k t).vector (bandWidth (loopBand ψ c r i) t) := by
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (loopBand ψ c r i) := hg.1 i
  have h2 : ∀ v : ℝ × ℝ, ((mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (loopBand ψ c r i) (t, 0) v :
      EuclideanSpace ℝ (Fin 2) × ℝ)).2 = 0 := fun v => by
    have hX : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun q => (loopBand ψ c r i q).1 :=
      contMDiff_fst.comp hb
    rw [show loopBand ψ c r i = fun q => ((loopBand ψ c r i q).1, c) from
      funext fun q => Prod.ext rfl (loopBand_snd i q),
      mfderiv_prodMk (hX.mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
    rfl
  have e := bandWidth_eq (R := univ) (b := loopBand ψ c r i) (t := t) (by simp)
    (hb.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  rw [mfderivWithin_univ] at e
  rw [show (fun u => (unknotLoop ψ c k u).proj) = fun u => loopBand ψ c r i (u, 0) from
    funext fun u => (loopBand_core i k u).symm, e,
    ← OtherBridge.coreVel_eq_curveVelocity (b := loopBand ψ c r) i hb t]
  exact isBeside_vertical (MarkedBridge.linearIndependent_pair_of_injective
    (hg.2.2.1 i t 0 (by simp)) (by simp)) (h2 _) (h2 _) hk

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Bands along a tangle and the annulus in the ball of a column run along the tangle and the
circle of the column. -/
theorem IsAlong.append_loopBand {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} {b : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsAlong loop arc b a) (hg : IsBandFamily thickeningModel (loopBand ψ c r)) {k : ℝ}
    (hk : k ≠ 0) :
    IsAlong (Fin.append loop fun _ => unknotLoop ψ c k) arc (Fin.append b (loopBand ψ c r)) a := by
  refine ⟨Fin.addCases (fun i => ?_) fun i => ?_, h.arc_core,
    Fin.addCases (fun i => ?_) fun i => ?_, h.arc_side⟩
  all_goals first | rw [Fin.append_left, Fin.append_left] | rw [Fin.append_right, Fin.append_right]
  exacts [h.loop_core i, loopBand_core i k, h.loop_side i, isBeside_loopBand hg i hk]

/-- The circle of a column may be added to a tangle which misses the ball of the column. -/
theorem isTangle_withLoop_unknotLoop {o : Canon.ManifoldOrientation (𝓡∂ 2) F}
    (hψ : IsPositivePlaneChart o ψ) (hc : c ∈ Ioo (0 : ℝ) 1) {β : Canon.Skein.StatedTangle F}
    (hβ : Disjoint β.image (loopBall ψ c r '' standardBall)) {k : ℝ} (hk : k ≠ 0) :
    Canon.Skein.IsTangle (β.withLoop (unknotLoop ψ c k)) :=
  β.isTangle_withLoop (MarkedBridge.isFramedLinkBand_unknotLoop hψ.isPlaneChartMap c hk)
    (fun _ => hc) (fun _ => hψ.isPlaneChartMap.isInteriorPoint _)
    fun t ht => hβ.notMem_of_mem_left ht ⟨tiltedBand 0 (t, 0),
      tiltedBand_mem_standardBall 0 (by simp), loopBand_core 0 k t⟩

variable [T2Space F]

/-! ### From framed curves to bands -/

/-- **A trivial loop beside a tangle of framed curves is a trivial loop beside a tangle of
bands.** -/
theorem exists_isTrivialLoopUnion_of_isStatedTrivialLoop (o : Manifold.Orientation (𝓡∂ 2) F)
    {β α : Canon.Skein.StatedTangle F} (h : IsStatedTrivialLoop o.toOther β α) :
    ∃ T T' : StatedSurfaceTangle (𝓡∂ 2) F, StatedTangle.IsTrivialLoopUnion o T T' ∧
      tangleClassEquiv o (Quot.mk _ T) = TangleClass.mk β ∧
      tangleClassEquiv o (Quot.mk _ T') = TangleClass.mk α := by
  obtain ⟨ψ, c, r, hψ, hK, hsupp, hends⟩ := h
  obtain ⟨hr, h0, h1, hd⟩ := id hK
  -- a smaller column
  set ψ₁ : EuclideanSpace ℝ (Fin 2) → F := fun v => ψ (0 + (1 / 2 : ℝ) • v)
  set c₁ := c + r * 0 with hc₁
  set r₁ := r * (1 / 2) with hr₁
  have hψ₁ : IsPositivePlaneChart o.toOther ψ₁ :=
    MarkedBridge.isPositivePlaneChart_subChart hψ 0 one_half_pos
  have hball := isOrientedBall_loopBall o hψ₁ (c := c₁) (r := r₁) (by positivity)
    (by linarith [mul_zero r]) (by linarith [mul_zero r])
  have hmiss : Disjoint β.image (loopBall ψ₁ c₁ r₁ '' standardBall) :=
    hd.mono_right (loopBall_subset_column ψ c r)
  obtain ⟨b, a, hp, -, hal, hdis⟩ := exists_isAlong_disjoint β
    (isCompact_standardBall.image hball.1.continuous).isClosed hmiss.symm
  have hg : IsBandFamily thickeningModel (loopBand ψ₁ c₁ r₁) :=
    SkeinModule.isBandFamily_comp_tiltedBand hball 0
  have hp' := hp.append_closed hg (hdis.symm.mono_right (bandSet_loopBand.trans_subset
    (image_mono standardAnnulus_subset_standardBall)))
  -- the tangle with the loop
  set γ := unknotLoop ψ₁ c₁ r₁
  have hγ := MarkedBridge.range_unknotLoop ψ₁ c₁ r₁
  have hT := isTangle_withLoop_unknotLoop hψ₁ (by constructor <;> linarith [mul_zero r]) hmiss
    (by positivity : r₁ ≠ 0)
  obtain ⟨hs₁, he₁⟩ := β.support_withLoop hT
  refine ⟨StatedTangle.ofParam hp fun j e => β.state (j, e),
    StatedTangle.ofParam hp' fun j e => β.state (j, e), ⟨_, hball, hdis, ?_, rfl⟩,
    tangleClassEquiv_mk o ⟨b, a, hp, hal, rfl⟩, ?_⟩
  · exact (bandSystemSet_append_closed _ _ _).trans (congrArg _ bandSet_loopBand)
  · refine (tangleClassEquiv_mk o (α := Canon.Skein.StatedTangle.ofStrands (β.withLoop γ) hT
      β.state) ⟨Fin.append b (loopBand ψ₁ c₁ r₁), a, hp', hal.append_loopBand hg
        (by positivity : r₁ ≠ 0), rfl⟩).trans (Quotient.sound ?_)
    have := MarkedBridge.isIsotopic_subColumn hψ hK (w := 0) (z := 0) one_half_pos one_half_pos
      (fun i => by simp; norm_num) (by simp) hsupp (hends.trans (by simp [columnEnds]))
      (hs₁.trans (congrArg _ hγ)) he₁
    exact this.symm

/-! ### From bands to framed curves -/

/-- A trivial loop beside a tangle of bands can be moved to the annulus in a column: squeezed
between the heights `0` and `1`, its ball is the ball of a column. -/
theorem exists_column_of_isTrivialLoopUnion (o : Manifold.Orientation (𝓡∂ 2) F)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) F} (h : StatedTangle.IsTrivialLoopUnion o T T') :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (χ : EuclideanSpace ℝ (Fin 3) → F × ℝ)
      (T₁ T₁' : StatedSurfaceTangle (𝓡∂ 2) F), IsPositivePlaneChart o.toOther ψ ∧ 0 < r ∧
      0 ≤ c - r ∧ c + r ≤ 1 ∧ IsOrientedBall (thickenedOrientation o) χ ∧
      (∀ q, squashMap (χ q) = loopBall ψ c r q) ∧ T.IsotopicB T₁ ∧ T'.IsotopicB T₁' ∧
      Disjoint T₁.1.1 (χ '' standardBall) ∧ T₁'.1.1 = T₁.1.1 ∪ χ '' standardAnnulus ∧
      T₁'.1.2 = T₁.1.2 := by
  obtain ⟨φ, hφ, hdis, hset, hends⟩ := h
  obtain ⟨ψ, c, r, Ψ, hψ, hr, h0, h1, hchart, hΨs, hΨb, hΨ0, ⟨C, -, hCi, hfix⟩, hΨ⟩ :=
    MarkedBridge.exists_isotopy_ball_column o ⊤ (subset_univ _)
      (MarkedBridge.isOrientedBall_comp_cubeMap hφ)
  have hΨ' : EqOn (Ψ 1 ∘ φ) (trivialBall ψ c r) standardBall := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := MarkedBridge.exists_mem_smul_cubeMap hq
    rw [comp_apply, hΨ p hp, trivialBall, smul_smul]
    norm_num
  have hD : IsInteriorDiffeotopy thickeningModel Ψ := by
    have hmem : ∀ u x, Ψ u x ≠ x → x ∈ C := fun u x hx => not_not.1 fun h => hx (hfix u x h)
    have hint : ∀ x ∈ C, thickeningModel.IsInteriorPoint x := fun x hx => by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hCi x hx)
        (mem_boundary_thickening.1 hb)
    refine ⟨hΨs, funext hΨ0, fun u _ => (hΨb u).1.1, fun u _ x => ((hΨb u).2 x).1,
      fun u _ x hx => ⟨hint _ (hmem u x hx), hint _ (hmem u _ fun e => hx ((hΨb u).1.1 e))⟩⟩
  obtain ⟨T₁, hT₁, e₁, e₁'⟩ := T.exists_isotopicB_image hD
  obtain ⟨T₂, hT₂, e₂, e₂'⟩ := T'.exists_isotopicB_image hD
  refine ⟨Subtype.val ∘ ψ, c, r, trivialBall ψ c r, T₁, T₂, hψ.pushOpens, hr, h0, h1,
    MarkedBridge.isOrientedBall_trivialBall o hchart, squashMap_trivialBall ψ hr h0 h1, hT₁, hT₂,
    ?_, ?_, ?_⟩
  · rw [← hΨ'.image_eq, image_comp, e₁]
    exact ((disjoint_image_iff (hΨb 1).1.1).2 hdis).symm
  · rw [e₂, hset, image_union, e₁,
      ← (hΨ'.mono standardAnnulus_subset_standardBall).image_eq, image_comp]
  · rw [e₂', hends, e₁']

/-- The bijection of the isotopy classes takes a tangle of bands to its class. -/
theorem tangleClassEquiv_of_isClassOf (o : Manifold.Orientation (𝓡∂ 2) F)
    {T : StatedSurfaceTangle (𝓡∂ 2) F} {x : TangleClass F} (h : IsClassOf T x) :
    tangleClassEquiv o (Quot.mk _ T) = x :=
  (exists_isClassOf T).choose_spec.eq o h

/-- **A trivial loop beside a tangle of bands is a trivial loop beside a tangle of framed
curves.** -/
theorem exists_isStatedTrivialLoop_of_isTrivialLoopUnion (o : Manifold.Orientation (𝓡∂ 2) F)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) F} (h : StatedTangle.IsTrivialLoopUnion o T T') :
    ∃ β α : Canon.Skein.StatedTangle F, IsStatedTrivialLoop o.toOther β α ∧
      tangleClassEquiv o (Quot.mk _ T) = TangleClass.mk β ∧
      tangleClassEquiv o (Quot.mk _ T') = TangleClass.mk α := by
  obtain ⟨ψ, c, r, χ, T₁, T₁', hψ, hr, h0, h1, hχ, hχ', hiso, hiso', hdis, hset, hends⟩ :=
    exists_column_of_isTrivialLoopUnion o h
  obtain ⟨n, m, b, a, σ, hp, hB, hE⟩ := T₁.2
  set g : Fin 1 → ℝ × ℝ → F × ℝ := fun _ q => χ (tiltedBand 0 q) with hg_def
  have hgset : bandSet g = χ '' standardAnnulus := by
    rw [Skein.bandSet_comp χ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  rw [hB] at hdis
  have hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (Fin.append b g) a :=
    hp.append_closed (SkeinModule.isBandFamily_comp_tiltedBand hχ 0)
      (hdis.mono_right (hgset.trans_subset (image_mono standardAnnulus_subset_standardBall)))
  have hK : IsCompact (χ '' standardBall) := isCompact_standardBall.image hχ.1.continuous
  have hKi : ∀ x ∈ χ '' standardBall, (𝓡∂ 2).IsInteriorPoint x.1 := by
    rintro _ ⟨q, -, rfl⟩
    rw [show (χ q).1 = (squashMap (χ q)).1 from rfl, hχ' q]
    exact hψ.isPlaneChartMap.isInteriorPoint _
  obtain ⟨a', hG, hJ, htr, -, -, hin, -⟩ := exists_transverse_of_runsAlong (ι := Unit)
    (fun _ => hp') hK hKi fun _ _ x s hs _ hb => KRel.RunsAlongAt.refl _ _
      (hp'.mem_interior_coreDom hs hb)
  replace hG := hG ()
  replace hJ := hJ ()
  replace htr := htr ()
  replace hin := hin ()
  set a₀ := a' ()
  -- the cores miss the ball
  have hb₀ : ∀ i s, b i (s, 0) ∉ χ '' standardBall := fun i s =>
    hdis.notMem_of_mem_left (.inl ⟨i, s, 0, by simp, rfl⟩)
  have ha₀ : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a₀ j (t, 0) ∉ χ '' standardBall := fun j t ht hm => by
    rcases (hin (coreFrame (a₀ j) t) hm).1 (.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)) with hx | hx
    · obtain ⟨i, s, e⟩ := mem_iUnion.1 hx
      exact hG.closed_ne_arc i s j t ht (congrArg Bundle.TotalSpace.proj e)
    · obtain ⟨j', t', ht', e⟩ := mem_iUnion.1 hx
      have e : a j' (t', 0) = a₀ j (t, 0) := congrArg Bundle.TotalSpace.proj e
      exact hdis.notMem_of_mem_left (.inr (mem_iUnion.2 ⟨j', (t', 0), ⟨ht', by simp⟩, e⟩)) hm
  have hbg : (fun i => Fin.append b g (Fin.castAdd 1 i)) = b := funext (Fin.append_left b g)
  have hG₀ := hG.comp_closed (Fin.castAdd_injective n 1)
  have hJ₀ := hJ.comp_closed (Fin.castAdd_injective n 1)
  rw [hbg] at hG₀ hJ₀
  obtain ⟨hg₁, hi₁, hj₁⟩ := isInner_squashMap hG₀ htr
  obtain ⟨hg₂, hi₂, hj₂⟩ := isInner_squashMap hG htr
  have hgb : (fun i q => squashMap (Fin.append b g i q)) =
      Fin.append (fun i q => squashMap (b i q)) (loopBand ψ c r) :=
    funext (Fin.addCases (fun i => by simp) fun i => funext fun q => by
      simp [hg_def, hχ', loopBand])
  rw [hgb] at hg₂ hi₂ hj₂
  let β : Canon.Skein.StatedTangle F := ⟨coreTangle hg₁ hi₁, fun q => σ q.1 q.2⟩
  have hβ : Disjoint β.image (loopBall ψ c r '' standardBall) := by
    refine disjoint_left.2 ?_
    have key : ∀ y ∉ χ '' standardBall, squashMap y ∉ loopBall ψ c r '' standardBall := by
      rintro y hy ⟨q, hq, e⟩
      exact hy ⟨q, hq, MarkedBridge.injective_squashMap ((hχ' q).trans e)⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx | hx
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      exact key _ (hb₀ i s)
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact key _ (ha₀ j t ht)
  have hcol : IsColumn (ψ ∘ planePoint) modelBox c (r / 5) β.support :=
    ⟨by positivity, by linarith, by linarith, hβ.mono_right (column_subset_loopBall ψ c r)⟩
  set γ := unknotLoop ψ c (r / 5)
  have hr5 : r / 5 ≠ 0 := by positivity
  have hT := isTangle_withLoop_unknotLoop hψ (by constructor <;> linarith) hβ hr5
  obtain ⟨hs, he⟩ := β.support_withLoop hT
  let α : Canon.Skein.StatedTangle F := .ofStrands (β.withLoop γ) hT β.state
  refine ⟨β, α, ⟨ψ, c, r / 5, hψ, hcol, hs.trans (congrArg _ (MarkedBridge.range_unknotLoop ψ c _)),
    he.trans (by simp [columnEnds])⟩, ?_, ?_⟩
  · rw [Quot.sound hiso]
    exact tangleClassEquiv_of_isClassOf o ⟨n, m, b, a, σ, hp, Prod.ext hB hE, _, _, hg₁, hi₁,
      hJ₀.trans hj₁, rfl⟩
  · rw [Quot.sound hiso']
    refine tangleClassEquiv_of_isClassOf o ⟨_, m, Fin.append b g, a, σ, hp', Prod.ext ?_ ?_, _, _,
      hg₂, hi₂, hJ.trans hj₂, Quotient.sound ?_⟩
    · rw [hset, hB, bandSystemSet_append_closed, hgset]
    · rw [hends, hE]
    · have hb := isTangleBand_coreFrame hg₁ hi₁
      have hal := (isAlong_coreFrame hb).append_loopBand (SkeinModule.isBandFamily_comp_tiltedBand
        (isOrientedBall_loopBall o hψ hr h0 h1) 0) hr5
      exact (isIsotopic_of_isBeside α.isTangleBand (isTangleBand_coreFrame hg₂ hi₂) hal.loop_core
        hal.arc_core hal.loop_side hal.arc_side β.state).symm

end Links5
