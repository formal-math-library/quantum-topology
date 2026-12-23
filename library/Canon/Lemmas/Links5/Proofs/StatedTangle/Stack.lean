/-
The correspondence of stated tangles given by framed curves and by bands respects products.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Skein.BigonWallExchange.ThinGerm
import Canon.Lemmas.Skein.Wall.Spectator
import Canon.Other.Proofs.Skein.Stated.TangleMonoid
import Canon.Skein.TangleMonoid

/-!
# The monoids of stated tangles given by framed curves and by bands

Both kinds of stated tangles are multiplied by putting the first above the second.  The tangles of
framed curves have heights in `(0, 1)`, and affine functions of the height make room; the tangles
of bands have arbitrary heights, which are made positive and negative.  The bijection of the
isotopy classes respects these products.

## Main definitions

* `Links5.tangleClassEquiv`: the isomorphism of the monoids of isotopy classes.
-/

noncomputable section

open Set Function Filter Skein Skein.MarkedBridge
open Canon (curveVelocity)
open Canon.Skein (FramedPoint IsTangleBand TangleClass arcVelocity heightMap thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-! ### Bands along tangles with other heights -/

theorem IsBeside.heightLin {u v w : EuclideanSpace ℝ (Fin 2) × ℝ} (h : IsBeside u v w) {s : ℝ}
    (hs : s ≠ 0) : IsBeside (heightLin s u) (heightLin s v) (heightLin s w) := fun θ hθ => by
  rw [← map_smul, ← map_smul, ← map_add]
  exact linearIndependent_heightLin_pair hs (h θ hθ)

variable {n m n' m' : ℕ} {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {loop' : Fin n' → ℝ → FramedPoint F} {arc' : Fin m' → ℝ → FramedPoint F}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

/-- Bands of two tangles form bands along the union of the tangles. -/
theorem IsAlong.append (h : IsAlong loop arc c a) (h' : IsAlong loop' arc' c' a') :
    IsAlong (Fin.append loop loop') (Fin.append arc arc') (Fin.append c c') (Fin.append a a') := by
  constructor <;> refine Fin.addCases (fun i => ?_) (fun i => ?_)
  all_goals first | rw [Fin.append_left, Fin.append_left] | rw [Fin.append_right, Fin.append_right]
  exacts [h.loop_core i, h'.loop_core i, h.arc_core i, h'.arc_core i, h.loop_side i,
    h'.loop_side i, h.arc_side i, h'.arc_side i]

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Bands along a tangle with other heights. -/
theorem IsAlong.height (h : IsAlong loop arc c a) (hb : IsTangleBand loop arc)
    (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {k : ℝ} (hk : k ≠ 0) (l : ℝ) :
    IsAlong (fun i t => heightMap k l (loop i t)) (fun j t => heightMap k l (arc j t))
      (fun i => Prod.map id (fun z => k * z + l) ∘ c i)
      fun j => Prod.map id (fun z => k * z + l) ∘ a j := by
  have hd : Differentiable ℝ fun z : ℝ => k * z + l := by fun_prop
  have hk' : ∀ z, deriv (fun z : ℝ => k * z + l) z = k := fun z => by simp
  have hw : ∀ {b : ℝ × ℝ → F × ℝ} {t : ℝ}, MDifferentiableAt 𝓘(ℝ) thickeningModel
      (fun s => b (t, s)) 0 → bandWidth (Prod.map id (fun z => k * z + l) ∘ b) t =
        heightLin k (bandWidth b t) := fun {b t} hb =>
    (curveVelocity_heightFun hd hb).trans (by rw [hk']; rfl)
  refine ⟨fun i t => congrArg (Prod.map id _) (h.loop_core i t),
    fun j t ht => congrArg (Prod.map id _) (h.arc_core j t ht), fun i t => ?_, fun j t ht => ?_⟩
  · have e := curveVelocity_heightFun hd (γ := fun u => (loop i u).proj) (t := t)
      (((Bundle.contMDiff_proj _).comp (hb.loops.smooth i)).mdifferentiableAt (n := ∞) (by simp))
    rw [hk'] at e
    have := (h.loop_side i t).heightLin hk
    rw [← e, ← hw (((hg.closed.1 i).comp (f := fun s : ℝ => (t, s))
      (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp))] at this
    exact this
  · have e := arcVelocity_heightFun hd (γ := fun u => (arc j u).proj) ht
      (((Bundle.contMDiff_proj _).comp_contMDiffOn (hb.smooth j)).mdifferentiableOn (n := ∞)
        (by simp) t ht)
    rw [hk'] at e
    have := (h.arc_side j t ht).heightLin hk
    have hs := (hg.contMDiffOn j).comp (f := fun s : ℝ => (t, s))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (s := univ)
      fun s _ => ⟨ht, mem_univ _⟩
    rw [← e, ← hw ((hs.contMDiffAt univ_mem).mdifferentiableAt (by simp))] at this
    exact this

variable [T2Space F]

/-- Every tangle of framed curves is thickened by bands that miss a closed set, if the tangle
does. -/
theorem exists_isAlong_disjoint (α : Canon.Skein.StatedTangle F) {K : Set (F × ℝ)}
    (hK : IsClosed K) (h : Disjoint K α.image) :
    ∃ (c : Fin α.numLoops → ℝ × ℝ → F × ℝ) (a : Fin α.numArcs → ℝ × ℝ → F × ℝ),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a ∧
      KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a ∧ IsAlong α.loop α.arc c a ∧
      Disjoint K (bandSystemSet c a) := by
  obtain ⟨-, c, a, hp, hal, -⟩ := exists_thickens α
  have hg := hp.isTangleGerm_clampArc
  have hal := hal.clampArc
  obtain ⟨ε, hε, hpar⟩ := hg.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨ε', hε', hdis⟩ := hg.isTangleGermFamily_const.exists_pos_forall_disjoint_thinBand hK
    fun _ _ k s hs hm => disjoint_left.1 h hm (by
      rcases k with i | j
      exacts [⟨_, .inl (mem_iUnion.2 ⟨i, s, rfl⟩), (hal.loop_core i s).symm⟩,
        ⟨_, .inr (mem_iUnion.2 ⟨j, s, hs, rfl⟩), (hal.arc_core j s hs).symm⟩])
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hw := lt_min hε hε'
  exact ⟨_, _, hpar 0 h0 _ hw (min_le_left _ _), hg.thinBand hw, hal.thinBand hg hw,
    (hdis 0 h0 _ hw (min_le_right _ _)).symm⟩

/-- Every tangle of framed curves is thickened by bands with heights in `(0, 1)`. -/
theorem exists_isAlong_height (α : Canon.Skein.StatedTangle F) :
    ∃ (c : Fin α.numLoops → ℝ × ℝ → F × ℝ) (a : Fin α.numArcs → ℝ × ℝ → F × ℝ),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a ∧
      KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a ∧ IsAlong α.loop α.arc c a ∧
      ∀ p ∈ bandSystemSet c a, p.2 ∈ Ioo (0 : ℝ) 1 := by
  have h : α.image ⊆ Prod.snd ⁻¹' Ioo (0 : ℝ) 1 := by
    rintro _ ⟨k, hk | hk, rfl⟩ <;> obtain ⟨j, hk⟩ := mem_iUnion.1 hk
    · obtain ⟨t, rfl⟩ := hk
      exact α.isTangleBand.loop_height j t
    · obtain ⟨t, ht, rfl⟩ := hk
      exact α.isTangleBand.arc_height j t ht
  obtain ⟨c, a, hp, hg, hal, hd⟩ := exists_isAlong_disjoint α
    (isOpen_Ioo.preimage continuous_snd).isClosed_compl (disjoint_compl_left_iff_subset.2 h)
  exact ⟨c, a, hp, hg, hal, fun p hp => not_not.1 (disjoint_right.1 hd hp)⟩

/-- The functions on the way from `g` to the affine function `z ↦ k z + l`. -/
def heightPath (g : ℝ → ℝ) (k l u z : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * g z + Real.smoothTransition u * (k * z + l)

omit [T2Space F] in
theorem contDiff_heightPath {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k l : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => heightPath g k l q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub h).mul (hg.comp contDiff_snd)).add (h.mul (by fun_prop))

theorem deriv_heightPath_pos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ z, 0 < deriv g z) {k : ℝ}
    (hk : 0 < k) (l u z : ℝ) : 0 < deriv (heightPath g k l u) z := by
  have h : HasDerivAt (heightPath g k l u)
      ((1 - Real.smoothTransition u) * deriv g z + Real.smoothTransition u * (k * 1)) z :=
    (((hg.differentiable (by simp) z).hasDerivAt).const_mul _).add
      ((((hasDerivAt_id z).const_mul k).add_const l).const_mul _)
  rw [h.deriv, mul_one]
  exact (convex_Ioi (0 : ℝ)) (hg' z) hk (sub_nonneg.2 (Real.smoothTransition.le_one u))
    (Real.smoothTransition.nonneg u) (by ring)

theorem heightPath_lt {u z z' : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hz' : z' ∈ Ioo (0 : ℝ) 1) :
    heightPath Height.down (1 / 2) 0 u z < heightPath Height.up (1 / 2) (1 / 2) u z' := by
  have h' : 1 / 2 * z + 0 < 1 / 2 * z' + 1 / 2 := by linarith [hz.2, hz'.1]
  have h : 0 < (1 - Real.smoothTransition u) * (Height.up z' - Height.down z) +
      Real.smoothTransition u * (1 / 2 * z' + 1 / 2 - (1 / 2 * z + 0)) :=
    (convex_Ioi (0 : ℝ)) (sub_pos.2 ((Height.down_neg z).trans (Height.up_pos z')))
      (sub_pos.2 h') (sub_nonneg.2 (Real.smoothTransition.le_one u))
      (Real.smoothTransition.nonneg u) (by ring)
  unfold heightPath
  linarith

/-- **Thickenings of products.** -/
theorem exists_thickens_stack (α β : Canon.Skein.StatedTangle F) :
    ∃ T T' T'', Thickens α T ∧ Thickens β T' ∧ Thickens (α.stack β) T'' ∧
      (StatedTangle.stack T T').IsotopicB T'' := by
  obtain ⟨c, a, hp, hg, hal, hz⟩ := exists_isAlong_height α
  obtain ⟨c', a', hp', hg', hal', hz'⟩ := exists_isAlong_height β
  obtain ⟨hs, ht⟩ := TangleStack.layers_deformation
    (TangleStack.isSmoothBandDeformation_const hp.1) (fun _ _ => hp)
    (TangleStack.isSmoothBandDeformation_const hp'.1) (fun _ _ => hp')
    (contDiff_heightPath Height.contDiff_up (1 / 2) (1 / 2))
    (deriv_heightPath_pos Height.contDiff_up Height.deriv_up_pos one_half_pos _)
    (contDiff_heightPath Height.contDiff_down (1 / 2) 0)
    (deriv_heightPath_pos Height.contDiff_down Height.deriv_down_pos one_half_pos _)
    fun u _ p hp q hq => (heightPath_lt (hz' q hq) (hz p hp)).ne'
  have e0 : heightPath Height.up (1 / 2) (1 / 2) 0 = Height.up := funext fun z => by
    simp [heightPath]
  have e0' : heightPath Height.down (1 / 2) 0 0 = Height.down := funext fun z => by
    simp [heightPath]
  have e1 : heightPath Height.up (1 / 2) (1 / 2) 1 = fun z => 1 / 2 * z + 1 / 2 :=
    funext fun z => by simp [heightPath]
  have e1' : heightPath Height.down (1 / 2) 0 1 = fun z => 1 / 2 * z + 0 :=
    funext fun z => by simp [heightPath]
  have h1 := ht 1 ⟨zero_le_one, le_rfl⟩
  have hS := (hal.height α.isTangleBand hg one_half_pos.ne' (1 / 2)).append
    (hal'.height β.isTangleBand hg' one_half_pos.ne' 0)
  rw [← e1, ← e1'] at hS
  refine ⟨StatedTangle.ofParam hp fun j b => α.state (j, b),
    StatedTangle.ofParam hp' fun j b => β.state (j, b),
    StatedTangle.ofParam h1 fun j b => (α.stack β).state (j, b), ⟨c, a, hp, hal, rfl⟩,
    ⟨c', a', hp', hal', rfl⟩, ⟨_, _, h1, hS, rfl⟩, _, _, _, _, _, hs, ht, ?_, rfl⟩
  rw [e0, e0']
  refine Prod.ext ?_ (funext fun l => ?_)
  · rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp]
    rfl
  · refine Eq.trans ?_ (TangleStack.bandEnds_append _ _ (fun j b => α.state (j, b))
      (fun j b => β.state (j, b)) l).symm
    rw [TangleStack.bandEnds_comp, TangleStack.bandEnds_comp]
    rfl

/-- The bijection of the isotopy classes respects products. -/
theorem classEquiv_mul (o : Manifold.Orientation (𝓡∂ 2) F)
    (x y : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ) :
    classEquiv o (x * y) = classEquiv o x * classEquiv o y := by
  obtain ⟨α, hα⟩ : ∃ α, TangleClass.mk α = classEquiv o x := Quotient.exists_rep _
  obtain ⟨β, hβ⟩ : ∃ β, TangleClass.mk β = classEquiv o y := Quotient.exists_rep _
  obtain ⟨T, T', T'', h, h', h'', hi⟩ := exists_thickens_stack α β
  obtain rfl := (classEquiv o).injective ((classEquiv_mk o h).trans hα)
  obtain rfl := (classEquiv o).injective ((classEquiv_mk o h').trans hβ)
  rw [← hα, ← hβ]
  exact (congrArg (classEquiv o) (Quot.sound hi)).trans (classEquiv_mk o h'')

/-- **The two kinds of stated tangles have the same isotopy classes and the same products.**  The
class of a tangle of framed curves corresponds to that of its thickenings. -/
def tangleClassEquiv (o : Manifold.Orientation (𝓡∂ 2) F) :
    StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ ≃* TangleClass F :=
  { classEquiv o with map_mul' := classEquiv_mul o }

/-- The class of a tangle of framed curves corresponds to that of its thickenings. -/
theorem tangleClassEquiv_mk (o : Manifold.Orientation (𝓡∂ 2) F) {α : Canon.Skein.StatedTangle F}
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (h : Thickens α T) :
    tangleClassEquiv o (Quot.mk _ T) = TangleClass.mk α :=
  classEquiv_mk o h

end Links5
