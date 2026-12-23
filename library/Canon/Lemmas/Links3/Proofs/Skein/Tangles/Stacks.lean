import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ClassEquiv
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Represents
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Ribbons
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.RunningCores
import Canon.Skein.TangleMonoid

/-!
# Stacks of thickenings

Thickening stated tangles along their framings is compatible with stacking.

## Main results

* `Published3.Links.Tangles.Represents.stack`: a stack represents the class of the stack.
* `Published3.Links.Tangles.classMulEquiv`: the monoids of isotopy classes are isomorphic.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **Every tangle has a thickening with heights in the unit interval.** -/
theorem exists_isThickening_height [T2Space F] (α : Canon.Skein.StatedTangle F) :
    ∃ T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ,
      IsThickening α T ∧ ∀ y ∈ T.1.1, y.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨C, hC, hs⟩ := exists_isCompact_support α
  obtain ⟨w, E, hE, hw⟩ := exists_isFlowOut hC
  have hα : ∀ p ∈ α.support, w p.proj.1 = 1 := fun p hp => hw _ (hs p hp)
  have hK : IsClosed (Bundle.TotalSpace.proj '' α.support) :=
    ((isCompact_support α).image (FiberBundle.continuous_proj _ _)).isClosed
  have hQ : IsClosed {y : F × ℝ | y.2 ∉ Ioo (0 : ℝ) 1} :=
    (isOpen_Ioo.isClosed_compl).preimage continuous_snd
  have hQK : {y : F × ℝ | y.2 ∉ Ioo (0 : ℝ) 1} ⊆ (Bundle.TotalSpace.proj '' α.support)ᶜ := by
    rintro y hy ⟨p, hp, rfl⟩
    exact hy (α.height_mem_of_mem_support hp)
  obtain ⟨r, ⟨T, hT, e⟩, hd⟩ := ((hE.eventually_isThickening α hα).and
    (hE.eventually_disjoint_ribbon α hα hK.isOpen_compl hQ hQK)).exists
  refine ⟨T, hT, fun y hy => by_contra fun h => Set.disjoint_left.1 hd ?_ h⟩
  rw [e] at hy
  have hsub : α.support ⊆ {p ∈ α.support | p.proj ∉ (Bundle.TotalSpace.proj '' α.support)ᶜ} :=
    fun p hp => ⟨hp, fun h => h ⟨p, hp, rfl⟩⟩
  exact ribbon_mono E r hsub hy

section Stack

variable {n m n' m' : ℕ} {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
  {loop' : Fin n' → ℝ → FramedPoint F} {arc' : Fin m' → ℝ → FramedPoint F}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} {c' : Fin n' → ℝ × ℝ → F × ℝ}
  {a' : Fin m' → ℝ × ℝ → F × ℝ} {X : Set F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Bands with changed heights run along framed curves with changed heights. -/
theorem IsAlong.heightMap (hc : Skein.IsTangleParam (𝓡∂ 2) X c a) (h : IsAlong loop arc c a)
    (p q : ℝ) :
    IsAlong (fun i t => Canon.Skein.heightMap p q (loop i t))
      (fun j t => Canon.Skein.heightMap p q (arc j t))
      (fun i => Prod.map id (fun x => p * x + q) ∘ c i)
      fun j => Prod.map id (fun x => p * x + q) ∘ a j := by
  refine ⟨fun i t => ?_, fun j t ht => ?_⟩
  · obtain ⟨κ, hκ, e⟩ := h.loop i t
    refine ⟨κ, hκ, ?_⟩
    rw [← e, ← tangentMap_heightChange]
    exact tangentMap_comp_at _ ((contMDiff_heightChange p q).mdifferentiableAt (by simp))
      ((hc.1.1.1 i).mdifferentiableAt (by simp))
  · obtain ⟨κ, hκ, e⟩ := h.arc j t ht
    refine ⟨κ, hκ, ?_⟩
    have hp : ((t, 0) : ℝ × ℝ) ∈ Skein.bandRect := ⟨ht, by norm_num⟩
    rw [← e, ← tangentMap_heightChange, ← tangentMapWithin_univ]
    exact tangentMapWithin_comp_at _
      ((contMDiff_heightChange p q).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      ((hc.1.2.1 j _ hp).mdifferentiableWithinAt (by simp)) (subset_univ _)
      (Skein.uniqueDiffOn_bandRect _ hp).uniqueMDiffWithinAt

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Bands along framed curves, put side by side. -/
theorem IsAlong.append (h : IsAlong loop arc c a) (h' : IsAlong loop' arc' c' a') :
    IsAlong (Fin.append loop loop') (Fin.append arc arc') (Fin.append c c') (Fin.append a a') := by
  constructor <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
    simp only [Fin.append_left, Fin.append_right]
  exacts [h.loop i, h'.loop i, h.arc i, h'.arc i]

/-- A path of changes of heights from `x ↦ x / 2 + q` to `g`. -/
def stackMix (g : ℝ → ℝ) (q u t : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * (1 / 2 * t + q) + Real.smoothTransition u * g t

/-- It is smooth. -/
theorem contDiff_stackMix {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (q : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => stackMix g q p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub h1).mul ((contDiff_const.mul contDiff_snd).add contDiff_const)).add
    (h1.mul (hg.comp contDiff_snd))

/-- It increases with positive speed. -/
theorem deriv_stackMix_pos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (q u t : ℝ) : 0 < deriv (stackMix g q u) t := by
  have h : HasDerivAt (stackMix g q u) ((1 - Real.smoothTransition u) * (1 / 2 * 1) +
      Real.smoothTransition u * deriv g t) t :=
    ((((hasDerivAt_id t).const_mul _).add_const q).const_mul _).add
      (((hg.differentiable (by simp)) t).hasDerivAt.const_mul _)
  rw [h.deriv]
  rcases (Real.smoothTransition.nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]
    norm_num
  · nlinarith [mul_pos h0 (hd t), Real.smoothTransition.le_one u]

/-- It begins with an affine change of heights. -/
theorem stackMix_zero (g : ℝ → ℝ) (q : ℝ) : stackMix g q 0 = fun t => 1 / 2 * t + q := by
  funext t
  simp [stackMix]

/-- It ends with the given change of heights. -/
theorem stackMix_one (g : ℝ → ℝ) (q : ℝ) : stackMix g q 1 = g := by
  funext t
  simp [stackMix]

/-- The two layers of a stack stay apart. -/
theorem stackMix_ne {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    stackMix Skein.Height.up (1 / 2) u x ≠ stackMix Skein.Height.down 0 u y := by
  have h1 := Skein.Height.up_pos x
  have h2 := Skein.Height.down_neg y
  have t0 := Real.smoothTransition.nonneg u
  have t1 := Real.smoothTransition.le_one u
  refine ne_of_gt ?_
  unfold stackMix
  rcases t1.eq_or_lt with h | h
  · rw [h]
    linarith
  · nlinarith [mul_nonneg t0 h1.le, mul_nonneg t0 (neg_nonneg.2 h2.le),
      mul_pos (sub_pos.2 h) (show 0 < x / 2 + 1 / 2 - y / 2 by linarith [hx.1, hy.2])]

end Stack

variable [T2Space F]

/-- **A stack of tangles represents the class of the stack.** -/
theorem Represents.stack {α β : Canon.Skein.StatedTangle F}
    {T T' : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ} (h : Represents α T)
    (h' : Represents β T') : Represents (α.stack β) (T.stack T') := by
  obtain ⟨U, hU, hUh⟩ := exists_isThickening_height α
  obtain ⟨U', hU', hUh'⟩ := exists_isThickening_height β
  have e : bandClass (T.stack T') = bandClass (U.stack U') := by
    show bandClass T * bandClass T' = bandClass U * bandClass U'
    rw [h.bandClass_eq hU.represents, h'.bandClass_eq hU'.represents]
  suffices H : Represents (α.stack β) (U.stack U') from H.congr e.symm
  obtain ⟨c, a, hc, hs, hal⟩ := hU
  obtain ⟨c', a', hc', hs', hal'⟩ := hU'
  obtain ⟨hdef, hpar⟩ := Skein.TangleStack.layers_deformation
    (Skein.TangleStack.isSmoothBandDeformation_const hc.1) (fun _ _ => hc)
    (Skein.TangleStack.isSmoothBandDeformation_const hc'.1) (fun _ _ => hc')
    (contDiff_stackMix Skein.Height.contDiff_up (1 / 2))
    (deriv_stackMix_pos Skein.Height.contDiff_up Skein.Height.deriv_up_pos (1 / 2))
    (contDiff_stackMix Skein.Height.contDiff_down 0)
    (deriv_stackMix_pos Skein.Height.contDiff_down Skein.Height.deriv_down_pos 0) (by
      intro u _ x hx y hy
      exact stackMix_ne (hUh x (hs ▸ hx)) (hUh' y (hs' ▸ hy)) u)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h0 := hpar 0 i0
  simp only [stackMix_zero] at h0
  refine ⟨Skein.StatedTangle.ofParam h0 fun j b => (α.stack β).state (j, b), ⟨_, _, h0, rfl,
    (hal.heightMap hc _ _).append (hal'.heightMap hc' _ _)⟩, Quot.sound ⟨_, _, _, _,
    fun j b => (α.stack β).state (j, b), hdef, hpar, ?_, ?_⟩⟩
  · simp only [stackMix_zero]
    rfl
  · simp only [stackMix_one]
    refine Prod.ext ?_ (funext fun l => ?_)
    · refine Eq.trans ?_ (Skein.TangleStack.bandSystemSet_append _ _ _ _).symm
      rw [Skein.TangleStack.bandSystemSet_comp, Skein.TangleStack.bandSystemSet_comp]
      show Prod.map id _ '' U.1.1 ∪ Prod.map id _ '' U'.1.1 = _
      rw [hs, hs']
    · refine Eq.trans ?_ (Skein.TangleStack.bandEnds_append _ _ (fun j b => α.state (j, b))
        (fun j b => β.state (j, b)) l).symm
      rw [Skein.TangleStack.bandEnds_comp, Skein.TangleStack.bandEnds_comp]
      show Prod.map id _ '' U.1.2 l ∪ Prod.map id _ '' U'.1.2 l = _
      rw [hs, hs']

/-- The class of a tangle corresponds to the class which the tangle represents. -/
theorem classEquiv_of_represents (o : ManifoldOrientation (𝓡∂ 2) F)
    {α : Canon.Skein.StatedTangle F} {T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}
    (h : Represents α T) : classEquiv o (TangleClass.mk α) = bandClass T :=
  let ⟨_, hT, e⟩ := h
  (classEquiv_mk o hT).trans e

/-- **Thickening is an isomorphism of the monoids of isotopy classes** of stated tangles, over an
oriented surface. -/
def classMulEquiv (o : ManifoldOrientation (𝓡∂ 2) F) :
    TangleClass F ≃* Skein.StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ where
  toEquiv := classEquiv o
  map_mul' := by
    rintro ⟨α⟩ ⟨β⟩
    obtain ⟨T, hT⟩ := exists_isThickening α
    obtain ⟨T', hT'⟩ := exists_isThickening β
    show classEquiv o (TangleClass.mk α * TangleClass.mk β) =
      classEquiv o (TangleClass.mk α) * classEquiv o (TangleClass.mk β)
    rw [TangleClass.mk_mul_mk, classEquiv_of_represents o hT.represents,
      classEquiv_of_represents o hT'.represents,
      classEquiv_of_represents o (hT.represents.stack hT'.represents)]
    rfl

/-- The isomorphism takes the class of a tangle to the class which it represents. -/
theorem classMulEquiv_mk (o : ManifoldOrientation (𝓡∂ 2) F)
    {α : Canon.Skein.StatedTangle F} {T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}
    (h : Represents α T) : classMulEquiv o (TangleClass.mk α) = bandClass T :=
  classEquiv_of_represents o h

end Published3.Links.Tangles
