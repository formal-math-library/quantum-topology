/-
Isotopies of tangles of framed curves from families, and changes of the framing.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Germ
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Slab

/-!
# Isotopies of stated tangles of framed curves

A smooth family of tangles of framed curves, given for the times in `[0, 1]`, is an isotopy.  Two
tangles with the same curves are isotopic when the framing of the one can be moved straight to that
of the other without becoming tangent.

## Main results

* `Links5.isIsotopic_of_family`: the ends of a family are isotopic.
* `Links5.exists_family_of_isBeside`, `Links5.isIsotopic_of_isBeside`: changes of the framing.
-/

noncomputable section

open Set Function Skein
open Canon (curveVelocity lineBetween)
open Canon.Skein (FramedPoint IsTangle IsTangleBand IsUpright arcVelocity endTime thickeningModel
  times)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {loop loop' : Fin n → ℝ → FramedPoint F}
  {arc arc' : Fin m → ℝ → FramedPoint F}

/-- The ends of a smooth family of tangles of framed curves are isotopic. -/
theorem isIsotopic_of_family {Φ : Fin n → ℝ × ℝ → FramedPoint F}
    {Ψ : Fin m → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (univ ×ˢ Icc 0 1))
    (hb : ∀ v ∈ Icc (0 : ℝ) 1, IsTangleBand (fun i t => Φ i (v, t)) fun j t => Ψ j (v, t))
    (h : IsTangleBand loop arc) (h' : IsTangleBand loop' arc') (h0 : ∀ i t, Φ i (0, t) = loop i t)
    (h0' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Ψ j (0, t) = arc j t) (h1 : ∀ i t, Φ i (1, t) = loop' i t)
    (h1' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Ψ j (1, t) = arc' j t) (σ : Fin m × Bool → ℤˣ) :
    Canon.Skein.StatedTangle.IsIsotopic ⟨⟨n, m, loop, arc, h⟩, σ⟩ ⟨⟨n, m, loop', arc', h'⟩, σ⟩ := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine .rel _ _ ⟨.refl _, fun _ => false, ⟨.refl _, fun _ => false,
    fun i p => Φ i (Real.smoothTransition p.1, p.2),
    fun j p => Ψ j (Real.smoothTransition p.1, p.2),
    fun i => (hΦ i).comp hs.contMDiff,
    fun j => (hΨ j).comp hs.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩,
    fun v => hb _ ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩,
    fun i t => (congrArg (fun v => Φ i (v, t)) Real.smoothTransition.zero).trans (h0 i t),
    fun j t ht => (congrArg (fun v => Ψ j (v, t)) Real.smoothTransition.zero).trans (h0' j t ht),
    fun i t => (congrArg (fun v => Φ i (v, t)) Real.smoothTransition.one).trans (h1 i t),
    fun j t ht => (congrArg (fun v => Ψ j (v, t)) Real.smoothTransition.one).trans (h1' j t ht)⟩,
    fun j b => congrArg (fun b => σ (j, b)) (Bool.false_xor b)⟩

/-- **Changes of the framing.**  The framing of a tangle moves straight to another framing of the
same curves when it does not become tangent on the way. -/
theorem exists_family_of_isBeside (h : IsTangleBand loop arc) (h' : IsTangleBand loop' arc')
    (hl : ∀ i t, (loop' i t).proj = (loop i t).proj)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc' j t).proj = (arc j t).proj)
    (hls : ∀ i t, IsBeside (curveVelocity thickeningModel (fun u => (loop i u).proj) t)
      (loop i t).vector (loop' i t).vector)
    (has : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, IsBeside (arcVelocity (fun u => (arc j u).proj) t)
      (arc j t).vector (arc' j t).vector) :
    ∃ Γ : Fin n ⊕ Fin m → ℝ × ℝ → FramedPoint F,
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Γ k) (univ ×ˢ times k)) ∧
      (∀ x, IsTangle fun k t => Γ k (x, t)) ∧ (∀ k t, Γ k (0, t) = Sum.elim loop arc k t) ∧
      (∀ k, ∀ t ∈ times k, Γ k (1, t) = Sum.elim loop' arc' k t) ∧
      (∀ k x t, (Γ k (x, t)).proj = (Sum.elim loop arc k t).proj) ∧
      ∀ k x t, IsUpright (Sum.elim loop arc k t) → IsUpright (Sum.elim loop' arc' k t) →
        IsUpright (Γ k (x, t)) := by
  have hp : ∀ k, ∀ t ∈ times k, (Sum.elim loop' arc' k t).proj = (Sum.elim loop arc k t).proj := by
    rintro (i | j) t ht
    exacts [hl i t, ha j t ht]
  have hs : ∀ k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (Sum.elim loop arc k) (times k) := by
    rintro (i | j)
    exacts [(h.loops.smooth i).contMDiffOn, h.smooth j]
  have hs' : ∀ k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (Sum.elim loop' arc' k) (times k) := by
    rintro (i | j)
    exacts [(h'.loops.smooth i).contMDiffOn, h'.smooth j]
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hup : ∀ p q : FramedPoint F, IsUpright p → IsUpright q → ∀ v ∈ Icc (0 : ℝ) 1,
      IsUpright (lineBetween p q v) := by
    rintro p q ⟨k, hk, e⟩ ⟨k', hk', e'⟩ v hv
    refine ⟨(1 - v) * k + v * k', ?_, (Canon.lineBetween_snd _ _ _).trans ?_⟩
    · rcases hv.1.lt_or_eq with h0 | rfl
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hv.2) hk.le) (mul_pos h0 hk')
      · simpa using hk
    · rw [show (show EuclideanSpace ℝ (Fin 2) × ℝ from p.2) = (0, k) from e,
        show (show EuclideanSpace ℝ (Fin 2) × ℝ from q.2) = (0, k') from e']
      exact Prod.ext (by simp) rfl
  let Γ : Fin n ⊕ Fin m → ℝ × ℝ → FramedPoint F := fun k p =>
    lineBetween (Sum.elim loop arc k p.2) (Sum.elim loop' arc' k p.2) (Real.smoothTransition p.1)
  have hΓ : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Γ k) (univ ×ˢ times k) :=
    fun k p hp' => Canon.contMDiffWithinAt_lineBetween
      ((hs k).comp contDiff_snd.contMDiff.contMDiffOn (fun q hq => hq.2) p hp')
      ((hs' k).comp contDiff_snd.contMDiff.contMDiffOn (fun q hq => hq.2) p hp')
      (Real.smoothTransition.contDiff.comp contDiff_fst).contMDiff.contMDiffAt.contMDiffWithinAt
      hp' fun q hq => hp k q.2 hq.2
  have hΓx : ∀ x k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (fun t => Γ k (x, t)) (times k) :=
    fun x k => (hΓ k).comp (f := fun t : ℝ => (x, t))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t ht => ⟨mem_univ _, ht⟩
  refine ⟨Γ, hΓ, fun x => isTangleBand_reframe h ⟨fun i => contMDiffOn_univ.1 (hΓx x (.inl i)),
    fun i t => ?_, fun i j s t e => h.loops.injective i j s t e, fun i t => ?_⟩ (fun _ _ => rfl)
    (fun j => hΓx x (.inr j)) (fun _ _ _ => rfl) (fun j t ht => ?_) fun j b =>
      hup _ _ (h.vertical j b) (h'.vertical j b) _ (hσ x), fun k t => ?_, fun k t ht => ?_,
    fun _ _ _ => rfl, fun k x t h1 h2 => hup _ _ h1 h2 _ (hσ x)⟩
  · show lineBetween (loop i (t + 1)) (loop' i (t + 1)) _ = _
    rw [h.loops.periodic i t, h'.loops.periodic i t]
    rfl
  · show LinearIndependent ℝ ![_, ((lineBetween (loop i t) (loop' i t) _).2 :
      EuclideanSpace ℝ (Fin 2) × ℝ)]
    rw [Canon.lineBetween_snd]
    exact hls i t _ (hσ x)
  · show LinearIndependent ℝ ![_, ((lineBetween (arc j t) (arc' j t) _).2 :
      EuclideanSpace ℝ (Fin 2) × ℝ)]
    rw [Canon.lineBetween_snd]
    exact has j t ht _ (hσ x)
  · show lineBetween _ _ (Real.smoothTransition 0) = _
    rw [Real.smoothTransition.zero, Canon.lineBetween_zero]
  · show lineBetween _ _ (Real.smoothTransition 1) = _
    rw [Real.smoothTransition.one, Canon.lineBetween_one _ _ (hp k t ht)]

/-- Tangles with the same curves and states are isotopic when the framing of the one can be moved
straight to that of the other without becoming tangent. -/
theorem isIsotopic_of_isBeside (h : IsTangleBand loop arc) (h' : IsTangleBand loop' arc')
    (hl : ∀ i t, (loop' i t).proj = (loop i t).proj)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc' j t).proj = (arc j t).proj)
    (hls : ∀ i t, IsBeside (curveVelocity thickeningModel (fun u => (loop i u).proj) t)
      (loop i t).vector (loop' i t).vector)
    (has : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, IsBeside (arcVelocity (fun u => (arc j u).proj) t)
      (arc j t).vector (arc' j t).vector) (σ : Fin m × Bool → ℤˣ) :
    Canon.Skein.StatedTangle.IsIsotopic ⟨⟨n, m, loop, arc, h⟩, σ⟩ ⟨⟨n, m, loop', arc', h'⟩, σ⟩ := by
  obtain ⟨Γ, hΓ, hT, h0, h1, -⟩ := exists_family_of_isBeside h h' hl ha hls has
  exact isIsotopic_of_family (Φ := fun i => Γ (.inl i)) (Ψ := fun j => Γ (.inr j))
    (fun i => contMDiffOn_univ.1 ((hΓ (.inl i)).mono (by simp [times]))) (fun j => hΓ (.inr j))
    (fun v _ => hT v) h h' (fun i => h0 (.inl i)) (fun j t _ => h0 (.inr j) t)
    (fun i t => h1 (.inl i) t trivial) (fun j => h1 (.inr j)) σ

end Links5
