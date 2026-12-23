/-
The class of tangles of framed curves of a tangle of bands.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Class
import Canon.Lemmas.Links5.Proofs.StatedTangle.Inner
import Canon.Lemmas.Skein.BigonBracket
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.Wall.EndOrder

/-!
# The tangle of framed curves of a tangle of bands

A germ of a tangle with states has a class of stated tangles of framed curves: that of the cores of
a joined germ with inner cores.  It does not depend on the parameters and the numbering of the
bands, hence every stated tangle of bands has a class of stated tangles of framed curves.

## Main definitions and results

* `Links5.IsGermClass c a σ x`: the class `x` is that of the germ `c`, `a` with the states `σ`.
* `Links5.IsGermClass.of_eq`: two parametrisations of one tangle have the same class.
-/

noncomputable section

open Set Function Skein
open Canon (curveVelocity)
open Canon.Skein (TangleClass arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {c c₁ : Fin n → ℝ × ℝ → F × ℝ} {a a₁ : Fin m → ℝ × ℝ → F × ℝ}
  {σ : Fin m × Bool → ℤˣ} {x y : TangleClass F}

/-- The class `x` of stated tangles of framed curves is *the class of the germ* `c`, `a` with the
states `σ`: it contains the tangle of the cores of a germ with inner cores which is joined to
`c`, `a`. -/
def IsGermClass (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (σ : Fin m × Bool → ℤˣ)
    (x : TangleClass F) : Prop :=
  ∃ (c' : Fin n → ℝ × ℝ → F × ℝ) (a' : Fin m → ℝ × ℝ → F × ℝ)
    (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') (hi : IsInner c' a'),
    AreJoined c c' a a' ∧ TangleClass.mk ⟨coreTangle hg hi, σ⟩ = x

/-- Joined germs have the same class. -/
theorem IsGermClass.of_areJoined (h : IsGermClass c a σ x) (hj : AreJoined c c₁ a a₁) :
    IsGermClass c₁ a₁ σ x := by
  obtain ⟨c', a', hg, hi, hj', e⟩ := h
  exact ⟨c', a', hg, hi, hj.symm.trans hj', e⟩

section

variable [T2Space F]

/-- Every germ has a class. -/
theorem exists_isGermClass (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (σ : Fin m × Bool → ℤˣ) : ∃ x, IsGermClass c a σ x := by
  obtain ⟨c', a', hg', hj, hi⟩ := exists_isInner hg
  exact ⟨_, c', a', hg', hi, hj, rfl⟩

/-- A germ has only one class. -/
theorem IsGermClass.eq (h : IsGermClass c a σ x) (h' : IsGermClass c a σ y) : x = y := by
  obtain ⟨c', a', hg, hi, hj, rfl⟩ := h
  obtain ⟨c'', a'', hg', hi', hj', rfl⟩ := h'
  exact Quotient.sound ((hj.symm.trans hj').isIsotopic_coreTangle hg hi hg' hi' σ)

end

/-! ### Renumbered and reversed bands -/

variable {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

/-- The possibly reversed parameter of a closed band. -/
theorem turnLoop_facts (b : Bool) : ContDiff ℝ ∞ (fun s : ℝ => if b then -s else s) ∧
    (∀ s, deriv (fun s : ℝ => if b then -s else s) s ≠ 0) ∧
    ((∀ s : ℝ, (if b then -(s + 1) else s + 1) = (if b then -s else s) + 1) ∨
      ∀ s : ℝ, (if b then -(s + 1) else s + 1) = (if b then -s else s) - 1) := by
  cases b
  · exact ⟨contDiff_id, fun s => by simp, .inl fun s => rfl⟩
  · exact ⟨contDiff_neg, fun s => by simp, .inr fun s => by simp; ring⟩

/-- The possibly reversed parameter of a band with ends. -/
theorem turnArc_facts (b : Bool) : ContDiff ℝ ∞ (fun t : ℝ => if b then 1 - t else t) ∧
    (∀ t, deriv (fun t : ℝ => if b then 1 - t else t) t ≠ 0) ∧
    (fun t : ℝ => if b then 1 - t else t) '' Icc 0 1 = Icc 0 1 := by
  cases b
  · exact ⟨contDiff_id, fun s => by simp, by simp⟩
  · exact ⟨contDiff_const.sub contDiff_id, fun s => by simp, by simp⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Renumbered and reversed bands of a germ of a tangle. -/
theorem isTangleGerm_turn (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a')
    (e : Fin n ≃ Fin n') (τ : Fin m ≃ Fin m') (ε : Fin n → Bool) (η : Fin m → Bool) :
    KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (fun i p => c' (e i) (if ε i then -p.1 else p.1, p.2))
      fun j p => a' (τ j) (if η j then 1 - p.1 else p.1, p.2) :=
  hg.reparam e τ (fun i => turnLoop_facts (ε i)) fun j => turnArc_facts (η j)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Renumbered and reversed bands with inner cores. -/
theorem IsInner.turn (hi : IsInner c' a')
    (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') (e : Fin n ≃ Fin n')
    (τ : Fin m ≃ Fin m') (ε : Fin n → Bool) (η : Fin m → Bool) :
    IsInner (fun i p => c' (e i) (if ε i then -p.1 else p.1, p.2))
      fun j p => a' (τ j) (if η j then 1 - p.1 else p.1, p.2) := by
  refine ⟨fun i t => hi.loop_height _ _, fun j t ht => hi.arc_height _ _ ?_, fun j b => ?_⟩
  · split
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact ht
  · cases h : η j
    · simpa [h] using hi.transverse (τ j) b
    · have hb : 1 - endTime b = endTime (!b) := by cases b <;> simp [endTime]
      have hd : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun t => a' (τ j) (t, 0)) (Icc 0 1)
          (1 - endTime b) := by
        rw [hb]
        exact ((hg.contMDiffOn (τ j)).comp (f := fun t : ℝ => (t, (0 : ℝ)))
          (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
          fun t ht => ⟨ht, mem_univ _⟩).mdifferentiableOn (by simp) _ (Canon.Skein.endTime_mem _)
      have e := arcVelocity_comp_param (κ := fun t => 1 - t) (d := -1) hd
        (by simpa using (hasDerivAt_id (endTime b)).const_sub 1)
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) (Canon.Skein.endTime_mem b)
      rw [hb] at e
      simpa [h, e] using hi.transverse (τ j) (!b)

/-- **Renumbered and reversed bands have the same class.** -/
theorem IsGermClass.turn {σ' : Fin m' × Bool → ℤˣ} (h : IsGermClass c' a' σ' x)
    (e : Fin n ≃ Fin n') (τ : Fin m ≃ Fin m') (ε : Fin n → Bool) (η : Fin m → Bool) :
    IsGermClass (fun i p => c' (e i) (if ε i then -p.1 else p.1, p.2))
      (fun j p => a' (τ j) (if η j then 1 - p.1 else p.1, p.2))
      (fun q => σ' (τ q.1, xor (η q.1) q.2)) x := by
  obtain ⟨c₁, a₁, hg, hi, ⟨C, A, hf, rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  have hb := isTangleBand_coreFrame (isTangleGerm_turn hg e τ ε η) (hi.turn hg e τ ε η)
  refine ⟨_, _, isTangleGerm_turn hg e τ ε η, hi.turn hg e τ ε η,
    KRel.IsTangleGermFamily.areJoined (C := fun u i p => C u (e i) (if ε i then -p.1 else p.1, p.2))
      (A := fun u j p => A u (τ j) (if η j then 1 - p.1 else p.1, p.2))
      ⟨fun i => ?_, fun j => ?_, fun u hu => isTangleGerm_turn (hf.isTangleGerm hu) e τ ε η⟩,
    Quotient.sound (.rel _ _ ⟨τ, η, ⟨e, ε, fun i p => coreFrame _ p.2, fun j p => coreFrame _ p.2,
      fun i => (hb.loops.smooth i).comp contDiff_snd.contMDiff,
      fun j => (hb.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2, fun _ => hb,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩)⟩
  · refine (hf.contMDiff (e i)).comp (g := fun q : ℝ × ℝ × ℝ => C q.1 (e i) q.2)
      (f := fun q : ℝ × ℝ × ℝ => (q.1, (if ε i then -q.2.1 else q.2.1), q.2.2)) ?_
    cases ε i <;> exact ContDiff.contMDiff (by simp; fun_prop)
  · refine (hf.contMDiffOn (τ j)).comp (g := fun q : ℝ × ℝ × ℝ => A q.1 (τ j) q.2)
      (f := fun q : ℝ × ℝ × ℝ => (q.1, (if η j then 1 - q.2.1 else q.2.1), q.2.2)) ?_ fun q hq => ?_
    · cases η j <;> exact (ContDiff.contMDiff (by simp; fun_prop)).contMDiffOn
    · refine ⟨mem_univ _, ?_, mem_univ _⟩
      show (if η j then 1 - q.2.1 else q.2.1) ∈ Icc (0 : ℝ) 1
      split
      · exact ⟨by linarith [hq.2.1.2], by linarith [hq.2.1.1]⟩
      · exact hq.2.1

/-! ### The class of a tangle of bands -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Renumbered and reversed bands are the same bands with other parameters. -/
theorem isReparam_turn (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') (e : Fin n ≃ Fin n')
    (τ : Fin m ≃ Fin m') (ε : Fin n → Bool) (η : Fin m → Bool) :
    KRel.IsReparam (𝓡∂ 2) (fun i p => c' (e i) (if ε i then -p.1 else p.1, p.2))
      (fun j p => KRel.clampArc a' (τ j) (if η j then 1 - p.1 else p.1, p.2)) c' a' := by
  refine ⟨e, τ, fun i s => if ε i then -s else s, fun j t => if η j then 1 - t else t,
    fun i => ?_, fun j => ?_⟩
  · obtain ⟨hs, hd, h1⟩ := turnLoop_facts (ε i)
    exact ⟨hs, hd, h1, fun s => ⟨rfl, (KRel.range_mfderiv_comp_fst
      ((h.isTangleGerm_clampArc.closed.1 (e i)).mdifferentiable (by simp) _)
      (hs.differentiable (by simp) s) (hd s)).symm⟩⟩
  · obtain ⟨hs, hd, h1⟩ := turnArc_facts (η j)
    have hm : MapsTo (fun t : ℝ => if η j then 1 - t else t) (Icc 0 1) (Icc 0 1) :=
      fun t ht => h1 ▸ mem_image_of_mem _ ht
    refine ⟨hs, hd, h1, fun t ht => ⟨(KRel.clampArc_zero _ _ _).symm, ?_⟩⟩
    rw [← KRel.mfderivWithin_clampArc]
    exact (KRel.range_mfderivWithin_comp_prodMap (χ := id) ht
      (((h.isTangleGerm_clampArc.contMDiffOn (τ j)).mono
        fun p hp => ⟨hp.1, mem_univ _⟩).mdifferentiableOn (by simp) _ ⟨hm ht, by simp⟩)
      (hs.differentiable (by simp) t) (hd t) differentiableAt_id (by simp)
      fun p hp => ⟨hm hp.1, hp.2⟩).symm

/-- A point of the ends of two parametrisations of one stated tangle has one state. -/
theorem state_eq_of_mem_endSegment {T : StatedSurfaceTangle (𝓡∂ 2) F}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {s : Fin m → Bool → ℤˣ}
    {s' : Fin m' → Bool → ℤˣ} (hT : T.1 = (bandSystemSet c a, bandEnds a s))
    (hT' : T.1 = (bandSystemSet c' a', bandEnds a' s')) {q : Fin m × Bool} {q' : Fin m' × Bool}
    {p : F × ℝ} (hq : p ∈ endSegment a q) (hq' : p ∈ endSegment a' q') :
    s q.1 q.2 = s' q'.1 q'.2 := by
  have h := hp.endSegment_subset q hq
  refine (T.existsUnique_mem_ends (p := p) (by rw [hT]; exact h.1) h.2).unique ?_ ?_
  · rw [hT]
    exact mem_bandEnds_iff.2 ⟨q, rfl, hq⟩
  · rw [hT']
    exact mem_bandEnds_iff.2 ⟨q', rfl, hq'⟩

variable [T2Space F]

/-- **Two parametrisations of one stated tangle have the same class.** -/
theorem IsGermClass.of_eq (o : Manifold.Orientation (𝓡∂ 2) F) {T : StatedSurfaceTangle (𝓡∂ 2) F}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') {s : Fin m → Bool → ℤˣ}
    {s' : Fin m' → Bool → ℤˣ} (hT : T.1 = (bandSystemSet c a, bandEnds a s))
    (hT' : T.1 = (bandSystemSet c' a', bandEnds a' s'))
    (h : IsGermClass c (KRel.clampArc a) (fun q => s q.1 q.2) x) :
    IsGermClass c' (KRel.clampArc a') (fun q => s' q.1 q.2) x := by
  have hset : bandSystemSet c a = bandSystemSet c' a' :=
    (congrArg Prod.fst hT).symm.trans (congrArg Prod.fst hT')
  obtain ⟨C, A, hG, hC0, hA0, hre⟩ := KRel.exists_isTangleGermFamily_isReparam hp hp' hset
  obtain ⟨e, τ, ε, η, C', A', hG', hC0', hA0', hC1, hA1⟩ :=
    (hG.isTangleGerm ⟨zero_le_one, le_rfl⟩).exists_isTangleGermFamily_of_isReparam (by simp) o
      hp'.isTangleGerm_clampArc hre.clampArc
  obtain ⟨C₂, A₂, hG₂, e0, e0', e1, e1', -⟩ := hG.trans hG' hC0'.symm hA0'.symm
  have hs : (fun q : Fin m × Bool => s' (τ q.1) (xor (η q.1) q.2)) = fun q => s q.1 q.2 := by
    funext ⟨j, b⟩
    have hend := hG₂.exists_end_eq_of_isReparam hp hp' hset
      (fun j t _ => by rw [e0', hA0, KRel.clampArc_zero])
      (by rw [e1, hC1, e1', hA1]; exact isReparam_turn hp' e τ ε η) j
    rw [e1', hA1] at hend
    refine (state_eq_of_mem_endSegment hp hT hT' (q := (j, b)) ?_
      (mem_endSegment_zero a' (τ j, xor (η j) b))).symm
    cases b
    · obtain ⟨r, hr, e⟩ := hend.1
      exact ⟨r, hr, e.trans ((KRel.clampArc_zero _ _ _).trans (by cases η j <;> simp))⟩
    · obtain ⟨r, hr, e⟩ := hend.2
      exact ⟨r, hr, e.trans ((KRel.clampArc_zero _ _ _).trans (by cases η j <;> simp))⟩
  obtain ⟨y, hy⟩ := exists_isGermClass hp'.isTangleGerm_clampArc fun q => s' q.1 q.2
  have hy' := hy.turn e τ ε η
  rw [hs] at hy'
  rwa [(h.of_areJoined ⟨C₂, A₂, hG₂, e0.trans hC0, e0'.trans hA0, e1.trans hC1,
    e1'.trans hA1⟩).eq hy']

end Links5
