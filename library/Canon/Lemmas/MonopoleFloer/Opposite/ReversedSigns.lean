/-
Signs of the linearised equations along trajectories of the blow-up which run backwards.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.ReversedDegrees
import Canon.Lemmas.MonopoleFloer.Signs.TrajectoryTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedBorders

/-!
# Signs of trajectories which run backwards

The linearised equation along a trajectory which runs backwards is the opposite one.  So the sign of
a border changes for each further unknown and for each further equation.

## Main results

* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.neg`: borders of opposite operators.
* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.reversed`: borders of operators which are
  opposite up to isomorphisms.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.hasLineSign`: **the signs** of trajectories
  which run backwards.
-/

open scoped Manifold BoundedContinuousFunction Topology
open Set Filter Module Manifold MeasureTheory MonopoleFloer UniformSpace
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Opposite

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X} {W : WeakSpaces U E F}
  {L : E →L[ℝ] F} {σ : BorderFunction E F} {f : Border X X} {s : ℤ}

private theorem sign_det_neg (n : ℕ) :
    (SignType.sign (LinearMap.det (-ContinuousLinearMap.id ℝ (Fin n → ℝ)).toLinearMap) : ℤ) =
      (-1) ^ n := by
  have h1 : (-ContinuousLinearMap.id ℝ (Fin n → ℝ)).toLinearMap = (-1 : ℝ) • LinearMap.id := by
    ext
    simp
  rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_fin_fun, sign_pow,
    Left.sign_neg, sign_one]
  simp

/-- **Borders of the opposite operator** have the opposite equations.  Their signs change for each
further unknown and for each further equation. -/
theorem WeakSpaces.HasSign.neg (hf : W.HasSign L σ f s) (hσ : Orients {L} σ) :
    W.HasSign (-L) (σ.carried (.refl ℝ E) (.neg ℝ)) ⟨f.m, f.n, f.ψ, fun v => -f.Q v, f.M⟩
      ((-1) ^ (f.m + f.n) * s) := by
  obtain ⟨R, hR, rfl⟩ := hf
  have hi (n : ℕ) : (-ContinuousLinearMap.id ℝ (Fin n → ℝ)).IsInvertible := ⟨.neg ℝ, rfl⟩
  set T := (ContinuousLinearMap.id ℝ F).prodMap (-.id ℝ (Fin f.n → ℝ)) ∘L R ∘L
    (ContinuousLinearMap.id ℝ E).prodMap (-.id ℝ (Fin f.m → ℝ)) with hT
  have h1 : T.IsInvertible := ((isInvertible_id F).prodMap (hi _)).comp
    (hR.isInvertible.comp ((isInvertible_id E).prodMap (hi _)))
  have h2 : corner T = L := by
    rw [← hR.corner_eq]
    ext x
    simp [hT, corner]
  have h3 : σ T = (-1) ^ (f.m + f.n) * σ R := by
    rw [hσ.eq_mul_sign hR.corner_eq h2 hR.isInvertible h1,
      sign_comp_id_prodMap hR.isInvertible (hi _) (hi _), sign_det_neg, sign_det_neg, ← pow_add,
      mul_comm]
  refine ⟨InstantonKnot.carried (.refl ℝ E) (.neg ℝ) T, ⟨⟨hR.mem, fun x p => ?_⟩,
    isInvertible_carried h1, ?_⟩, (congrArg σ.toFun (carried_symm_carried T)).trans h3⟩
  · show -(R (x, -p)).1 = -L x + _
    rw [hR.fst_eq, neg_add, ← Finset.sum_neg_distrib]
    exact congrArg (-L x + ·) (Finset.sum_congr rfl fun j _ =>
      neg_eq_iff_eq_neg.2 (neg_smul (p j) _))
  · obtain ⟨A, hA, hA'⟩ := hR.exists_lastMap
    refine ⟨A, hA, fun z u y hu hz => ?_⟩
    have h4 : -(R (z.1, -z.2)).1 = 0 := congrArg Prod.fst hz
    have h5 : -(R (z.1, -z.2)).2 = y := congrArg Prod.snd hz
    have h6 := hA' (z.1, -z.2) u (-y) hu (Prod.ext (neg_eq_zero.1 h4) (neg_eq_iff_eq_neg.1 h5))
    rw [Matrix.mulVec_neg, map_neg] at h6
    show -f.Q u + f.M.mulVec z.2 = A y
    rw [← neg_neg (A y), ← h6, neg_add, neg_neg]

/-- **Borders of operators which are opposite** up to isomorphisms. -/
theorem WeakSpaces.HasSign.reversed {E₁ F₁ E' F' E₁' F₁' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [CompleteSpace F₁] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁'] [NormedAddCommGroup F₁']
    [NormedSpace ℝ F₁'] {U U' : Submodule ℝ X} {W : WeakSpaces U E₁ F₁} {W' : WeakSpaces U' E₁' F₁'}
    {τ τ' : X → X} {p : E ≃L[ℝ] E₁} {q : F ≃L[ℝ] F₁} {p' : E' ≃L[ℝ] E₁'} {q' : F' ≃L[ℝ] F₁'}
    {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'}
    (hW : W.IsCarried W' τ τ' (p.symm.trans (a.trans p')) (q.symm.trans (b.trans q')))
    {L' : E' →L[ℝ] F'} {L₁ : E₁ →L[ℝ] F₁} {L₁' : E₁' →L[ℝ] F₁'} (h₁ : ∀ x, L₁ (p x) = q (L x))
    (h₂ : ∀ x, L₁' (p' x) = q' (L' x)) (h₃ : ∀ x, L' (a x) = -b (L x)) (hσ : Orients {L} σ)
    {σ' : BorderFunction E' F'} {c : ℤ}
    (hσ' : IsMultiple c {L'} (σ.carried a (b.trans (.neg ℝ))) σ')
    (hs : W.HasSign L₁ (σ.carried p q) f s) : W'.HasSign L₁' (σ'.carried p' q')
      ⟨f.m, f.n, fun j => τ (f.ψ j), fun v => -f.Q (τ' v), f.M⟩
        ((-1) ^ (f.m + f.n) * (c * s)) := by
  have h3 : Orients {L₁} (σ.carried p q) := by
    obtain ⟨R, hR, -⟩ := hs
    have hc : IsOperatorClass {L} := by
      refine ⟨fun hT hT' => ?_, _, _, InstantonKnot.carried p.symm q.symm R, ?_,
        isInvertible_carried hR.isInvertible⟩
      · rw [mem_singleton_iff.1 hT, mem_singleton_iff.1 hT', sub_self]
        exact zero_mem _
      · rw [corner_carried, hR.corner_eq]
        exact ContinuousLinearMap.ext fun x => q.symm_apply_eq.2 (h₁ x)
    have hm : L₁ ∈ carriedClass p q {L} :=
      ContinuousLinearMap.ext fun x => q.symm_apply_eq.2 (h₁ x)
    have h4 := hσ.carried (a := p) (b := q) hc
    exact ⟨fun hS hS' => h4.mul_eq_sign (mem_of_eq_of_mem hS hm) (mem_of_eq_of_mem hS' hm)⟩
  have h5 := (hs.neg h3).carried hW (L' := L₁') fun x => by
    obtain ⟨x, rfl⟩ := p.surjective x
    show L₁' (p' (a (p.symm (p x)))) = q' (b (q.symm (-L₁ (p x))))
    rw [p.symm_apply_apply, h₂, h₃, h₁, map_neg q.symm, q.symm_apply_apply, map_neg b]
  have h6 : IsMultiple c {L₁'} (((σ.carried p q).carried (.refl ℝ _) (.neg ℝ)).carried
      (p.symm.trans (a.trans p')) (q.symm.trans (b.trans q'))) (σ'.carried p' q') :=
    fun m n S hS i => by
      have h4 : corner (InstantonKnot.carried p'.symm q'.symm S) = L' := by
        rw [corner_carried, mem_singleton_iff.1 hS]
        exact ContinuousLinearMap.ext fun x => q'.symm_apply_eq.2 (h₂ x)
      refine (hσ' _ h4 (isInvertible_carried i)).trans
        (congrArg (c * ·) (congrArg σ.toFun (ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_)))
      · show b.symm (-q'.symm (S (p' (a x.1), x.2)).1) =
          q.symm (-q (b.symm (q'.symm (S (p' (a (p.symm (p x.1))), x.2)).1)))
        rw [p.symm_apply_apply, ← map_neg q, q.symm_apply_apply, map_neg b.symm]
      · show (S (p' (a x.1), x.2)).2 = (S (p' (a (p.symm (p x.1))), x.2)).2
        rw [p.symm_apply_apply]
  have h7 := h5.of_isMultiple (mem_singleton L₁') h6
  rw [mul_left_comm] at h7
  exact h7

/-- Maps which correspond under isomorphisms. -/
private theorem apply_eq_of_forall {E₁ F₁ E' F' E₁' F₁' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E₁']
    [NormedSpace ℝ E₁'] [NormedAddCommGroup F₁'] [NormedSpace ℝ F₁'] {p : E ≃L[ℝ] E₁}
    {q : F ≃L[ℝ] F₁} {p' : E' ≃L[ℝ] E₁'} {q' : F' ≃L[ℝ] F₁'} {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'}
    {j : E → F} {j₁ : E₁ → F₁} {j' : E' → F'} {j₁' : E₁' → F₁'} (h₁ : ∀ x, j₁ (p x) = q (j x))
    (h₂ : ∀ x, j₁' (p' x) = q' (j' x)) (h₃ : ∀ x, j' (a x) = b (j x)) (x : E₁) :
    j₁' (p.symm.trans (a.trans p') x) = q.symm.trans (b.trans q') (j₁ x) := by
  obtain ⟨x, rfl⟩ := p.surjective x
  show j₁' (p' (a (p.symm (p x)))) = q' (b (q.symm (j₁ (p x))))
  rw [p.symm_apply_apply, h₂, h₃, h₁, q.symm_apply_apply]

end Opposite

end FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.opposite.pairs}
  {a : D.spinc.pairs.jets ≃L[ℝ] D.opposite.spinc.pairs.jets}
  {b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ]
    Lp PairSpace 2 D.opposite.metric.cylinder.volume} (h : D.IsReversal U a b)
include h

/-- The paths which decay at both ends, read backwards. -/
private theorem isCarried : D.decayingSpaces.IsCarried D.opposite.decayingSpaces reverseExtended
    reverseExtended (D.pairJets.symm.trans (a.trans D.opposite.pairJets))
      (D.pairLp.symm.trans (b.trans D.opposite.pairLp)) where
  incl := apply_eq_of_forall (j := D.spinc.pairs.jetValue) (j' := D.opposite.spinc.pairs.jetValue)
    jetValue_pairJets jetValue_pairJets h.jetValue_jets
  exists_value u := ⟨⟨_, reverseExtended_mem_decayingPaths u.2⟩, rfl, h.value_eq rfl⟩
  exists_value_symm v := ⟨⟨_, reverseExtended_mem_decayingPaths v.2⟩, rfl,
    h.value_eq (reverseExtended_reverseExtended v.1).symm⟩

/-- **The signs of borders** for trajectories which run backwards. -/
theorem IsReversal.hasLineSign
    {a₀ b₀ : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
    {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a₀ b₀ γ)
    {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
    {σ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hσ₀ : Orients (D.lines (-1) (by norm_num) (D.pointTerm y.1) (D.pointTerm x.1)) σ)
    {σ' : BorderFunction D.opposite.spinc.pairs.jets
      (Lp PairSpace 2 D.opposite.metric.cylinder.volume)} {c : ℤ}
    (hσ : IsMultiple c (D.opposite.lines (-1) (by norm_num) (D.opposite.pointTerm x.opposite.1)
      (D.opposite.pointTerm y.opposite.1)) (σ.carried a (b.trans (.neg ℝ))) σ')
    {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s : ℤ}
    (hs : D.HasLineSign σ γ β s) :
    D.opposite.HasLineSign σ' (reversePath γ) (reverseBorder β) ((-1) ^ (β.m + β.n) * (c * s)) := by
  obtain ⟨B, hB, hs⟩ := hs
  have hL := line_mem_lines_of_forall_isPointTerm hγ h₀ h₁ hB
  have h1 := h.line_mem_lines hL
    ((isPointTerm_pointTerm y.opposite).eq (h.isPointTerm (isPointTerm_pointTerm y)))
    ((isPointTerm_pointTerm x.opposite).eq (h.isPointTerm (isPointTerm_pointTerm x)))
  have h2 : Orients {D.line B} σ := ⟨fun hS hS' =>
    hσ₀.mul_eq_sign (mem_of_eq_of_mem hS hL) (mem_of_eq_of_mem hS' hL)⟩
  have h3 : IsMultiple c {D.opposite.line (reversedTerms U B)}
      (σ.carried a (b.trans (.neg ℝ))) σ' :=
    fun _ _ S hS i => hσ S (mem_of_eq_of_mem hS h1) i
  exact ⟨reversedTerms U B, fun t => h.isPointTerm (hB (-t)), hs.reversed (isCarried h)
    (evolution_pairJets B) (evolution_pairJets _) (h.line_apply fun _ => rfl) h2 h3⟩

end FurtherProofs.MonopoleKnot.SliceDatum
