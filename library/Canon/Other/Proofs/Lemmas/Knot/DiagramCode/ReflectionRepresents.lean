import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Reflection
import Canon.Other.Proofs.Lemmas.Knot.TorusLinkSymmetry

/-!
# A turned over diagram represents the same link

Half a turn of space about the `x`-axis is the end of an ambient isotopy. It reflects the picture in
the plane and exchanges upper and lower strands, so it carries the link of a diagram to the link of
the diagram turned over.
-/

noncomputable section

open scoped ContDiff Real

namespace Canon

namespace Link

/-- Half a turn about the `x`-axis, `(x, y, z) ↦ (x, -y, -z)`. -/
def turnOverMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, -p 1, -p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

/-- The coordinates of a half-turned point. -/
lemma turnOverMap_apply (p : EuclideanSpace ℝ (Fin 3)) :
    turnOverMap p 0 = p 0 ∧ turnOverMap p 1 = -p 1 ∧ turnOverMap p 2 = -p 2 := by simp [turnOverMap]

/-- A half turn is an involution. -/
lemma turnOverMap_turnOverMap (p : EuclideanSpace ℝ (Fin 3)) : turnOverMap (turnOverMap p) = p := by
  ext i; fin_cases i <;> simp [turnOverMap]

/-- The link turned over. -/
def turnOver (L : Link) : Link where
  numComponents := L.numComponents
  curve i t := turnOverMap (L.curve i t)
  smooth i := turnOverMap.contDiff.comp (L.smooth i)
  periodic i t := congrArg turnOverMap (L.periodic i t)
  deriv_ne_zero i t h := by
    refine L.deriv_ne_zero i t ?_
    have hd := ((L.smooth i).differentiable (by simp) t).hasDerivAt
    rw [← turnOverMap_turnOverMap (deriv (L.curve i) t),
      (turnOverMap.hasFDerivAt.comp_hasDerivAt t hd).deriv.symm.trans h, map_zero]
  eq_imp i j s t h := L.eq_imp i j s t (Function.LeftInverse.injective turnOverMap_turnOverMap h)

/-- A link is isotopic to the link turned over, by the rotations about the `x`-axis. -/
theorem isIsotopic_turnOver (L : Link) : L.IsIsotopic L.turnOver := by
  refine ⟨Equiv.refl _, rotationIsotopy π, fun _ => .id, fun i t => ?_⟩
  rw [rotationIsotopy_one]
  ext j
  fin_cases j <;> simp [turnOver, turnOverMap, rotateFirstAxis, CircleReparam.id] <;> rfl

/-- The projection of the turned link is the projection reflected. -/
lemma shadow_turnOver (L : Link) (i : Fin L.numComponents) (t : ℝ) :
    L.turnOver.shadow i t = ((L.shadow i t).1, -(L.shadow i t).2) := by
  simp [shadow, turnOver, turnOverMap_apply]

/-- Two parameters have one projection exactly when they have one after turning over. -/
lemma shadow_turnOver_eq_iff (L : Link) (i j : Fin L.numComponents) (s t : ℝ) :
    L.turnOver.shadow i s = L.turnOver.shadow j t ↔ L.shadow i s = L.shadow j t := by
  simp [shadow_turnOver, Prod.ext_iff]

/-- Turning over reflects the velocity of the projection. -/
lemma deriv_shadow_turnOver (L : Link) (i : Fin L.numComponents) (t : ℝ) :
    deriv (L.turnOver.shadow i) t =
      ((deriv (L.shadow i) t).1, -(deriv (L.shadow i) t).2) := by
  let f : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h : L.turnOver.shadow i = f ∘ L.shadow i := funext fun u => L.shadow_turnOver i u
  have hd := ((L.contDiff_shadow_infty i).differentiable (by simp) t).hasDerivAt
  rw [h, (f.hasFDerivAt.comp_hasDerivAt t hd).deriv]
  rfl

/-- Turning over keeps the double points. -/
lemma isDoublePoint_turnOver (L : Link) (p : Fin L.numComponents × ℝ) :
    L.turnOver.IsDoublePoint p ↔ L.IsDoublePoint p :=
  exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => L.shadow_turnOver_eq_iff _ _ _ _

/-- Turning over keeps general position. -/
lemma IsGeneric.turnOver {L : Link} (h : L.IsGeneric) : L.turnOver.IsGeneric := by
  refine ⟨fun i t => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hpq h₁ => ?_⟩
  · erw [L.deriv_shadow_turnOver i t]
    intro h0
    rw [Prod.mk_eq_zero, neg_eq_zero] at h0
    exact h.immersed i t (Prod.ext h0.1 h0.2)
  · exact h.double p q r hp hq hr ((L.shadow_turnOver_eq_iff _ _ _ _).1 h₁)
      ((L.shadow_turnOver_eq_iff _ _ _ _).1 h₂)
  · have := h.transverse p q hp hq hpq ((L.shadow_turnOver_eq_iff _ _ _ _).1 h₁)
    erw [L.deriv_shadow_turnOver p.1 p.2, L.deriv_shadow_turnOver q.1 q.2]
    intro h0
    refine this (Eq.trans ?_ (neg_eq_zero.2 h0))
    simp [planeCross]
    ring

end Link

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- The turned over diagram is the projection of the turned over link. -/
theorem IsProjectionOf.turnedOver (hD : D.IsProjectionOf L) :
    D.turnedOver.IsProjectionOf L.turnOver := by
  obtain ⟨hg, s, hinj, hrange, hcross, hedge, hcirc⟩ := hD
  have hR : ∀ c b, D.reflectSlots D.isPositive (c, D.turnedOver.outSlot c b) = (c, D.outSlot c (!b)) ∧
      D.reflectSlots D.isPositive (c, D.inSlot c (!b)) = (c, D.turnedOver.inSlot c b) := fun c b => by
    rcases hp : D.isPositive c <;> cases b <;>
      simp [UnorientedDiagram.reflectSlots_apply, outSlot, inSlot, LinkDiagram.turnedOver, hp]
  refine ⟨hg.turnOver, fun x => s (x.1, !x.2), ?_, fun p => ?_, fun c => ?_, fun c b => ?_, ?_⟩
  · intro x y hxy
    have := hinj hxy
    exact Prod.ext (congrArg Prod.fst this :) (Bool.not_inj (congrArg Prod.snd this :))
  · refine Iff.trans ?_ ((hrange p).trans (and_congr_right fun _ =>
      (L.isDoublePoint_turnOver p).symm))
    exact ⟨fun ⟨x, hx⟩ => ⟨(x.1, !x.2), hx⟩, fun ⟨x, hx⟩ =>
      ⟨(x.1, !x.2), show s (x.1, !!x.2) = p by rw [Bool.not_not]; exact hx⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hcross c
    simp only [Bool.not_true, Bool.not_false, Link.deriv_shadow_turnOver]
    refine ⟨(L.shadow_turnOver_eq_iff _ _ _ _).2 h₁.symm, ?_, ?_⟩
    · simpa [Link.turnOver, Link.turnOverMap_apply] using h₂
    · refine h₃.trans (iff_of_eq (congrArg _ ?_))
      simp [Link.planeCross]
      ring
  · obtain ⟨c', b', h₁, e₁, δ, e₂, e₃, e₄, e₅⟩ := hedge c (!b)
    refine ⟨c', !b', ?_, ?_⟩
    · show D.reflectSlots D.isPositive
          (D.edge (D.reflectSlots D.isPositive (c, D.turnedOver.outSlot c b))) = _
      rw [(hR c b).1, h₁]
      have h₂ := (hR c' (!b')).2
      rw [Bool.not_not] at h₂
      exact h₂
    · simp only [Bool.not_not]
      exact ⟨e₁, δ, e₂, e₃, e₄, fun u hu h => e₅ u hu ((L.isDoublePoint_turnOver _).1 h)⟩
  · refine hcirc.trans (Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_))
    exact ⟨fun H x => H (x.1, !x.2),
      fun H x h => H (x.1, !x.2) ((congrArg (fun y => (s y).1) (Prod.ext rfl (Bool.not_not _) :
        ((x.1, !!x.2) : Fin D.numCrossings × Bool) = x)).trans h)⟩

/-- A diagram turned over represents the same oriented link. -/
theorem Represents.turnedOver (hD : D.Represents L) : D.turnedOver.Represents L :=
  let ⟨M, hM, hDM⟩ := hD
  ⟨M.turnOver, hM.trans M.isIsotopic_turnOver, hDM.turnedOver⟩

end LinkDiagram

end Canon

end
