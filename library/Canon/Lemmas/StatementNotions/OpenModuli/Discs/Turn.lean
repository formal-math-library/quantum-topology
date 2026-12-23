/-
Families of surfaces with turned open boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.FamilyArcs
import Canon.Lemmas.StatementNotions.OpenModuli.HalfPlaneDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.TurnAnnulus

/-!
# Turned open boundaries

The half-turn of the half-annulus makes an outgoing boundary of an incoming one and the other way
round.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.turn`: the surfaces with turned open boundaries.
-/

open Set Filter Topology TopologicalSpace Manifold ChainFactorization Function
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The half-turn exchanges the ends of the half-annulus. -/
theorem tendsto_turnAnnulus' :
    Tendsto turnAnnulus (comap radius (𝓝[>] 1)) (comap radius (𝓝[<] 8)) := by
  refine tendsto_comap_iff.2 ?_
  rw [show radius ∘ turnAnnulus = fun z => 8 / radius z from funext radius_turnAnnulus]
  have h : Tendsto (fun r : ℝ => 8 / r) (𝓝[>] 1) (𝓝[<] 8) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : ContinuousAt (fun r : ℝ => 8 / r) 1 := by fun_prop (disch := norm_num)
      have h2 := h1.tendsto
      rw [div_one] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_lt_self (by norm_num : (0 : ℝ) < 8) hr
  exact h.comp tendsto_comap

/-- The part of the half-annulus next to one of its ends, the inner one for `true`. -/
def nearEnd (l : Bool) : Set halfAnnulus := {z | if l then radius z < 2 else 4 < radius z}

/-- The filter of one of the ends of the half-annulus, the inner one for `true`. -/
def endFilter (l : Bool) : Filter halfAnnulus :=
  if l then comap radius (𝓝[>] 1) else comap radius (𝓝[<] 8)

/-- The half-turn sends each end to the other one. -/
theorem tendsto_turn (l : Bool) : Tendsto turnAnnulus (endFilter l) (endFilter !l) := by
  cases l
  exacts [tendsto_turnAnnulus, tendsto_turnAnnulus']

/-- The half-turn sends the part next to each end to the one next to the other end. -/
theorem turnAnnulus_mem_nearEnd (l : Bool) (z : halfAnnulus) :
    turnAnnulus z ∈ nearEnd l ↔ z ∈ nearEnd !l := by
  have h : 0 < radius z := zero_lt_one.trans z.2.1
  cases l
  · show 4 < radius (turnAnnulus z) ↔ radius z < 2
    rw [radius_turnAnnulus, lt_div_iff₀ h]
    constructor <;> intro <;> linarith
  · show radius (turnAnnulus z) < 2 ↔ 4 < radius z
    rw [radius_turnAnnulus, div_lt_iff₀ h]
    constructor <;> intro <;> linarith

/-- A collar read from its other end. -/
theorem IsCollar.comp_turnAnnulus {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    {c : ExtendedSimplex n → halfAnnulus → M} {l : Bool} (hc : IsCollar J c (nearEnd l)) :
    IsCollar J (fun b => c b ∘ turnAnnulus) (nearEnd !l) := by
  refine ⟨hc.isEmbeddingFamily.comp (.const n isLocalDiffeomorph_turnAnnulus
    (LeftInverse.injective turnAnnulus_turnAnnulus)), fun b z v => ?_, fun b b' z hz =>
      hc.eq_of_mem b b' ((turnAnnulus_mem_nearEnd l z).2 hz)⟩
  have h := mfderiv_comp z ((hc.isEmbeddingFamily.isLocalDiffeomorph_apply b).mdifferentiable
    (by simp) _) (isLocalDiffeomorph_turnAnnulus.mdifferentiable (by simp) z)
  have h1 := mfderiv_turnAnnulus_timesI z v
  rw [← planeI_eq_timesI] at h1
  rw [h]
  exact (congrArg _ h1).trans (hc.holomorphic b _ _)

namespace SurfaceFamily

variable {L : Type u} {α β α' β' : OpenClosedBoundary L} {n : ℕ} (X : SurfaceFamily α β n)

/-- The labels of the sides of an open boundary. -/
def sideLabel (α β : OpenClosedBoundary L) (e : Fin α.numOpen ⊕ Fin β.numOpen) (s : Bool) : L :=
  e.elim (if s then α.tgt else α.src) (if s then β.tgt else β.src)

variable {X}

/-- The collar strips are collars of the end to which the open boundary belongs. -/
theorem isCollar_collarStrip (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    IsCollar X.J (fun b => (X.collarStrip b e).toFun) (nearEnd e.isLeft) := by
  rcases e with k | k
  exacts [X.isCollar_incoming k, X.isCollar_outgoing k]

/-- The other end of a collar strip leaves all compact sets. -/
theorem tendsto_collarStrip (b : ExtendedSimplex n) (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    Tendsto (X.collarStrip b e).toFun (endFilter e.isLeft) (cocompact X.carrier) := by
  rcases e with k | k
  exacts [X.tendsto_incoming k b, X.tendsto_outgoing k b]

/-- The surfaces are compact away from the collar strips. -/
theorem isCompact_core_collarStrip (b : ExtendedSimplex n) :
    IsCompact (⋃ e, (X.collarStrip b e).toFun '' nearEnd e.isLeft)ᶜ := by
  rw [iUnion_sum]
  exact X.isCompact_core b

/-- The labels next to the open boundaries. -/
theorem label_collarStrip {b : ExtendedSimplex n} {e : Fin α.numOpen ⊕ Fin β.numOpen}
    {z : halfAnnulus} {x : (𝓡∂ 2).boundary X.carrier} (h : x.1 = (X.collarStrip b e).toFun z) :
    X.label x = sideLabel α β e !(z.1.1 1 < 0) := by
  rcases e with k | k
  · rw [X.label_incoming k b z x h]
    by_cases hz : z.1.1 1 < 0 <;> simp [sideLabel, hz]
  · rw [X.label_outgoing k b z x h]
    by_cases hz : z.1.1 1 < 0 <;> simp [sideLabel, hz]

variable (X) in
/-- The collar of the open boundary `f e`, turned if it has another direction than `e`. -/
def turnedCollar (f : Fin α'.numOpen ⊕ Fin β'.numOpen ≃ Fin α.numOpen ⊕ Fin β.numOpen)
    (e : Fin α'.numOpen ⊕ Fin β'.numOpen) (b : ExtendedSimplex n) : halfAnnulus → X.carrier :=
  if e.isLeft = (f e).isLeft then (X.collarStrip b (f e)).toFun
  else (X.collarStrip b (f e)).toFun ∘ turnAnnulus

section Turned

variable {f : Fin α'.numOpen ⊕ Fin β'.numOpen ≃ Fin α.numOpen ⊕ Fin β.numOpen}

/-- Turned collars are collars. -/
theorem isCollar_turnedCollar (e : Fin α'.numOpen ⊕ Fin β'.numOpen) :
    IsCollar X.J (X.turnedCollar f e) (nearEnd e.isLeft) := by
  unfold turnedCollar
  by_cases h : e.isLeft = (f e).isLeft
  · simp only [if_pos h]
    exact h ▸ isCollar_collarStrip (f e)
  · simp only [if_neg h]
    rw [Bool.eq_not_of_ne h]
    exact (isCollar_collarStrip (f e)).comp_turnAnnulus

/-- The other end of a turned collar leaves all compact sets. -/
theorem tendsto_turnedCollar (b : ExtendedSimplex n) (e : Fin α'.numOpen ⊕ Fin β'.numOpen) :
    Tendsto (X.turnedCollar f e b) (endFilter e.isLeft) (cocompact X.carrier) := by
  unfold turnedCollar
  by_cases h : e.isLeft = (f e).isLeft
  · simp only [if_pos h]
    exact h ▸ tendsto_collarStrip b (f e)
  · simp only [if_neg h]
    rw [Bool.eq_not_of_ne h]
    exact (tendsto_collarStrip b (f e)).comp (by simpa using tendsto_turn (!(f e).isLeft))

/-- Turning a collar does not change the part next to its end. -/
theorem image_turnedCollar (b : ExtendedSimplex n) (e : Fin α'.numOpen ⊕ Fin β'.numOpen) :
    X.turnedCollar f e b '' nearEnd e.isLeft =
      (X.collarStrip b (f e)).toFun '' nearEnd (f e).isLeft := by
  unfold turnedCollar
  by_cases h : e.isLeft = (f e).isLeft
  · rw [if_pos h, h]
  · have h1 : turnAnnulus '' nearEnd (!(f e).isLeft) = nearEnd (f e).isLeft := by
      rw [image_eq_preimage_of_inverse turnAnnulus_turnAnnulus turnAnnulus_turnAnnulus]
      exact ext fun z => (turnAnnulus_mem_nearEnd _ z).trans (by rw [Bool.not_not])
    rw [if_neg h, Bool.eq_not_of_ne h, image_comp, h1]

/-- The values next to the turned boundaries of a function on the free boundary. -/
theorem apply_turnedCollar {V : Type*} {c : (𝓡∂ 2).boundary X.carrier → V}
    {v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V} (hc : ∀ b e z (x : (𝓡∂ 2).boundary X.carrier),
      x.1 = (X.collarStrip b e).toFun z → c x = v e !(z.1.1 1 < 0)) {b : ExtendedSimplex n}
    {e : Fin α'.numOpen ⊕ Fin β'.numOpen} {z : halfAnnulus} {x : (𝓡∂ 2).boundary X.carrier}
    (h : x.1 = X.turnedCollar f e b z) :
    c x = v (f e) (e.isLeft ^^ (f e).isLeft ^^ !(z.1.1 1 < 0)) := by
  unfold turnedCollar at h
  split_ifs at h with he
  · rw [hc _ _ _ _ h, he, Bool.xor_self, Bool.false_xor]
  · rw [hc _ _ _ _ h, Bool.eq_not_of_ne he]
    have hz := ((isCollar_collarStrip (f e)).isEmbeddingFamily.mem_boundary_iff b).1 (h ▸ x.2)
    have h1 := turnAnnulus_apply_one z
    have h2 : (turnAnnulus z).1.1 1 ≠ 0 := fun h => by
      have h2 := (turnAnnulus z).2.1
      rw [HalfDiscs.eq_realPoint hz, HalfDiscs.norm_realPoint, h, abs_zero] at h2
      linarith
    have h3 : (turnAnnulus z).1.1 1 < 0 ↔ ¬ z.1.1 1 < 0 := by
      rw [← h1, not_lt, mul_neg_one, neg_nonneg, le_iff_lt_or_eq, or_iff_left h2]
    rw [decide_eq_decide.2 h3, decide_not]
    generalize (f e).isLeft = l, decide (z.1.1 1 < 0) = t
    cases l <;> cases t <;> rfl

/-- Different turned collars are disjoint. -/
theorem turnedCollar_ne (hX : ∀ i j b z w, X.incoming i b z ≠ X.outgoing j b w)
    {e e' : Fin α'.numOpen ⊕ Fin β'.numOpen} (h : e ≠ e') (b : ExtendedSimplex n)
    (z w : halfAnnulus) : X.turnedCollar f e b z ≠ X.turnedCollar f e' b w := by
  have key : ∀ e e', e ≠ e' → ∀ z w,
      (X.collarStrip b e).toFun z ≠ (X.collarStrip b e').toFun w := by
    rintro (k | k) (k' | k') h z w
    exacts [X.incoming_ne k k' (fun h' => h (h' ▸ rfl)) b z w, hX k k' b z w,
      (hX k' k b w z).symm, X.outgoing_ne k k' (fun h' => h (h' ▸ rfl)) b z w]
  unfold turnedCollar
  split_ifs <;> exact key _ _ (f.injective.ne h) _ _

variable (X f) in
/-- The surfaces `X` with the open boundaries `f e`, turned where the direction changes. The collars
of incoming and outgoing boundaries of `X` must be disjoint. -/
def turn (hα : α'.numClosed = 0) (hβ : β'.numClosed = 0)
    (hX : ∀ i j b z w, X.incoming i b z ≠ X.outgoing j b w)
    (hl : ∀ e s, sideLabel α' β' e s = sideLabel α β (f e) (e.isLeft ^^ (f e).isLeft ^^ s)) :
    SurfaceFamily α' β' n where
  numClosed_in := hα
  numClosed_out := hβ
  carrier := X.carrier
  J := X.J
  isComplexFamily := X.isComplexFamily
  incoming i := X.turnedCollar f (.inl i)
  isCollar_incoming i := isCollar_turnedCollar (.inl i)
  tendsto_incoming i b := tendsto_turnedCollar b (.inl i)
  incoming_ne i i' h b := turnedCollar_ne hX (Sum.inl_injective.ne h) b
  outgoing j := X.turnedCollar f (.inr j)
  isCollar_outgoing j := isCollar_turnedCollar (.inr j)
  tendsto_outgoing j b := tendsto_turnedCollar b (.inr j)
  outgoing_ne j j' h b := turnedCollar_ne hX (Sum.inr_injective.ne h) b
  radius_le_radius i j b z w h := absurd h (turnedCollar_ne hX Sum.inl_ne_inr b z w)
  isCompact_core b := by
    have h := f.surjective.iUnion_comp fun e => (X.collarStrip b e).toFun '' nearEnd e.isLeft
    have h1 := isCompact_core_collarStrip (X := X) b
    rw [← h] at h1
    simp only [← image_turnedCollar] at h1
    rwa [iUnion_sum] at h1
  nonempty_freeBoundary := X.nonempty_freeBoundary
  label := X.label
  isLocallyConstant_label := X.isLocallyConstant_label
  label_incoming i b z x h := by
    rw [apply_turnedCollar (fun _ _ _ _ => label_collarStrip) h, ← hl]
    by_cases hz : z.1.1 1 < 0 <;> simp [sideLabel, hz]
  label_outgoing j b z x h := by
    rw [apply_turnedCollar (fun _ _ _ _ => label_collarStrip) h, ← hl]
    by_cases hz : z.1.1 1 < 0 <;> simp [sideLabel, hz]

end Turned

end SurfaceFamily

end StatementNotions.OpenModuli
