import Canon.Lemmas.RefinedNotions.VertexOrders.KernelLimit
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Values
import Canon.Lemmas.ThreeDIndex.Relabelling

/-!
# The order of the vertices and the partition value

The Teichmüller TQFT needs an order of the vertices of each tetrahedron that all gluings preserve.
The partition value of a closed rigid triangulation does not depend on these orders.

## Main definitions

* `RefinedNotions.VertexOrders.IsReordering`

## Main results

* `RefinedNotions.VertexOrders.IsReordering.hasPartitionValue_iff`
-/

noncomputable section

open MeasureTheory Filter Topology Complex Equiv QuantumTeichmuller OrderedTriangulation
open QuantisationTheory.FiveTwo (IsParameter)
open TuraevViro.GluedTetrahedra (pairIndex relabelType)
open scoped Real

namespace RefinedNotions.VertexOrders

/-- The permutation of the three vertices of a side induced by one of the four vertices. -/
def sidePerm (p : Perm (Fin 4)) (i : Fin 4) : Perm (Fin 3) :=
  ((finSuccAboveEquiv i).trans (p.subtypeEquiv fun a =>
    (p.injective.ne_iff (x := a) (y := i)).symm : {a // a ≠ i} ≃ {a // a ≠ p i})).trans
      (finSuccAboveEquiv (p i)).symm

theorem succAbove_sidePerm (p : Perm (Fin 4)) (i : Fin 4) (j : Fin 3) :
    (p i).succAbove (sidePerm p i j) = p (i.succAbove j) := by
  have h := (finSuccAboveEquiv (p i)).apply_symm_apply
    ⟨p (i.succAbove j), p.injective.ne (i.succAbove_ne j)⟩
  rw [finSuccAboveEquiv_apply] at h
  exact congrArg Subtype.val h

/-- The triangulation `Y` is `X` with other orders of the vertices: the vertex `i` of `t` is the
vertex `σ t i` of `e t`. -/
structure IsReordering (X Y : OrderedTriangulation) (e : X.Tet ≃ Y.Tet) (σ : X.Tet → Perm (Fin 4)) :
    Prop where
  /-- The orientations agree. -/
  sign_eq : ∀ t, Y.sign (e t) = Perm.sign (σ t) * X.sign t
  /-- The same sides are glued. -/
  partner_eq : ∀ s, Y.partner (e s.1, σ s.1 s.2) =
    (e (X.partner s).1, σ (X.partner s).1 (X.partner s).2)
  /-- The gluing maps agree. -/
  sidePerm_eq : ∀ s, sidePerm (σ (X.partner s).1) (X.partner s).2 = sidePerm (σ s.1) s.2

variable {X Y : OrderedTriangulation} {e : X.Tet ≃ Y.Tet} {σ : X.Tet → Perm (Fin 4)}

theorem orientedAmplitude_congr {b : ℂ} {ε : ℤˣ} {A A' G G' : Fin 4 → Fin 4 → ℝ}
    (hA : ∀ i j, i ≠ j → A i j = A' i j) (hG : ∀ i j, i ≠ j → G i j = G' i j) :
    orientedAmplitude b ε A G = orientedAmplitude b ε A' G' := by
  have h : (fun i => G i ∘ i.succAbove) = fun i => G' i ∘ i.succAbove :=
    funext fun i => funext fun j => hG _ _ (Fin.succAbove_ne _ _).symm
  rw [orientedAmplitude, orientedAmplitude, hA 0 1 (by decide), hA 1 2 (by decide), h]

theorem pairIndex_apply : ∀ (p : Perm (Fin 4)) (i j : Fin 4), i ≠ j →
    pairIndex (p i) (p j) = relabelType p (pairIndex i j) := by
  decide +kernel

theorem isAngle_edgeAngle {a : Fin 3 → ℝ} (h0 : ∀ j, 0 < a j) (h1 : ∑ j, a j = π) :
    IsAngle (edgeAngle a) := by
  have key : ∀ i j k l : Fin 4, [i, j, k, l].Nodup → pairIndex i j = pairIndex j i ∧
      pairIndex i j = pairIndex k l ∧ pairIndex i j ≠ pairIndex i k ∧
        pairIndex i j ≠ pairIndex i l ∧ pairIndex i k ≠ pairIndex i l := by
    decide
  intro i j k l h
  obtain ⟨h2, h3, h4, h5, h6⟩ := key i j k l h
  refine ⟨div_pos (h0 _) Real.pi_pos, by rw [edgeAngle, h2, edgeAngle],
    by rw [edgeAngle, h3, edgeAngle], ?_⟩
  rw [edgeAngle, edgeAngle, edgeAngle, ← add_div, ← add_div,
    TuraevViro.GluedTetrahedra.sum_fin_three_of_ne a h4 h5 h6, h1, div_self Real.pi_ne_zero]

namespace IsReordering

variable (h : IsReordering X Y e σ)

/-- The faces do not depend on the orders. -/
def faceEquiv : X.Face ≃ Y.Face :=
  Quot.congr (e.prodShear σ) fun s s' => by
    have h1 : Y.partner (e.prodShear σ s) = e.prodShear σ (X.partner s) := h.partner_eq s
    rw [h1, EmbeddingLike.apply_eq_iff_eq]

/-- The permutation of the vertices of a face. -/
def facePerm : X.Face → Perm (Fin 3) :=
  Quot.lift (fun s => sidePerm (σ s.1) s.2) fun s s' (hs : X.partner s = s') => by
    rw [← hs, h.sidePerm_eq]

/-- The numbers at the edges of the faces with the other orders. -/
def relabelStates : (X.Face → Fin 3 → ℝ) ≃ᵐ (Y.Face → Fin 3 → ℝ) :=
  (MeasurableEquiv.piCongrRight fun f =>
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) (h.facePerm f)).trans
      (MeasurableEquiv.piCongrLeft (fun _ => Fin 3 → ℝ) h.faceEquiv)

theorem relabelStates_apply (g : X.Face → Fin 3 → ℝ) (f : X.Face) (j : Fin 3) :
    h.relabelStates g (h.faceEquiv f) (h.facePerm f j) = g f j := by
  change MeasurableEquiv.piCongrLeft (fun _ => Fin 3 → ℝ) h.faceEquiv _ (h.faceEquiv f) _ = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (h.facePerm f) (g f) j

theorem measurePreserving_relabelStates : MeasurePreserving h.relabelStates volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => Fin 3 → ℝ) h.faceEquiv).comp
    (volume_preserving_pi fun f => volume_measurePreserving_piCongrLeft (fun _ => ℝ) (h.facePerm f))

include h

/-- The state integral with coherent states does not depend on the orders. -/
theorem stateSum_eq {b : ℂ} (hb : IsParameter b) {α : X.Shape} {β : Y.Shape}
    (hα : ∀ t j, β.angle (e t) (relabelType (σ t) j) = α.angle t j) (κ : ℝ) :
    stateSum β b κ = stateSum α b κ := by
  rw [stateSum, ← h.measurePreserving_relabelStates.integral_comp' _, stateSum]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have h1 : ∑ f, ∑ j, h.relabelStates g f j ^ 2 = ∑ f, ∑ j, g f j ^ 2 := by
    rw [← h.faceEquiv.sum_comp]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Equiv.sum_comp (h.facePerm f)]
    simp only [h.relabelStates_apply]
  simp only
  rw [h1, ← e.prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [h.sign_eq, ← orientedAmplitude_perm hb (σ t) (X.sign t)
    (isAngle_edgeAngle (α.angle_pos t) (α.sum_angle t))]
  refine orientedAmplitude_congr (fun i j hij => ?_) fun i j hij => ?_
  · obtain ⟨i, rfl⟩ := (σ t).surjective i
    obtain ⟨j, rfl⟩ := (σ t).surjective j
    rw [Perm.inv_def, symm_apply_apply, symm_apply_apply, edgeAngle, edgeAngle,
      pairIndex_apply _ _ _ fun hij' => hij (congrArg _ hij'), hα]
  · obtain ⟨i, rfl⟩ := (σ t).surjective i
    obtain ⟨j, rfl⟩ := (σ t).surjective j
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq fun hij' : j = i => hij (congrArg _ hij'.symm)
    rw [Perm.inv_def, symm_apply_apply, symm_apply_apply, ← succAbove_sidePerm,
      Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    exact h.relabelStates_apply g (X.face t i) k

theorem isClosed_iff : Y.IsClosed ↔ X.IsClosed := by
  refine ⟨fun hY s hs => hY (e.prodShear σ s) ?_, fun hX s => ?_⟩
  · exact (h.partner_eq s).trans (by rw [hs]; rfl)
  · obtain ⟨s, rfl⟩ := (e.prodShear σ).surjective s
    exact fun hs => hX s ((e.prodShear σ).injective ((h.partner_eq s).symm.trans hs))

/-- Rigidity does not depend on the orders. -/
theorem isRigid (hX : X.IsRigid) : Y.IsRigid := by
  rw [isRigid_iff_forall_isHeight] at hX ⊢
  intro k hk t i j
  obtain ⟨t, rfl⟩ := e.surjective t
  obtain ⟨i, rfl⟩ := (σ t).surjective i
  obtain ⟨j, rfl⟩ := (σ t).surjective j
  refine hX (fun t i => k (e t) (σ t i)) (fun s => ?_) t i j
  obtain ⟨h1, h2⟩ := hk (e s.1, σ s.1 s.2)
  refine ⟨fun j l => ?_, fun hs j l => ?_⟩
  · have h3 := h1 (sidePerm (σ s.1) s.2 j) (sidePerm (σ s.1) s.2 l)
    rw [h.partner_eq, ← h.sidePerm_eq] at h3
    simp only [succAbove_sidePerm] at h3
    rw [h.sidePerm_eq, succAbove_sidePerm, succAbove_sidePerm] at h3
    exact h3
  · have h3 := h2 (by rw [h.partner_eq, hs]) (sidePerm (σ s.1) s.2 j) (sidePerm (σ s.1) s.2 l)
    simp only [succAbove_sidePerm] at h3
    exact h3

/-- **The partition value does not depend on the orders of the vertices.** -/
theorem hasPartitionValue_iff (hX : X.IsRigid) {α : X.Shape} {β : Y.Shape}
    (hα : ∀ t j, β.angle (e t) (relabelType (σ t) j) = α.angle t j) {b z : ℂ} :
    α.HasPartitionValue b z ↔ β.HasPartitionValue b z := by
  by_cases hc : X.IsClosed ∧ IsParameter b
  swap
  · exact iff_of_false (fun hz => hc ⟨hz.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩)
      fun hz => hc ⟨h.isClosed_iff.1 hz.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩
  obtain ⟨hc, hb⟩ := hc
  have hQ : 0 < 2 * QuantisationTheory.FiveTwo.halfWidth b := mul_pos two_pos hb.halfWidth_pos
  have hY := h.isRigid hX
  obtain ⟨φ, hφ⟩ := exists_schwartzMap_eq_one hc
  obtain ⟨ψ, hψ⟩ := exists_schwartzMap_eq_one (h.isClosed_iff.2 hc)
  have h1 := tendsto_stateSum hb hc hX.isNondegenerate α φ hφ
  have h2 := tendsto_stateSum hb (h.isClosed_iff.2 hc) hY.isNondegenerate β ψ hψ
  simp only [h.stateSum_eq hb hα, ← Fintype.card_congr h.faceEquiv] at h2
  rw [Shape.hasPartitionValue_iff hX hc hQ hb.add_inv_eq hφ,
    Shape.hasPartitionValue_iff hY (h.isClosed_iff.2 hc) hQ hb.add_inv_eq hψ,
    tendsto_nhds_unique h1 h2]

end IsReordering

end RefinedNotions.VertexOrders

end
