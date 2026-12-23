/-
The integrals of the slices of a family as sums over pieces.
-/
import Canon.Lemmas.Manifold3.KKT.Families.Slice
import Canon.Lemmas.Manifold3.KKT.Stokes.FamilyPiece
import Canon.Lemmas.Manifold3.KKT.Stokes.LocalStokes
import Canon.Lemmas.Manifold3.KKT.Transfer.Partition
import Canon.Lemmas.Manifold3.KKT.Universality.RegionForm

/-!
# The integrals of the slices of a family

In the coordinates of a piece the density of a graph in a slice of a family is a multiple of the
product of the forms of the piece.  So every slice of a family has an integral for every graph
without loops, the sum over finitely many weighted pieces.

## Main definitions

* `Manifold3.KKT.pieceWeight`: a weight on configurations in the coordinates of a piece.

## Main results

* `Manifold3.KKT.configurationDensity_slice_pieceMap`
* `Manifold3.KKT.isIntegralOverConfigurations_slice_iff`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Manifold Jacobi Jacobi.PointClusters Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

open Jacobi.Diagram (IsIntegralOverConfigurations configurationDensity edgeWedge slotVector)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {z : Fin m → M} {φ : (Fin m → M) → ℝ}

/-- A weight on configurations in the coordinates of a piece, zero outside the piece. -/
def pieceWeight (e : E3 → M) (z : Fin m → M) (ε : ℝ) (φ : (Fin m → M) → ℝ) :
    (Fin m → E3) → ℝ :=
  (pieceBox e z ε).indicator fun w => φ (pieceMap e z w)

omit [IsManifold (𝓡 3) ∞ M] in
theorem pieceWeight_of_mem {w : Fin m → E3} (hw : w ∈ pieceBox e z ε) :
    pieceWeight e z ε φ w = φ (pieceMap e z w) :=
  indicator_of_mem hw _

/-- The weight `φ` is carried by a compact subset of the piece. -/
def IsPieceSupported (e : E3 → M) (z : Fin m → M) (ε : ℝ) (φ : (Fin m → M) → ℝ) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ pieceBox e z ε ∧ ∀ x, x ∉ pieceMap e z '' K → φ x = 0

omit [IsManifold (𝓡 3) ∞ M] in
theorem IsPieceSupported.eq_zero (hK : IsPieceSupported e z ε φ) {x : Fin m → M}
    (hx : x ∉ pieceMap e z '' pieceBox e z ε) : φ x = 0 := by
  obtain ⟨K, -, hKB, h0⟩ := hK
  exact h0 x fun h => hx (image_mono hKB h)

section Weight

variable (he : IsEndParametrisation o e) (hr : r ≤ 1) (hε : IsRadius e r z ε)
  (hφ : IsSmoothOnTuples φ) (hK : IsPieceSupported e z ε φ)
include he hr hε hK

theorem tsupport_pieceWeight : IsCompact (tsupport (pieceWeight e z ε φ)) ∧
    tsupport (pieceWeight e z ε φ) ⊆ pieceBox e z ε := by
  obtain ⟨K, hKc, hKB, h0⟩ := hK
  have hsub : tsupport (pieceWeight e z ε φ) ⊆ K := closure_minimal (fun w hw => by
    by_contra hwK
    refine hw ?_
    by_cases hwB : w ∈ pieceBox e z ε
    · rw [pieceWeight_of_mem hwB]
      refine h0 _ ?_
      rintro ⟨w', hw', heq⟩
      exact hwK (injOn_pieceMap he hr hε (hKB hw') hwB heq ▸ hw')
    · exact indicator_of_notMem hwB _) hKc.isClosed
  exact ⟨hKc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hKB⟩

theorem hasCompactSupport_pieceWeight : HasCompactSupport (pieceWeight e z ε φ) :=
  (tsupport_pieceWeight he hr hε hK).1

include hφ in
/-- The weight in the coordinates of the piece is smooth. -/
theorem contDiff_pieceWeight : ContDiff ℝ ∞ (pieceWeight e z ε φ) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w ∈ tsupport (pieceWeight e z ε φ)
  · have hwB := (tsupport_pieceWeight he hr hε hK).2 hw
    refine (hφ.contDiffAt_pieceMap he hr hε hwB).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_pieceBox e z ε).mem_nhds hwB] with x hx
    exact pieceWeight_of_mem hx
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 hw)

end Weight

/-- The derivative of one point of a piece. -/
theorem mfderiv_pieceMap_apply (he : IsEndParametrisation o e) (hr : r ≤ 1)
    (hε : IsRadius e r z ε) {w : Fin m → E3}
    (hw : ∀ v, w v ∈ Metric.closedBall (placeCentre e (z v)) ε) (a : Fin m) (v : Fin m → E3) :
    mfderiv 𝓘(ℝ, Fin m → E3) (𝓡 3) (fun x => pieceMap e z x a) w v =
      mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z a)) (w a) (v a) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z a)) (w a) :=
    (contMDiffAt_placeMap_ball he hr hε a (hw a)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin m → E3) 𝓘(ℝ, E3) (fun x : Fin m → E3 => x a) w :=
    (differentiableAt_apply a w).mdifferentiableAt
  rw [show (fun x : Fin m → E3 => pieceMap e z x a) = placeMap e (z a) ∘ fun x => x a from rfl,
    mfderiv_comp w h1 h2, mfderiv_eq_fderiv, (hasFDerivAt_apply a w).fderiv]
  rfl

/-- The derivative of one point of a piece along the motion of a slot is its frame vector, in the
factor of the point of the slot. -/
theorem mfderiv_pieceMap_screenVector (he : IsEndParametrisation o e) (hr : r ≤ 1)
    (hε : IsRadius e r z ε) {w : Fin m → E3}
    (hw : ∀ v, w v ∈ Metric.closedBall (placeCentre e (z v)) ε) (a : Fin m) (c : Fin m × Fin 3) :
    mfderiv 𝓘(ℝ, Fin m → E3) (𝓡 3) (fun x => pieceMap e z x a) w (screenVector c) =
      slotVector a (pieceFrame e z w) c := by
  rw [mfderiv_pieceMap_apply he hr hε hw, slotVector, screenVector]
  by_cases h : c.1 = a
  · subst h
    rw [if_pos rfl, Pi.single_eq_same]
    rfl
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]
    exact map_zero _

variable [T2Space M]

section Slice

variable (hΩ : IsFamily o e r τ B Ω) (hε : IsRadius e r z ε) {D : Diagram (Fin m) Empty}
include hΩ hε

omit [T2Space M] in
/-- **The density of a slice in the coordinates of a piece.** -/
theorem configurationDensity_slice_pieceMap (u : ℝ) {w : Fin m → E3}
    (hw : w ∈ pieceBox e z ε) :
    D.configurationDensity (slice Ω u) (pieceMap e z w) (pieceFrame e z w) =
      ((2 : ℝ) ^ D.tailSlots.card)⁻¹ *
        sliceDensity (slotPair_involutive D) (mem_tailSlots_iff D) (pieceForms Ω e z D) (u, w) := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hball := mem_closedBall_of_mem_pieceBox hw
  have hd : ∀ a : Fin m, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3)
      (fun x : Fin m → E3 => pieceMap e z x a) w := fun a =>
    ((contMDiffAt_placeMap_ball he hr hε a (hball a)).comp w
      (contDiff_apply ℝ E3 a).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  simp only [configurationDensity, edgeWedge, sliceDensity, edgeForm_apply, formsAt_apply,
    pieceForms, twoFormBilin_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (Finset.prod_congr rfl fun h _ => ?_))
  rw [slice_apply]
  unfold familyPull Manifold.pullback
  erw [mfderiv_parameterPair (w := ((u, w) : ℝ × (Fin m → E3))) (hd h.1)
    (hd (D.slotPair h).1)]
  refine congrArg (Ω (u, pieceMap e z w h.1, pieceMap e z w (D.slotPair h).1))
    (funext fun i => ?_)
  have hv := mfderiv_pieceMap_screenVector he hr hε hball
  fin_cases i <;>
    exact Prod.ext rfl (Prod.ext (hv h.1 _).symm (hv (D.slotPair h).1 _).symm)

variable (hε2 : ε ≤ 1 / 2) (hφ : IsSmoothOnTuples φ) (hK : IsPieceSupported e z ε φ)

omit [T2Space M] in
include hε2 hK in
/-- The points of one cluster of the support of a weight are at distance at most one. -/
theorem diam_pieceWeight : ∀ w ∈ tsupport (pieceWeight e z ε φ), ∀ a b : Option (Fin m),
    place e z a = place e z b → ‖a.elim 0 w - b.elim 0 w‖ ≤ 1 := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  intro w hw a b hab
  have hmem : ∀ c : Option (Fin m),
      c.elim 0 w ∈ Metric.closedBall (placeCentre e (place e z c)) ε := by
    rintro (_ | v)
    · rw [show place e z none = e 0 from rfl, placeCentre_infinity]
      exact Metric.mem_closedBall_self hε.pos.le
    · exact mem_closedBall_of_mem_pieceBox ((tsupport_pieceWeight he hr hε hK).2 hw) v
  have ha := Metric.mem_closedBall.1 (hmem a)
  have hb := Metric.mem_closedBall.1 (hmem b)
  rw [hab] at ha
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (a.elim 0 w) (b.elim 0 w) (placeCentre e (place e z b))]

variable (hD : D.HasNoLoop)
include hD

/-- The forms of the piece have one derivative at its separated configurations. -/
theorem contDiffAt_one_pieceForms : ∀ h ∈ D.tailSlots, ∀ t, ∀ x ∈ pieceBox e z ε,
    x ∈ separatedSet (place e z) → ContDiffAt ℝ 1 (pieceForms Ω e z D h) (t, x) :=
  fun h _ t x hx hs => (contDiffAt_pieceForms hΩ hε (fun _ _ => Iff.rfl) hD
    (mem_closedBall_of_mem_pieceBox hx) hs t h).of_le (by simp)

/-- The forms of a piece are bounded on the trees of the support of a weight. -/
theorem isTreeBounded_pieceWeight (hK : IsPieceSupported e z ε φ) {I : Set ℝ} (hI : IsCompact I) :
    IsTreeBounded (place e z) D.tailSlots (pieceForms Ω e z D) I
      (tsupport (pieceWeight e z ε φ)) := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  exact isTreeBounded_pieceForms hΩ hε (fun _ _ => Iff.rfl) hD hI fun x hx =>
    mem_closedBall_of_mem_pieceBox ((tsupport_pieceWeight he hr hε hK).2 hx)

include hε2 hφ hK

/-- The weighted product on a piece is integrable, and so is the flux of the weight. -/
theorem integrable_pieceWeight_sliceDensity (t : ℝ) :
    Integrable (fun x => pieceWeight e z ε φ x *
        sliceDensity (slotPair_involutive D) (mem_tailSlots_iff D) (pieceForms Ω e z D) (t, x)) ∧
      Integrable fun x => fluxDensity (slotPair_involutive D) (mem_tailSlots_iff D)
        (pieceForms Ω e z D) (t, x) (fderiv ℝ (pieceWeight e z ε φ) x) := by
  classical
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  exact integrable_sliceDensity (slotPair_involutive D) (mem_tailSlots_iff D) (I := {t})
    ((contDiff_pieceWeight he hr hε hφ hK).of_le (by simp))
    (hasCompactSupport_pieceWeight he hr hε hK) (tsupport_pieceWeight he hr hε hK).2
    (diam_pieceWeight hΩ hε hε2 hK) (contDiffAt_one_pieceForms hΩ hε hD)
    (isTreeBounded_pieceWeight hΩ hε hD hK isCompact_singleton) (mem_singleton t)

/-- The weighted density of a slice on a piece is integrable. -/
theorem integrableOn_weight_slice (u : ℝ) : IntegrableOn (fun w => φ (pieceMap e z w) *
    D.configurationDensity (slice Ω u) (pieceMap e z w) (pieceFrame e z w)) (pieceBox e z ε) := by
  refine IntegrableOn.congr_fun (((integrable_pieceWeight_sliceDensity hΩ hε hε2 hφ hK hD
    u).1.const_mul ((2 : ℝ) ^ D.tailSlots.card)⁻¹).integrableOn (s := pieceBox e z ε)) (fun w hw => ?_)
    (isOpen_pieceBox e z ε).measurableSet
  rw [configurationDensity_slice_pieceMap hΩ hε u hw, pieceWeight_of_mem hw]
  ring

omit [T2Space M] hε2 hφ hK hD in
/-- The integral of the weighted density of a slice over a piece. -/
theorem pieceIntegral_weight_slice (u : ℝ) :
    pieceIntegral o e z ε (fun x v => φ x * D.configurationDensity (slice Ω u) x v) =
      pieceSign o e z * (((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ∫ x, pieceWeight e z ε φ x *
        sliceDensity (slotPair_involutive D) (mem_tailSlots_iff D) (pieceForms Ω e z D)
          (u, x)) := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have h0 : ∀ x ∉ pieceBox e z ε, pieceWeight e z ε φ x * sliceDensity (slotPair_involutive D)
      (mem_tailSlots_iff D) (pieceForms Ω e z D) (u, x) = 0 := fun x hx =>
    mul_eq_zero_of_left (indicator_of_notMem hx _) _
  rw [pieceIntegral, ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine congrArg (pieceSign o e z * ·) ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (isOpen_pieceBox e z ε).measurableSet fun w hw => ?_
  show _ = _
  rw [configurationDensity_slice_pieceMap hΩ hε u hw, pieceWeight_of_mem hw]
  ring

end Slice

section Sum

variable [CompactSpace M] {ι : Type*} [Fintype ι] {z : ι → Fin m → M} {ε : ι → ℝ}
  {ρ : ι → (Fin m → M) → ℝ} (hΩ : IsFamily o e r τ B Ω) (hε : ∀ k, IsRadius e r (z k) (ε k))
  (hε2 : ∀ k, ε k ≤ 1 / 2) (hρ1 : ∀ x, ∑ k, ρ k x = 1) (hρs : ∀ k, IsSmoothOnTuples (ρ k))
  (hρK : ∀ k, IsPieceSupported e (z k) (ε k) (ρ k)) {D : Diagram (Fin m) Empty}
  (hD : D.HasNoLoop)
include hΩ hε hε2 hρ1 hρs hρK hD

/-- **The integral of a slice is the sum over the pieces.** -/
theorem isIntegralOverConfigurations_slice_iff (u s : ℝ) :
    IsIntegralOverConfigurations o (D.configurationDensity (slice Ω u)) s ↔
      s = ∑ k, pieceSign o e (z k) * (((2 : ℝ) ^ D.tailSlots.card)⁻¹ *
        ∫ x, pieceWeight e (z k) (ε k) (ρ k) x * sliceDensity (slotPair_involutive D)
          (mem_tailSlots_iff D) (pieceForms Ω e (z k) D) (u, x)) := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  rw [isIntegralOverConfigurations_iff_sum_pieces he hr hε
    (Diagram.isLinearTopForm_configurationDensity D (slice Ω u)) (fun x _ => hρ1 x)
    (fun k x _ hx => (hρK k).eq_zero hx)
    (fun k => integrableOn_weight_slice hΩ (hε k) (hε2 k) (hρs k) (hρK k) hD u) s,
    Finset.sum_congr rfl fun k _ =>
      pieceIntegral_weight_slice hΩ (hε k) u]

end Sum

end Manifold3.KKT

end
