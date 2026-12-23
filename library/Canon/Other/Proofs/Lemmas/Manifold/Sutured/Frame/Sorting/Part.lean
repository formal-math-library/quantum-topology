import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Body
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Sorting.Collar

/-!
# Collared parts between discs and their judgement

A collared part is a part between discs with the body above a level `δ` of the weight and flows of
the collar below `δ / 2` that keep the sheet. The band of the body retracts onto it. The sheet
lowers the part when the retraction keeps it and a class of the body dies on each component off
it; the part is kept when the sheet misses the body and, of the components of the band off it,
only the one of the body has tracks ending at a certain point of its edge.

## Main definitions

* `Canon.Sutured.Piece.IsCollaredPart`, `Canon.Sutured.IsBandRetraction`
* `Canon.Sutured.IsLoweredPart`, `Canon.Sutured.IsKeptPart`

## Main results

* `Canon.Sutured.Piece.IsCollaredPart.exists_pushToBand`
* `Canon.Sutured.Piece.IsCollaredPart.mem_component_band`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {ψ φ : N → ℂ} {g k : N → ℝ} {δ : ℝ}

/-- The part that `g` cuts off, the body above the level `δ` of the weight in it with classes from
the piece, and flows raising the weight up to `δ / 2` that keep the sheet. -/
structure Piece.IsCollaredPart (P : Piece N) (ψ φ : N → ℂ) (g k : N → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  cutsOffPart : P.CutsOffPart ψ g
  isBody : P.IsBody k
  band_eq : {x | -(δ / 2) ≤ k x} =
    {x | (0 < P.height x ∧ 0 < g x) ∧ δ / 2 ≤ Piece.cutGauge ψ x * P.height x}
  eq_weight : ∀ x, (0 < P.height x ∧ 0 < g x) → δ / 3 ≤ Piece.cutGauge ψ x * P.height x →
    k x = Piece.cutGauge ψ x * P.height x - δ
  exists_class : ∀ c : N → Circle, ContinuousOn c {x | 0 ≤ k x} →
    ∃ G : N → Circle, ContinuousOn G P.side ∧ HasLiftOn (fun x => G x / c x) {x | 0 ≤ k x}
  exists_flow : ∀ a ∈ Ioc 0 (δ / 2), ∃ Φ : ℝ → N → N,
    (Continuous fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
    ∀ x, Piece.cutGauge ψ x * P.height x ∈ Icc a (δ / 2) →
      ∀ t ∈ Icc (a - Piece.cutGauge ψ x * P.height x) (δ / 2 - Piece.cutGauge ψ x * P.height x),
        Piece.cutGauge ψ (Φ t x) * P.height (Φ t x) = Piece.cutGauge ψ x * P.height x + t ∧
          (φ (Φ t x) = 1 ↔ φ x = 1)

/-- A deformation of the band `-a ≤ k` within itself onto the body, which stays fixed. -/
structure IsBandRetraction (k : N → ℝ) (a : ℝ) (H : ℝ × N → N) : Prop where
  continuousOn : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ {x | -a ≤ k x})
  mapsTo : MapsTo H (Icc (0 : ℝ) 1 ×ˢ {x | -a ≤ k x}) {x | -a ≤ k x}
  zero : ∀ x, -a ≤ k x → H (0, x) = x
  nonneg : ∀ x, -a ≤ k x → 0 ≤ k (H (1, x))
  eq_zero : ∀ x, -a ≤ k x → k x ≤ 0 → k (H (1, x)) = 0
  fixed : ∀ x, 0 ≤ k x → ∀ t ∈ Icc (0 : ℝ) 1, H (t, x) = x

/-- The sheet is kept by a retraction of the band, and on each component of the body off it some
class of the body dies. -/
def IsLoweredPart (φ : N → ℂ) (k : N → ℝ) (a : ℝ) : Prop :=
  (∃ H, IsBandRetraction k a H ∧
    ∀ x, -a ≤ k x → ∀ t ∈ Icc (0 : ℝ) 1, φ (H (t, x)) = 1 ↔ φ x = 1) ∧
    ∀ x, 0 ≤ k x → φ x ≠ 1 → IsLowered k (connectedComponentIn {y | 0 ≤ k y ∧ φ y ≠ 1} x)

/-- The sheet misses the body. By a retraction of the band one of the components off the sheet
stays off it and all others miss a point `y` of the edge. -/
def IsKeptPart (φ : N → ℂ) (k : N → ℝ) (a : ℝ) : Prop :=
  (∀ x, 0 ≤ k x → φ x ≠ 1) ∧ ∃ (H : ℝ × N → N) (y : N), k y = 0 ∧ IsBandRetraction k a H ∧
    ∀ x, -a ≤ k x → φ x ≠ 1 →
      let E := connectedComponentIn {z | -a ≤ k z ∧ φ z ≠ 1} y
      (x ∈ E → ∀ t ∈ Icc (0 : ℝ) 1, φ (H (t, x)) ≠ 1) ∧ (x ∉ E → H (1, x) ≠ y)

namespace Piece.IsCollaredPart

variable (h : P.IsCollaredPart ψ φ g k δ) (hψ : P.IsDiscSystem ψ)
include h hψ

omit hψ in
/-- The part is open. -/
theorem isOpen_part : IsOpen {x | 0 < P.height x ∧ 0 < g x} :=
  (isOpen_lt continuous_const P.continuous_height).inter
    (isOpen_lt continuous_const h.cutsOffPart.contMDiff.continuous)

omit hψ in
/-- The weight is positive on the part. -/
theorem weight_pos {x : N} (hx : 0 < P.height x ∧ 0 < g x) :
    0 < cutGauge ψ x * P.height x :=
  mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 (h.cutsOffPart.ne_one x hx.1 hx.2))) hx.1

/-- Compact sets of the part are pushed into the band along the sheet. -/
theorem exists_pushToBand {X : Set N} (hX : IsCompact X)
    (hXV : ∀ x ∈ X, 0 < P.height x ∧ 0 < g x) :
    ∃ H : ℝ × N → N, Continuous H ∧ ∀ x ∈ X, H (0, x) = x ∧ -(δ / 2) ≤ k (H (1, x)) ∧
      (k x ≤ 0 → k (H (1, x)) ≤ 0) ∧ (-(δ / 2) ≤ k x → ∀ t, H (t, x) = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (0 < P.height (H (t, x)) ∧ 0 < g (H (t, x))) ∧
        (φ (H (t, x)) = 1 ↔ φ x = 1) := by
  have hd : 0 < δ / 2 := by linarith [h.pos]
  obtain ⟨m, hm, hmle⟩ := hX.exists_forall_le' (a := (0 : ℝ))
    (((contMDiff_cutGauge hψ.contMDiff).continuous).mul P.continuous_height).continuousOn
    fun x hx => h.weight_pos (hXV x hx)
  have ha : min m (δ / 2) ∈ Ioc 0 (δ / 2) := ⟨lt_min hm hd, min_le_right _ _⟩
  obtain ⟨Φ, hΦ, hΦ0, hmove⟩ := h.exists_flow _ ha
  obtain ⟨H, hH, hpush⟩ := h.cutsOffPart.exists_collarPush hψ ha hΦ hΦ0 fun x _ => hmove x
  refine ⟨H, hH, fun x hx => ?_⟩
  obtain ⟨h0, h1, heq, hfix, ht⟩ := hpush x (hXV x hx) ((min_le_left _ _).trans (hmle x hx))
  have hV := (ht 1 (right_mem_Icc.2 zero_le_one)).1
  have hband : -(δ / 2) ≤ k (H (1, x)) := h.band_eq.ge ⟨hV, h1⟩
  refine ⟨h0, hband, fun hk => ?_, fun hk t => hfix (h.band_eq.le hk).2 t,
    fun t ht' => ⟨(ht t ht').1, (ht t ht').2.2⟩⟩
  rcases le_or_gt (Piece.cutGauge ψ x * P.height x) (δ / 2) with hle | hlt
  · rw [h.eq_weight _ hV (by linarith [heq hle, h.pos]), heq hle]
    linarith
  · rwa [hfix hlt.le 1]

/-- Points of the band joined in the part off the sheet are joined in the band off it. -/
theorem mem_component_band [T2Space N] (hφ : Continuous φ) {x z : N} (hx : -(δ / 2) ≤ k x)
    (hxφ : φ x ≠ 1) (hz : -(δ / 2) ≤ k z)
    (hzx : z ∈ connectedComponentIn {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1} x) :
    z ∈ connectedComponentIn {y | -(δ / 2) ≤ k y ∧ φ y ≠ 1} x := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  set U : Set N := {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1}
  have hxU : x ∈ U := ⟨(h.band_eq.le hx).1, hxφ⟩
  have hU : IsOpen U := h.isOpen_part.inter (isOpen_ne_fun hφ continuous_const)
  have hpath : IsPathConnected (connectedComponentIn U x) :=
    (hU.connectedComponentIn).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hxU)
  obtain ⟨γ, hγ⟩ := hpath.joinedIn x (mem_connectedComponentIn hxU) z hzx
  have hγU : ∀ t, γ t ∈ U := fun t => connectedComponentIn_subset _ _ (hγ t)
  obtain ⟨H, hH, hpush⟩ := h.exists_pushToBand hψ (isCompact_range γ.continuous)
    (forall_mem_range.2 fun t => (hγU t).1)
  have hsub : range (fun t => H (1, γ t)) ⊆ {y | -(δ / 2) ≤ k y ∧ φ y ≠ 1} := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨-, h1, -, -, ht⟩ := hpush (γ t) (mem_range_self t)
    exact ⟨h1, fun he => (hγU t).2 ((ht 1 (right_mem_Icc.2 zero_le_one)).2.1 he)⟩
  refine (isPreconnected_range (by fun_prop)).subset_connectedComponentIn ⟨0, ?_⟩ hsub ⟨1, ?_⟩
  · simp only [γ.source]
    exact (hpush x ⟨0, γ.source⟩).2.2.2.1 hx 1
  · simp only [γ.target]
    exact (hpush z ⟨1, γ.target⟩).2.2.2.1 hz 1

end Piece.IsCollaredPart

end Canon.Sutured

end
