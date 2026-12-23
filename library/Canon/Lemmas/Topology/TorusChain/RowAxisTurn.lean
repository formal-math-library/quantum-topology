/-
The half turn of a chain of tori about the axis of the row.
-/
import Canon.Lemmas.Topology.TorusChain.PieceLift

/-!
# The half turn about the axis of the row

The map `(z, w) ↦ (z⁻¹, w⁻¹)` of every piece of `StandardSurface.ChainSpace g` agrees on the
necks, so it is a map of the chain; it keeps every torus, is a smooth involution and has
positive Jacobian.
-/

open Set Real Topology Filter Manifold StandardSurface LagrangianTorusModel
open StandardSurface.TorusChain.Atlas StandardSurface.TorusChain.Smooth
open StandardSurface.TorusChain.Orient
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.TorusChain.RowAxisTurn

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

/-- The square of the argument does not change under inversion. -/
theorem arg_inv_sq (z : Circle) :
    Complex.arg ((z⁻¹ : Circle) : ℂ) ^ 2 = Complex.arg (z : ℂ) ^ 2 := by
  rw [Circle.coe_inv, Complex.arg_inv]
  split_ifs with h
  · rw [h]
  · ring

/-- Inversion keeps the distance to `(1, 1)`. -/
theorem distSqOne_inv (p : Circle × Circle) : distSqOne (p.1⁻¹, p.2⁻¹) = distSqOne p := by
  simp only [distSqOne, arg_inv_sq]

/-- Inversion keeps the distance to `(-1, 1)`. -/
theorem distSqNegOne_inv (p : Circle × Circle) :
    distSqNegOne (p.1⁻¹, p.2⁻¹) = distSqNegOne p := by
  have h : (-((p.1⁻¹ : Circle) : ℂ)) = (-(p.1 : ℂ))⁻¹ := by rw [Circle.coe_inv, inv_neg]
  simp only [distSqNegOne, arg_inv_sq, h, Complex.arg_inv]
  split_ifs with h'
  · rw [h']
  · ring

/-- The inverse angles of a point of a piece. -/
def invPiece {g : ℕ} (a : ChainPiece g) : ChainPiece g :=
  ⟨(a.1.1, (a.1.2.1⁻¹, a.1.2.2⁻¹)), by
    have h := a.2
    cases g with
    | zero =>
      by_cases hk : a.1.1.val = 0
      · simp only [chainRegion, hk, ↓reduceIte, mem_ofPred_eq, distSqOne_inv] at h ⊢
        exact h
      · simp only [chainRegion, hk, ↓reduceIte, mem_ofPred_eq, distSqNegOne_inv] at h ⊢
        exact h
    | succ g =>
      exact ⟨fun hk => (distSqOne_inv _).symm ▸ h.1 hk,
        fun hk => (distSqNegOne_inv _).symm ▸ h.2 hk⟩⟩

/-- A neck pair goes to a neck pair. -/
theorem neck_invPiece {g : ℕ} {a b : ChainPiece g} (h : Neck g a b) :
    Neck g (invPiece a) (invPiece b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, (distSqOne_inv _).symm ▸ h2, (distSqOne_inv _).symm ▸ h3, ?_⟩
  change (b.1.2.1⁻¹, b.1.2.2⁻¹) = neckMap (a.1.2.1⁻¹, a.1.2.2⁻¹)
  have hne : ∀ z : Circle, Complex.arg (z : ℂ) ^ 2 < 1 → Complex.arg (z : ℂ) ≠ π := by
    intro z hz h'
    rw [h'] at hz
    nlinarith [pi_gt_three]
  have h3' : Complex.arg (a.1.2.1 : ℂ) ^ 2 + Complex.arg (a.1.2.2 : ℂ) ^ 2 < 1 := h3
  have e : ∀ z : Circle, Complex.arg (z : ℂ) ^ 2 < 1 →
      Complex.arg ((z⁻¹ : Circle) : ℂ) = -Complex.arg (z : ℂ) := by
    intro z hz
    rw [Circle.coe_inv, Complex.arg_inv, if_neg (hne z hz)]
  rw [h4, neckMap, neckMap, distSqOne_inv,
    e _ (by nlinarith [sq_nonneg (Complex.arg (a.1.2.2 : ℂ))]),
    e _ (by nlinarith [sq_nonneg (Complex.arg (a.1.2.1 : ℂ))])]
  refine Prod.ext ?_ ?_
  · simp only [← Circle.exp_neg]
    rw [← Circle.periodic_exp (-(π - _))]
    congr 1
    ring
  · simp only [← Circle.exp_neg]
    congr 1
    ring

/-- The half turn about the axis of the row. -/
def axisMap (g : ℕ) : ChainSpace g → ChainSpace g :=
  Quot.lift (fun a => Quot.mk (Neck g) (invPiece a))
    fun _ _ h => Quot.sound (neck_invPiece h)

/-- It is an involution. -/
theorem axisMap_axisMap {g : ℕ} (x : ChainSpace g) : axisMap g (axisMap g x) = x := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  exact congrArg (Quot.mk _) (Subtype.ext
    (Prod.ext rfl (Prod.ext (inv_inv a.1.2.1) (inv_inv a.1.2.2))))

/-- The inverse angles on the flat torus. -/
def invY : Y2 → Y2 := fun y => toY2 ((toY2.symm y).1⁻¹, (toY2.symm y).2⁻¹)

/-- Its lift is `u ↦ -u`. -/
theorem invY_proj (u : EuclideanSpace ℝ (Fin 2)) :
    invY (proj u) = proj ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) u + 0) := by
  have h : ang ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) u + 0) =
      (-(ang u).1, -(ang u).2) := by
    simp only [ang, add_zero, neg_apply, ContinuousLinearMap.coe_id', id_eq,
      PiLp.neg_apply]
    exact Prod.ext (by ring) (by ring)
  simp only [invY, toY2_symm_proj, ← Circle.exp_neg]
  rw [show -(ang u).1 = (-(ang u).1, -(ang u).2).1 from rfl,
    show -(ang u).2 = (-(ang u).1, -(ang u).2).2 from rfl, ← h, ← toY2_symm_proj,
    Homeomorph.apply_symm_apply]

/-- In a piece it is `invY` followed by the same piece. -/
theorem axisMap_eq {g : ℕ} (k : Idx g) {x : ChainSpace g} (hx : x ∈ (P k).source) :
    invY (P k x) ∈ (P k).target ∧ axisMap g x = (P k).symm (invY (P k x)) := by
  obtain ⟨⟨p, hp⟩, rfl⟩ : x ∈ range (pieceMap g k.1) := (piece_source pieceEmb' k) ▸ hx
  set q := invPiece (g := g) ⟨(k.1, p), hp⟩
  have hs : pieceMap g k.1 ⟨q.1.2, q.2⟩ ∈ (P k).source := by
    rw [piece_source]
    exact ⟨_, rfl⟩
  have e : P k (pieceMap g k.1 ⟨q.1.2, q.2⟩) = invY (P k (pieceMap g k.1 ⟨p, hp⟩)) := by
    rw [piece_apply, piece_apply, invY, Homeomorph.symm_apply_apply]
    rfl
  refine ⟨e ▸ (P k).map_source hs, ?_⟩
  rw [← e, (P k).left_inv hs]
  rfl

/-- It is smooth. -/
theorem contMDiff_axisMap (g : ℕ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (axisMap g) :=
  PieceLift.contMDiff_of_lift id invY _ 0 invY_proj fun k _ hx => axisMap_eq k hx

/-- The half turn about the axis of the row as a diffeomorphism. -/
def axisDiffeo (g : ℕ) : ChainSpace g ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ ChainSpace g where
  toFun := axisMap g
  invFun := axisMap g
  left_inv := axisMap_axisMap
  right_inv := axisMap_axisMap
  contMDiff_toFun := contMDiff_axisMap g
  contMDiff_invFun := contMDiff_axisMap g

/-- It has positive Jacobian: the lift is the point reflection of a plane. -/
theorem preservesAt_axisMap {g : ℕ} (x : ChainSpace g) :
    (chartOrientation g).PreservesAt (chartOrientation g) (axisMap g) x :=
  PieceLift.preservesAt_of_lift id invY _ 0 invY_proj (fun k _ hx => axisMap_eq k hx)
    (by
      rw [ContinuousLinearMap.toLinearMap_neg, ← neg_one_smul ℝ (ContinuousLinearMap.toLinearMap _),
        LinearMap.det_smul, finrank_euclideanSpace_fin]
      simp) x

end StandardSurface.TorusChain.RowAxisTurn
