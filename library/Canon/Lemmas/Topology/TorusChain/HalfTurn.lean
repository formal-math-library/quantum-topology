import Canon.Lemmas.Topology.TorusChain.PieceLift

/-!
# The half turn of a chain of tori

The map of `StandardSurface.ChainSpace g` that reverses the order of the pieces and adds `π` to
the first angle is well defined, is a smooth involution and has positive Jacobian.
-/

open Set Real Topology Filter Manifold StandardSurface LagrangianTorusModel
open StandardSurface.TorusChain.Atlas StandardSurface.TorusChain.Smooth
open StandardSurface.TorusChain.Orient
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.TorusChain.HalfTurn

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

/-- Half a turn of the first angle: `(z, w) ↦ (-z, w)`. -/
def flip (p : Circle × Circle) : Circle × Circle :=
  (Circle.exp π * p.1, p.2)

/-- The first coordinate of `flip p` is the negative of that of `p`. -/
theorem coe_flip_fst (p : Circle × Circle) : ((flip p).1 : ℂ) = -(p.1 : ℂ) := by
  simp [flip, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- Turning twice changes nothing. -/
theorem flip_flip (p : Circle × Circle) : flip (flip p) = p :=
  Prod.ext (Circle.ext (by rw [coe_flip_fst, coe_flip_fst, neg_neg])) rfl

/-- The half turn exchanges the centres `(1, 1)` and `(-1, 1)` of the two discs. -/
theorem distSqOne_flip (p : Circle × Circle) : distSqOne (flip p) = distSqNegOne p := by
  rw [distSqOne, distSqNegOne, coe_flip_fst]
  rfl

/-- The half turn exchanges the centres `(-1, 1)` and `(1, 1)` of the two discs. -/
theorem distSqNegOne_flip (p : Circle × Circle) : distSqNegOne (flip p) = distSqOne p := by
  rw [distSqOne, distSqNegOne, coe_flip_fst, neg_neg]
  rfl

/-- The half turn carries a neck pair to a neck pair taken in the other order. -/
theorem neckMap_flip_neckMap {p : Circle × Circle} (hp : Topo.Ann p) :
    neckMap (flip (neckMap p)) = flip p := by
  obtain ⟨c1, c2⟩ := Topo.neckMap_coords hp
  have hr : 0 < distSqOne p := by linarith [hp.1]
  have hd : distSqOne (flip (neckMap p)) = 1 / (16 * distSqOne p) := by
    rw [distSqOne_flip, Topo.distSqNegOne_neckMap hp]
  have a1 : Complex.arg ((flip (neckMap p)).1 : ℂ) =
      -(Complex.arg (p.1 : ℂ) / (4 * distSqOne p)) := by
    rw [coe_flip_fst]
    exact c1
  have a2 : Complex.arg ((flip (neckMap p)).2 : ℂ) =
      Complex.arg (p.2 : ℂ) / (4 * distSqOne p) := c2
  rw [neckMap, hd, a1, a2]
  refine Prod.ext ?_ ?_
  · change Circle.exp _ = Circle.exp π * p.1
    conv_rhs => rw [← Circle.exp_arg p.1, ← Circle.exp_add]
    congr 1
    field_simp
    ring
  · change Circle.exp _ = p.2
    conv_rhs => rw [← Circle.exp_arg p.2]
    congr 1
    field_simp
    ring

/-- The half turn of the region of piece `k` lies in the region of the piece opposite to it. -/
theorem flip_mem {g : ℕ} {k : Fin (chainLength g)} {p : Circle × Circle}
    (hp : p ∈ chainRegion g k) : flip p ∈ chainRegion g k.rev := by
  cases g with
  | zero =>
    have hk := k.isLt
    simp only [chainLength] at hk
    have hr : k.rev.val = 1 - k.val := (Fin.val_rev k).trans (by simp only [chainLength]; omega)
    by_cases h : k.val = 0
    · simp only [chainRegion, h, ↓reduceIte, mem_ofPred_eq] at hp
      simp only [chainRegion, hr, h, Nat.sub_zero, one_ne_zero, ↓reduceIte, mem_ofPred_eq,
        distSqNegOne_flip]
      exact hp
    · simp only [chainRegion, h, ↓reduceIte, mem_ofPred_eq] at hp
      have h0 : 1 - k.val = 0 := by omega
      simp only [chainRegion, hr, h0, ↓reduceIte, mem_ofPred_eq, distSqOne_flip]
      exact hp
  | succ g =>
    have hr : k.rev.val = g - k.val := (Fin.val_rev k).trans (by simp only [chainLength]; omega)
    have hk : k.val < g + 1 := k.isLt
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [distSqOne_flip]
      exact hp.2 (by omega)
    · rw [distSqNegOne_flip]
      exact hp.1 (by omega)

/-- The point of the opposite piece at the turned angles. -/
def flipPiece {g : ℕ} (a : ChainPiece g) : ChainPiece g :=
  ⟨(a.1.1.rev, flip a.1.2), flip_mem a.2⟩

/-- A neck pair turns into a neck pair in the other order. -/
theorem neck_flipPiece {g : ℕ} {a b : ChainPiece g} (h : Neck g a b) :
    Neck g (flipPiece b) (flipPiece a) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hA : Topo.Ann a.1.2 := ⟨h2, h3⟩
  have hb := Topo.annNeg_neckMap hA
  have ha := a.1.1.isLt
  have hb' := b.1.1.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [flipPiece, Fin.val_rev]
    omega
  · change 1 / 16 < distSqOne (flip b.1.2)
    rw [distSqOne_flip, h4]
    exact hb.1
  · change distSqOne (flip b.1.2) < 1
    rw [distSqOne_flip, h4]
    exact hb.2
  · change flip a.1.2 = neckMap (flip b.1.2)
    rw [h4, neckMap_flip_neckMap hA]

/-- The half turn of the chain. -/
def turnMap (g : ℕ) : ChainSpace g → ChainSpace g :=
  Quot.lift (fun a => Quot.mk (Neck g) (flipPiece a))
    fun _ _ h => (Quot.sound (neck_flipPiece h)).symm

/-- The half turn on the class of a point. -/
theorem turnMap_mk {g : ℕ} (k : Fin (chainLength g)) (p : Circle × Circle)
    (hp : p ∈ chainRegion g k) :
    turnMap g (Quot.mk _ ⟨(k, p), hp⟩) = Quot.mk _ ⟨(k.rev, flip p), flip_mem hp⟩ :=
  rfl

/-- The half turn is an involution. -/
theorem turnMap_turnMap {g : ℕ} (x : ChainSpace g) : turnMap g (turnMap g x) = x := by
  obtain ⟨⟨⟨k, p⟩, hp⟩, rfl⟩ := Quot.exists_rep x
  rw [turnMap_mk, turnMap_mk]
  exact congrArg (Quot.mk _) (Subtype.ext (Prod.ext (Fin.rev_rev k) (flip_flip p)))

/-- The piece opposite to a piece. -/
def opposite {g : ℕ} (k : Idx g) : Idx g :=
  ⟨k.1.rev, let ⟨p, hp⟩ := k.2; ⟨flip p, flip_mem hp⟩⟩

/-- The half turn read on the flat torus. -/
def flipY : Y2 → Y2 := toY2 ∘ flip ∘ toY2.symm

/-- Half a turn of the first coordinate. -/
def half : EuclideanSpace ℝ (Fin 2) := pt (1 / 2) 0

/-- The half turn lifts to a translation of the turns. -/
theorem flipY_proj (u : EuclideanSpace ℝ (Fin 2)) : flipY (proj u) = proj (u + half) := by
  have h : ang (u + half) = (π + (ang u).1, (ang u).2) := by
    simp only [ang, half, PiLp.add_apply, pt_zero, pt_one]
    exact Prod.ext (by ring) (by ring)
  simp only [flipY, Function.comp_apply, toY2_symm_proj, flip]
  rw [← Circle.exp_add, show π + (ang u).1 = (π + (ang u).1, (ang u).2).1 from rfl, ← h]
  have h2 : (ang u).2 = (ang (u + half)).2 := by rw [h]
  rw [h2, ← toY2_symm_proj, Homeomorph.apply_symm_apply]

/-- In a piece the half turn is `flipY` followed by the opposite piece. -/
theorem turnMap_eq {g : ℕ} (k : Idx g) {x : ChainSpace g} (hx : x ∈ (P k).source) :
    flipY (P k x) ∈ (P (opposite k)).target ∧
      turnMap g x = (P (opposite k)).symm (flipY (P k x)) := by
  obtain ⟨⟨p, hp⟩, rfl⟩ : x ∈ range (pieceMap g k.1) := (piece_source pieceEmb' k) ▸ hx
  have hs : pieceMap g (opposite k).1 ⟨flip p, flip_mem hp⟩ ∈ (P (opposite k)).source := by
    rw [piece_source]
    exact ⟨_, rfl⟩
  have e : P (opposite k) (pieceMap g (opposite k).1 ⟨flip p, flip_mem hp⟩) =
      flipY (P k (pieceMap g k.1 ⟨p, hp⟩)) := by
    rw [piece_apply, piece_apply, flipY, Function.comp_apply, Function.comp_apply,
      Homeomorph.symm_apply_apply]
  refine ⟨e ▸ (P (opposite k)).map_source hs, ?_⟩
  rw [← e, (P (opposite k)).left_inv hs]
  rfl

/-- The half turn is smooth. -/
theorem contMDiff_turnMap (g : ℕ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (turnMap g) :=
  PieceLift.contMDiff_of_lift opposite flipY (ContinuousLinearMap.id ℝ _) half flipY_proj
    fun k _ hx => turnMap_eq k hx

/-- The half turn as a diffeomorphism. -/
def turnDiffeo (g : ℕ) : ChainSpace g ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ ChainSpace g where
  toFun := turnMap g
  invFun := turnMap g
  left_inv := turnMap_turnMap
  right_inv := turnMap_turnMap
  contMDiff_toFun := contMDiff_turnMap g
  contMDiff_invFun := contMDiff_turnMap g

/-- The half turn has positive Jacobian. -/
theorem preservesAt_turnMap {g : ℕ} (x : ChainSpace g) :
    (chartOrientation g).PreservesAt (chartOrientation g) (turnMap g) x :=
  PieceLift.preservesAt_of_lift opposite flipY (ContinuousLinearMap.id ℝ _) half flipY_proj
    (fun k _ hx => turnMap_eq k hx) (by simp) x

end StandardSurface.TorusChain.HalfTurn
