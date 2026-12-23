import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.ThirdQuotientSquare
import Canon.Lemmas.SmallIndexSubfactors.Duality.DualTwistedEdges
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.ShapeMatching
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSwap

/-!
# The dual of a lattice with the square of the third quotient

A matching of a λ-lattice with a square gives one of the dual lattice with the square with the
rows exchanged. On the exchanged square of the third quotient the graph with twelve even vertices
is the row `0`; the frames of such a lattice can be taken with the normal form of the values, and
two such lattices of real phase are isomorphic.

## Main definitions

* `FarTopology.Subfactor.thirdQuotientDualGraded`: the exchanged square.
* `FarTopology.Subfactor.thirdQuotientFlip`: values on it as values on the square.

## Main results

* `FarTopology.Subfactor.exists_dualFrames`: the frames of the dual lattice.
* `FarTopology.Subfactor.exists_normalFrames`: frames with the normal form of the values.
* `FarTopology.Subfactor.isomorphic_of_thirdQuotientPhase`: the lattices of real phase.
-/

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

section General

variable {X Y Z U : Type}

/-- A gauge of values read with the rows exchanged is a gauge of the values. -/
theorem gaugeEq_of_flip {W : Cells U Z Y X} {N : Cells X Y Z U}
    (h : GaugeEq (fun x u z y => W u x y z) N) : GaugeEq W fun u x y z => N x u z y := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨fun e => match e with
    | .inl (.inl (u, z)) => g (.inl (.inr (z, u)))
    | .inl (.inr (y, x)) => g (.inl (.inl (x, y)))
    | .inr (.inl (u, y)) => g (.inr (.inr (y, u)))
    | .inr (.inr (z, x)) => g (.inr (.inl (x, z))), ?_⟩
  funext u x y z
  simp only [act, phase, Circle.coe_mul]
  ring

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z] [DecidableEq U] {S : GradedSquare X Y Z U}
  {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- Values that differ from those of a vertical frame by a gauge are the values of a frame. -/
theorem exists_values_eq_of_gaugeEq {F : RowFrame L 0 S.topShape}
    {E : RowFrame L 1 S.bottomShape} (V : VertFrame F E S.sideShape) {W : Cells X Y Z U}
    (h : GaugeEq (S.values V) W) :
    ∃ (F' : RowFrame L 0 S.topShape) (E' : RowFrame L 1 S.bottomShape)
      (V' : VertFrame F' E' S.sideShape), S.values V' = W := by
  obtain ⟨g, rfl⟩ := h
  have hθ : ∀ a b, GradedSquare.topPhase g b a = (GradedSquare.topPhase g a b)⁻¹ := by
    rintro (a | a) (b | b) <;> simp [GradedSquare.topPhase]
  have hφ : ∀ a b, GradedSquare.bottomPhase g b a = (GradedSquare.bottomPhase g a b)⁻¹ := by
    rintro (a | a) (b | b) <;> simp [GradedSquare.bottomPhase]
  refine ⟨_, _, V.twist (GradedSquare.topPhase g) hθ (GradedSquare.bottomPhase g) hφ
    (GradedSquare.sidePhase g 1), ?_⟩
  funext x u z y
  simp only [GradedSquare.values, act, phase, VertFrame.cell_twist, GradedSquare.topPhase,
    GradedSquare.bottomPhase, GradedSquare.sidePhase, one_mul, inv_inv]
  congr 2
  ac_rfl

/-- **A matching of a lattice with a square gives one of the dual with the rows exchanged.** -/
theorem exists_isShapeMatching_swap {hl : ∀ x z, S.left x z → S.dZ z ≤ S.dX x + 1}
    {hr : ∀ y u, S.right y u → S.dU u ≤ S.dY y + 1}
    {f : S.topShape.V ≃ L.PrincipalVertex} {g : S.bottomShape.V ≃ L.dual.PrincipalVertex}
    (h : IsShapeMatching L S.topShape S.bottomShape S.sideShape f g) :
    ∃ f' : (S.swap hl hr).bottomShape.V ≃ L.dual.dual.PrincipalVertex,
      IsShapeMatching L.dual (S.swap hl hr).topShape (S.swap hl hr).bottomShape
        (S.swap hl hr).sideShape g f' := by
  obtain ⟨σ, hσ, hσT⟩ := exists_dual_dual_equiv_twistedAdj L
  refine ⟨f.trans σ,
    { depth_left := h.depth_right
      adj_left := h.adj_right
      wt_left := h.wt_right
      depth_right := fun a => (hσ (f a)).1.trans (h.depth_left a)
      adj_right := fun a b => ((hσ (f a)).2.2 (f b)).trans (h.adj_left a b)
      wt_right := fun a => (hσ (f a)).2.1.trans (h.wt_left a)
      twisted := fun c a => ?_ }⟩
  refine ((hσT (f a) (g c)).trans (h.twisted a c)).trans (if_congr ?_ rfl rfl)
  rcases a with a | a <;> rcases c with c | c <;> exact Iff.rfl

end General

/-- The square of the third quotient with the rows exchanged: the graph with twelve even vertices
is the row `0`. -/
abbrev thirdQuotientDualGraded : GradedSquare (Fin 12) (Fin 6) (Fin 6) (Fin 6) :=
  thirdQuotientGraded.swap (by decide +kernel) (by decide +kernel)

/-- Values on the exchanged square as values on the square. -/
def thirdQuotientFlip (W : Cells (Fin 12) (Fin 6) (Fin 6) (Fin 6)) :
    Cells (Fin 6) (Fin 6) (Fin 6) (Fin 12) :=
  fun x u z y => W u x y z

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- The dual of a lattice with the square of the third quotient has frames on the exchanged
square. -/
theorem exists_dualFrames {f : thirdQuotientGraded.topShape.V ≃ L.PrincipalVertex}
    {g : thirdQuotientGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    (h : IsShapeMatching L thirdQuotientGraded.topShape thirdQuotientGraded.bottomShape
      thirdQuotientGraded.sideShape f g) :
    ∃ (F : RowFrame L.dual 0 thirdQuotientDualGraded.topShape)
      (E : RowFrame L.dual 1 thirdQuotientDualGraded.bottomShape),
      Nonempty (VertFrame F E thirdQuotientDualGraded.sideShape) := by
  obtain ⟨f', h'⟩ := exists_isShapeMatching_swap (hl := by decide +kernel)
    (hr := by decide +kernel) h
  obtain ⟨F, E, -, -, hV⟩ := h'.exists_frames
  exact ⟨F, E, hV⟩

variable {F : RowFrame L 0 thirdQuotientDualGraded.topShape}
  {E : RowFrame L 1 thirdQuotientDualGraded.bottomShape}
  {F' : RowFrame L' 0 thirdQuotientDualGraded.topShape}
  {E' : RowFrame L' 1 thirdQuotientDualGraded.bottomShape}

/-- The flipped values of a frame on the exchanged square are biunitary. -/
theorem isBiunitary_thirdQuotientFlip (V : VertFrame F E thirdQuotientDualGraded.sideShape) :
    thirdQuotientGraded.toSquare.IsBiunitary
      (thirdQuotientFlip (thirdQuotientDualGraded.values V)) :=
  thirdQuotientGraded.isBiunitary_of_swap (thirdQuotientDualGraded.isBiunitary_values V)

/-- **Frames with the normal form of the values in the phase.** -/
theorem exists_normalFrames (V : VertFrame F E thirdQuotientDualGraded.sideShape) :
    ∃ (F₁ : RowFrame L 0 thirdQuotientDualGraded.topShape)
      (E₁ : RowFrame L 1 thirdQuotientDualGraded.bottomShape)
      (V₁ : VertFrame F₁ E₁ thirdQuotientDualGraded.sideShape),
      ∀ p ∈ thirdQuotientValues
          (thirdQuotientPhase (thirdQuotientFlip (thirdQuotientDualGraded.values V))),
        thirdQuotientDualGraded.values V₁ p.1.2.1 p.1.1 p.1.2.2.2 p.1.2.2.1 = p.2 := by
  obtain ⟨g, hg⟩ := exists_act_eq_thirdQuotientValues (isBiunitary_thirdQuotientFlip V)
  obtain ⟨F₁, E₁, V₁, hV₁⟩ := exists_values_eq_of_gaugeEq V
    (gaugeEq_of_flip (W := thirdQuotientDualGraded.values V) ⟨g, rfl⟩)
  exact ⟨F₁, E₁, V₁, fun p hp => by rw [hV₁]; exact hg p hp⟩

/-- **Lattices on the exchanged square whose phases square to one are isomorphic.** -/
theorem isomorphic_of_thirdQuotientPhase (hd : L.modulus = L'.modulus)
    (V : VertFrame F E thirdQuotientDualGraded.sideShape)
    (V' : VertFrame F' E' thirdQuotientDualGraded.sideShape)
    (h : thirdQuotientPhase (thirdQuotientFlip (thirdQuotientDualGraded.values V)) ^ 2 = 1)
    (h' : thirdQuotientPhase (thirdQuotientFlip (thirdQuotientDualGraded.values V')) ^ 2 = 1) :
    L.Isomorphic L' := by
  obtain ⟨σ, hσ⟩ := thirdQuotient_gaugeEq (isBiunitary_thirdQuotientFlip V)
    (isBiunitary_thirdQuotientFlip V') h h'
  let τ : thirdQuotientDualGraded.Symmetry :=
    ⟨σ.σU, σ.σZ, σ.σY, σ.σX, fun u z => σ.bottom_eq z u, fun u y => σ.right_eq y u,
      fun z x => σ.left_eq x z, fun y x => σ.top_eq x y, σ.dU_eq, σ.dZ_eq, σ.dY_eq, σ.dX_eq,
      σ.wU_eq, σ.wZ_eq, σ.wY_eq, σ.wX_eq, σ.u₀_eq, σ.x₀_eq⟩
  exact thirdQuotientDualGraded.isomorphic_of_gaugeEq hd (by decide +kernel) V V' τ
    (gaugeEq_of_flip (W := τ.comp (thirdQuotientDualGraded.values V)) hσ)

end FarTopology.Subfactor

end
