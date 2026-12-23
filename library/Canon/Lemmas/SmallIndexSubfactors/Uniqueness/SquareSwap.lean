import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquarePair

/-!
# The square of the dual pair

Exchanging the two rows of a graded square gives the square of the dual pair of graphs. It is
rigid when the square is.

## Main definitions

* `SmallIndexSubfactors.GradedSquare.swap`.

## Main results

* `SmallIndexSubfactors.GradedSquare.isBiunitary_of_swap`.
* `SmallIndexSubfactors.GradedSquare.rigid_swap`.
-/

noncomputable section

namespace SmallIndexSubfactors

namespace GradedSquare

variable {X Y Z U : Type} (S : GradedSquare X Y Z U)

/-- The square with the two rows exchanged. -/
abbrev swap (hl : ∀ x z, S.left x z → S.dZ z ≤ S.dX x + 1)
    (hr : ∀ y u, S.right y u → S.dU u ≤ S.dY y + 1) : GradedSquare U Z Y X where
  top u z := S.bottom z u
  left u y := S.right y u
  right z x := S.left x z
  bottom y x := S.top x y
  wX := S.wU
  wY := S.wZ
  wZ := S.wY
  wU := S.wX
  dX := S.dU
  dY := S.dZ
  dZ := S.dY
  dU := S.dX
  x₀ := S.u₀
  u₀ := S.x₀
  dX_base := S.dU_base
  dU_base := S.dX_base
  even_dX := S.even_dU
  odd_dY := S.odd_dZ
  odd_dZ := S.odd_dY
  even_dU := S.even_dX
  dist_top u z h := S.dist_bottom z u h
  dist_bottom y x h := S.dist_top x y h
  dist_left u y h := hr y u h
  dist_right z x h := hl x z h
  wX_pos := S.wU_pos
  wY_pos := S.wZ_pos
  wZ_pos := S.wY_pos
  wU_pos := S.wX_pos

variable {hl : ∀ x z, S.left x z → S.dZ z ≤ S.dX x + 1}
  {hr : ∀ y u, S.right y u → S.dU u ≤ S.dY y + 1}

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z] [DecidableEq U]

/-- Biunitary values on the exchanged square are biunitary values on the square. -/
theorem isBiunitary_of_swap {W : Cells U Z Y X} (h : (S.swap hl hr).toSquare.IsBiunitary W) :
    S.toSquare.IsBiunitary fun x u z y => W u x y z := by
  refine ⟨fun x u z y hc => h.eq_zero u x y z fun hc' => hc ?_,
    fun x u z z' h₁ h₂ h₃ h₄ => h.sum_Z u x z z' h₂ h₁ h₄ h₃,
    fun x u y y' h₁ h₂ h₃ h₄ => h.sum_Y u x y y' h₂ h₁ h₄ h₃,
    fun z y x x' h₁ h₂ h₃ h₄ => ?_, fun z y u u' h₁ h₂ h₃ h₄ => ?_⟩
  · simp only [Square.IsCell, Bool.and_eq_true] at hc' ⊢
    tauto
  · rw [h.sum_X y z x x' h₂ h₁ h₄ h₃, mul_comm (S.wZ z)]
  · rw [h.sum_U y z u u' h₂ h₁ h₄ h₃, mul_comm (S.wZ z)]

/-- The exchanged square of a rigid square is rigid. -/
theorem rigid_swap
    (hrigid : ∀ W W', S.toSquare.IsBiunitary W → S.toSquare.IsBiunitary W' →
      ∃ σ : S.Symmetry, GaugeEq (σ.comp W) W')
    {W W' : Cells U Z Y X} (h : (S.swap hl hr).toSquare.IsBiunitary W)
    (h' : (S.swap hl hr).toSquare.IsBiunitary W') :
    ∃ σ : (S.swap hl hr).Symmetry, GaugeEq (σ.comp W) W' := by
  obtain ⟨σ, g, hg⟩ := hrigid _ _ (S.isBiunitary_of_swap h) (S.isBiunitary_of_swap h')
  refine ⟨⟨σ.σU, σ.σZ, σ.σY, σ.σX, fun u z => σ.bottom_eq z u, fun u y => σ.right_eq y u,
    fun z x => σ.left_eq x z, fun y x => σ.top_eq x y, σ.dU_eq, σ.dZ_eq, σ.dY_eq, σ.dX_eq,
    σ.wU_eq, σ.wZ_eq, σ.wY_eq, σ.wX_eq, σ.u₀_eq, σ.x₀_eq⟩, ?_⟩
  refine ⟨fun e => match e with
    | .inl (.inl (u, z)) => g (.inl (.inr (z, u)))
    | .inl (.inr (y, x)) => g (.inl (.inl (x, y)))
    | .inr (.inl (u, y)) => g (.inr (.inr (y, u)))
    | .inr (.inr (z, x)) => g (.inr (.inl (x, z))), ?_⟩
  funext u x y z
  rw [← congrFun (congrFun (congrFun (congrFun hg x) u) z) y]
  simp only [act, phase, GradedSquare.Symmetry.comp, Circle.coe_mul]
  ring

end GradedSquare

end SmallIndexSubfactors

end
