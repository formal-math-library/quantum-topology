/-
The lift of a developing surface has no closed walk that is not null.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Developing
import Canon.Lemmas.NormalSurfaces.Haken.SummandCandidate

/-!
# The lifted surface is simply connected

The flags of the lifted coordinates are the flags below with their copies, and the flips are the
lifted flips.  So closed walks on the lifted surface of developing coordinates are null.

## Main results

* `NormalSurfaces.Haken.IsFlipSimplyConnected.of_equiv`: transport along a bijection.
* `NormalSurfaces.Haken.isFlipSimplyConnected_lift`: the lifted surface is simply connected.

This file contains auxiliary lemmas only.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

/-- Simple connectedness passes along a bijection that commutes with the flips. -/
theorem IsFlipSimplyConnected.of_equiv {Φ Ψ : Type} {r : Fin 3 → Perm Φ} {L : Fin 3 → Perm Ψ}
    (h : IsFlipSimplyConnected L) (π : Φ ≃ Ψ) (hπ : ∀ k φ, π (r k φ) = L k (π φ)) :
    IsFlipSimplyConnected r := by
  intro H _ c φ l hend
  have hsymm : ∀ k ψ, π.symm (L k ψ) = r k (π.symm ψ) := fun k ψ => by
    rw [π.symm_apply_eq, hπ, π.apply_symm_apply]
  have hflip : ∀ l φ, flipEnd L (π φ) l = π (flipEnd r φ l) := fun l φ =>
    (flipEnd_map hπ φ l).symm
  have hvalue : ∀ l φ, flipValue L (fun k ψ => c.val k (π.symm ψ)) (π φ) l =
      flipValue r c.val φ l := fun l => by
    induction l with
    | nil => exact fun φ => rfl
    | cons k l ih => exact fun φ => by simp only [flipValue, π.symm_apply_apply, ← hπ, ih]
  have hround : ∀ i j ψ n, i ≠ j → flipEnd L ψ (roundList i j n) = ψ →
      flipValue L (fun k ψ => c.val k (π.symm ψ)) ψ (roundList i j n) = 1 := by
    intro i j ψ n hij hψ
    obtain ⟨φ', rfl⟩ := π.surjective ψ
    rw [hvalue]
    exact c.round i j φ' n hij (π.injective (by rw [← hflip, hψ]))
  have h' := h H
    { val := fun k ψ => c.val k (π.symm ψ)
      val_flip := fun k ψ => by rw [hsymm]; exact c.val_flip _ _
      round := hround } (π φ) l (by rw [hflip, hend])
  exact (hvalue l φ).symm.trans h'

/-- **The lifted surface of developing coordinates is simply connected.** -/
theorem isFlipSimplyConnected_lift {τ G : Type} [Finite τ] [Group G] {g : TetrahedralGluing τ}
    {κ : τ × Fin 4 → G} {x : τ × Fin 10 → ℕ}
    {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
    (hκ : IsEdgePlaced g κ)
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx)
      fun φ => κ (φ.tetrahedron, φ.face)) :
    IsFlipSimplyConnected ![endPerm (liftCoordinates G x), sidePerm (liftCoordinates G x),
      (liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hx)] := by
  have hκ₀ := hκ.mul_partner
  obtain ⟨U, hUs, hU⟩ := hκ
  have h := isFlipSimplyConnected_of_develops hD (g.isFlagSurface hx)
    (U := fun φ => U φ.tetrahedron φ.corner φ.far)
    (fun φ => hU (φ.tetrahedron, φ.face) φ.corner φ.far φ.corner_ne_far φ.face_ne_corner
      φ.face_ne_far)
    (fun φ => by
      rw [sidePerm_apply]
      unfold CellFlag.sideFlip flagAt
      split_ifs
      exacts [rfl, hUs _ _ _])
    (fun φ => rfl)
  refine h.of_equiv ⟨flagAndCopy, fun q => liftFlag q.1 q.2, fun ψ => ?_,
    fun q => flagAndCopy_liftFlag q.1 q.2⟩ fun k ψ => ?_
  · obtain ⟨φ, h, rfl⟩ := exists_liftFlag ψ
    rfl
  obtain ⟨φ, a, rfl⟩ := exists_liftFlag ψ
  simp only [Equiv.coe_fn_mk, flagAndCopy_liftFlag]
  fin_cases k
  · show flagAndCopy (endPerm (liftCoordinates G x) (liftFlag φ a)) = (endPerm x φ, a)
    rw [endPerm_liftFlag, flagAndCopy_liftFlag]
  · show flagAndCopy (sidePerm (liftCoordinates G x) (liftFlag φ a)) = (sidePerm x φ, a)
    rw [sidePerm_liftFlag, flagAndCopy_liftFlag]
  · show flagAndCopy ((liftGluing g κ hκ₀).sheetPerm (lift_matching hκ₀ hx) (liftFlag φ a)) =
      (g.sheetPerm hx φ, a * κ (φ.tetrahedron, φ.face))
    rw [sheetPerm_liftFlag, flagAndCopy_liftFlag]

end NormalSurfaces.Haken
