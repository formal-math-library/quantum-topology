/-
The opposite torus action on the varieties of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Charts
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.Basic

/-!
# The opposite torus action on `Y_n`

The action of the torus on `Y_n` with the weights `-d` and `-w` is that with the weights `d` and `w`
after `t ↦ t⁻¹`.

## Main definitions

* `StatementNotions.EquivariantSheaf.chartInversion`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram LaurentPolynomial LaurentCoaction
  CautisKamnitzer Chain

noncomputable section

namespace StatementNotions.EquivariantSheaf

/-- The substitution of `T⁻¹` for `T` in a coaction changes the signs of the weights. -/
theorem mem_piece_neg {R : Type} [CommRing R] [Algebra ℂ R] {ρ ρ' : R →ₐ[ℂ] R[T;T⁻¹]}
    (h : ∀ f, ρ' f = invert (ρ f)) {k : ℤ} {f : R} (hf : f ∈ piece ρ k) : f ∈ piece ρ' (-k) := by
  rw [mem_piece] at hf ⊢
  rw [h, hf, map_mul, invert_C, invert_T]

variable {N n : ℕ} (hn : n ≤ N) {d d' : ℤ} {w w' : Fin 2 → ℤ}

theorem torusWeight_eq_neg (hd : d + d' = 0) (hw : w + w' = 0) (p : Fin 2 × Fin N) :
    torusWeight d' w' p = -torusWeight d w p := by
  have h := congrFun hw p.1
  simp only [Pi.add_apply, Pi.zero_apply] at h
  rw [torusWeight, torusWeight, show d' = -d by omega, show w' p.1 = -w p.1 by omega]
  ring

/-- The inverse of the torus acts by the substitution of `T⁻¹` for `T`. -/
theorem chartCoaction_eq_invert (hd : d + d' = 0) (hw : w + w' = 0) (U : ChartSet n)
    (f : chartOverlap hn U) :
    chartCoaction hn d' w' U f = invert (chartCoaction hn d w U f) := by
  let ι : (chartOverlap hn U)[T;T⁻¹] →+* (chartOverlap hn U)[T;T⁻¹] :=
    (invert (R := chartOverlap hn U)).toRingEquiv.toRingHom
  refine DFunLike.congr_fun ((isUniversalFor_chartChain hn U).algHom_ext
    (φ := chartCoaction hn d' w' U)
    (ψ := ((invert (R := chartOverlap hn U)).restrictScalars ℂ).toAlgHom.comp
      (chartCoaction hn d w U)) ?_) f
  rw [(chartCoaction_spec hn d' w' U).1]
  refine Eq.trans ?_ ((chartChain hn U).map_map (chartCoaction hn d w U).toRingHom ι)
  rw [(chartCoaction_spec hn d w U).1, scale_zpow_map (isWeight_neg_torusWeight d w), map_map]
  have hC : ι.comp C = C := RingHom.ext fun a => invert_C a
  rw [hC]
  refine scale_congr _ _ (funext fun p => Units.ext ?_) _
  rw [← map_zpow, coe_unitT_zpow, torusWeight_eq_neg hd hw, neg_neg]
  refine Eq.trans ?_ (congrArg ι (coe_unitT_zpow (-torusWeight d w p)).symm)
  exact (congrArg T (neg_neg _).symm).trans (invert_T _).symm

theorem mem_chartPiece_neg (hd : d + d' = 0) (hw : w + w' = 0) {U : ChartSet n} {k : ℤ}
    {f : chartOverlap hn U} (hf : f ∈ piece (chartCoaction hn d w U) k) :
    f ∈ piece (chartCoaction hn d' w' U) (-k) :=
  mem_piece_neg (chartCoaction_eq_invert hn hd hw U) hf

/-- **The opposite torus action on `Y_n`.** -/
def chartInversion (hd : d + d' = 0) (hw : w + w' = 0) :
    Inversion (chartDiagram hn d' w') (chartDiagram hn d w) where
  app U := (AlgEquiv.refl : chartOverlap hn U ≃ₐ[ℂ] chartOverlap hn U)
  app_res h f := (rfl : chartRes hn h f = chartRes hn h f)
  app_mem_piece hf :=
    mem_chartPiece_neg hn ((add_comm d' d).trans hd) ((add_comm w' w).trans hw) hf
  symm_mem_piece hf := mem_chartPiece_neg hn hd hw hf

end StatementNotions.EquivariantSheaf

end
