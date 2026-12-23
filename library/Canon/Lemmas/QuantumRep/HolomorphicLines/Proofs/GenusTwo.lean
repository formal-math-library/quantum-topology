/-
Holomorphic line bundles on the moduli space of rank two and genus two.
-/
import Canon.Lemmas.QuantumRep.HolomorphicLines.GenusTwo
import Canon.Lemmas.QuantumRep.HolomorphicLines.Proofs.Frames

/-!
# Holomorphic line bundles on the moduli space of rank two and genus two

The moduli space of flat `SU(2)`-connections on a closed surface of genus two is a complex
projective space, with reducible points.  Every holomorphic line bundle on it is a power of the
prequantum line bundle.

## Main result

* `QuantumRep.SUn.QuantumModuli.exists_isPowerFrame_genusTwo`
-/

open FurtherTheory.Faithful FlatConnection
open scoped Manifold MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

/-- **Holomorphic line bundles** on the moduli space of rank two and genus two are powers of the
prequantum line bundle. -/
theorem exists_isPowerFrame_genusTwo (Q : QuantumModuli 2 2 0)
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) {ι : Type*}
    (E : VectorBundleCore ℂ (SpecialUnitaryModuli 2 2 0) ℂ ι) (hE : Q.IsHolomorphicLine h hh E) :
    ∃ (k : ℤ) (w : ι → Q.Total → ℂ), (∀ i, Q.IsPowerFrame h hh k (E.baseSet i) (w i)) ∧
      ∀ i j p, Q.proj p ∈ E.baseSet i ∩ E.baseSet j →
        w i p = E.coordChange i j (Q.proj p) 1 * w j p := by
  obtain ⟨F⟩ := (hasProjectiveFrames_genusTwo Q).nonempty h hh
  obtain ⟨_, _, L, i, hp, hL⟩ := exists_isHyperplaneBundle_moduli F
  have := t2Space_moduli (g := 2) (n := 2) (d := 0)
  have := compactSpace_moduli (g := 2) (n := 2) (d := 0)
  obtain ⟨k, w, hw, hwE⟩ := exists_isUnitAt_div_zpow L (Equiv.refl _) (fun p =>
    Complex.ofReal_ne_zero.2 (sqrt_sum_norm_sq_pos (F.ne_zero p)).ne')
    (mem_holomorphicSections_iff_mem_globalSections F hL) E fun a b x z _ ha hb =>
      differentiableAt_of_isHolomorphicFunctionAt F hL hp
        ((E.isOpen_baseSet a).inter (E.isOpen_baseSet b))
        ((E.continuousOn_coordChange a b).clm_apply continuousOn_const) (hE a b) x ⟨ha, hb⟩
  refine ⟨k, _, fun a => isPowerFrame_zpow_mul F hL hp (hw a), fun a b p hpab => ?_⟩
  rw [hwE a b p (hp ▸ hpab), mul_left_comm, hp]

end QuantumRep.SUn.QuantumModuli
