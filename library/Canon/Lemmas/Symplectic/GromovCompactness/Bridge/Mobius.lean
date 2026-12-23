/-
Möbius transformations from the half plane to the disc, read in coordinates.
-/
import Canon.Lemmas.Kleinian.Uniformisation.LimitCurve.Mobius
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.DiscAutomorphism
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ReImTopology

/-!
# From the half plane to the disc

A Möbius transformation that carries the closed half plane with `∞` onto the closed disc is, in
the coordinate `z`, a holomorphic injective map near the closed half plane, interior to interior
and edge to circle.  The Cayley map is one, and so is an automorphism of the disc after it.

## Main definition

* `Symplectic.GromovCompactness.mobiusMap g`: the transformation in the coordinate `z`, with
  value `0` at the pole.

## Main results

* `mobiusMap_eq_div`, `differentiableOn_mobiusMap`, `injOn_mobiusMap`: the map.
* `MapsHalfSphere`: the hypothesis; `mapsHalfSphere_mul_cayleyGL`: the examples.
-/

open Set Metric Filter OnePoint Matrix Topology JHolomorphic

noncomputable section

namespace Symplectic.GromovCompactness

/-- The Möbius transformation `g` in the coordinate `z`, with value `0` at the pole. -/
def mobiusMap (g : GL (Fin 2) ℂ) (z : ℂ) : ℂ := (g • (z : OnePoint ℂ)).elim 0 id

/-- The formula for a Möbius transformation, also true at the pole. -/
theorem mobiusMap_eq_div (g : GL (Fin 2) ℂ) (z : ℂ) :
    mobiusMap g z = (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := by
  rw [mobiusMap, smul_some_eq_ite]
  split_ifs with h
  · rw [h, div_zero]; rfl
  · rfl

/-- Where the denominator does not vanish the map is the transformation. -/
theorem coe_mobiusMap {g : GL (Fin 2) ℂ} {z : ℂ} (h : g 1 0 * z + g 1 1 ≠ 0) :
    (mobiusMap g z : OnePoint ℂ) = g • (z : OnePoint ℂ) := by
  rw [mobiusMap, smul_some_eq_ite, if_neg h]
  rfl

/-- The pole is the point sent to `∞`. -/
theorem denom_ne_zero_iff {g : GL (Fin 2) ℂ} {z : ℂ} :
    g 1 0 * z + g 1 1 ≠ 0 ↔ g • (z : OnePoint ℂ) ≠ ∞ := by
  rw [smul_some_eq_ite]
  split_ifs with h <;> simp [h]

/-- The points off the pole form an open set. -/
theorem isOpen_denom_ne_zero (g : GL (Fin 2) ℂ) : IsOpen {z : ℂ | g 1 0 * z + g 1 1 ≠ 0} :=
  isOpen_ne.preimage (by fun_prop)

/-- Off the pole the map is holomorphic. -/
theorem differentiableOn_mobiusMap (g : GL (Fin 2) ℂ) :
    DifferentiableOn ℂ (mobiusMap g) {z | g 1 0 * z + g 1 1 ≠ 0} := by
  refine DifferentiableOn.congr (DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => hz)
    fun z _ => mobiusMap_eq_div g z

/-- The map is measurable. -/
theorem measurable_mobiusMap (g : GL (Fin 2) ℂ) : Measurable (mobiusMap g) := by
  rw [funext (mobiusMap_eq_div g)]
  exact (by fun_prop : Measurable fun z : ℂ => g 0 0 * z + g 0 1).div
    (by fun_prop : Measurable fun z : ℂ => g 1 0 * z + g 1 1)

/-- Off the pole the map is injective. -/
theorem injOn_mobiusMap (g : GL (Fin 2) ℂ) :
    InjOn (mobiusMap g) {z | g 1 0 * z + g 1 1 ≠ 0} := fun z hz w hw h => by
  have h1 := congrArg ((↑) : ℂ → OnePoint ℂ) h
  rw [coe_mobiusMap hz, coe_mobiusMap hw] at h1
  exact coe_injective (MulAction.injective g h1)

/-- The transformation carries the closed half plane with `∞` onto the closed disc. -/
def MapsHalfSphere (g : GL (Fin 2) ℂ) : Prop :=
  ∀ x : OnePoint ℂ, g • x ∈ closedDisc ↔ x ∈ halfSphere

/-- The Cayley map does. -/
theorem mapsHalfSphere_cayleyGL : MapsHalfSphere cayleyGL := fun _ => cayleyGL_smul_mem_closedDisc

/-- So does an automorphism of the disc after the Cayley map. -/
theorem mapsHalfSphere_mul_cayleyGL {g : GL (Fin 2) ℂ} (hg : IsDiscAutomorphism g) :
    MapsHalfSphere (g * cayleyGL) := fun x => by
  rw [mul_smul, isDiscAutomorphism_iff.1 hg, cayleyGL_smul_mem_closedDisc]

variable {g : GL (Fin 2) ℂ}

/-- The half plane avoids the pole. -/
theorem MapsHalfSphere.denom_ne_zero (hg : MapsHalfSphere g) {z : ℂ} (hz : 0 ≤ z.re) :
    g 1 0 * z + g 1 1 ≠ 0 :=
  denom_ne_zero_iff.2 fun h => infty_notMem_closedDisc (h ▸ (hg _).2 (coe_mem_halfSphere.2 hz))

/-- Off the pole the disc is the image of the half plane. -/
theorem MapsHalfSphere.mem_closedBall_iff (hg : MapsHalfSphere g) {z : ℂ}
    (hz : g 1 0 * z + g 1 1 ≠ 0) : mobiusMap g z ∈ closedBall 0 1 ↔ 0 ≤ z.re := by
  rw [mem_closedBall_zero_iff, ← coe_mem_closedDisc, coe_mobiusMap hz, hg, coe_mem_halfSphere]

/-- Off the pole the open disc is the image of the open half plane. -/
theorem MapsHalfSphere.mem_ball_iff (hg : MapsHalfSphere g) {z : ℂ}
    (hz : g 1 0 * z + g 1 1 ≠ 0) : mobiusMap g z ∈ ball 0 1 ↔ 0 < z.re := by
  have hpre : ∀ A : Set (OnePoint ℂ),
      (↑) ⁻¹' interior A = interior ((↑) ⁻¹' A : Set ℂ) := fun A =>
    isOpenEmbedding_coe.isOpenMap.preimage_interior_eq_interior_preimage continuous_coe A
  have hdisc : ((↑) ⁻¹' closedDisc : Set ℂ) = closedBall 0 1 := by
    ext w; simp [coe_mem_closedDisc]
  have hhalf : ((↑) ⁻¹' halfSphere : Set ℂ) = {w | 0 ≤ w.re} := by
    ext w; simp [coe_mem_halfSphere]
  let Φ : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    { toEquiv := MulAction.toPerm g
      continuous_toFun := continuous_gl_smul g
      continuous_invFun := continuous_gl_smul g⁻¹ }
  have hΦ : Φ ⁻¹' closedDisc = halfSphere := Set.ext hg
  have h1 : (mobiusMap g z : OnePoint ℂ) ∈ interior closedDisc ↔
      (z : OnePoint ℂ) ∈ interior halfSphere := by
    rw [coe_mobiusMap hz, ← hΦ, ← Φ.preimage_interior]
    rfl
  rw [← mem_preimage (f := ((↑) : ℂ → OnePoint ℂ)), ← mem_preimage (f := ((↑) : ℂ → OnePoint ℂ)),
    hpre, hpre, hdisc, hhalf, interior_closedBall _ one_ne_zero, Complex.interior_setOfPred_le_re] at h1
  exact h1

/-- The value at `∞` is a point of the circle. -/
theorem MapsHalfSphere.exists_smul_infty (hg : MapsHalfSphere g) :
    ∃ p : ℂ, g • (∞ : OnePoint ℂ) = (p : OnePoint ℂ) ∧ p ∈ closedBall 0 1 := by
  obtain ⟨p, hp, he⟩ := (hg ∞).2 (mem_insert _ _)
  exact ⟨p, he.symm, hp⟩

/-- A point of the disc other than the value at `∞` comes from the half plane. -/
theorem MapsHalfSphere.exists_preimage (hg : MapsHalfSphere g) {w : ℂ} (hw : w ∈ closedBall 0 1)
    (hne : g • (∞ : OnePoint ℂ) ≠ (w : OnePoint ℂ)) :
    0 ≤ (mobiusMap g⁻¹ w).re ∧ g⁻¹ 1 0 * w + g⁻¹ 1 1 ≠ 0 ∧ mobiusMap g (mobiusMap g⁻¹ w) = w := by
  have hden : g⁻¹ 1 0 * w + g⁻¹ 1 1 ≠ 0 := denom_ne_zero_iff.2 fun h =>
    hne (by rw [← h, smul_inv_smul])
  have hmem : g⁻¹ • (w : OnePoint ℂ) ∈ halfSphere := (hg _).1 (by
    rw [smul_inv_smul]; exact coe_mem_closedDisc.2 (mem_closedBall_zero_iff.1 hw))
  rw [← coe_mobiusMap hden, coe_mem_halfSphere] at hmem
  refine ⟨hmem, hden, coe_injective ?_⟩
  rw [coe_mobiusMap (hg.denom_ne_zero hmem), coe_mobiusMap hden, smul_inv_smul]

end Symplectic.GromovCompactness
