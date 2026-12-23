/-
Spin groups of a uniformised punctured surface and the values of knots.
-/
import Canon.Lemmas.Skein.FrameSign.Isotopy
import Canon.Lemmas.Skein.FrameSign.SurfaceSpin
import Canon.Lemmas.Skein.FrameSign.Thickened
import Canon.Lemmas.Teichmuller.Penner.CuspLift
import Canon.Teichmuller.Decorated

/-!
# Spin groups and the values of knots

Let `p : ℍ → U` uniformise a punctured surface inside the closed surface `Sbar`, immersed in
space by `j` with the transverse field `N`.  A spin group is the uniformising group lifted to
`SL(2, ℝ)` without `-1`, the signs being those of the spin structure of the immersion: minus a
shear at every cusp, and positive trace after multiplication by the frame sign along every simple
loop that bounds no disc.  The classical value of a knot is then the sign of the loop of frames of
its band times the trace of the element of the group that moves a lift of its core.

## Main definitions

* `Skein.RogerYang.Classical.IsSpinGroup`: the spin groups.
* `Skein.RogerYang.Classical.knotValue`: the value of a knot.

## Main statements

* `Skein.RogerYang.Classical.IsSpinGroup.eq_of_smul_eq`: the group acts freely.
* `Skein.RogerYang.Classical.knotValue_eq`: the value from any lift.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller FundamentalGroup Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S]

/-- The group `Γ` is a spin group of the uniformisation `p` for the immersion `j` of the closed
surface with the transverse field `N`: it uniformises through `p` without containing `-1`, it
contains minus the shear at every cusp, and along a regular simple loop of the punctured surface
the frame sign times the trace of its element is `2 cosh` of half a length or the loop has a
closed lift and the sign `-1`. -/
structure IsSpinGroup (ι : S → Sbar) (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (p : ℍ → S)
    (Γ : Subgroup SL(2, ℝ)) : Prop where
  /-- The group uniformises the punctured surface through `p`. -/
  isUniformization : IsUniformization Γ p
  /-- The group is mapped injectively to `PSL(2, ℝ)`. -/
  neg_one_notMem : (-1 : SL(2, ℝ)) ∉ Γ
  /-- The element around a cusp is minus a shear. -/
  neg_shear_mem : ∀ (q : Puncture ι) (g : SL(2, ℝ)), IsCuspCoordinate ι p q g →
    g * -Teichmuller.trans 1 * g⁻¹ ∈ Γ
  /-- The signs along simple loops. -/
  simple_loop : ∀ γ : ℝ → Sbar, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ →
    (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) ≠ 0) → Function.Periodic γ 1 →
    (∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m) →
    ∀ (l : C(ℝ, ℍ)) (M : SL(2, ℝ)), (∀ t, ι (p (l t)) = γ t) → M ∈ Γ → M • l 0 = l 1 →
      let σ : ℤˣ := seg (fun t =>
        immersionFrame (𝓡 2) j N ⟨γ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)⟩) 0 1
      (l 1 = l 0 ∧ σ = -1) ∨ l 1 ≠ l 0 ∧ 2 ≤ ((σ : ℤ) : ℝ) * (M 0 0 + M 1 1)

variable {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {Γ : Subgroup SL(2, ℝ)}

/-- Only the identity of a spin group fixes a point. -/
theorem IsSpinGroup.eq_of_smul_eq (h : IsSpinGroup ι j N p Γ) {M M' : SL(2, ℝ)} (hM : M ∈ Γ)
    (hM' : M' ∈ Γ) {z : ℍ} (e : M • z = M' • z) : M = M' := by
  have hmem : M'⁻¹ * M ∈ Γ := Γ.mul_mem (Γ.inv_mem hM') hM
  rcases h.isUniformization.eq_one_or_eq_neg_one hmem
    (by rw [mul_smul, e, inv_smul_smul] : (M'⁻¹ * M) • z = z) with e' | e'
  · exact (inv_mul_eq_one.1 e').symm
  · exact absurd (e' ▸ hmem) h.neg_one_notMem

open scoped _root_.Classical in
/-- The value of a knot with band `β`: the sign of the loop of frames of the band times the trace
of the element of the group that moves a lift of the core, and `0` when the core has no lift. -/
def knotValue (ι : S → Sbar) (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (p : ℍ → S)
    (Γ : Subgroup SL(2, ℝ)) (β : ℝ × ℝ → Sbar × ℝ) : ℂ :=
  if h : ∃ lM : C(ℝ, ℍ) × SL(2, ℝ),
      (∀ t, ι (p (lM.1 t)) = (β (t, 0)).1) ∧ lM.2 ∈ Γ ∧ lM.2 • lM.1 0 = lM.1 1 then
    (((bandLoop ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) β : ℤˣ) : ℤ) : ℂ) *
      ((h.choose.2 0 0 + h.choose.2 1 1 : ℝ) : ℂ)
  else 0

/-- **The value of a knot from any lift of its core.** -/
theorem knotValue_eq (h : IsSpinGroup ι j N p Γ) (hι : Function.Injective ι)
    {β : ℝ × ℝ → Sbar × ℝ} {l : C(ℝ, ℍ)} {M : SL(2, ℝ)}
    (hl : ∀ t, ι (p (l t)) = (β (t, 0)).1) (hM : M ∈ Γ) (hMl : M • l 0 = l 1) :
    knotValue ι j N p Γ β =
      (((bandLoop ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) β : ℤˣ) : ℤ) : ℂ) *
        ((M 0 0 + M 1 1 : ℝ) : ℂ) := by
  have hex : ∃ lM : C(ℝ, ℍ) × SL(2, ℝ),
      (∀ t, ι (p (lM.1 t)) = (β (t, 0)).1) ∧ lM.2 ∈ Γ ∧ lM.2 • lM.1 0 = lM.1 1 :=
    ⟨(l, M), hl, hM, hMl⟩
  rw [knotValue, dif_pos hex]
  obtain ⟨hl', hM', hMl'⟩ := hex.choose_spec
  generalize hex.choose = lM at hl' hM' hMl' ⊢
  obtain ⟨l', M'⟩ := lM
  have hu := h.isUniformization
  have hp : ∀ t, p (l t) = p (l' t) := fun t => hι ((hl t).trans (hl' t).symm)
  obtain ⟨T, hT, hT0⟩ := (hu.2.2.2 (l 0) (l' 0)).1 (hp 0)
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2
  have heq : ∀ t, l' t = T • l t := congrFun (cov.eq_of_comp_eq (g₁ := fun t => l' t)
    (g₂ := fun t => T • l t) l'.continuous ((continuous_const_smul T).comp l.continuous)
    (funext fun t => by
      simp only [Function.comp_apply]
      rw [hu.apply_smul hT, hp t]) 0 hT0.symm)
  have e : M' = T * M * T⁻¹ := h.eq_of_smul_eq hM' (Γ.mul_mem (Γ.mul_mem hT hM) (Γ.inv_mem hT))
    (z := l' 0) (by rw [hMl', heq 0, mul_smul, mul_smul, inv_smul_smul, hMl, heq 1])
  have etr : ((T * M * T⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (M : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, ← e] at etr
  simp only [etr]

end Skein.RogerYang.Classical
