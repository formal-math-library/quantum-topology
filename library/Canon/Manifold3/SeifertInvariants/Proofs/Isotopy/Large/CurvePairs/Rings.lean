/-
Rings in the plane less the first points of the axis.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold3.SeifertIsotopy.CurvePairs.Basic
import Canon.Manifold3.SeifertInvariants.Proofs.BaseBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Rings in the punctured plane

A ring of concentric circles that meets no puncture is an open embedding of the annulus.  Its
circles represent the loop between the two gaps met by a circle with the same centre, when no
puncture lies between the two radii.

## Main definitions

* `Manifold3.SeifertIsotopy.circleRing`: the ring.

## Main results

* `Manifold3.SeifertIsotopy.isOpenEmbedding_circleRing`
* `Manifold3.SeifertIsotopy.representsLoop_span_circleRing`
-/

open Set Function Topology FundamentalGroup
open Canon.AxisPunctures (complement base span tie circlePoint circleLoop
  exists_tie_circleLoop_eq_span)
open scoped Real unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A radius that moves in an interval of half width `b / 2` round `a`. -/
def ringWidth (a b : ℝ) (v : ℝ) : ℝ := a + b * (Real.arctan v / π)

theorem ringWidth_zero (a b : ℝ) : ringWidth a b 0 = a := by simp [ringWidth]

theorem ringWidth_mem {a b : ℝ} (hb : 0 < b) (v : ℝ) :
    ringWidth a b v ∈ Ioo (a - b / 2) (a + b / 2) := by
  have h1 := Real.neg_pi_div_two_lt_arctan v
  have h2 := Real.arctan_lt_pi_div_two v
  have hq : Real.arctan v / π ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ Real.pi_pos]; linarith
    · rw [div_lt_iff₀ Real.pi_pos]; linarith
  constructor <;> simp only [ringWidth] <;> nlinarith [hq.1, hq.2]

theorem isOpenEmbedding_ringWidth {a b : ℝ} (hb : 0 < b) : IsOpenEmbedding (ringWidth a b) := by
  have h : IsOpenEmbedding Real.arctan :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal).comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  rw [show ringWidth a b = Homeomorph.addLeft a ∘ Homeomorph.mulLeft₀ b hb.ne' ∘
      Homeomorph.mulLeft₀ π⁻¹ (inv_ne_zero Real.pi_ne_zero) ∘ Real.arctan from
    funext fun v => by simp [ringWidth, div_eq_inv_mul]]
  exact (Homeomorph.addLeft a).isOpenEmbedding.comp
    ((Homeomorph.mulLeft₀ b hb.ne').isOpenEmbedding.comp
      ((Homeomorph.mulLeft₀ π⁻¹ (inv_ne_zero Real.pi_ne_zero)).isOpenEmbedding.comp h))

variable {n : ℕ}

/-- A circle that avoids the integers lies in the complement. -/
theorem add_mul_circle_mem_complement {c s : ℝ} (hs : 0 ≤ s)
    (h : ∀ k : Fin n, |((k : ℕ) : ℝ) - c| ≠ s) (z : Circle) :
    (c : ℂ) + (s : ℂ) * z ∈ complement n := fun k hk => by
  refine h k ?_
  have e : ((((k : ℕ) : ℝ) - c : ℝ) : ℂ) = (s : ℂ) * z := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, ← hk]; ring
  have := congrArg norm e
  rwa [Complex.norm_real, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hs] at this

/-- The ring round `c` with the radius `ringWidth a b`. -/
def circleRing (c : ℂ) (a b : ℝ)
    (h : ∀ (v : ℝ) (z : Circle), c + ringWidth a b v * (z : ℂ) ∈ complement n) :
    C(Circle × ℝ, complement n) :=
  ⟨fun p => ⟨c + ringWidth a b p.2 * (p.1 : ℂ), h p.2 p.1⟩, by
    refine Continuous.subtype_mk ?_ _
    unfold ringWidth
    fun_prop⟩

/-- Rings are open embeddings. -/
theorem isOpenEmbedding_circleRing {c : ℂ} {a b : ℝ} (hb : 0 < b) (hab : b / 2 ≤ a)
    (h : ∀ (v : ℝ) (z : Circle), c + ringWidth a b v * (z : ℂ) ∈ complement n) :
    IsOpenEmbedding (circleRing c a b h) := by
  have hpos : ∀ v, 0 < ringWidth a b v := fun v => by linarith [(ringWidth_mem (a := a) hb v).1]
  have h0 : IsOpenEmbedding fun p : Circle × ℝ => (p.1, (⟨ringWidth a b p.2, hpos p.2⟩ : Ioi (0 : ℝ))) :=
    IsOpenEmbedding.id.prodMap (IsOpenEmbedding.of_comp
      (fun v => (⟨ringWidth a b v, hpos v⟩ : Ioi (0 : ℝ))) isOpen_Ioi.isOpenEmbedding_subtypeVal
      (isOpenEmbedding_ringWidth hb))
  have hz : IsOpen {z : ℂ | (0 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have h1 : IsOpenEmbedding fun p : Circle × ℝ => c + ringWidth a b p.2 * (p.1 : ℂ) :=
    ((Homeomorph.addLeft c).isOpenEmbedding.comp (hz.isOpenEmbedding_subtypeVal.comp
      ((NormalSurfaces.SeifertClass.annulusHomeomorph 0 le_rfl).symm.isOpenEmbedding.comp h0)))
  exact IsOpenEmbedding.of_comp _ Canon.AxisPunctures.isOpen_complement.isOpenEmbedding_subtypeVal
    h1

/-- A loop tied to a base point by a path represents the circle map along it. -/
theorem representsLoop_tie {X : Type*} [TopologicalSpace X] {x a : X}
    (w : Path.Homotopic.Quotient x a) (p : Path a a) (γ : C(Circle, X))
    (hγ : ∀ t : I, γ (Circle.exp (2 * π * t)) = p t) :
    RepresentsLoop (tie w (Path.Homotopic.Quotient.mk p)) γ := by
  obtain ⟨w, rfl⟩ := Path.Homotopic.Quotient.mk_surjective w
  have h : tie (Path.Homotopic.Quotient.mk w) (Path.Homotopic.Quotient.mk p) =
      fundamentalGroupMulEquivOfPath w.symm (fromPath (Path.Homotopic.Quotient.mk p)) := by
    rw [fundamentalGroupMulEquivOfPath_apply, tie]
    show _ = (Path.Homotopic.Quotient.mk w.symm.symm).trans
      ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk w.symm))
    rw [Path.symm_symm, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_symm]
  rw [h, representsLoop_mulEquivOfPath_iff]
  exact representsLoop_fromPath p γ hγ

/-- The middle circle of a ring represents the loop between the gaps of the concentric circle,
when no puncture lies between. -/
theorem representsLoop_span_circleRing {i j : ℕ} (hij : j ≤ i) {c : ℂ}
    (hc : c = (((i : ℝ) + j - 1) / 2 : ℝ)) {a b : ℝ}
    (h : ∀ (v : ℝ) (z : Circle), c + ringWidth a b v * (z : ℂ) ∈ complement n)
    (hmid : ∀ s ∈ uIcc (((i : ℝ) - j) / 2) a, ∀ z : Circle, c + (s : ℂ) * z ∈ complement n) :
    RepresentsLoop (span n i j) (annulusLoop (circleRing c a b h) 0 1) := by
  set ρ : ℝ := ((i : ℝ) - j) / 2 with hρ
  have hexp : ∀ t : ℝ, circlePoint c ρ t = c + (ρ : ℂ) * (Circle.exp (2 * π * t) : ℂ) :=
    fun t => by simp [circlePoint, Circle.coe_exp]
  have hcirc : ∀ t, circlePoint c ρ t ∈ complement n := fun t => by
    rw [hexp]; exact hmid ρ left_mem_uIcc _
  obtain ⟨w, hw⟩ := exists_tie_circleLoop_eq_span hij hc hρ hcirc
  let γ : C(Circle, complement n) :=
    ⟨fun z => ⟨c + (ρ : ℂ) * z, hmid ρ left_mem_uIcc z⟩, by fun_prop⟩
  have hγ : RepresentsLoop (span n i j) γ := by
    rw [← hw]
    exact representsLoop_tie w (circleLoop hcirc) γ fun t => Subtype.ext (hexp t).symm
  refine hγ.of_homotopic ⟨{
    toFun := fun q => ⟨c + (((1 - (q.1 : ℝ)) * ρ + q.1 * a : ℝ) : ℂ) * q.2, hmid _
      (segment_eq_uIcc ρ a ▸ ⟨1 - (q.1 : ℝ), q.1, by linarith [q.1.2.2], q.1.2.1, by ring,
        rfl⟩) q.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (by simp [γ])
    map_one_left := fun z => Subtype.ext (by simp [circleRing, ringWidth_zero]) }⟩

end Manifold3.SeifertIsotopy

end
