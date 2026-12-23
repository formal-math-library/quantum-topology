/-
The side of the framing of webs without vertices in a thickened line.
-/
import Canon.Skein.SLn.Web
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# The side of the framing in a thickened line

In `ℝ × ℝ` the framing of a curve is on one side of it.  For webs without vertices an isotopy
keeps this side, because it moves the curves smoothly and the framings continuously.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The plane of a thickened line as a manifold. -/
abbrev lineModel : ModelWithCorners ℝ (ℝ × ℝ) (ModelProd ℝ ℝ) :=
  ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)

/-- The determinant of a pair of tangent vectors of the thickened line. -/
def pairDet (x : TangentPair lineModel (ℝ × ℝ)) : ℝ :=
  (x.2.1 : ℝ × ℝ).1 * (x.2.2 : ℝ × ℝ).2 - (x.2.1 : ℝ × ℝ).2 * (x.2.2 : ℝ × ℝ).1

/-- The framing of the framed curve `F` at the time `t` is to the left of the curve exactly when
this is positive. -/
def sideAt (F : ℝ → TangentBundle lineModel (ℝ × ℝ)) (t : ℝ) : ℝ :=
  pairDet ⟨(F t).proj, curveVelocity F univ t, (F t).2⟩

/-- A regular framed curve has the framing on one of its sides. -/
theorem sideAt_ne_zero {F : ℝ → TangentBundle lineModel (ℝ × ℝ)} (h : IsFramedCurve F univ)
    (t : ℝ) : sideAt F t ≠ 0 := fun h0 => by
  have key : ∀ v f : ℝ × ℝ, LinearIndependent ℝ ![v, f] → v.1 * f.2 - v.2 * f.1 ≠ 0 := by
    intro v f hvf h0
    have hp := LinearIndependent.pair_iff.1 hvf
    by_cases hv : v.1 = 0
    · by_cases hf : f.1 = 0
      · have h₁ := hp f.2 (-v.2) (Prod.ext (by simp [hv, hf]) (by simp; ring))
        have hv' : v.2 = 0 := by simpa using h₁.2
        have := (hp 1 0 (Prod.ext (by simp [hv]) (by simp [hv']))).1
        exact one_ne_zero this
      · have hv' : v.2 = 0 := by simpa [hv, hf] using h0
        exact one_ne_zero (hp 1 0 (Prod.ext (by simp [hv]) (by simp [hv']))).1
    · exact hv (neg_eq_zero.1 (hp f.1 (-v.1) (Prod.ext (by simp; ring) (by simp; linarith))).2)
  exact key _ _ (h.2.2 t trivial) h0

/-- In a family of circles that depends smoothly on the parameter, with continuous framings, the
side is a continuous function. -/
theorem continuous_sideAt {c : ℝ → ℝ → TangentBundle lineModel (ℝ × ℝ)}
    (hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) lineModel ∞ fun p : ℝ × ℝ => (c p.1 p.2).proj)
    (hc : Continuous fun p : ℝ × ℝ => c p.1 p.2) :
    Continuous fun p : ℝ × ℝ => sideAt (c p.1) p.2 := by
  have h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c p.1 p.2).proj.1 :=
    (contMDiff_fst.comp hs).contDiff
  have h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c p.1 p.2).proj.2 :=
    (contMDiff_snd.comp hs).contDiff
  have hf := (contMDiff_equivTangentBundleProd (n := ∞) (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).continuous.comp hc
  have hf₁ : Continuous fun p : ℝ × ℝ => ((c p.1 p.2).2 : ℝ × ℝ).1 :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp hf.fst).snd
  have hf₂ : Continuous fun p : ℝ × ℝ => ((c p.1 p.2).2 : ℝ × ℝ).2 :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp hf.snd).snd
  have hv : ∀ p : ℝ × ℝ, (curveVelocity (c p.1) univ p.2 : ℝ × ℝ) =
      (fderiv ℝ (fun p : ℝ × ℝ => (c p.1 p.2).proj.1) p (0, 1),
        fderiv ℝ (fun p : ℝ × ℝ => (c p.1 p.2).proj.2) p (0, 1)) := fun p => by
    have d₁ := ((h₁.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    have d₂ := ((h₂.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    have hm := ((hasMFDerivAt_iff_hasFDerivAt).2 d₁.hasFDerivAt).prodMk
      ((hasMFDerivAt_iff_hasFDerivAt).2 d₂.hasFDerivAt)
    simp only [curveVelocity, mfderivWithin_univ]
    refine (congrArg (fun L => L (1 : ℝ)) hm.mfderiv).trans ?_
    refine Prod.ext ?_ ?_ <;> exact one_smul ℝ _
  have hd₁ := (h₁.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := ((0 : ℝ), (1 : ℝ))))
  have hd₂ := (h₂.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := ((0 : ℝ), (1 : ℝ))))
  refine ((hd₁.mul hf₂).sub (hd₂.mul hf₁)).congr fun p => ?_
  show _ = (curveVelocity (c p.1) univ p.2 : ℝ × ℝ).1 * _ -
    (curveVelocity (c p.1) univ p.2 : ℝ × ℝ).2 * _
  rw [hv p]
  rfl

namespace FramedWeb

variable {n : ℕ}

/-- A web of the thickened line without vertices whose framing is everywhere to the left. -/
def IsLeftFramed (W : FramedWeb 𝓘(ℝ, ℝ) ℝ n) : Prop :=
  W.vertices = ∅ ∧ ∀ x ∈ W.frames, 0 < pairDet x

/-- The framing stays on the left during a deformation, in both directions of the parameter. -/
theorem Deformation.isLeftFramed_iff {W W' : FramedWeb 𝓘(ℝ, ℝ) ℝ n} (h : Deformation W W') :
    W.IsLeftFramed ↔ W'.IsLeftFramed := by
  obtain ⟨nC, nE, c, e, s, hcs, -, hP, hF₀, hV₀, -, hF₁, hV₁, -⟩ := h
  rcases Nat.eq_zero_or_pos nE with rfl | hE
  · have hvert : ∀ u : ℝ, webVertices (I := 𝓘(ℝ, ℝ)) (e u) = ∅ := fun u =>
      eq_empty_iff_forall_notMem.2 fun p hp => hp.2.choose.1.elim0
    have hpos : ∀ u : ℝ, (∀ x ∈ webFrames (c u) (e u), 0 < pairDet x) ↔
        ∀ i t, 0 < sideAt (c u i) t := fun u => by
      constructor
      · intro h i t
        have := h _ (Or.inl (mem_iUnion.2 ⟨i, t, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩))
        have key : ∀ v f : ℝ × ℝ, 0 < ((1 : ℝ) • v).1 * ((1 : ℝ) • f + (0 : ℝ) • v).2 -
            ((1 : ℝ) • v).2 * ((1 : ℝ) • f + (0 : ℝ) • v).1 → 0 < v.1 * f.2 - v.2 * f.1 := by
          intro v f hvf
          simpa using hvf
        exact key _ _ this
      · intro h x hx
        rcases hx with hx | hx
        · obtain ⟨i, t, -, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hx
          have key : ∀ v f : ℝ × ℝ, 0 < v.1 * f.2 - v.2 * f.1 →
              0 < (a • v).1 * (b • f + d • v).2 - (a • v).2 * (b • f + d • v).1 := by
            intro v f hvf
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
            have := mul_pos (mul_pos ha hb) hvf
            linear_combination this
          exact key _ _ (h i t)
        · exact (mem_iUnion.1 hx).choose.elim0
    have hu : ∀ i t, (0 < sideAt (c 0 i) t ↔ 0 < sideAt (c 1 i) t) := fun i t => by
      have hg := (continuous_sideAt (c := fun u => c u i) (hcs i).1 (hcs i).2).comp
        (continuous_id.prodMk (continuous_const (y := t)))
      have hne : ∀ u ∈ Icc (0 : ℝ) 1, sideAt (c u i) t ≠ 0 := fun u hu =>
        sideAt_ne_zero ((hP u hu).1 i).1 t
      constructor <;> intro h0 <;> by_contra h1 <;> rw [not_lt] at h1
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn ⟨h1, h0.le⟩
        exact hne u hu hu0
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc zero_le_one hg.continuousOn ⟨h1, h0.le⟩
        exact hne u hu hu0
    simp only [IsLeftFramed, hV₀, hV₁, hvert, hF₀, hF₁, hpos, hu]
  · have hne : ∀ u : ℝ, webVertices (I := 𝓘(ℝ, ℝ)) (e u) ≠ ∅ := fun u h0 =>
      eq_empty_iff_forall_notMem.1 h0 _
        ⟨BoundarylessManifold.isInteriorPoint, ((⟨0, hE⟩ : Fin nE), false), rfl⟩
    simp [IsLeftFramed, hV₀, hV₁, hne]

/-- Isotopic webs of the thickened line without vertices have their framings on the same side. -/
theorem Isotopic.isLeftFramed_iff {W W' : FramedWeb 𝓘(ℝ, ℝ) ℝ n} (h : W.Isotopic W') :
    W.IsLeftFramed ↔ W'.IsLeftFramed := by
  induction h with
  | rel _ _ h => exact h.isLeftFramed_iff
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end FramedWeb

end Skein

end
