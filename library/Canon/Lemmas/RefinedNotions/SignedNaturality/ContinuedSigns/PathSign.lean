/-
A path of families with invertible linearisations joins triangles of the same sign.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.NearTriangle

/-!
# Signs of triangles along a path of families

Let a family of structures over the triangle have coefficients in a chart family that are smooth in
a time, and join sections of rigid triangles at the times zero and one.  Where the linearised
equation is invertible all along the straight path of sections, the triangles have the same sign.
The sections between need not be triangles.

## Main results

* `RefinedNotions.triangleSign_eq_of_path`: the signs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis FarFloer.Signs
open FarFloer.ContactIndependence (triangleSections TriangleOrientation)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R R' : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
  {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
include hp hp' hc

/-- **Signs along a path.** -/
theorem triangleSign_eq_of_path
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R' (triangleLead Φ H) (triangleZero Φ H))
    (hH : Continuous H) (hK : ∀ t, H t ∈ 𝒦 ∧ ∃ Jab Jbc Jac,
      IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac (H t))
    {u₀ u₁ : C(closedBall (0 : ℂ) 1, X)} {ξ₀ ξ₁ : Punctured.PuncturedSections d isSpaced_zero p}
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (H 0) ψ)
    (hu₁ : u₁ ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (H 1) ψ)
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u₀)
    (hξ₁ : IsTriangleSection Φ ρ (Punctured.rep ξ₁) u₁)
    (hg₀ : Punctured.rep ξ₀ ∈ triangleSections d ∧ triangleEquation (p := p) Φ (H 0) ξ₀ = 0)
    (hg₁ : Punctured.rep ξ₁ ∈ triangleSections d ∧ triangleEquation (p := p) Φ (H 1) ξ₁ = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective
      (fderiv ℝ (triangleEquation (p := p) Φ (H t)) ((1 - t) • ξ₀ + t • ξ₁))) :
    o.triangleSign (H 1) ψ u₁ = o.triangleSign (H 0) ψ u₀ := by
  obtain ⟨hW, hψ, -⟩ := id hu₀
  obtain ⟨r₀, hr₀, hle₀⟩ := exists_norm_rep_le_of_isTriangleSection hc hξ₀
  obtain ⟨r₁, hr₁, hle₁⟩ := exists_norm_rep_le_of_isTriangleSection hc hξ₁
  have hrep : ∀ t : ℝ, Punctured.rep ((1 - t) • ξ₀ + t • ξ₁) =
      fun q => (1 - t) • Punctured.rep ξ₀ q + t • Punctured.rep ξ₁ q := fun t => by
    funext q; simp
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, Punctured.rep ((1 - t) • ξ₀ + t • ξ₁) ∈ triangleSections d ∧
      ∀ q, ‖Punctured.rep ((1 - t) • ξ₀ + t • ξ₁) q‖ ≤ max r₀ r₁ := fun t ht => by
    rw [hrep]
    refine ⟨(segment_mem_triangleSections hg₀.1 hg₁.1 (fun q _ => (hle₀ q).trans
      (le_max_left r₀ r₁)) (fun q _ => (hle₁ q).trans (le_max_right _ _)) ht).1, fun q => ?_⟩
    have hc := convex_closedBall (0 : Fin d → ℂ) (max r₀ r₁)
    simpa using hc (x := Punctured.rep ξ₀ q) (by simpa using Or.inl (hle₀ q))
      (y := Punctured.rep ξ₁ q) (by simpa using Or.inr (hle₁ q)) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel _ _)
  -- the sign is locally constant
  let S : Icc (0 : ℝ) 1 → ℤ := fun t => o.sign ψ (H t)
    (triangleRep Φ (H t) (Punctured.rep ((1 - t.1) • ξ₀ + t.1 • ξ₁)))
      ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hS : IsLocallyConstant S := (IsLocallyConstant.iff_eventually_eq S).2 fun t => by
    have h := eventually_sign_eq o.toTriangleDeterminantOrientation hp hp' x.2 y.2 v.2 hc hab
      hH.continuousOn (fun c _ => hK c) hW hξ₀ (z₀ := (t.1, (1 - t.1) • ξ₀ + t.1 • ξ₁))
      (mem_univ _) (hseg t t.2).1 ⟨_, max_lt hr₀ hr₁, (hseg t t.2).2⟩
      (e := fun _ => Fin.elim0) (ε := fun _ => Fin.elim0)
      (Q := fun _ => Fin.elim0) (M := (0 : Matrix (Fin 0) (Fin 0) ℝ)) (ℓ := Fin.elim0)
      (Eventually.of_forall fun _ _ j => j.elim0) (Eventually.of_forall fun _ => continuousAt_const)
      (fun i => i.elim0) (fun i => i.elim0) ((bijective_bordered_zero_iff _ _ _).2 (hb t t.2))
    have hcont : Continuous fun t : Icc (0 : ℝ) 1 => (t.1, (1 - t.1) • ξ₀ + t.1 • ξ₁) := by
      fun_prop
    filter_upwards [(hcont.tendsto t).eventually h] with s hs
    have := hs.2 (hseg s s.2).1
    rw [hψ] at this
    exact this
  have h01 := hS.apply_eq_of_preconnectedSpace ⟨1, right_mem_Icc.2 zero_le_one⟩
    ⟨0, left_mem_Icc.2 zero_le_one⟩
  simp only [S, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at h01
  obtain ⟨h𝒦₀, _, _, _, hS₀⟩ := hK 0
  obtain ⟨h𝒦₁, _, _, _, hS₁⟩ := hK 1
  rw [triangleSign_eq_sign o hp hp' hc hξ₀ hS₀ h𝒦₀ hu₀ hg₀ (by simpa using hb 0 (by simp)),
    triangleSign_eq_sign o hp hp' hc hξ₁ hS₁ h𝒦₁ hu₁ hg₁ (by simpa using hb 1 (by simp)), h01]

end RefinedNotions
