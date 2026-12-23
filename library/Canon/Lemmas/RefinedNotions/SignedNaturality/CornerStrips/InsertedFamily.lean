/-
The family over the triangle with a joining inserted at the top vertex, and its law of gluing.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Pieces
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.GlueLaw
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.GluedSections

/-!
# A joining inserted at the top vertex

In the coordinates of the strip the family with a joining inserted at the top vertex is the old one
up to late times and the moved joining from early times on.  So it obeys the law of gluing: the
transported signs of the glued triangles are the products of those of a triangle and of a strip.

## Main results

* `RefinedNotions.stripTime_stripPoint`: the time of a point.
* `RefinedNotions.insertTop_stripPoint_left`, `RefinedNotions.insertTop_stripPoint_right`: the two parts.
* `RefinedNotions.hasJoiningLaw_insertTop`: the law of gluing.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation (IsTamedJoining IsSignSystem complexPath IsTamedPath
  stripPoint_eq_stripMap)
open FarFloer.ContactIndependence (TriangleDeterminantOrientation)
open FarFloer.Signs

noncomputable section

namespace RefinedNotions

/-- The time of the point of the disc at a point of the plane. -/
theorem stripTime_stripPoint (p : ℝ × ℝ) : stripTime (stripPoint p) = p.2 := by
  have hn : ‖Complex.exp (π * Complex.I * (p.1 + p.2 * Complex.I))‖ = Real.exp (-(π * p.2)) := by
    rw [Complex.norm_exp]
    simp
  rw [stripPoint_eq_stripMap]
  by_cases hE : Complex.exp (π * Complex.I * (p.1 + p.2 * Complex.I)) + Complex.I = 0
  · rw [eq_neg_of_add_eq_zero_left hE, norm_neg, Complex.norm_I, eq_comm, Real.exp_eq_one_iff,
      neg_eq_zero, mul_eq_zero, or_iff_right Real.pi_ne_zero] at hn
    rw [stripMap, hE, div_zero, hn]
    simp [stripTime]
  · rw [stripTime, ← HeegaardFloer.halfPlanePoint, halfPlanePoint_stripMap hE, hn, Real.log_exp,
      neg_neg, mul_div_cancel_left₀ _ Real.pi_ne_zero]

section Parts

variable {α : Type*} {T T₀ T' : ℝ} {K : ℂ → α} {S : ℝ → ℝ → α} {J : ℝ → α} {p : ℝ × ℝ}

/-- Up to the time of splicing the family is the first one. -/
theorem insertTop_stripPoint_of_le (h : p.2 ≤ T) :
    insertTop T K S (stripPoint p) = K (stripPoint p) :=
  if_neg (by rwa [stripTime_stripPoint, not_lt])

variable (hK : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T₀ → K z = J (stripCoordinate z))
  (hS : ∀ t < -T', S t = J)
include hK hS

/-- Up to late times the family is the first one. -/
theorem insertTop_stripPoint_left (hT₀ : T₀ ≤ T) (hT : 0 < T) (hp : p ∈ strip)
    (h : p.2 < 2 * T - T') :
    insertTop T K (fun s t => S t s) (stripPoint p) = K (stripPoint p) := by
  rcases le_or_gt p.2 T with hle | hlt
  · exact insertTop_stripPoint_of_le hle
  · have hz : stripPoint p ∈ puncturedTriangle := by
      rw [stripPoint_eq_stripMap]
      exact trianglePoint_mem ⟨hp, fun e => by
        rw [mem_singleton_iff.1 e, Prod.snd_zero] at hlt
        linarith⟩
    exact insertTop_eq_left hK (fun s _ t ht => congrFun (hS t ht) s) hT₀ hz
      (by rwa [stripTime_stripPoint])

/-- From early times on the family is the second one, moved. -/
theorem insertTop_stripPoint_right (h0 : 0 ≤ T₀) (hT' : T' < T) (hp : p ∈ strip) (h : T₀ < p.2) :
    insertTop T K (fun s t => S t s) (stripPoint p) = S (p.2 - 2 * T) p.1 := by
  have hz : stripPoint p ∈ puncturedTriangle := by
    rw [stripPoint_eq_stripMap]
    exact trianglePoint_mem ⟨hp, fun e => by
      rw [mem_singleton_iff.1 e, Prod.snd_zero] at h
      linarith⟩
  rw [insertTop_eq_right hK (fun s _ t ht => congrFun (hS t ht) s) hT' hz
      (by rwa [stripTime_stripPoint]), stripTime_stripPoint, stripPoint_eq_stripMap]
  exact congrArg _ (IsTriangleEnd.stripCoordinate_trianglePoint hp)

end Parts

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The law of gluing for an inserted joining.**  The transported signs of triangles and strips
multiply when strips of the joining `S` are glued at the last corner. -/
theorem hasJoiningLaw_insertTop (hs : IsSignSystem s) (hins : IsNormalised s)
    (hsgn : IsTriangleSignSystem s sgn) (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tγ J)
    (hI : complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    {o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦}
    (ho : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b,
      o.sign ψ K r b = triangleOrientationSign sgn F (x : X) y v K r b)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) {M T₀ T' : ℝ} (hS : IsTamedJoining Tα Tγ S M)
    (hL : ∀ᶠ T in atTop, IsTamedTriangleFamily Tα Tβ Tγ (insertTop T K fun s t => S t s))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (h0 : 0 ≤ T₀)
    (hKJ : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T₀ → K z = J (stripCoordinate z))
    (hSJ : ∀ t < -T', S t = J) (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    HasJoiningLaw o (orientationOfSigns hs hins hF.2.2 h𝒥) Jab Jbc Jac K
      (fun T => insertTop T K fun s t => S t s) S := by
  intro x y v v' ψ φ r r' b b' R hr hr' hst hst' hseam hb hb'
  obtain ⟨T₁, hT₁⟩ := exists_triangleOrientationSign_glueJoining hs hins hsgn h𝒥 hI hF hK hL hS
    ((eventually_ge_atTop 1).mono fun T hT p hp =>
      insertTop_stripPoint_of_le ((abs_lt.1 hp).2.le.trans hT))
    (by
      filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop 0, eventually_gt_atTop (2 * T')]
        with T h₁ h₂ h₃ p hp h
      exact insertTop_stripPoint_left hKJ hSJ h₁ h₂ hp (by linarith))
    (by
      filter_upwards [eventually_gt_atTop (2 * T₀), eventually_gt_atTop T'] with T h₁ h₂ p hp h
      exact insertTop_stripPoint_right hKJ hSJ h0 h₂ hp (by linarith))
    hr hr' hst hst' hseam hb hb'
  refine ⟨T₁, fun T hT χ hχ => ?_⟩
  rw [ho ψ]
  exact (ho χ _ _ _).trans (hT₁ T hT χ hχ)

end RefinedNotions

end
