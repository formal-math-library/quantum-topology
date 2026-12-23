/-
The ratio of two orientations of the determinant lines over one class of triangles.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.FamilyCoefficients
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families

/-!
# The ratio of two orientations over a class of triangles

Two orientations of the determinant line bundle over one class of Whitney triangles differ at each
operator by a sign that does not depend on the framing.  For tamed families of structures every
deformation of an operator has framings and a transport sign, so this ratio is the same at both
ends of a deformation; it is also the same in two frames that carry the one operator to the other.

## Main definitions

* `Supplements.TriangleRatio.IsClassOrientation`: signs are an orientation of the determinant
  line bundle over one class.
* `Supplements.TriangleRatio.IsRatioAt`: at one operator the one orientation is `ε` times the
  other.

## Main results

* `Supplements.TriangleRatio.exists_isRatioAt`, `Supplements.TriangleRatio.IsRatioAt.unique`:
  each operator has one ratio.
* `Supplements.TriangleRatio.isRatioAt_iff_of_family`: deformations keep it.
* `Supplements.TriangleRatio.IsRatioAt.reframe`: so do changes of frame.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FarFloer.Signs (FramedTriple IsTamedTriangleFamily)
open FarFloer.ContactIndependence (DetLineSign IsFramingOver IsOverTriangle
  IsContinuousTriangleFamily TriangleOrientation triangleOperator triangleSections triangleTargets
  triangleForms triangleStrip)

noncomputable section

namespace Supplements.TriangleRatio

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- At the operator of `r` for `K` the signs `sgn'` are `ε` times the signs `sgn`. -/
def IsRatioAt (sgn sgn' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → StripRep d X → StripBorder d → ℤ)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (ε : ℤˣ) : Prop :=
  ∀ b : StripBorder d,
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) → sgn' K r b = ε * sgn K r b

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {sgn sgn' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → StripRep d X → StripBorder d → ℤ}

/-- Over the class `ψ` the signs `sgn` are a nowhere zero section of the determinant line bundle. -/
structure IsClassOrientation (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X))
    (ψ : TriangleClass Tα Tβ Tγ x y v)
    (sgn : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → StripRep d X → StripBorder d → ℤ) : Prop where
  /-- A framing has a sign `1` or `-1`. -/
  eq_one_or_of_framing : ∀ K r b, IsFramingOver 𝒦 ψ K r b → sgn K r b = 1 ∨ sgn K r b = -1
  /-- Two framings have the ratio that the determinant line bundle gives them. -/
  eq_mul : ∀ K r b K' r' b' σ, DetLineSign 𝒦 ψ K r b K' r' b' σ → sgn K' r' b' = σ * sgn K r b

namespace IsClassOrientation

variable (ho : IsClassOrientation 𝒦 ψ sgn)
include ho

/-- A framing has a sign `1` or `-1`. -/
theorem eq_one_or (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d)
    (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) : sgn K r b = 1 ∨ sgn K r b = -1 :=
  ho.eq_one_or_of_framing K r b ⟨hK, hr, hb⟩

/-- Two framings of one operator differ by their relative sign. -/
theorem mul_relSign (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X)
    (b b' : StripBorder d) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    sgn K r b' = sgn K r b *
      relSign (triangleOperator r K) (triangleSections d) (triangleTargets d) (triangleForms d)
        b b' := by
  obtain ⟨σ, hσ⟩ := isUnit_relSign (U0 := FarFloer.Signs.triangleSectionSubmodule d)
    (T0 := FarFloer.Signs.triangleTargetSubmodule d)
    (FarFloer.Signs.isLinearMap_triangleOperator r K) hb hb'
  rw [ho.eq_mul K r b K r b' σ (.compare K r b b' σ ⟨hK, hr, hb⟩ ⟨hK, hr, hb'⟩ hσ.symm), mul_comm]
  exact congrArg _ hσ

/-- Along a deformation of the operator the signs change by the transport sign. -/
theorem transport (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ → StripRep d X)
    (b b' : StripBorder d) (σ : ℤ)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒦 ∧ IsOverTriangle (r τ) (K τ) ψ)
    (hK : ContinuousOn K (Icc 0 1)) (hc : IsContinuousTriangleFamily r K x y v)
    (hb : b.IsFraming (triangleOperator (r 0) (K 0)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (triangleOperator (r 1) (K 1)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hσ : TransportSign (fun τ => triangleOperator (r τ) (K τ)) (triangleSections d)
      (triangleTargets d) (triangleForms d) b b' σ) :
    sgn (K 1) (r 1) b' = σ * sgn (K 0) (r 0) b := by
  have h₀ := hr 0 (left_mem_Icc.2 zero_le_one)
  have h₁ := hr 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨σ, rfl⟩ := hσ.isUnit (U0 := FarFloer.Signs.triangleSectionSubmodule d)
    (T0 := FarFloer.Signs.triangleTargetSubmodule d)
    (fun τ _ => FarFloer.Signs.isLinearMap_triangleOperator (r τ) (K τ)) hb hb'
  exact ho.eq_mul _ _ b _ _ b' σ
    (.deform K r b b' σ hr hK hc ⟨h₀.1, h₀.2, hb⟩ ⟨h₁.1, h₁.2, hb'⟩ hσ)

/-- The orientation does not depend on the frame. -/
theorem reframe (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X)
    (b : StripBorder d) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p)
    (hop : ∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : (b.transport (r.reframe r' 0) (r'.reframe r 0)).IsFraming (triangleOperator r' K)
      (triangleSections d) (triangleTargets d) (triangleForms d)) :
    sgn K r' (b.transport (r.reframe r' 0) (r'.reframe r 0)) = sgn K r b :=
  (ho.eq_mul K r b K r' _ 1 (.reframe K r r' b ⟨hK, hr, hb⟩ ⟨hK, hr', hb'⟩ hm hop)).trans
    (one_mul _)

end IsClassOrientation

/-- The signs of a coherent system are an orientation over each class. -/
theorem isClassOrientation_sign {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
    {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {G : Set ↥(Tα ∩ Tβ)} (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {x : ↥(Tα ∩ Tβ)}
    {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)} (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) :
    IsClassOrientation 𝒦 ψ (o.sign ψ) :=
  ⟨fun K r b => o.isCoherent.eq_one_or ψ K r b trivial,
    fun K r b K' r' b' σ => o.isCoherent.eq_mul ψ K r b K' r' b' σ trivial⟩

variable (ho : IsClassOrientation 𝒦 ψ sgn) (ho' : IsClassOrientation 𝒦 ψ sgn')
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {b : StripBorder d} {ε ε' : ℤˣ}
include ho ho'

/-- The ratio at one framing is the ratio at all. -/
theorem isRatioAt_of_framing (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) (h : sgn' K r b = ε * sgn K r b) : IsRatioAt sgn sgn' K r ε :=
  fun c hc => by
    rw [ho.mul_relSign K r b c hK hr hb hc, ho'.mul_relSign K r b c hK hr hb hc, h, mul_assoc]

/-- A framed operator has a ratio. -/
theorem exists_isRatioAt (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) : ∃ ε : ℤˣ, IsRatioAt sgn sgn' K r ε := by
  rcases ho.eq_one_or K r b hK hr hb with h | h <;>
    rcases ho'.eq_one_or K r b hK hr hb with h' | h'
  · exact ⟨1, isRatioAt_of_framing ho ho' hK hr hb (by simp [h, h'])⟩
  · exact ⟨-1, isRatioAt_of_framing ho ho' hK hr hb (by simp [h, h'])⟩
  · exact ⟨-1, isRatioAt_of_framing ho ho' hK hr hb (by simp [h, h'])⟩
  · exact ⟨1, isRatioAt_of_framing ho ho' hK hr hb (by simp [h, h'])⟩

omit ho' in
/-- A framed operator has one ratio. -/
theorem IsRatioAt.unique (h : IsRatioAt sgn sgn' K r ε) (h' : IsRatioAt sgn sgn' K r ε')
    (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) : ε = ε' := by
  have := (h b hb).symm.trans (h' b hb)
  refine Units.ext (mul_right_cancel₀ ?_ this)
  rcases ho.eq_one_or K r b hK hr hb with e | e <;> simp [e]

/-- **Changes of frame keep the ratio.** -/
theorem IsRatioAt.reframe (h : IsRatioAt sgn sgn' K r ε) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hr' : IsOverTriangle r' K ψ) (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p)
    (hop : ∀ ξ ∈ triangleSections d, ∀ p ∈ triangleStrip,
      triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) : IsRatioAt sgn sgn' K r' ε := by
  have hop' : ∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p :=
    fun ξ hξ p hp => hop ξ hξ p
      (FarFloer.ContactIndependence.mem_triangleStrip_of_mem_interior hp)
  have hb' := FarFloer.Signs.isFraming_reframe_of_intertwines hr hr' hm hop hb
  refine isRatioAt_of_framing ho ho' hK hr' hb' ?_
  rw [ho.reframe K r r' b hK hr hr' hm hop' hb hb', ho'.reframe K r r' b hK hr hr' hm hop' hb hb']
  exact h b hb

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTriple (d := d) Tα Tβ Tγ}
  (hF : F.ExtendsLocally) (h𝒦 : ∀ K ∈ 𝒦, IsTamedTriangleFamily Tα Tβ Tγ K)
include hF h𝒦

/-- **Deformations keep the ratio.** -/
theorem isRatioAt_iff_of_family {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {r : ℝ → StripRep d X}
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒦 ∧ IsOverTriangle (r τ) (K τ) ψ)
    (hK : ContinuousOn K (Icc 0 1)) (hc : IsContinuousTriangleFamily r K x y v) :
    IsRatioAt sgn sgn' (K 0) (r 0) ε ↔ IsRatioAt sgn sgn' (K 1) (r 1) ε := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr' := fun τ hτ => (hr τ hτ).imp_left (h𝒦 (K τ))
  obtain ⟨L, hLc, hL⟩ := (FarFloer.Signs.isTriangleFredholmFamily_scaled hr'
    (FarFloer.Signs.continuousOn_coefficients_family hK fun τ hτ => (hr' τ hτ).1) hc hF).comp
    (γ := fun τ : ℝ => (τ, (1 : ℝ))) (P' := Icc 0 1) (by fun_prop) fun τ hτ => ⟨hτ, m1⟩
  have hfam : FarFloer.Signs.IsTriangleFredholmFamily (fun τ => triangleOperator (r τ) (K τ))
      (Icc 0 1) :=
    ⟨L, hLc, fun τ hτ => by
      dsimp only
      rw [← (hr' τ hτ).1.triangleOperator_scaled_one (hr' τ hτ).2]
      exact hL τ hτ⟩
  obtain ⟨b, hb⟩ := hfam.exists_framing m0
  obtain ⟨b', hb'⟩ := hfam.exists_framing m1
  obtain ⟨σ, hσ⟩ := hfam.exists_transportSign b b'
  have key : ∀ {ε : ℤˣ}, IsRatioAt sgn sgn' (K 0) (r 0) ε → IsRatioAt sgn sgn' (K 1) (r 1) ε :=
    fun h => by
      refine isRatioAt_of_framing ho ho' (hr 1 m1).1 (hr 1 m1).2 hb' ?_
      rw [ho.transport K r b b' σ hr hK hc hb hb' hσ, ho'.transport K r b b' σ hr hK hc hb hb' hσ,
        h b hb, mul_left_comm]
  refine ⟨key, fun h => ?_⟩
  obtain ⟨ε₀, h0⟩ := exists_isRatioAt ho ho' (hr 0 m0).1 (hr 0 m0).2 hb
  exact (key h0).unique ho h (hr 1 m1).1 (hr 1 m1).2 hb' ▸ h0

omit ho ho' in
/-- The operator of a representative of a tamed family has a framing. -/
theorem exists_framing (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ) : ∃ b : StripBorder d,
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) := by
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hK' := h𝒦 K hK
  rw [← hK'.triangleOperator_scaled_one hr]
  exact (FarFloer.Signs.isTriangleFredholmFamily_scaled (r := fun _ => r) (K := fun _ => K)
    (fun _ _ => ⟨hK', hr⟩)
    (FarFloer.Signs.continuousOn_coefficients_family continuousOn_const fun _ _ => hK')
    (hK'.isContinuousTriangleFamily_const hr) hF).exists_framing (z := (1, 1)) ⟨m1, m1⟩

end Supplements.TriangleRatio

end
