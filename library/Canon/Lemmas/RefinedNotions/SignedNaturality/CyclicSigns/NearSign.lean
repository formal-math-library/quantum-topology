/-
Settled families with near coefficients along a section have one sign there.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.NearbyTransport
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.NearFamily

/-!
# Signs of near families

A border that frames the normal form of one potential on the triangle has the same sign for all near
potentials.  So a border that frames a section for two settled families over the triangle with near
coefficients along the section has the same sign for both.

## Main results

* `RefinedNotions.exists_modelSign_eq_of_near`: near potentials.
* `RefinedNotions.exists_sign_eq_of_near`: **near families have one sign**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Punctured (scale)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator triangleSections triangleTargets
  triangleForms)
open FloerTheory.RectangleSigns

noncomputable section

namespace RefinedNotions

variable {d : ℕ}

/-- **Near potentials have the same sign.** -/
theorem exists_modelSign_eq_of_near {a b c : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) {sgn : SignFunction d} (hs : IsTriangleModelSign a b c sgn)
    {S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS₀ : IsTrianglePotential a b c S₀)
    {f : StripBorder d} (hf : IsTriangleFraming f S₀) :
    ∃ ε > 0, ∀ S, IsTrianglePotential a b c S →
      (∀ p ∈ interior strip, scale {0} p * ‖S p - S₀ p‖ ≤ ε) → sgn S f = sgn S₀ f := by
  obtain ⟨δ, hδ, hball⟩ := (Metric.eventually_nhds_iff
    (α := TriangleW d →L[ℝ] TriangleE d)).1 (eventually_isFraming_of_realises
    (realises_triangleModelMap ha hb hc hS₀) (isFredholm_triangleModelMap hS₀ ha hb hc) hf)
  refine ⟨δ / 4, by positivity, fun S hS hn => ?_⟩
  let γ (t : ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (1 - t) • S₀ p + t • S p
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c (γ t) := fun t ht =>
    convex_isTrianglePotential _ _ _ hS₀ hS (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have e0 : γ 0 = S₀ := funext fun p => by simp only [γ]; module
  have e1 : γ 1 = S := funext fun p => by simp only [γ]; module
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have := hs.eq_of_framing ha hb hc (S := γ) (u := 0) (v := 1) (f := f) (by rwa [hI])
    (isTriangleSupContinuous_segment continuousOn_id hS₀ hS) fun t ht => by
      rw [hI] at ht
      refine hball ?_ (isFredholm_triangleModelMap (hγ t ht) ha hb hc) _
        (realises_triangleModelMap ha hb hc (hγ t ht))
      refine (dist_eq_norm (triangleModelMap d (γ t)) (triangleModelMap d S₀)).trans_lt ?_
      refine (norm_sub_le_of_isLeadMap (ε := δ / 4) (fun η => coeFn_triangleModelMap hS₀ η)
        (fun η => coeFn_triangleModelMap (hγ t ht) η) (by positivity) fun p hp => ⟨?_, ?_⟩).trans_lt
          (by linarith)
      · simp only [sub_self, norm_zero]
        positivity
      · have e : γ t p - S₀ p = t • (S p - S₀ p) := by simp only [γ]; module
        rw [e, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2)
          (Punctured.scale_spec ({0} : Finset ℝ) p).1.le).trans (hn p hp)
  rwa [e0, e1] at this

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {f : ℝ × ℝ → Fin d → ℂ}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {F : FramedTriple (d := d) Tα Tβ Tγ}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **Near families have one sign** at a framed section. -/
theorem exists_sign_eq_of_near (hF : F.ExtendsLocally) (hsgn : IsTriangleModelSigns sgn)
    (hK₀ : IsSettledTriangleFamily Tα Tβ Tγ K₀) (hf : f ∈ triangleSections d)
    (hr₀ : IsOverTriangle (triangleRep Φ K₀ f) K₀ ψ) {b : StripBorder d}
    (hb₀ : b.IsFraming (triangleOperator (triangleRep Φ K₀ f) K₀) (triangleSections d)
      (triangleTargets d) (triangleForms d)) :
    ∃ δ > 0, ∀ K, IsSettledTriangleFamily Tα Tβ Tγ K → IsOverTriangle (triangleRep Φ K f) K ψ →
      b.IsFraming (triangleOperator (triangleRep Φ K f) K) (triangleSections d) (triangleTargets d)
        (triangleForms d) → AreNearAlong Φ f K₀ K δ →
      triangleOrientationSign sgn F x y v K (triangleRep Φ K f) b =
        triangleOrientationSign sgn F x y v K₀ (triangleRep Φ K₀ f) b := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K₀ 0) (Jbc := fun _ => K₀ 0)
    (Jac := fun _ => K₀ 0) hF (hK₀.isOverTriangle_scaled hr₀ m0)
    (isComplexFamily_scaledFamily_zero K₀)
  obtain ⟨L, hL⟩ := exists_scale_fderiv_le hf
  obtain ⟨o₀, ho₀, hz₀, h1₀⟩ := exists_isPathSign_piece hK₀ hr₀ hG hF hsgn
  obtain ⟨hb', e₀⟩ := h1₀ b hb₀
  let D (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (τ : ℝ) : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ →
      Fin d → ℂ := triangleFieldOperator (fun p => pieceFamily (triangleRep Φ K f) K G (τ, p))
    (pieceSquare (triangleRep Φ K f) K G (τ, 0))
  have hside : IsTriangleFredholmFamily (D K₀) (Icc 0 1) :=
    ⟨_, continuousOn_pieceMap_zero hK₀ hr₀ hG, fun τ hτ =>
      ⟨realises_pieceMap hK₀ hr₀ hG (z := (τ, 0)) hτ, isFredholm_pieceMap hK₀ hr₀ hG hτ⟩⟩
  obtain ⟨g, hg⟩ := hside.exists_framing m0
  obtain ⟨σ, hσ⟩ := hside.exists_transportSign g (changeBorder G (fun p => Ring.inverse (G p)) b)
  -- near families transport alike
  obtain ⟨ε₁, hε₁, htr⟩ := exists_transportSign_nearby (R := triangleSpaces d)
    (fun τ hτ => realises_pieceMap hK₀ hr₀ hG (z := (τ, 0)) hτ)
    (fun τ hτ => isFredholm_pieceMap hK₀ hr₀ hG (z := (τ, 0)) hτ)
    (continuousOn_pieceMap_zero hK₀ hr₀ hG) hg hb' hσ
  -- near potentials have one sign
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hr₀ k
  have hzero : ∀ {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}, IsSettledTriangleFamily Tα Tβ Tγ K →
      IsOverTriangle (triangleRep Φ K f) K ψ →
      IsTriangleGauge F (scaledTriangleRep (triangleRep Φ K f) K 0) x y v k G →
      D K 0 = triangleModelOperator (pieceSquare (triangleRep Φ K f) K G (0, 0)) :=
    fun hK hr hG => by
      rw [← triangleFieldOperator_mulI]
      simp only [D, (isFramedStrip_piece hK hr hG).start]
  have hg₀ : IsTriangleFraming g (pieceSquare (triangleRep Φ K₀ f) K₀ G (0, 0)) := by
    have h := hg
    rwa [hzero hK₀ hr₀ hG] at h
  obtain ⟨ε₂, hε₂, hmod⟩ := exists_modelSign_eq_of_near ha hb hc (hsgn _ _ _ ha hb hc)
    (isTrianglePotential_piece hK₀ hr₀ hG).1 hg₀
  obtain ⟨δ, hδ, hnear⟩ := exists_scalings_near hK₀ hr₀ hG hL
    (show 0 < min (ε₁ / 4) ε₂ by positivity)
  refine ⟨δ, hδ, fun K hK hr hbK hd => ?_⟩
  have hG' : IsTriangleGauge F (scaledTriangleRep (triangleRep Φ K f) K 0) x y v k G :=
    isTriangleGauge_congr hG (by unfold scaledTriangleRep triangleRep StripRep.map; rfl)
      (by unfold scaledTriangleRep triangleRep StripRep.frame; rfl)
  obtain ⟨o, ho, hz, h1⟩ := exists_isPathSign_piece hK hr hG' hF hsgn
  obtain ⟨hgK, hbK', hσK⟩ := htr (D K) (fun τ => pieceMap (triangleRep Φ K f) K G (τ, 0))
    (fun τ hτ => realises_pieceMap hK hr hG' (z := (τ, 0)) hτ)
    (fun τ hτ => isFredholm_pieceMap hK hr hG' (z := (τ, 0)) hτ)
    (continuousOn_pieceMap_zero hK hr hG') fun τ hτ =>
      (norm_sub_le_of_isLeadMap (isLeadMap_pieceMap hK₀ hr₀ hG (z := (τ, 0)) hτ)
        (isLeadMap_pieceMap hK hr hG' (z := (τ, 0)) hτ) (by positivity) fun p hp =>
          ⟨((hnear K hd τ hτ p hp).1).trans (min_le_left _ _),
            ((hnear K hd τ hτ p hp).2).trans (min_le_left _ _)⟩).trans_lt (by linarith)
  have t₀ := ho₀.transport 0 m0 1 m1 g _ σ hg hb'
    (transportSign_congr (fun t _ u _ => by simp [D]) hσ)
  have t₁ := ho.transport 0 m0 1 m1 g _ σ hgK hbK'
    (transportSign_congr (fun t _ u _ => by simp [D]) hσK)
  have hg₁ : IsTriangleFraming g (pieceSquare (triangleRep Φ K f) K G (0, 0)) := by
    have h := hgK
    rwa [hzero hK hr hG'] at h
  rw [← (h1 b hbK).2, ← e₀, t₀, t₁, hz g hg₁, hz₀ g hg₀,
    hmod _ (isTrianglePotential_piece hK hr hG').1 fun p hp =>
      (hnear K hd 0 m0 p hp).2.trans (min_le_right _ _)]

end RefinedNotions

end
