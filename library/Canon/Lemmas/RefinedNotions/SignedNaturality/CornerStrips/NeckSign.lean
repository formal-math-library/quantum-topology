/-
The sign near a triangle followed by a strip of a joining.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.TopSign
import Canon.Lemmas.FloerAnalysis.TRI.GlueRegular
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluedCoeff
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.CutStrip
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.GluedSections

/-!
# The sign near a triangle followed by a strip of a joining

A rigid triangle and a rigid strip of a joining are the pieces at the top vertex.  Their cuts,
moved apart and added, lie as near the spliced section as wished, and in a ball about it the
linearisation of the glued equation is a bijection.  So the good sections of this ball all have the
sign of the triangle times that of the strip.

## Main results

* `RefinedNotions.exists_bijective_neck`: the linearisation in the ball.
* `RefinedNotions.exists_sign_neck`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (triangleOperator triangleSections triangleTargets triangleForms
  IsOverTriangle TriangleDeterminantOrientation)
open FarFloer.Signs
open FloerAnalysis.Continuation (memberRep)
open FloerAnalysis.Orientation (noBorder familySign)
open GLUB (Coefficients)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ}

section Ball

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {L : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}

/-- **Bijectivity near the spliced section.**  For families with the moved coefficients of two
nondegenerate joined pieces without normalisation the linearisation of the glued equation is a
bijection on a ball about the spliced section, of a radius that does not depend on the neck. -/
theorem exists_bijective_neck [∀ k, CompleteSpace (G k)] [∀ k, Subsingleton (G k)]
    (hrad : ∀ k, (P k).coeff.radius = r) (hp : 2 < p) (hp' : p ≠ ⊤) {R₀ B : ℝ}
    (hPj : IsJoinedPieces P R₀) (hreg : ∀ k, (P k).IsNondegenerate)
    (hcoef : ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B 0 ∧
        (∀ q w, c.a q w =
          triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => L T) q (0, w)) ∧
        ∀ q w, c.b q w = scaledZero (gluePunctures C T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => L T) q (0, w)) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hN.isSpaced hC) p), (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) →
      ‖ξ - gluedSection P hN‖ ≤ δ →
        Function.Bijective (fderiv ℝ (fun η => gluedEquation Φ₁ Φ₂ (L T) T η) ξ) := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hclosed := isClosed_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional
  obtain ⟨δ, hδ, δ₁, hδ₁, hbij⟩ := exists_bijective_deriv_glued P hp' hclosed hPj hreg B
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbij, hcoef] with T hbij hcT hN ξ hξb hξδ
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun η => by
    filter_upwards [hJt η, rep_ae_eq η] with q h₁ h₂
    exact ⟨h₁.1.trans h₂.symm, h₁.2⟩
  obtain ⟨c, hcg, hca, hcb⟩ := hcT hN
  have hcr : c.radius = r := (hcg.radius_eq false).trans (hrad false)
  have hin : c.InBall Jt ξ := by
    filter_upwards [hJt ξ] with q hq
    rw [mem_closedBall_zero_iff, hq.1, hcr]
    linarith [hξb q]
  have hd : HasFDerivAt (fun η => gluedEquation Φ₁ Φ₂ (L T) T η) (c.deriv Jt hin) ξ :=
    hasFDerivAt_puncturedMap_slice hJt hca hcb hin (m := r / 4) (by positivity) (by
      filter_upwards [hJt ξ] with q hq
      rw [hq.1, hcr]
      linarith [hξb q])
  rw [hd.fderiv]
  have key : ∀ η, gluedSection P hN + η = ξ → ‖η‖ ≤ δ → Function.Bijective (c.deriv Jt hin) := by
    rintro η rfl h
    exact hbij hN Jt hst c (hcg.mono hδ₁.le) η h hin
  exact key (ξ - gluedSection P hN) (add_sub_cancel _ _) hξδ

end Ball

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
  {Jab Jbc Jac J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **Balls on the strip with the one puncture**: where the linearisation is a bijection in a ball
of small sections the empty border frames and has one sign at the good ones. -/
theorem sign_noBorder_ball {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} {u : C(closedBall (0 : ℂ) 1, X)} {ξ₀ : ℝ × ℝ → Fin d → ℂ} {C₀ : Finset ℝ}
    {hC₀ : IsSpaced C₀} (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hK : K ∈ 𝒦)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) (hu₀ : IsTriangleSection Φ ρ ξ₀ u) (hr : r < ρ)
    (h₀ : C₀ = {0}) {ξ₁ ξ₂ : PuncturedSections d hC₀ p}
    (hf₁ : rep ξ₁ ∈ triangleSections d) (hf₂ : rep ξ₂ ∈ triangleSections d)
    (hr₁ : ∀ q, ‖rep ξ₁ q‖ ≤ r) (hr₂ : ∀ q, ‖rep ξ₂ q‖ ≤ r)
    {c : PuncturedSections d hC₀ p} {δ : ℝ} (h₁ : ‖ξ₁ - c‖ ≤ δ) (h₂ : ‖ξ₂ - c‖ ≤ δ)
    (hb : ∀ ξ : PuncturedSections d hC₀ p, (∀ q, ‖rep ξ q‖ ≤ r) → ‖ξ - c‖ ≤ δ →
      Function.Bijective (fderiv ℝ (fun η : PuncturedSections d hC₀ p =>
        puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ξ)) :
    (noBorder d).IsFraming (triangleOperator (triangleRep Φ K (rep ξ₁)) K)
        (triangleSections d) (triangleTargets d) (triangleForms d) ∧
      o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
          (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (rep ξ₂)) (noBorder d) =
        o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
          (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (rep ξ₁)) (noBorder d) := by
  subst h₀
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  have hseg : ∀ τ : ℝ, rep ((1 - τ) • ξ₁ + τ • ξ₂) =
      fun q => (1 - τ) • rep ξ₁ q + τ • rep ξ₂ q := fun τ => by
    funext q; simp
  have hbound : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q, ‖rep ((1 - τ) • ξ₁ + τ • ξ₂) q‖ ≤ r :=
    fun τ hτ q => by
      rw [hseg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_nonneg hτ.1]
      nlinarith [hr₁ q, hr₂ q, hτ.1, hτ.2]
  have hgood : ∀ τ ∈ Icc (0 : ℝ) 1, rep ((1 - τ) • ξ₁ + τ • ξ₂) ∈ triangleSections d :=
    fun τ hτ => by
      rw [hseg]
      exact (segment_mem_triangleSections hf₁ hf₂ (fun q _ => hr₁ q) (fun q _ => hr₂ q) hτ).1
  have hbij : ∀ τ ∈ Icc (0 : ℝ) 1, Function.Bijective
      (fderiv ℝ (triangleEquation (p := p) Φ K) ((1 - τ) • ξ₁ + τ • ξ₂)) := fun τ hτ =>
    hb _ (hbound τ hτ) (mem_closedBall_iff_norm.1 (convex_closedBall c δ
      (mem_closedBall_iff_norm.2 h₁) (mem_closedBall_iff_norm.2 h₂) (sub_nonneg.2 hτ.2) hτ.1
      (sub_add_cancel 1 τ)))
  have hfr := fun τ hτ => isFraming_noBorder_triangle hS hp hp' hc (hgood τ hτ)
    ⟨r, hr, hbound τ hτ⟩ (hbij τ hτ)
  have hcd := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) =>
    (contDiffAt_triangleEquation hS hp hp' hc (ξ := (1 - τ) • ξ₁ + τ • ξ₂)
      ⟨r, hr, hbound τ hτ⟩).1.continuousAt_fderiv (by simp)
  refine ⟨?_, sign_triangleRep_segment o hp hp' hK hc hab
    (isContinuousTriangleFamily_zero_section hS hc hu hu₀) hf₁ hf₂
    ((norm_nonneg _).trans (hr₁ 0)) hr (fun q _ => hr₁ q) (fun q _ => hr₂ q)
    (fun f hf' hfr' => isOverTriangle_of_section hS hp hp' hc hu hu₀ hf' hr hfr')
    (L := fun τ => fderiv ℝ (triangleEquation (p := p) Φ K) ((1 - τ) • ξ₁ + τ • ξ₂))
    (fun τ hτ => ?_) (fun τ hτ => (hfr τ hτ).2) (fun τ hτ => ?_) fun τ hτ => ?_⟩
  · simpa using (hfr 0 (left_mem_Icc.2 zero_le_one)).1
  · rw [← hseg]
    exact realises_triangleEquation hS hp hp' hc (hgood τ hτ) ⟨r, hr, hbound τ hτ⟩ (hfr τ hτ).2
  · exact ((hcd τ hτ).comp (f := fun τ : ℝ => (1 - τ) • ξ₁ + τ • ξ₂)
      (by fun_prop : Continuous fun τ : ℝ => (1 - τ) • ξ₁ + τ • ξ₂).continuousAt).continuousWithinAt
  · rw [← hseg]
    exact (hfr τ hτ).1

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {oac : CoherentOrientation 𝒥 Tα Tγ}
  {F : Orientation.FramedTori (d := d) Tα Tγ}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v z : ↥(Tα ∩ Tγ)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R M : ℝ}
  {L : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {u₀ : C(closedBall (0 : ℂ) 1, X)} {φ : WhitneyClass Tα Tγ (v : X) z}

/-- **The sign near the spliced section.**  At the good sections of one ball about the spliced
section the empty border has, for late necks, the sign of the rigid triangle times that of the
strip. -/
theorem exists_sign_neck [∀ k, CompleteSpace (G k)] [∀ k, Subsingleton (G k)]
    (hlaw : HasJoiningLaw o oac Jab Jbc Jac K L S) (hK : K ∈ 𝒦) (hL : ∀ᶠ T in atTop, L T ∈ 𝒦)
    (hLK : ∀ᶠ T in atTop, ∀ q ∈ HeegaardFloer.strip, q.2 ≤ T →
      L T (stripPoint q) = K (stripPoint q))
    (hLS : ∀ᶠ T in atTop, ∀ q ∈ HeegaardFloer.strip, T ≤ q.2 →
      L T (stripPoint q) = S (q.2 - 2 * T) q.1)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    (hS₂ : ∀ᶠ T in atTop, IsTriangleSetting Tα Tβ Tγ (x : X) y z Jab Jbc J' (L T))
    (hJ : IsJoinedTop Tα Tβ Tγ (x : X) y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hC₁ : C false = {0}) (hC₂ : C true = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
    (hp : 2 < p) (hp' : p ≠ ⊤) {R₀ B : ℝ} (hPj : IsJoinedPieces P R₀)
    (hreg : ∀ k, (P k).IsNondegenerate)
    (hcoef : ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B 0 ∧
        (∀ q w, c.a q w =
          triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => L T) q (0, w)) ∧
        ∀ q w, c.b q w = scaledZero (gluePunctures C T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => L T) q (0, w))
    (hu₀W : IsWhitneyTriangle Tα Tβ Tγ (x : X) y v u₀)
    (hu₀ : IsTriangleSection Φ₁ ρ (rep (P false).sol) u₀)
    (hgood : rep (P false).sol ∈ triangleSections d)
    (hrigid : Function.Bijective (fderiv ℝ (fun η : PuncturedSections d (hC false) p =>
      puncturedMap (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) (P false).sol))
    (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hS : Continuation.IsStraightJoining Tα Tγ S M)
    {ξD : TR.StripSections d p} (hξD : Continuation.IsDecayingSection ρ (CR.rep ξD))
    (D : {D : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tγ (v : X) z D})
    (hD : ∀ q ∈ HeegaardFloer.strip, stripForm D.1 q = Φ₂ (q, CR.rep ξD q))
    (hφ : Quot.mk _ D = φ)
    (hsol₂ : EqOn (rep (P true).sol) (CR.rep ξD) HeegaardFloer.strip)
    (hbD : Function.Bijective (fderiv ℝ (Continuation.equation (p := p) Φ₂ S) ξD)) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hN.isSpaced hC) p), rep ξ ∈ triangleSections d →
      (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) → ‖ξ - gluedSection P hN‖ ≤ δ →
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y z u),
      IsTriangleSection (glueTop T Φ₁ Φ₂) ρ (rep ξ) u →
        o.sign (Quot.mk _ ⟨u, hu⟩) (L T) (triangleRep (glueTop T Φ₁ Φ₂) (L T) (rep ξ))
            (noBorder d) =
          o.sign (Quot.mk _ ⟨u₀, hu₀W⟩) K (triangleRep Φ₁ K (rep (P false).sol)) (noBorder d) *
            familySign oac φ (memberRep Φ₂ S (CR.rep ξD)) S (noBorder d) := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hR := hJ.fst.time_nonneg
  obtain ⟨δs, hδs, hball⟩ := exists_bijective_neck (Φ₁ := Φ₁) (Φ₂ := Φ₂) hrad hp hp' hPj hreg hcoef
  obtain ⟨A, hA, hpair⟩ := exists_norm_shiftPair_sub_le (p := p) P
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hδ₁ : 0 < δs / (2 * A) := div_pos hδs (by linarith)
  obtain ⟨N₁, hN₁⟩ := exists_cut_rigid o hS₁ hK hp hp' hJ.fst hu₀W hu₀ (r := r / 2) (by linarith)
    hC₁ hgood (norm_rep_sol_le hrad false) hrigid hδ₁
  obtain ⟨N₂, hN₂⟩ := exists_cut_strip (o := oac) hI hF hp hp' hS hJ.snd hξD D hD hφ hbD hC₂
    hsol₂ hδ₁
  obtain ⟨N, hNN₁, hNN₂, hN1, hNR⟩ : ∃ N : ℝ, N₁ ≤ N ∧ N₂ ≤ N ∧ 1 ≤ N ∧ R ≤ N :=
    ⟨max (max N₁ N₂) (max 1 R), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨η₁, hη₁, hη₁r, hη₁0, hη₁d, hfr₁, hs₁⟩ := hN₁ N hNN₁
  obtain ⟨η₂, f, r₂, M₂, hη₂, hfd, hf0, hfle, hη₂d, hag, hst, hstat, hbst, hsst⟩ := hN₂ N hNN₂
  obtain ⟨R', habΦ⟩ := hS₁.coeff _ _ _ _ _ _ hJ.fst
  obtain ⟨T₁, hKab, hKac, hKbc⟩ := hS₁.late
  have hf₁ : ∀ q ∈ FloerAnalysis.triangleStrip,
      (N + 1 ≤ |q.2| ∨ (cornerCoord q).2 ≤ -(N + 1)) → rep η₁ q = 0 := fun q _ => hη₁0 q
  have hf₂ : ∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ r / 2 := fun q hq =>
    (hfle q hq).trans ((hsol₂ hq ▸ norm_rep_sol_le hrad true q))
  have hψ : IsOverTriangle (triangleRep Φ₁ K (rep η₁)) K (Quot.mk _ ⟨u₀, hu₀W⟩) :=
    isOverTriangle_of_section hS₁ hp hp' hJ.fst hu₀W hu₀ hη₁ (show r / 2 < ρ by linarith)
      fun q _ => hη₁r q
  have hcut := exists_sign_glueTop_joining o hlaw hK hL hLK hLS hJ habΦ hKab hKac hKbc
    (show 1 ≤ N + 1 by linarith) (show R < N + 1 by linarith)
    (fun q _ => (hη₁r q).trans_lt (by linarith)) (fun q hq => (hf₂ q hq).trans_lt (by linarith))
    hf₁ (fun q hq hle => hf0 q hq (by linarith [neg_le_abs q.2])) hψ hfr₁ hag hst hstat hbst
  refine ⟨δs, hδs, ?_⟩
  filter_upwards [hball, hcut, hL, hS₂, eventually_gt_atTop (N + 3)] with
    T hball hcut hLT hS₂ hTN hN ξ hξs hξb hξδ u hu hξu
  -- the cut sum
  obtain ⟨hζs, hg, hζb, hζδ⟩ := exists_cut_sum hC₁ hC₂ (by linarith) (show 1 ≤ N + 1 by linarith)
    hpair hA0 hη₁ hη₁r hf₁ hη₁d hη₂ hfd.contDiffOn hf₂ hf0 hη₂d hN
    (show N + 1 + 2 ≤ T by linarith)
  -- the segment
  have hC' : gluePunctures C T = {0} := by simp [gluePunctures, hC₁, hC₂]
  have hc := hJ.isTriangleChart_glue (T := T) (by linarith)
  obtain ⟨hfr, hseg⟩ := sign_noBorder_ball o hS₂ hLT hp hp' hc hu hξu
    (r := 3 * r / 4) (by linarith) hC' hζs hξs hζb hξb hζδ hξδ fun η h₁ h₂ => hball hN η h₁ h₂
  have hover : IsOverTriangle (triangleRep (glueTop T Φ₁ Φ₂) (L T) (rep (shiftPair hN η₁ η₂)))
      (L T) (Quot.mk _ ⟨u, hu⟩) :=
    isOverTriangle_of_section hS₂ hp hp' hc hu hξu hζs (show 3 * r / 4 < ρ by linarith)
      fun q _ => hζb q
  rw [hseg, hcut _ hg _ hover hfr, hs₁, hsst]

end RefinedNotions

end
