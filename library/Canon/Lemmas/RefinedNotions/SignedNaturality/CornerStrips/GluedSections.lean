/-
The sign at cut sections of a triangle and a strip of a joining, glued at the top vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CutSign

/-!
# Glued sections of a triangle and a strip of a joining

A section of a triangle and one of a strip of a joining, both zero late, are moved apart and added
in chart families joined at the top vertex.  For the family over the triangle that is the old one
followed by the joining the result is, on the triangle, the two representatives spliced there.  So
orientations that multiply under splicing give it the product of the two signs.

## Main definitions

* `RefinedNotions.HasJoiningLaw`: orientations multiply when strips of a joining are glued.

## Main results

* `RefinedNotions.agreeAt_glueTop_joining`: the representatives agree.
* `RefinedNotions.exists_sign_glueTop_joining`: the sign of the glued section.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (triangleOperator triangleSections triangleTargets triangleForms
  IsOverTriangle IsTriangleStatic TriangleDeterminantOrientation cornerPoint)
open FarFloer.ContactIndependence.TriangleOrientation (glueOutgoing outgoingBorder)
open FarFloer.Signs
open FloerAnalysis.Continuation (memberRep)
open FloerAnalysis.Orientation (noBorder fieldOperator familyLead familySign)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {K L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

section Corner

variable {r : StripRep d X} {y : X} {N : ℝ}

/-- Flatness at the middle vertex sees the family there only. -/
theorem isCornerFlat_congr_family (h : IsCornerFlat r K y N)
    (hK : ∀ q ∈ cornerZone N, L (stripPoint q) = K (stripPoint q)) : IsCornerFlat r L y N := by
  have hs : ∀ q ∈ cornerZone N, FarFloer.ContactIndependence.frameStructure r L q =
      FarFloer.ContactIndependence.frameStructure r K q := fun q hq => by
    show (r.coframe q).comp
      ((L (stripPoint q) (r.map q) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame q)) = _
    rw [hK q hq]
    rfl
  refine ⟨h.one_le, h.map_eq, h.frame_eq, fun q hq w => ?_, fun q hq w => ?_,
    h.contDiffOn_lead.congr hs⟩
  · rw [hK q hq]
    exact h.potential_eq q hq w
  · rw [hs q hq]
    exact h.sq q hq w

/-- The representative that stands still at the middle vertex sees the family there only. -/
theorem cornerStill_congr_family (hK : ∀ q ∈ cornerZone N, L (stripPoint q) = K (stripPoint q)) :
    cornerStill r L N = cornerStill r K N := by
  have e : (cornerStill r L N).potential = (cornerStill r K N).potential := by
    funext p
    by_cases hz : p ∈ cornerZone N
    · rw [show (cornerStill r L N).potential p = _ from if_pos hz,
        show (cornerStill r K N).potential p = _ from if_pos hz, hK p hz]
    · rw [(cornerStill_of_notMem (r := r) (K := L) hz).2.2.2,
        (cornerStill_of_notMem (r := r) (K := K) hz).2.2.2]
  exact congrArg (fun B => ((r.map, (cornerStill r K N).frame, (cornerStill r K N).coframe, B) :
    StripRep d X)) e

end Corner

variable {Tα Tβ Tγ : Set X} {x y v z : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R₀ T : ℝ}
  {f₁ f₂ g : ℝ × ℝ → Fin d → ℂ} {r₂ : StripRep d X} {p : ℝ × ℝ}

/-- **The glued representative.**  For the family that is `K` up to the time of splicing and then
the moved joining `S` the representative of the glued section is on the triangle that of the first
section followed by that of the second. -/
theorem agreeAt_glueTop_joining
    (hJ : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hLK : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ T → L (stripPoint q) = K (stripPoint q))
    (hLS : ∀ q ∈ HeegaardFloer.strip, T ≤ q.2 → L (stripPoint q) = S (q.2 - 2 * T) q.1)
    (hTR : R < T) (hTR₀ : R₀ < T)
    (hs₁ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f₁ q‖ < ρ)
    (hs₂ : ∀ q ∈ HeegaardFloer.strip, ‖f₂ q‖ < ρ)
    (hf₁ : ∀ q ∈ FloerAnalysis.triangleStrip, R₀ ≤ q.2 → f₁ q = 0)
    (hf₂ : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -R₀ → f₂ q = 0)
    (hg : ∀ q ∈ FloerAnalysis.triangleStrip, g q = f₁ q + f₂ (q + (0, -(2 * T))))
    (hr₂ : ∀ q ∈ HeegaardFloer.strip, AgreeAt r₂ (memberRep Φ₂ S f₂) q q)
    (hp : p ∈ FloerAnalysis.triangleStrip) :
    AgreeAt (triangleRep (glueTop T Φ₁ Φ₂) L g) (glueOutgoing (triangleRep Φ₁ K f₁) r₂ T) p p := by
  have hR := hJ.fst.time_nonneg
  have hsh : ∀ q ∈ FloerAnalysis.triangleStrip, q + (0, -(2 * T)) ∈ HeegaardFloer.strip :=
    fun q hq => ⟨by simpa using hq.1.1, mem_univ _⟩
  have hball : ∀ {w : Fin d → ℂ}, ‖w‖ < ρ → ball (0 : Fin d → ℂ) ρ ∈ 𝓝 w := fun hw =>
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
  have hT : FloerAnalysis.triangleStrip ∈ 𝓝[HeegaardFloer.strip] p :=
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2)
  by_cases hle : T ≤ p.2
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := hr₂ _ (hsh p hp)
    have hnear : ∀ q ∈ FloerAnalysis.triangleStrip, max R R₀ < q.2 →
        g q = f₂ (q + (0, -(2 * T))) := fun q hq h => by
      rw [hg q hq, hf₁ q hq ((le_max_right _ _).trans h.le), zero_add]
    have hgp : g p = f₂ (p + (0, -(2 * T))) := hnear p hp (max_lt (by linarith) (by linarith))
    have hw : ‖f₂ (p + (0, -(2 * T)))‖ < ρ := hs₂ _ (hsh p hp)
    have hmem : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (p + (0, -(2 * T)), w) ∈ V₂ := fun w hw =>
      hJ.snd.subset_source ⟨hsh p hp, hw⟩
    have hev := glueTop_eventuallyEq_right (T := T) hJ.agree hJ.snd.isOpen_source
      (q := (p, f₂ (p + (0, -(2 * T))))) (show R < p.2 by linarith)
      (hmem _ (mem_ball_zero_iff.2 hw))
    have hfib : GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) (p, f₂ (p + (0, -(2 * T)))) =
        GLUB.fibreDeriv Φ₂ (p + (0, -(2 * T)), f₂ (p + (0, -(2 * T)))) :=
      ContinuousLinearMap.ext fun w => GLUB.mfderiv_congr_translate
        ((hJ.snd.contMDiffOn.contMDiffAt (hJ.snd.isOpen_source.mem_nhds
          (hmem _ (mem_ball_zero_iff.2 hw)))).mdifferentiableAt (by simp)) hev _
    have hco : ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
        GLUB.chartA (glueTop T Φ₁ Φ₂) (fun s => L (trianglePoint (s, p.2))) (p, w) =
            GLUB.chartA Φ₂ (S (p + (0, -(2 * T)) : ℝ × ℝ).2) (p + (0, -(2 * T)), w) ∧
          GLUB.chartB (glueTop T Φ₁ Φ₂) (fun s => L (trianglePoint (s, p.2))) (p, w) =
            GLUB.chartB Φ₂ (S (p + (0, -(2 * T)) : ℝ × ℝ).2) (p + (0, -(2 * T)), w) :=
        fun w hw => by
      have hS : (fun s => L (trianglePoint (s, p.2))) (p + (0, -(2 * T)) : ℝ × ℝ).1 =
          S (p + (0, -(2 * T)) : ℝ × ℝ).2 (p + (0, -(2 * T)) : ℝ × ℝ).1 := by
        simp only [Prod.fst_add, Prod.snd_add, add_zero, trianglePoint,
          ← Orientation.stripPoint_eq_stripMap]
        rw [← sub_eq_add_neg]
        exact hLS p hp.1 hle
      obtain ⟨a₁, a₂⟩ := chartA_chartB_congr_path (Φ := Φ₂)
        (J := fun s => L (trianglePoint (s, p.2))) (J' := S (p + (0, -(2 * T)) : ℝ × ℝ).2)
        (q := (p + (0, -(2 * T)), w)) hS
      obtain ⟨b₁, b₂⟩ := hJ.coefficients_right (T := T) (fun s => L (trianglePoint (s, p.2)))
        (q := (p, w)) (show R < p.2 by linarith) (hmem w hw)
      exact ⟨b₁.trans a₁, b₂.trans a₂⟩
    have hgev : g =ᶠ[𝓝[HeegaardFloer.strip] p] fun a => f₂ (a + (0, -(2 * T))) := by
      filter_upwards [hT, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
        continuous_snd).mem_nhds (show max R R₀ < p.2 from max_lt (by linarith) (by linarith)))]
        with a ha hlt using hnear a ha hlt
    have hd : fderivWithin ℝ g HeegaardFloer.strip p =
        fderivWithin ℝ f₂ HeegaardFloer.strip (p + (0, -(2 * T))) := by
      rw [hgev.fderivWithin_eq hgp, fderivWithin_comp_shift]
    have e : ((p.1, p.2 - 2 * T) : ℝ × ℝ) = p + (0, -(2 * T)) := by
      ext <;> simp [sub_eq_add_neg]
    have hframe : (triangleRep (glueTop T Φ₁ Φ₂) L g).frame p =
        (memberRep Φ₂ S f₂).frame (p + (0, -(2 * T))) := by
      rw [frame_triangleRep, Continuation.frame_memberRep, hgp, hfib]
    have keyX : ∀ φ ψ : ℝ × ℝ → X,
        (if T ≤ p.2 then φ (p.1, p.2 - 2 * T) else ψ p) = φ (p + (0, -(2 * T))) := fun φ ψ => by
      rw [if_pos hle, e]
    have key : ∀ φ ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        (if T ≤ p.2 then φ (p.1, p.2 - 2 * T) else ψ p) = φ (p + (0, -(2 * T))) := fun φ ψ => by
      rw [if_pos hle, e]
    refine ⟨?_, (hframe.trans k₂.symm).trans (key r₂.frame (triangleRep Φ₁ K f₁).frame).symm,
      ((congrArg ContinuousLinearMap.inverse hframe).trans k₃.symm).trans
        (key r₂.coframe (triangleRep Φ₁ K f₁).coframe).symm, ?_⟩
    · refine Eq.trans ?_ (keyX r₂.map (triangleRep Φ₁ K f₁).map).symm
      rw [k₁, Continuation.map_memberRep, map_triangleRep, hgp]
      exact hev.eq_of_nhds
    · refine Eq.trans ?_ (key r₂.potential (triangleRep Φ₁ K f₁).potential).symm
      rw [k₄, show (triangleRep (glueTop T Φ₁ Φ₂) L g).potential p = _ from
          Continuation.potential_memberRep p, Continuation.potential_memberRep, hgp, hd]
      simp only [Continuation.potentialField]
      rw [Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball hw) fun w hw => (hco w hw).1),
        Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball hw) fun w hw => (hco w hw).2)]
  · rw [not_le] at hle
    have hnear : ∀ q ∈ FloerAnalysis.triangleStrip, q.2 < 2 * T - R₀ → g q = f₁ q :=
      fun q hq h => by
        rw [hg q hq, hf₂ _ (hsh q hq) (by simp only [Prod.snd_add]; linarith), add_zero]
    have hgp : g p = f₁ p := hnear p hp (by linarith)
    have hmem : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (p, w) ∈ V₁ := fun w hw =>
      hJ.fst.subset_source ⟨hp, hw⟩
    have hev := glueTop_eventuallyEq_left (T := T) hJ.agree hJ.fst.isOpen_source (q := (p, f₁ p))
      (show p.2 < 2 * T - R by linarith) (hmem _ (mem_ball_zero_iff.2 (hs₁ p hp)))
    have hfib : GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) (p, f₁ p) = GLUB.fibreDeriv Φ₁ (p, f₁ p) := by
      simp only [GLUB.fibreDeriv, GLUB.flatDeriv]
      rw [hev.mfderiv_eq]
    have hgev : g =ᶠ[𝓝[HeegaardFloer.strip] p] f₁ := by
      filter_upwards [hT, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_snd
        continuous_const).mem_nhds (show p.2 < 2 * T - R₀ by linarith))]
        with a ha hlt using hnear a ha hlt
    have hco : ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
        GLUB.chartA (glueTop T Φ₁ Φ₂) (fun s => L (trianglePoint (s, p.2))) (p, w) =
            GLUB.chartA Φ₁ (fun s => K (trianglePoint (s, p.2))) (p, w) ∧
          GLUB.chartB (glueTop T Φ₁ Φ₂) (fun s => L (trianglePoint (s, p.2))) (p, w) =
            GLUB.chartB Φ₁ (fun s => K (trianglePoint (s, p.2))) (p, w) := fun w hw => by
      obtain ⟨a₁, a₂⟩ := chartA_chartB_congr_path (Φ := Φ₁)
        (J := fun s => L (trianglePoint (s, p.2))) (J' := fun s => K (trianglePoint (s, p.2)))
        (q := (p, w)) (by
          simp only [trianglePoint, ← Orientation.stripPoint_eq_stripMap]
          exact hLK p hp.1 hle.le)
      obtain ⟨b₁, b₂⟩ := hJ.coefficients_left (T := T) (fun s => L (trianglePoint (s, p.2)))
        (q := (p, w)) (show p.2 < 2 * T - R by linarith) (hmem w hw)
      exact ⟨b₁.trans a₁, b₂.trans a₂⟩
    have keyX : ∀ φ ψ : ℝ × ℝ → X, (if T ≤ p.2 then φ (p.1, p.2 - 2 * T) else ψ p) = ψ p :=
      fun φ ψ => if_neg (not_le.2 hle)
    have key : ∀ φ ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        (if T ≤ p.2 then φ (p.1, p.2 - 2 * T) else ψ p) = ψ p := fun φ ψ => if_neg (not_le.2 hle)
    refine ⟨Eq.trans ?_ (keyX r₂.map (triangleRep Φ₁ K f₁).map).symm,
      Eq.trans ?_ (key r₂.frame (triangleRep Φ₁ K f₁).frame).symm,
      Eq.trans ?_ (key r₂.coframe (triangleRep Φ₁ K f₁).coframe).symm,
      Eq.trans ?_ (key r₂.potential (triangleRep Φ₁ K f₁).potential).symm⟩
    · rw [map_triangleRep, map_triangleRep, hgp]
      exact hev.eq_of_nhds
    · show (triangleRep (glueTop T Φ₁ Φ₂) L g).frame p = (triangleRep Φ₁ K f₁).frame p
      rw [frame_triangleRep, frame_triangleRep, hgp, hfib]
    · show ContinuousLinearMap.inverse (GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) (p, g p)) =
        ContinuousLinearMap.inverse (GLUB.fibreDeriv Φ₁ (p, f₁ p))
      rw [hgp, hfib]
    · show (triangleRep (glueTop T Φ₁ Φ₂) L g).potential p = (triangleRep Φ₁ K f₁).potential p
      rw [show (triangleRep (glueTop T Φ₁ Φ₂) L g).potential p = _ from
          Continuation.potential_memberRep p,
        show (triangleRep Φ₁ K f₁).potential p = _ from Continuation.potential_memberRep p, hgp,
        hgev.fderivWithin_eq hgp]
      simp only [Continuation.potentialField]
      rw [Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball (hs₁ p hp))
          fun w hw => (hco w hw).1),
        Filter.EventuallyEq.fderiv_eq (mem_of_superset (hball (hs₁ p hp))
          fun w hw => (hco w hw).2)]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Gluing a strip of the joining `S` at the last corner, written last, multiplies the orientation
`o` by that of the strip in `oac`, for the families `L T` over the triangle in place of `K`. -/
def HasJoiningLaw {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
    (oac : CoherentOrientation 𝒥 Tα Tγ) (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (L : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v v' : ↥(Tα ∩ Tγ)⦄
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tα Tγ (v : X) v')
    (r r' : StripRep d X) (b b' : StripBorder d) (R : ℝ),
    IsOverTriangle r K ψ → r'.IsOver φ → IsTriangleStatic r K Jab Jbc Jac R →
    r'.IsStaticBeyond R → (∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, R) = r'.frame (s, -R)) →
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
    b'.IsFraming (fieldOperator (familyLead r' S) r'.potential) (stripSections d)
        (stripTargets d) (stripForms d) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y v',
        IsOverTriangle (glueOutgoing r r' T) (L T) χ →
          o.sign χ (L T) (glueOutgoing r r' T) (b.append (outgoingBorder b' T)) =
            StripRep.gluingSign b b' (o.sign ψ K r b * familySign oac φ r' S b')

/-- **The sign of the glued section.**  Two rigid sections of a triangle and of a strip of a joining
that are zero late, moved apart and added, have the product of their signs. -/
theorem exists_sign_glueTop_joining {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v z : ↥(Tα ∩ Tγ)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) {oac : CoherentOrientation 𝒥 Tα Tγ}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {L : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {R' N M T₀ : ℝ}
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {φ : WhitneyClass Tα Tγ (v : X) z}
    (hlaw : HasJoiningLaw o oac Jab Jbc Jac K L S) (hK : K ∈ 𝒦) (hL : ∀ᶠ T in atTop, L T ∈ 𝒦)
    (hLK : ∀ᶠ T in atTop, ∀ q ∈ HeegaardFloer.strip, q.2 ≤ T →
      L T (stripPoint q) = K (stripPoint q))
    (hLS : ∀ᶠ T in atTop, ∀ q ∈ HeegaardFloer.strip, T ≤ q.2 →
      L T (stripPoint q) = S (q.2 - 2 * T) q.1)
    (hJ : IsJoinedTop Tα Tβ Tγ (x : X) y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hKab : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint q) = Jab q.1)
    (hKac : ∀ q ∈ HeegaardFloer.strip, T₀ ≤ q.2 → K (stripPoint q) = Jac q.1)
    (hKbc : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint (cornerPoint q)) = Jbc q.1)
    (hN : 1 ≤ N) (hRN : R < N) (hs₁ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f₁ q‖ < ρ)
    (hs₂ : ∀ q ∈ HeegaardFloer.strip, ‖f₂ q‖ < ρ)
    (hf₁ : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → f₁ q = 0)
    (hf₂ : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -N → f₂ q = 0)
    (hψ : IsOverTriangle (triangleRep Φ₁ K f₁) K ψ)
    (hb₁ : (noBorder d).IsFraming (triangleOperator (triangleRep Φ₁ K f₁) K) (triangleSections d)
      (triangleTargets d) (triangleForms d))
    (hr₂ : ∀ q ∈ HeegaardFloer.strip, AgreeAt r₂ (memberRep Φ₂ S f₂) q q)
    (hφ : r₂.IsOver φ) (hM : r₂.IsStaticBeyond M)
    (hb₂ : (noBorder d).IsFraming (fieldOperator (familyLead r₂ S) r₂.potential) (stripSections d)
      (stripTargets d) (stripForms d)) :
    ∀ᶠ T in atTop, ∀ g : ℝ × ℝ → Fin d → ℂ,
      (∀ q ∈ FloerAnalysis.triangleStrip, g q = f₁ q + f₂ (q + (0, -(2 * T)))) →
      ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y z,
      IsOverTriangle (triangleRep (glueTop T Φ₁ Φ₂) (L T) g) (L T) χ →
      (noBorder d).IsFraming (triangleOperator (triangleRep (glueTop T Φ₁ Φ₂) (L T) g) (L T))
        (triangleSections d) (triangleTargets d) (triangleForms d) →
        o.sign χ (L T) (triangleRep (glueTop T Φ₁ Φ₂) (L T) g) (noBorder d) =
          o.sign ψ K (triangleRep Φ₁ K f₁) (noBorder d) * familySign oac φ r₂ S (noBorder d) := by
  have hfz : ∀ q ∈ cornerZone N, f₁ q = 0 := fun q hq => hf₁ q hq.1 (.inr hq.2.le)
  have hflat := isCornerFlat_triangleRep hJ.fst hab hN hRN hfz
  have hfr := isFramedOn_triangle hψ
  -- a common time of standing still
  obtain ⟨M', hM', hMN, hMT⟩ : ∃ M' : ℝ, M ≤ M' ∧ N + 4 ≤ M' ∧ T₀ ≤ M' :=
    ⟨max M (max (N + 4) T₀), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hst := isTriangleStatic_cornerStill_triangleRep hJ.fst hab hN hRN hf₁ hfr hKab hKac hKbc
    hMN hMT
  -- the empty border in the mixed frame
  have hno : ∀ (r r' : StripRep d X),
      (noBorder d).transport (r.reframe r' 0) (r'.reframe r 0) = noBorder d := fun r r' =>
    Orientation.eq_noBorder rfl rfl
  have hb₁' := isFraming_cornerStill hψ hflat hb₁
  have hsign₁ := sign_cornerStill o hK hψ hflat hb₁
  rw [hno] at hb₁' hsign₁
  -- the seam
  have hseam : ∀ s ∈ Icc (0 : ℝ) 1,
      (cornerStill (triangleRep Φ₁ K f₁) K N).frame (s, M') = r₂.frame (s, -M') := fun s hs => by
    have hmem : ((s, M') : ℝ × ℝ) ∈ FloerAnalysis.triangleStrip := ⟨⟨hs, mem_univ _⟩, fun h => by
      have h2 : M' = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith⟩
    have hout : ((s, M') : ℝ × ℝ) ∉ cornerZone N := fun hz => by
      have h2 : |M'| < 1 / 4 := (cornerZone_subset hN hz).2
      rw [abs_of_nonneg (by linarith)] at h2
      linarith
    have hstrip : ((s, -M') : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨hs, mem_univ _⟩
    rw [(cornerStill_of_notMem hout).2.1, (hr₂ _ hstrip).2.1, frame_triangleRep,
      Continuation.frame_memberRep,
      hf₁ _ hmem (.inl (show N ≤ |M'| by rw [abs_of_nonneg (by linarith)]; linarith)),
      hf₂ _ hstrip (show -M' ≤ -N by linarith)]
    exact fibreDeriv_seam_top hJ hs (by linarith) (by linarith)
  obtain ⟨T₂, hT₂⟩ := hlaw ψ φ _ r₂ (noBorder d) (noBorder d) M'
    (isOverTriangle_cornerStill hψ hflat) hφ hst (isStaticBeyond_of_le hM hM') hseam hb₁' hb₂
  filter_upwards [hL, hLK, hLS, eventually_ge_atTop T₂, eventually_ge_atTop (N + 4)] with
    T hLT hTK hTS hT2 hTN g hg χ hχ hfr₀
  -- the glued representative
  have hag : ∀ q ∈ FarFloer.ContactIndependence.triangleStrip,
      AgreeAt (triangleRep (glueTop T Φ₁ Φ₂) (L T) g)
        (glueOutgoing (triangleRep Φ₁ K f₁) r₂ T) q q :=
    fun q hq => agreeAt_glueTop_joining hJ hTK hTS (by linarith) (show N < T by linarith)
      hs₁ hs₂ (fun a ha hNa => hf₁ a ha (.inl (hNa.trans (le_abs_self _)))) hf₂ hg hr₂ hq
  have hlow : ∀ q ∈ cornerZone N, q.2 < T := fun q hq => by
    have := abs_lt.1 (cornerZone_subset hN hq).2
    linarith [this.2]
  have hzone : ∀ q ∈ cornerZone N, AgreeAt (triangleRep (glueTop T Φ₁ Φ₂) (L T) g)
      (triangleRep Φ₁ K f₁) q q := fun q hq => by
    have hlt : ¬ T ≤ q.2 := not_le.2 (hlow q hq)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hag q hq.1
    exact ⟨h₁.trans (if_neg hlt), h₂.trans (if_neg hlt), h₃.trans (if_neg hlt),
      h₄.trans (if_neg hlt)⟩
  have hKz : ∀ q ∈ cornerZone N, L T (stripPoint q) = K (stripPoint q) := fun q hq =>
    hTK q hq.1.1 (hlow q hq).le
  have hflatG := isCornerFlat_congr_family (isCornerFlat_congr hflat hzone) hKz
  -- the mixed frame at the glued section
  have hsignG := sign_cornerStill o hLT hχ hflatG hfr₀
  have hfrG := isFraming_cornerStill hχ hflatG hfr₀
  rw [hno] at hsignG hfrG
  -- the spliced representative
  have hagS : ∀ q ∈ FarFloer.ContactIndependence.triangleStrip,
      AgreeAt (glueOutgoing (cornerStill (triangleRep Φ₁ K f₁) K N) r₂ T)
        (cornerStill (triangleRep (glueTop T Φ₁ Φ₂) (L T) g) (L T) N) q q := by
    intro q hq
    rw [cornerStill_congr_family hKz]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hag q hq
    by_cases hle : T ≤ q.2
    · have hz : q ∉ cornerZone N := fun hz => absurd (hlow q hz) (not_lt.2 hle)
      obtain ⟨k₁, k₂, k₃, k₄⟩ := cornerStill_of_notMem
        (r := triangleRep (glueTop T Φ₁ Φ₂) (L T) g) (K := K) hz
      exact ⟨((if_pos hle).trans (if_pos hle).symm).trans (k₁.trans h₁).symm,
        ((if_pos hle).trans (if_pos hle).symm).trans (k₂.trans h₂).symm,
        ((if_pos hle).trans (if_pos hle).symm).trans (k₃.trans h₃).symm,
        ((if_pos hle).trans (if_pos hle).symm).trans (k₄.trans h₄).symm⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := cornerStill_congr (K := K) hN hzone (p := q)
        ⟨h₁.trans (if_neg hle), h₂.trans (if_neg hle), h₃.trans (if_neg hle),
          h₄.trans (if_neg hle)⟩
      exact ⟨(if_neg hle).trans k₁.symm, (if_neg hle).trans k₂.symm, (if_neg hle).trans k₃.symm,
        (if_neg hle).trans k₄.symm⟩
  have hχG := isOverTriangle_cornerStill hχ hflatG
  have hlawT := hT₂ T hT2 χ (isOverTriangle_congr_triangle hχG hagS)
  rw [show (noBorder d).append (outgoingBorder (noBorder d) T) = noBorder d from
      Orientation.eq_noBorder rfl rfl,
    sign_congr_triangle o hLT hχG hagS (b := noBorder d) rfl
      (fun ξ ξ' _ => funext fun i => i.elim0) hfrG, hsignG, hsign₁] at hlawT
  rw [hlawT]
  simp [show (noBorder d).m = 0 from rfl]

end RefinedNotions

end
