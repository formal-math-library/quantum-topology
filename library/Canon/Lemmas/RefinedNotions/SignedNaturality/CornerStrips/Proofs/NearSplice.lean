/-
The sign of a triangle with a long neck near a triangle followed by a strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedPath
import Canon.Lemmas.FloerApplications.Signs.MemberLinearisation
import Canon.Lemmas.FloerApplications.Signs.Triangle.CentredSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Breaking
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Inputs
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Proofs.TopPieces
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Proofs.RigidPieces
import Canon.Lemmas.FloerAnalysis.TRI.NearZeros
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.InsertedFamily
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.NeckSign

/-!
# The sign near a triangle followed by a strip

A triangle of a family with a joining inserted at the top vertex, with a long neck, that is near a
rigid triangle followed by a rigid strip of the joining has the product of the two signs.

## Main results

* `RefinedNotions.exists_sign_near_splice`: the product of the signs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs
open FloerAnalysis.Continuation (discs)
open GLUB (IsSplicedAt stripCurve)

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Jij Jjl J Jij' Jjl' J' : D.PathOn} {F : D.FamilyOn}
  {S : ℝ → D.PathOn} {T₀ T' : ℝ} {A : Set (D.Generator i j)} {B : Set (D.Generator j l)}
  {C : Set (D.Generator i l)} {M : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
  {Pab Pbc Pac Pab' Pbc' Pac' P : Set D.PathOn} {𝒦 : Set D.FamilyOn}
  {oab : CoherentOrientation Pab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation Pbc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation Pac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {oab' : CoherentOrientation Pab' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc' : CoherentOrientation Pbc' (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac' : CoherentOrientation Pac' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {õ : CoherentOrientation P (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {G G' : Set (D.Generator i j)}

/-- **The sign near a triangle followed by a strip.**  For long necks a triangle near a rigid
triangle of `F` and a rigid strip of the joining `S` has the product of their signs. -/
theorem exists_sign_near_splice (H : Δ.NeckInputs p Jij Jjl J J' F T₀ S T' A B C M) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (τ : TriangleOrientation oab obc oac Jij Jjl J 𝒦 G)
    (τ' : TriangleOrientation oab' obc' oac' Jij' Jjl' J' 𝒦 G') (eij : Jij' = Jij)
    (ejl : Jjl' = Jjl)
    (hττ' : τ'.toTriangleDeterminantOrientation = τ.toTriangleDeterminantOrientation)
    (hlaw : HasJoiningLaw τ.toTriangleDeterminantOrientation õ Jij Jjl J F
      (fun T => insertTop T F fun s t => S t s) S)
    (hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ P) (hF : F ∈ 𝒦)
    (h𝒦 : ∀ᶠ T in atTop, insertTop T F (fun s t => S t s) ∈ 𝒦)
    {x : D.Generator i j} {y : D.Generator j l} {v z : D.Generator i l} (hx : x ∈ A) (hy : y ∈ B)
    (hv : v ∈ C) (hz : z ∈ C) {c : D.TriClass x y v} {φ : D.DiscClass v z}
    (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    (hcM : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z c k → k ≤ (M : ℤ))
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 0)
    {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c)
    (hw : w ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v.1 z.1 φ) :
    ∃ δ > 0, ∀ᶠ T in atTop,
      ∀ a ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) (spliceThird c φ),
        IsSplicedAt (stripCurve e u) (stripCurve e w) δ 0 (2 * T) (stripCurve e a) →
          τ'.triangleSign (insertTop T F fun s t => S t s) (spliceThird c φ) a =
            τ.triangleSign F c u * memberSign õ S φ w := by
  subst eij ejl
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  have hiff : ∀ (ε g : ℝ) (a : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsSplicedAt (stripCurve e u) (stripCurve e w) ε 0 g (stripCurve e a) ↔
        IsSplicedAt (stripCurve id u) (stripCurve id w) ε 0 g (stripCurve id a) :=
    fun _ _ _ => GLUA.isSplicedAt_comp_isometry hisom
  simp only [hiff]
  have hJ := H.joining.eq_bot _ le_rfl ▸ H.path_strip (-T')
  have hJ' := H.joining.eq_top _ le_rfl ▸ H.path_strip T'
  have hL := Δ.isStripFamily_of_isPathJoining hil H.joining H.path_strip
  have hregw := (H.strip v hv z hz φ _ hw 0 hφ).2 rfl
  -- the pieces
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, Q, h, hT₀R, hT'R⟩ := Δ.exists_topPieces
    (F := ⟨F, H.family⟩) hij hjl hil H.path_fst H.path_snd hJ hp hp'
    (Δ.hasTriangleFredholm hij hjl hil H.path_fst H.path_snd hJ hp hp' T₀)
    (Δ.hasTriangleFredholmIndex hij hjl hil H.path_fst H.path_snd hJ hp hp' T₀) hc hu
    ((H.triangle x hx y hy v hv c hcM _ hu 0 hc).2 rfl) H.joining H.path_strip hφ hw hregw
  have hρ0 := h.joined.fst.radius_pos
  have hρ : ρ / 2 < ρ := half_lt_self hρ0
  -- the triangle
  have hS₁ := isTriangleSetting_family Δ hij hjl H.path_fst H.path_snd hJ H.family he
    (x := x) (y := y) (v := v)
  have hQ₁ : IsRigidPiece τ F c u Φ₁ ρ (ρ / 2) (Q false) :=
    FloerTheory.RectangleSigns.isRigidPiece_of_nondegenerate τ hp hp' hF hS₁ h.joined.fst hu
      (h.nondegenerate false) (h.radius_eq false) hρ h.lead_fst h.zero_fst h.sol_fst fun ξ hξ =>
      (isTriangleSpace_triangleModuli Δ hij hjl hil hp hp' H.path_fst H.path_snd hJ H.family he
        c).good _ _ _ _ _ _ h.joined.fst ⟨u, hu⟩ ξ hξ
  -- the strip
  obtain ⟨hwW, hwφ, -⟩ := (Continuation.mem_discs_iff H.joining).1 hw
  have hξD : ∀ q ∈ HeegaardFloer.strip, rep (Q true).sol q = CR.rep (stripEquiv (Q true).sol) q :=
    fun q hq => rep_eq_rep_stripEquiv (Q true).sol hq
  have hsec : TR.IsSectionOf Φ₂ ρ (stripEquiv (Q true).sol) w := by
    refine ⟨⟨ρ / 2 / 2, by linarith, fun q => ?_⟩, fun q hq => ?_⟩
    · by_cases hq : q ∈ HeegaardFloer.strip
      · exact hξD q hq ▸ norm_rep_sol_le h.radius_eq true q
      · rw [CR.rep_of_notMem _ hq, norm_zero]
        positivity
    · rw [← hξD q hq, h.sol_snd q hq]
  obtain ⟨hwsm, hwends⟩ := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds
    (Δ.pairData i l hil) (x := v) (y := z) H.joining H.path_strip hw
  have hdec := Continuation.isDecayingSection_rep h.joined.snd hwsm hwends hsec
  have hbD := Continuation.bijective_fderiv_equation_of_isRegularMember (A := Δ.pairData i l hil)
    (x := v) (y := z) H.joining H.path_strip hp hp' hw hregw (fun _ _ _ _ _ _ hc _ hξ hs =>
      (Continuation.finrank_ker_of_surjective (A := Δ.pairData i l hil) (x := v) (y := z) H.joining
        H.path_strip hp hp' hw hc hξ hs hφ).imp id Nat.cast_eq_zero.1) h.joined.snd hsec
  have hSt := Degeneration.isStraightJoining_of_family (Δ.pairData i l hil) H.joining H.path_strip
  have hrep := isMemberRep_chartMember (τ := 0) hSt h.joined.snd hw hdec (by
    rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  have e0 : (fun t => S (t + 0)) = S := by simp
  rw [e0] at hrep
  have hsm : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  obtain ⟨ℱ, hℱ⟩ := Orientation.exists_framedTori (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve l) (D.transverse i l hil) (hsm i) (hsm l)
  have hb := Continuation.isFraming_noBorder hp hp' hℱ hSt.toIsTamedJoining hrep.isOver (by
    rwa [← hSt.fderiv_eq hp hp' h.joined.snd hwW hdec fun q hq => hsec.2 q hq])
  have hsign := memberSign_eq (o := õ) hI hℱ hSt.toIsTamedJoining hrep (by rwa [e0])
  rw [e0] at hsign
  -- the family with the strip inserted
  have hfam : ∀ᶠ T in atTop, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jij' Jjl' J' (2 * T + max T' 0)
      (insertTop T F fun s t => S t s) := by
    filter_upwards [eventually_gt_atTop T₀, eventually_gt_atTop T'] with T h₁ h₂
    exact H.family.insertTop hL H.one_le h₁ h₂
  have hS₂ := hfam.mono fun T hT => isTriangleSetting_family Δ hij hjl H.path_fst H.path_snd hJ'
    hT he (x := x) (y := y) (v := z)
  have hPj := h.isJoinedPieces (lt_add_one R) hp hp'
  have hcoef : ∀ ε ≥ 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck vertexPunctures T,
      ∃ c : GLUB.Coefficients (puncturedMeasure (gluePunctures vertexPunctures T)) p (Fin D.d → ℂ),
        IsGluedCoefficients Q c (R + 1) (max (Q false).coeff.bound (Q true).coeff.bound) ε ∧
        (∀ q a, c.a q a = triangleLead (glueTop T Φ₁ Φ₂)
          (fun _ : EuclideanSpace ℝ (Fin 0) => insertTop T F fun s t => S t s) q (0, a)) ∧
        ∀ q a, c.b q a = scaledZero (gluePunctures vertexPunctures T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) =>
            insertTop T F fun s t => S t s) q (0, a) := fun ε hε => by
    filter_upwards [eventually_ge_atTop (2 * (R + 1))] with T hT hN
    obtain ⟨c, hc, hc'⟩ := h.exists_glued_coefficients H.family.2.2.2.2
      (fun s hs t ht => (hL.2 s hs t).2.1 ht) hT₀R hT'R (lt_add_one R) hN hT
    exact ⟨c, hc.mono hε, hc'⟩
  obtain ⟨δ₁, hδ₁, hneck⟩ := exists_sign_neck τ.toTriangleDeterminantOrientation (F := ℱ) hlaw hF h𝒦
    (Eventually.of_forall fun T q _ hq => insertTop_stripPoint_of_le hq)
    (by
      filter_upwards [eventually_gt_atTop T₀, eventually_gt_atTop T'] with T h₁ h₂ q hq hle
      exact insertTop_stripPoint_right H.family.2.2.2.2 (fun t ht => H.joining.eq_bot t ht.le)
        (zero_le_one.trans H.one_le) h₂ hq (h₁.trans_le hle))
    hS₁ hS₂ h.joined hρ rfl rfl h.radius_eq hp hp' hPj h.nondegenerate (hcoef 0 le_rfl) hu.1
    hQ₁.isTriangleSection hQ₁.good hQ₁.bijective hI hℱ hSt hdec ⟨w, hwW⟩ hsec.2 hwφ hξD hbD
  obtain ⟨δ₂, hδ₂, hbij⟩ := exists_bijective_neck h.radius_eq hp hp' hPj h.nondegenerate
    (hcoef 0 le_rfl)
  obtain ⟨m, hm, hnorm⟩ := exists_norm_sub_gluedSection_le h.radius_eq hp hp' hPj h.nondegenerate
    fun ε hε => hcoef ε hε.le
  obtain ⟨ε, hε, T₂, hread⟩ := exists_reading_of_close h.joined hρ rfl rfl h.radius_eq h.sol_fst
    h.sol_snd hp hp' (lt_min hm (show 0 < ρ / 2 / 4 by positivity))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hneck, hbij, hnorm (min δ₁ δ₂) (lt_min hδ₁ hδ₂), hS₂, hfam, h𝒦,
    eventually_isLongNeck vertexPunctures, eventually_gt_atTop T₂, eventually_ge_atTop (R + 1)]
    with T hneck hbij hnorm hS₂ hfam hTK hN hT₂ hTR a ha has
  -- the section of the triangle
  have hr := hread T hT₂ hN a has.2
  have hchart := h.joined.isTriangleChart_glue hTR
  have hC : gluePunctures vertexPunctures T = {0} := by simp [gluePunctures, vertexPunctures]
  obtain ⟨ζ, hζ, hgood, hzero⟩ : ∃ ζ :
      PuncturedSections D.d (hN.isSpaced isSpaced_vertexPunctures) p,
      IsTriangleSection (glueTop T Φ₁ Φ₂) ρ (rep ζ) a ∧
        rep ζ ∈ FarFloer.ContactIndependence.triangleSections D.d ∧
        gluedEquation Φ₁ Φ₂ (insertTop T F fun s t => S t s) T ζ = 0 := by
    generalize hN.isSpaced isSpaced_vertexPunctures = hC'
    revert hC'
    rw [hC]
    intro hC'
    obtain ⟨ξ, hξ⟩ := exists_section_triangleModuli (p := p) Δ hij hjl hil hp' H.path_fst
      H.path_snd hJ' hfam he hchart ⟨a, ha⟩ hρ fun q hq => ⟨(hr q hq).1, (hr q hq).2.2.1⟩
    exact ⟨ξ, hξ, (isTriangleSpace_triangleModuli Δ hij hjl hil hp hp' H.path_fst H.path_snd hJ'
      hfam he _).good _ _ _ _ _ _ hchart ⟨a, ha⟩ ξ hξ⟩
  have hclose : ∀ q, ‖rep (ζ - gluedSection Q hN) q‖ ≤ min m (ρ / 2 / 4) := fun q => by
    by_cases hq : q ∈ FloerAnalysis.triangleStrip
    · obtain ⟨r', hr', hle⟩ := hζ.1
      have hΨ : glueTop T Ψ₁ Ψ₂ (q, glueTop T Φ₁ Φ₂ (q, rep ζ q)) = rep ζ q :=
        (hchart.left_inv (q, rep ζ q) (hchart.subset_source
          ⟨hq, mem_ball_zero_iff.2 ((hle q hq).trans_lt hr')⟩)).2
      rw [← hζ.2 q hq] at hΨ
      rw [map_sub, Pi.sub_apply, ← hΨ]
      exact (hr q hq).2.2.2
    · rw [rep_of_notMem _ (by rwa [puncturedStrip_glue rfl rfl]), norm_zero]
      positivity
  have hle : ∀ q, ‖rep ζ q‖ ≤ 3 * (ρ / 2) / 4 := fun q => by
    have h₁ := (hclose q).trans (min_le_right _ _)
    rw [map_sub, Pi.sub_apply] at h₁
    linarith [norm_rep_gluedSection_le rfl rfl h.radius_eq hN q,
      norm_le_norm_add_norm_sub' (rep ζ q) (rep (gluedSection Q hN) q)]
  have hδ := hnorm hN ζ (fun q => (hle q).trans (by linarith)) hzero fun q =>
    (hclose q).trans (min_le_left _ _)
  have hval := hneck hN ζ hgood hle (hδ.trans (min_le_left _ _)) a ha.1 hζ
  have hunit := sign_noBorder_eq_triangleSign τ' hC hS₂ hTK hp hp' ha hchart hζ hgood hzero
    (hbij hN ζ hle (hδ.trans (min_le_right _ _)))
  obtain ⟨hcu, hca⟩ : Quot.mk _ ⟨u, hu.1⟩ = c ∧ Quot.mk _ ⟨a, ha.1⟩ = spliceThird c φ :=
    ⟨hu.2.1, ha.2.1⟩
  rw [hca, hcu] at hval
  rw [← hunit, hsign, ← hQ₁.sign_eq]
  refine Eq.trans ?_ hval
  rw [← hττ']
  rfl

end RefinedNotions

end
