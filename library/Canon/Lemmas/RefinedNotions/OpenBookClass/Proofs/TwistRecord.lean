/-
The record of a twist, with the image of the class of its first book.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PlacedTriple
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TwistHandle
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TwistTop
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WindowTriangle

/-!
# The record of a twist

Let the twist of an annulus be removed from an open book.  The given manifold is then a surgery on
the new one.  Both books have contact diagrams on one surface, and these are the two diagrams of a
triple of the two-handle of this surgery, read backwards.  The maps of this triple carry the class
of the given book to that of the new one.

## Main result

* `RefinedNotions.OpenBookClass.exists_twistRecord`
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FurtherProofs.ContactClass
open FurtherTheory.FloerNaturality (MarkedSurface)
open FloerAnalysis.AnalyticBridge (IsRegular)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FurtherProofs.FloerNaturality (markedMulti)
open scoped Manifold ContDiff Real Topology ENNReal

noncomputable section

namespace RefinedNotions.OpenBookClass

section Surface

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X'.carrier 1} {T : Knot.Tube K}
  {E : DualTube X' X T} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} {a : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S} {Q : Set S}
  {i₀ : Fin d} {κ ε k : ℝ} {z : S} {θ : S → X.carrier} {H₁ H₂ : Set X.carrier}
  {H₁' H₂' : Set X'.carrier} {p p' : Fin d → S}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {α' : (x : X'.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  (hS : IsTwistSurface a G B Q i₀ κ z) (hs : IsSlowTwist G B i₀ κ ε k)
  (hoff : ∀ i ≠ i₀, G i (-Real.arccos k, κ) ∉ circleSet a)
  (hb : IsContactPair X.orientation α θ H₁ H₂ a (levelCircles G κ) z p)
  (hc : IsContactPair X'.orientation α' (E.toBase ∘ θ) H₁' H₂' a (slowCircles G B i₀ κ ε k) z p')

/-- No sphere passes through the crossings of the triple of a twist. -/
theorem isGeneric_twistTriple :
    IsGeneric (twistTriple hS hs hoff hb.isDiagram hc.isDiagram) (MarkedSurface.refl S) := by
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · exact hb.sphere_eq_const
  · exact hc.sphere_eq_const

/-- **A choice with one triangle** for the triple of a twist, near the complex structure. -/
theorem exists_nhds_twistChoice [Fact (1 ≤ (3 : ℝ≥0∞))] {V : Fin d → Set S}
    (hV : HasWindowTriangles (toBasedMulti (twistTriple hS hs hoff hb.isDiagram hc.isDiagram)) G 0 π
      ![fun _ => Real.arccos k, fun _ => crossAngle κ 0 0, fun _ => crossAngle κ ε k] V)
    (Δ : MultiAnalyticData (twistTriple hS hs hoff hb.isDiagram hc.isDiagram))
    {x : (twistTriple hS hs hoff hb.isDiagram hc.isDiagram).Generator 0 1}
    {v : (twistTriple hS hs hoff hb.isDiagram hc.isDiagram).Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun i => G i (crossAngle κ 0 0, κ))
    (hv : v.1 = SymmetricProductSpace.mk fun i =>
      G i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k))) :
    ∃ θ, ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)), ∀ J₁ ∈ O, ∀ J₃ ∈ O,
      (Δ.pairData 0 1 (by decide)).IsPath J₁ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
        HasTriangleChoice Δ (0 : Fin 1) J₁ J₃ x θ v := by
  obtain ⟨q, em, H, hH, hcorner⟩ := exists_isOnceCrossed_twist hS hs hoff hb.isDiagram hc.isDiagram
  have : CompactSpace S := (twistTriple hS hs hoff hb.isDiagram hc.isDiagram).isOfType.compactSpace
  have hadm := isAdmissible_twistTriple hS hs hoff hb.isDiagram hc.isDiagram
  have hf := (twistTriple hS hs hoff hb.isDiagram hc.isDiagram).isCurveFamily_curve
  have hε : ε ∈ Ico (0 : ℝ) (1 / 16) := ⟨hs.slope_mem.1.le, hs.slope_mem.2⟩
  have hmeet : ∀ i, slowCircles G B i₀ κ ε k i (Circle.exp (Real.arccos k)) =
      levelCircles G κ i (Circle.exp (Real.arccos k)) := fun i => by
    rw [hS.level_exp, hS.slow_exp_of_sin i (Or.inr (Real.sin_arccos k ▸ Real.sqrt_nonneg _)),
      (slowHeight_eq_iff hs.slope_mem.1.ne').2 (Real.cos_arccos (le_trans (by norm_num)
        hs.shift_mem.1.le) (hs.shift_mem.2.le.trans (by norm_num)))]
  refine ⟨⟨SymmetricProductSpace.mk fun i => levelCircles G κ i (Circle.exp (Real.arccos k)),
    ⟨_, fun i => mem_range_self _, rfl⟩, ⟨_, fun i => ⟨_, hmeet i⟩, rfl⟩⟩, ?_⟩
  exact exists_nhds_hasTriangleChoice (N := twistTriple hS hs hoff hb.isDiagram hc.isDiagram) rfl
    hadm (hS.isTripleWindow hs) (fun _ i t r _ hr => hS.basepoint_ne i (t, r) hr) hV hH
    (hasTopClass_of_hasSubordinatePosition rfl (hadm.pair _) _ (hasSubordinatePosition_symm
      (hf 2).injective (fun i => ⟨(hf 1).continuous i, (hf 1).injective i⟩)
      (hasSubordinatePosition hS hs))) Δ (hx.trans (congrArg _ (funext fun i => by
        change _ = a i (Circle.exp (crossAngle κ 0 0))
        rw [hS.lower_crossAngle ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩, slowHeight,
          zero_mul, add_zero]))) rfl
    (hv.trans (congrArg _ (funext fun i => (hS.lower_crossAngle hε hs.shift_mem i).symm)))
    fun i => SymmetricProductSpace.mem_points_mk.2 ⟨em i, (hS.level_exp _ _).trans (hcorner i).symm⟩

variable (hD : IsTurnedTriple E (twistTriple hS hs hoff hb.isDiagram hc.isDiagram) H₂ᶜ θ)
  (hU : MOV.IsSide (M := (reversed X).toClosed) H₂ᶜ)
  (hX : MOV.IsSide (M := (reversed X').toClosed) (E.toBase '' H₂ᶜ))
  (Δ : MultiAnalyticData (markedMulti (twistTriple hS hs hoff hb.isDiagram hc.isDiagram)
    (MarkedSurface.refl S)))

/-- The diagram of the first book is a contact diagram. -/
theorem isContactDiagram_surgered
    (hp : SymmetricProductSpace.mk p ∈ torus (range ∘ a) ∩ torus (range ∘ levelCircles G κ)) :
    IsContactDiagram X.orientation α
      (surgeredDiagram hD hU (isGeneric_twistTriple hS hs hoff hb hc) Δ)
      ⟨SymmetricProductSpace.mk p, hp⟩ := by
  have h := hb.isContactDiagram (Δ.exists_isNearlySymmetric.imp fun _ h => h 0 1)
    (Δ.pairData 0 1 (by decide)).meetsEveryRegion (Δ.w_mem 0)
    (Δ.pairData 0 1 (by decide)).disjoint_closure hp
  obtain ⟨n, L, ρ, hρ, hu, hl, h⟩ := h
  have e1 : closure H₂ᶜ = H₁ := by
    have h1 := MOV.interior_fst_eq hb.isDiagram.complexStructure.isHeegaardSplitting
    have h2 := (MOV.closure_interior_fst (M := (reversed X).toClosed)
      hb.isDiagram.complexStructure.isHeegaardSplitting).1
    rwa [h1] at h2
  exact ⟨n, L, ρ, hρ, (compl_compl H₂).trans hu, e1.trans hl, h⟩

/-- The diagram of the second book is a contact diagram. -/
theorem isContactDiagram_base (hH : E.toBase '' H₂ᶜ = H₂'ᶜ)
    (hp : SymmetricProductSpace.mk p' ∈ torus (range ∘ a) ∩
      torus (range ∘ slowCircles G B i₀ κ ε k)) :
    IsContactDiagram X'.orientation α'
      (baseDiagram hD hX (isGeneric_twistTriple hS hs hoff hb hc) Δ)
      ⟨SymmetricProductSpace.mk p', hp⟩ := by
  have h := hc.isContactDiagram (Δ.exists_isNearlySymmetric.imp fun _ h => h 0 2)
    (Δ.pairData 0 2 (by decide)).meetsEveryRegion (Δ.w_mem 0)
    (Δ.pairData 0 2 (by decide)).disjoint_closure hp
  obtain ⟨n, L, ρ, hρ, hu, hl, h⟩ := h
  have e1 : closure (E.toBase '' H₂ᶜ) = H₁' := by
    have h1 := MOV.interior_fst_eq hc.isDiagram.complexStructure.isHeegaardSplitting
    have h2 := (MOV.closure_interior_fst (M := (reversed X').toClosed)
      hc.isDiagram.complexStructure.isHeegaardSplitting).1
    rwa [h1, ← hH] at h2
  have e2 : (E.toBase '' H₂ᶜ)ᶜ = H₂' := by rw [hH, compl_compl]
  exact ⟨n, L, ρ, hρ, e2.trans hu, e1.trans hl, h⟩

/-- **The record of a twist on its surface** carries the class of the first book to that of the
second one. -/
theorem exists_nhds_carriesClass [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hK : TurnedTwoHandleTriple.IsDualCore (E.toBase '' H₂ᶜ)ᶜ
      (fun i => E.toBase ∘ θ ∘ slowCircles G B i₀ κ ε k i) (range (K 0)))
    {V : Fin d → Set S}
    (hV : HasWindowTriangles (toBasedMulti (twistTriple hS hs hoff hb.isDiagram hc.isDiagram)) G 0 π
      ![fun _ => Real.arccos k, fun _ => crossAngle κ 0 0, fun _ => crossAngle κ ε k] V) :
    ∃ O₀ ∈ 𝓝 (complexStructurePath (surgeredDiagram hD hU (isGeneric_twistTriple hS hs hoff hb hc)
      Δ).SymProduct), ∃ O ∈ 𝓝 (complexStructurePath (baseDiagram hD hX (isGeneric_twistTriple hS hs
        hoff hb hc) Δ).SymProduct), ∀ J₀ ∈ O₀, ∀ J ∈ O,
      IsRegular (surgeredDiagram hD hU (isGeneric_twistTriple hS hs hoff hb hc) Δ) i₀.pos J₀ →
      IsRegular (baseDiagram hD hX (isGeneric_twistTriple hS hs hoff hb hc) Δ) i₀.pos J →
      ∀ {W : BasedCobordism X' X} {c : X'.carrier × unitInterval → W.bordism.carrier}
        (hW : W.IsTwoHandle T c),
        (∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)) →
      ∃ σ : TurnedTwoHandleTriple hW
        (surgeredDiagram hD hU (isGeneric_twistTriple hS hs hoff hb hc) Δ) J₀
        (baseDiagram hD hX (isGeneric_twistTriple hS hs hoff hb hc) Δ) J,
        CarriesClass σ ⟨_, hS.mk_mem_level⟩ ⟨_, hS.mk_mem_slow hs⟩ := by
  have hchoice := exists_nhds_twistChoice hS hs hoff hb hc hV Δ (x := ⟨_, hS.mk_mem_level⟩)
    (v := ⟨_, hS.mk_mem_slow hs⟩) rfl rfl
  obtain ⟨θ', O, hO, hchoice⟩ := hchoice
  refine ⟨O, hO, O, hO, fun J₀ h₀ J h hJ₀ hJ W c hW hE => ?_⟩
  let σ := turnedTwoHandleTriple hD hU hX (isGeneric_twistTriple hS hs hoff hb hc) Δ hW hE
    (fun _ => hasSubordinatePosition hS hs) hK hJ₀.1 hJ.1
  have hσ : HasTriangleChoice (FloerTheory.TriangleEdges.tripleData σ.toTripleData i₀.pos) 0 J₀ J
    ⟨_, hS.mk_mem_level⟩ θ' ⟨_, hS.mk_mem_slow hs⟩ := hchoice J₀ h₀ J h hJ₀.1 hJ.1
  exact ⟨σ, hσ.carriesClass σ hJ₀ hJ ((carries_id_iff _ _).2 rfl)⟩

include hD hU hX in
/-- **The record of a twist on its surface**, with its two contact diagrams. -/
theorem exists_surfaceRecord (hz : θ z = X.basepoint) (hH : E.toBase '' H₂ᶜ = H₂'ᶜ)
    (hp : p = fun i => G i (crossAngle κ 0 0, κ))
    (hp' : p' = fun i => G i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k)))
    (hK : TurnedTwoHandleTriple.IsDualCore (E.toBase '' H₂ᶜ)ᶜ
      (fun i => E.toBase ∘ θ ∘ slowCircles G B i₀ κ ε k i) (range (K 0)))
    {V : Fin d → Set S}
    (hV : HasWindowTriangles (toBasedMulti (twistTriple hS hs hoff hb.isDiagram hc.isDiagram)) G 0 π
      ![fun _ => Real.arccos k, fun _ => crossAngle κ 0 0, fun _ => crossAngle κ ε k] V) :
    ∃ (D₀ : AnalyticDiagram (-X.orientation)) (x : D₀.Generator)
      (D : AnalyticDiagram (-X'.orientation)) (y : D.Generator) (hd : 0 < D₀.genus + 1 - 1)
      (hd' : 0 < D.genus + 1 - 1),
      IsContactDiagram X.orientation α D₀ x ∧ IsContactDiagram X'.orientation α' D y ∧
      D₀.inclusion D₀.basepoint = X.basepoint ∧ D.inclusion D.basepoint = X'.basepoint ∧
      ∃ O₀ ∈ 𝓝 (complexStructurePath D₀.SymProduct), ∃ O ∈ 𝓝 (complexStructurePath D.SymProduct),
        ∀ J₀ ∈ O₀, ∀ J ∈ O, IsRegular D₀ hd J₀ → IsRegular D hd' J →
        ∀ {W : BasedCobordism X' X} {c : X'.carrier × unitInterval → W.bordism.carrier}
          (hW : W.IsTwoHandle T c),
          (∀ q, E.toBase q ∉ T.closedTube → W.bordism.outEnd q = c (E.toBase q, 1)) →
          ∃ σ : TurnedTwoHandleTriple hW D₀ J₀ D J, CarriesClass σ x y := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  subst hp hp'
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData
    (markedMulti (twistTriple hS hs hoff hb.isDiagram hc.isDiagram) (MarkedSurface.refl S))
  refine ⟨surgeredDiagram hD hU (isGeneric_twistTriple hS hs hoff hb hc) Δ, ⟨_, hS.mk_mem_level⟩,
    baseDiagram hD hX (isGeneric_twistTriple hS hs hoff hb hc) Δ, ⟨_, hS.mk_mem_slow hs⟩, i₀.pos,
    i₀.pos, isContactDiagram_surgered hS hs hoff hb hc hD hU Δ hS.mk_mem_level,
    isContactDiagram_base hS hs hoff hb hc hD hX Δ hH (hS.mk_mem_slow hs), hz,
    (congrArg E.toBase hz).trans E.toBase_basepoint,
    exists_nhds_carriesClass hS hs hoff hb hc hD hU hX Δ hK hV⟩

end Surface

variable {X X' : BasedThreeManifold} {n : ℕ} {L : Knot.Link (𝓡 3) X.carrier n} {T : Knot.Tube L}
  {ρ : X.carrier → ℂ} {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
  {L' : Knot.Link (𝓡 3) X'.carrier n} {T' : Knot.Tube L'} {ρ' : X'.carrier → ℂ}
  {H' : ℝ → X'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} {A : ℂ → X.carrier} {ι : X.carrier → X'.carrier}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {α' : (x : X'.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The record of a twist.**  The given manifold is a surgery on the new one along the core `K` of
the annulus.  Both have contact diagrams for which, with regular paths near the complex structure,
some triple of the two-handle carries the class of the given book to that of the new one. -/
theorem exists_twistRecord (h : IsTurnedBook X.orientation T ρ H)
    (hA : IsTwistAnnulus X.orientation L ρ A) (h' : IsTurnedBook X'.orientation T' ρ' H')
    (hU : IsUntwisted X.orientation T ρ H X'.orientation T' ρ' H' A ι)
    (hα : IsSupportingOpenBook X.orientation α L ρ)
    (hα' : IsSupportingOpenBook X'.orientation α' L' ρ') (hι : ι X.basepoint = X'.basepoint)
    (hL : X.basepoint ∉ L.carrier) (hρ : ρ X.basepoint = -1)
    (hwA : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → A z ≠ X.basepoint) :
    ∃ (K : Knot.Link (𝓡 3) X'.carrier 1) (P : Knot.Tube K) (E : DualTube X' X (backTurn P))
      (V : Knot.Tube E.knot), (∀ p, V 0 p ∈ sweep H A '' (Ioo (-π) 0 ×ˢ ring)) ∧
      (∀ p, E.tube 0 p ∈ V.closedTube) ∧ (∀ q ∉ V.closedTube, E.toBase q = ι q) ∧
      P.PreservesOrientation X'.orientation ∧
      (∀ t, K 0 t = H' (-(π / 2)) (ι (A (3 / 2 * Circle.exp t)))) ∧
      (∀ t w, ρ' (P 0 (t, w)) = Complex.I *
        Complex.exp (Complex.I * (Knot.radialShrink 1 (2 * Knot.radialShrink 1 w)).re)) ∧
      ∃ (D₀ : AnalyticDiagram (-X.orientation)) (x : D₀.Generator)
        (D : AnalyticDiagram (-X'.orientation)) (y : D.Generator) (hd : 0 < D₀.genus + 1 - 1)
        (hd' : 0 < D.genus + 1 - 1),
        IsContactDiagram X.orientation α D₀ x ∧ IsContactDiagram X'.orientation α' D y ∧
        D₀.inclusion D₀.basepoint = X.basepoint ∧ D.inclusion D.basepoint = X'.basepoint ∧
        ∃ O₀ ∈ 𝓝 (complexStructurePath D₀.SymProduct), ∃ O ∈ 𝓝 (complexStructurePath D.SymProduct),
          ∀ J₀ ∈ O₀, ∀ J ∈ O, IsRegular D₀ hd J₀ → IsRegular D hd' J →
          ∀ {W : BasedCobordism X' X} {c : X'.carrier × unitInterval → W.bordism.carrier}
            (hW : W.IsTwoHandle (backTurn P) c),
            (∀ q, E.toBase q ∉ (backTurn P).closedTube → W.bordism.outEnd q = c (E.toBase q, 1)) →
            ∃ σ : TurnedTwoHandleTriple hW D₀ J₀ D J, CarriesClass σ x y := by
  obtain ⟨K, P, E, V, hV₀, hE, hEι, ho, hK, hP, d, i₀, S, _, _, _, _, a, G, B, Q, κ, z, θ, hS, hb,
    hz, hH, ε₀, hε₀, hrec⟩ := exists_twistHandle h hA h' hU hα hα' hι hL hρ hwA
  refine ⟨K, P, E, V, hV₀, hE, hEι, ho, hK, hP, ?_⟩
  obtain ⟨k, hk, hoff⟩ := hS.exists_shift hb.isDiagram (lt_min hε₀ one_pos) (min_le_right _ _)
  have hk : k ∈ Ioo (-ε₀) ε₀ := ⟨(neg_le_neg (min_le_left _ _)).trans_lt hk.1,
    hk.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hs, -⟩ := hrec (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩ k hk
  obtain ⟨ε, htri, hε⟩ := ((hS.eventually_hasWindowTriangles (o' := -X'.orientation)
    (θ' := E.toBase ∘ θ) (H₁' := {q | q ∈ ⋃ i, range (L' i) ∨ (ρ' q).im ≤ 0})
    (H₂' := {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im}) hs.shift_mem (fun i _ => hoff i)
      hb.isDiagram).and (Ioo_mem_nhdsGT hε₀)).exists
  obtain ⟨hs, hc, hrec⟩ := hrec ε hε k hk
  obtain ⟨hD, hD₁, hD₂, -, hcore⟩ := hrec fun i _ => hoff i
  obtain ⟨V, hV⟩ := htri hs hc.isDiagram
  exact exists_surfaceRecord hS hs (fun i _ => hoff i) hb hc hD hD₁ hD₂ hz hH rfl rfl hcore hV

end RefinedNotions.OpenBookClass

end
