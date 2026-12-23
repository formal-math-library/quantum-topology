/-
The map over the integers of a placed wound triple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TrianglePositive
import Canon.Lemmas.Supplements.ContactIndependence.Proofs.TwoHandleMaps
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PlacedTriple
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundChoice
import Canon.Lemmas.RefinedNotions.OpenBookClass.WoundTriangles
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.IntegralValues
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedMap

/-!
# The map over the integers of a placed wound triple

Let the lower circles, the wound family and the cores of a winding frame be placed at a side of a
surgered manifold, so that they are a triple of the two-handle turned around.  For regular paths
near the complex structure this triple has a map over the integers whose coefficients count
triangles by the distinguished point, with one triangle from each generator of the falling longitude
to the generator of the cores beneath it.  The coefficients may be taken to be, modulo two, those of
a given map over the field with two elements.

## Main results

* `RefinedNotions.OpenBookClass.isTriangleCount_of_hasOneFall`: the coefficients.
* `RefinedNotions.OpenBookClass.exists_nhds_isTriangleCount_of_isMap`: **the map**, for a given one
  modulo two.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame FloerAnalysis.Orientation
open FurtherProofs.ContactClass FarFloer.ContactIndependence
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology ENNReal Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ}
  {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}

/-- Coefficients that vanish where a family over the triangle has no triangles by the distinguished
point, and that are units where it has one, count triangles of the wound family. -/
theorem isTriangleCount_of_hasOneFall {R : Type*} [CommRing R]
    {Δ : MultiAnalyticData (F.bumpTriple n hw)} {J₁ J₂ J₃ : (F.bumpTriple n hw).PathOn} {t : ℝ}
    {L : (F.bumpTriple n hw).FamilyOn}
    (hL : IsTriangleFamily (range ∘ (F.bumpTriple n hw).curve 0)
      (range ∘ (F.bumpTriple n hw).curve 1) (range ∘ (F.bumpTriple n hw).curve 2) Δ.marked
      Δ.nearDiagonal Δ.metric J₁ J₂ J₃ t L)
    (hone : F.HasOneFall hw L) {φ : Gen F.lower (F.wound (bumpShift n)) → Gen F.lower F.core → R}
    (hφ : ∀ x v, φ x v ≠ 0 → ∃ ψ : TriangleClass (torus (range ∘ F.lower))
      (torus (range ∘ F.wound (bumpShift n))) (torus (range ∘ F.core)) x.1
        (F.woundTheta (bumpShift n)) v.1,
      IsTriangleIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) (range ∘ F.core) ψ 0 ∧
      IsTriangleMultiplicity (F.bumpPoint n 1) ψ 0 ∧
      (triangleModuli 𝓘(ℝ, Fin (F.bumpTriple n hw).d → ℂ) L ψ).Nonempty)
    (hφ' : ∀ x v, {u | ∃ ψ : TriangleClass (torus (range ∘ F.lower))
      (torus (range ∘ F.wound (bumpShift n))) (torus (range ∘ F.core)) x.1
        (F.woundTheta (bumpShift n)) v.1, IsTriangleMultiplicity (F.bumpPoint n 1) ψ 0 ∧
        (∀ μ, IsTriangleIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) (range ∘ F.core) ψ μ
          ↔ μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin (F.bumpTriple n hw).d → ℂ) L ψ}.ncard = 1 →
        IsUnit (φ x v)) :
    IsTriangleCount F n φ where
  exists_class x v h := by
    obtain ⟨ψ, hψ, hm, u, hu⟩ := hφ x v h
    obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
    obtain ⟨g, hg, hpos, hmult⟩ := HS.exists_nonneg_isTriangleDomain (B := Δ.marked)
      ((F.bumpTriple n hw).isCurveFamily_curve 0) ((F.bumpTriple n hw).isCurveFamily_curve 1)
      ((F.bumpTriple n hw).isCurveFamily_curve 2) hV hB
      (fun z hz => (hL.2.1 z ⟨Metric.ball_subset_closedBall hz, fun hzv => by
        simp only [mem_insert_iff, mem_singleton_iff] at hzv
        rcases hzv with rfl | rfl | rfl <;> simp at hz⟩).1.2.2.1 0 (left_mem_Icc.2 zero_le_one))
      (fun _ hq => Δ.connectedComponentIn_inter_marked_nonempty hq) hu
    refine ⟨ψ, g, hψ, hg, fun p h0 h1 h2 => ?_, fun p hp => hpos p ?_, ?_⟩
    · exact (hmult p (fun h => (mem_iUnion.1 h).elim h0) (fun h => (mem_iUnion.1 h).elim h1)
        (fun h => (mem_iUnion.1 h).elim h2) _).2 rfl
    · exact ⟨⟨trivial, fun h => hp (.inl h)⟩, fun h => hp (.inr h)⟩
    · exact ((hmult _ (fun h => hw (.inl (.inl h))) (fun h => hw (.inl (.inr h)))
        (fun h => hw (.inr h)) 0).1 hm).symm
  isUnit σ hσ k hk x v hx hv := hφ' x v
    (hone σ k (0 : Fin 1) x ⟨_, F.woundTheta_mem (bumpShift n)⟩ v hσ (by omega) hx rfl hv)

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
  {U : Set X₀.carrier} {e : S → X₀.carrier}
  (hD : IsTurnedTriple E (F.bumpTriple n hw) U e) (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
  (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
  (hY : IsGeneric (F.bumpTriple n hw) (.refl _)) (Δ : MultiAnalyticData (F.bumpTriple n hw))

/-- **The map over the integers** of the placed wound triple, for regular paths near the complex
structure.  Its coefficients modulo two are those of a given map modulo two. -/
theorem exists_nhds_isTriangleCount_of_isMap (hn : 3 ≤ n)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1}) (h : W.IsTwoHandle T c)
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    (hs : HasSubordinatePosition F.core (F.wound (bumpShift n)) (F.bumpPoint n 1) 1)
    (hK : TurnedTwoHandleTriple.IsDualCore (E.toBase '' U)ᶜ (fun i => E.toBase ∘ e ∘ F.core i)
      (range (K 0))) :
    ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
      ∀ (J₀ : (surgeredDiagram hD hU hY Δ).StructurePath)
        (J : (baseDiagram hD hX hY Δ).StructurePath)
        (hJ₀ : AnalyticBridge.IsRegular (surgeredDiagram hD hU hY Δ) F.μ.pos J₀)
        (hJ : AnalyticBridge.IsRegular (baseDiagram hD hX hY Δ) F.μ.pos J), J₀ ∈ O → J ∈ O →
        ∀ (o₁ : (surgeredDiagram hD hU hY Δ).Orientations) (s : X₀.SpinClass)
          (m₂ : (surgeredDiagram hD hU hY Δ).homology J₀ Flavour.hat
              ((surgeredDiagram hD hU hY Δ).spinGenerators s) →ₗ[(ZMod 2)[X]]
            (baseDiagram hD hX hY Δ).homology J Flavour.hat univ),
          (turnedTwoHandleTriple hD hU hX hY Δ h hE (fun _ => hs) hK hJ₀.1 hJ.1).IsMap
            ((surgeredDiagram hD hU hY Δ).spinGenerators s) univ m₂ →
          ∃ (o₀ : (surgeredDiagram hD hU hY Δ).Orientations)
            (o : (baseDiagram hD hX hY Δ).Orientations)
            (m : (surgeredDiagram hD hU hY Δ).integralHomology o₀ J₀ Flavour.hat univ →ₗ[ℤ[X]]
              (baseDiagram hD hX hY Δ).integralHomology o J Flavour.hat univ)
            (φ : Gen F.lower (F.wound (bumpShift n)) → Gen F.lower F.core → ℤ),
            (∀ ⦃x y : (surgeredDiagram hD hU hY Δ).Generator⦄
              (ψ : Cls F.lower (F.wound (bumpShift n)) x y),
              y ∈ (surgeredDiagram hD hU hY Δ).spinGenerators s →
                HasSignRatio (o := o₁) (o' := o₀) ψ 1) ∧
            IsIntegralTwoHandleMap
              (turnedTwoHandleTriple hD hU hX hY Δ h hE (fun _ => hs) hK hJ₀.1 hJ.1) o₀ o m ∧
            InducesOnHomology (levelMap
              (fun (x : (univ : Set (surgeredDiagram hD hU hY Δ).Generator))
                (y : (univ : Set (baseDiagram hD hX hY Δ).Generator)) (_ : ℤ) => φ x.1 y.1)
              Flavour.hat.levels) m ∧
            IsTriangleCount F n φ ∧
            InducesOnHomology (levelMap
              (fun (x : (surgeredDiagram hD hU hY Δ).spinGenerators s)
                (y : (univ : Set (baseDiagram hD hX hY Δ).Generator)) (_ : ℤ) =>
                  (φ x.1 y.1 : ZMod 2)) Flavour.hat.levels) m₂ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine (exists_nhds_choice hn hadm Δ).imp fun O h1 =>
    ⟨h1.1, fun J₀ J hJ₀ hJ h₀ h₃ o₁ s m₂ hm₂ => ?_⟩
  have r := isRegularPath_turned
    (turnedTwoHandleTriple hD hU hX hY Δ h hE (fun _ => hs) hK hJ₀.1 hJ.1) F.μ.pos F.μ.pos hJ₀ hJ
  -- the statements are too large for the patterns of `obtain`
  refine (h1.2 J₀ J r.1 r.2 h₀ h₃ (Q := fun θ L => InducesOnHomology (levelMap
    ((turnedTwoHandleTriple hD hU hX hY Δ h hE (fun _ => hs) hK hJ₀.1 hJ.1).coefficient L θ
      ((surgeredDiagram hD hU hY Δ).spinGenerators s) univ) Flavour.hat.levels) m₂) hm₂).elim
    fun J₂ h2 => h2.elim fun o₂ h2 => h2.elim fun L h2 => ?_
  have key := Supplements.ContactIndependence.exists_isIntegralTwoHandleMap_of_isRegularFamily
    (turnedTwoHandleTriple hD hU hX hY Δ h hE (fun _ => hs) hK hJ₀.1 hJ.1) (hd := F.μ.pos)
    (hd' := F.μ.pos) hJ₀ hJ o₁ s h2.1 h2.2.1 h2.2.2.1
  have hc := fun v : Gen F.lower F.core => (carries_id_iff v.1 v.1).2 rfl
  refine key.imp fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ h3 =>
    ⟨h3.1, h3.2.1, h3.2.2.1, h2.2.2.1.2.elim fun _ hT => isTriangleCount_of_hasOneFall hT.2
      h2.2.2.2.1 (fun x v => (h3.2.2.2 x v v (hc v)).1) fun x v => (h3.2.2.2 x v v (hc v)).2.1,
      (congrArg (InducesOnHomology · m₂) (FlavourLevels.levelMap_hat_congr fun x y =>
        (h3.2.2.2 x.1 y.1 y.1 (hc y.1)).2.2.trans ?_)).mpr h2.2.2.2.2⟩
  exact (coefficient_single (turnedTwoHandleTriple hD hU hX hY Δ h hE (fun _ => hs) hK hJ₀.1 hJ.1)
    L ⟨_, F.woundTheta_mem _⟩ x (v := y.1) (hc y.1) 0).symm

end RefinedNotions.OpenBookClass

end
