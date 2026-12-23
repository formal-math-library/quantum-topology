/-
The signs of the rotated triangles of a family with coordinates moved deep in the ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.NearTriangle
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.LowerUnit
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.RotatedSettled
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.Proofs.TriangleSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.CyclicOrder
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.ProductForm
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.RotatedLimit
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.RotatedVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.Proofs.TurnedCount

/-!
# The signs of rotated triangles of a family with moved coordinates

Three families of circles `a`, `b`, `c` that cross have absolute orientations of their triangles in
the orders `a`, `b`, `c` and `c`, `a`, `b`.  Let the coordinates of a family over the triangle be
moved deeper and deeper in the ends, and let triangles of the changed families converge to a regular
one of index zero.  In the end the rotated triangles have its sign, up to a sign of the common point
of `a` and `c` and one of that of `b` and `c`, which depend on the circles alone.

## Main definitions

* `RefinedNotions.SignedNaturality.AreTurnSigns`: the signs of the two points.

## Main results

* `RefinedNotions.SignedNaturality.exists_areTurnSigns`: **the signs**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Filter SingularInstanton HeegaardFloer FurtherProofs.FloerNaturality
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FarFloer.Signs hiding scaledFamily
open FloerTheory.InfinityPrime (exists_triangleOrientation_sign)
open FloerTheory.RectangleSigns
open Supplements.TriangleRatio (Settles)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {R : ℝ}

/-- A nearly symmetric family over the triangle has coefficients in every chart family. -/
theorem hasChartCoefficients_of_isTriangleFamily (hij : i ≠ j) (hjl : j ≠ l)
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) : HasChartCoefficients (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K where
  smooth := hK.1
  sq z hz := (hK.2.1 z hz).1.2.1.1 0 (left_mem_Icc.2 zero_le_one)
  values := FurtherTheory.FloerNaturality.exists_compact_values (P := ![Jab, Jbc, Jac])
    fun z hz => ⟨hK.2.2.1 z hz, hK.2.2.2.1 z hz, hK.2.2.2.2 z hz⟩
  straight _ hT z hz _ hq := Δ.exists_straightening hij hjl (hK.2.1 z hz).1.2 hT hq

/-- **The families with moved coordinates**: they settle at the vertices and have coefficients in
every chart family, and their rotations are tamed. -/
theorem isSettledTriangleFamily_moveEnds (hij : i ≠ j) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) (hR : 1 ≤ R) {T : ℝ} (hT : R < T) :
    IsTamedTriangleFamily (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (rotateFamily (moveEnds T (vertexPaths Jab Jbc Jac) K)) ∧
      IsSettledTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (moveEnds T (vertexPaths Jab Jbc Jac) K) ∧
      HasChartCoefficients (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (moveEnds T (vertexPaths Jab Jbc Jac) K) := by
  have hrot := isTriangleFamily_rotateFamily_moveEnds Δ hab hbc hac hK hR hT
  have hsm := fun m c => (D.curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp
  have hK' := FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve l)
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (hsm l) (hsm i) (hsm j) hrot
  refine ⟨hK', (isRotatedFamily_rotateFamily_rotateFamily _).settled
    ((isRotatedFamily_rotateFamily _).settled hK'.settled),
    (hasChartCoefficients_of_isTriangleFamily Δ hil.symm hij hrot).rotate.rotate.congr
      fun z hz => ?_⟩
  exact (rotateFamily_rotateFamily_rotateFamily _ (by simpa using hz.1)).symm

variable {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : D.TriClass x y v}

/-- **The triangles of the families with moved coordinates** settle at their vertices. -/
theorem settles_of_mem_moveEnds (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) (hR : 1 ≤ R) {T : ℝ} (hT : R < T)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ) :
    Settles (E := Fin D.d → ℂ) x.1 y.1 v.1 u := by
  have hrot := isTriangleFamily_rotateFamily_moveEnds Δ hab hbc hac hK hR hT
  have hu' := rotateTriangle_mem_of_moveEnds Δ hK hR hT.le hu
  have hs₁ := (isSettledTriangleFamily_moveEnds Δ hij hil hab hbc hac hK hR hT).1.settled
  have hc₁ := hasChartCoefficients_of_isTriangleFamily Δ hil.symm hij hrot
  have h₁ := Δ.triangle_regularity (x := ⟨v.1, v.2.2, v.2.1⟩) (y := x) (v := ⟨y.1, y.2.2, y.2.1⟩)
    hil.symm hij hjl.symm (isNearlySymmetricPathFor_reverse Δ hac) hab
    (isNearlySymmetricPathFor_reverse Δ hbc) hrot hu'
  have h₂ := settles_rotateTriangle Δ hil.symm hij hjl.symm hab hs₁ hc₁ hu'.1 h₁
  have h₃ := settles_rotateTriangle Δ hjl hil.symm hij.symm hab
    ((isRotatedFamily_rotateFamily _).settled hs₁) hc₁.rotate hu'.1.rotate h₂
  rwa [rotateTriangle_rotateTriangle_rotateTriangle] at h₃

variable (h : AreCrossing ![D.curve i, D.curve j, D.curve l])
  (h' : AreCrossing ![D.curve l, D.curve i, D.curve j])

/-- `ε` and `ε'` are the signs of the points at the two vertices where the order of the families
changes.  Let the coordinates of a family over the triangle be moved deeper and deeper in the ends,
and let triangles of the changed families converge to a regular one of index zero.  In the end the
rotated triangles have its sign, up to these signs of its corners. -/
def AreTurnSigns (ε ε' : SymmetricProductSpace D.Surface D.d → ℤˣ) : Prop :=
  ∀ {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
  IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab →
  IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc →
  IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac →
  ∀ {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {R : ℝ},
  IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac R K → 1 ≤ R →
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 2 < p → p ≠ ⊤ →
  ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : D.TriClass x y v},
  IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
  ∀ {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
  u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ → IsRegularTriangle p K (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀ →
  ∀ {u : ℝ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
  Tendsto u atTop (𝓝 u₀) → (∀ᶠ T in atTop, u T ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
    (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ) →
  ∀ {J J' P Q P' Q' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J)
  (hJ' : IsTamedPath (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) J'),
  ∀ᶠ T in atTop, (triangleOrientation h' hJ' P' Q').triangleSign (x := ⟨v.1, v.2.2, v.2.1⟩)
      (y := x) (v := ⟨y.1, y.2.2, y.2.1⟩)
      (rotateFamily (moveEnds T (vertexPaths Jab Jbc Jac) K)) (rotateClass ψ)
      (rotateTriangle (u T)) =
    ε v.1 * ε' y.1 *
      (triangleOrientation h hJ P Q).triangleSign (x := x) (y := y) (v := v) K ψ u₀

/-- **The signs of the rotated triangles** of families with coordinates moved deep in the ends. -/
theorem exists_areTurnSigns (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    ∃ ε ε', AreTurnSigns Δ h h' ε ε' := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hs := isSignSystem_stripSigns D.d
  have hins := isNormalised_stripSigns D.d
  have ht := isTriangleSignSystem_triangleSigns D.d
  obtain ⟨F, hF, ε, ε', h₁, h₂⟩ := h.exists_cyclicTriple h' hs ht
  obtain ⟨μ, hμ⟩ := exists_isHalfTurnSign hs hins ht
  obtain ⟨κ, hη⟩ := hμ.exists_rotatedTriangleSign_eq hs ht
  refine ⟨fun q => κ * ε q * μ (-F.ac.angle q) * (-1) ^ (endParity (-F.ac.angle q)).val,
    fun q => ε' q * μ (F.bc.angle q), ?_⟩
  intro Jab Jbc Jac hab hbc hac K R hK hR p _ hp hp' x y v ψ hψ u₀ hu₀ hreg u hu hmem J J' P Q P' Q'
    hJ hJ'
  obtain ⟨Φ, Ψ, V, W, ρ, R', hΦ, ξ, hξ, hzero, hbij⟩ :=
    FurtherTheory.FloerNaturality.exists_chart_bijective Δ hij hjl hil hp hp' hab hbc hac hK hψ hu₀
      hreg
  obtain ⟨N', e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsm := fun m c => (D.curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp
  have hKt := FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (hsm i) (hsm j) (hsm l) hK
  have hKc := hasChartCoefficients_of_isTriangleFamily Δ hij hjl hK
  -- the rigid triangle
  have hset : Settles (E := Fin D.d → ℂ) x.1 y.1 v.1 u₀ :=
    Δ.triangle_regularity hij hjl hil hab hbc hac hK hu₀
  have hgood := rep_mem_triangleSections_of_triangle hΦ hset.1 hset.2.1 hset.2.2.1 hset.2.2.2 hξ
  have hsign := triangleSign_eq_sign (triangleOrientation h hJ P Q) hp hp' hΦ hξ
    (isTriangleSetting_family Δ hij hjl hab hbc hac hK he) hKt hu₀ ⟨hgood, hzero⟩ hbij
  obtain ⟨r, hr, hle⟩ := exists_norm_rep_le_of_isTriangleSection hΦ hξ
  obtain ⟨_, _, _, hE⟩ := hΦ.exists_isEndReduction 0
  have hcoef := hKc.isPuncturedCoeff hΦ hE
  have hover := hKt.settled.isOverTriangle_of_section hp hp' hΦ hcoef x.2 y.2 v.2 hu₀.1 hξ hgood hr
    fun q _ => hle q
  rw [hu₀.2.1] at hover
  have hframe := (hKt.settled.isFraming_noBorder hp hp' hΦ hcoef x.2 y.2 v.2 hu₀.1 hξ hF hgood
    ⟨r, hr, hle⟩ hbij).1
  have hpar : endParity (F.ab.angle x.1) + endParity (F.bc.angle y.1) +
      endParity (F.ac.angle v.1) + D.d = 0 :=
    (triangleParity_eq_of_framing (I := fun a b c => endParity a + endParity b + endParity c + D.d)
      ht (fun a b c ha hb hc S f => triangleParity_eq ha hb hc) hF hKt hover hframe).trans
        Nat.cast_zero
  have gx := F.ab.isGeneric x.1 x.2
  have gy := F.bc.isGeneric y.1 y.2
  have gv := F.ac.isGeneric v.1 v.2
  have hκ := hη _ _ _ (isGeneric_neg gv) gx (isGeneric_neg gy)
  have hv : endParity (F.ab.angle x.1) + endParity (-F.bc.angle y.1) + D.d =
      endParity (-F.ac.angle v.1) := by
    rw [endParity_neg gv, endParity_neg gy, ← CharTwo.add_eq_zero, ← hpar]
    have : ((D.d : ℕ) : ZMod 2) + D.d = 0 := CharTwo.add_self_eq_zero _
    linear_combination this
  rw [hv, neg_neg, (by decide : ∀ p : ZMod 2, p.val * p.val = p.val)] at hκ
  -- all depths beyond `R`
  set τ : ℝ → ℝ := fun T => max T (R + 1)
  have hτ : ∀ T, R < τ T := fun T => (lt_add_one R).trans_le (le_max_right _ _)
  have hτlim : Tendsto τ atTop atTop := tendsto_atTop_mono (fun T => le_max_left _ _) tendsto_id
  have hL := fun T => isSettledTriangleFamily_moveEnds Δ hij hil hab hbc hac hK hR (hτ T)
  have hP : ∀ k, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (vertexPaths Jab Jbc Jac k) := fun k => by
    fin_cases k
    exacts [hab.1, hbc.1, (isNearlySymmetricPathFor_reverse Δ hac).1]
  have hends := eq_vertexPaths (zero_le_one.trans hR) hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
  obtain ⟨o, ho⟩ := exists_triangleOrientation_sign (F := rotatedTriple F)
    ⟨hF.2.2.symm, hF.1, hF.2.1.symm⟩ hs hins ht (P₁ := {J | IsTamedPath _ _ J})
    (P₂ := {J | IsTamedPath _ _ J}) (P₃ := {J | IsTamedPath _ _ J}) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) hJ' P' Q'
  have key := eventually_triangleSign_rotateTriangle_eq (l := atTop) (x := x) (y := y)
    (v := ⟨v.1, v.2.2, v.2.1⟩) (K := fun T => moveEnds (τ T) (vertexPaths Jab Jbc Jac) K) hp hp' hΦ
    hF hs hins ht o (fun L q g => ho _ L q g) hκ hKt.settled (fun T => (hL T).2.1) hKc
    (fun T => (hL T).2.2) (comeTogether_moveEnds hR hP hends hτlim) (fun T => (hL T).1)
    (fun T => (hL T).1) (he i j hij) hu₀ hset hξ hzero hbij hu (by
      filter_upwards [hmem, eventually_ge_atTop (R + 1)] with T hT hRT
      have e : τ T = T := max_eq_left hRT
      rw [e]
      exact ⟨hT, settles_of_mem_moveEnds Δ hij hjl hil hab hbc hac hK hR (by linarith) hT⟩)
  filter_upwards [key, eventually_ge_atTop (R + 1)] with T hT hRT
  have e : τ T = T := max_eq_left hRT
  have hLT := (hL T).1
  simp only [e] at hT hLT
  have hmul := triangleSign_eq_mul_of_sign_eq (triangleOrientation h' hJ' P' Q') o hLT hLT
    (x := ⟨v.1, v.2.2, v.2.1⟩) (y := x) (v := ⟨y.1, y.2.2, y.2.1⟩) (ψ := rotateClass ψ)
    (c := ε' y.1) (fun q β hq => (ho _ _ q β).trans ((h₂ _ _ _ _ _ q β hq hLT).trans
      (congrArg _ (sign_triangleOrientation h' hJ' P' Q' (h'.frame 0) (h'.frame 1) (h'.frame 2)
        ⟨1, by decide, rfl⟩ ⟨2, by decide, rfl⟩ ⟨0, by decide, rfl⟩ ⟨2, by decide, rfl⟩
        ⟨0, by decide, rfl⟩ ⟨1, by decide, rfl⟩ hq hLT β).symm))) (rotateTriangle (u T))
  have hstd : (triangleOrientation h hJ P Q).triangleSign (x := x) (y := y) (v := v) K ψ u₀ =
      triangleOrientationSign (triangleSigns D.d)
        (h.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)) x.1 y.1 v.1 K _
          (noBorder D.d) := hsign.trans (sign_triangleOrientation h hJ P Q (h.frame 0) (h.frame 1)
    (h.frame 2) ⟨1, by decide, rfl⟩ ⟨2, by decide, rfl⟩ ⟨0, by decide, rfl⟩ ⟨2, by decide, rfl⟩
    ⟨0, by decide, rfl⟩ ⟨1, by decide, rfl⟩ hover hKt (noBorder D.d))
  have alg : ∀ {a b c t e e' k : ℤ}, e' * e' = 1 → a = e' * b → a = k * c → c = e * t →
      b = e' * (k * (e * t)) := by
    rintro a b c t e e' k he rfl h rfl
    linear_combination e' * h - b * he
  rw [hstd, alg (Int.units_coe_mul_self _) hmul hT (h₁ _ _ _ _ _ _ _ hover hKt)]
  push_cast
  ring

end RefinedNotions.SignedNaturality
