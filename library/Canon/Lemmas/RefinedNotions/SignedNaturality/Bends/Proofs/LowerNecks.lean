/-
Short necks for changes of the lower circles, for the signed groups.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.CrossingNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LowerCrossings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LowerLongNecks

/-!
# Changes of the lower circles of signed groups over short necks

Three families of circles are off a disc.  Over short necks at almost every point near the centre of
the disc the maps `x ↦ x × {p}` of the signed groups commute with the change of the lower circles.

## Main results

* `RefinedNotions.SignedNaturality.frequently_exists_hasLowerSquare`: **the necks**.
-/

open CategoryTheory Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} (m : Fin E.k)

/-- **The change of the lower circles** of regular paths is the morphism of the triangles. -/
theorem isSurfaceLowerHom_circleLowerHom {a : Fin 3 → CircleFamily E} (H : AreFamilies E a)
    (W : C(E.Surface, Circle)) {S : TupleSystem E} {h₀ : IsDiagramFamily E (a 0)}
    {h₁ : IsDiagramFamily E (a 1)} {h₂ : IsDiagramFamily E (a 2)}
    {h₁₂ : CurveFamily.Crosses (a 1) (a 2)} {h₀₂ : CurveFamily.Crosses (a 0) (a 2)}
    {Z : MarkedSurface E.Surface} {Δ : MultiAnalyticData H.multi}
    (h : IsSided m .hat S ![a 0, a 1, a 2] {0, 1} {2}) {r : CirclePath S h₁ h₂ h₁₂ Z}
    {q : CirclePath S h₀ h₂ h₀₂ Z}
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 1 2 (by decide) r.2.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.2.1) :
    IsSurfaceLowerHom (M := H.multi) (i := 0) (j := 1) (l := 2) W {0, 1} m (by decide) (by decide)
      (by decide) {x | x.1 ∈ S (a 1) (a 2)} {x | x.1 ∈ S (a 0) (a 2)} Δ r.2.1 q.2.1
      (circleLowerHom W m h r q) := by
  have e : ![a 0, a 1, a 2] = a := funext fun i => by fin_cases i <;> rfl
  have HS : IsSideSetting H.multi m .hat {0, 1} {2} (H.gens S) :=
    ((congrArg (IsSided m .hat S · {0, 1} {2}) e).mp h).choose_spec
  have hφ := isSurfaceLowerHom_sideLowerHom HS W (i := 0) (j := 1) (o := 2) (by simp) (by simp)
    (by simp) (by decide) (by decide) (by decide) (U := {0, 1}) (by simp) (by simp) (by simp) hr hq
  rwa [← circleLowerHom_eq W m H h (by simp) (by simp) (by simp) hr hq hφ] at hφ

variable {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {u : C(E.Surface, Circle)}
  {u' : C((N.model hc).Surface, Circle)}

/-- **Over short necks** the maps `x ↦ x × {p}` commute with the changes of the lower circles. -/
theorem frequently_exists_hasLowerSquare (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i))
    {M : NeckPlace E} (haM : ∀ i, M.Misses (a i)) (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {S : TupleSystem E} {n : ℕ} (hn : HasLowTriangleBound H.multi (H.lowTurnGens m S S) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.lowTurnGens m S S i j) n)
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {Z : MarkedSurface E.Surface}
    (hZ : M.IsKeptBy Z) {h₀ : IsDiagramFamily E (a 0)} {h₁ : IsDiagramFamily E (a 1)}
    {h₂ : IsDiagramFamily E (a 2)} {h₁₂ : CurveFamily.Crosses (a 1) (a 2)}
    {h₀₂ : CurveFamily.Crosses (a 0) (a 2)}
    {r : LowPath (D := withCircles h₁ h₂ h₁₂) (Δ.pairData 1 2 (by decide)) 3
      {x | x.1 ∈ S (a 1) (a 2)} Z}
    {q : LowPath (D := withCircles h₀ h₂ h₀₂) (Δ.pairData 0 2 (by decide)) 3
      {x | x.1 ∈ S (a 0) (a 2)} Z}
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 1 2 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (h : IsSided m .hat S ![a 0, a 1, a 2] {0, 1} {2}) :
    ∃ᶠ p in 𝓝 (0 : ℂ), ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hσ : IsTorusMotion σ) (hδ : IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper]),
      σ '' range torusUpper = range torusUpper ∧
      IsThinSystem ![torusLower, σ ∘ torusLower, torusUpper] id ∧
      ∀ (τ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface) (hτ : IsDiscTranslation M.coord p τ),
        ∃ S₁ S₀, IsTorusStructure S₁ ∧ IsTorusStructure S₀ ∧
        ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ κ : ℝ≥0, ∃ l ∈ Ioc (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∃ (X : MarkedSurface (N.model hc).Surface)
            (Δ' : MultiAnalyticData (H.addCircle N hc ha hδ).multi)
            (P' Q' : MarkedPath (M := (H.addCircle N hc ha hδ).multi) X),
            IsMultiNeck (N.ofFamilies H ha) hc hδ (show (1 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨E.Surface, τ, hτ.1⟩ Z) r.1 U κ l S₁ b hσ.eq_self X P' ∧
            IsMultiNeck (N.ofFamilies H ha) hc hδ (show (0 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨E.Surface, τ, hτ.1⟩ Z) q.1 U κ l S₀ b (σ := .refl _ _ _)
                (fun _ _ => rfl) X Q' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').nearDiagonal
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').metric P' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').nearDiagonal
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').metric Q' ∧
            (crossingMaps hc m u u').HasLowerSquare H ha hδ Δ' P' Q' (σ (AngleTorus.mk 1 1))
              (AngleTorus.mk 1 1) ((circleTheory u m).lowerHom h
                (⟨_, r⟩ : CirclePath S h₁ h₂ h₁₂ Z) (⟨_, q⟩ : CirclePath S h₀ h₂ h₀₂ Z)) := by
  have hk : E.k = 1 := h.choose_spec.one
  refine (frequently_exists_lowerLongNecks (N.ofFamilies H ha) hc hk hn hn'
    (M := M.ofFamilies H haM) hM hΔ hZ hr hq).mono fun p ⟨σ, _, hδ, hσ, hσu, ht, key⟩ =>
      ⟨σ, hσ, hδ, hσu, ht, fun τ hτ => ?_⟩
  obtain ⟨S₁, S₀, hS₁, hS₀, U, hU, κ, l, hl, key⟩ := key τ hτ
  refine ⟨S₁, S₀, hS₁, hS₀, U, hU, κ, l, hl, key.mono fun b ⟨X, Δ', J', h₁', h₀', hJ', Δ₂, J, K, _,
    e₁, e₀, hlong⟩ => ⟨X, Δ', J' 1 2, J' 0 2, h₁', h₀', hJ' 1 2 (by decide), hJ' 0 2 (by decide),
      fun S' A₁ A₀ => ?_⟩⟩
  have m₀ : AngleTorus.mk 1 1 ∈ range torusLower ∩ range torusUpper := ⟨⟨1, rfl⟩, 1, rfl⟩
  have m₁ : σ (AngleTorus.mk 1 1) ∈ range (σ ∘ torusLower) ∩ range torusUpper :=
    ⟨⟨1, rfl⟩, hσu.subset (mem_image_of_mem σ m₀.2)⟩
  obtain ⟨O, hO, O', hO', key⟩ := hlong.exists_comp_lower hn hn' h hu hu' m₁ m₀
    (r := ⟨_, r⟩) (q := ⟨_, q⟩) e₁ e₀ hr hq (isSurfaceLowerHom_circleLowerHom m H u h hr hq) S'
    A₁ A₀
  refine ⟨O, hO, O', hO', fun r' q' _ _ hr' hq' hP hQ g g' k hg hg' =>
    key r' q' hr' hq' hP hQ k hg hg' (isSurfaceLowerHom_circleLowerHom (E := N.model hc) m
      (H.addCircle N hc ha hδ) u' k hP hQ)⟩

end RefinedNotions.SignedNaturality
