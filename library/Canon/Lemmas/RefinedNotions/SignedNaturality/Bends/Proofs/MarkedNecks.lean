/-
Signed squares of long necks over marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LowerLongNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LowerNeckSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CommonHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.MarkedUniqueness
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SideTops

/-!
# Long necks over marked surfaces, with signs

Two marked surfaces are read on a surface with three families of circles and on the one with a torus
in the place of a disc.  Near a long neck changes of the lower circles commute with the maps
`x ↦ x × {p}` of the generators over the marked surfaces, with the signs of the last crossings.

## Main results

* `RefinedNotions.SignedNaturality.isMapAbove_marked`: maps to the circle.
* `RefinedNotions.SignedNaturality.markedOver_mem_iff`: the generators.
* `RefinedNotions.SignedNaturality.IsLongNeck.eventually_hasLowerSquare_marked`: changes of the lower
  circles.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove
open FurtherProofs.NeckTriangles RefinedNotions.SignedNecks Topology
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Maps

variable {D : MultiDiagram 3} {N : MultiPlace D} {c : BoundaryCoordinates D.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {δ : Fin 3 → Circle → AngleTorus}
  {hδ : IsTorusSystem δ} {u : C(D.Surface, Circle)} {u' : C((N.model hc hδ).Surface, Circle)}

/-- Maps to the circle over marked surfaces. -/
theorem isMapAbove_marked (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    (Z : MarkedSurface D.Surface) (X : MarkedSurface (N.model hc hδ).Surface) :
    IsMapAbove (D := markedMulti D Z) (W := markedMulti (N.model hc hδ) X)
      (u.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface)))
      (u'.comp (X.map.symm.toHomeomorph : C(X.Carrier, (N.model hc hδ).Surface))) := by
  have h := fun i => isJoinedFamily_model hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ i
  refine ⟨Fin.castSucc, fun _ => rfl, fun i => ⟨fun k t => ?_, fun k hk t => ?_⟩⟩
  · refine (congrArg u' ((X.map.symm_apply_apply _).trans ((h i).castSucc k t))).trans
      ((hu _ fun hx => ?_).trans (congrArg u (Z.map.symm_apply_apply _).symm))
    exact disjoint_left.1 (disjoint_source_of_shrunk hc N.disjoint) hx
      (.inl (mem_iUnion₂.2 ⟨i, k, t, rfl⟩))
  · obtain rfl : k = Fin.last D.d := by
      induction k using Fin.lastCases with
      | last => rfl
      | cast k => exact (hk ⟨k, rfl⟩).elim
    exact (congrArg u' ((X.map.symm_apply_apply _).trans ((h i).last t))).trans
      (hu' _ (hδ.notMem i t))

end Maps

section Generators

variable {D : MultiDiagram 3} {N : MultiPlace D} {c : BoundaryCoordinates D.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {δ : Fin 3 → Circle → AngleTorus}
  {hδ : IsTorusSystem δ} (Z : MarkedSurface D.Surface) (X : MarkedSurface (N.model hc hδ).Surface)
  {i j : Fin 3} {p : AngleTorus} (hp : p ∈ range (δ i) ∩ range (δ j))

/-- The generator `x × {p}` on the marked surface. -/
theorem markedOver_markedPoint (x : D.Generator i j) :
    markedOver N hc Z hδ X i j (markedPoint D Z i j x) p hp = markedPoint (N.model hc hδ) X i j
      (overGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ x hp) := by
  rw [markedOver, Equiv.symm_apply_apply]

/-- The selected generators `x × {p}` on the marked surface. -/
theorem markedOver_mem_iff {S : Set (D.Generator i j)} {S' : Set ((N.model hc hδ).Generator i j)}
    (h : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ S S')
    (x : (markedMulti D Z).Generator i j) :
    markedOver N hc Z hδ X i j x p hp ∈ markedPoint (N.model hc hδ) X i j '' S' ↔
      x ∈ markedPoint D Z i j '' S := by
  obtain ⟨x, rfl⟩ := (markedPoint D Z i j).surjective x
  rw [markedOver_markedPoint]
  exact ((markedPoint _ X i j).injective.mem_set_image.trans (h x p hp)).trans
    (markedPoint D Z i j).injective.mem_set_image.symm

end Generators

variable {D W : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)} {Δ : MultiAnalyticData D}
  {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn} {δ : Fin 3 → Circle → AngleTorus}
  {Δ₁ : MultiAnalyticData W} {J₁ : Fin 3 → Fin 3 → W.PathOn}
  {o : ∀ i j, D.Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j), W.Generator i j}

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The paths of a long neck are regular. -/
theorem IsLongNeck.isRegularPath (h : IsLongNeck V Δ J K δ W Δ₁ J₁ o) {i j : Fin 3} (hij : i < j) :
    Δ.IsRegularPath 3 i j hij.ne (J i j) := by
  obtain @⟨T, hT, J, K, S, B, C, O, ρ, t, χ, c, hc, hdis, β, Δ', J', K', Θ, h, hd, hs, hρ⟩ := h
  exact S.regular_path i j hij

section Lower

variable {D : MultiDiagram 3} {N : MultiPlace D} {c : BoundaryCoordinates D.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {δ : Fin 3 → Circle → AngleTorus}
  {hδ : IsTorusSystem δ} {u : C(D.Surface, Circle)} {u' : C((N.model hc hδ).Surface, Circle)}
  {V : ∀ i j, Set (D.Generator i j)} {Z : MarkedSurface D.Surface}
  {X : MarkedSurface (N.model hc hδ).Surface} {Δ : MultiAnalyticData D}
  {Δ₂ : MultiAnalyticData (markedMulti D Z)} {J : Fin 3 → Fin 3 → (markedMulti D Z).PathOn}
  {K : (markedMulti D Z).FamilyOn} {Δ' : MultiAnalyticData (N.model hc hδ)}
  {J' : Fin 3 → Fin 3 → (markedMulti (N.model hc hδ) X).PathOn} {m : Fin D.k} {n : ℕ}
  {S' : ∀ i j, Set ((N.model hc hδ).Generator i j)} {p q : AngleTorus}

/-- **Changes of the lower circles** of a triple commute with the maps `x ↦ x × {p}` and
`x ↦ x × {q}` near a long neck over marked surfaces. -/
theorem IsLongNeck.eventually_hasLowerSquare_marked
    (h : IsLongNeck (fun i j => markedPoint D Z i j '' V i j) Δ₂ J K δ
      (markedMulti (N.model hc hδ) X) (markedMultiData X Δ') J' (markedOver N hc Z hδ X))
    (hn : HasLowTriangleBound D V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    (H : IsSideSetting D m .hat {0, 1} {2} V) (h₀₁ : V 0 1 = torsionGenerators D m 0 1)
    (H' : IsSideSetting (N.model hc hδ) m .hat {0, 1} {2} S')
    (A₁ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (V 1 2) (S' 1 2))
    (A₀ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (V 0 2) (S' 0 2))
    (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    (hp : p ∈ range (δ 1) ∩ range (δ 2)) (hq : q ∈ range (δ 0) ∩ range (δ 2))
    (hP : (markedMultiData Z Δ).IsRegularPath 3 1 2 (by decide) (J 1 2))
    (hR : (markedMultiData Z Δ).IsRegularPath 3 0 2 (by decide) (J 0 2)) :
    ∀ᶠ P in nearPaths (markedMultiData X Δ') (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths (markedMultiData X Δ') (i := 0) (j := 2) (by decide) (J' 0 2),
      (markedMultiData X Δ').IsRegularPath 3 1 2 (by decide) P.1 →
      (markedMultiData X Δ').IsRegularPath 3 0 2 (by decide) P.2 →
      ∀ (ι₁ : markedPoint D Z 1 2 '' V 1 2 → markedPoint (N.model hc hδ) X 1 2 '' S' 1 2)
        (ι₀ : markedPoint D Z 0 2 '' V 0 2 → markedPoint (N.model hc hδ) X 0 2 '' S' 0 2),
        (∀ x, (ι₁ x).1 = markedOver N hc Z hδ X 1 2 x.1 p hp) →
        (∀ x, (ι₀ x).1 = markedOver N hc Z hδ X 0 2 x.1 q hq) →
        SignRule.HasLowerSquare (D := markedMulti D Z) (D' := markedMulti (N.model hc hδ) X)
          (sideRule u {0, 1} Z) (sideRule u' {0, 1} X) m m (show (0 : Fin 3) ≠ 1 by decide)
          (show (0 : Fin 3) ≠ 1 by decide) ι₁ ι₀
          (fun x => lastSign (crossingFrame ((markedMulti (N.model hc hδ) X).curve 1)
            ((markedMulti (N.model hc hδ) X).curve 2) (ι₁ x).1.1).1)
          (fun x => lastSign (crossingFrame ((markedMulti (N.model hc hδ) X).curve 0)
            ((markedMulti (N.model hc hδ) X).curve 2) (ι₀ x).1.1).1)
          (markedMultiData Z Δ) (markedMultiData X Δ') (J 1 2) (J 0 2) P.1 P.2 := by
  have hk := H.one
  have hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j :=
    fun i j hij x hx y h => by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
      · refine h₀₁.symm.subset ?_
        exact (isClassClosed_torsionGenerators (D := D) (a := 0) (b := 1) m (by decide) x y h).1
          (h₀₁.subset hx)
      · exact (H.closed 0 (.inl rfl) 2 rfl (by decide) x y h).1 hx
      · exact (H.closed 1 (.inr rfl) 2 rfl (by decide) x y h).1 hx
  have HZ := H.marked Z
  have HX := H'.marked X
  have hA : ∀ i, (markedMulti D Z).curve i ∈ (markedMulti D Z).curve '' {0, 1} ↔
      (markedMulti (N.model hc hδ) X).curve i ∈ (markedMulti (N.model hc hδ) X).curve '' {0, 1} :=
    fun i => (injective_curve _).mem_set_image.trans (injective_curve _).mem_set_image.symm
  have htop : ∀ (B : MultiAnalyticData (markedMulti D Z)) P,
      B.IsRegularPath 3 0 1 (by decide) P →
        SignRule.HasHatTop (D := markedMulti D Z) (sideRule u {0, 1} Z) m 0 1 P := fun B P hP =>
    ((hasTops_of_isSide (markedMulti D Z) B m {0, 1} hk HZ.lower).twist _ fun a ha b hb =>
      iff_of_true (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)).hasHatTop (.inl rfl) (.inr rfl)
        hP
  have C : IsLowerCorner (markedMulti D Z) m (markedPoint D Z 1 2 '' V 1 2)
    (markedPoint D Z 0 2 '' V 0 2) :=
    isLowerCorner (HZ.halfLower rfl) Δ₂ (.inl rfl) (.inr rfl) (by decide)
  have hσ := isLawful_twist_absoluteRule (D := markedMulti D Z) (classTwist
    (u.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface)))
      ((markedMulti D Z).curve '' {0, 1})) m
  have key := h.eventually_hasLowerSquare hk (hasLowTriangleBound_marked hk hn Z)
    (fun i j hij => hasLowDomainBound_marked (D := D.pair i j hij.ne) Z (hn' i j hij))
    (fun i j hij x hx y => mem_image_markedPoint_of_discClass hV Z hij hx)
    (m := m) (m' := m) (by rw [h₀₁]; exact image_markedPoint_torsionGenerators m (by decide) Z)
    (isMapAbove_marked hu hu' Z X) hA (htop _ _ (h.isRegularPath (by decide))) hp hq
    (S₂' := markedPoint (N.model hc hδ) X 1 2 '' S' 1 2)
    (S₃' := markedPoint (N.model hc hδ) X 0 2 '' S' 0 2)
    (fun x p hp => markedOver_mem_iff Z X hp A₁ x) (fun x p hp => markedOver_mem_iff Z X hp A₀ x)
    C (isLowerCorner (HX.halfLower rfl) (markedMultiData X Δ') (.inl rfl) (.inr rfl) (by decide))
  filter_upwards [key] with P hP' h1 h0 ι₁ ι₀ e₁ e₀
  obtain ⟨i₁, i₀, φ, φ', hφ, hφ', e⟩ := hP' h1 h0 ι₁ ι₀ e₁ e₀
  obtain ⟨P₀, hP₀⟩ := exists_regularPath (markedMultiData Z Δ) (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨ψ, hψ⟩ := SignRule.exists_isLowerHom hσ C hP hR hP₀
    (htop _ _ hP₀)
  obtain rfl := SignRule.IsLowerHom.eq_of_common hσ C (htop _)
    (fun B hQ hR φ φ' => eq_lower_marked H (.inl rfl) (.inr rfl) rfl hQ hR)
    (h.isRegularPath (by decide)) (h.isRegularPath (by decide)) hP hR hφ hψ
  exact ⟨i₁, i₀, φ, φ', hψ, hφ', e⟩

end Lower

end RefinedNotions.SignedNaturality
