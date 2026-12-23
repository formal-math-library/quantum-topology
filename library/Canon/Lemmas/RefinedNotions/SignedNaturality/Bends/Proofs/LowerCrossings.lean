/-
Changes of the lower circles over short necks, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LastHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.MarkedNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.NeckTheory

/-!
# Changes of the lower circles over short necks

Three families of circles are off a disc, and they get one more circle each on the torus in the
place of the disc.  Near a long neck the morphisms that add a crossing of the torus commute with the
changes of the lower circles.

## Main results

* `RefinedNotions.SignedNaturality.IsLongNeck.exists_comp_lower`: the squares.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove circleComplex
open FurtherProofs.NeckTriangles Topology
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {N : NeckPlace E}
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)} {m : Fin E.k}
  {u : C(E.Surface, Circle)} {u' : C((N.model hc).Surface, Circle)} {a : Fin 3 → CircleFamily E}
  {H : AreFamilies E a} {ha : ∀ i, N.Misses (a i)} {δ : Fin 3 → Circle → AngleTorus}
  {hδ : IsTorusSystem δ} {S : TupleSystem E} {h₀ : IsDiagramFamily E (a 0)}
  {h₁ : IsDiagramFamily E (a 1)} {h₂ : IsDiagramFamily E (a 2)} {h₁₂ : Crosses (a 1) (a 2)}
  {h₀₂ : Crosses (a 0) (a 2)} {Z : MarkedSurface E.Surface} {X : MarkedSurface (N.model hc).Surface}
  {Δ : MultiAnalyticData H.multi} {Δ₂ : MultiAnalyticData (markedMulti H.multi Z)}
  {J : Fin 3 → Fin 3 → (markedMulti H.multi Z).PathOn} {K : (markedMulti H.multi Z).FamilyOn}
  {Δ' : MultiAnalyticData (H.addCircle N hc ha hδ).multi}
  {J' : Fin 3 → Fin 3 → MarkedPath (M := (H.addCircle N hc ha hδ).multi) X} {n : ℕ}
  {p₁ p₀ : AngleTorus}

/-- **Changes of the lower circles** commute with adding a crossing of the torus near long necks. -/
theorem IsLongNeck.exists_comp_lower
    (h : IsLongNeck (fun i j => markedPoint H.multi Z i j '' H.lowTurnGens m S S i j) Δ₂ J K δ
      (markedMulti (H.addCircle N hc ha hδ).multi X)
      (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ') J'
      (markedOver (N.ofFamilies H ha) hc Z hδ X))
    (hn : HasLowTriangleBound H.multi (H.lowTurnGens m S S) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.lowTurnGens m S S i j) n)
    (hS : IsSided m .hat S ![a 0, a 1, a 2] {0, 1} {2})
    (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    (hp₁ : p₁ ∈ range (δ 1) ∩ range (δ 2)) (hp₀ : p₀ ∈ range (δ 0) ∩ range (δ 2))
    {r : CirclePath S h₁ h₂ h₁₂ Z} {q : CirclePath S h₀ h₂ h₀₂ Z} (hr : J 1 2 = r.2.1)
    (hq : J 0 2 = q.2.1)
    (hP : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 1 2 (by decide) r.2.1)
    (hQ : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.2.1)
    {t : (circleComplex u m r).group ⟶ (circleComplex u m q).group}
    (ht : IsSurfaceLowerHom (M := H.multi) (i := 0) (j := 1) (l := 2) u {0, 1} m (by decide)
      (by decide) (by decide) {x | x.1 ∈ S (a 1) (a 2)} {x | x.1 ∈ S (a 0) (a 2)} Δ r.2.1 q.2.1 t)
    (S' : TupleSystem (N.model hc)) (A₁ : AreTuplesAbove H ha hδ 1 2 S S')
    (A₀ : AreTuplesAbove H ha hδ 0 2 S S') : ∃ O ∈ 𝓝 (J' 1 2), ∃ O' ∈ 𝓝 (J' 0 2),
      ∀ (r' : CirclePath (E := N.model hc) S' ((H.addCircle N hc ha hδ).isDiagramFamily 1)
          ((H.addCircle N hc ha hδ).isDiagramFamily 2)
          ((H.addCircle N hc ha hδ).crosses 1 2 (by decide)) X)
        (q' : CirclePath (E := N.model hc) S' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
          ((H.addCircle N hc ha hδ).isDiagramFamily 2)
          ((H.addCircle N hc ha hδ).crosses 0 2 (by decide)) X), r'.2.1 ∈ O → q'.2.1 ∈ O' →
        (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').IsRegularPath 3 1 2 (by decide)
          r'.2.1 →
        (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').IsRegularPath 3 0 2 (by decide)
          q'.2.1 → ∀ {g g'}, IsSided (E := N.model hc) m .hat S' ![N.addCircle hc (a 0) (δ 0),
            N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)] {0, 1} {2} →
          IsCrossingHom m u u' p₁ r r' g → IsCrossingHom m u u' p₀ q q' g' →
          ∀ {t' : (circleComplex (E := N.model hc) u' m r').group ⟶
            (circleComplex (E := N.model hc) u' m q').group},
            IsSurfaceLowerHom (M := (H.addCircle N hc ha hδ).multi) (i := 0) (j := 1) (l := 2) u'
              {0, 1} m (by decide) (by decide) (by decide)
              {x | x.1 ∈ S' (N.addCircle hc (a 1) (δ 1)) (N.addCircle hc (a 2) (δ 2))}
              {x | x.1 ∈ S' (N.addCircle hc (a 0) (δ 0)) (N.addCircle hc (a 2) (δ 2))} Δ' r'.2.1
              q'.2.1 t' → t ≫ g' = g ≫ t' := by
  let K' := H.addCircle N hc ha hδ
  have e : ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)] =
      fun i => N.addCircle hc (a i) (δ i) := funext fun i => by fin_cases i <;> rfl
  by_cases k : IsSided (E := N.model hc) m .hat S' ![N.addCircle hc (a 0) (δ 0),
    N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)] {0, 1} {2}
  swap
  · exact ⟨univ, univ_mem, univ, univ_mem, fun _ _ _ _ _ _ _ _ h => (k h).elim⟩
  have HK : IsSideSetting K'.multi m .hat {0, 1} {2} (K'.gens S') :=
    ((congrArg (IsSided (E := N.model hc) m .hat S' · {0, 1} {2}) e).mp k).choose_spec
  have e' : ![a 0, a 1, a 2] = a := funext fun i => by fin_cases i <;> rfl
  have HS : IsSideSetting H.multi m .hat {0, 1} {2} (H.gens S) :=
    ((congrArg (IsSided m .hat S · {0, 1} {2}) e').mp hS).choose_spec
  have HV : IsSideSetting H.multi m .hat {0, 1} {2} (H.lowTurnGens m S S) :=
    HS.congr fun i hi j hj => by
      obtain rfl : j = 2 := hj
      obtain rfl | rfl := hi <;> rfl
  have key := h.eventually_hasLowerSquare_marked (N := N.ofFamilies H ha) hn hn' HV rfl HK A₁ A₀
    hu hu' hp₁ hp₀ (Δ := Δ) (by rw [hr]; exact hP) (by rw [hq]; exact hQ)
  obtain ⟨U, hU, U', hU', key⟩ := eventually_prod_iff.1 key
  refine ⟨_, eventually_nhdsWithin_iff.1 (show ∀ᶠ P in 𝓝[_] _, U P from hU), _,
    eventually_nhdsWithin_iff.1 (show ∀ᶠ P in 𝓝[_] _, U' P from hU'),
    fun r' q' hr' hq' hP' hQ' g g' _ hg hg' t' ht' => ?_⟩
  obtain ⟨ι₁, e₁, hg⟩ := hg.exists_isLastHom
  obtain ⟨ι₀, e₀, hg'⟩ := hg'.exists_isLastHom
  have o₁ : ∀ x : H.lowTurnGens m S S 1 2, (ι₁ x).1 = overGenerator (D := H.multi) (i := 1) (j := 2)
    hc.target (disjoint_source_of_shrunk hc (N.ofFamilies H ha).disjoint) hδ x.1 hp₁ :=
    fun x => Subtype.ext (e₁ x)
  have o₀ : ∀ x : H.lowTurnGens m S S 0 2, (ι₀ x).1 = overGenerator (D := H.multi) (i := 0) (j := 2)
    hc.target (disjoint_source_of_shrunk hc (N.ofFamilies H ha).disjoint) hδ x.1 hp₀ :=
    fun x => Subtype.ext (e₀ x)
  let κ₁ := (markedPoint H.multi Z 1 2).image (H.lowTurnGens m S S 1 2)
  let κ₀ := (markedPoint H.multi Z 0 2).image (H.lowTurnGens m S S 0 2)
  have key := key (hr' hP'.path) (hq' hQ'.path) hP' hQ'
    (fun x => (markedPoint K'.multi X 1 2).image _ (ι₁ (κ₁.symm x)))
    (fun x => (markedPoint K'.multi X 0 2).image _ (ι₀ (κ₀.symm x)))
    (fun x => by
      obtain ⟨x, rfl⟩ := κ₁.surjective x
      rw [κ₁.symm_apply_apply]
      exact (congrArg (markedPoint K'.multi X 1 2) (o₁ x)).trans
        (markedOver_markedPoint (N := N.ofFamilies H ha) Z X hp₁ x.1).symm)
    (fun x => by
      obtain ⟨x, rfl⟩ := κ₀.surjective x
      rw [κ₀.symm_apply_apply]
      exact (congrArg (markedPoint K'.multi X 0 2) (o₀ x)).trans
        (markedOver_markedPoint (N := N.ofFamilies H ha) Z X hp₀ x.1).symm)
  rw [hr, hq] at key
  have key' : SignRule.HasLowerSquare (D := markedMulti H.multi Z) (D' := markedMulti K'.multi X)
    (sideRule (M := H.multi) u {0, 1} Z) (sideRule (M := K'.multi) u' {0, 1} X) m m
    (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 1 by decide)
    (fun x => (markedPoint K'.multi X 1 2).image _ (ι₁ (κ₁.symm x)))
    (fun x => (markedPoint K'.multi X 0 2).image _ (ι₀ (κ₀.symm x)))
    (fun x => markedSign (K'.multi.pair 1 2 (by decide)) X (ι₁ (κ₁.symm x)).1)
    (fun x => markedSign (K'.multi.pair 0 2 (by decide)) X (ι₀ (κ₀.symm x)).1)
    (markedMultiData (M := H.multi) Z Δ) (markedMultiData (M := K'.multi) X Δ') r.2.1 q.2.1 r'.2.1
    q'.2.1 := key
  have e : CommSq t g g' t' := IsLastHom.comp_lower (M := H.multi) (M' := K'.multi)
    (hjl := by decide) (hil := by decide) (hjl' := by decide) (hil' := by decide) key'
    (fun φ φ' => eq_lower_marked HV (.inl rfl) (.inr rfl) rfl hP hQ)
    (fun φ φ' => eq_lower_marked HK (.inl rfl) (.inr rfl) rfl hP' hQ') ht ht' hg hg'
  exact e.w

end RefinedNotions.SignedNaturality
