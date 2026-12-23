/-
Changes and exchanges of the upper circles over short necks, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LastHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.NeckTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.TurnedNeckSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleHoms

/-!
# Changes and exchanges of the upper circles over short necks

Three families of circles are off a disc, and they get one more circle each on the torus in the
place of the disc.  Near a long neck the morphisms that add a crossing of the torus exist, and they
commute with the morphisms of hat tops of the upper circles.

## Main results

* `RefinedNotions.SignedNaturality.IsTurnedNeck.exists_comp_circleHom`: the squares.
* `RefinedNotions.SignedNaturality.IsTurnedNeck.exists_isCrossingHom`: adding a crossing.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove circleComplex
open FurtherProofs.NeckTriangles RefinedNotions.SignedNecks Topology
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} {m : Fin E.k} {u : C(E.Surface, Circle)} {a : Fin 3 → CircleFamily E}
  {S S₂ : TupleSystem E} {Z : MarkedSurface E.Surface}

/-- **The morphisms of hat tops** of regular paths are classes of signed triangles. -/
theorem HasCircleHoms.isSurfaceUpperHom (H : AreFamilies E a)
    (h : HasCircleHoms u m S S₂ ![a 0, a 1, a 2]) {Δ : MultiAnalyticData H.multi}
    {r : CirclePath S (H.isDiagramFamily 0) (H.isDiagramFamily 1) (H.crosses 0 1 (by decide)) Z}
    {q : CirclePath S₂ (H.isDiagramFamily 0) (H.isDiagramFamily 2) (H.crosses 0 2 (by decide)) Z}
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.2.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.2.1) :
    IsSurfaceUpperHom (M := H.multi) (i := 0) (j := 1) (l := 2) u {0} m (by decide) (by decide)
      (by decide) {x | x.1 ∈ S (a 0) (a 1)} {x | x.1 ∈ S₂ (a 0) (a 2)} Δ r.2.1 q.2.1
      (circleHom h r q) := by
  have e : ![a 0, a 1, a 2] = a := funext fun i => by fin_cases i <;> rfl
  have h' : HasCircleHoms u m S S₂ a := (congrArg (HasCircleHoms u m S S₂) e).mp h
  obtain ⟨φ, hφ⟩ := (h'.hasChangedHoms Z).exists_isSurfaceUpperHom (M := H.multi) hr hq
    (mem_singleton 0) (by decide) (by decide)
  exact circleHom_eq H (hij := by decide) (hjl := by decide) (hil := by decide) h
    (mem_singleton 0) (by decide) (by decide) hr hq hφ ▸ hφ

variable {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {u' : C((N.model hc).Surface, Circle)}
  {H : AreFamilies E a} {ha : ∀ i, N.Misses (a i)} {δ : Fin 3 → Circle → AngleTorus}
  {hδ : IsTorusSystem δ} {h₀ : IsDiagramFamily E (a 0)} {h₁ : IsDiagramFamily E (a 1)}
  {h₂ : IsDiagramFamily E (a 2)} {h₀₁ : Crosses (a 0) (a 1)} {h₀₂ : Crosses (a 0) (a 2)}
  {X : MarkedSurface (N.model hc).Surface} {Δ : MultiAnalyticData H.multi}
  {Δ₂ : MultiAnalyticData (markedMulti H.multi Z)}
  {Δ' : MultiAnalyticData (H.addCircle N hc ha hδ).multi}
  {P' Q' : MarkedPath (M := (H.addCircle N hc ha hδ).multi) X} {n : ℕ} {p p' : AngleTorus}

/-- **Changes and exchanges of the upper circles** commute with adding a crossing of the torus near
long necks. -/
theorem IsTurnedNeck.exists_comp_circleHom {r : CirclePath S h₀ h₁ h₀₁ Z}
    {q : CirclePath S₂ h₀ h₂ h₀₂ Z}
    (h : IsTurnedNeck (N.ofFamilies H ha) hc hδ (H.turnGens m S S₂) Δ₂ r.2.1 q.2.1 Δ' P' Q')
    (hn : HasLowTriangleBound H.multi (H.turnGens m S S₂) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.turnGens m S S₂ i j) n)
    (hS : HasCircleHoms u m S S₂ ![a 0, a 1, a 2])
    (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    (hp : p ∈ range (δ 0) ∩ range (δ 1)) (hp' : p' ∈ range (δ 0) ∩ range (δ 2))
    (hP : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.2.1)
    (hQ : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.2.1)
    (S' S₂' : TupleSystem (N.model hc)) (A₁ : AreTuplesAbove H ha hδ 0 1 S S')
    (A₂ : AreTuplesAbove H ha hδ 0 2 S₂ S₂') : ∃ O ∈ 𝓝 P', ∃ O' ∈ 𝓝 Q',
      ∀ (r' : CirclePath (E := N.model hc) S' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
          ((H.addCircle N hc ha hδ).isDiagramFamily 1)
          ((H.addCircle N hc ha hδ).crosses 0 1 (by decide)) X)
        (q' : CirclePath (E := N.model hc) S₂' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
          ((H.addCircle N hc ha hδ).isDiagramFamily 2)
          ((H.addCircle N hc ha hδ).crosses 0 2 (by decide)) X), r'.2.1 ∈ O → q'.2.1 ∈ O' →
        (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').IsRegularPath 3 0 1 (by decide)
          r'.2.1 →
        (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').IsRegularPath 3 0 2 (by decide)
          q'.2.1 → ∀ {g g'} (hS' : HasCircleHoms (E := N.model hc) u' m S' S₂'
            ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)]),
          IsCrossingHom m u u' p r r' g → IsCrossingHom m u u' p' q q' g' →
          circleHom hS r q ≫ g' = g ≫ circleHom hS' r' q' := by
  let K' := H.addCircle N hc ha hδ
  by_cases k : HasCircleHoms (E := N.model hc) u' m S' S₂'
    ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)]
  swap
  · exact ⟨univ, univ_mem, univ, univ_mem, fun _ _ _ _ _ _ _ _ h => (k h).elim⟩
  have e : ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)] =
      fun i => N.addCircle hc (a i) (δ i) := funext fun i => by fin_cases i <;> rfl
  have HK := ((congrArg (HasCircleHoms (E := N.model hc) u' m S' S₂') e).mp k).hasChangedHoms X
  have e' : ![a 0, a 1, a 2] = a := funext fun i => by fin_cases i <;> rfl
  have HS := ((congrArg (HasCircleHoms u m S S₂) e').mp hS).hasChangedHoms Z
  have key := h.eventually_hasUpperSquare (N := N.ofFamilies H ha) (Δ := Δ) hn hn' rfl HS HK.corner
    A₁ A₂ hu hu' hp hp' hP hQ
  obtain ⟨U, hU, U', hU', key⟩ := eventually_prod_iff.1 key
  refine ⟨_, eventually_nhdsWithin_iff.1 (show ∀ᶠ P in 𝓝[_] _, U P from hU), _,
    eventually_nhdsWithin_iff.1 (show ∀ᶠ P in 𝓝[_] _, U' P from hU'),
    fun r' q' hr' hq' hP' hQ' g g' _ hg hg' => ?_⟩
  obtain ⟨ι₁, e₁, hg⟩ := hg.exists_isLastHom
  obtain ⟨ι₃, e₃, hg'⟩ := hg'.exists_isLastHom
  have o₁ : ∀ x : H.turnGens m S S₂ 0 1, (ι₁ x).1 = overGenerator (D := H.multi) (i := 0) (j := 1)
    hc.target (disjoint_source_of_shrunk hc (N.ofFamilies H ha).disjoint) hδ x.1 hp :=
    fun x => Subtype.ext (e₁ x)
  have o₃ : ∀ x : H.turnGens m S S₂ 0 2, (ι₃ x).1 = overGenerator (D := H.multi) (i := 0) (j := 2)
    hc.target (disjoint_source_of_shrunk hc (N.ofFamilies H ha).disjoint) hδ x.1 hp' :=
    fun x => Subtype.ext (e₃ x)
  let κ₁ := (markedPoint H.multi Z 0 1).image (H.turnGens m S S₂ 0 1)
  let κ₃ := (markedPoint H.multi Z 0 2).image (H.turnGens m S S₂ 0 2)
  have key := key (hr' hP'.path) (hq' hQ'.path) hP' hQ'
    (fun x => (markedPoint K'.multi X 0 1).image _ (ι₁ (κ₁.symm x)))
    (fun x => (markedPoint K'.multi X 0 2).image _ (ι₃ (κ₃.symm x)))
    (fun x => by
      obtain ⟨x, rfl⟩ := κ₁.surjective x
      rw [κ₁.symm_apply_apply]
      exact (congrArg (markedPoint K'.multi X 0 1) (o₁ x)).trans
        (markedOver_markedPoint (N := N.ofFamilies H ha) Z X hp x.1).symm)
    (fun x => by
      obtain ⟨x, rfl⟩ := κ₃.surjective x
      rw [κ₃.symm_apply_apply]
      exact (congrArg (markedPoint K'.multi X 0 2) (o₃ x)).trans
        (markedOver_markedPoint (N := N.ofFamilies H ha) Z X hp' x.1).symm)
  have key' : SignRule.HasUpperSquare (D := markedMulti H.multi Z) (D' := markedMulti K'.multi X)
    (sideRule (M := H.multi) u {0} Z) (sideRule (M := K'.multi) u' {0} X) m m
    (show (1 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)
    (fun x => (markedPoint K'.multi X 0 1).image _ (ι₁ (κ₁.symm x)))
    (fun x => (markedPoint K'.multi X 0 2).image _ (ι₃ (κ₃.symm x)))
    (fun x => markedSign (K'.multi.pair 0 1 (by decide)) X (ι₁ (κ₁.symm x)).1)
    (fun x => markedSign (K'.multi.pair 0 2 (by decide)) X (ι₃ (κ₃.symm x)).1)
    (markedMultiData (M := H.multi) Z Δ) (markedMultiData (M := K'.multi) X Δ') r.2.1 q.2.1 r'.2.1
    q'.2.1 := key
  have e : CommSq (circleHom hS r q) g g' (circleHom k r' q') :=
    IsLastHom.comp_upper (M := H.multi) (M' := K'.multi) (hij := by decide) (hil := by decide)
      (hij' := by decide) (hil' := by decide) key' (HS.eq _ hP hQ) (HK.eq _ hP' hQ')
      (hS.isSurfaceUpperHom H hP hQ) (k.isSurfaceUpperHom (E := N.model hc) K' hP' hQ') hg hg'
  exact e.w

/-- **Adding the crossing of the torus** near a long neck, when there is only one. -/
theorem IsTurnedNeck.exists_isCrossingHom {r : CirclePath S h₀ h₁ h₀₁ Z}
    {Q : MarkedPath (M := H.multi) Z}
    (h : IsTurnedNeck (N.ofFamilies H ha) hc hδ (H.turnGens m S S₂) Δ₂ r.2.1 Q Δ' P' Q')
    (hk : E.k = 1) (hn : HasLowDomainBound (H.multi.pair 0 1 (by decide)) (H.turnGens m S S₂ 0 1) n)
    (hV : IsClassClosed (H.multi.pair 0 1 (by decide)) (H.turnGens m S S₂ 0 1))
    (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    (hp : p ∈ range (δ 0) ∩ range (δ 1)) (hall : ∀ r ∈ range (δ 0) ∩ range (δ 1), r = p)
    (S' : TupleSystem (N.model hc)) (A₁ : AreTuplesAbove H ha hδ 0 1 S S') : ∃ O ∈ 𝓝 P',
      ∀ r' : CirclePath (E := N.model hc) S' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
          ((H.addCircle N hc ha hδ).isDiagramFamily 1)
          ((H.addCircle N hc ha hδ).crosses 0 1 (by decide)) X, r'.2.1 ∈ O →
        ((markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').pairData 0 1
          (by decide)).IsPath r'.2.1 → ∃ g, IsCrossingHom m u u' p r r' g := by
  let K' := H.addCircle N hc ha hδ
  have key := h.eventually_isCarriedBy (N := N.ofFamilies H ha) (m := m) hk hn hV A₁ hu hu' hp hall
  refine ⟨_, eventually_nhdsWithin_iff.1 key, fun r' hr' hP => ?_⟩
  let ι : H.turnGens m S S₂ 0 1 → K'.gens S' 0 1 := fun x => ⟨overGenerator (D := H.multi) (i := 0)
    (j := 1) hc.target (disjoint_source_of_shrunk hc (N.ofFamilies H ha).disjoint) hδ x.1 hp,
      (A₁ x.1 p hp).2 x.2⟩
  let κ := (markedPoint H.multi Z 0 1).image (H.turnGens m S S₂ 0 1)
  let κ' := (markedPoint K'.multi X 0 1).image (K'.gens S' 0 1)
  have k := hr' hP (fun x => κ' (ι (κ.symm x))) fun x => by
    obtain ⟨x, rfl⟩ := κ.surjective x
    rw [κ.symm_apply_apply]
    exact (markedOver_markedPoint (N := N.ofFamilies H ha) Z X hp x.1).symm
  have k₁ := isCarriedBy_surfaceComplex (M := H.multi) (W := u) (m := m) (i := 0) (j := 1)
    (T := {0}) (by decide) rfl (by decide) r.2.1 (H.turnGens m S S₂ 0 1)
  have k₂ := isCarriedBy_surfaceComplex (M := K'.multi) (W := u') (m := m) (i := 0) (j := 1)
    (T := {0}) (by decide) rfl (by decide) r'.2.1 (K'.gens S' 0 1)
  have K := (k₁.trans k).trans (k₂.symm κ'.symm_apply_apply κ'.apply_symm_apply)
  have e (x) : κ'.symm (κ' (ι (κ.symm (κ x)))) = ι x := by
    rw [κ'.symm_apply_apply, κ.symm_apply_apply]
  have e' (x) : (1 * markedSign (K'.multi.pair 0 1 (by decide)) X (ι (κ.symm (κ x))).1 * 1 : ℤˣ) =
      markedSign (K'.multi.pair 0 1 (by decide)) X (ι x).1 := by
    rw [κ.symm_apply_apply, one_mul, mul_one]
  refine ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩, ι, fun y => ?_, fun _ => rfl,
    Eq.mp (congrArg₂ ((surfaceComplex (H.multi.pair 0 1 (by decide)) u m (H.turnGens m S S₂ 0 1)
      r.2.1).IsCarriedBy (surfaceComplex (K'.multi.pair 0 1 (by decide)) u' m (K'.gens S' 0 1)
        r'.2.1)) (funext e) (funext e')) K, rfl⟩
  obtain ⟨x, q, hq, e₁⟩ := exists_eq_overGenerator (D := H.multi) (i := 0) (j := 1) hc.target
    (disjoint_source_of_shrunk hc (N.ofFamilies H ha).disjoint) hδ y.1
  obtain rfl := hall q hq
  exact ⟨⟨x, (A₁ x q hp).1 (e₁ ▸ y.2)⟩, Subtype.ext e₁.symm⟩

end RefinedNotions.SignedNaturality
