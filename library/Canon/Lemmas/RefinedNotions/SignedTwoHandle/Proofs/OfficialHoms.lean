/-
Maps of two-handles turned around as the natural morphisms of exchanges, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.ZeroMorphisms
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SignedGroups
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.Stabilisations
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.OfficialExchanges
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.OfficialTurns
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureReadings
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureTriples
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ModelTriples

/-!
# Maps of two-handles turned around as exchanges, with signs

The Floer groups over the integers are read in the groups of pairs of handlebodies with signs.  If
the exchange of two such pairs is simple, the map of a two-handle turned around is read as the
natural morphism of that exchange, and the exchange is zero where there are no triangles.

## Main results

* `RefinedNotions.SignedNaturality.homAll_comp_simpleHoms`: the map of the two-handle between two
  structures is the exchange.
* `RefinedNotions.SignedNaturality.homAll_comp_simpleHoms_eq_zero`: the exchange is zero, if there are
  no triangles.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface StatementNotions
open FurtherProofs.ContactClass hiding integralGroup
open Bruschlinsky FarFloer.ContactIndependence
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.Isotopy
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology Polynomial ENNReal

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {U : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {hW : W.IsTwoHandle U c}
  {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
  (σ : TurnedTwoHandleTriple hW n₀.diagram n₀.path n.diagram n.path)
  {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations}
  {F : BasedSurface} {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P Q : SignedPair F}
  (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x) (hP : IsUnsignedPair k n₀.diagram d₀ P)
  (hQ : IsUnsignedPair s n.diagram d Q) (hPQ : WithoutSigns @IsPureExchange P Q)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **The windings along the second upper circles** of a simple exchange. -/
theorem inf_sup_windings_le {P Q : BodyPair F} (h : IsSimpleExchange P Q) :
    Q.upper.windings ⊓ (P.lower.windings ⊔ P.upper.windings) ≤
      Q.upper.windings ⊓ P.lower.windings ⊔ P.upper.windings := by
  obtain h | h := h
  · have h1 : P.lower.windings ⊔ P.upper.windings ≤
        P.lower.windings ⊔ Q.upper.windings ⊓ P.upper.windings :=
      sup_le le_sup_left (inf_comm Q.upper.windings _ ▸ h.windings_le)
    exact (inf_le_inf_left _ h1).trans ((inf_sup_assoc_of_le _ inf_le_left).ge.trans
      (sup_le_sup_left inf_le_right _))
  · exact inf_sup_le_of_inf_sup_le h.inf_windings_le

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hσ in
/-- So are those of the circles of a two-handle turned around. -/
theorem inf_sup_familySpan_turned_le {P Q : BodyPair F} (hP : IsDiagramPair k n₀.diagram d₀ P)
    (hQ : IsDiagramPair s n.diagram d Q) (h : IsSimpleExchange P Q) :
    familySpan (turnedMulti σ) 2 ⊓ (familySpan (turnedMulti σ) 0 ⊔ familySpan (turnedMulti σ) 1) ≤
      familySpan (turnedMulti σ) 2 ⊓ familySpan (turnedMulti σ) 0 ⊔
        familySpan (turnedMulti σ) 1 := by
  have hd := pos_of_turnedTwoHandle σ
  have h' := inf_sup_windings_le h
  have hi := (pullbackEquiv d₀.toHomeomorph).dualMap.injective
  rw [windings_eq_map (E := pointed n₀.diagram hd) hP.lower,
    windings_eq_map (E := pointed n₀.diagram hd) hP.upper,
    windings_eq_map (E := pointed n₀.diagram hd) (isReadBy_third σ hσ hQ hd), ← Submodule.map_sup,
    ← Submodule.map_inf _ hi, ← Submodule.map_inf _ hi, ← Submodule.map_sup,
    Submodule.map_le_map_iff_of_injective hi] at h'
  exact h'

section Theory

variable {T : SurfaceTheory .hat SignedGroup.{0}} (hT : T.HasPureExchanges) (B : SurfaceNecks T)
  {G₀ : OwnGroups T k} {G : OwnGroups T s} {h₀ : IsAbsoluteFor k o₀} {h : IsAbsoluteFor s o}

include hσ in
/-- **Homomorphisms of Floer groups** that are exchanges of the circles of a two-handle turned
around, on the surface of its first diagram, are read as the natural morphism. -/
theorem homAll_comp_pureHoms_turned {φ : officialGroup n₀ o₀ ⟶ officialGroup n o}
    (hφ : ∀ {hd₀ : 0 < n₀.diagram.genus + 1 - 1} {hd : 0 < n.diagram.genus + 1 - 1}
      (H : ArePureExchanged (E := pointed n₀.diagram hd₀) (0 : Fin 1)
        (pairTuples (E := pointed n₀.diagram hd₀) d₀ (0 : Fin 1) P.chern)
        (pairTuples (E := pointed n₀.diagram hd₀) d₀ (0 : Fin 1) Q.chern)
        ![n₀.diagram.lower, n₀.diagram.upper, σ.third] ![0, 1, 2])
      {hb' : IsDiagramFamily (pointed n₀.diagram hd₀) σ.third}
      {hx' : CurveFamily.Crosses n₀.diagram.lower σ.third}
      {r : CirclePath (E := pointed n₀.diagram hd₀)
        (pairTuples (E := pointed n₀.diagram hd₀) d₀ (0 : Fin 1) P.chern) (isDiagramFamily_lower _)
        (isDiagramFamily_upper _) (pointed n₀.diagram hd₀).crosses (ownSurface n₀ hd₀)}
      {q : CirclePath (E := pointed n₀.diagram hd₀)
        (pairTuples (E := pointed n₀.diagram hd₀) d₀ (0 : Fin 1) Q.chern) (isDiagramFamily_lower _)
        hb' hx' (ownSurface n₀ hd₀)}
      (_ : r.2.1 = n₀.path) (_ : IntertwinesPaths σ.surfaceEquiv.1 q.2.1 n.path)
      (hr : IsCarried (P := pointed n₀.diagram hd₀) (Q := pointed n₀.diagram hd₀)
        (d₀.trans d₀.symm) (ownPath n₀ hd₀) r)
      (hq : IsCarried (P := pointed n.diagram hd) (Q := pointed n₀.diagram hd₀) (d.trans d₀.symm)
        (ownPath n hd) q),
      φ ≫ (G.iso h hd).hom ≫ T.carry (0 : Fin 1) (0 : Fin 1) (κ := 0) (κ' := 0) hq
          (fun _ _ => by simp) =
        (G₀.iso h₀ hd₀).hom ≫ T.carry (0 : Fin 1) (0 : Fin 1) (κ := 0) (κ' := 0) hr
          (fun _ _ => by simp) ≫ (T.on _ (0 : Fin 1) 0).turnHom (hT 0 H) r q) :
    (G₀.plainReading B).homAll h₀ hP ≫ (pureHoms hT B).all hPQ =
      φ ≫ (G.plainReading B).homAll h hQ := by
  have hd₀ := pos_of_turnedTwoHandle σ
  have hd := pos_of_turnedTwoHandle' σ
  have hc := isAdmissibleFamily_turned σ hσ hP.toIsDiagramPair hQ.toIsDiagramPair hd₀
  have hb' : IsDiagramFamily (pointed n₀.diagram hd₀) σ.third := hc.choose.isDiagramFamily 2
  have hx' : CurveFamily.Crosses n₀.diagram.lower σ.third := hc.choose.crosses 0 2 (by decide)
  obtain ⟨r, q, hr, hq, hr', hq'⟩ := exists_isCarried_turned σ hσ hP.toIsDiagramPair
    hQ.toIsDiagramPair hPQ.chern.toIsUpperExchange hd₀ hd (ha := hb') (hx := hx')
  let v : PairVertex (E := pointed n₀.diagram hd₀) d₀ (0 : Fin 1) .hat P.chern :=
    ⟨_, _, _, _, _, hc.choose_spec.2 0, hc.choose_spec.2 1,
      (isSidedClass_isPairSetting (E := pointed n₀.diagram hd₀) rfl hP.isReadOn).pair
        (isPairSetting_hat rfl hc (i := 0) (j := 1) (by decide) rfl rfl) (i := 0) (j := 1)
          (by decide) rfl rfl, _, r⟩
  let w : PairVertex (E := pointed n₀.diagram hd₀) d₀ (0 : Fin 1) .hat Q.chern :=
    ⟨_, _, _, _, _, hPQ.chern.lower_eq ▸ hc.choose_spec.2 0, hc.choose_spec.2 2,
      (isSidedClass_isPairSetting (E := pointed n₀.diagram hd₀) rfl hP.isReadOn).pair
        (isPairSetting_hat rfl hc (i := 0) (j := 2) (by decide)
          (congrArg (bodyCircles (E := pointed n₀.diagram hd₀) d₀ (0 : Fin 1)) hPQ.chern.lower_eq)
            rfl) (i := 0) (j := 2) (by decide) rfl rfl, _, q⟩
  refine G₀.homAll_comp_pureHoms rfl hP.isReadOn hPQ hT B G h₀ h hP hQ (v := v) (w := w) hr'
    (hq' s n.isAdmissible hQ.toIsDiagramPair) (hκ := fun _ _ => by simp) (hκ' := fun _ _ => by simp)
      ?_
  have e : pureTurn (E := pointed n₀.diagram hd₀) rfl hP.isReadOn hT hPQ.chern 0 v w =
      (T.on _ (0 : Fin 1) 0).turnHom _ r q :=
    pureTurn_eq_turnHom (E := pointed n₀.diagram hd₀) rfl hP.isReadOn hT hPQ.chern 0 hc r q
  exact (hφ ⟨rfl, F, d₀, P.chern, Q.chern, hP.isReadOn, hPQ.chern, rfl, rfl, hc⟩ hr hq hr' _).trans
    (whisker_eq _ (whisker_eq _ e.symm))

end Theory

/-- In the theory of signed groups pure exchanges have morphisms. -/
theorem hasPureExchanges_signedSurfaces : signedSurfaces.HasPureExchanges :=
  fun _ _ _ _ _ _ h => h.areTurned

variable (B : SurfaceNecks signedSurfaces) (h₀ : IsAbsoluteFor k o₀)
  (h : IsAbsoluteFor s o) (hPQ : WithoutSigns @IsSimpleExchange P Q)

include hσ in
/-- **The map of a two-handle turned around** between two structures is read as the natural morphism
of the exchange, when all triangles from the first structure that end at the label of the second
pair end in the second structure. -/
theorem homAll_comp_simpleHoms
    (hψ : ∀ {hd₀ : 0 < n₀.diagram.genus + 1 - 1}, ∀ x ∈ n₀.diagram.spinGenerators k,
      ∀ y ∈ torsionGenerators (turnedMulti σ) (0 : Fin 1) 1 2,
        ∀ v, v.1 ∈ pairTuples (E := pointed n₀.diagram hd₀) d₀ (0 : Fin 1) Q.chern
            n₀.diagram.lower σ.third →
          Nonempty ((turnedMulti σ).TriClass (i := 0) (j := 1) (l := 2) x y v) →
            ∀ w, Carries σ.surfaceEquiv.1 v.1 w.1 → w ∈ n.diagram.spinGenerators s)
    {e : integralGroup n₀ o₀ →ₗ[ℤ[X]] integralGroup n o}
    (he : IsSignedUpperMap.ofTriple (X := reversed X₀) (X' := reversed X) σ.toTripleData σ.output
      σ.surfaceEquiv.1 o₀ o e) :
    ((signedGroups k).plainReading B).homAll h₀ hP ≫
        (simpleHoms hasPureExchanges_signedSurfaces B).hom hPQ =
      SignedGroup.map e.toAddMonoidHom ≫
        ((signedGroups s).plainReading B).homAll h hQ := by
  refine homAll_comp_pureHoms_turned σ hσ hP hQ hPQ.isPureExchange
    hasPureExchanges_signedSurfaces B fun {hd₀ hd} H _ _ _ _ hr₀ hq₀ hr hq => ?_
  exact map_comp_circleCarry_eq (H.areTurned _)
    (inf_sup_familySpan_turned_le σ hσ hP.toIsDiagramPair hQ.toIsDiagramPair hPQ.chern) hr₀ hq₀
    (h₀.exists_isAbsolute hd₀ (cls_classMap 0)).choose_spec
    (h.exists_isAbsolute hd (cls_classMap 0)).choose_spec (fun p => d₀.symm_apply_apply p)
    (fun p => (congrArg d₀.symm (hσ p)).trans (d₀.symm_apply_apply p)) hr hq hψ he
    (hW := AgreeOn.classMap fun _ _ => by simp) (hW' := AgreeOn.classMap fun _ _ => by simp)

include hσ in
/-- **The exchange is zero** on a structure from which no triangle ends at the label of the second
pair. -/
theorem homAll_comp_simpleHoms_eq_zero
    {m : n₀.diagram.integralHomology o₀ n₀.path .hat univ →ₗ[ℤ[X]]
      n.diagram.integralHomology o n.path .hat univ} (hm : IsIntegralTwoHandleMap σ o₀ o m)
    {u : (reversed X).SpinClass} (hQ : IsUnsignedPair u n.diagram d Q)
    (hψ : ∀ {hd₀ : 0 < n₀.diagram.genus + 1 - 1}, ∀ x ∈ n₀.diagram.spinGenerators k,
      ∀ y ∈ torsionGenerators (turnedMulti σ) (0 : Fin 1) 1 2,
        ∀ v, v.1 ∈ pairTuples (E := pointed n₀.diagram hd₀) d₀ (0 : Fin 1) Q.chern
            n₀.diagram.lower σ.third →
          IsEmpty ((turnedMulti σ).TriClass (i := 0) (j := 1) (l := 2) x y v)) :
    ((signedGroups k).plainReading B).homAll h₀ hP ≫
      (simpleHoms hasPureExchanges_signedSurfaces B).hom hPQ = 0 := by
  let n' := withClass n (isAdmissibleFor_hat (isAdmissible_turned σ).2 u)
  have hu := isAbsoluteFor_absoluteSystem (D := n'.diagram) u
  have e := homAll_comp_pureHoms_turned (n := n') σ hσ hP hQ hPQ.isPureExchange
    hasPureExchanges_signedSurfaces B
    (G₀ := signedGroups k) (G := signedGroups u) (h₀ := h₀)
    (h := hu) (φ := SignedGroup.map 0) fun {hd₀ hd} H _ _ _ _ hr₀ hq₀ hr hq => by
      exact map_zero_comp_circleCarry_eq (n := n') (H.areTurned _)
        (inf_sup_familySpan_turned_le (n := n') σ hσ hP.toIsDiagramPair hQ.toIsDiagramPair
          hPQ.chern) hr₀ hq₀ (h₀.exists_isAbsolute hd₀ (cls_classMap 0)).choose_spec
        (hu.exists_isAbsolute hd (cls_classMap 0)).choose_spec (fun p => d₀.symm_apply_apply p)
        hr hq hm hψ
        (hW := AgreeOn.classMap fun _ _ => by simp) (hW' := AgreeOn.classMap fun _ _ => by simp)
  exact e.trans ((eq_whisker (SignedGroup.homMk_zero _) _).trans Limits.zero_comp)

end RefinedNotions.SignedNaturality
