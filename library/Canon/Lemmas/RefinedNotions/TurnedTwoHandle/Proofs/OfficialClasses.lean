/-
Classes that the map of a two-handle turned around carries to each other.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeOfCobordism
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeSteps
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedReadings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassReadings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ModelTriples

/-!
# Classes at the side of a two-handle turned around

Off the tube the sides of the two diagrams of a two-handle turned around are one side. When the map
of the two-handle has values in one structure at an element of Floer homology, this element goes to
its value at this side. Conversely, an element that goes to another one at the side of a two-handle
turned around is carried to it by the map.

## Main results

* `RefinedNotions.carrier_side_eq_preimage`: the sides of the two diagrams.
* `RefinedNotions.exists_pairHomology_map`: the map in the pairs of handlebodies.
* `RefinedNotions.goesTo_of_isMap`, `RefinedNotions.map_eq_of_goesTo`: elements and their values.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open GaugeAnalysis.KnotExterior FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Polynomial Topology

noncomputable section

namespace RefinedNotions

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  {Z : BasedCobordism X X₀} {c : X.carrier × unitInterval → Z.bordism.carrier}
  {h : Z.IsTwoHandle T c}

section Sides

variable (E : DualTube X X₀ T)
  (hE : ∀ y, E.toBase y ∉ T.closedTube → Z.bordism.outEnd y = c (E.toBase y, 1))
  {D₀ : AnalyticDiagram (reversed X₀).orientation} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J)

include hE σ in
/-- Points of the lower handlebody at the top of the cylinder. -/
theorem toBase_eq_of_mem_lowerBody {x : X.carrier} (hx : x ∈ D.lowerBody) {y : X₀.carrier}
    (hy : Z.bordism.outEnd y = c (x, 1)) : E.toBase y = x := by
  obtain ⟨_, _, hi⟩ := exists_isExteriorMap h
  have h1 : E.toBase (E.toBase.symm x) ∉ T.closedTube := by
    rw [E.toBase.apply_symm_apply]
    exact fun h => (σ.surfaceEquiv.2.2.1 h).2 hx
  have h2 := hE _ h1
  rw [E.toBase.apply_symm_apply] at h2
  rw [hi.injective_outEnd (hy.trans h2.symm), E.toBase.apply_symm_apply]

include hE in
/-- The surfaces of the two diagrams. -/
theorem toBase_inclusion (p : D₀.Surface) :
    E.toBase (D₀.inclusion p) = D.inclusion (σ.surfaceEquiv.1 p) := by
  have h1 := D.isDiagram.complexStructure.range_eq.subset (mem_range_self (σ.surfaceEquiv.1 p))
  exact toBase_eq_of_mem_lowerBody E hE σ h1.1 (σ.surfaceEquiv.2.1.2.2.1 p)

include hE σ in
/-- The lower handlebodies of the two diagrams. -/
theorem preimage_lowerBody : E.toBase ⁻¹' D.lowerBody = D₀.lowerBody := by
  obtain ⟨_, _, hi⟩ := exists_isExteriorMap h
  have h1 := σ.surfaceEquiv.2.1.2.2.2.2.1
  ext y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have h2 : E.toBase y ∉ T.closedTube := fun h => (σ.surfaceEquiv.2.2.1 h).2 hy
    obtain ⟨y', hy', e⟩ := h1.ge ⟨_, hy, (hE y h2).symm⟩
    exact hi.injective_outEnd e ▸ hy'
  · obtain ⟨x, hx, e⟩ := h1.le ⟨y, hy, rfl⟩
    rw [mem_preimage, toBase_eq_of_mem_lowerBody E hE σ hx e.symm]
    exact hx

end Sides

variable {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
  (σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path)

section Map

variable {F : BasedSurface} {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P Q : BodyPair F} {t : (reversed X).SpinClass}

/-- **The map of a two-handle turned around** in a pair of handlebodies: the homology of all
generators of the second diagram is read there, and the map is that of an exchange. -/
theorem exists_pairHomology_map (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x)
    (hP : IsDiagramPair k n₀.diagram d₀ P) (ht : n.diagram.IsAdmissibleFor .hat t)
    (hQ : IsDiagramPair t n.diagram d Q) (hR : IsUpperExchange P Q) :
    ∃ ρ : (homologyFunctor (ZMod 2)).obj (totalComplex n) ⟶ pairHomology Q,
      (∀ μ, σ.IsMap (n₀.diagram.spinGenerators k) univ μ → ∀ x,
        ρ (μ x) = exchangeMap hR (readGroup hP x)) ∧
      ∀ u (hu : n.diagram.IsAdmissibleFor .hat u),
        (∀ h' : IsDiagramPair u n.diagram d Q,
          (homologyFunctor (ZMod 2)).map (inclusion (withClass n hu)) ≫ ρ =
              readGroup (n := withClass n hu) h' ∧
            ∃ r, ρ ≫ r = (homologyFunctor (ZMod 2)).map (projection (withClass n hu))) ∧
        (¬ IsDiagramPair u n.diagram d Q →
          (homologyFunctor (ZMod 2)).map (inclusion (withClass n hu)) ≫ ρ = 0) := by
  obtain ⟨π, h1, h2⟩ := exists_comp_hatHoms (n := withClass n ht) σ hσ hP hQ hR
  refine ⟨(homologyFunctor (ZMod 2)).map π, fun μ hμ x => ?_, fun u hu => ⟨fun h' => ?_,
    fun h' => ?_⟩⟩
  · obtain ⟨φ, hφ, hm, e⟩ := h1 μ hμ
    have e1 := homologyFunctor_map_homMk (C := vertexComplex n₀)
      (C' := totalComplex (withClass n ht)) hm.2.2 hφ
    have e2 := congrArg (fun g => (homologyFunctor (ZMod 2)).map g) e
    rw [Functor.map_comp, Functor.map_comp, e1] at e2
    exact congrArg (fun g => g x) e2
  · obtain ⟨e1, r, hr⟩ := (h2 u hu).1 h'
    exact ⟨((homologyFunctor (ZMod 2)).map_comp _ _).symm.trans
      (congrArg (fun g => (homologyFunctor (ZMod 2)).map g) e1), (homologyFunctor (ZMod 2)).map r,
      ((homologyFunctor (ZMod 2)).map_comp _ _).symm.trans
        (congrArg (fun g => (homologyFunctor (ZMod 2)).map g) hr)⟩
  · exact ((homologyFunctor (ZMod 2)).map_comp _ _).symm.trans
      ((congrArg (fun g => (homologyFunctor (ZMod 2)).map g) ((h2 u hu).2 h')).trans
        (Functor.map_zero _ _ _))

end Map

include σ in
/-- The side of the first diagram of a two-handle turned around. -/
theorem carrier_side_eq_preimage (E : DualTube X X₀ T)
    (hE : ∀ y, E.toBase y ∉ T.closedTube → Z.bordism.outEnd y = c (E.toBase y, 1)) :
    n₀.side.carrier = E.toBase ⁻¹' n.side.carrier := by
  have key : ∀ {Y : BasedThreeManifold} {s : Y.SpinClass} (m : FloerVertex Y .hat s),
      m.side.carrier = m.diagram.lowerBody \ range m.diagram.inclusion := fun m => by
    rw [range_inclusion_eq_frontier, ← closure_side, closure_sdiff_frontier]
    exact isOpen_interior.interior_eq.symm
  rw [key, key, preimage_sdiff, preimage_lowerBody E hE σ]
  congr 1
  ext y
  refine ⟨fun ⟨p, hp⟩ => ⟨σ.surfaceEquiv.1 p, ?_⟩, fun ⟨p, hp⟩ => ⟨σ.surfaceEquiv.1.symm p, ?_⟩⟩
  · rw [← toBase_inclusion E hE σ, hp]
  · rw [← E.toBase.injective.eq_iff, toBase_inclusion E hE σ, σ.surfaceEquiv.1.apply_symm_apply, hp]

/-- An element that is read in a pair, at its vertex. -/
theorem exists_isDiagramPair_of_isReading {Y : BasedThreeManifold} {s : Y.SpinClass}
    {n : FloerVertex Y .hat s} {V : BasedSide Y} {F : BasedSurface} {i : C(F, Y.carrier)}
    {P : BodyPair F} {x : n.floerGroup} {z : pairHomology P}
    (h : hatClasses.IsReading V i P (FloerLimit.of n x) z) (hn : n.side = V) (hx : x ≠ 0) :
    ∃ (d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (hd : IsDiagramPair s n.diagram d P),
      (∀ y, i (d y) = n.diagram.inclusion y) ∧ readGroup hd x = z := by
  have hs : ∀ m : FloerVertex Y .hat s, (m.diagram.spinGenerators s).Nonempty := fun m =>
    by_contra fun hk => hx ((bijective_floerLimit_of n).1
      ((eq_zero_of_isEmpty hk _).trans (map_zero _).symm))
  obtain ⟨d, hi⟩ := h.exists_chart hn
  have hd := h.isDiagramPair hs hn hi
  exact ⟨d, hd, hi, hatClasses.unique (isClassReading_of hd hi x) (hn ▸ h)⟩

/-- Different elements stay different among the elements of all structures. -/
theorem injective_map_inclusion {Y : BasedThreeManifold} {s : Y.SpinClass}
    (n : FloerVertex Y .hat s) : Injective ((homologyFunctor (ZMod 2)).map (inclusion n)) := by
  have e : (homologyFunctor (ZMod 2)).map (inclusion n) ≫ (homologyFunctor (ZMod 2)).map
      (projection n) = 𝟙 _ := ((homologyFunctor (ZMod 2)).map_comp _ _).symm.trans
        ((congrArg (fun g => (homologyFunctor (ZMod 2)).map g) inclusion_comp_projection).trans
          ((homologyFunctor (ZMod 2)).map_id _))
  exact LeftInverse.injective (g := (homologyFunctor (ZMod 2)).map (projection n)) fun x =>
    congrArg (fun g => g x) e

/-- **The homology of all generators** is the sum of the parts of the structures. -/
theorem exists_sum_map_projection {Y : BasedThreeManifold} {s : Y.SpinClass}
    {n : FloerVertex Y .hat s} (hadm : ∀ t, n.diagram.IsAdmissibleFor .hat t) :
    ∃ S : Finset Y.SpinClass, ∀ y : (homologyFunctor (ZMod 2)).obj (totalComplex n),
      ∑ t ∈ S, (homologyFunctor (ZMod 2)).map (inclusion (withClass n (hadm t)))
        ((homologyFunctor (ZMod 2)).map (projection (withClass n (hadm t))) y) = y := by
  obtain ⟨S, hS⟩ := exists_sum_projection (n := n) hadm
  refine ⟨S, fun y => ?_⟩
  have h1 := congrArg (fun g => ((homologyFunctor (ZMod 2)).map g).hom y) hS
  rw [(homologyFunctor (ZMod 2)).map_sum, ModuleCat.hom_sum, LinearMap.sum_apply] at h1
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (h1.trans
    (congrArg (fun g => g y) ((homologyFunctor (ZMod 2)).map_id _)))
  rw [Functor.map_comp]
  rfl

/-- A handlebody with the lower circles of the first diagram has those of the second one. -/
theorem isReadBy_turned {F : BasedSurface} {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {V : Body F}
    (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x) (hV : V.IsReadBy d₀ n₀.diagram.lower) :
    V.IsReadBy d n.diagram.lower := by
  obtain ⟨a, ha, hr⟩ := hV
  obtain ⟨τ, hτ⟩ := IsConjugateDiagram.exists_equiv_of_range_eq
    (AnalyticBridge.pointed n.diagram (pos_of_turnedTwoHandle' σ)).lower_disjoint
    (fun i j hij => by
      have h1 := (disjoint_image_iff σ.surfaceEquiv.1.injective).2
        ((AnalyticBridge.pointed n₀.diagram (pos_of_turnedTwoHandle σ)).lower_disjoint hij)
      rwa [← range_comp, ← range_comp] at h1) (fun _ => range_nonempty _)
    (fun _ => range_nonempty _) σ.surfaceEquiv.2.1.1
  refine ha.isReadBy τ.symm fun i => ?_
  obtain ⟨j, rfl⟩ := τ.surjective i
  rw [τ.symm_apply_apply]
  refine (hr j).trans (Eq.trans ?_ (congrArg (d '' ·) (hτ j)))
  rw [← range_comp, ← range_comp]
  exact congrArg range (funext fun t => (hσ _).symm)

variable {E : DualTube X X₀ T} {W : BasedSide X}
  (hE : ∀ y, E.toBase y ∉ T.closedTube → Z.bordism.outEnd y = c (E.toBase y, 1))

include hE in
/-- **Values in one structure.** An element goes to its value at the side of a two-handle turned
around. -/
theorem goesTo_of_isMap (hW : n.side = turnedSide W) {μ}
    (hμ : σ.IsMap (n₀.diagram.spinGenerators k) univ μ) {x₀ : n₀.floerGroup} {x : n.floerGroup}
    (e : μ x₀ = (homologyFunctor (ZMod 2)).map (inclusion n) x) :
    hatClasses.GoesTo E W (FloerLimit.of n₀ x₀) (FloerLimit.of n x) := by
  have h0 : x₀ = 0 → x = 0 := fun h => injective_map_inclusion n
    (e.symm.trans ((congrArg μ h).trans ((map_zero μ).trans (map_zero _).symm)))
  refine ⟨fun h => ?_, fun {F i₀ i} hi {W₀} hW₀ {P Q} hR hWi hQ {z₀} hz₀ => ?_⟩
  · rw [h0 ((bijective_floerLimit_of n₀).1 (h.trans (map_zero _).symm)), map_zero]
    rfl
  have hn₀ : n₀.side = W₀ := BasedSide.ext (by
    rw [carrier_side_eq_preimage σ E hE, hW, hW₀]
    rfl)
  by_cases hx₀ : x₀ = 0
  · have e1 : exchangeMap hR z₀ = 0 := by
      rw [hz₀.eq_zero (by rw [hx₀, map_zero]), map_zero]
    exact ⟨fun z hz => e1.trans (hz.eq_zero (by rw [h0 hx₀, map_zero])).symm, fun _ => e1⟩
  obtain ⟨d₀, hP, hd₀, rfl⟩ := exists_isDiagramPair_of_isReading hz₀ hn₀ hx₀
  obtain ⟨d, hσ, hd⟩ := exists_isReadOn_turned σ hP.isReadOn
  have hi' : ∀ y, i (d y) = n.diagram.inclusion y := fun y => by
    obtain ⟨y, rfl⟩ := σ.surfaceEquiv.1.surjective y
    rw [hσ, ← hi, hd₀]
    exact toBase_inclusion E hE σ y
  have hadm := isAdmissible_turned σ
  have hU : W.carrierᶜ = n.diagram.upperBody := by
    rw [← compl_side, hW]
    rfl
  have hup : Q.upper.IsReadBy d n.diagram.upper := by
    have h1 : ∀ y, i y ∈ n.diagram.upperBody := fun y => hU.le (hWi y)
    rw [hQ, dyingLoops_congr hU hWi h1]
    exact isReadBy_upper (X := reversed X) (D := n.diagram) (i := i) (pos_of_turnedTwoHandle' σ)
      hd.map_point hi' h1
  by_cases ht : ∃ t, IsDiagramPair t n.diagram d Q
  · obtain ⟨t, ht⟩ := ht
    obtain ⟨ρ, h1, h2⟩ := exists_pairHomology_map σ hσ hP (isAdmissibleFor_hat hadm.2 t) ht hR
    have key : exchangeMap hR (readGroup hP x₀) =
        ρ ((homologyFunctor (ZMod 2)).map (inclusion n) x) := (h1 μ hμ x₀).symm.trans
          (congrArg ρ e)
    have hs := h2 s n.isAdmissible
    refine ⟨fun z hz => ?_, fun hz => ?_⟩
    · by_cases hx : x = 0
      · exact (key.trans ((congrArg (fun g => ρ ((homologyFunctor (ZMod 2)).map (inclusion n) g))
          hx).trans ((congrArg ρ (map_zero _)).trans (map_zero _)))).trans
            (hz.eq_zero (by rw [hx, map_zero])).symm
      · obtain ⟨d', h', hd', rfl⟩ := exists_isDiagramPair_of_isReading hz hW hx
        obtain rfl : d' = d := Diffeomorph.ext fun y =>
          hz.isSmoothEmbedding.1.isEmbedding.injective ((hd' y).trans (hi' y).symm)
        exact key.trans (congrArg (fun g => g x) (hs.1 h').1)
    · exact key.trans (congrArg (fun g => g x) (hs.2 fun h' => hz _ (hW ▸
        isClassReading_of h' hi' x)))
  · have : Subsingleton (pairHomology Q) := ModuleCat.subsingleton_of_isZero
      (isZero_homology_pairModel hadm.2 hd (hR.lower_eq ▸ isReadBy_turned σ hσ hP.lower)
        hup (fun t h' => (ht ⟨t, h'⟩).elim) _)
    exact ⟨fun _ _ => this.elim _ _, fun _ => this.elim _ _⟩

include σ in
/-- The side of a two-handle turned around is below the tube, for all functions that continue the
level function of the tube. -/
theorem isBelow_turned (hW : n.side = turnedSide W) {q : X.carrier → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hq0 : ∀ x, levelFn T x = 0 → q =ᶠ[𝓝 x] fun y => levelFn T y - 1)
    (hqT : ∀ x, levelFn T x ≤ 0 → q x < 0 ∧ (IsCriticalPoint (𝓡 3) q x →
      IsNondegenerateCriticalPoint (𝓡 3) q x ∧ IsLowCritical q x)) :
    W.IsBelow (fun x => -q x) T.closedTube := by
  obtain ⟨f, Y, hf, hfU, hfT⟩ := exists_isOrdered_of_turnedTwoHandleTriple σ hq hq0 hqT
  have hc : W.carrier = {x | f x < 0} := by
    rw [hfU, ← compl_side, compl_compl, hW]
    rfl
  exact isBelow_of_isOrdered hf hc hfT fun x hx =>
    neg_pos.2 (hqT x ((mem_closedTube_iff_levelFn x).1 hx)).1

include hE in
/-- **Elements that go to each other** at the side of a two-handle turned around are an element and
its value, and the value has no parts in other structures. -/
theorem map_eq_of_goesTo (hW : n.side = turnedSide W) {μ}
    (hμ : σ.IsMap (n₀.diagram.spinGenerators k) univ μ) {x₀ : n₀.floerGroup} {x : n.floerGroup}
    (hG : hatClasses.GoesTo E W (FloerLimit.of n₀ x₀) (FloerLimit.of n x)) :
    μ x₀ = (homologyFunctor (ZMod 2)).map (inclusion n) x := by
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction T
  have he : ∀ x, levelFn T x = 0 → (fun y => -q y) =ᶠ[𝓝 x] fun y => 1 - levelFn T y := fun x hx =>
    (hq0 x hx).mono fun y hy => (congrArg (-·) hy).trans (neg_sub _ _)
  have hB := isBelow_turned σ hW hq hq0 hqT
  have hadm := isAdmissibleFor_hat (isAdmissible_turned σ).2
  obtain ⟨S, hS⟩ := exists_sum_map_projection (n := n) hadm
  have key : ∀ t, (homologyFunctor (ZMod 2)).map (projection (withClass n (hadm t))) (μ x₀) =
      (homologyFunctor (ZMod 2)).map (projection (withClass n (hadm t)))
        ((homologyFunctor (ZMod 2)).map (inclusion n) x) := fun t => by
    by_cases ht : ∀ m : FloerVertex (reversed X) .hat t, (m.diagram.spinGenerators t).Nonempty
    swap
    · obtain ⟨m, hm⟩ := not_forall.1 ht
      exact (bijective_floerLimit_of (withClass n (hadm t))).1
        ((eq_zero_of_isEmpty hm _).trans (eq_zero_of_isEmpty hm _).symm)
    by_cases hk : ∀ m : FloerVertex (reversed X₀) .hat k, (m.diagram.spinGenerators k).Nonempty
    swap
    · obtain ⟨m, hm⟩ := not_forall.1 hk
      have h1 : x₀ = 0 := (bijective_floerLimit_of n₀).1
        ((eq_zero_of_isEmpty hm _).trans (eq_zero_of_isEmpty hm _).symm)
      have h2 : x = 0 := (bijective_floerLimit_of n).1
        ((hG.eq_zero (eq_zero_of_isEmpty hm _)).trans (map_zero _).symm)
      refine congrArg _ ((congrArg μ h1).trans ((map_zero μ).trans (Eq.symm ?_)))
      exact (congrArg _ h2).trans (map_zero _)
    obtain ⟨u⟩ := nonempty_vertexReading (pos_of_turnedTwoHandle σ) (hk n₀)
    obtain ⟨v⟩ := nonempty_vertexReading (n := withClass n (hadm t)) (pos_of_turnedTwoHandle' σ)
      (ht _)
    have hn₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier := by
      rw [carrier_side_eq_preimage σ E hE, hW]
      rfl
    obtain ⟨g, hg⟩ := exists_isCarriedSide E he h.2.1 (pairReading .hat k) (pairReading .hat t)
      (hne₀ := hk) (hne := ht) u v hB hn₀ hW
    let i₀ : C(v.surface, X₀.carrier) :=
      ⟨fun y => u.incl (g.symm y), u.incl.continuous.comp g.toDiffeomorph.symm.continuous⟩
    have hgi : ∀ y, v.incl (g y) = E.toBase (u.incl y) := hg.incl_apply
    have hi : ∀ y, E.toBase (i₀ y) = v.incl y := fun y =>
      (hgi _).symm.trans (congrArg v.incl (g.toDiffeomorph.apply_symm_apply y))
    have hP := u.isDiagramPair.map g
    have hσ : ∀ y, v.chart (σ.surfaceEquiv.1 y) = (u.chart.trans g.toDiffeomorph) y := fun y =>
      v.isSmoothEmbedding_incl.isEmbedding.injective (((v.incl_chart _).trans
        ((toBase_inclusion E hE σ y).symm.trans (congrArg E.toBase (u.incl_chart y).symm))).trans
          (hgi _).symm)
    have hd₀ : ∀ y, i₀ ((u.chart.trans g.toDiffeomorph) y) = n₀.diagram.inclusion y := fun y =>
      (congrArg u.incl (g.toDiffeomorph.symm_apply_apply _)).trans (u.incl_chart y)
    obtain ⟨ρ, h1, h2⟩ := exists_pairHomology_map σ hσ hP (hadm t) v.isDiagramPair hg.rel
    obtain ⟨-, r, hr⟩ := (h2 t (hadm t)).1 v.isDiagramPair
    have h3 : ρ (μ x₀) = ρ ((homologyFunctor (ZMod 2)).map (inclusion n) x) := by
      have hU : n.side.carrierᶜ = W.carrierᶜ := by
        rw [hW]
        rfl
      have hn : ∀ y, v.incl y ∈ n.side.carrierᶜ := fun y => (compl_side n).ge
        (n.diagram.isDiagram.complexStructure.range_eq.subset (mem_range_self (v.chart.symm y))).2
      have hGo := hG.map_eq hi hn₀ hg.rel (fun y => hU.le (hn y))
        ((v.upper_pair hn).trans (dyingLoops_congr hU _ _)) (isClassReading_of hP hd₀ x₀)
      have hs := h2 s n.isAdmissible
      refine (h1 μ hμ x₀).trans ?_
      by_cases h' : IsDiagramPair s n.diagram v.chart v.pair
      · exact (hGo.1 _ (hW ▸ isClassReading_of h' v.incl_chart x)).trans
          (congrArg (fun g => g x) (hs.1 h').1).symm
      · refine Eq.trans ?_ (congrArg (fun g => g x) (hs.2 h')).symm
        by_cases hz : ∃ z, hatClasses.IsReading (turnedSide W) v.incl v.pair (FloerLimit.of n x) z
        · obtain ⟨z, hz⟩ := hz
          refine (hGo.1 z hz).trans (hz.eq_zero ?_)
          by_contra hx
          obtain ⟨d, hd, hd', -⟩ := exists_isDiagramPair_of_isReading hz hW fun h0 =>
            hx (by rw [h0, map_zero])
          obtain rfl : d = v.chart := Diffeomorph.ext fun y =>
            v.isSmoothEmbedding_incl.isEmbedding.injective ((hd' y).trans (v.incl_chart y).symm)
          exact h' hd
        · exact hGo.2 (not_exists.1 hz)
    exact ((congrArg (fun g => g (μ x₀)) hr).symm.trans (congrArg r h3)).trans
      (congrArg (fun g => g ((homologyFunctor (ZMod 2)).map (inclusion n) x)) hr)
  exact (hS _).symm.trans ((Finset.sum_congr rfl fun t _ => congrArg _ (key t)).trans (hS _))

end RefinedNotions

end
