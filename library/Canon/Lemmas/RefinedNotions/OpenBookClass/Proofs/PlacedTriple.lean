/-
The triple of a turned two-handle on a given surface with given data.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.PeriodicDiscs
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.GenericSurface
import Canon.Lemmas.KnotFloer.SurgeryFormula.AnalyticOfData
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.ComplexStructure
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.ModelLabels
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.ToBase
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.TriplyPeriodic

/-!
# The triple of a turned two-handle on a given surface

A triple of families of circles that is placed at a side of a surgered manifold holds diagrams of
both manifolds on one surface. With any complex structure without spheres at the crossings and any
common data these are diagrams with analytic data. When the second and the third family are in
subordinate position and the knot is a core dual to a circle of the third one, the triple is one of
the two-handle turned around, for all nearly symmetric paths.

## Main definitions

The names are in the namespace `RefinedNotions.OpenBookClass`.

* `IsGeneric D Y`: no sphere passes through the crossings of the triple `D` on the surface `Y`.
* `surgeredDiagram`, `baseDiagram`: the diagrams of the two manifolds.
* `turnedTwoHandleTriple`: the triple of the turned two-handle.

## Main result

* `exists_isGeneric`: there is such a surface.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherProofs.ContactClass
open FurtherTheory.FloerNaturality (MarkedSurface)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open KnotFloer.SurgeryFormula (analyticDiagramOfData)
open FurtherProofs.FloerNaturality (markedMulti)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- A stage at a side with one basepoint is a diagram, with the complex structure of any surface
identified with its own. -/
theorem isComplexHeegaardDiagram_stage {M : Canon.ClosedOrientedManifold 3} (A : MOV.Stage M)
    (hA : MOV.IsSide A.side) (m : Fin A.diagram.k) (Y : MarkedSurface A.diagram.Surface) :
    IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation) A.diagram.d 1
      (closure A.side) A.sideᶜ
      (fun i : Fin (A.diagram.d + 1 - 1) => (A.map ∘ Y.map.symm) ∘ Y.map ∘ A.diagram.lower i)
      (fun i : Fin (A.diagram.d + 1 - 1) => (A.map ∘ Y.map.symm) ∘ Y.map ∘ A.diagram.upper i)
      (fun _ => (A.map ∘ Y.map.symm) (Y.map (A.diagram.w m))) (A.map ∘ Y.map.symm) := by
  have key : ∀ {g k d : ℕ} (_ : k = 1) (_ : d + 1 = g + k) (h : g + k - 1 = d) (m : Fin k)
      {a b : Fin d → Circle → A.diagram.Surface} {w : Fin k → A.diagram.Surface},
      IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation) g k
        (closure A.side) A.sideᶜ (fun i => A.map ∘ a (Fin.cast h i))
        (fun i => A.map ∘ b (Fin.cast h i)) (A.map ∘ w) A.map →
      IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation) d 1
        (closure A.side) A.sideᶜ (fun i : Fin (d + 1 - 1) => A.map ∘ a i)
        (fun i : Fin (d + 1 - 1) => A.map ∘ b i) (fun _ => A.map (w m)) A.map := by
    rintro g _ d rfl hd hgd m a b w h
    obtain rfl : d = g := by omega
    exact (funext fun i => congrArg (A.map ∘ w) (Subsingleton.elim i m) :
      A.map ∘ w = fun _ => A.map (w m)) ▸ h
  have h := key A.k_eq_one A.diagram.d_add_one A.diagram.genus_add_k_sub_one m
    (A.isComplexHeegaardDiagram hA)
  have hι : ∀ x, (A.map ∘ Y.map.symm) (Y.map x) = A.map x := fun x =>
    congrArg A.map (Y.map.symm_apply_apply x)
  have ha : ∀ c : Fin (A.diagram.d + 1 - 1) → Circle → A.diagram.Surface,
      (fun i => (A.map ∘ Y.map.symm) ∘ Y.map ∘ c i) = fun i => A.map ∘ c i :=
    fun c => funext fun i => funext fun u => hι _
  rw [ha, ha, hι]
  exact { isPointed := h.isPointed
          complexStructure := FloerTheory.GradingDefect.isSurfaceComplexStructure_comp_diffeomorph
            Y.map.symm (BP.det_mfderiv_symm_pos Y.map fun x =>
              Y.isOrientationPreservingOn x trivial) h.complexStructure
          lower_isSmoothEmbedding := h.lower_isSmoothEmbedding
          upper_isSmoothEmbedding := h.upper_isSmoothEmbedding
          exists_crossing := h.exists_crossing }

/-- Injective maps keep circles in subordinate position. -/
theorem hasSubordinatePosition_comp {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] {d n : ℕ} {b c : Fin d → Circle → S} {z : S}
    (h : HasSubordinatePosition b c z n) {φ : S → S'} (hφ : Continuous φ) (hi : Injective φ) :
    HasSubordinatePosition (fun i => φ ∘ b i) (fun i => φ ∘ c i) (φ z) n := by
  obtain ⟨σ, L, hL, hdis, hone, htwo⟩ := h
  have hc : ∀ i j, (range (φ ∘ b i) ∩ range (φ ∘ c j)).ncard = (range (b i) ∩ range (c j)).ncard :=
    fun i j => by
      rw [range_comp, range_comp, ← image_inter hi, ncard_image_of_injective _ hi]
  refine ⟨σ, L, hL, fun i j hj => ?_, fun i hi => (hc i _).trans (hone i hi), fun i hi' => ?_⟩
  · rw [range_comp, range_comp]
    exact (disjoint_image_iff hi).2 (hdis i j hj)
  · obtain ⟨h2, F, hF, hF0, hFi, hFr, hFo⟩ := htwo i hi'
    refine ⟨(hc i _).trans h2, φ ∘ F, hφ.comp hF, fun u => congrArg φ (hF0 u), hi.comp hFi, ?_,
      fun p hp => hFo p ?_⟩
    · rw [range_comp φ (c (σ i)), ← hFr, ← range_comp]
      rfl
    · have key : ∀ (g : Fin d → Circle → S) (k : Fin d),
          φ (F p) ∈ otherCircles (fun i => φ ∘ g i) ∅ k → F p ∈ otherCircles g ∅ k := by
        rintro g k (h | h)
        · exact h.elim
        · obtain ⟨j, hj, u, hu⟩ := mem_iUnion₂.1 h
          exact .inr (mem_iUnion₂.2 ⟨j, hj, u, hi hu⟩)
      rcases hp with hp | hp | hp
      exacts [.inl (hi hp), .inr (.inl (key _ _ hp)), .inr (.inr (key _ _ hp))]

/-- **A generic surface** for the triple `D`: no non-constant sphere in the symmetric product of `Y`
passes through a generator of the first family and another one. -/
def IsGeneric (D : MultiDiagram 3) (Y : MarkedSurface D.Surface) : Prop :=
  ∀ j : Fin 3, 0 ≠ j → ∀ u v : ℂ → SymmetricProductSpace Y.Carrier D.d,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin D.d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin D.d → ℂ) v →
    (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) → u 0 ∈ torus (range ∘ (markedMulti D Y).curve 0) ∩
      torus (range ∘ (markedMulti D Y).curve j) → ∀ z, u z = u 0

/-- There is a generic surface. -/
theorem exists_isGeneric {D : MultiDiagram 3} (hk : D.k = 1) : ∃ Y, IsGeneric D Y := by
  have hS : Surface.IsOfType D.Surface D.d 0 0 := by
    have h := D.d_add_one
    rw [show D.d = D.genus by omega]
    exact D.isOfType
  obtain ⟨S, tS, cS, rS, nS, φ, hφ, hgen⟩ :=
    FloerTheory.GradingDefect.exists_diffeomorph_generic_of_isOfType hS
      (finite_iUnion fun j : {j : Fin 3 // 0 ≠ j} => D.finite_inter j.2)
  exact ⟨⟨S, φ, fun x _ => hφ x⟩, fun j hj => hgen (D.curve 0) (D.curve j) (D.curve_disjoint 0)
    fun i k => (inter_subset_inter (subset_iUnion (fun i => range (D.curve 0 i)) i)
      (subset_iUnion (fun k => range (D.curve j k)) k)).trans (subset_iUnion
        (fun j : {j : Fin 3 // 0 ≠ j} => (⋃ c, range (D.curve 0 c)) ∩ ⋃ c, range (D.curve j c))
          ⟨j, hj⟩)⟩

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}
  {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
  (hD : IsTurnedTriple E D U e) (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
  (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U)) {Y : MarkedSurface D.Surface}
  (hY : IsGeneric D Y) (Δ : MultiAnalyticData (markedMulti D Y))

/-- The diagram of the surgered manifold on the surface `Y`: the first and the second family. -/
def surgeredDiagram : AnalyticDiagram (-X₀.orientation) :=
  analyticDiagramOfData (lower := (markedMulti D Y).curve 0) (upper := (markedMulti D Y).curve 1)
    (w := (markedMulti D Y).w (Fin.cast hD.one.symm 0))
    (isComplexHeegaardDiagram_stage (hD.stage (BP.isOpen_of_isSide hU)) hU _ Y)
    (hY 1 (by decide)) (Δ.exists_isNearlySymmetric.imp fun _ h => h 0 1)
    (Δ.pairData 0 1 (by decide)).meetsEveryRegion (Δ.w_mem _)
    (Δ.pairData 0 1 (by decide)).disjoint_closure

/-- The first and the third family as a diagram of the manifold of the knot. -/
def baseStage : MOV.Stage (reversed X).toClosed where
  diagram := D.pair 0 2 (by decide)
  k_eq_one := hD.one
  side := E.toBase '' U
  isOpen_side := BP.isOpen_of_isSide hX
  map := E.toBase ∘ e
  placed := hD.placed_base

/-- The diagram of the manifold of the knot on the surface `Y`: the first and the third family. -/
def baseDiagram : AnalyticDiagram (-X.orientation) :=
  analyticDiagramOfData (lower := (markedMulti D Y).curve 0) (upper := (markedMulti D Y).curve 2)
    (w := (markedMulti D Y).w (Fin.cast hD.one.symm 0))
    (isComplexHeegaardDiagram_stage (baseStage hD hX) hX _ Y)
    (hY 2 (by decide)) (Δ.exists_isNearlySymmetric.imp fun _ h => h 0 2)
    (Δ.pairData 0 2 (by decide)).meetsEveryRegion (Δ.w_mem _)
    (Δ.pairData 0 2 (by decide)).disjoint_closure

include hD in
/-- The triple is subordinate to the knot. -/
theorem isSubordinate (Y : MarkedSurface D.Surface)
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    (hs : ∀ m, HasSubordinatePosition (D.curve 2) (D.curve 1) (D.w m) 1)
    (hK : TurnedTwoHandleTriple.IsDualCore (E.toBase '' U)ᶜ
      (fun i => E.toBase ∘ e ∘ D.curve 2 i) (range (K 0))) (m : Fin D.k) :
    TurnedTwoHandleTriple.IsSubordinate W.bordism.outEnd (fun x => c (x, 1)) (e ∘ Y.map.symm)
      (E.toBase ∘ e ∘ Y.map.symm) (closure U) (closure (E.toBase '' U)) (E.toBase '' U)ᶜ
      T.closedTube (range (K 0)) ((markedMulti D Y).w m) ((markedMulti D Y).w m)
      ((markedMulti D Y).curve 0) ((markedMulti D Y).curve 0) ((markedMulti D Y).curve 1)
      ((markedMulti D Y).curve 2) ((markedMulti D Y).curve 2) (Homeomorph.refl Y.Carrier) := by
  set N := markedMulti D Y
  have hcl : closure (E.toBase '' U) = E.toBase '' closure U := closure_image_toBase hD.disjoint
  have hoff : ∀ y ∈ closure U, E.toBase y ∉ T.closedTube := fun y hy h =>
    disjoint_left.1 hD.disjoint ((E.toBase_mem_closedTube_iff y).1 h) hy
  have hmem : ∀ x, e x ∈ closure U := fun x =>
    frontier_subset_closure (hD.placed.range_eq.subset (mem_range_self x))
  have hfam : ∀ l, Isotopy.IsDiagramFamily (N.pair 0 1 (by decide)) (N.curve l) := fun l =>
    ⟨N.curve_isSmoothEmbedding l, N.curve_disjoint l, fun k => N.w_notMem k l, N.component l⟩
  have hadm := isAdmissible_markedMulti hD.isAdmissible Y
  have : Subsingleton (Fin D.k) := by rw [hD.one]; infer_instance
  have hw : range N.w = {N.w m} := by
    rw [show N.w = fun _ => N.w m from funext fun i => congrArg N.w (Subsingleton.elim i m)]
    have : Nonempty (Fin N.k) := ⟨m⟩
    exact range_const
  refine ⟨⟨rfl, rfl, fun p => hE _ (hoff _ (hmem _)), rfl, ?_, mdifferentiable_id,
    mdifferentiable_id⟩, fun x hx => ⟨?_, ?_⟩, ?_, ⟨?_, hasSubordinatePosition_comp (hs m)
      Y.map.continuous Y.map.injective⟩, fun P => eq_zero_of_isTriplyPeriodicDomain hadm hw⟩
  · rw [hcl, image_image]
    exact image_congr fun y hy => hE y (hoff y hy)
  · rintro ⟨y, hy, rfl⟩
    exact hoff y (subset_closure hy) hx
  · intro h
    obtain ⟨y, hy, rfl⟩ := hcl.subset h
    exact hoff y hy hx
  · have h2 : (fun i => E.toBase ∘ e ∘ D.curve 2 i) =
        fun i => (E.toBase ∘ e ∘ Y.map.symm) ∘ Homeomorph.refl Y.Carrier ∘ N.curve 2 i :=
      funext fun i => funext fun u => congrArg (E.toBase ∘ e) (Y.map.symm_apply_apply _).symm
    exact h2 ▸ hK
  · exact FloerTheory.AbsoluteGrading.isPointedTriple_of_isDiagramFamily
      (D := N.pair 0 1 (by decide)) hD.one m (hfam 0) (hfam 2) (hfam 1)
      (N.transverse 0 2 (by decide)) (N.transverse 0 1 (by decide))
      (N.transverse 2 1 (by decide))
      (N.no_triple_point 0 2 1 (by decide) (by decide) (by decide))

/-- **The triple of the turned two-handle** on the surface `Y` with the data `Δ`, when the third
family is in subordinate position to the second one and the knot is a core dual to one of its
circles. -/
def turnedTwoHandleTriple (h : W.IsTwoHandle T c)
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    (hs : ∀ m, HasSubordinatePosition (D.curve 2) (D.curve 1) (D.w m) 1)
    (hK : TurnedTwoHandleTriple.IsDualCore (E.toBase '' U)ᶜ
      (fun i => E.toBase ∘ e ∘ D.curve 2 i) (range (K 0)))
    {J₀ : (surgeredDiagram hD hU hY Δ).StructurePath} {J : (baseDiagram hD hX hY Δ).StructurePath}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (surgeredDiagram hD hU hY Δ).nearDiagonal (surgeredDiagram hD hU hY Δ).metric J₀)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (baseDiagram hD hX hY Δ).nearDiagonal (baseDiagram hD hX hY Δ).metric J) :
    TurnedTwoHandleTriple h (surgeredDiagram hD hU hY Δ) J₀ (baseDiagram hD hX hY Δ) J where
  third := (markedMulti D Y).curve 2
  isTripleDiagram := isTripleDiagram_of_third (X := reversed X₀) (D := surgeredDiagram hD hU hY Δ)
    ((markedMulti D Y).curve_isSmoothEmbedding 2) ((markedMulti D Y).curve_disjoint 2)
    fun p hp => by
      obtain ⟨i, hi, -⟩ := (markedMulti D Y).component 2 p hp
      have : Subsingleton (Fin D.k) := by rw [hD.one]; infer_instance
      obtain rfl : i = Fin.cast hD.one.symm 0 := Subsingleton.elim i _
      exact hi
  transverse_lower := (markedMulti D Y).transverse 0 2 (by decide)
  transverse_upper := (markedMulti D Y).transverse 1 2 (by decide)
  no_triple_point := (markedMulti D Y).no_triple_point 0 1 2 (by decide) (by decide) (by decide)
  marked := Δ.marked
  basepoint_mem := Δ.w_mem _
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric := Δ.exists_isNearlySymmetric.imp fun _ h => ⟨h 0 1, h 1 2, h 2 0⟩
  meetsEveryRegion := by
    have hC : (⋃ k, range ((markedMulti D Y).curve 0 k) ∪ range ((markedMulti D Y).curve 1 k) ∪
        range ((markedMulti D Y).curve 2 k)) = ⋃ i, ⋃ c, range ((markedMulti D Y).curve i c) := by
      rw [iUnion_union_distrib, iUnion_union_distrib]
      ext x
      rw [mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_two]
      exact or_assoc
    have h : ∀ p ∉ ⋃ k, range ((markedMulti D Y).curve 0 k) ∪ range ((markedMulti D Y).curve 1 k) ∪
        range ((markedMulti D Y).curve 2 k), ∃ q ∈ Δ.marked, q ∈ connectedComponentIn
          (⋃ k, range ((markedMulti D Y).curve 0 k) ∪ range ((markedMulti D Y).curve 1 k) ∪
            range ((markedMulti D Y).curve 2 k))ᶜ p := hC ▸ Δ.meetsEveryRegion
    exact h
  disjoint_closure := disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨Δ.disjoint_closure 0,
    Δ.disjoint_closure 1⟩, Δ.disjoint_closure 2⟩
  surfaceEquiv := ⟨Homeomorph.refl Y.Carrier, isSubordinate hD Y hE hs hK _⟩
  output := J
  intertwines := intertwinesPaths_id _
  isNearlySymmetric := ⟨hJ₀, hJ⟩

end RefinedNotions.OpenBookClass

end
