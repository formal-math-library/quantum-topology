/-
The rigid holomorphic discs of a generic Heegaard diagram, with coordinates along them.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanAppend
import Canon.Lemmas.FloerAnalysis.GenericCurves.TurnedDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscIndex

/-!
# Regular discs of generic diagrams

The holomorphic discs of index one of a generic Heegaard diagram are regular, and the kernel of the
linearised equation consists of the translations of the strip. The constant discs are regular, too,
and the kernel is zero. Near each other disc there are regular discs.

## Main results

* `SeibergWitten.HeegaardPlug.IsGenericDiagram.nonempty_regularDisc`: discs of index one.
* `SeibergWitten.HeegaardPlug.IsGenericDiagram.mem_closure_regularDisc`: all discs.
* `SeibergWitten.HeegaardPlug.IsGenericDiagram.nonempty_regularDisc_const`: constant discs.
-/

open FloerAnalysis FloerAnalysis.Duality FloerAnalysis.GenericCurves HeegaardFloer Metric Set
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}

/-- Holomorphic discs of a generic diagram that are clean at the basepoint are regular discs. -/
private theorem IsGenericDiagram.exists_regularDisc_of_isCleanAt (hE : IsGenericDiagram E)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y : E.SymProduct}
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsWhitneyDisk (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y u)
    (h : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u) {μ : ℤ}
    (h1 : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper)
      (Quot.mk _ ⟨u, hu⟩) μ)
    (hc : ∀ ζ ∈ verticalStrip 0 1,
      IsCleanAt E.basepoint (fun ζ => stripForm u (ζ.re, ζ.im)) ζ) :
    ∃ n : ℕ, n = μ ∧ Nonempty (RegularDisc p E.lower E.upper E.basepoint x y u n) := by
  have hd : 0 < E.genus + 1 - 1 := hE.genus_pos
  have hJ := hE.mem_genericPaths
  obtain ⟨hx, hy⟩ := endpoints_mem hu
  have hu' : TR.IsDisc (AnalyticBridge.data E hd) ⟨_, hJ.1⟩ ⟨x, hx⟩ ⟨y, hy⟩ u := ⟨hu, h⟩
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs _ _ _ _ _ hu'
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, hreg⟩ :=
    FloerTheory.GenericPaths.isRegularDisc_of_isTransverse _ hp hp' _ hJ.2.2 hu'
  obtain ⟨hF, hi⟩ := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs _) _ _ _ _ hu' _ _ _ _ _ _
    hΦ ξ hξ
  have hi := (LinearMap.index_of_surjective hreg.2).symm.trans (hi μ h1)
  exact ⟨_, hi, ⟨{
    chart := Φ
    inverse := Ψ
    source := V
    target := W
    radius := ρ
    time := R
    curve := ξ
    two_lt := hp
    ne_top := hp'
    isWhitneyDisk := hu
    isDiscChart := hΦ
    isStripCoeff := TR.isStripCoeff_const (A := AnalyticBridge.data E hd) hΦ _ ⟨_, hJ.1⟩
    isHolomorphicDisk := h
    isSmoothUpToBoundary := hsm
    hasExponentialEnds := hends
    isSectionOf := hξ
    isCleanAt := hc
    surjective := hreg.2
    finiteDimensional := hF.finite_ker
    finrank_eq := rfl }⟩⟩

/-- **The discs of index one** of a generic diagram are regular discs. -/
theorem IsGenericDiagram.nonempty_regularDisc (hE : IsGenericDiagram E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {x y : E.SymProduct} {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsWhitneyDisk (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y u)
    (h : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u)
    (h1 : HasMaslovIndex SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) x y u 1) :
    Nonempty (RegularDisc p E.lower E.upper E.basepoint x y u 1) := by
  obtain ⟨n, hn, h2⟩ := hE.exists_regularDisc_of_isCleanAt hp hp' hu h ⟨u, hu, rfl, h1⟩
    (hE.isCleanAt hu h h1)
  obtain rfl : n = 1 := by exact_mod_cast hn
  exact h2

/-- **Near each disc** of a generic diagram there are regular discs of the same class. Here the
circles are in the other order. -/
theorem IsGenericDiagram.mem_closure_regularDisc (hE : IsGenericDiagram E) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y : E.SymProduct}
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsWhitneyDisk (torus (range ∘ E.upper)) (torus (range ∘ E.lower)) y x u)
    (h : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u) {μ : ℤ}
    (hμ : HasMaslovIndex SymmetricProductSpace.mk (range ∘ E.upper) (range ∘ E.lower) y x u μ) :
    u ∈ closure {v | (∃ hv, (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus (range ∘ E.upper))
        (torus (range ∘ E.lower)) y x) = Quot.mk _ ⟨u, hu⟩) ∧
      ∃ n : ℕ, n = μ ∧ Nonempty (RegularDisc p E.upper E.lower E.basepoint y x v n)} := by
  have hd : 0 < E.genus + 1 - 1 := hE.genus_pos
  obtain ⟨hl, hup, hc⟩ := RationalGrading.crossing_families E
  have hu' := isWhitneyDisk_halfTurn hu
  obtain ⟨hx, hy⟩ := endpoints_mem hu'
  have h1 := mem_closure_iff_frequently.1 (hE.mem_closure hu'
    (isHolomorphicDisk_halfTurn (fun _ _ => rfl) h))
  have h2 := TR.eventually_class_eq (D := AnalyticBridge.pointed E hd) (x := ⟨x, hx⟩)
    (y := ⟨y, hy⟩) hu'
  have h3 := map_mem_closure (ContinuousMap.continuous_precomp negDisk)
    (mem_closure_iff_frequently.2 (h1.and_eventually h2)) (t := {v | (∃ hv, (Quot.mk _ ⟨v, hv⟩ :
      WhitneyClass (torus (range ∘ E.upper)) (torus (range ∘ E.lower)) y x) = Quot.mk _ ⟨u, hu⟩) ∧
      ∃ n : ℕ, n = μ ∧ Nonempty (RegularDisc p E.upper E.lower E.basepoint y x v n)})
    fun v ⟨⟨hv, hv', hcv⟩, hvu⟩ => ?_
  · rwa [show (halfTurn u).comp negDisk = u from halfTurn_halfTurn u] at h3
  · obtain ⟨n, hn, ⟨D⟩⟩ := hE.exists_regularDisc_of_isCleanAt hp hp' hv hv' (μ := μ) ⟨_, hu',
      (hvu hv).symm, hasMaslovIndex_halfTurn SymmetricProductSpace.mk_eq_mk_iff hup hl
        (crosses_symm hc) hu hμ⟩ hcv
    refine ⟨⟨isWhitneyDisk_halfTurn hv, (congrArg classMap (hvu hv)).trans (congrArg (Quot.mk _)
      (Subtype.ext (halfTurn_halfTurn u)))⟩, n, hn, D.nonempty_halfTurn⟩

/-- A constant tuple of different points that does not contain `z` is clean at `z`. -/
private theorem isCleanAt_const {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {z : S} (ζ : ℂ) : ∀ {d : ℕ} {q : Fin d → S}, Function.Injective q →
      (∀ i, q i ≠ z) → IsCleanAt z (fun _ => SymmetricProductSpace.mk q) ζ
  | 0, q, _, _ => fun p hp => by
    obtain ⟨i, -⟩ := SymmetricProductSpace.mem_points_mk.1 hp
    exact i.elim0
  | d + 1, q, hq, hz => by
    have h1 := (isCleanAt_const ζ (hq.comp (Fin.succ_injective d)) fun i => hz i.succ).append
      continuousAt_const (e := q 0) (fun h => ?_) (hz 0)
    · have h2 : appendPoint (SymmetricProductSpace.mk (q ∘ Fin.succ), q 0) =
          SymmetricProductSpace.mk q := Sym.coe_injective (by
        change SymmetricProductSpace.points _ = SymmetricProductSpace.points _
        rw [points_appendPoint, SymmetricProductSpace.points_mk,
          SymmetricProductSpace.points_mk, List.ofFn_succ, ← Multiset.cons_coe]
        rfl)
      rwa [h2] at h1
    · obtain ⟨i, hi⟩ := SymmetricProductSpace.mem_points_mk.1 h
      exact i.succ_ne_zero (hq hi)

/-- **The constant discs** of a generic diagram are regular discs. -/
theorem IsGenericDiagram.nonempty_regularDisc_const (hE : IsGenericDiagram E) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x : E.SymProduct}
    (hx : x ∈ torus (range ∘ E.lower) ∩ torus (range ∘ E.upper)) :
    Nonempty (RegularDisc p E.lower E.upper E.basepoint x x (.const _ x) 0) := by
  have hu : IsWhitneyDisk (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x x (.const _ x) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  obtain ⟨hl, hup, hc⟩ := RationalGrading.crossing_families E
  refine (hE.exists_regularDisc_of_isCleanAt (μ := 0) hp hp' hu
    (PlaneModel.isHolomorphicDisk_constDisk _ x) ⟨_, hu, rfl, ?_⟩ fun ζ _ => ?_).elim fun n h => ?_
  · obtain ⟨μ, hμ, -⟩ := ClassMaslov.exists_maslovIndex_family SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      hl hup (ContinuousMap.HomotopicWith.refl _ hu)
    by_cases h0 : μ = 0
    · subst h0
      exact hμ
    · obtain ⟨c, c', h⟩ := GLUA.exists_ne_of_isMaslovIndex hl hup hc hx (μ := μ)
        (φ := Quot.mk _ ⟨_, hu⟩) ⟨_, hu, rfl, hμ⟩ h0 hu rfl
      exact absurd rfl h
  · obtain ⟨q, hq, rfl⟩ := hx.1
    have h1 : (fun ζ : ℂ => stripForm (.const _ (SymmetricProductSpace.mk q)) (ζ.re, ζ.im)) =
        fun _ => SymmetricProductSpace.mk q := by
      funext ζ
      simp [stripForm, diskExtension]
    rw [h1]
    refine isCleanAt_const ζ (fun i j hij => ?_) fun i hi => ?_
    · by_contra hne
      exact disjoint_left.1 (hl.disjoint hne) (hq i) (hij ▸ hq j)
    · refine RationalGrading.basepoint_mem_offCurves E (.inl (mem_iUnion.2 ⟨i, ?_⟩))
      exact hi ▸ hq i
  · obtain rfl : n = 0 := by exact_mod_cast h.1
    exact h.2

end SeibergWitten.HeegaardPlug
