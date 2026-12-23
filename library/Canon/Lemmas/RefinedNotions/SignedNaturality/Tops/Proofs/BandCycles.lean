/-
The points of a band pair have no signed discs near the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPairDifferential
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CoordinateSystem
import Canon.Lemmas.RefinedNotions.SignedNaturality.ChangedPaths.Proofs.PathStrips
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteUnits
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.LensCycles

/-!
# Cycles of band pairs

The upper circles of a band pair are graphs over the lower ones, so its discs of index one that
avoid the basepoint are in lenses.  With the absolute signs a point that is a cycle modulo two is a
cycle, near the complex structure.  The same holds for all pairs with a table of lenses.

## Main results

* `RefinedNotions.SignedNaturality.exists_nhds_discs_eq_zero_of_table`: pairs with a table of lenses.
* `RefinedNotions.SignedNaturality.exists_nhds_discs_eq_zero`: band pairs.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The points of a band pair choose one crossing in every band. -/
theorem isBandChoice_generator {D : PointedDiagram} (R : PairRealisation D) (x : D.Generator) :
    LensTable.IsBandChoice R.table id x.1 := by
  classical
  obtain ⟨s, rfl⟩ := R.bijective_generator.surjective x
  refine ⟨fun p hp => ?_, fun i => ?_⟩
  · obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
    exact ⟨(k, s k), rfl⟩
  · have h := fun b => R.count_generator s (i, b)
    have h₁ := h true
    have h₂ := h false
    cases hs : s i <;> simp [hs] at h₁ h₂ <;> simp [h₁, h₂]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {i j : Fin N}

/-- **A cycle modulo two of a pair with a table of lenses is a cycle**, near the complex
structure. -/
theorem exists_nhds_discs_eq_zero_of_table (hk : D.k = 1) (hij : i ≠ j) {ι C : Type*} [Fintype ι]
    {T : RegionTable (range ∘ D.curve i) (range ∘ D.curve j) (range D.w) (ι × Bool) C}
    {e : ι × Bool → C} (hinj : Injective e)
    (he : ∀ c k, T.quarter (e c) k = (lensQuarter c.2 k).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ k, T.quarter c k = none)
    (hchoice : ∀ x : D.Generator i j, LensTable.IsBandChoice T e x.1) {l : ι → Fin D.d}
    {G : ι → ℝ × ℝ → D.Surface}
    (hl : IsLensFamily (curveUnion (range ∘ D.curve i)) (curveUnion (range ∘ D.curve j)) G)
    (hlow : ∀ n, range (D.curve i (l n)) = range fun u => G n (u, 0))
    (hup : ∀ n, range (D.curve j (l n)) = range fun u => G n (u, lensHeight u))
    (hreg : ∀ c, T.region c = bandLenses (G c.1) c.2) (Δ : MultiAnalyticData D) (m : Fin D.k)
    (θ : D.Generator i j) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)), ∀ P ∈ V,
      Δ.IsRegularPath 3 i j hij P →
        (D.pair i j hij).hatDifferential P (Finsupp.single θ 1) = 0 →
          ∀ y, (absoluteRule D.Surface D.d).discs m P θ y = 0 := by
  obtain ⟨ha, hb, hab⟩ := isSmoothFamily_and_crosses D hij
  obtain ⟨V, hV, hVJ⟩ := exists_nhds_finsum_diskSign_eq_zero (D := D.pair i j hij) hinj he hne hk
    hchoice hl hlow hup hreg (Δ.pairData i j hij)
    (isCoordinateSystem_discOrientation ha hb hab) θ m
  have e (P : D.PathOn) {x y : D.Generator i j}
      (t : Degeneration.Disc (D.curve i) (D.curve j) P x y) :
      (absoluteRule D.Surface D.d).disc t =
        (discOrientation ha hb hab).diskSign (x := x) (y := y) P t.1.1 t.2.1 :=
    dif_pos ⟨ha, hb, hab⟩
  refine ⟨V, hV, fun P hP hr hz y => ?_⟩
  exact (finsum_congr fun t : DiscLevels.LevelDisc (D.curve i) (D.curve j) (D.w m) P θ y 0 =>
    e P t.1).trans (hVJ P hP hr.path (fun y t => e P t ▸ isUnit_absoluteRule_disc hr t) y
      (DFunLike.congr_fun hz y))

/-- **A cycle modulo two of a band pair is a cycle**, near the complex structure. -/
theorem exists_nhds_discs_eq_zero (hk : D.k = 1) (hij : i ≠ j) {G : Fin D.d → ℝ × ℝ → D.Surface}
    (h : IsBandPair (D.pair i j hij) G) (Δ : MultiAnalyticData D) (m : Fin D.k)
    (θ : D.Generator i j) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)), ∀ P ∈ V,
      Δ.IsRegularPath 3 i j hij P →
        (D.pair i j hij).hatDifferential P (Finsupp.single θ 1) = 0 →
          ∀ y, (absoluteRule D.Surface D.d).discs m P θ y = 0 := by
  obtain ⟨R, hR⟩ := h.exists_pairRealisation
  exact exists_nhds_discs_eq_zero_of_table hk hij (T := R.table) (e := id) injective_id R.quarter_eq
    (fun c hc => absurd ⟨c, rfl⟩ hc) (isBandChoice_generator R) (l := id) h.isLensFamily h.lower
    h.upper (fun c => (hR c).2) Δ m θ

end RefinedNotions.SignedNaturality
