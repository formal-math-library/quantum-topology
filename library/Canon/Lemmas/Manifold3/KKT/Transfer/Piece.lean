/-
Pieces of configurations in the coordinates about their places.
-/
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Canon.Lemmas.Jacobi.PointClusters.Integrable
import Canon.Lemmas.Manifold3.KKT.Universality.RegionMap

/-!
# Pieces of configurations

The piece of a configuration `z` of radius `ε` consists of the configurations whose points lie in
the balls of radius `ε` in the coordinates about the places of `z`: a product of balls of space.
The coordinate frames of the factors have constant signs on a piece, and almost all of its points
are configurations of distinct points away from infinity.

## Main definitions

* `Manifold3.KKT.pieceMap`, `Manifold3.KKT.pieceBox`: the coordinates of a piece;
* `Manifold3.KKT.pieceFrame`, `Manifold3.KKT.pieceSign`: its frames and their sign.

## Main results

* `Manifold3.KKT.frameSign_placeFrame`: the sign is constant;
* `Manifold3.KKT.ae_injective_position`: collisions are null.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module MeasureTheory Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {z : Fin m → M}

/-- The configuration with coordinates `w` about the places of `z`. -/
def pieceMap (e : E3 → M) (z : Fin m → M) (w : Fin m → E3) : Fin m → M :=
  fun v => placeMap e (z v) (w v)

/-- The coordinates of a piece: a product of open balls. -/
def pieceBox (e : E3 → M) (z : Fin m → M) (ε : ℝ) : Set (Fin m → E3) :=
  Set.univ.pi fun v => Metric.ball (placeCentre e (z v)) ε

/-- The frames of the factors given by the coordinates about the places. -/
def pieceFrame (e : E3 → M) (z : Fin m → M) (w : Fin m → E3) (a : Fin m × Fin 3) : E3 :=
  mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z a.1)) (w a.1) (EuclideanSpace.single a.2 1)

open Classical in
/-- The sign of the coordinates about a point: the parametrisation of the end reverses the
orientation. -/
def placeSign (o : Manifold.Orientation (𝓡 3) M) (e : E3 → M) (x : M) : ℝ :=
  if x = e 0 then -1 else ConfigurationPartition.coordinateSign o x x

/-- The sign of the coordinates of a piece. -/
def pieceSign (o : Manifold.Orientation (𝓡 3) M) (e : E3 → M) (z : Fin m → M) : ℝ :=
  ∏ v, placeSign o e (z v)

omit [IsManifold (𝓡 3) ∞ M] in
theorem mem_pieceBox {w : Fin m → E3} :
    w ∈ pieceBox e z ε ↔ ∀ v, w v ∈ Metric.ball (placeCentre e (z v)) ε := by
  simp [pieceBox]

omit [IsManifold (𝓡 3) ∞ M] in
theorem isOpen_pieceBox (e : E3 → M) (z : Fin m → M) (ε : ℝ) : IsOpen (pieceBox e z ε) :=
  isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball

omit [IsManifold (𝓡 3) ∞ M] in
theorem mem_closedBall_of_mem_pieceBox {w : Fin m → E3} (hw : w ∈ pieceBox e z ε) (v : Fin m) :
    w v ∈ Metric.closedBall (placeCentre e (z v)) ε :=
  Metric.ball_subset_closedBall (mem_pieceBox.1 hw v)

section

variable (he : IsEndParametrisation o e) (hr : r ≤ 1) (hε : IsRadius e r z ε)
include he hr hε

/-- The coordinates are smooth on the closed balls. -/
theorem contMDiffAt_placeMap_ball (v : Fin m) {u : E3}
    (hu : u ∈ Metric.closedBall (placeCentre e (z v)) ε) :
    ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e (z v)) u :=
  contMDiffAt_placeMap he hr hε (a := some v) hu

theorem continuousAt_pieceMap {w : Fin m → E3} (hw : w ∈ pieceBox e z ε) (v : Fin m) :
    ContinuousAt (fun w : Fin m → E3 => pieceMap e z w v) w :=
  (contMDiffAt_placeMap_ball he hr hε v (mem_closedBall_of_mem_pieceBox hw v)).continuousAt.comp
    (f := fun w : Fin m → E3 => w v) (continuous_apply v).continuousAt

theorem injOn_pieceMap : InjOn (pieceMap e z) (pieceBox e z ε) := fun _ hw _ hw' h =>
  funext fun v => placeMap_injective he hr hε (a := some v)
    (mem_closedBall_of_mem_pieceBox hw v) (mem_closedBall_of_mem_pieceBox hw' v) (congrFun h v)

/-- The sign of the frame of the coordinates is constant on a ball. -/
theorem frameSign_placeFrame (v : Fin m) {u : E3}
    (hu : u ∈ Metric.closedBall (placeCentre e (z v)) ε) :
    frameSign (o.toFun (placeMap e (z v) u))
        (fun i => (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) u
          (ConfigurationPartition.slotBasis i) : TangentSpace (𝓡 3) (placeMap e (z v) u))) =
      placeSign o e (z v) := by
  by_cases hv : z v = e 0
  · have hu1 : u ∈ Metric.ball (0 : E3) 1 :=
      (norm_lt_of_mem_ball hr hε (a := some v) hv hu).2
    rw [placeSign, if_pos hv, hv, placeMap_infinity]
    obtain ⟨A, hA, hAo⟩ := he.2.2 u hu1
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) u) := inferInstanceAs (FiniteDimensional ℝ E3)
    let b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) u) :=
      ConfigurationPartition.slotBasis
    have hpos : frameSign ((Manifold.Orientation.euclidean 3).toFun u) b = 1 :=
      frameSign_basis_of_eq (Basis.orientation_reindex _ _)
    have h1 : frameSign ((-o).toFun (e u)) (fun i => mfderiv 𝓘(ℝ, E3) (𝓡 3) e u (b i)) = 1 :=
      (frameSign_mfderiv_of_preservesAt ⟨A, hA, hAo⟩ rfl b).trans hpos
    have hAb : (fun i => (mfderiv 𝓘(ℝ, E3) (𝓡 3) e u (b i) : TangentSpace (𝓡 3) (e u))) =
        ⇑(b.map A) := funext fun i => ((Basis.map_apply b A i).trans (hA _)).symm
    rw [hAb] at h1
    change frameSign (o.toFun (e u)) (fun i => mfderiv 𝓘(ℝ, E3) (𝓡 3) e u (b i)) = -1
    rw [hAb, ← h1]
    exact (neg_eq_iff_eq_neg.1 (frameSign_neg_basis (o.toFun (e u)) (b.map A)).symm)
  · have hsub : ∀ x ∈ Metric.closedBall (placeCentre e (z v)) ε,
        x ∈ (extChartAt (𝓡 3) (z v)).target := hε.mem_target (some v) hv
    have key : ∀ x ∈ Metric.closedBall (placeCentre e (z v)) ε,
        frameSign (o.toFun (placeMap e (z v) x))
            (fun i => (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) x
              (ConfigurationPartition.slotBasis i) :
                TangentSpace (𝓡 3) (placeMap e (z v) x))) =
          ConfigurationPartition.coordinateSign o (z v) ((extChartAt (𝓡 3) (z v)).symm x) := by
      intro x hx
      rw [placeMap_finite hv, mfderiv_chart_symm (z v) (hsub x hx),
        ConfigurationPartition.coordinateSign]
      congr 1
      funext i
      rw [ConfigurationPartition.slotBasis_apply]
      rfl
    rw [key u hu, placeSign, if_neg hv]
    have hball := (convex_closedBall (placeCentre e (z v)) ε).isPreconnected
    have : PreconnectedSpace (Metric.closedBall (placeCentre e (z v)) ε) :=
      isPreconnected_iff_preconnectedSpace.1 hball
    have hloc : IsLocallyConstant fun x : Metric.closedBall (placeCentre e (z v)) ε =>
        ConfigurationPartition.coordinateSign o (z v) ((extChartAt (𝓡 3) (z v)).symm x.1) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
        ((continuousAt_extChartAt_symm'' (hsub x.1 x.2)).comp
          continuous_subtype_val.continuousAt).eventually
          (ConfigurationPartition.coordinateSign_eventuallyEq o
            ((extChartAt (𝓡 3) (z v)).map_target (hsub x.1 x.2)))
    have hc : placeCentre e (z v) ∈ Metric.closedBall (placeCentre e (z v)) ε :=
      Metric.mem_closedBall_self hε.pos.le
    refine (hloc.apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨_, hc⟩).trans ?_
    change ConfigurationPartition.coordinateSign o (z v)
      ((extChartAt (𝓡 3) (z v)).symm (placeCentre e (z v))) = _
    rw [placeCentre, if_neg hv, (extChartAt (𝓡 3) (z v)).left_inv (mem_extChartAt_source (z v))]

/-- Almost all points of a piece are configurations of distinct points away from infinity. -/
theorem ae_injective_position :
    ∀ᵐ w : Fin m → E3, w ∈ pieceBox e z ε → ∀ a b : Option (Fin m), a ≠ b →
      placeMap e (place e z a) (a.elim 0 w) ≠ placeMap e (place e z b) (b.elim 0 w) := by
  refine ae_iff.2 (measure_mono_null (t := (⋃ v, (fun w : Fin m → E3 => w v) ⁻¹' {0}) ∪
    ⋃ p : {p : Fin m × Fin m // p.1 ≠ p.2}, {w | w p.1.1 = w p.1.2}) ?_ ?_)
  · intro w hw
    simp only [mem_ofPred_eq, Classical.not_imp, not_forall, not_not] at hw
    obtain ⟨hwB, a, b, hab, heq⟩ := hw
    have hmem : ∀ c : Option (Fin m),
        c.elim 0 w ∈ Metric.closedBall (placeCentre e (place e z c)) ε := by
      rintro (_ | v)
      · simpa [place, placeCentre_infinity] using hε.pos.le
      · exact mem_closedBall_of_mem_pieceBox hwB v
    have hplace : place e z a = place e z b := by
      by_contra h
      exact hε.ne_of_place_ne a b h _ (hmem a) _ (hmem b) heq
    have hb := hmem b
    rw [← hplace] at hb heq
    have h := placeMap_injective he hr hε (hmem a) hb heq
    rcases a with _ | a <;> rcases b with _ | b
    · exact absurd rfl hab
    · exact Or.inl (mem_iUnion.2 ⟨b, h.symm⟩)
    · exact Or.inl (mem_iUnion.2 ⟨a, h⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨(a, b), fun e => hab (congrArg some e)⟩, h⟩)
  · refine measure_union_null
      (measure_iUnion_null fun v => Measure.pi_eval_preimage_null _ (measure_singleton _))
      (measure_iUnion_null fun p => ?_)
    let L : Submodule ℝ (Fin m → E3) := LinearMap.ker
      ((LinearMap.proj p.1.1 : (Fin m → E3) →ₗ[ℝ] E3) - LinearMap.proj p.1.2)
    have hL : {w : Fin m → E3 | w p.1.1 = w p.1.2} = (L : Set (Fin m → E3)) := by
      ext w
      simp [L, sub_eq_zero]
    rw [hL]
    refine Measure.addHaar_submodule _ L fun htop => ?_
    obtain ⟨y, hy⟩ := exists_ne (0 : E3)
    have : Pi.single p.1.1 y ∈ L := htop ▸ Submodule.mem_top
    simp [L, Pi.single_eq_of_ne p.2.symm, hy] at this

/-- Almost all points of a piece are configurations of distinct points. -/
theorem ae_injective_pieceMap :
    ∀ᵐ w : Fin m → E3, w ∈ pieceBox e z ε → Function.Injective (pieceMap e z w) := by
  filter_upwards [ae_injective_position he hr hε] with w hw hwB a b hab
  by_contra hne
  exact hw hwB (some a) (some b) (fun e => hne (Option.some.inj e)) hab

end

end Manifold3.KKT

end
