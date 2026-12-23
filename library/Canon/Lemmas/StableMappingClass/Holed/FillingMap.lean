/-
The filling of a hole as a continuous map.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.StableMappingClass.Holed.Filling
import Canon.Lemmas.StableMappingClass.Holed.Marking

/-!
# The map of a filling

The map of a filling is continuous, its plane is openly embedded, and a circle on the rim of the
disc is null-homotopic in the filled surface.  A homotopy from the identity moves the class of a
path along the track of its end.

## Main definitions and results

* `StableMappingClass.DiscFilling.mapC`: the map.
* `StableMappingClass.DiscFilling.isOpenEmbedding_disc`.
* `StableMappingClass.DiscFilling.nullhomotopic_of_rim`.
* `StableMappingClass.mapClass_eq_trans_track`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'}

namespace DiscFilling

variable (Φ : DiscFilling o o')

/-- The map of a filling as a continuous map. -/
def mapC : C(S, S') := ⟨Φ.map, Φ.contMDiff_map.continuous⟩

/-- The plane of a filling is openly embedded. -/
theorem isOpenEmbedding_disc : IsOpenEmbedding Φ.disc := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap Φ.contMDiff_disc.continuous
    Φ.injective_disc (IsOpenMap.of_nhds_le fun z => ?_)
  have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (show (𝓡 2).IsInteriorPoint z from BoundarylessManifold.isInteriorPoint)
    (Filter.Eventually.of_forall fun y => Φ.contMDiff_disc y) (Φ.bijective_mfderiv_disc z)
  obtain ⟨P, hzP, hP⟩ := hloc
  rw [Filter.le_def]
  intro U hU
  rw [Filter.mem_map] at hU
  have h1 : P '' (Φ.disc ⁻¹' U ∩ P.source) ∈ 𝓝 (P z) := P.toOpenPartialHomeomorph.image_mem_nhds
    hzP (Filter.inter_mem hU (P.open_source.mem_nhds hzP))
  rw [hP hzP]
  refine Filter.mem_of_superset h1 ?_
  rintro _ ⟨w, ⟨hw, hws⟩, rfl⟩
  rw [← hP hws]
  exact hw

/-- A circle on the rim of the disc is nullhomotopic in the filled surface. -/
theorem nullhomotopic_of_rim [T2Space S'] {γ : C(Circle, S')}
    (hγ : range γ ⊆ Φ.disc '' sphere 0 1) : γ.Nullhomotopic := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let D : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, S') :=
    ⟨fun z => Φ.disc z, Φ.contMDiff_disc.continuous.comp continuous_subtype_val⟩
  have hD : IsClosedEmbedding D :=
    D.continuous.isClosedEmbedding fun a b hab => Subtype.ext (Φ.injective_disc hab)
  choose b hb hbz using fun z => hγ (mem_range_self z)
  let δ : Circle → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z =>
    ⟨b z, sphere_subset_closedBall (hb z)⟩
  have hδ : Continuous δ := by
    rw [hD.isInducing.continuous_iff, show D ∘ δ = γ from funext hbz]
    exact γ.continuous
  obtain ⟨c, hc⟩ := (id_nullhomotopic (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).comp_left
    (⟨δ, hδ⟩ : C(Circle, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) |>.comp_right D
  refine ⟨c, ?_⟩
  rwa [show γ = D.comp ((ContinuousMap.id _).comp ⟨δ, hδ⟩) from
    ContinuousMap.ext fun z => (hbz z).symm]

/-- An extension fixes the closed disc. -/
theorem extend_disc [CompactSpace S] [T2Space S'] (k : nearFixing o)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 1) :
    (Φ.extend k : S' ≃ₜ S') (Φ.disc z) = Φ.disc z := by
  rcases hz.lt_or_eq with h | h
  · refine Φ.extend_of_notMem k ?_
    rw [Φ.range_map, notMem_compl_iff]
    exact ⟨z, mem_ball_zero_iff.2 h, rfl⟩
  · obtain ⟨b, hb, hbz⟩ : Φ.disc z ∈ Φ.map '' (𝓡∂ 2).boundary S :=
      Φ.image_boundary ▸ Or.inr (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h))
    rw [← hbz, Φ.extend_map]
    exact congrArg Φ.map (k.2.1.1.2 b hb)

end DiscFilling

/-- The induced map of fundamental groups on a loop class. -/
theorem map_fromPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X}
    (P : Path.Homotopic.Quotient x x) :
    FundamentalGroup.map f x (fromPath P) = fromPath (mapClass f rfl rfl P) := by
  induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
  rfl

/-- A homotopy from the identity which fixes the source of a path moves it along the track of its
target. -/
theorem mapClass_eq_trans_track {X : Type*} [TopologicalSpace X] {g : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy g) {x y : X} (hH : ∀ t, H (t, x) = x) (p : Path y y)
    (hp : ∀ t, p t = H (t, y)) (hx : g x = x) (hy : g y = y) (P : Path.Homotopic.Quotient x y) :
    mapClass g hx hy P = P.trans (Path.Homotopic.Quotient.mk p) := by
  induction P using Path.Homotopic.Quotient.ind with | mk c => ?_
  have h : (c.trans p).Homotopic
      ((Path.refl x).trans ((c.map g.continuous).cast hx.symm hy.symm)) :=
    Path.Homotopic.of_forall_eq (fun t => by
      simp only [Path.trans_apply]
      split_ifs
      · rfl
      · exact hp _) (fun t => by
      simp only [Path.trans_apply]
      split_ifs
      · exact (hH _).symm
      · rfl) (Path.Homotopic.map_trans_evalAt H c)
  have h' := Path.Homotopic.Quotient.eq.2 h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at h'
  exact h'.symm

end StableMappingClass
