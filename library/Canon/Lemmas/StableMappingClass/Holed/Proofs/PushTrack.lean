/-
The frame of the last hole of a push.
-/
import Canon.Lemmas.StableMappingClass.Holed.Proofs.Descent

/-!
# The frame of a push

When the filling of a diffeomorphism is the end of an isotopy fixing the boundary, the frame of
the filled hole, read in the filled surface, is the track of the centre carried to the base point.

## Main definitions

* `StableMappingClass.HoledMarking.toCentre`: the arc of the last hole continued to the centre.

## Main results

* `StableMappingClass.HoledMarking.map_frameLoop_last`: the frame of a push.
* `StableMappingClass.HoledMarking.diffeoAction_mem_fillKernel`,
  `StableMappingClass.HoledMarking.pushLoop_diffeoAction`: its loop in the model.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup

noncomputable section

namespace StableMappingClass

open Closing

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {Φ : DiscFilling o o'}

namespace HoledMarking

variable {h q : ℕ} {M : HoledMarking (𝓡∂ 2) S h (q + 1)}
  (hlast : Φ.map '' range (M.circle (Fin.last (q + 1))) = Φ.disc '' sphere 0 1)

include hlast in
/-- The point of the rim under the marked point of the last circle. -/
theorem exists_rim : ∃ z : EuclideanSpace ℝ (Fin 2),
    ‖z‖ = 1 ∧ Φ.disc z = Φ.map (M.circle (Fin.last (q + 1)) 1) := by
  obtain ⟨z, hz, hzy⟩ : Φ.map (M.circle (Fin.last (q + 1)) 1) ∈ Φ.disc '' sphere 0 1 :=
    hlast ▸ mem_image_of_mem _ (mem_range_self _)
  exact ⟨z, mem_sphere_zero_iff_norm.1 hz, hzy⟩

/-- The radius to the centre from the marked point of the last circle. -/
def radius : Path (Φ.mapC (M.circle (Fin.last (q + 1)) 1)) Φ.centre :=
  ((Path.segment (exists_rim hlast).choose (0 : EuclideanSpace ℝ (Fin 2))).map
    Φ.contMDiff_disc.continuous).cast (exists_rim hlast).choose_spec.2.symm rfl

/-- The radius lies in the closed disc. -/
theorem exists_radius_apply_eq (t : I) :
    ∃ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 1 ∧ radius hlast t = Φ.disc z := by
  refine ⟨Path.segment (exists_rim hlast).choose 0 t, mem_closedBall_zero_iff.1
    ((convex_closedBall 0 1).segment_subset
      (mem_closedBall_zero_iff.2 (exists_rim hlast).choose_spec.1.le)
      (mem_closedBall_self zero_le_one) (by rw [← Path.range_segment]; exact mem_range_self t)),
    rfl⟩

/-- The arc of the last hole continued to the centre. -/
def toCentre : Path.Homotopic.Quotient (Φ.mapC (M.circle 0 1)) Φ.centre :=
  (mapClass Φ.mapC rfl rfl (M.arc (Fin.last (q + 1)))).trans
    (Path.Homotopic.Quotient.mk (radius hlast))

variable [CompactSpace S] [T2Space S']

omit [CompactSpace S] [T2Space S'] in
/-- The boundary of the filled surface is fixed by an isotopy fixing the boundary. -/
theorem isotopy_apply_base {F : ℝ → S' ≃ₜ S'}
    (hF : ∀ t, F t ∈ Surface.diffeoGroup o' (∅ : Set S'))
    (hb : Φ.mapC (M.circle 0 1) ∈ (𝓡∂ 2).boundary S') (t : ℝ) :
    F t (Φ.mapC (M.circle 0 1)) = Φ.mapC (M.circle 0 1) :=
  (hF t).1.2 _ hb

/-- **The frame of a push**, read in the filled surface, is the track of the centre carried to the
base point along the arc of the hole. -/
theorem map_frameLoop_last (hb : Φ.mapC (M.circle 0 1) ∈ (𝓡∂ 2).boundary S') (k : nearFixing o)
    {F : ℝ → S' ≃ₜ S'} (hF : ∀ t, F t ∈ Surface.diffeoGroup o' (∅ : Set S'))
    (hFs : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S' => F w.1 w.2)) (hF0 : F 0 = 1)
    (hF1 : F 1 = (Φ.extend k : S' ≃ₜ S')) (p : Path Φ.centre Φ.centre)
    (hp : ∀ t : I, p t = F t Φ.centre) :
    FundamentalGroup.map Φ.mapC (M.circle 0 1)
        (M.frameLoop ⟨k, nearFixing_le k.2⟩ (Fin.last (q + 1))) =
      fromPath (((toCentre hlast).trans (Path.Homotopic.Quotient.mk p)).trans
        (toCentre hlast).symm) := by
  set f : Surface.diffeoGroup o (∅ : Set S) := ⟨k, nearFixing_le k.2⟩
  set l := Fin.last (q + 1)
  set G : C(S', S') := ((Φ.extend k : S' ≃ₜ S') : C(S', S'))
  let H : (ContinuousMap.id S').Homotopy G :=
    ⟨⟨fun w => F w.1 w.2, hFs.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
      fun y => by simp [hF0], fun y => by simp [hF1, G]⟩
  have hx : G (Φ.mapC (M.circle 0 1)) = Φ.mapC (M.circle 0 1) :=
    (Φ.extend k).2.1.2 _ hb
  have hy : G (Φ.mapC (M.circle l 1)) = Φ.mapC (M.circle l 1) :=
    (Φ.extend_map k _).trans (congrArg Φ.map (M.apply_circle f l 1))
  have hc : G Φ.centre = Φ.centre := Φ.extend_centre k
  have hmove : mapClass G hx hc (toCentre hlast) =
      (toCentre hlast).trans (Path.Homotopic.Quotient.mk p) :=
    mapClass_eq_trans_track H (fun t => isotopy_apply_base hF hb t) p hp hx hc _
  have hrad : mapClass G hy hc (Path.Homotopic.Quotient.mk (radius hlast)) =
      Path.Homotopic.Quotient.mk (radius hlast) := by
    refine mapClass_eq_self G (radius hlast) (fun t => ?_) hy hc
    obtain ⟨z, hz, hzt⟩ := exists_radius_apply_eq hlast t
    rw [hzt]
    exact Φ.extend_disc k hz
  have harc : mapClass G hx hy (mapClass Φ.mapC rfl rfl (M.arc l)) =
      mapClass Φ.mapC rfl rfl (M.movedArc f l) := by
    show _ = mapClass Φ.mapC rfl rfl
      (mapClass ((f : S ≃ₜ S) : C(S, S)) (M.apply_circle f 0 1) (M.apply_circle f l 1) (M.arc l))
    generalize M.arc l = P
    induction P using Path.Homotopic.Quotient.ind with | mk c => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Φ.extend_map k (c t)))
  refine (map_fromPath Φ.mapC _).trans (congrArg fromPath ?_)
  rw [← hmove, toCentre, mapClass_trans G hx hy hc, hrad, harc,
    Path.Homotopic.Quotient.symm_trans_eq]
  refine (mapClass_trans Φ.mapC rfl rfl rfl _ _).trans ?_
  refine (congrArg _ (mapClass_symm Φ.mapC rfl rfl _)).trans ?_
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm_trans]

variable (hS : Surface.IsOfType S h (q + 2) 0)
  (hS' : Surface.IsOfType S' h (q + 1) 0)
  (hbd : (𝓡∂ 2).boundary S' =
    Φ.map '' ((𝓡∂ 2).boundary S \ range (M.circle (Fin.last (q + 1)))))

include hlast hS hS' hbd

/-- A diffeomorphism whose filling is trivial lies in the kernel of filling in the model. -/
theorem diffeoAction_mem_fillKernel [T2Space S] (k : nearFixing o)
    (hk : Φ.extend k ∈ Surface.smoothIsotopicToOne o' (∅ : Set S')) :
    M.diffeoAction ⟨k, nearFixing_le k.2⟩ ∈ fillKernel h q := by
  rw [MonoidHom.mem_ker, ← diffeoAction_extend hlast hS hS' hbd]
  exact (fillMarking hlast hS hS' hbd).smoothIsotopicToOne_le_ker hk

/-- The loop of a push in the model is the track of the centre. -/
theorem pushLoop_diffeoAction (k : nearFixing o)
    (hk : M.diffeoAction ⟨k, nearFixing_le k.2⟩ ∈ fillKernel h q)
    {F : ℝ → S' ≃ₜ S'} (hF : ∀ t, F t ∈ Surface.diffeoGroup o' (∅ : Set S'))
    (hFs : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S' => F w.1 w.2)) (hF0 : F 0 = 1)
    (hF1 : F 1 = (Φ.extend k : S' ≃ₜ S')) (p : Path Φ.centre Φ.centre)
    (hp : ∀ t : I, p t = F t Φ.centre) :
    pushLoop h q ⟨_, hk⟩ = (fillMarking hlast hS hS' hbd).marking
      (fromPath (((toCentre hlast).trans (Path.Homotopic.Quotient.mk p)).trans
        (toCentre hlast).symm)) := by
  have hb : Φ.mapC (M.circle 0 1) ∈ (𝓡∂ 2).boundary S' :=
    (fillMarking hlast hS hS' hbd).circle_mem 0 1
  rw [pushLoop_apply, M.diffeoAction_left, ← fillMarking_map hlast hS hS' hbd]
  exact congrArg _ (map_frameLoop_last hlast hb k hF hFs hF0 hF1 p hp)

end HoledMarking

end StableMappingClass
