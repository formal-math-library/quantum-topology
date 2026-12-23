/-
Homeomorphisms of a capped surface which fix the disc, smoothed into diffeomorphisms of the
bordered surface.
-/
import Canon.Bridge.Proofs.Manifold.OrientationNearPoint
import Canon.Bridge.Proofs.Surface.BorderedFamily
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryTwist
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.CentredStraightening
import Canon.Lemmas.Surface.PointPush.Exists

/-!
# Smoothing on a capped surface

A homeomorphism of a closed surface which is the identity on a capping disc has, up to a
conjugation, the action of a diffeomorphism of the bordered surface which is the identity near
the boundary.

Route: it is isotopic to a diffeomorphism; point pushing makes the isotopy fix the centre;
straightening at the centre gives the identity near the disc, and on the punctured surface the
isotopic maps act on the fundamental group by conjugate maps.

## Main results

* `StableMappingClass.exists_diffeoGroup_isotopicThrough_fixing`.
* `StableMappingClass.exists_nearFixing_mapOfEq_eq_conj`.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup

noncomputable section

namespace StableMappingClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- A homeomorphism which is the identity near a point of a closed connected oriented surface is
isotopic to a diffeomorphism through homeomorphisms fixing the point. -/
theorem exists_diffeoGroup_isotopicThrough_fixing (o : Manifold.Orientation (𝓡 2) X) {H : X ≃ₜ X}
    {p : X} (hH : (H : X → X) =ᶠ[𝓝 p] id) :
    ∃ k ∈ Surface.diffeoGroup o (∅ : Set X), k p = p ∧
      Homeomorph.IsotopicThrough (Homeomorph.fixing ({p} : Set X)) k H := by
  have hHp : H p = p := hH.self_of_nhds
  obtain ⟨d, hd, hHd⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough o
    (Surface.mem_homeoGroup_empty
      (Manifold.Orientation.homeomorphPreserves_of_eventuallyEq_id hH) :
        H ∈ Surface.homeoGroup o (∅ : Set X))
  obtain ⟨G, hG0, hG1, hG⟩ := Homeomorph.isotopicThrough_iff.1 hHd
  choose K _ hK using hG
  have hKc : Continuous fun q : I × X => K q.1 q.2 := by simpa only [hK] using G.continuous
  have hK0 : K 0 = H := Homeomorph.ext fun y => (hK 0 y).trans (hG0 y)
  have hK1 : K 1 = d := Homeomorph.ext fun y => (hK 1 y).trans (hG1 y)
  -- carry the point back along its track
  let l : Path p (d p) :=
    { toFun := fun t => K t p
      continuous_toFun := hKc.comp (continuous_id.prodMk continuous_const)
      source' := by rw [hK0, hHp]
      target' := by rw [hK1] }
  obtain ⟨F, r, hF, hFs, hF0, hr, hrl⟩ :=
    Surface.exists_isotopy_tracking o l.symm fun _ => BoundarylessManifold.isInteriorPoint
  have hkp : F 1 (d p) = p := ((hr 1).symm.trans r.target :)
  refine ⟨F 1 * d, mul_mem (hF 1) hd, hkp, ?_⟩
  let A : I → X ≃ₜ X := fun t =>
    F (projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)) *
      (K (projIcc 0 1 zero_le_one (2 * (t : ℝ))) * H⁻¹)
  have hAc : Continuous fun q : I × X => A q.1 q.2 := by
    have h1 : Continuous fun q : I × X =>
        K (projIcc 0 1 zero_le_one (2 * (q.1 : ℝ))) (H.symm q.2) :=
      hKc.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp
        ((continuous_subtype_val.comp continuous_fst).const_mul 2)).prodMk
          (H.symm.continuous.comp continuous_snd))
    exact hFs.continuous.comp
        ((continuous_subtype_val.comp ((continuous_projIcc (h := zero_le_one' ℝ)).comp
      (((continuous_subtype_val.comp continuous_fst).const_mul 2).sub continuous_const))).prodMk h1)
  have hA0 : A 0 = 1 := by
    simp only [A, Set.Icc.coe_zero, mul_zero, zero_sub,
      projIcc_of_le_left zero_le_one (show (-1 : ℝ) ≤ 0 by norm_num),
      projIcc_of_le_left zero_le_one (le_refl (0 : ℝ))]
    show F 0 * (K 0 * H⁻¹) = 1
    rw [hF0, hK0, one_mul, mul_inv_cancel]
  have hA1 : A 1 = F 1 * d * H⁻¹ := by
    simp only [A, Set.Icc.coe_one, mul_one,
      projIcc_of_right_le zero_le_one (show (1 : ℝ) ≤ 2 by norm_num),
      projIcc_of_right_le zero_le_one (show (1 : ℝ) ≤ 2 - 1 by norm_num)]
    show F 1 * (K 1 * H⁻¹) = F 1 * d * H⁻¹
    rw [hK1, mul_assoc]
  have htrack : ∀ t, (l.trans r) t = A t p := fun t => by
    have hHp' : H.symm p = p := (Homeomorph.symm_apply_eq H).2 hHp.symm
    rw [Path.trans_apply]
    split_ifs with h
    · show K _ p = F (projIcc (0 : ℝ) 1 zero_le_one _) (K _ (H.symm p))
      rw [hHp', projIcc_of_le_left zero_le_one (by linarith : 2 * (t : ℝ) - 1 ≤ 0),
        projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩, hF0]
      rfl
    · show r _ = F (projIcc (0 : ℝ) 1 zero_le_one _) (K _ (H.symm p))
      rw [hHp', projIcc_of_right_le zero_le_one (by linarith : (1 : ℝ) ≤ 2 * (t : ℝ)),
        projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩, hr]
      show F _ (d p) = F _ (K 1 p)
      rw [hK1]
  have hnull : (l.trans r).Homotopic (Path.refl p) :=
    ((Path.Homotopic.refl l).hcomp hrl).trans ⟨(Path.Homotopy.reflTransSymm l).symm⟩
  have h := Surface.isotopicThrough_fixing_of_homotopic_tracks (o := o) (G := ⊤) le_top
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) BoundarylessManifold.isInteriorPoint
    hAc (fun _ => Subgroup.mem_top _) hA0 (F' := fun _ => 1) continuous_snd
    (fun _ => Subgroup.one_mem _) rfl (p := l.trans r) htrack (p' := Path.refl p) (fun _ => rfl)
    hnull
  rw [top_inf_eq, hA1] at h
  simpa using h.mul (Homeomorph.IsotopicThrough.refl
    (show H ∈ Homeomorph.fixing ({p} : Set X) from fun y hy => (mem_singleton_iff.1 hy) ▸ hHp))

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡 2) X}

/-- A homeomorphism of the bordered surface whose extension fixes the capping disc acts at a point
of the boundary, up to conjugation, as a diffeomorphism which is the identity near the boundary. -/
theorem exists_nearFixing_mapOfEq_eq_conj (κ : QuantumRep.Capping S X 1)
    (hκ : o.Preserves o' κ.map) (H : X ≃ₜ X) (hHd : ∀ z, ‖z‖ ≤ 1 → H (κ.disc 0 z) = κ.disc 0 z)
    (h : S ≃ₜ S) (hh : ∀ x, κ.map (h x) = H (κ.map x)) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (hx : h x₀ = x₀) :
    ∃ (f : nearFixing o) (δ : FundamentalGroup S x₀), ∀ a,
      boundaryAction (o := o) hx₀ (QuotientGroup.mk ⟨f, nearFixing_le f.2⟩) a =
        δ * mapOfEq (h : C(S, S)) hx a * δ⁻¹ := by
  set D := κ.disc 0 with hD
  have hemb : IsOpenEmbedding D :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (κ.contMDiff_disc 0).continuous
      (κ.injective_disc 0) (Manifold.isOpenMap_of_bijective_mfderiv
        ((κ.contMDiff_disc 0).of_le (by simp)) (κ.bijective_mfderiv_disc 0))
  have hnear : (H : X → X) =ᶠ[𝓝 (D 0)] id := by
    filter_upwards [(hemb.isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self one_pos, rfl⟩] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hHd z (mem_ball_zero_iff.1 hz).le
  obtain ⟨k, hk, hkp, hkH⟩ := exists_diffeoGroup_isotopicThrough_fixing o' hnear
  obtain ⟨F, hF, U, hU, hdU, hFU, hFk⟩ :=
    exists_diffeoGroup_eqOn_disc_isotopicThrough_fixing o' (κ.contMDiff_disc 0)
      (κ.injective_disc 0) (κ.bijective_mfderiv_disc 0) hk hkp
  have hV : ∀ i z, ‖z‖ ≤ 1 → κ.disc i z ∈ U := fun i z hz =>
    hdU ⟨z, by simpa using hz, by rw [Subsingleton.elim i 0]⟩
  obtain ⟨f, hf⟩ := κ.exists_diffeoGroup_map_eq hκ ⟨F, hF⟩ hU hV fun _ hy => hFU hy
  have hfnear : (f : S ≃ₜ S) ∈ nearFixing o := by
    refine ⟨f.2, fun b hb => ?_⟩
    obtain ⟨z, hz, hzb⟩ : κ.map b ∈ κ.disc 0 '' sphere 0 1 :=
      image_boundary_eq κ ▸ mem_image_of_mem _ hb
    filter_upwards [(hU.preimage κ.contMDiff_map.continuous).mem_nhds (x := b)
      (hzb ▸ hV 0 z (mem_sphere_zero_iff_norm.1 hz).le : κ.map b ∈ U)] with x hx
    exact κ.injective_map ((hf x).trans (hFU hx))
  refine ⟨⟨f, hfnear⟩, ?_⟩
  -- on the punctured surface
  obtain ⟨M, hM0, hM1, hM⟩ := Homeomorph.isotopicThrough_iff.1 (hFk.trans hkH)
  choose L hL hLM using hM
  have hFp : F (D 0) = D 0 := hFU (hdU ⟨0, by simp, rfl⟩)
  have hHp : H (D 0) = D 0 := hHd 0 (by simp)
  have hne : ∀ t, ∀ y : ({D 0}ᶜ : Set X), M (t, (y : X)) ∈ ({D 0}ᶜ : Set X) :=
    fun t y e => y.2 <| by
      rw [← hLM t] at e
      exact (L t).injective ((e : L t y = D 0).trans ((hL t) (D 0) rfl).symm)
  let N : ContinuousMap.Homotopy
      (puncturedHomeo F hFp : C(({D 0}ᶜ : Set X), ({D 0}ᶜ : Set X)))
      (puncturedHomeo H hHp : C(({D 0}ᶜ : Set X), ({D 0}ᶜ : Set X))) :=
    ⟨⟨fun z => ⟨M (z.1, (z.2 : X)), hne z.1 z.2⟩, (M.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
      fun y => Subtype.ext (hM0 y), fun y => Subtype.ext (hM1 y)⟩
  have hfx : (f : S ≃ₜ S) x₀ = x₀ := f.2.1.2 _ hx₀
  have hFy : puncturedHomeo F hFp (toPunctured κ x₀) = toPunctured κ x₀ :=
    Subtype.ext ((hf x₀).symm.trans (congrArg κ.map hfx))
  have hHy : puncturedHomeo H hHp (toPunctured κ x₀) = toPunctured κ x₀ :=
    Subtype.ext ((hh x₀).symm.trans (congrArg κ.map hx))
  obtain ⟨δ', hδ'⟩ := Surface.MapOfEq.exists_mapOfEq_eq_conj N hFy hHy
  obtain ⟨δ, hδ⟩ := (bijective_map_toPunctured κ x₀).2 δ'
  refine ⟨δ, fun a => (bijective_map_toPunctured κ x₀).1 ?_⟩
  rw [boundaryAction_mk_apply, map_mul, map_mul, map_inv, hδ,
    map_toPunctured_mapOfEq κ h H hh hHp hx a,
    map_toPunctured_mapOfEq κ (f : S ≃ₜ S) F hf hFp hfx a]
  exact hδ' _

end StableMappingClass
