/-
The maps of a surface with one boundary circle that act trivially on the capped surface.
-/
import Canon.Bridge.Proofs.Surface.CappedExtension
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Canon.Lemmas.FundamentalGroup.PunctureLoops
import Canon.Lemmas.FurtherTheorems.FundamentalGroup.ConstantPath
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BasedCapping
import Canon.Lemmas.Surface.MapOfEqConj
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.PointPush.ContinuousPush

/-!
# The kernel of capping on the fundamental group

Let a compact surface with one boundary circle be capped by a disc in a closed surface of genus at
least two, and let a homeomorphism fixing the boundary induce the identity on the fundamental
group of the closed surface.  Extended by the identity it is isotopic to the identity by the
theorem of Dehn, Nielsen and Baer.  The track of the centre of the disc is central, so it is
trivial, and the isotopy may be taken to fix the centre.  So the homeomorphism acts on the
fundamental group of the surface by a conjugation.

## Main results

* `StableMappingClass.Closing.surjective_map_capping`: capping is onto on fundamental groups.
* `StableMappingClass.Closing.map_capping_fromPath`: the loops in the boundary die.
* `StableMappingClass.Closing.exists_mapOfEq_eq_conj_of_map_capping`: the kernel.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient (mk)

noncomputable section

namespace StableMappingClass.Closing

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  (κ : QuantumRep.Capping S X 1)

/-- The surface in the capped surface, as a continuous map. -/
abbrev cappingMap : C(S, X) := ⟨κ.map, κ.contMDiff_map.continuous⟩

/-- Capping is onto on fundamental groups. -/
theorem surjective_map_capping [IsManifold (𝓡 2) ∞ X] [CompactSpace S] [T2Space X] (x : S) :
    Surjective (FundamentalGroup.map (cappingMap κ) x) := by
  let U : Set X := {κ.disc 0 0}ᶜ
  let i : C(↥U, ↥(univ : Set X)) := ContinuousMap.inclusion (subset_univ U)
  let v : C(↥(univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : Surjective (FundamentalGroup.map i (toPunctured κ x)) :=
    FundamentalGroup.surjective_map_inclusion_compl_finite (subset_univ U) isOpen_univ
      (by simp [U]) _
  have hv : Surjective (FundamentalGroup.map v (i (toPunctured κ x))) :=
    (FundamentalGroup.map_homeomorph_bijective (Homeomorph.Set.univ X) _).surjective
  intro b
  obtain ⟨c, rfl⟩ := hv b
  obtain ⟨d, rfl⟩ := hi c
  obtain ⟨a, rfl⟩ := (bijective_map_toPunctured κ x).surjective d
  refine ⟨a, ?_⟩
  rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
  rfl

/-- The loops in the boundary die in the capped surface. -/
theorem map_capping_fromPath [IsManifold (𝓡 2) ∞ X] [CompactSpace S] [T2Space X] {x : S}
    {γ : Path x x} (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S) :
    FundamentalGroup.map (cappingMap κ) x (FundamentalGroup.fromPath (mk γ)) = 1 := by
  have hemb : IsOpenEmbedding (κ.disc 0) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (κ.contMDiff_disc 0).continuous
      (κ.injective_disc 0) (Manifold.isOpenMap_of_bijective_mfderiv
        ((κ.contMDiff_disc 0).of_le (by simp)) (κ.bijective_mfderiv_disc 0))
  have : ContractibleSpace (range (κ.disc 0)) :=
    hemb.isEmbedding.toHomeomorph.symm.contractibleSpace
  have := SimplyConnectedSpace.ofContractible (range (κ.disc 0))
  have hr : ∀ t, κ.map (γ t) ∈ range (κ.disc 0) := fun t => by
    have h : κ.map (γ t) ∈ κ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ (hγ t)
    rw [image_boundary_eq] at h
    exact image_subset_range _ _ h
  have hx : κ.map x ∈ range (κ.disc 0) := by simpa using hr 0
  let p : Path (⟨κ.map x, hx⟩ : range (κ.disc 0)) ⟨κ.map x, hx⟩ :=
    { toFun := fun t => ⟨κ.map (γ t), hr t⟩
      continuous_toFun := ((cappingMap κ).continuous.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg κ.map γ.source)
      target' := Subtype.ext (congrArg κ.map γ.target) }
  refine Path.Homotopic.Quotient.eq.2 ?_
  exact (SimplyConnectedSpace.paths_homotopic p (Path.refl _)).map
    ⟨Subtype.val, continuous_subtype_val⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- A homeomorphism which fixes a path pointwise and acts trivially at its end acts trivially at
its source. -/
theorem mapOfEq_eq_self_of_fixed_path {F : C(X, X)} {x y : X} {δ : Path x y}
    (hδ : ∀ t, F (δ t) = δ t) (hx : F x = x) (hy : F y = y)
    (h : ∀ b, FundamentalGroup.mapOfEq F hy b = b) (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq F hx a = a := by
  obtain ⟨q, rfl⟩ := FundamentalGroup.exists_fromPath_mk a
  set Fq : Path x x := (q.map F.continuous).cast hx.symm hx.symm
  have e : ((δ.symm.trans (q.trans δ)).map F.continuous).cast hy.symm hy.symm =
      δ.symm.trans (Fq.trans δ) := by
    refine Path.ext (funext fun t => ?_)
    simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> simp [Fq, hδ]
  have h' := h (FundamentalGroup.fromPath (mk (δ.symm.trans (q.trans δ))))
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast] at h'
  have h'' : mk (δ.symm.trans (Fq.trans δ)) = mk (δ.symm.trans (q.trans δ)) := by
    rw [← e]; exact h'
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  have h3 := congrArg (fun z => (mk δ).trans (z.trans (mk δ).symm)) h''
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc] at h3
  have h4 : mk Fq = mk q := by
    simpa [Path.Homotopic.Quotient.trans_symm_trans, Path.Homotopic.Quotient.symm_trans_trans,
      Path.Homotopic.Quotient.trans_assoc] using h3
  exact h4

variable {g : ℕ} [IsManifold (𝓡 2) ∞ X] [CompactSpace S] [T2Space X]

/-- **The kernel of capping.**  A homeomorphism fixing the boundary which acts trivially on the
fundamental group of the capped surface acts on that of the surface by a conjugation. -/
theorem exists_mapOfEq_eq_conj_of_map_capping (o : Manifold.Orientation (𝓡 2) X) (hg : 2 ≤ g)
    [PathConnectedSpace X] (hX : Surface.IsOfType X g 0 0)
    (f : Homeomorph.fixing ((𝓡∂ 2).boundary S)) {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (h : ∀ a, FundamentalGroup.map (cappingMap κ) x₀ (FundamentalGroup.mapOfEq
      ((f : S ≃ₜ S) : C(S, S)) (f.2 x₀ hx₀) a) = FundamentalGroup.map (cappingMap κ) x₀ a) :
    ∃ d : FundamentalGroup S x₀, ∀ a,
      FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2 x₀ hx₀) a = d * a * d⁻¹ := by
  set F := κ.extendHom f
  have hFκ : ∀ s, F (κ.map s) = κ.map ((f : S ≃ₜ S) s) := κ.extendMap_map _
  have hFd : ∀ z, ‖z‖ ≤ 1 → F (κ.disc 0 z) = κ.disc 0 z := fun z hz =>
    κ.extendMap_disc (fun b hb => f.2 b hb) 0 hz
  have hy : F (κ.map x₀) = κ.map x₀ := (hFκ x₀).trans (congrArg κ.map (f.2 x₀ hx₀))
  -- trivial on the closed surface at the image of the base point
  have hFy : ∀ b, FundamentalGroup.mapOfEq (F : C(X, X)) hy b = b := fun b => by
    obtain ⟨a, rfl⟩ := surjective_map_capping κ x₀ b
    refine Eq.trans ?_ (h a)
    obtain ⟨q, rfl⟩ := FundamentalGroup.exists_fromPath_mk a
    rw [← FundamentalGroup.mapOfEq_rfl_apply, ← FundamentalGroup.mapOfEq_rfl_apply]
    simp only [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hFκ (q t)))
  -- and at the centre
  set x := κ.disc 0 0
  have hx : F x = x := hFd 0 (by simp)
  obtain ⟨w, hw, hwy⟩ : ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      κ.disc 0 w = κ.map x₀ := by
    have h' : κ.map x₀ ∈ κ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hx₀
    rwa [image_boundary_eq] at h'
  let δ : Path x (κ.map x₀) :=
    { toFun := fun t => κ.disc 0 ((t : ℝ) • w)
      continuous_toFun :=
        (κ.contMDiff_disc 0).continuous.comp (continuous_subtype_val.smul continuous_const)
      source' := by simp [x]
      target' := by simp [hwy] }
  have hδ : ∀ t, F (δ t) = δ t := fun t => hFd _ (by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one, Real.norm_of_nonneg t.2.1]
    exact t.2.2)
  have hFx := mapOfEq_eq_self_of_fixed_path (F := (F : C(X, X))) hδ hx hy hFy
  -- isotopic to the identity, with a central track, so fixing the centre
  have hiso : Homeomorph.IsotopicThrough ⊤ F 1 :=
    hX.isotopicThrough_one_of_conj (by omega) F ((Path.refl _).cast hy rfl) 1 fun b => by
      rw [map_one, MulAut.one_apply]
      exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl_map
        (F : C(X, X)) hy b).trans (hFy b)
  obtain ⟨T, hT, hTG, hT0, hT1, q, hq⟩ :=
    Surface.exists_track_of_isotopicThrough_one hiso hx
  have hqc : FundamentalGroup.fromPath (mk q) ∈ Subgroup.center (FundamentalGroup X x) := by
    let H : (ContinuousMap.id X).Homotopy (F : C(X, X)) :=
      { toFun := fun p => T p.1 p.2
        continuous_toFun := hT
        map_zero_left := fun z => by rw [hT0]; rfl
        map_one_left := fun z => by rw [hT1]; rfl }
    rw [Subgroup.mem_center_iff]
    intro b
    obtain ⟨c, rfl⟩ := FundamentalGroup.exists_fromPath_mk b
    have hc := hFx (FundamentalGroup.fromPath (mk c))
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast] at hc
    have h1 := Path.Homotopic.Quotient.eq.2 (Surface.PointPush.homotopic_trans_track H (q := q) hq c
      (gc := (c.map F.continuous).cast hx.symm hx.symm) fun _ => rfl)
    simp only [Path.Homotopic.Quotient.mk_trans] at h1
    rw [show mk ((c.map F.continuous).cast hx.symm hx.symm) = mk c from hc] at h1
    simp only [FundamentalGroup.mul_def]
    exact h1.symm
  rw [hX.center_fundamentalGroup_eq_bot (by omega) x, Subgroup.mem_bot] at hqc
  have hint : ∀ k ∈ (⊤ : Subgroup (X ≃ₜ X)), ∀ z, (𝓡 2).IsInteriorPoint z →
      (𝓡 2).IsInteriorPoint (k z) := fun _ _ _ _ => BoundarylessManifold.isInteriorPoint
  have hfix := Surface.isotopicThrough_fixing_of_homotopic_tracks (o := o) le_top hint
    BoundarylessManifold.isInteriorPoint hT hTG hT0 (F' := fun _ => 1) continuous_snd
    (fun _ => one_mem _) rfl hq (p' := Path.refl x) (fun _ => rfl)
    (Path.Homotopic.Quotient.eq.1 hqc)
  rw [hT1] at hfix
  -- on the surface less the centre
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 hfix
  have hKx : ∀ t z, z ≠ x → K (t, z) ≠ x := fun t z hz => by
    obtain ⟨k, hk, hkK⟩ := hK t
    rw [← hkK]
    intro e
    exact hz (k.injective (e.trans (Homeomorph.mem_inf_fixing_singleton.1 hk).2.symm))
  let Y : Set X := {x}ᶜ
  let F' : C(↥Y, ↥Y) :=
    ⟨fun z => ⟨F z, fun e => z.2 (F.injective (e.trans hx.symm))⟩,
      (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let H' : F'.Homotopy (ContinuousMap.id ↥Y) :=
    { toFun := fun p => ⟨K (p.1, p.2), hKx _ _ p.2.2⟩
      continuous_toFun := (K.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun z => Subtype.ext (hK0 z)
      map_one_left := fun z => Subtype.ext (hK1 z) }
  have hy' : F' (toPunctured κ x₀) = toPunctured κ x₀ := Subtype.ext hy
  obtain ⟨δ', hδ'⟩ := Surface.MapOfEq.exists_mapOfEq_eq_conj H' hy' rfl
  obtain ⟨d, rfl⟩ := (bijective_map_toPunctured κ x₀).surjective δ'
  refine ⟨d, fun a => (bijective_map_toPunctured κ x₀).injective ?_⟩
  have e := hδ' (FundamentalGroup.map (toPunctured κ) x₀ a)
  erw [Surface.MapOfEq.mapOfEq_id] at e
  rw [map_mul, map_mul, map_inv, ← e]
  obtain ⟨q', rfl⟩ := FundamentalGroup.exists_fromPath_mk a
  rw [← FundamentalGroup.mapOfEq_rfl_apply, ← FundamentalGroup.mapOfEq_rfl_apply]
  simp only [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => Subtype.ext (hFκ (q' t)).symm))

end StableMappingClass.Closing
