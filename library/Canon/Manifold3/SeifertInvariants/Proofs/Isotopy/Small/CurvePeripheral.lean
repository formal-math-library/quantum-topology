/-
The group of a small torus about an exceptional fibre in the complement of the fibre.
-/
import Canon.Lemmas.GroupTheory.TwoLetterCentraliser
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.TubeChange
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.CableLevel

/-!
# The peripheral group of an exceptional fibre

Let a homeomorphism carry an exceptional fibre of multiplicity `α` of a small fibration onto the
core of an open solid torus. The group of the solid torus without its core injects in that of the
complement, a root of one of its elements that is not central lies in it, and the elements that
are central there wind a multiple of `α` times along the core.

## Main results

* `Manifold3.SeifertIsotopy.IsPeripheral`: the three properties of such a homomorphism.
* `Manifold3.SeifertFibration.isPeripheral_offCore`: they hold.
-/

open Set Function Topology FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

universe u

namespace Manifold3.SeifertIsotopy

/-- The homomorphism is injective, its range holds the roots of its members that are not central,
and the members of the centre are `n`th powers under `d`. -/
structure IsPeripheral {H G D : Type*} [Group H] [Group G] [Group D] (j : H →* G) (d : H →* D)
    (n : ℕ) : Prop where
  /-- The peripheral group injects. -/
  injective : Injective j
  /-- Roots of elements of the image that are not central are in the image. -/
  root : ∀ (x : G) (k : ℤ), k ≠ 0 → x ^ k ∈ j.range → x ^ k ∉ Subgroup.center G → x ∈ j.range
  /-- Central elements are powers along the core. -/
  central : ∀ z, j z ∈ Subgroup.center G → ∃ w, d z = w ^ n

namespace IsPeripheral

variable {H H' G G' D D' : Type*} [Group H] [Group H'] [Group G] [Group G'] [Group D] [Group D']

/-- The properties move along isomorphisms. -/
theorem of_mulEquiv {j : H →* G} {d : H →* D} {n : ℕ} (h : IsPeripheral j d n) (u : H ≃* H')
    (v : G ≃* G') {j' : H' →* G'} {d' : H' →* D'} (hj : ∀ z, j' (u z) = v (j z))
    (hd : ∀ z w, d z = w ^ n → ∃ w', d' (u z) = w' ^ n) : IsPeripheral j' d' n := by
  have hrange : ∀ y, y ∈ j'.range ↔ v.symm y ∈ j.range := fun y => by
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨z, rfl⟩ := u.surjective z
      exact ⟨z, by rw [hj, v.symm_apply_apply]⟩
    · rintro ⟨z, hz⟩
      exact ⟨u z, by rw [hj, hz, v.apply_symm_apply]⟩
  have hcentre : ∀ y, y ∈ Subgroup.center G' ↔ v.symm y ∈ Subgroup.center G := fun y => by
    simp only [Subgroup.mem_center_iff]
    constructor
    · intro hy g
      refine v.injective ?_
      simpa using hy (v g)
    · intro hy g
      refine v.symm.injective ?_
      simpa using hy (v.symm g)
  refine ⟨fun z z' e => ?_, fun x k hk hx hc => ?_, fun z hz => ?_⟩
  · obtain ⟨z, rfl⟩ := u.surjective z
    obtain ⟨z', rfl⟩ := u.surjective z'
    rw [hj, hj] at e
    rw [h.injective (v.injective e)]
  · rw [hrange, map_zpow] at hx
    rw [hcentre, map_zpow] at hc
    exact (hrange x).2 (h.root _ k hk hx hc)
  · obtain ⟨z, rfl⟩ := u.surjective z
    rw [hcentre, hj, v.symm_apply_apply] at hz
    obtain ⟨w, hw⟩ := h.central z hz
    exact hd z w hw

end IsPeripheral

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertFibration

open SeifertIsotopy

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- At one point of the small torus of the presentation. -/
private theorem isPeripheral_openTube (hI : I.IsNormalised) {W : S.FibredTube}
    (P : ExteriorPresentation o S I W.core)
    (he : IsOpenEmbedding P.tube.openTube) (hK : W.core = P.tube.openTube '' {a | a.1 = 0}) :
    IsPeripheral (FundamentalGroup.map (offCore he hK) (torusMap (1, 1)))
      (FundamentalGroup.map longitudeCoord (torusMap (1, 1))) P.tube.α := by
  obtain ⟨hq, hr, -⟩ := P.two_le hI
  -- the boundary torus and the torus of radius `1 / √2`
  have hbm : (boundaryMap P.tube P.boundary_mem).Homotopic ((offCore he hK).comp torusMap) := by
    let c : ℝ := (√2)⁻¹
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
    have hpos : ∀ t : unitInterval, 0 < (1 - (t : ℝ)) + t * c ∧ (1 - (t : ℝ)) + t * c ≤ 1 :=
      fun t => ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
    have hn : ∀ (t : unitInterval) (u : Circle),
        ‖(((1 - (t : ℝ)) + t * c : ℝ) : ℂ) * (u : ℂ)‖ ≤ 1 := fun t u => by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (hpos t).1.le]
      exact (hpos t).2
    have hmem : ∀ (t : unitInterval) (x : Circle × Circle), P.tube.toFun
        (⟨(((1 - (t : ℝ)) + t * c : ℝ) : ℂ) * (x.1 : ℂ),
          mem_closedBall_zero_iff.2 (hn t x.1)⟩, x.2) ∈ W.coreᶜ := by
      intro t x h
      obtain ⟨a, ha, hae⟩ := (Set.ext_iff.1 P.core_eq _).2 h
      rw [P.tube.isClosedEmbedding.injective hae] at ha
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos t).1.ne') (Circle.coe_ne_zero _) ha
    refine ⟨{
      toFun := fun a => ⟨_, hmem a.1 a.2⟩
      continuous_toFun := Continuous.subtype_mk (P.tube.isClosedEmbedding.continuous.comp
        ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))) _
      map_zero_left := fun x => Subtype.ext ?_
      map_one_left := fun x => Subtype.ext ?_ }⟩
    · show P.tube.toFun _ = P.tube.toFun _
      exact congrArg P.tube.toFun (Prod.ext (Subtype.ext (by simp)) rfl)
    · show P.tube.toFun _ = P.tube.toFun _
      exact congrArg P.tube.toFun (Prod.ext (Subtype.ext (by
        simp [c, FibredTube.discCoord, discMap, SeifertIsotopy.torusMap]
        norm_num [Circle.norm_coe])) rfl)
  -- the properties on the boundary torus
  let jb := FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1)
  let db := FundamentalGroup.map (ContinuousMap.snd : C(Circle × Circle, Circle)) (1, 1)
  have hb : IsPeripheral jb db P.tube.α := by
    obtain ⟨π, hx, hy, hh, -, hker⟩ := P.isTwoConeGroup.exists_proj
    refine ⟨fun v v' e => ?_, fun g k hk hg hc => ?_, fun v hv => ?_⟩
    · exact mul_inv_eq_one.1 (P.eq_one_of_map_eq_one hI (by
        show jb (v * v'⁻¹) = 1
        rw [map_mul, map_inv, e, mul_inv_cancel]))
    · have hcl : ∀ y ∈ jb.range, π y ∈ Subgroup.zpowers (coneProd P.q P.r) := fun y hy' => by
        have h2 : π y ∈ (Subgroup.closure {P.x * P.y, P.h}).map π :=
          ⟨y, P.range_eq.le hy', rfl⟩
        rw [MonoidHom.map_closure] at h2
        refine (Subgroup.closure_le _).2 ?_ h2
        rintro _ ⟨_, rfl | rfl, rfl⟩
        · rw [map_mul, hx, hy]
          exact Subgroup.mem_zpowers _
        · rw [hh]
          exact one_mem _
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hcl _ hg)
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [zpow_zero] at hm
        obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (hker _ hm.symm)
        refine absurd ?_ hc
        rw [← hl]
        exact Subgroup.zpow_mem _ (Subgroup.mem_center_iff.2 fun z =>
          (P.isTwoConeGroup.commute_fibre z).eq) _
      have hcomm : Commute (π g) (coneProd P.q P.r ^ m) := by
        rw [hm, map_zpow]
        exact Commute.self_zpow _ _
      classical
      obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1
        (Monoid.CoprodI.mem_zpowers_of_commute_two_letters
          (coneFactorGen_ne_one (q := P.q) (r := P.r) (i := false) hq)
          (coneFactorGen_ne_one (q := P.q) (r := P.r) (i := true) hr) hm0 hcomm)
      obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hker ((P.x * P.y) ^ (-l) * g) (by
        rw [map_mul, map_zpow, map_mul, hx, hy, ← hl, zpow_neg]
        exact inv_mul_cancel _))
      show g ∈ jb.range
      rw [show jb.range = Subgroup.closure {P.x * P.y, P.h} from P.range_eq,
        show g = (P.x * P.y) ^ l * P.h ^ a by rw [ha, zpow_neg, mul_inv_cancel_left]]
      exact mul_mem (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
    · obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1
        (P.isTwoConeGroup.mem_zpowers_of_mem_center hq hr hv)
      have hfib : v = torusClass (1, 1) P.tube.p P.tube.α ^ (-(P.sign : ℤ) * l) := by
        refine mul_inv_eq_one.1 (P.eq_one_of_map_eq_one hI ?_)
        rw [map_mul, map_inv, map_zpow, P.map_fibre, ← zpow_mul,
          show -(P.sign : ℤ) * (-(P.sign : ℤ) * l) = l by
            rcases Int.units_eq_one_or P.sign with e | e <;> simp [e], hl, mul_inv_cancel]
      obtain ⟨gen, hgen⟩ := (Circle.fundamentalGroupEquiv (1 : Circle)).surjective
        (Multiplicative.ofAdd (-(P.sign : ℤ) * l))
      refine ⟨gen, (Circle.fundamentalGroupEquiv (1 : Circle)).injective ?_⟩
      refine Eq.trans ?_ (map_pow _ gen P.tube.α).symm
      refine ((torusEquiv_snd (1 : Circle) 1 v).symm.trans ?_)
      rw [hgen, hfib, torusClass_zpow, ← ofAdd_nsmul]
      refine (congrArg Prod.snd (torusEquiv_torusClass ((1 : Circle), (1 : Circle)) _ _)).trans ?_
      exact congrArg Multiplicative.ofAdd (by rw [nsmul_eq_mul, mul_comm])
  -- carried to the torus inside
  obtain ⟨H⟩ := hbm
  have htorus : Bijective (FundamentalGroup.map torusMap (1, 1)) := by
    have h := bijective_map_of_homotopic_id torusMap_comp_toTorus_homotopic (torusMap (1, 1))
    rw [show (FundamentalGroup.map (torusMap.comp toTorus) (torusMap (1, 1)) : _ → _) =
      FundamentalGroup.map torusMap (toTorus (torusMap (1, 1))) ∘
        FundamentalGroup.map toTorus (torusMap (1, 1)) from
          funext fun p => map_comp_apply _ _ _ p] at h
    have e : toTorus (torusMap (1, 1)) = ((1 : Circle), (1 : Circle)) :=
      congrArg (fun f : C(Circle × Circle, Circle × Circle) => f (1, 1)) toTorus_comp_torusMap
    have hs : Bijective (FundamentalGroup.map torusMap (toTorus (torusMap (1, 1)))) :=
      (Bijective.of_comp_iff _ (bijective_map_toTorus _)).1 h
    rw [e] at hs
    exact hs
  refine hb.of_mulEquiv (MulEquiv.ofBijective _ htorus)
    (fundamentalGroupMulEquivOfPath (H.evalAt (1, 1))) (fun z => ?_) fun z w hw => ⟨w, ?_⟩
  · rw [MulEquiv.ofBijective_apply, ← map_eq_mulEquivOfPath_evalAt H (1, 1) z, ← map_comp_apply]
  · exact (map_comp_apply longitudeCoord SeifertIsotopy.torusMap (1, 1) z).symm.trans hw

omit [T2Space M] in
/-- **The peripheral group of an exceptional fibre.** -/
theorem isPeripheral_offCore (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hsmall : I.IsSmallBase) {W : S.FibredTube} (hW : 2 ≤ W.α) (g : M ≃ₜ M)
    {e : ℂ × Circle → M} (he : IsOpenEmbedding e) (hK : g '' W.core = e '' {a | a.1 = 0})
    (a : puncturedTorus) :
    IsPeripheral (FundamentalGroup.map (offCore he hK) a)
      (FundamentalGroup.map longitudeCoord a) W.α := by
  obtain ⟨P⟩ := nonempty_exteriorPresentation hS hsmall W hW
  have ht : IsOpenEmbedding P.tube.openTube := P.tube.isTube_openTube.isOpenEmbedding
  have hKt : W.core = P.tube.openTube '' {a | a.1 = 0} := by
    refine P.core_eq.symm.trans ?_
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(0, a.2), rfl, congrArg P.tube.toFun
        (Prod.ext (Subtype.ext ((discMap_zero 0 1).trans (Eq.symm ha))) rfl)⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, show discMap 0 1 a.1 = 0 by rw [show a.1 = 0 from ha, discMap_zero], rfl⟩
  have hbase := isPeripheral_openTube hI P ht hKt
  rw [P.tube_α_eq] at hbase
  -- every base point
  have : PathConnectedSpace puncturedTorus :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_puncturedTorus
  have hall : ∀ b, IsPeripheral (FundamentalGroup.map (offCore ht hKt) b)
      (FundamentalGroup.map longitudeCoord b) W.α := fun b => by
    obtain ⟨p⟩ := PathConnectedSpace.joined (torusMap (1, 1)) b
    refine hbase.of_mulEquiv (fundamentalGroupMulEquivOfPath p)
      (fundamentalGroupMulEquivOfPath (p.map (offCore ht hKt).continuous))
      (fun z => map_fundamentalGroupMulEquivOfPath _ p z) fun z w hw =>
      ⟨fundamentalGroupMulEquivOfPath (p.map longitudeCoord.continuous) w, ?_⟩
    rw [map_fundamentalGroupMulEquivOfPath, hw, map_pow]
  -- the tube carried back
  have he₀ : IsOpenEmbedding (g.symm ∘ e) := g.symm.isOpenEmbedding.comp he
  have hK₀ : W.core = (g.symm ∘ e) '' {a | a.1 = 0} := by
    rw [image_comp, ← hK, ← image_comp]
    simp
  obtain ⟨G, ψ, ⟨H⟩, hG, ⟨L⟩⟩ := exists_tubeChange he₀ ht hK₀ hKt
  have h0 : IsPeripheral (FundamentalGroup.map (offCore he₀ hK₀) a)
      (FundamentalGroup.map longitudeCoord a) W.α := by
    refine (hall (G a)).of_mulEquiv (MulEquiv.ofBijective _ (hG a)).symm
      (fundamentalGroupMulEquivOfPath (H.evalAt a)) (fun z => ?_) fun z w hw => ?_
    · obtain ⟨z, rfl⟩ := (MulEquiv.ofBijective _ (hG a)).surjective z
      rw [MulEquiv.symm_apply_apply, map_eq_mulEquivOfPath_evalAt H a z, map_comp_apply]
      rfl
    · obtain ⟨z, rfl⟩ := (MulEquiv.ofBijective _ (hG a)).surjective z
      rw [MulEquiv.symm_apply_apply]
      let ψe := MulEquiv.ofBijective (FundamentalGroup.map (ψ : C(Circle, Circle)) (longitudeCoord a))
        (map_homeomorph_bijective ψ _)
      refine ⟨ψe.symm (fundamentalGroupMulEquivOfPath (L.evalAt a) w), ψe.injective ?_⟩
      rw [map_pow, ψe.apply_symm_apply, ← map_pow, ← hw]
      refine ((map_comp_apply (ψ : C(Circle, Circle)) longitudeCoord a z).symm.trans
        (map_eq_mulEquivOfPath_evalAt L a z)).trans ?_
      rw [map_comp_apply]
      rfl
  let E : ↥W.coreᶜ ≃ₜ ↥(g '' W.core)ᶜ :=
    g.subtype fun x => by rw [mem_compl_iff, mem_compl_iff, g.injective.mem_set_image]
  have hE : (E : C(↥W.coreᶜ, ↥(g '' W.core)ᶜ)).comp (offCore he₀ hK₀) = offCore he hK :=
    ContinuousMap.ext fun b => Subtype.ext (g.apply_symm_apply (e b.1))
  rw [← hE]
  refine h0.of_mulEquiv (MulEquiv.refl _)
    (MulEquiv.ofBijective _ (map_homeomorph_bijective E (offCore he₀ hK₀ a)))
    (fun z => map_comp_apply _ _ a z) fun z w hw => ⟨w, hw⟩

end Manifold3.SeifertFibration
