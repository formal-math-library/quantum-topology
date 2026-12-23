/-
The annuli in which the boundary meets a band.
-/
import Canon.Lemmas.Covering.BandRetract
import Canon.Lemmas.Covering.ClopenPiece
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.SeparatedComplement
import Canon.Lemmas.TopManifold.Corner
import Canon.Manifold3.ThurstonNorm.Proofs.BoundaryBand.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition

/-!
# The boundary meets a band in annuli

If the levels of a lifted map to the circle over both ends of an arc meet each component of the
boundary of a covering space, a simply connected surface, in retracts of it, then each component
of the boundary over the arc has connected ends that carry its group. It is an orientable surface
bounded by its ends, which are circles, so it is an annulus with one end on either side.

## Main results

* `Manifold3.exists_boundary_annulus`
-/

open Set Topology Real Function
open scoped unitInterval Manifold ContDiff

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **The boundary meets a band in annuli, each with one circle over each end.** -/
theorem exists_boundary_annulus (o : Manifold.Orientation (𝓡∂ 3) N) (F : C(N, Circle))
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {a b : ℝ} (hab : a < b)
    (hb : b < a + 1)
    (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
      ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) F x X ≠ 0)
    {X : Type*} [TopologicalSpace X] {π' : X → N} (hπ : IsCoveringMap π') (hsurj : Surjective π')
    (L : C(X, ℝ)) (hL : ∀ x, Circle.exp (2 * π * L x) = F (π' x))
    (hE : ∀ x₁, π' x₁ ∈ (𝓡∂ 3).boundary N →
      SimplyConnectedSpace ↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁))
    (hret : ∀ x₁, π' x₁ ∈ (𝓡∂ 3).boundary N → ∀ c, c = a ∨ c = b → ∀ m : ℤ,
      (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ ∩ L ⁻¹' {c + m}).IsRetractOf
        (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁))
    {y : N}
    (hy : y ∈ (𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) :
    ∃ Φ : Circle × I ≃ₜ ↥(connectedComponentIn
        ((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y),
      (∀ p, F (Φ p) = Circle.exp (2 * π * a) ↔ p.2 = 0) ∧
      ∀ p, F (Φ p) = Circle.exp (2 * π * b) ↔ p.2 = 1 := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  set A : Set Circle := (fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b
  set D := (𝓡∂ 3).boundary N with hD
  obtain ⟨x₁, hx₁⟩ := hsurj y
  have hxD : π' x₁ ∈ D := hx₁ ▸ hy.1
  -- the boundary surface through the point
  have : LocallyPathConnectedSpace ↥D := by
    have := ((Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)
      (M := N)).isClosedTopologicalManifold_boundary
      (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
    rwa [Canon.manifoldBoundary_eq_boundary] at this
  set T := connectedComponentIn D y
  have : LocallyPathConnectedSpace ↥T :=
    (isOpenEmbedding_inclusion_connectedComponentIn hy.1).locallyPathConnectedSpace
  have : ConnectedSpace ↥T :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy.1)
  have : PathConnectedSpace ↥T := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- its universal cover
  have hqT : IsCoveringMap (T.restrictPreimage π') := hπ.restrictPreimage T
  have := hqT.isLocalHomeomorph.locallyPathConnectedSpace
  have hxT : x₁ ∈ π' ⁻¹' T := by
    show π' x₁ ∈ T
    rw [hx₁]
    exact mem_connectedComponentIn hy.1
  set K : Set ↥(π' ⁻¹' T) := connectedComponent ⟨x₁, hxT⟩
  let p : ↥K → ↥T := fun e => T.restrictPreimage π' e.1
  have hp : IsCoveringMap p := hqT.comp_subtypeVal_of_isClopen isClopen_connectedComponent
  set E := connectedComponentIn (π' ⁻¹' D) x₁
  have hET : E ⊆ π' ⁻¹' T := image_subset_iff.1
    ((isPreconnected_connectedComponentIn.image π' hπ.continuous.continuousOn)
      |>.subset_connectedComponentIn
        ⟨x₁, mem_connectedComponentIn (show x₁ ∈ π' ⁻¹' D from hxD), hx₁⟩
        (image_subset_iff.2 (connectedComponentIn_subset _ _)))
  have hKE : Subtype.val '' K = E := by
    rw [← connectedComponentIn_eq_image hxT]
    exact Subset.antisymm (connectedComponentIn_mono _ (preimage_mono
        (connectedComponentIn_subset D y)))
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (show x₁ ∈ π' ⁻¹' D from hxD)) hET)
  have := hE x₁ hxD
  let κ : ↥K ≃ₜ ↥E := (IsEmbedding.subtypeVal.homeomorphImage K).trans (.setCongr hKE)
  have : SimplyConnectedSpace ↥K := κ.toHomotopyEquiv.simplyConnectedSpace
  have hps : Surjective p := fun t => by
    let γ : Path (⟨y, mem_connectedComponentIn hy.1⟩ : ↥T) t := PathConnectedSpace.somePath _ _
    have h0 : γ 0 = T.restrictPreimage π' ⟨x₁, hxT⟩ := γ.source.trans (Subtype.ext hx₁.symm)
    let Γ := hqT.liftPath γ ⟨x₁, hxT⟩ h0
    refine ⟨⟨Γ 1, (isPreconnected_range Γ.continuous).subset_connectedComponent
      ⟨0, hqT.liftPath_zero ..⟩ ⟨1, rfl⟩⟩, ?_⟩
    exact (congrFun (hqT.liftPath_lifts γ ⟨x₁, hxT⟩ h0) 1).trans γ.target
  -- the band of the lifted map on it
  let LK : ↥K → ℝ := fun e => L e.1.1
  have hLK : Continuous LK := by fun_prop
  let FT : ↥T → Circle := fun t => F t.1
  have hLF : ∀ e, Circle.exp (2 * π * LK e) = FT (p e) := fun e => hL e.1.1
  have hlev : ∀ c, c = a ∨ c = b → ∀ m : ℤ, (LK ⁻¹' {c + m}).IsRetractOf univ := fun c hc m => by
    obtain ⟨-, r, hr, hrm, hre⟩ := hret x₁ hxD c hc m
    refine ⟨subset_univ _, fun e => κ.symm ⟨r (κ e).1, (hrm (κ e).2).1⟩,
      Continuous.continuousOn ?_, fun e _ => ?_, fun e he => ?_⟩
    · exact κ.symm.continuous.comp
        (((continuousOn_iff_continuous_domRestrict.1 hr).comp κ.continuous).subtype_mk _)
    · show L (κ (κ.symm ⟨r (κ e).1, (hrm (κ e).2).1⟩)).1 = c + m
      rw [κ.apply_symm_apply]
      exact (hrm (κ e).2).2
    · exact (congrArg κ.symm (Subtype.ext (hre ⟨(κ e).2, he⟩))).trans (κ.symm_apply_apply e)
  set y' : ↥T := ⟨y, mem_connectedComponentIn hy.1⟩
  obtain ⟨m, hm⟩ := hp.exists_band_eq_connectedComponentIn hLK hLF hab.le hb
    (hlev a (.inl rfl)) (hlev b (.inr rfl)) hps (y := y') hy.2
  set C' := connectedComponentIn (FT ⁻¹' A) y'
  set C := connectedComponentIn (D ∩ F ⁻¹' A) y
  have hCT : C ⊆ T := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hy) ((connectedComponentIn_subset _ _).trans inter_subset_left)
  have hC : Subtype.val '' C' = C := by
    refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨y', mem_connectedComponentIn hy.2, rfl⟩ ?_) fun x hx => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨connectedComponentIn_subset D y t.2, connectedComponentIn_subset (FT ⁻¹' A) y' ht⟩
    · have hpre : IsPreconnected (Subtype.val ⁻¹' C : Set ↥T) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_eq_right.2 hCT]
        exact isPreconnected_connectedComponentIn
      exact ⟨⟨x, hCT hx⟩, hpre.subset_connectedComponentIn (mem_connectedComponentIn hy)
        (fun t ht => (connectedComponentIn_subset _ _ ht).2) hx, rfl⟩
  -- it is a surface bounded by its connected ends
  obtain ⟨hCm, hCb⟩ :=
    Circle.isTopologicalManifoldWithBoundary_sideComponent hF hab hb hreg hy
  let end' : ℝ → Set ↥C := fun c => {x | F x = Circle.exp (2 * π * c)}
  have hendC : ∀ c, c = a ∨ c = b → IsConnected (end' c) := fun c hc => by
    obtain ⟨-, h2, h3⟩ := hm c hc
    have himage : Subtype.val '' end' c = Subtype.val '' (p '' (LK ⁻¹' {c + (m : ℝ)})) := by
      rw [← h2]
      ext x
      constructor
      · rintro ⟨⟨x, hx⟩, hxc, rfl⟩
        obtain ⟨t, ht, rfl⟩ := hC.ge hx
        exact ⟨t, ⟨ht, hxc⟩, rfl⟩
      · rintro ⟨t, ⟨ht, htc⟩, rfl⟩
        exact ⟨⟨t, hC.le ⟨t, ht, rfl⟩⟩, htc, rfl⟩
    have hconn : IsConnected (Subtype.val '' end' c) :=
      himage ▸ (h3.image continuous_subtype_val).isConnected
    exact ⟨hconn.nonempty.of_image,
      (IsInducing.subtypeVal.isPreconnected_image).1 hconn.isPreconnected⟩
  have hne : Circle.exp (2 * π * a) ≠ Circle.exp (2 * π * b) := fun h => by
    obtain ⟨n, hn⟩ := MappingTorusB.exp_two_pi_mul_eq_iff.1 h
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have : 0 < n := by exact_mod_cast h1
    have : n < 1 := by exact_mod_cast h2
    omega
  have : ConnectedSpace ↥C :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy)
  have : CompactSpace ↥C := by
    have hcl : IsClosed (D ∩ F ⁻¹' A) :=
      (by rw [hD, ← Canon.manifoldBoundary_eq_boundary]; exact Canon.isClosed_manifoldBoundary :
        IsClosed D).inter ((isCompact_Icc.image (by fun_prop)).isClosed.preimage F.continuous)
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    show IsClosed (connectedComponentIn (D ∩ F ⁻¹' A) y)
    rw [connectedComponentIn_eq_image hy]
    exact hcl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  -- the lower end is a circle
  obtain ⟨z₀, hz₀⟩ := (hendC a (.inl rfl)).nonempty
  let z : ↥(Canon.manifoldBoundary 2 ↥C) := ⟨z₀, (hCb z₀).2 (.inl hz₀)⟩
  have := hCm.t2Space
  have : CompactSpace ↥(Canon.manifoldBoundary 2 ↥C) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  obtain ⟨-, ⟨ψ⟩⟩ := hCm.hasArcs_manifoldBoundary.connectedComponent_circle z
  have hendcomp : connectedComponent z = Subtype.val ⁻¹' end' a := by
    refine Subset.antisymm ?_ ?_
    · have hcl : IsClopen (Subtype.val ⁻¹' end' a : Set ↥(Canon.manifoldBoundary 2 ↥C)) := by
        refine ⟨(isClosed_eq (by fun_prop) continuous_const).preimage continuous_subtype_val, ?_⟩
        rw [show (Subtype.val ⁻¹' end' a : Set ↥(Canon.manifoldBoundary 2 ↥C)) =
          {w | F w.1.1 = Circle.exp (2 * π * b)}ᶜ from ext fun w =>
            ⟨fun h h' => hne (h.symm.trans h'), fun h => ((hCb w.1).1 w.2).resolve_right h⟩]
        exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl
      exact hcl.connectedComponent_subset hz₀
    · refine IsPreconnected.subset_connectedComponent ?_ (show z ∈ Subtype.val ⁻¹' end' a from hz₀)
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (show end' a ⊆ _ from fun w hw => (hCb w).2 (.inl hw))]
      exact (hendC a (.inl rfl)).isPreconnected
  obtain ⟨h1, h2, -⟩ := hm a (.inl rfl)
  let Λ : Set ↥T := p '' (LK ⁻¹' {a + (m : ℝ)})
  have hΛ : ∀ t ∈ Λ, (t : N) ∈ C ∧ F t = Circle.exp (2 * π * a) := fun t ht => by
    obtain ⟨htC, hta⟩ := h2.ge ht
    exact ⟨hC.le ⟨t, htC, rfl⟩, hta⟩
  have hfrom : ∀ w : ↥(connectedComponent z), (⟨w.1.1.1, hCT w.1.1.2⟩ : ↥T) ∈ Λ := fun w => by
    refine h2.le ⟨?_, (hendcomp.le w.2 :)⟩
    obtain ⟨t, ht, hte⟩ := hC.ge w.1.1.2
    exact (show t = ⟨w.1.1.1, hCT w.1.1.2⟩ from Subtype.ext hte) ▸ ht
  let ν : ↥(connectedComponent z) ≃ₜ ↥Λ :=
    { toFun := fun w => ⟨_, hfrom w⟩
      invFun := fun t => ⟨⟨⟨t.1.1, (hΛ t.1 t.2).1⟩, (hCb _).2 (.inl (hΛ t.1 t.2).2)⟩,
        hendcomp.ge (hΛ t.1 t.2).2⟩
      left_inv := fun w => rfl
      right_inv := fun t => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  -- so the group is infinite cyclic
  let w₀ : ↥(connectedComponent z) := ⟨z, mem_connectedComponent⟩
  obtain ⟨eψ⟩ := FundamentalGroup.nonempty_mulEquiv_apply_homeomorph ψ w₀
  obtain ⟨eν⟩ := FundamentalGroup.nonempty_mulEquiv_apply_homeomorph ν w₀
  have hsub : Λ ⊆ p '' (LK ⁻¹' Icc (a + (m : ℝ)) (b + m)) :=
    image_mono (preimage_mono (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩))
  let eι := MulEquiv.ofBijective _ (hp.bijective_map_inclusion_band hLK hLF hab.le hb
    (hlev a (.inl rfl)) (hlev b (.inr rfl)) m (.inl rfl) hsub (ν w₀))
  let μ : ↥(p '' (LK ⁻¹' Icc (a + (m : ℝ)) (b + m))) ≃ₜ ↥C :=
    (Homeomorph.setCongr h1.symm).trans
      ((IsEmbedding.subtypeVal.homeomorphImage C').trans (.setCongr hC))
  obtain ⟨eμ⟩ := FundamentalGroup.nonempty_mulEquiv_apply_homeomorph μ
    (ContinuousMap.inclusion hsub (ν w₀))
  let G := (eμ.symm.trans (eι.symm.trans (eν.symm.trans eψ))).trans
    (Circle.fundamentalGroupEquiv _)
  have := G.toEquiv.nontrivial
  obtain ⟨Φ₀⟩ := (Circle.isOrientableManifold_sideComponent hF hab hb hreg o hy
    ).nonempty_homeomorph_annulus_of_commute ⟨z₀, z.2⟩
      (fun g g' => G.injective (by rw [map_mul, map_mul, mul_comm]))
  -- the ends of the annulus are those of the component
  have hΦ₀ : ∀ q, q.2 = 0 ∨ q.2 = 1 ↔
      F (Φ₀ q) = Circle.exp (2 * π * a) ∨ F (Φ₀ q) = Circle.exp (2 * π * b) := fun q => by
    rw [← hCb, hCm.mem_manifoldBoundary_iff]
    exact (Set.ext_iff.1 (TopManifold.boundary_circle_prod_unitInterval.symm.trans
      (TopManifold.preimage_boundary Φ₀).symm) q)
  have hside : ∀ c, c = a ∨ c = b →
      (∀ q, F (Φ₀ q) = Circle.exp (2 * π * c) → q.2 = 0) ∨
      (∀ q, F (Φ₀ q) = Circle.exp (2 * π * c) → q.2 = 1) := fun c hc => by
    have hS : IsPreconnected ((fun q => q.2) '' (Φ₀ ⁻¹' end' c)) :=
      ((Φ₀.isPreconnected_preimage).2 (hendC c hc).isPreconnected).image _
        continuous_snd.continuousOn
    have hsub : ∀ q, F (Φ₀ q) = Circle.exp (2 * π * c) → q.2 = 0 ∨ q.2 = 1 := fun q hq =>
      (hΦ₀ q).2 (hc.elim (fun h => .inl (h ▸ hq)) fun h => .inr (h ▸ hq))
    by_contra! hcon
    obtain ⟨⟨q, hq, hq0⟩, q', hq', hq1⟩ := hcon
    have hd : (fun q => q.2) '' (Φ₀ ⁻¹' end' c) ⊆ {0, 1} := by
      rintro _ ⟨r, hr, rfl⟩
      exact hsub r hr
    have hd' : (fun q => q.2) '' (Φ₀ ⁻¹' end' c) ⊆ {0} ∪ {1} := fun t ht => hd ht
    obtain ⟨t, -, ht0, ht1⟩ := isPreconnected_closed_iff.1 hS {0} {1} isClosed_singleton
      isClosed_singleton hd' ⟨q'.2, ⟨q', hq', rfl⟩, (hsub q' hq').resolve_right hq1⟩
      ⟨q.2, ⟨q, hq, rfl⟩, (hsub q hq).resolve_left hq0⟩
    exact zero_ne_one (ht0.symm.trans ht1)
  obtain ⟨za, hza⟩ := (hendC a (.inl rfl)).nonempty
  obtain ⟨zb, hzb⟩ := (hendC b (.inr rfl)).nonempty
  obtain ⟨qa, rfl⟩ := Φ₀.surjective za
  obtain ⟨qb, rfl⟩ := Φ₀.surjective zb
  -- a side that holds no lower end holds the upper one
  have hfull : ∀ {s : I}, s = 0 ∨ s = 1 →
      (∀ q, F (Φ₀ q) = Circle.exp (2 * π * a) → q.2 ≠ s) →
      ∀ u, F (Φ₀ (u, s)) = Circle.exp (2 * π * b) := fun hs h u =>
    ((hΦ₀ (u, _)).1 hs).resolve_left fun h' => h _ h' rfl
  rcases hside a (.inl rfl) with ha0 | ha1
  · have hb1 : ∀ q, F (Φ₀ q) = Circle.exp (2 * π * b) → q.2 = 1 :=
      (hside b (.inr rfl)).resolve_left fun hb0 => by
        have h := hfull (.inr rfl) (fun q hq => by rw [ha0 q hq]; exact zero_ne_one) qa.1
        exact zero_ne_one ((hb0 _ h).symm.trans rfl)
    refine ⟨Φ₀, fun q => ⟨ha0 q, fun h => ?_⟩, fun q => ⟨hb1 q, fun h => ?_⟩⟩
    · exact ((hΦ₀ q).1 (.inl h)).resolve_right fun h' => zero_ne_one (h.symm.trans (hb1 q h'))
    · exact ((hΦ₀ q).1 (.inr h)).resolve_left fun h' => zero_ne_one ((ha0 q h').symm.trans h)
  · have hb0 : ∀ q, F (Φ₀ q) = Circle.exp (2 * π * b) → q.2 = 0 :=
      (hside b (.inr rfl)).resolve_right fun hb1 => by
        have h := hfull (.inl rfl) (fun q hq => by rw [ha1 q hq]; exact one_ne_zero) qa.1
        exact one_ne_zero ((hb1 _ h).symm.trans rfl)
    have hflip : ∀ t : I, unitInterval.symm t = 0 ↔ t = 1 := fun t => unitInterval.symm_eq_zero
    have hflip' : ∀ t : I, unitInterval.symm t = 1 ↔ t = 0 := fun t => unitInterval.symm_eq_one
    refine ⟨((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).trans Φ₀,
      fun q => ⟨fun h => (hflip' _).1 (ha1 _ h), fun h => ?_⟩,
      fun q => ⟨fun h => (hflip _).1 (hb0 _ h), fun h => ?_⟩⟩
    · exact ((hΦ₀ _).1 (.inr ((hflip' _).2 h))).resolve_right fun h' =>
        zero_ne_one ((hb0 _ h').symm.trans ((hflip' _).2 h))
    · exact ((hΦ₀ _).1 (.inl ((hflip _).2 h))).resolve_left fun h' =>
        zero_ne_one (((hflip _).2 h).symm.trans (ha1 _ h'))

end Manifold3
