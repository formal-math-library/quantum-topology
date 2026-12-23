import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveExhaustion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlaneExhaustion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PuncturedDichotomy

/-!
# A piece cut off by a curve, as a punctured closed surface

After cutting and capping along a simple closed curve, a component of the complement that holds
one side of the curve becomes a component of the new surface less one point. As a closed
connected surface less a point is a plane or has a curve with connected complement in the surface,
a region off a closed set is either a plane or there is a curve off the set whose regions all
meet it.

## Main results

* `Canon.SimpleClosedCurve.CutAndCap.exists_capped_component`;
* `Canon.SimpleClosedCurve.plane_or_curve_of_not_subset`;
* `Canon.plane_or_curve_of_region`.
-/

noncomputable section

open Set Function Filter Topology Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}

namespace SimpleClosedCurve.CutAndCap

variable (c : γ.CutAndCap)

/-- The map to the capped surface takes open sets off the curve to open sets. -/
theorem isOpen_image_toFun {U : Set S.carrier} (hU : IsOpen U) (hUγ : U ⊆ γ.rangeᶜ) :
    IsOpen (c.toFun '' U) := by
  rw [show c.toFun '' U = {c.disc₁ 0, c.disc₂ 0}ᶜ ∩ c.invFun ⁻¹' U from Subset.antisymm
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨c.mapsTo_toFun (hUγ hx), by rwa [mem_preimage, c.leftInvOn (hUγ hx)]⟩)
    fun y hy => ⟨_, hy.2, c.rightInvOn hy.1⟩]
  exact c.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
    (toFinite _).isClosed.isOpen_compl hU

/-- A disc less its centre is the image of a side of the band. -/
theorem disc_eq_toFun_band {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    (∃ r : ℝ × ℝ, 0 < r.2 ∧ c.disc₁ v = c.toFun (c.band r)) ∧
      ∃ r : ℝ × ℝ, r.2 < 0 ∧ c.disc₂ v = c.toFun (c.band r) := by
  set t := (Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi) with ht
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨⟨(t, ‖v‖), hn, ?_⟩, (t, -‖v‖), neg_neg_of_pos hn, ?_⟩
  · rw [c.toFun_band_pos _ hn, ht, turnPolar_arg]
  · rw [c.toFun_band_neg _ (neg_neg_of_pos hn), neg_neg, ht, turnPolar_arg]

/-- A component off the curve that holds exactly one side of the band becomes, with the centre of
the disc on that side, a component of the capped surface. -/
theorem connectedComponent_disc {p q : c.surface.carrier}
    {d d' : EuclideanSpace ℝ (Fin 2) → c.surface.carrier} {A A' : Set S.carrier}
    (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) (hd' : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d')
    (hp : d 0 = p) (hq : d' 0 = q)
    (hpq : ({p, q} : Set c.surface.carrier) = {c.disc₁ 0, c.disc₂ 0})
    (hA : ∀ v ≠ 0, ∃ a ∈ A, d v = c.toFun a) (hA' : ∀ v ≠ 0, ∃ a ∈ A', d' v = c.toFun a)
    {z : S.carrier} (hAQ : A ⊆ connectedComponentIn γ.rangeᶜ z)
    (hA'Q : Disjoint (connectedComponentIn γ.rangeᶜ z) A') (hA'γ : A' ⊆ γ.rangeᶜ) :
    connectedComponent p = insert p (c.toFun '' connectedComponentIn γ.rangeᶜ z) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  set Q := connectedComponentIn γ.rangeᶜ z with hQdef
  have hQγ : Q ⊆ γ.rangeᶜ := connectedComponentIn_subset _ _
  have hoff : ∀ x ∈ Q, c.toFun x ≠ p ∧ c.toFun x ≠ q := fun x hx => by
    have h := c.mapsTo_toFun (hQγ hx)
    rw [← hpq] at h
    simpa using h
  have himo : IsOpen (c.toFun '' Q) := c.isOpen_image_toFun
    γ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn hQγ
  have hpcl : p ∈ closure (c.toFun '' Q) := by
    refine mem_closure_iff.2 fun O hO hpO => ?_
    obtain ⟨v, hv, hv0⟩ : ∃ v, d v ∈ O ∧ v ≠ 0 :=
      (((hd.contMDiff.continuous.continuousAt (x := 0)).eventually_mem
        (hO.mem_nhds (hp.symm ▸ hpO))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (a := (0 : EuclideanSpace ℝ (Fin 2))) (s := {0}ᶜ))).exists
    obtain ⟨a, ha, hda⟩ := hA v hv0
    exact ⟨d v, hv, a, hAQ ha, hda.symm⟩
  have hopen : IsOpen (insert p (c.toFun '' Q)) := by
    have h : insert p (c.toFun '' Q) = Set.range d ∪ c.toFun '' Q := by
      refine Subset.antisymm (insert_subset (.inl ⟨0, hp⟩) subset_union_right)
        (union_subset ?_ (subset_insert _ _))
      rintro _ ⟨v, rfl⟩
      rcases eq_or_ne v 0 with rfl | hv
      · exact .inl hp
      obtain ⟨a, ha, hda⟩ := hA v hv
      exact .inr ⟨a, hAQ ha, hda.symm⟩
    rw [h]
    exact hd.isOpen_range.union himo
  have hclosed : IsClosed (insert p (c.toFun '' Q)) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    by_contra hyn
    have hyp : y ≠ p := fun h => hyn (.inl h)
    replace hy : y ∈ closure (c.toFun '' Q) :=
      closure_minimal (insert_subset hpcl subset_closure) isClosed_closure hy
    rcases eq_or_ne y q with rfl | hyq
    · obtain ⟨w, ⟨v, rfl⟩, x, hx, hxw⟩ := mem_closure_iff.1
        hy _ hd'.isOpen_range ⟨0, hq⟩
      have hv : v ≠ 0 := by
        rintro rfl
        exact (hoff x hx).2 (hxw.trans hq)
      obtain ⟨a, ha, hda⟩ := hA' v hv
      exact disjoint_left.1 hA'Q (c.leftInvOn.injOn (hQγ hx) (hA'γ ha)
        (hxw.trans hda) ▸ hx) ha
    · have hy' : y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set _)ᶜ := by
        rw [← hpq]
        simp [hyp, hyq]
      have hcont : ContinuousAt c.invFun y := c.contMDiffOn_invFun.continuousOn.continuousAt
        ((toFinite _).isClosed.isOpen_compl.mem_nhds hy')
      have hycl : c.invFun y ∈ closure Q := by
        refine closure_mono ?_ (mem_closure_image hcont hy)
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rwa [c.leftInvOn (hQγ hx)]
      rcases (γ.isClosed_connectedComponentIn_union z).closure_eq ▸
        closure_mono subset_union_left hycl with h | h
      · exact hyn (.inr ⟨_, h, c.rightInvOn hy'⟩)
      · exact c.mapsTo_invFun hy' h
  refine Subset.antisymm (IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ (mem_insert _ _)) ?_
  exact ((isPreconnected_connectedComponentIn.image _ (c.contMDiffOn_toFun.continuousOn.mono
    hQγ)).subset_closure (subset_insert _ _) (insert_subset hpcl subset_closure)
    ).subset_connectedComponent (mem_insert _ _)

/-- A component of the complement of the curve which, with the curve, does not fill up a component
of the surface becomes a component of the capped surface less a point. -/
theorem exists_capped_component {z : S.carrier} (hz : z ∉ γ.range)
    (h : ¬connectedComponent z ⊆ connectedComponentIn γ.rangeᶜ z ∪ γ.range) :
    ∃ p, p ∉ c.toFun '' connectedComponentIn γ.rangeᶜ z ∧
      connectedComponent p = insert p (c.toFun '' connectedComponentIn γ.rangeᶜ z) := by
  have hoff : ∀ p ∈ ({c.disc₁ 0, c.disc₂ 0} : Set _),
      p ∉ c.toFun '' connectedComponentIn γ.rangeᶜ z := by
    rintro p hp ⟨x, hx, rfl⟩
    exact c.mapsTo_toFun (connectedComponentIn_subset _ _ hx) hp
  have hpos : ∀ v ≠ 0, ∃ a ∈ c.band '' (univ ×ˢ Ioi 0), c.disc₁ v = c.toFun a := fun v hv =>
    have ⟨⟨r, hr, h⟩, _⟩ := c.disc_eq_toFun_band hv
    ⟨_, ⟨r, ⟨trivial, hr⟩, rfl⟩, h⟩
  have hneg : ∀ v ≠ 0, ∃ a ∈ c.band '' (univ ×ˢ Iio 0), c.disc₂ v = c.toFun a := fun v hv =>
    have ⟨_, r, hr, h⟩ := c.disc_eq_toFun_band hv
    ⟨_, ⟨r, ⟨trivial, hr⟩, rfl⟩, h⟩
  have hγp := c.isAnnularBand_band.image_prod_subset_compl c.band_core
    (self_notMem_Ioi (a := (0 : ℝ)))
  have hγn := c.isAnnularBand_band.image_prod_subset_compl c.band_core
    (self_notMem_Iio (a := (0 : ℝ)))
  rcases c.isAnnularBand_band.side_subset_connectedComponentIn c.band_core hz h with
    ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact ⟨_, hoff _ (.inl rfl), c.connectedComponent_disc c.isLocalDiffeomorph_disc₁
      c.isLocalDiffeomorph_disc₂ rfl rfl rfl hpos hneg hs hd hγn⟩
  · exact ⟨_, hoff _ (.inr rfl), c.connectedComponent_disc c.isLocalDiffeomorph_disc₂
      c.isLocalDiffeomorph_disc₁ rfl rfl (pair_comm _ _) hneg hpos hs
      hd hγp⟩

/-- Off the two centres the map back from the capped surface is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_invFun {y : c.surface.carrier}
    (hy : y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set _)ᶜ) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c.invFun y := by
  have hP : IsOpen ({c.disc₁ 0, c.disc₂ 0} : Set _)ᶜ := (toFinite _).isClosed.isOpen_compl
  have : Nonempty c.surface.carrier := ⟨y⟩
  refine isLocalDiffeomorphAt_of_injOn hP c.contMDiffOn_invFun c.rightInvOn.injOn
    (fun y hy => ?_) hy
  have hx : c.invFun y ∈ γ.rangeᶜ := c.mapsTo_invFun hy
  have hd := c.preservesOrientationAt _ hx
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) c.invFun (c.toFun (c.invFun y)) := by
    rw [c.rightInvOn hy]
    exact (c.contMDiffOn_invFun.contMDiffAt (hP.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 := (c.contMDiffOn_toFun.contMDiffAt
    (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx)).mdifferentiableAt (n := ∞) (by simp)
  have h := mfderiv_comp (c.invFun y) h1 h2
  have hid : c.invFun ∘ c.toFun =ᶠ[𝓝 (c.invFun y)] id :=
    eventuallyEq_of_mem (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx)
      fun _ h => c.leftInvOn h
  rw [hid.mfderiv_eq, mfderiv_id, c.rightInvOn hy] at h
  refine (Bijective.of_comp_iff _ hd.bijective).1 ?_
  show Bijective ⇑((mfderiv (𝓡 2) (𝓡 2) c.invFun y).comp
    (mfderiv (𝓡 2) (𝓡 2) c.toFun (c.invFun y)))
  rw [← h]
  exact bijective_id

end SimpleClosedCurve.CutAndCap

namespace SimpleClosedCurve

variable (γ) {z : S.carrier}

/-- A component of the complement of a curve which holds one side of the curve is a plane or holds
a curve that does not separate it. -/
theorem plane_or_curve_of_not_subset
    (hz : z ∉ γ.range)
    (h : ¬connectedComponent z ⊆ connectedComponentIn γ.rangeᶜ z ∪ γ.range) :
    (∃ φ : EuclideanSpace ℝ (Fin 2) → S.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧
      Injective φ ∧ Set.range φ = connectedComponentIn γ.rangeᶜ z) ∨
    ∃ δ : SimpleClosedCurve (𝓡 2) S.carrier, δ.range ⊆ connectedComponentIn γ.rangeᶜ z ∧
      IsPreconnected (connectedComponentIn γ.rangeᶜ z \ δ.range) := by
  obtain ⟨c⟩ := γ.nonempty_cutAndCap
  set Q := connectedComponentIn γ.rangeᶜ z
  have hQγ : Q ⊆ γ.rangeᶜ := connectedComponentIn_subset _ _
  obtain ⟨p, hpQ, hp⟩ := c.exists_capped_component hz h
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) c.surface.carrier
  let U : Opens c.surface.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
  let T := c.surface.part U isClosed_connectedComponent
  have : ConnectedSpace T.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := p))
  let q : T.carrier := ⟨p, mem_connectedComponent⟩
  have hU : ∀ y : T.carrier, y ≠ q → y.1 ∈ c.toFun '' Q := fun y hy =>
    (hp.subset y.2).resolve_left fun h => hy (Subtype.ext h)
  have hinj : InjOn (fun y : T.carrier => c.invFun y.1) {q}ᶜ := fun a ha b hb hab => by
    obtain ⟨x, hx, hxa⟩ := hU a ha
    obtain ⟨x', hx', hxb⟩ := hU b hb
    refine Subtype.ext ?_
    simp only [← hxa, ← hxb, c.leftInvOn (hQγ hx), c.leftInvOn (hQγ hx')] at hab
    rw [← hxa, ← hxb, hab]
  have hld : ∀ y : T.carrier, y ≠ q →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun y : T.carrier => c.invFun y.1) y := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hU y hy
    exact (U.isLocalDiffeomorph_val y).comp (K := 𝓡 2) (P := S.carrier)
      (c.isLocalDiffeomorphAt_invFun (hxy ▸ c.mapsTo_toFun (hQγ hx)))
  have himage : (fun y : T.carrier => c.invFun y.1) '' {q}ᶜ = Q := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hU y hy
      simpa [← hxy, c.leftInvOn (hQγ hx)] using hx
    · intro hw
      have hm : c.toFun w ∈ connectedComponent p := hp.symm.subset (.inr ⟨w, hw, rfl⟩)
      exact ⟨⟨c.toFun w, hm⟩, fun h => hpQ ⟨w, hw, congrArg Subtype.val h⟩,
        c.leftInvOn (hQγ hw)⟩
  rcases exists_plane_or_nonseparating_curve T q with ⟨φ, hφi, hφl, hφr⟩ | ⟨δ, hqδ, hδc⟩
  · refine .inl ⟨fun v => c.invFun (φ v).1, fun v => (hφl v).comp (K := 𝓡 2) (P := S.carrier)
      (hld _ (hφr.subset ⟨v, rfl⟩)), fun v w h => hφi (hinj (hφr.subset ⟨v, rfl⟩)
        (hφr.subset ⟨w, rfl⟩) h), ?_⟩
    rw [← himage, ← hφr, ← range_comp]
    rfl
  · have hne : ∀ t, δ t ≠ q := fun t h => hqδ ⟨t, h⟩
    have hrange : Set.range (fun t => c.invFun (δ t).1) = (fun y : T.carrier => c.invFun y.1) ''
        δ.range := range_comp (fun y : T.carrier => c.invFun y.1) δ.toFun
    have hsm : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => c.invFun (δ t).1) t := fun t =>
      (hld _ (hne t)).contMDiffAt.comp t (δ.contMDiff_toFun t)
    refine .inr ⟨
      { toFun := fun t => c.invFun (δ t).1
        contMDiff_toFun := hsm
        periodic := δ.periodic.comp fun y : T.carrier => c.invFun y.1
        injective_mod := fun s t h => δ.injective_mod s t (hinj (hne s) (hne t) h)
        immersion := fun t h => by
          have hc := mfderiv_comp t ((hld _ (hne t)).mdifferentiableAt (by simp))
            ((δ.contMDiff_toFun t).mdifferentiableAt (by simp))
          change mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
            ((fun y : T.carrier => c.invFun y.1) ∘ δ.toFun) t (1 : ℝ) = 0 at h
          rw [hc] at h
          exact δ.immersion t (((hld _ (hne t)).mfderivToContinuousLinearEquiv
            (by simp)).injective (h.trans (map_zero _).symm)) }, ?_, ?_⟩
    · show Set.range (fun t => c.invFun (δ t).1) ⊆ Q
      rw [← himage, hrange]
      exact image_mono fun y ⟨t, ht⟩ => ht ▸ hne t
    show IsPreconnected (Q \ Set.range (fun t => c.invFun (δ t).1))
    have hQδ : Q \ Set.range (fun t => c.invFun (δ t).1) =
        (fun y : T.carrier => c.invFun y.1) '' (δ.rangeᶜ \ {q}) := by
      rw [← himage, hrange, show δ.rangeᶜ \ {q} = ({q}ᶜ : Set T.carrier) \ δ.range by
        ext; simp [and_comm]]
      exact (hinj.image_sdiff_subset (t := δ.range) fun y ⟨t, ht⟩ => ht ▸ hne t).symm
    rw [hQδ]
    refine (isPreconnected_diff_singleton (E := EuclideanSpace ℝ (Fin 2)) ?_
      δ.isCompact_range.isClosed.isOpen_compl hδc q).image _
      fun y hy => (hld y hy.2).contMDiffAt.continuousAt.continuousWithinAt
    rw [← finrank_eq_rank]
    simp

end SimpleClosedCurve

/-- A region off a closed set meeting every component is a plane, unless some curve off the set
has all its regions meeting the set. -/
theorem plane_or_curve_of_region
    {Z : Set S.carrier} (hZ : IsClosed Z)
    (hmeet : ∀ y : S.carrier, (connectedComponent y ∩ Z).Nonempty) {x : S.carrier} (hx : x ∉ Z) :
    (∃ φ : EuclideanSpace ℝ (Fin 2) → S.carrier, Injective φ ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧ range φ = connectedComponentIn Zᶜ x) ∨
    ∃ γ : SimpleClosedCurve (𝓡 2) S.carrier, Disjoint γ.range Z ∧
      ∀ z ∉ γ.range, (connectedComponentIn γ.rangeᶜ z ∩ Z).Nonempty := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  set R := connectedComponentIn Zᶜ x
  have hRZ : R ⊆ Zᶜ := connectedComponentIn_subset _ _
  refine or_iff_not_imp_right.2 fun hgood => ?_
  push Not at hgood
  have hbad : ∀ γ : SimpleClosedCurve (𝓡 2) S.carrier, γ.range ⊆ R →
      ∃ z ∉ γ.range, Disjoint (connectedComponentIn γ.rangeᶜ z) Z := fun γ hγ => by
    obtain ⟨z, hz, hzZ⟩ := hgood γ (disjoint_left.2 fun y hy => hRZ (hγ hy))
    exact ⟨z, hz, disjoint_iff_inter_eq_empty.2 hzZ⟩
  refine exists_plane_range_eq_of_forall_compact S.orientation
    hZ.isOpen_compl.connectedComponentIn fun K hKR hK => ?_
  obtain ⟨γ, z, hγ, hz, hzZ, hKQ⟩ := exists_curve_cutting_off S.orientation hZ hmeet hx hbad hK hKR
  have hQR := connectedComponentIn_compl_range_subset S.orientation hmeet hγ hz hzZ
  set Q := connectedComponentIn γ.rangeᶜ z
  obtain ⟨e, he, hcore, -⟩ := γ.exists_band_subset S.orientation isOpen_univ (subset_univ _)
  have hnfull : ¬connectedComponent z ⊆ Q ∪ γ.range := fun h => by
    obtain ⟨w, hw, hwZ⟩ := hmeet z
    rcases h hw with h | h
    exacts [disjoint_left.1 hzZ h hwZ, hRZ (hγ h) hwZ]
  rcases γ.plane_or_curve_of_not_subset hz hnfull with
    ⟨φ, hφl, hφi, hφr⟩ | ⟨δ, hδQ, hδc⟩
  · exact ⟨φ, hφl, hφi, hφr.subset.trans hQR, hKQ.trans hφr.symm.subset⟩
  -- the complement of the nonseparating curve in the surface has the same components about it
  exfalso
  obtain ⟨w, hw, hwZ⟩ := hbad δ (hδQ.trans hQR)
  obtain ⟨e', he', hcore', -⟩ := δ.exists_band_subset S.orientation isOpen_univ (subset_univ _)
  have hzγ : (connectedComponent z ∩ γ.range).Nonempty := by
    by_contra h
    refine hnfull fun y hy => .inl ?_
    exact isPreconnected_connectedComponent.subset_connectedComponentIn
      mem_connectedComponent (fun y hy hyγ => h ⟨y, hy, hyγ⟩) hy
  have hcl : γ.range ⊆ closure (Q \ δ.range) := fun y hy => mem_closure_iff.2 fun O hO hyO => by
    have hyδ : y ∉ δ.range := fun h => connectedComponentIn_subset _ _ (hδQ h) hy
    obtain ⟨v, ⟨hvO, hvδ⟩, hvQ⟩ := mem_closure_iff.1
      (he.range_subset_closure_connectedComponentIn hcore hz hzγ hy) (O ∩ δ.rangeᶜ)
      (hO.inter δ.isCompact_range.isClosed.isOpen_compl) ⟨hyO, hyδ⟩
    exact ⟨v, hvO, hvQ, hvδ⟩
  have hQγ : IsPreconnected (Q \ δ.range ∪ γ.range) :=
    hδc.subset_closure subset_union_left (union_subset subset_closure hcl)
  -- the region of `w` meets the piece or the curve, so holds both
  set P := connectedComponentIn δ.rangeᶜ w
  have hwδ : (connectedComponent w ∩ δ.range).Nonempty := by
    by_contra h
    obtain ⟨v, hv, hvZ⟩ := hmeet w
    exact disjoint_left.1 hwZ (isPreconnected_connectedComponent.subset_connectedComponentIn
      mem_connectedComponent (fun y hy hyγ => h ⟨y, hy, hyγ⟩) hv) hvZ
  have hδ0 : δ 0 ∈ δ.range := ⟨0, rfl⟩
  obtain ⟨v, hvQ, hvP⟩ := mem_closure_iff.1
    (he'.range_subset_closure_connectedComponentIn hcore' hw hwδ hδ0) Q
    γ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn (hδQ hδ0)
  have hQP : Q \ δ.range ∪ γ.range ⊆ P := by
    show _ ⊆ connectedComponentIn δ.rangeᶜ w
    rw [connectedComponentIn_eq hvP]
    exact hQγ.subset_connectedComponentIn (.inl ⟨hvQ, connectedComponentIn_subset _ _ hvP⟩)
      (union_subset (fun y hy => hy.2) fun y hy hyδ => connectedComponentIn_subset _ _ (hδQ hyδ) hy)
  -- so it reaches the set, as the rest of the component of `z` does
  obtain ⟨a, ha, haZ⟩ := hmeet z
  set O := connectedComponent z \ (Q ∪ γ.range)
  have haO : a ∈ O := ⟨ha, fun h => h.elim (fun h => disjoint_left.1 hzZ h haZ)
    fun h => hRZ (hγ h) haZ⟩
  have hO : connectedComponentIn γ.rangeᶜ a ⊆ δ.rangeᶜ := fun y hy hyδ => by
    refine disjoint_left.1 hzZ ?_ haZ
    show a ∈ connectedComponentIn γ.rangeᶜ z
    rw [connectedComponentIn_eq (hδQ hyδ), ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn fun h => haO.2 (.inr h)
  have haγ : (connectedComponent a ∩ γ.range).Nonempty := by
    rw [← connectedComponent_eq ha]
    exact hzγ
  have hclA := he.range_subset_closure_connectedComponentIn hcore
    (fun h => haO.2 (.inr h)) haγ
  have hA : connectedComponentIn γ.rangeᶜ a ∪ γ.range ⊆ P := by
    show _ ⊆ connectedComponentIn δ.rangeᶜ w
    rw [connectedComponentIn_eq (hQP (Or.inr ⟨0, rfl⟩ : γ 0 ∈ Q \ δ.range ∪ γ.range))]
    exact (isPreconnected_connectedComponentIn.subset_closure subset_union_left
      (union_subset subset_closure hclA)).subset_connectedComponentIn (.inr ⟨0, rfl⟩)
      (union_subset hO fun y hy hyδ => connectedComponentIn_subset _ _ (hδQ hyδ) hy)
  exact disjoint_left.1 hwZ (hA (.inl (mem_connectedComponentIn fun h => haO.2 (.inr h)))) haZ

end Canon

end
