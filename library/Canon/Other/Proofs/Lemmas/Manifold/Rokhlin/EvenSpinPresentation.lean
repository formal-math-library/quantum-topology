import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.DeterminantInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ExtensionExchange
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Residue
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkOfSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TransportedKnot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationKirby
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentedExistence

/-!
# Even presentations of spin three-manifolds

Extend a presentation of a spin manifold to a link of odd determinant, whose surgery has an even
presentation. This even link together with the cores to be undone presents the manifold, and the
empty sublink carries the spin structure; in particular all its framings are even.

## Main results

* `Canon.ClosedOrientedManifold.exists_gluing`
* `Canon.ClosedOrientedManifold.exists_even_presentsSpin`
-/

noncomputable section

open Set Function Module Matrix
open scoped Manifold ContDiff Topology

namespace Canon

open SphereThree

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3}

/-- A presented manifold has a gluing along a link isotopic to the presentation. -/
theorem IsPresentedBy.exists_gluing {L : SpatialFramedLink} (h : M.IsPresentedBy L) :
    ∃ (F : SpatialFramedLink) (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → M.carrier) (σ : Fin F.numComponents → ℝ × ℂ → M.carrier),
      L.IsIsotopicUnoriented F ∧ F.toLink.HasTubeFramings τ F.framingNumber ∧
      F.toLink.IsSurgeryGluing M.orientation τ ψ σ := by
  obtain ⟨N, ⟨F, hLF, τ, ψ, σ, hτ, g⟩, hNM⟩ := h
  have : ConnectedSpace M.carrier := by
    have := g.connectedSpace
    obtain ⟨φ, -⟩ := hNM
    exact φ.surjective.connectedSpace φ.continuous
  obtain ⟨φ, hφ⟩ := hNM.exists_diffeomorph
  exact ⟨F, τ, _, _, hLF, hτ, g.comp_diffeomorph φ hφ⟩

/-- A connected manifold has a gluing along a framed link. -/
theorem exists_gluing (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ (F : SpatialFramedLink) (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → M.carrier) (σ : Fin F.numComponents → ℝ × ℂ → M.carrier),
      F.toLink.HasTubeFramings τ F.framingNumber ∧
      F.toLink.IsSurgeryGluing M.orientation τ ψ σ :=
  let ⟨_, hL⟩ := M.exists_isPresentedBy
  let ⟨F, τ, ψ, σ, _, hτ, g⟩ := hL.exists_gluing
  ⟨F, τ, ψ, σ, hτ, g⟩

/-- A connected spin manifold is presented, with its spin structure, by a link with even framings
and its empty sublink. -/
theorem exists_even_presentsSpin (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (s : ManifoldSpinStructure M.orientation 3) :
    ∃ E : SpatialFramedLink, (∀ i, Even (E.framingNumber i)) ∧ E.PresentsSpin ∅ s := by
  classical
  have : Nonempty SphereThree := ⟨northPole⟩
  obtain ⟨F, τ, ψ, σ, hτ, g⟩ := M.exists_gluing
  obtain ⟨C, hC, hpar⟩ := F.exists_sublink hτ g s
  obtain ⟨m, G, -, e, he, hCG, hdet, -⟩ := F.exists_hasRokhlinResidue hC
  obtain ⟨N, τG, ψG, σG, n, f, θ, φ, hτG, gG, H, hf, hφ⟩ := he.exists_gluing hτ g
  obtain ⟨sN, hsN⟩ := G.exists_spin_of_isCharacteristicSet hτG gG hCG
  have hNG : N.IsPresentedBy G :=
    ⟨N, ⟨G, SpatialFramedLink.isIsotopicUnoriented_refl G, τG, ψG, σG, hτG, gG⟩,
      AreOrientedHomeomorphic.refl _⟩
  obtain ⟨L, hL, heven⟩ := IsPresentedBy.exists_even_framings (M := N) G
  obtain ⟨E, τE, ψE₀, σE₀, hLE, hτE, gE₀⟩ := (hL hNG).exists_gluing
  have hEeven : ∀ i, Even (E.linkingMatrix i i) := fun i => by
    obtain ⟨e', sg, hs⟩ := hLE.exists_linkingMatrix_eq
    obtain ⟨k, rfl⟩ := e'.surjective i
    rw [hs k k, Int.units_mul_self, Units.val_one, one_mul]
    exact heven k
  have hEdet : Odd E.linkingMatrix.det := by
    rwa [← Int.natAbs_odd, ← (hNG.isKirbyEquivalent (M := N)
      ((hL hNG).of_isIsotopicUnoriented hLE)).natAbs_det_eq, Int.natAbs_odd]
  have hsys := gG.isSurgeryExchange.target_tubes
  obtain ⟨D, -, gE, hd, -⟩ := gE₀.exists_general_position hsys
    ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨δ, δ₂, T₀, σT, -, hδ₂, hT₀, GT, hl, hr, -, -, -⟩ :=
    gE.exists_combinedGluing H fun j t => hd (f j) t
  obtain ⟨CE, hCE, hparE⟩ := E.exists_sublink hτE gE sN
  obtain rfl := hCE.eq_of_odd_det hEdet ((isCharacteristicSet_empty_iff _).2 hEeven)
  let T : SpatialFramedLink :=
    ⟨hT₀.coreLink, Link.tubeVector T₀, hT₀.isOpenTubeFamily.isFraming_tubeVector⟩
  have hτT : T.toLink.HasTubeFramings T₀ T.framingNumber :=
    Link.hasTubeFramings_of_hasPushOffLinking hT₀.isOpenTubeFamily
      fun i => T.hasPushOffLinking_framingNumber i
  have gT : T.toLink.IsSurgeryGluing M.orientation T₀ (φ ∘ D ∘ ψE₀) σT :=
    hT₀.isOpenTubeFamily.isSurgeryGluing_of_isSurgeryExchange GT
  obtain ⟨CT, hCT, hparT⟩ := T.exists_sublink hτT gT s
  suffices h : CT = ∅ by
    subst h
    refine ⟨T, fun i => ?_, T₀, _, σT, hτT, gT, hparT⟩
    simpa [SpatialFramedLink.linkingMatrix] using (isCharacteristicSet_empty_iff _).1 hCT i
  refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
  set ψE := D ∘ ψE₀ with hψE
  have hGx := gG.isSurgeryExchange
  have hEx := gE.isSurgeryExchange
  have hcG := gG.tubes.tubeCores_toSphereThree
  have hcE := gE.tubes.tubeCores_toSphereThree
  have hET : E.toLink.image ⊆ T.toLink.image := fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨Fin.castAdd n i, t, ?_⟩
    show T₀ (Fin.castAdd n i) (t, 0) = _
    rw [hl, squeeze_zero]
    exact gE.tubes.core i t
  have hTclosed : IsClosed T.toLink.image := by
    have := T.toLink.isClosed_sphereImage.preimage continuous_toSphereThree
    rwa [Link.sphereImage, preimage_image_eq _ toSphereThree_injective] at this
  have hsph : ∀ {L : Link} {x}, x ∉ L.image → toSphereThree x ∉ L.sphereImage :=
    fun hx ⟨y, hy, h⟩ => hx (toSphereThree_injective h ▸ hy)
  have hψEat : ∀ x ∉ E.toLink.image, ContinuousAt (ψE ∘ toSphereThree) x := fun x hx =>
    ((hEx.isLocalDiffeomorphAt _ (hcE ▸ hsph hx)).contMDiffAt.continuousAt).comp
      continuous_toSphereThree.continuousAt
  -- the part of space carried into the exterior of `G`
  set V : Set N.carrier := (tubeCores σG)ᶜ ∩ {ψG northPole}ᶜ with hV
  set U : Set (EuclideanSpace ℝ (Fin 3)) := T.toLink.imageᶜ ∩ (ψE ∘ toSphereThree) ⁻¹' V with hUdef
  have hVo : IsOpen V := hsys.isOpen_compl_tubeCores.inter isClosed_singleton.isOpen_compl
  have hU : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (fun x hx => (hψEat x fun h => hx (hET h)).continuousWithinAt) hTclosed.isOpen_compl hVo
  set k := invFunOn ψG (tubeCores fun i p => toSphereThree (τG i p))ᶜ with hk
  set gm : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    ofSphereThree ∘ k ∘ ψE ∘ toSphereThree with hgm
  have hspec : ∀ x ∈ U, toSphereThree (gm x) = k (ψE (toSphereThree x)) ∧
      k (ψE (toSphereThree x)) ∉ G.toLink.sphereImage ∧
      ψG (k (ψE (toSphereThree x))) = ψE (toSphereThree x) := fun x hx => by
    obtain ⟨h1, h2⟩ := hGx.invFunOn_spec hx.2.1
    refine ⟨toSphereThree_ofSphereThree fun h => hx.2.2 ?_, hcG ▸ h1, h2⟩
    exact h2.symm.trans (congrArg ψG h)
  have hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ gm x := fun x hx => by
    have h1 : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree y := fun y =>
      isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
        toSphereThree_injective.injOn
        (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ _)
    have h2 := ((h1 x).comp _ _ (hEx.isLocalDiffeomorphAt _ (hcE ▸ hsph fun h => hx.1 (hET h)))).comp
      _ _ (hGx.isLocalDiffeomorphAt_invFunOn hx.2.1)
    have hne : k (ψE (toSphereThree x)) ≠ northPole := fun h =>
      hx.2.2 ((hspec x hx).2.2.symm.trans (congrArg ψG h))
    have hc : ContinuousAt gm x :=
      (continuousOn_ofSphereThree.continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds hne)).comp (f := k ∘ ψE ∘ toSphereThree)
          h2.contMDiffAt.continuousAt
    refine (h1 (gm x)).of_comp hc (h2.congr_of_eventuallyEq ?_)
    filter_upwards [hU.mem_nhds hx] with y hy using (hspec y hy).1
  have hg : ContDiffOn ℝ ∞ gm U := fun x hx =>
    (contMDiffAt_iff_contDiffAt.1 (hloc x hx).contMDiffAt).contDiffWithinAt
  have hg' : ∀ x ∈ U, Injective (fderiv ℝ gm x) := fun x hx => by
    have := (bijective_differential (hloc x hx) (by simp)).1
    rwa [differential, mfderiv_eq_fderiv] at this
  have hinj : InjOn gm U := fun x hx y hy h => by
    have h' := congrArg (ψG ∘ toSphereThree) h
    simp only [Function.comp_apply, (hspec x hx).1, (hspec x hx).2.2, (hspec y hy).1, (hspec y hy).2.2] at h'
    exact toSphereThree_injective (gE.exterior_injective (hsph fun h => hx.1 (hET h))
      (hsph fun h => hy.1 (hET h)) h')
  have hgG : ∀ x ∈ U, gm x ∉ G.toLink.image := fun x hx h =>
    (hspec x hx).2.1 ⟨_, h, (hspec x hx).1⟩
  have hψ : EqOn ((ψ ∘ toSphereThree) ∘ gm) ((φ ∘ D ∘ ψE₀) ∘ toSphereThree) U := fun x hx => by
    simp only [Function.comp_apply, (hspec x hx).1]
    rw [← hφ _ (hspec x hx).2.1, (hspec x hx).2.2]
    rfl
  have hψN : EqOn ((ψG ∘ toSphereThree) ∘ gm) (ψE ∘ toSphereThree) U := fun x hx => by
    simp only [Function.comp_apply, (hspec x hx).1, (hspec x hx).2.2]
  have hd₁ : ∀ {P : ClosedOrientedManifold 3} {L : Link} {τ' : Fin L.numComponents → ℝ × ℂ → _}
      {ψ' : SphereThree → P.carrier} {σ'}, L.IsSurgeryGluing P.orientation τ' ψ' σ' →
      ∀ y ∉ L.image,
        MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ' ∘ toSphereThree) y :=
    fun g' y hy => ((g'.exterior_localDiffeomorph _ (hsph hy)).mdifferentiableAt (by simp)).comp _
      ((contMDiff_toSphereThree y).mdifferentiableAt (by simp))
  have hFG : F.toLink.image ⊆ G.toLink.image := fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨e i, t, congrFun (he i).1 t⟩
  -- the points coming from the cores of `F` form a closed set off `T`
  set kE := invFunOn ψE (tubeCores fun i p => toSphereThree (τE i p))ᶜ with hkE
  set Z : Set (EuclideanSpace ℝ (Fin 3)) :=
    (ofSphereThree ∘ kE) '' tubeCores (fun i => σG (e i)) with hZ
  have hback : ∀ a t, ∃ x ∉ E.toLink.image, ψE (toSphereThree x) = σG a (t, 0) ∧
      kE (σG a (t, 0)) = toSphereThree x := fun a t => by
    obtain ⟨x, hx, h⟩ := hd a t
    refine ⟨x, hx, h, ?_⟩
    rw [← h]
    exact hEx.injOn.leftInvOn_invFunOn (hcE ▸ hsph hx)
  have hσe : IsTubeSystem fun i => σG (e i) :=
    ⟨fun i => hsys.isLocalDiffeomorph (e i), fun i => hsys.periodic (e i), fun i i' p q h =>
      ⟨e.injective (hsys.eq_imp _ _ p q h).1, (hsys.eq_imp _ _ p q h).2⟩⟩
  have hZc : IsCompact Z := by
    refine hσe.isCompact_tubeCores.image_of_continuousOn fun y hy => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx, hxy, hkx⟩ := hback (e i) t
    have hne : kE (σG (e i) (t, 0)) ∈ ({northPole}ᶜ : Set SphereThree) := by
      rw [hkx]; exact toSphereThree_ne_northPole x
    refine ((continuousOn_ofSphereThree.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds
      hne)).comp (f := kE)
      (hEx.isLocalDiffeomorphAt_invFunOn ?_).contMDiffAt.continuousAt).continuousWithinAt
    show σG (e i) (t, 0) ∉ _
    rw [← hxy]
    exact hEx.notMem_tubeCores (hcE ▸ hsph hx)
  have hZT : tubeCores T₀ ⊆ Zᶜ := by
    rintro x hxT ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨x', hx', hxy, hkx⟩ := hback (e i) t
    obtain ⟨a, u, h⟩ := mem_iUnion.1 hxT
    simp only [Function.comp_apply, hkx, ofSphereThree_toSphereThree] at h
    induction a using Fin.addCases with
    | left l =>
      rw [hl, squeeze_zero, gE.tubes.core] at h
      exact hx' (h ▸ mem_iUnion.2 ⟨l, u, rfl⟩)
    | right l =>
      have h' := hr l (u, 0)
      rw [h, hxy, squeeze_zero] at h'
      exact ((hf (f l)).1 ⟨l, rfl⟩) ⟨i, (hsys.eq_imp _ _ _ _ h').1⟩
  -- two circles of a disc of the tube, one of which misses the point of `ψG northPole`
  obtain ⟨d, hd0, hdU⟩ := hT₀.exists_shrink_subset hZc.isClosed.isOpen_compl hZT
  have hc₁ : IsCompact (range fun u => T₀ j (0, squeeze d (unitPoint u))) :=
    (Periodic.compact_of_continuous (fun u => by simp [unitPoint_add_one]) one_ne_zero
      ((hT₀.contDiff j).continuous.comp (continuous_const.prodMk
        ((OpenPartialHomeomorph.contDiff_univBall (n := 0)).continuous.comp contDiff_unitPoint.continuous))))
  have hc₁T : tubeCores T₀ ⊆ (range fun u => T₀ j (0, squeeze d (unitPoint u)))ᶜ := by
    rintro x hx ⟨u, rfl⟩
    exact Circle.coe_ne_zero _ (squeeze_injective ((hT₀.mem_tubeCores_iff.1 hx).trans
      (squeeze_zero d).symm))
  obtain ⟨d', hd0', hdU'⟩ := hT₀.exists_shrink_subset
    (hZc.isClosed.isOpen_compl.inter hc₁.isClosed.isOpen_compl)
    (subset_inter hZT hc₁T)
  have hgood : ∃ d'' > 0, ∀ u, T₀ j (0, squeeze d'' (unitPoint u)) ∈ U := by
    have hmem : ∀ d'' > 0, (∀ u, T₀ j (0, squeeze d'' (unitPoint u)) ∉ Z) →
        (∀ u, ψE (toSphereThree (T₀ j (0, squeeze d'' (unitPoint u)))) ≠ ψG northPole) →
        ∀ u, T₀ j (0, squeeze d'' (unitPoint u)) ∈ U := by
      intro d'' _ hz hP u
      set x := T₀ j (0, squeeze d'' (unitPoint u))
      have hxT : x ∉ T.toLink.image := fun h => by
        obtain ⟨a, t, h'⟩ := mem_iUnion.1 h
        exact Circle.coe_ne_zero _ (squeeze_injective
          ((hT₀.eq_imp a j _ _ h').2.1.symm.trans (squeeze_zero d'').symm))
      refine ⟨hxT, fun hm => ?_, hP u⟩
      obtain ⟨a, t, h⟩ := mem_iUnion.1 hm
      have hxE : toSphereThree x ∉ E.toLink.sphereImage := hsph fun h => hxT (hET h)
      obtain ⟨x', hx', hxy, hkx⟩ := hback a t
      have hxx : x' = x := toSphereThree_injective
        (gE.exterior_injective (hsph hx') hxE (hxy.trans h))
      subst hxx
      by_cases ha : a ∈ range e
      · obtain ⟨i, rfl⟩ := ha
        exact hz u ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, by simp [hkx, ofSphereThree_toSphereThree, x]⟩
      · obtain ⟨l, rfl⟩ := (hf a).2 ha
        refine hxT (mem_iUnion.2 ⟨Fin.natAdd _ l, t, toSphereThree_injective
          (gE.exterior_injective (hsph fun hh => ?_) hxE ?_)⟩)
        · obtain ⟨i', t', h'⟩ := mem_iUnion.1 hh
          have h'' : T₀ (Fin.castAdd n i') (t', 0) = T₀ (Fin.natAdd _ l) (t, 0) := by
            rw [hl, squeeze_zero]
            exact (gE.tubes.core i' t').trans h'
          have := congrArg Fin.val (hT₀.eq_imp _ _ _ _ h'').1
          simp at this
          omega
        · have := hr l (t, 0)
          rw [squeeze_zero] at this
          exact this.trans h
    by_cases h : ∀ u, ψE (toSphereThree (T₀ j (0, squeeze d (unitPoint u)))) ≠ ψG northPole
    · exact ⟨d, hd0, hmem d hd0 (fun u => hdU j (0, _)) h⟩
    obtain ⟨u₀, hu₀⟩ := not_forall_not.1 h
    refine ⟨d', hd0', hmem d' hd0' (fun u => (hdU' j (0, _)).1) fun u hu => ?_⟩
    have hout : ∀ r : ℝ, ∀ v, toSphereThree (T₀ j (0, squeeze r (unitPoint v))) ∉
        E.toLink.sphereImage := fun r v => hsph fun hh => by
      obtain ⟨a, t, h'⟩ := mem_iUnion.1 (hET hh)
      exact Circle.coe_ne_zero _ (squeeze_injective
        ((hT₀.eq_imp a j _ _ h').2.1.symm.trans (squeeze_zero r).symm))
    exact (hdU' j (0, _)).2 ⟨u₀, toSphereThree_injective
      (gE.exterior_injective (hout d u₀) (hout d' u) (hu₀.trans hu.symm))⟩
  obtain ⟨d'', hd'', hcirc⟩ := hgood
  have hT₁ := hτT.1.shrink (δ := fun _ => d'') fun _ => hd''
  obtain ⟨K, i, hK⟩ := hT₁.exists_meridianKnot j
  have hKU : ∀ t, K.curve i t ∈ U := fun t => by rw [hK]; exact hcirc t
  obtain ⟨γ, hγ⟩ := SpatialFramedLink.exists_isFrameCurve gT K i fun t h => (hKU t).1 h
  obtain ⟨γN, hγN⟩ := SpatialFramedLink.exists_isFrameCurve gE K i fun t h => (hKU t).1 (hET h)
  have hsum := hpar.sum_eq_zero_of_transport he hsN hparT hparE K i hU hKU hg hg' hinj
    (fun x hx => hx.1) (fun x hx h => hx.1 (hET h)) hgG hψ hψN
    (fun x hx => hd₁ g _ fun h => hgG x hx (hFG h)) (fun x hx => hd₁ gG _ (hgG x hx)) hγ hγN
    (lk := fun a => Canon.linkingNumber (hT₁.areDisjointLoops_tubeMeridian j a)) fun a => by
      obtain ⟨z, hz⟩ := (hT₁.areDisjointLoops_tubeMeridian j a).exists_int_gaussLinkingIntegral
      rw [Canon.linkingNumber, hK, hz, round_intCast]
  simp [hT₁.intCast_linkingNumber_tubeMeridian, Finset.sum_ite_eq', hj] at hsum

end ClosedOrientedManifold

end Canon

end
