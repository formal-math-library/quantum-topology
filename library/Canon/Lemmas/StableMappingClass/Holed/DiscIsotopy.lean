/-
Isotopies and diffeomorphisms carried by the plane about a filling disc.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.FamilyIsotopy
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelDet
import Canon.Lemmas.StableMappingClass.Gluing.DefiningFunction
import Canon.Lemmas.StableMappingClass.Holed.Filling

/-!
# Isotopies carried by the disc of a filling

Compactly supported isotopies of the plane carried into the filled surface by the parametrisation
of the plane about the disc, and diffeomorphisms of the filled surface restricted to the surface.

## Main results

* `StableMappingClass.DiscFilling.exists_isotopy_implant`: the isotopy of a supported family.
* `StableMappingClass.DiscFilling.det_fderiv_pos`: diffeomorphisms fixing the centre read in the
  plane have positive Jacobian determinant there.
* `StableMappingClass.DiscFilling.exists_extend_eq`: diffeomorphisms which are the identity near
  the image of the boundary and on the disc are extensions.
-/

open Set Function Metric Topology Filter Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.DiscFilling

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'} (Φ : DiscFilling o o')

/-- The parametrisation of the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_disc (z : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ Φ.disc z :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => Φ.contMDiff_disc y) (Φ.bijective_mfderiv_disc z)

/-- The image of an open set of the plane is open. -/
theorem isOpen_disc_image {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) :
    IsOpen (Φ.disc '' U) :=
  isOpen_image_of_isLocalDiffeomorphAt hU fun z _ => Φ.isLocalDiffeomorphAt_disc z

/-- The image of the plane is open. -/
theorem isOpen_range_disc : IsOpen (range Φ.disc) := by
  rw [← image_univ]
  exact Φ.isOpen_disc_image isOpen_univ

/-- The inverse of the parametrisation is smooth on the image of the plane. -/
theorem contMDiffAt_invFun_disc {y : S'} (hy : y ∈ range Φ.disc) :
    ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (invFunOn Φ.disc univ) y := by
  obtain ⟨z, rfl⟩ := hy
  exact (isLocalDiffeomorphAt_invFunOn isOpen_univ Φ.injective_disc.injOn (mem_univ z)
    (Φ.isLocalDiffeomorphAt_disc z)).contMDiffAt

/-- The defining property of the inverse of the parametrisation. -/
theorem disc_invFun {y : S'} (hy : y ∈ range Φ.disc) :
    Φ.disc (invFunOn Φ.disc univ y) = y := by
  obtain ⟨z, rfl⟩ := hy
  rw [Φ.injective_disc.injOn.leftInvOn_invFunOn (mem_univ z)]

/-- The plane misses the boundary. -/
theorem disc_notMem_boundary (z : EuclideanSpace ℝ (Fin 2)) :
    Φ.disc z ∉ (𝓡∂ 2).boundary S' := fun h =>
  ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 h (Φ.interior_disc z)

/-- The centre is an interior point. -/
theorem isInteriorPoint_centre : (𝓡∂ 2).IsInteriorPoint Φ.centre := Φ.interior_disc 0

/-- The filled surface is more than the open disc. -/
theorem nonempty (Φ : DiscFilling o o') : Nonempty S := by
  have h : Φ.disc (EuclideanSpace.single 0 2) ∈ range Φ.map := by
    rw [Φ.range_map]
    rintro ⟨z, hz, hze⟩
    rw [Φ.injective_disc hze] at hz
    norm_num at hz
  obtain ⟨x, -⟩ := h
  exact ⟨x⟩

variable [T2Space S']

/-- **The isotopy of a supported family of the plane**, carried by the parametrisation. -/
theorem exists_isotopy_implant {Θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {O : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsSupportedFamily O Θ) :
    ∃ P : ℝ → Surface.diffeoGroup o' (∅ : Set S'),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S' => (P w.1 : S' ≃ₜ S') w.2) ∧
      P 0 = 1 ∧ (∀ t z, (P t : S' ≃ₜ S') (Φ.disc z) = Φ.disc (Θ t z)) ∧
      ∀ t, ∀ y ∉ Φ.disc '' O, (P t : S' ≃ₜ S') y = y := by
  have : IsManifold (𝓡∂ 2) 1 S' := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hinj : InjOn Φ.disc univ := Φ.injective_disc.injOn
  have hq : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ Φ.disc z := fun z _ => Φ.isLocalDiffeomorphAt_disc z
  have hsm : ∀ {A}, IsSupportedFamily O A → ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun w : ℝ × S' => implantOn Φ.disc univ (A w.1) w.2) := fun {A} hA => by
    obtain ⟨-, -, -, C, hC, -, hid⟩ := id hA
    exact contMDiff_implantOn (h := uncurry A) isOpen_univ hq hinj hC (subset_univ C) hA.1 hid
      fun _ _ _ => mem_univ _
  have hcomp : ∀ {A B : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (t : ℝ),
      (∀ z, A t (B t z) = z) → ∀ y,
      implantOn Φ.disc univ (A t) (implantOn Φ.disc univ (B t) y) = y := by
    intro A B t hAB y
    by_cases hy : y ∈ Φ.disc '' univ
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [implantOn_apply hinj _ hz, implantOn_apply hinj _ (mem_univ _), hAB]
    · rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  let Dt : ℝ → S' ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S' := fun t =>
    { toFun := implantOn Φ.disc univ (Θ t)
      invFun := implantOn Φ.disc univ (Θ' t)
      left_inv := hcomp t fun z => (hinv t z).1
      right_inv := hcomp t fun z => (hinv t z).2
      contMDiff_toFun := (hsm hΘ).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hsm hΘ').comp (contMDiff_const.prodMk contMDiff_id) }
  have h0 : implantOn Φ.disc univ (Θ 0) = id := funext fun y => by
    rw [show Θ 0 = fun z => z from funext hΘ.2.1, implantOn_id hinj]
    rfl
  have hpres : ∀ t, o'.Preserves o' (Dt t) :=
    Manifold.Orientation.preserves_of_family o' (F := fun t => implantOn Φ.disc univ (Θ t))
      (hsm hΘ)
      (fun t p => (((Dt t).isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
          (by simp)).bijective)
      (by rw [h0]; exact Manifold.Orientation.Preserves.id o')
  have hfix : ∀ t, ∀ y ∉ Φ.disc '' O, implantOn Φ.disc univ (Θ t) y = y := fun t y hy =>
    implantOn_of_notMem_image hinj (fun _ hz => hΘ.eq_of_notMem t hz) hy
  have hmem : ∀ t, (Dt t).toHomeomorph ∈ Surface.diffeoGroup o' (∅ : Set S') := fun t =>
    ⟨⟨⟨(Dt t).contMDiff, (Dt t).symm.contMDiff, hpres t⟩, fun b hb => hfix t b
      (fun ⟨z, _, hz⟩ => Φ.disc_notMem_boundary z (hz.symm ▸ hb))⟩, image_empty _⟩
  exact ⟨fun t => ⟨_, hmem t⟩, hsm hΘ, Subtype.ext (Homeomorph.ext (congrFun h0)),
    fun t z => implantOn_apply hinj _ (mem_univ z), hfix⟩

omit [T2Space S'] in
/-- A diffeomorphism which fixes the centre and near it reads as `g` in the plane has positive
Jacobian determinant at the centre. -/
theorem det_fderiv_pos (F : Surface.diffeoGroup o' (∅ : Set S'))
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : DifferentiableAt ℝ g 0)
    (hg0 : g 0 = 0) (h : ∀ᶠ z in 𝓝 0, Φ.disc (g z) = (F : S' ≃ₜ S') (Φ.disc z)) :
    0 < (fderiv ℝ g 0).det := by
  have : IsManifold (𝓡∂ 2) 1 S' := IsManifold.of_le (n := ∞) (by simp)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
  set oE := Manifold.Orientation.ofModel (𝓡 2) w
  obtain ⟨o'', hD, hF⟩ : ∃ o'' : Manifold.Orientation (𝓡∂ 2) S',
      oE.PreservesAt o'' Φ.disc 0 ∧ o''.PreservesAt o'' (F : S' ≃ₜ S') (Φ.disc 0) := by
    rcases Manifold.Orientation.preservesAt_or_neg oE o' (Φ.bijective_mfderiv_disc 0) with h | h
    · exact ⟨o', h, F.2.1.1.2.2 _⟩
    · exact ⟨-o', h, Manifold.Orientation.preservesAt_neg_neg_iff.2 (F.2.1.1.2.2 _)⟩
  have hDd : ∀ z, MDifferentiableAt (𝓡 2) (𝓡∂ 2) Φ.disc z := fun z =>
    (Φ.contMDiff_disc z).mdifferentiableAt (by simp)
  have h1 : oE.PreservesAt o'' ((F : S' ≃ₜ S') ∘ Φ.disc) 0 :=
    hF.comp hD ((Surface.contMDiff_of_mem_diffeoGroup F.2 _).mdifferentiableAt (by simp)) (hDd 0)
  have h2 : oE.PreservesAt o'' (Φ.disc ∘ g) 0 := h1.congr_of_eventuallyEq (by
    filter_upwards [h] with z hz using hz.symm)
  obtain ⟨hloc⟩ : Nonempty (IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ Φ.disc 0) :=
    ⟨Φ.isLocalDiffeomorphAt_disc 0⟩
  have hli : o''.PreservesAt oE hloc.localInverse (Φ.disc 0) :=
    Manifold.Orientation.PreservesAt.of_comp_right hD
      ((oE.preservesAt_id 0).congr_of_eventuallyEq hloc.localInverse_eventuallyEq_left.symm)
      (hloc.localInverse_contMDiffAt.mdifferentiableAt (by simp)) (hDd 0)
  have hgd : MDifferentiableAt (𝓡 2) (𝓡 2) g 0 := hg.mdifferentiableAt
  refine Orientation.det_pos_of_preservesAt_ofModel (w := w)
    (Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      (Manifold.Orientation.PreservesAt.comp (f := Φ.disc ∘ g) (g := hloc.localInverse)
        (by rwa [comp_apply, hg0]) h2
        (by
          rw [comp_apply, hg0]
          exact hloc.localInverse_contMDiffAt.mdifferentiableAt (by simp))
        ((hDd (g 0)).comp 0 hgd)) ?_)
  have h0 : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg0] using hg.continuousAt.tendsto
  exact h0.eventually hloc.localInverse_eventuallyEq_left

variable [CompactSpace S]

/-- **Diffeomorphisms which are extensions**: those which are the identity near the image of the
boundary and off the image of the surface. -/
theorem exists_extend_eq (F : Surface.diffeoGroup o' (∅ : Set S'))
    (hb : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ y in 𝓝 (Φ.map b), (F : S' ≃ₜ S') y = y)
    (hout : ∀ y ∉ range Φ.map, (F : S' ≃ₜ S') y = y) :
    ∃ k : nearFixing o, Φ.extend k = F := by
  have := Φ.nonempty
  have hinv := contMDiffOn_invFun Φ.contMDiff_map Φ.injective_map Φ.bijective_mfderiv_map
  have hout' : ∀ y ∉ range Φ.map, (F : S' ≃ₜ S').symm y = y := fun y hy =>
    (F : S' ≃ₜ S').symm_apply_eq.2 (hout y hy).symm
  set r : S → S := fun x => invFun Φ.map ((F : S' ≃ₜ S') (Φ.map x)) with hr
  set r' : S → S := fun x => invFun Φ.map ((F : S' ≃ₜ S').symm (Φ.map x)) with hr'
  have hkeep : ∀ x, (F : S' ≃ₜ S') (Φ.map x) ∈ range Φ.map := fun x =>
    by_contra fun h => h ⟨x, ((F : S' ≃ₜ S').injective (hout _ h)).symm⟩
  have hkeep' : ∀ x, (F : S' ≃ₜ S').symm (Φ.map x) ∈ range Φ.map := fun x =>
    by_contra fun h => h ⟨x, ((F : S' ≃ₜ S').symm.injective (hout' _ h)).symm⟩
  have h1 : ∀ x, Φ.map (r x) = (F : S' ≃ₜ S') (Φ.map x) := fun x => invFun_eq (hkeep x)
  have h1' : ∀ x, Φ.map (r' x) = (F : S' ≃ₜ S').symm (Φ.map x) := fun x => invFun_eq (hkeep' x)
  let D : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
    { toFun := r
      invFun := r'
      left_inv := fun x => Φ.injective_map (by rw [h1', h1, Homeomorph.symm_apply_apply])
      right_inv := fun x => Φ.injective_map (by rw [h1, h1', Homeomorph.apply_symm_apply])
      contMDiff_toFun := hinv.comp_contMDiff
        ((Surface.contMDiff_of_mem_diffeoGroup F.2).comp Φ.contMDiff_map) hkeep
      contMDiff_invFun := hinv.comp_contMDiff
        ((Surface.contMDiff_symm_of_mem_diffeoGroup F.2).comp Φ.contMDiff_map) hkeep' }
  have hnear : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, r x = x := fun b hb' => by
    filter_upwards [Φ.contMDiff_map.continuous.continuousAt.preimage_mem_nhds (hb b hb')] with x hx
    exact Φ.injective_map ((h1 x).trans hx)
  have hpres : o.Preserves o r := fun x => by
    by_cases hx : x ∈ (𝓡∂ 2).boundary S
    · exact (o.preservesAt_id x).congr_of_eventuallyEq (Filter.EventuallyEq.symm (hnear x hx))
    have hint : (𝓡∂ 2).IsInteriorPoint (r x) := by
      by_contra h
      have hm : r x ∈ (𝓡∂ 2).boundary S :=
        ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 h
      have : r x = x := D.injective ((hnear _ hm).self_of_nhds)
      exact hx (this ▸ hm)
    have hloc := isLocalDiffeomorphAt_of_interior Φ.contMDiff_map Φ.bijective_mfderiv_map hint
    have hmd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) Φ.map (r x) :=
      (Φ.contMDiff_map _).mdifferentiableAt (by simp)
    have hψ := hloc.localInverse_contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
    have h3 : o'.PreservesAt o hloc.localInverse (Φ.map (r x)) :=
      Manifold.Orientation.PreservesAt.of_comp_right (Φ.preserves (r x))
        ((o.preservesAt_id (r x)).congr_of_eventuallyEq hloc.localInverse_eventuallyEq_left.symm)
        hψ hmd
    have hFd := (Surface.contMDiff_of_mem_diffeoGroup F.2 (Φ.map x)).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hmx : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) Φ.map x :=
      (Φ.contMDiff_map _).mdifferentiableAt (by simp)
    rw [h1 x] at h3 hψ
    refine (Manifold.Orientation.PreservesAt.comp (f := (F : S' ≃ₜ S') ∘ Φ.map)
      (g := hloc.localInverse) h3 ((F.2.1.1.2.2 (Φ.map x)).comp (Φ.preserves x) hFd hmx) hψ
      (hFd.comp x hmx)).congr_of_eventuallyEq ?_
    filter_upwards [(D.continuous.continuousAt (x := x)).eventually
      hloc.localInverse_eventuallyEq_left] with z hz
    show hloc.localInverse ((F : S' ≃ₜ S') (Φ.map z)) = r z
    rw [← h1 z]
    exact hz
  refine ⟨⟨D.toHomeomorph, ⟨⟨⟨D.contMDiff, D.symm.contMDiff, hpres⟩,
    fun b hb' => (hnear b hb').self_of_nhds⟩, image_empty _⟩, hnear⟩, ?_⟩
  refine Subtype.ext (Homeomorph.ext fun y => ?_)
  by_cases hy : y ∈ range Φ.map
  · obtain ⟨x, rfl⟩ := hy
    exact (Φ.extend_map _ x).trans (h1 x)
  · exact (Φ.extend_of_notMem _ hy).trans (hout y hy).symm

end StableMappingClass.DiscFilling
