/-
The mapping classes of a surface less a disc as the group of two discs.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryTwist
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Realisation
import Canon.Lemmas.StableMappingClass.FreeModel.RibbonEdges
import Canon.Lemmas.StableMappingClass.Holed.Proofs.Iso
import Canon.Lemmas.StableMappingClass.Holed.Proofs.PushTrack
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.PointedAction
import Canon.Lemmas.StableMappingClass.Recon.Bundle.DiscExponent
import Canon.Lemmas.StableMappingClass.Recon.Bundle.DiscMarking

/-!
# A surface less a disc and the group of two discs

A surface with one circle, marked at a point of it, less a disc inside has as mapping classes
the group of two discs with exponents given by the form, in such a way that filling the disc is
forgetting it and the extensions move some path from the base point to the centre by the loop
which is the push of the pair.

## Main results

* `StableMappingClass.Recon.exists_discPairEquiv`: the isomorphism with the path.
-/

open Set Function Metric Topology
open FundamentalGroup (circleLoop fromPath toPath fundamentalGroupMulEquivOfPath mapOfEq)
open Surface (surfaceRelator)
open StableMappingClass.Kappa (DiscPair formGroup toDisc forgetHom pushPart forget incl)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {S₂ : Type} [TopologicalSpace S₂] [T2Space S₂] [CompactSpace S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} (Φ : DiscFilling o₂ o)

omit [CompactSpace S] [T2Space S₂] in
/-- A curve in the image of the boundary comes from one on the boundary. -/
theorem exists_boundaryLift (f : C(Circle, S))
    (hf : range f ⊆ Φ.map '' (𝓡∂ 2).boundary S₂) :
    ∃ f' : C(Circle, S₂), (∀ z, Φ.map (f' z) = f z) ∧ range f' ⊆ (𝓡∂ 2).boundary S₂ := by
  choose a ha hfa using fun z => hf (mem_range_self z)
  refine ⟨⟨a, ?_⟩, hfa, range_subset_iff.2 ha⟩
  rw [Φ.isClosedEmbedding_map.isInducing.continuous_iff,
    show Φ.map ∘ a = f from funext hfa]
  exact f.continuous

omit [T2Space S] [CompactSpace S] [T2Space S₂] in
/-- An extension moves the image of a class by moving the class. -/
theorem mapClass_extend [T2Space S] (k : nearFixing o₂) {a b : S₂}
    (ha : (k : S₂ ≃ₜ S₂) a = a) (hb : (k : S₂ ≃ₜ S₂) b = b)
    (ha' : (Φ.extend k : S ≃ₜ S) (Φ.map a) = Φ.map a)
    (hb' : (Φ.extend k : S ≃ₜ S) (Φ.map b) = Φ.map b) (P : Path.Homotopic.Quotient a b) :
    mapClass ((Φ.extend k : S ≃ₜ S) : C(S, S)) ha' hb' (mapClass Φ.mapC rfl rfl P) =
      mapClass Φ.mapC rfl rfl (mapClass ((k : S₂ ≃ₜ S₂) : C(S₂, S₂)) ha hb P) := by
  induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Φ.extend_map k (p t)))

omit [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] in
/-- Carrying back along a path is carrying along the reversed path. -/
theorem mulEquivOfPath_symm {x y : S} (η : Path x y) (z : FundamentalGroup S y) :
    (fundamentalGroupMulEquivOfPath η).symm z = fundamentalGroupMulEquivOfPath η.symm z := by
  rw [MulEquiv.symm_apply_eq]
  have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply η.symm z
  rw [Path.symm_symm] at h
  exact h.symm

/-- Powers inverse to each other of an element of infinite order have exponent one or minus
one. -/
theorem eq_or_eq_inv_of_zpow {G : Type*} [Group G] [IsMulTorsionFree G] {R x : G} (hR : R ≠ 1)
    {θ : MulAut G} {m n : ℤ} (hm : θ R = R ^ m) (hn : θ x = R) (hx : x = R ^ n) :
    θ R = R ∨ θ R = R⁻¹ := by
  have h : R ^ (m * n - 1) = 1 := by
    rw [zpow_sub_one, zpow_mul, ← hm, ← map_zpow, ← hx, hn, mul_inv_cancel]
  have h1 : m * n = 1 := by
    by_contra hne
    exact hR ((IsMulTorsionFree.zpow_eq_one_iff_left (by omega)).1 h)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
  · exact Or.inl (by rw [hm, zpow_one])
  · exact Or.inr (by rw [hm, zpow_neg_one])

variable {g : ℕ} {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
  (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
  (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
  (hx₀ : c 1 ∈ (𝓡∂ 2).boundary S)

omit [CompactSpace S] [T2Space S₂] in
include hci hcr in
/-- A marking at the first circle, the circle of the disc the last, and a path in the boundary to
its base point. -/
theorem exists_discHoledMarking (hS₂ : Surface.IsOfType S₂ g 2 0) :
    ∃ (M : HoledMarking (𝓡∂ 2) S₂ g 1) (η : Path (c 1) (Φ.mapC (M.circle 0 1))),
      Φ.map '' range (M.circle (Fin.last 1)) = Φ.disc '' sphere 0 1 ∧
      (𝓡∂ 2).boundary S = Φ.map '' ((𝓡∂ 2).boundary S₂ \ range (M.circle (Fin.last 1))) ∧
      Φ.map '' range (M.circle 0) = range c ∧ ∀ t, η t ∈ range c := by
  have hdisj : Disjoint ((𝓡∂ 2).boundary S) (Φ.disc '' sphere 0 1) :=
    disjoint_left.2 fun y hy ⟨z, _, hz⟩ =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (Φ.interior_disc z) (hz ▸ hy)
  obtain ⟨a, ha, hab⟩ := exists_boundaryLift Φ c (hcr ▸ Φ.boundary_subset)
  have hcP : range (Φ.disc ∘ Surface.circlePlane) = Φ.disc '' sphere 0 1 := by
    rw [range_comp, Surface.range_circlePlane]
  obtain ⟨b, hb, hbb⟩ := exists_boundaryLift Φ
    ⟨Φ.disc ∘ Surface.circlePlane, Φ.contMDiff_disc.continuous.comp Surface.continuous_circlePlane⟩
    (hcP.trans_subset (subset_union_right.trans Φ.image_boundary.ge))
  have hai : Φ.map '' range a = range c := by
    rw [← range_comp]
    exact congrArg range (funext ha)
  have hbi : Φ.map '' range b = Φ.disc '' sphere 0 1 := by
    rw [← range_comp, ← hcP]
    exact congrArg range (funext hb)
  have hd : Disjoint (range a) (range b) := disjoint_left.2 fun y hy hy' =>
    disjoint_left.1 hdisj (hcr ▸ hai ▸ mem_image_of_mem _ hy) (hbi ▸ mem_image_of_mem _ hy')
  have hu : range a ∪ range b = (𝓡∂ 2).boundary S₂ :=
    Φ.injective_map.image_injective (by rw [image_union, hai, hbi, hcr, Φ.image_boundary])
  obtain ⟨M, hM⟩ := HoledMarking.exists_marking (h := g) (p := 1) hS₂ ![a, b]
    (Fin.forall_fin_two.2
      ⟨fun z w h => hci ((ha z).symm.trans ((congrArg Φ.map h).trans (ha w))),
        fun z w h => Surface.injective_circlePlane
          (Φ.injective_disc ((hb z).symm.trans ((congrArg Φ.map h).trans (hb w))))⟩)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd
      · exact hd.symm
      · exact absurd rfl hij)
    (Eq.trans (Set.ext fun y => by simp [Fin.exists_fin_two]) hu)
  have h0 : range (M.circle 0) = range a := hM 0
  have h1 : range (M.circle (Fin.last 1)) = range b := hM 1
  obtain ⟨z, hz⟩ : Φ.map (M.circle 0 1) ∈ range c :=
    hai ▸ h0 ▸ mem_image_of_mem _ (mem_range_self 1)
  refine ⟨M, ((PathConnectedSpace.somePath (1 : Circle) z).map c.continuous).cast rfl hz.symm,
    h1 ▸ hbi, ?_, h0 ▸ hai, fun t => mem_range_self _⟩
  rw [image_sdiff Φ.injective_map, Φ.image_boundary, h1, hbi, union_sdiff_right,
    hdisj.sdiff_eq_left]

omit [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
include hci hμ in
/-- Two markings of a circle differ by an automorphism keeping the word up to direction. -/
theorem mul_aut_surfaceRelator (hg : 0 < g) {x : S} (η : Path (c 1) x)
    (hη : ∀ t, η t ∈ range c) (N : FundamentalGroup S x ≃* FreeGroup (Fin g ⊕ Fin g))
    {c' : C(Circle, S)} (hci' : Injective c') (hx : c' 1 = x) (hrc : range c' = range c)
    (hN : N (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c').cast hx.symm hx.symm))) =
      (surfaceRelator g)⁻¹) :
    ((N.symm.trans ((fundamentalGroupMulEquivOfPath η).symm.trans μ) : MulAut _))
        (surfaceRelator g) = surfaceRelator g ∨
      ((N.symm.trans ((fundamentalGroupMulEquivOfPath η).symm.trans μ) : MulAut _))
        (surfaceRelator g) = (surfaceRelator g)⁻¹ := by
  subst hx
  obtain ⟨a, ha⟩ := exists_zpow_circleLoop_of_range_subset hci rfl
    ((η.trans (circleLoop c')).trans η.symm) fun t => by
      have hrange : range ((η.trans (circleLoop c')).trans η.symm) ⊆ range c := by
        simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
        exact ⟨⟨hη, fun t => hrc ▸ mem_range_self _⟩, hη⟩
      exact hrange (mem_range_self t)
  obtain ⟨b, hb⟩ := exists_zpow_circleLoop_of_range_subset hci' rfl
    (η.symm.trans ((circleLoop c).trans η)) fun t => by
      have hrange : range (η.symm.trans ((circleLoop c).trans η)) ⊆ range c' := by
        simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff, hrc]
        exact ⟨hη, fun t => mem_range_self _, hη⟩
      exact hrange (mem_range_self t)
  simp only [Path.cast_rfl_rfl] at ha hb hN
  set ℓ := fromPath (Path.Homotopic.Quotient.mk (circleLoop c'))
  set r := fromPath (Path.Homotopic.Quotient.mk (circleLoop c))
  set T := fundamentalGroupMulEquivOfPath η
  have hℓ : T.symm ℓ = r ^ a := by
    rw [← ha, mulEquivOfPath_symm]
    show (Path.Homotopic.Quotient.mk η.symm.symm).trans ((Path.Homotopic.Quotient.mk
      (circleLoop c')).trans (Path.Homotopic.Quotient.mk η.symm)) = _
    rw [Path.symm_symm]
    rw [← Path.Homotopic.Quotient.trans_assoc]
    rfl
  have hr : T r = ℓ ^ b := hb ▸ rfl
  have hR : N.symm (surfaceRelator g) = ℓ⁻¹ := by
    rw [← inv_inv (surfaceRelator g), ← hN, map_inv, N.symm_apply_apply]
  refine eq_or_eq_inv_of_zpow (FreeModel.surfaceRelator_ne_one hg) (x := N (T r)) (m := -a)
    (n := -b) ?_ ?_ ?_
  · show μ (T.symm (N.symm (surfaceRelator g))) = _
    rw [hR, map_inv, hℓ, map_inv, map_zpow, hμ, zpow_neg]
  · show μ (T.symm (N.symm (N (T r)))) = _
    rw [N.symm_apply_apply, T.symm_apply_apply, hμ]
  · rw [hr, map_zpow, hN, inv_zpow, zpow_neg]

omit [CompactSpace S] in
include hci hcr hμ in
/-- **The mapping classes of a surface less a disc are the group of two discs.** -/
theorem exists_discPairEquiv (hg : 2 ≤ g) (hS : Surface.IsOfType S g 1 0)
    (hS₂ : Surface.IsOfType S₂ g 2 0) :
    ∃ (ρ : Surface.Mod o₂ (∅ : Set S₂) ≃* formGroup g)
      (P : Path.Homotopic.Quotient (c 1) Φ.centre), ∀ k : nearFixing o₂,
      markedAction (o := o) hx₀ μ (Φ.fill (DiscFilling.classHom o₂ k)) =
          (forgetHom g (toDisc g (ρ (DiscFilling.classHom o₂ k))) : MulAut _) ∧
      mapClass ((Φ.extend k : S ≃ₜ S) : C(S, S)) ((Φ.extend k).2.1.2 _ hx₀)
          (Φ.extend_centre k) P =
        (toPath (μ.symm (pushPart (ρ (DiscFilling.classHom o₂ k) : DiscPair g)))).trans P := by
  obtain ⟨M, η, hlast, hbd, h0, hη⟩ := exists_discHoledMarking Φ hci hcr hS₂
  let N := HoledMarking.fillMarking hlast hS₂ hS hbd
  let μ₁ := (fundamentalGroupMulEquivOfPath η).symm.trans μ
  let N₁ : FundamentalGroup S (Φ.mapC (M.circle 0 1)) ≃* FreeGroup (Fin g ⊕ Fin g) :=
    N.marking.trans (Closing.handleEquiv g).symm
  let θ : MulAut (FreeGroup (Fin g ⊕ Fin g)) := N₁.symm.trans μ₁
  have hθ : θ (surfaceRelator g) = surfaceRelator g ∨
      θ (surfaceRelator g) = (surfaceRelator g)⁻¹ := by
    refine mul_aut_surfaceRelator hci μ hμ (by omega) η hη N₁ (N.injective_circle 0) rfl
      ((range_comp Φ.map (M.circle 0)).trans h0) ?_
    have hc := N.marking_circle 0
    rw [N.arc_zero, Closing.circle_zero, Path.Homotopic.Quotient.refl_trans] at hc
    refine (Closing.handleEquiv g).symm_apply_eq.2 ?_
    rw [map_inv, Closing.handleEquiv_apply]
    refine Eq.trans ?_ hc
    refine congrArg N.marking (congrArg fromPath ?_)
    exact (congrArg (Path.Homotopic.Quotient.trans (toPath _))
      (show (Path.Homotopic.Quotient.refl (N.circle 0 1)).symm = _ from
        congrArg Path.Homotopic.Quotient.mk (Path.refl_symm))).trans
          (Path.Homotopic.Quotient.trans_refl _) |>.symm
  obtain ⟨j, t, hjt, hfor⟩ := exists_isDiscMarking θ hθ
  have hν : ∀ a, forget (j (M.marking a)) = μ₁ (FundamentalGroup.map Φ.mapC _ a) := fun a => by
    rw [hfor, ← HoledMarking.fillMarking_map hlast hS₂ hS hbd]
    exact congrArg μ₁ (N₁.symm_apply_apply _)
  -- the isomorphism
  have hbij : Bijective (M.normalisedAction (o := o₂)) :=
    (Bijective.of_comp_iff' (Closing.normalisedEquiv g 1 0).bijective _).1
      (HoledMarking.bijective_action hg 1 hS₂ M)
  let ρ : Surface.Mod o₂ (∅ : Set S₂) ≃* formGroup g :=
    ((MulEquiv.ofBijective _ hbij).trans (MulEquiv.ofBijective _ hjt.bijective_codRestrict)).trans
      (MulEquiv.subgroupCongr (formGroup_eq_discGroup g)).symm
  -- the path to the centre
  let q := M.marking.symm (j.symm t)
  let x₁ := Φ.mapC (M.circle 0 1)
  have hx₁ : x₁ ∈ (𝓡∂ 2).boundary S := N.circle_mem 0 1
  let τ : Path.Homotopic.Quotient x₁ Φ.centre :=
    (mapClass Φ.mapC rfl rfl (toPath q⁻¹)).trans (HoledMarking.toCentre hlast)
  refine ⟨ρ, (Path.Homotopic.Quotient.mk η).trans τ, fun k => ?_⟩
  set f : Surface.diffeoGroup o₂ (∅ : Set S₂) := ⟨k, nearFixing_le k.2⟩ with hf
  set A := diffeoBoundaryAction (M.circle_mem 0 1) f
  set G : C(S, S) := ((Φ.extend k : S ≃ₜ S) : C(S, S))
  have hG1 : G x₁ = x₁ := (Φ.extend k).2.1.2 _ hx₁
  have hGη : ∀ s, G (η s) = η s := fun s => (Φ.extend k).2.1.2 _ (hcr ▸ hη s)
  have hx : (ρ (DiscFilling.classHom o₂ k) : DiscPair g) = discPairHom j t
      ⟨M.diffeoAction f, M.diffeoAction_mem_normalised f⟩ := rfl
  have hJ : ∀ a, MulAut.congr j (M.diffeoAction f).1.right (j (M.marking a)) =
      j (M.marking (A a)) := fun a => by
    show j ((M.diffeoAction f).1.right (j.symm (j (M.marking a)))) = _
    rw [j.symm_apply_apply, M.diffeoAction_right]
  refine ⟨MulEquiv.ext fun v => ?_, ?_⟩
  · rw [Kappa.forgetHom_apply, Kappa.forgetEnd_apply, Kappa.coe_toDisc, hx]
    show _ = forget (MulAut.congr j (M.diffeoAction f).1.right (incl v))
    obtain ⟨a, ha⟩ := (M.marking.trans j).surjective (incl v)
    rw [show incl v = j (M.marking a) from ha.symm, hJ, hν]
    have hv : v = μ ((fundamentalGroupMulEquivOfPath η).symm
        (FundamentalGroup.map Φ.mapC _ a)) := by
      rw [← Kappa.forget_incl v, show incl v = j (M.marking a) from ha.symm, hν]
      rfl
    conv_lhs => rw [hv]
    rw [Φ.fill_mk, markedAction_mk_apply]
    refine congrArg μ ?_
    rw [mulEquivOfPath_symm, show ∀ z, (fundamentalGroupMulEquivOfPath η).symm.toEquiv z =
      fundamentalGroupMulEquivOfPath η.symm z from mulEquivOfPath_symm η,
      ← mulEquivOfPath_mapOfEq G η.symm hG1 ((Φ.extend k).2.1.2 _ hx₀) fun s => hGη _]
    refine congrArg _ ?_
    exact (map_mapOfEq_of_semiconj Φ.mapC ((f : S₂ ≃ₜ S₂) : C(S₂, S₂)) G
      (fun y => (Φ.extend_map k y).symm) (M.apply_circle f 0 1) hG1 a).symm
  · -- the path moves by the loop
    have hu : μ.symm (pushPart (ρ (DiscFilling.classHom o₂ k) : DiscPair g)) =
        (fundamentalGroupMulEquivOfPath η).symm (FundamentalGroup.map Φ.mapC _
          (q * M.frameLoop f (Fin.last 1) * (A q)⁻¹)) := by
      rw [μ.symm_apply_eq, Kappa.pushPart, hx]
      show forget (t * j ((M.diffeoAction f).1.left (Fin.last 1)) *
        (MulAut.congr j (M.diffeoAction f).1.right t)⁻¹) = _
      rw [M.diffeoAction_left, show t = j (M.marking q) by simp [q], hJ, ← map_inv j,
        ← map_inv M.marking, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hν]
      rfl
    rw [hu, mulEquivOfPath_symm, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
      Path.symm_symm]
    have hlastG : G (Φ.mapC (M.circle (Fin.last 1) 1)) = Φ.mapC (M.circle (Fin.last 1) 1) :=
      (Φ.extend_map k _).trans (congrArg Φ.map (M.apply_circle f _ 1))
    have hrad : mapClass G hlastG (Φ.extend_centre k)
        (Path.Homotopic.Quotient.mk (HoledMarking.radius hlast)) =
          Path.Homotopic.Quotient.mk (HoledMarking.radius hlast) := by
      refine mapClass_eq_self G _ (fun s => ?_) _ _
      obtain ⟨z, hz, hzs⟩ := HoledMarking.exists_radius_apply_eq hlast s
      rw [hzs]
      exact Φ.extend_disc k hz
    rw [mapClass_trans G _ hG1 _, mapClass_eq_self G η hGη,
      mapClass_trans G hG1 hG1 (Φ.extend_centre k), HoledMarking.toCentre,
      mapClass_trans G hG1 hlastG (Φ.extend_centre k), hrad]
    have harc : mapClass ((k : S₂ ≃ₜ S₂) : C(S₂, S₂)) (M.apply_circle f 0 1)
        (M.apply_circle f (Fin.last 1) 1) (M.arc (Fin.last 1)) =
          (toPath (M.frameLoop f (Fin.last 1))).trans (M.arc (Fin.last 1)) := by
      show M.movedArc f _ = ((M.movedArc f _).trans (M.arc _).symm).trans _
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    have hAq : mapClass ((k : S₂ ≃ₜ S₂) : C(S₂, S₂)) (M.apply_circle f 0 1)
        (M.apply_circle f 0 1) (toPath q⁻¹) = toPath (A q⁻¹) :=
      (congrArg toPath (mapOfEq_eq_mapClass _ _ q⁻¹)).symm
    rw [show mapClass G hG1 hG1 (mapClass Φ.mapC rfl rfl (toPath q⁻¹)) =
        mapClass Φ.mapC rfl rfl (toPath (A q⁻¹)) from
        (mapClass_extend Φ k _ _ hG1 hG1 _).trans (congrArg _ hAq),
      show mapClass G hG1 hlastG (mapClass Φ.mapC rfl rfl (M.arc (Fin.last 1))) =
        mapClass Φ.mapC rfl rfl ((toPath (M.frameLoop f (Fin.last 1))).trans (M.arc (Fin.last 1)))
        from (mapClass_extend Φ k _ _ hG1 hlastG _).trans (congrArg _ harc)]
    -- regroup the loops
    have hl' : FundamentalGroup.map Φ.mapC (M.circle 0 1)
        (q * M.frameLoop f (Fin.last 1) * (A q)⁻¹) = fromPath
          ((mapClass Φ.mapC rfl rfl (toPath (A q⁻¹))).trans
            ((mapClass Φ.mapC rfl rfl (toPath (M.frameLoop f (Fin.last 1)))).trans
              (mapClass Φ.mapC rfl rfl (toPath q)))) := by
      rw [map_inv A q]
      exact (map_fromPath Φ.mapC _).trans (congrArg fromPath
        ((mapClass_trans Φ.mapC rfl rfl rfl _ _).trans
          (congrArg _ (mapClass_trans Φ.mapC rfl rfl rfl _ _))))
    rw [hl']
    have hqq : (mapClass Φ.mapC rfl rfl (toPath q)).trans (mapClass Φ.mapC rfl rfl (toPath q⁻¹)) =
        Path.Homotopic.Quotient.refl x₁ := by
      rw [show toPath q⁻¹ = (toPath q).symm from FundamentalGroup.inv_def, mapClass_symm,
        Path.Homotopic.Quotient.trans_symm]
    have hee : (Path.Homotopic.Quotient.mk η.symm).trans (Path.Homotopic.Quotient.mk η) =
        Path.Homotopic.Quotient.refl x₁ := Path.Homotopic.Quotient.symm_trans _
    show _ = ((Path.Homotopic.Quotient.mk η).trans _).trans _
    simp only [τ, HoledMarking.toCentre, mapClass_trans Φ.mapC rfl rfl rfl,
      Path.Homotopic.Quotient.trans_assoc]
    refine congrArg _ (congrArg _ (congrArg _ ?_))
    conv_rhs =>
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk η.symm), hee,
        Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc _ _
          ((mapClass Φ.mapC rfl rfl (M.arc (Fin.last 1))).trans _), hqq,
        Path.Homotopic.Quotient.refl_trans]

end StableMappingClass.Recon
