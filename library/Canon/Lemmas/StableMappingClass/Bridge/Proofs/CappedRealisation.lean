/-
Automorphisms fixing the boundary circle are realised by homeomorphisms fixed on the cap.
-/
import Canon.Bridge.Proofs.Surface.StandardModelType
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BasedCapping
import Canon.Other.Proofs.Lemmas.Manifold.Surface.RimCollar
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood

/-!
# Realising automorphisms on a capped surface

Let a surface with one boundary circle be capped to a closed orientable surface by a disc.  An
automorphism of its fundamental group at a point of the circle which fixes the class of the circle
respects the rim, so by `Canon.RimCollar.exists_homeomorph_of_boundaryPathIso` it is induced by a
homeomorphism fixed on the circle, which extends by the identity over the disc.

## Main results

* `StableMappingClass.exists_homeomorph_capped_realisation`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- The class of a circle is the image of the generator. -/
private theorem map_powerLoopHom_one {Z : Type*} [TopologicalSpace Z] (c : C(Circle, Z)) :
    FundamentalGroup.map c 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) =
      FundamentalGroup.circleClass c := by
  refine congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => ?_)))
  show c (Circle.exp (2 * Real.pi * ((1 : ℤ) : ℝ) * t)) = _
  rw [Int.cast_one, mul_one]
  rfl

/-- A homeomorphism induces a bijection also between other base points. -/
private theorem bijective_mapOfEq {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (e : Z ≃ₜ W) {z : Z} {w : W} (h : e z = w) :
    Bijective (FundamentalGroup.mapOfEq (e : C(Z, W)) h) := by
  subst h
  have : ⇑(FundamentalGroup.mapOfEq (e : C(Z, W)) (rfl : e z = e z)) =
      FundamentalGroup.map (e : C(Z, W)) z :=
    funext fun p => FundamentalGroup.mapOfEq_rfl_apply _ p
  rw [this]
  exact FundamentalGroup.map_homeomorph_bijective e z

/-- An automorphism of the fundamental group of a capped surface at a point of its circle which
fixes the circle is induced by a homeomorphism of the capped surface fixed on the disc. -/
theorem exists_homeomorph_capped_realisation {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [CompactSpace S]
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [T2Space X] {g : ℕ} (hX : Surface.IsOfType X g 0 0)
    (k : QuantumRep.Capping S X 1) (c : C(Circle, S))
    (hc : ∀ z, k.map (c z) = k.disc 0 (Surface.circlePlane z))
    (a : MulAut (FundamentalGroup S (c 1)))
    (ha : a (FundamentalGroup.circleClass c) = FundamentalGroup.circleClass c) :
    ∃ (H : X ≃ₜ X) (h : S ≃ₜ S) (hx : h (c 1) = c 1),
      (∀ z, ‖z‖ ≤ 1 → H (k.disc 0 z) = k.disc 0 z) ∧ (∀ x, k.map (h x) = H (k.map x)) ∧
        ∀ u, FundamentalGroup.mapOfEq (h : C(S, S)) hx u = a u := by
  -- the closed surface
  have := hX.compactSpace
  have := hX.connectedSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) X
  have hY : Canon.HasPlaneCharts X := Canon.hasPlaneCharts_of_chartedSpace_euclidean
  obtain ⟨d⟩ := hX.nonempty_homeomorph_closedModel
  have hYo : Canon.IsOrientableManifold 2 X :=
    (Canon.StandardSurface.isSurfaceOfType g).orientable.of_isOpenEmbedding d.isOpenEmbedding
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  -- the part outside the disc, with its rim
  set φ : ℂ → X := k.disc 0 ∘ Complex.orthonormalBasisOneI.repr with hφdef
  have hφ : IsOpenEmbedding φ :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap (k.contMDiff_disc 0).continuous
      (k.injective_disc 0) (Manifold.isOpenMap_of_bijective_mfderiv
        ((k.contMDiff_disc 0).of_le (by simp)) (k.bijective_mfderiv_disc 0))).comp
      Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding
  have himg : φ '' ball 0 1 = k.disc 0 '' ball 0 1 := by
    rw [hφdef, image_comp, LinearIsometryEquiv.image_ball, map_zero]
  have hcφ : ∀ z : Circle, k.map (c z) = φ z := fun z => by
    refine (hc z).trans (congrArg (k.disc 0) (PiLp.ext fun i => ?_))
    fin_cases i <;> simp [Surface.circlePlane]
  obtain ⟨hUc, -⟩ := Canon.isPathConnected_compl_point_and_surjective
    (show φ 0 ∈ Canon.manifoldInterior 2 X from
      (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 2) (M := X)) ▸ mem_univ _)
  set Q : Set X := (φ '' ball 0 1)ᶜ with hQdef
  let κ : Circle × ℝ → X := fun p => φ (Canon.expPolarPoint p)
  have hdisc : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image hφ.continuous).isClosed
  have hmem : ∀ p, κ p ∈ Q ↔ 0 ≤ p.2 := fun p => by
    simp only [Q, κ, mem_compl_iff, hφ.injective.mem_set_image, mem_ball_zero_iff,
      Canon.norm_expPolarPoint, Real.exp_lt_one_iff, not_lt]
  have hrimPoint : ∀ z ∈ Q, z ∈ φ '' closedBall 0 1 → ∃ p, κ (p, 0) = z := by
    rintro _ hz ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hv)
      (not_lt.1 fun hl => hz ⟨v, mem_ball_zero_iff.2 hl, rfl⟩)
    exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv1⟩, by simp [κ, Canon.expPolarPoint]⟩
  have hrim : Canon.RimCollar κ Q := ⟨hφ.comp Canon.isOpenEmbedding_expPolarPoint, hmem,
    fun z hz => (em (z ∈ φ '' closedBall 0 1)).symm.imp
      (fun h => interior_maximal (compl_subset_compl.2 (image_mono ball_subset_closedBall))
        hdisc.isOpen_compl h) (hrimPoint z hz)⟩
  have hQ : IsCompact Q := (hφ.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hQc : IsConnected Q := Canon.isConnected_compl_image_ball hφ hUc.isConnected
  -- the surface is that part, its circle the rim
  have hr : range k.map = Q := by rw [hQdef, himg, range_map_eq k]
  let e : S ≃ₜ Q := k.isClosedEmbedding_map.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  set i := hrim.rimIncl
  have hei : ∀ z : Circle, e (c z) = i z := fun z => Subtype.ext <| by
    show k.map (c z) = φ (Canon.expPolarPoint (z, 0))
    simp [Canon.expPolarPoint, hcφ]
  let E := MulEquiv.ofBijective _ (bijective_mapOfEq e (hei 1))
  have hE : ∀ α, E (FundamentalGroup.map c 1 α) = FundamentalGroup.map i 1 α := fun α => by
    induction α using Path.Homotopic.Quotient.ind with | mk p => ?_
    show FundamentalGroup.mapOfEq (e : C(S, Q)) (hei 1) (FundamentalGroup.map c 1 _) = _
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hei (p t)))
  have hfix : ∀ α, a (FundamentalGroup.map c 1 α) = FundamentalGroup.map c 1 α := fun α => by
    obtain ⟨n, rfl⟩ := Circle.bijective_powerLoopHom.2 α
    refine DFunLike.congr_fun (MonoidHom.ext_mint
      (f := a.toMonoidHom.comp ((FundamentalGroup.map c 1).comp Circle.powerLoopHom))
      (g := (FundamentalGroup.map c 1).comp Circle.powerLoopHom) ?_) n
    show a (FundamentalGroup.map c 1 (Circle.powerLoopHom _)) = _
    rw [map_powerLoopHom_one, ha]
    exact (map_powerLoopHom_one c).symm
  let b : Circle ≃ₜ Circle := Homeomorph.refl Circle
  obtain ⟨Θ, hΘ⟩ := Canon.exists_boundaryPathIso (i := i) (i' := i) (b := (b : C(Circle, Circle)))
    1 ((E.symm.trans a).trans E) fun α => by
      show E (a (E.symm (FundamentalGroup.map i 1 α))) = _
      rw [← hE α, E.symm_apply_apply, hfix, hE]
      exact congrArg _ (FundamentalGroup.map_id_apply 1 α).symm
  obtain ⟨G, hG, hGΘ⟩ := hrim.exists_homeomorph_of_boundaryPathIso hrim hY hY hYo hYo
    (Homeomorph.punitProd Circle : Unit × Circle ≃ₜ Circle) hQ hQ hQc hQc Θ
  let h : S ≃ₜ S := (e.trans G).trans e.symm
  have hx : h (c 1) = c 1 := by
    show e.symm (G (e (c 1))) = c 1
    rw [hei, hG, e.symm_apply_eq]
    exact (hei 1).symm
  have hind : ∀ u, FundamentalGroup.mapOfEq (h : C(S, S)) hx u = a u := fun u => by
    apply E.injective
    have h1 : Θ.toEquiv 1 1 (E u) = E (a u) := by
      refine (hΘ (E u)).trans ?_
      show E (a (E.symm (E u))) = _
      rw [E.symm_apply_apply]
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (hGΘ 1 1 (E u)).symm
    induction u using Path.Homotopic.Quotient.ind with | mk p => ?_
    have hE' : ∀ v, E v = FundamentalGroup.mapOfEq (e : C(S, Q)) (hei 1) v := fun v => rfl
    simp only [hE', FundamentalGroup.mapOfEq_apply]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact e.apply_symm_apply (G (e (p t)))
  -- extended by the identity over the disc
  classical
  let H : X → X := fun z => if hz : z ∈ Q then (G ⟨z, hz⟩ : X) else z
  let H' : X → X := fun z => if hz : z ∈ Q then (G.symm ⟨z, hz⟩ : X) else z
  have hHQ : ∀ z : Q, H z = G z := fun z => dif_pos z.2
  have hleft : LeftInverse H' H := fun z => by
    by_cases hz : z ∈ Q
    · simp only [H, H', dif_pos hz, dif_pos (G ⟨z, hz⟩).2, Subtype.coe_eta, G.symm_apply_apply]
    · simp [H, H', dif_neg hz]
  have hright : RightInverse H' H := fun z => by
    by_cases hz : z ∈ Q
    · simp only [H, H', dif_pos hz, dif_pos (G.symm ⟨z, hz⟩).2, Subtype.coe_eta,
        G.apply_symm_apply]
    · simp [H, H', dif_neg hz]
  have hdiscId : EqOn H id (φ '' closedBall 0 1) := fun z hz => by
    by_cases hzQ : z ∈ Q
    · obtain ⟨p, rfl⟩ := hrimPoint z hzQ hz
      exact (hHQ ⟨_, hzQ⟩).trans (congrArg Subtype.val (hG p))
    · exact dif_neg hzQ
  have hcont : Continuous H := by
    rw [← continuousOn_univ, show (univ : Set X) = Q ∪ φ '' closedBall 0 1 from
      (eq_univ_of_forall fun z => (em (z ∈ Q)).imp id fun h =>
        image_mono ball_subset_closedBall (not_not.1 h)).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hdiscId) hQ.isClosed hdisc
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp G.continuous).congr fun z => (hHQ z).symm
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := ⟨H, H', hleft, hright⟩) hcont, h, hx,
    fun z hz => ?_, fun x => ?_, hind⟩
  · refine hdiscId ?_
    rw [hφdef, image_comp, LinearIsometryEquiv.image_closedBall, map_zero]
    exact ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  · show k.map (h x) = H ((e x : Q) : X)
    rw [hHQ]
    exact congrArg Subtype.val (e.apply_symm_apply (G (e x)))

end StableMappingClass
