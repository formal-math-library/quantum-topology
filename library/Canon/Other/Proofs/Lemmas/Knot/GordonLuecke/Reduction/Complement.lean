import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Reduction.Exterior
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.FillTubes
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OrientedSphereHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.DehnSurgery
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Extension

/-!
# From the surgery theorem to the complement theorems

Let a homeomorphism of the exteriors of two tubes carry boundary torus to boundary torus. If it
does not carry the meridian to the meridian, each tube has a surgery along another slope which
gives the sphere, so by the surgery theorem both cores are unknots. Otherwise it extends over the
tubes to a homeomorphism of the sphere which carries one core to the other, and this is isotopic
to the identity if it preserves orientation at one point. The surgery theorem enters as the
hypothesis `hS`.

## Main results

* `Canon.GordonLuecke.areHomeoEquivalent_of_exteriorHomeomorph`
* `Canon.GordonLuecke.areAmbientIsotopic_of_exteriorHomeomorph`
* `Canon.GordonLuecke.areHomeoEquivalent_of_homeomorph_compl_of_surgery`
* `Canon.GordonLuecke.areAmbientIsotopic_of_orientationPreserving_of_surgery`
-/

noncomputable section

open Set Metric Topology Filter

namespace Canon.GordonLuecke

open SphereThree

variable {τ τ' : SolidTorus → SphereThree}

/-- A homeomorphism of exteriors which carries boundary torus to boundary torus, read on the
torus. -/
private theorem exists_torusMap (hτ : IsTube τ) (hτ' : IsTube τ')
    (h : knotExterior τ ≃ₜ knotExterior τ')
    (hb : h '' range (hτ.isTubeFamily.boundaryTorus ()) =
      range (hτ'.isTubeFamily.boundaryTorus ())) :
    ∃ φ : Torus ≃ₜ Torus, ∀ t,
      h (hτ.isTubeFamily.boundaryTorus () t) = hτ'.isTubeFamily.boundaryTorus () (φ t) := by
  have hemb : ∀ {ρ : SolidTorus → SphereThree} (hρ : IsTube ρ),
      IsEmbedding (hρ.isTubeFamily.boundaryTorus ()) := fun hρ =>
    (Continuous.isClosedEmbedding
      ((hρ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _)
      fun a b e => SolidTorus.boundaryMap_injective
        (hρ.isEmbedding.injective (congrArg Subtype.val e))).isEmbedding
  let R : range (hτ.isTubeFamily.boundaryTorus ()) ≃ₜ range (hτ'.isTubeFamily.boundaryTorus ()) :=
    (h.image _).trans (Homeomorph.setCongr hb)
  refine ⟨((hemb hτ).toHomeomorph.trans R).trans (hemb hτ').toHomeomorph.symm, fun t => ?_⟩
  exact (congrArg Subtype.val
    ((hemb hτ').toHomeomorph.apply_symm_apply (R ((hemb hτ).toHomeomorph t)))).symm

variable (hS : ∀ {K : Set SphereThree} {τ : SolidTorus → SphereThree}, IsTube τ → tubeCore τ = K →
  ∀ {s : Slope}, s ≠ Slope.meridian → ∀ {N : Type} [TopologicalSpace N],
    IsDehnSurgery τ s N → (N ≃ₜ SphereThree) → AreHomeoEquivalent K standardCircle)

include hS

/-- If the meridian is not carried to the meridian then the core of the second tube is an unknot. -/
private theorem isUnknot_of_not_meridian
    (hτ : IsTube τ) (hτ' : IsTube τ') (h : knotExterior τ ≃ₜ knotExterior τ') (φ : Torus ≃ₜ Torus)
    (hφ : ∀ t, h (hτ.isTubeFamily.boundaryTorus () t) = hτ'.isTubeFamily.boundaryTorus () (φ t))
    (hne : ¬ AreAmbientIsotopic (φ '' SolidTorus.meridian) SolidTorus.meridian) :
    IsUnknotInSphere (tubeCore τ') := by
  have hm : Slope.meridian.IsRepresentedBy SolidTorus.meridian :=
    Slope.ofCoprime_isRepresentedBy isCoprime_one_left meridian_eq_range_torusCurve
  obtain ⟨⟨c, hc, hcm, hn⟩, hm'⟩ := id hm
  have hC : IsNontrivialSimpleClosedCurve (φ '' SolidTorus.meridian) := by
    refine ⟨(φ : C(Torus, Torus)).comp c, φ.isEmbedding.comp hc, by
      rw [← hcm, ← range_comp]; rfl, fun hn' => hn ?_⟩
    have := hn'.comp_right (φ.symm : C(Torus, Torus))
    rwa [show (φ.symm : C(Torus, Torus)).comp ((φ : C(Torus, Torus)).comp c) = c from
      ContinuousMap.ext fun z => φ.symm_apply_apply _] at this
  refine (hS hτ' rfl (s := Quotient.mk _ ⟨_, hC⟩) ?_ ?_ (Homeomorph.refl _)).isUnknotInSphere
  · intro e
    rw [← hm'] at e
    exact hne (Quotient.exact e)
  · refine hτ'.isDehnSurgery_of_homeomorph_exterior hτ h.symm φ.symm (fun t => ?_) _ ⟨?_, ?_⟩
    · rw [h.symm_apply_eq, hφ, φ.apply_symm_apply]
    · rwa [← φ.image_eq_preimage_symm]
    · congr 1
      exact Subtype.ext (φ.image_eq_preimage_symm _).symm

/-- A homeomorphism of exteriors which carries boundary torus to boundary torus leaves two
possibilities: both cores are unknots, or it extends to a homeomorphism of the sphere which carries
core to core. -/
private theorem isUnknot_or_exists_extension
    (hτ : IsTube τ) (hτ' : IsTube τ') (h : knotExterior τ ≃ₜ knotExterior τ')
    (hb : h '' range (hτ.isTubeFamily.boundaryTorus ()) =
      range (hτ'.isTubeFamily.boundaryTorus ())) :
    (IsUnknotInSphere (tubeCore τ) ∧ IsUnknotInSphere (tubeCore τ')) ∨
      ∃ H : SphereThree ≃ₜ SphereThree, H '' tubeCore τ = tubeCore τ' ∧
        ∀ x : knotExterior τ, H x = h x := by
  obtain ⟨φ, hφ⟩ := exists_torusMap hτ hτ' h hb
  by_cases hne : AreAmbientIsotopic (φ '' SolidTorus.meridian) SolidTorus.meridian
  · right
    obtain ⟨g, hg, hgm⟩ := hne
    have hβ : ∀ p, ((φ.trans g) p).1 = 1 ↔ p.1 = 1 := fun p => by
      have := (g.injective.comp φ.injective).mem_set_image (s := SolidTorus.meridian) (a := p)
      rwa [image_comp, hgm] at this
    obtain ⟨B, hB, hBc⟩ := SolidTorus.exists_extension_of_meridian_core hβ
    obtain ⟨Γ, hΓ, hΓc⟩ := SolidTorus.exists_extension_of_areIsotopic_core hg.symm_congr
    obtain ⟨H, hH, hHh⟩ := hτ.exists_fill_of_extension hτ' h hφ (Ψ := B.trans Γ) fun t => by
      simp [hB, hΓ]
    refine ⟨H, ?_, hHh⟩
    rw [tubeCore, tubeCore, range_comp τ, range_comp τ', ← image_comp,
      show H ∘ τ = τ' ∘ (Γ ∘ B) from funext hH, image_comp τ', image_comp Γ, hBc, ← range_comp Γ,
      show Γ ∘ SolidTorus.core = SolidTorus.core from funext hΓc]
  · refine .inl ⟨isUnknot_of_not_meridian hS hτ' hτ h.symm φ.symm (fun t => ?_) fun h' => hne ?_,
      isUnknot_of_not_meridian hS hτ hτ' h φ hφ hne⟩
    · rw [h.symm_apply_eq, hφ, φ.apply_symm_apply]
    · obtain ⟨g, hg, hgm⟩ := h'
      refine AreAmbientIsotopic.symm ⟨(φ.symm.trans g).trans φ, ?_, ?_⟩
      · have := ((AreIsotopic.refl φ.symm).trans_congr hg).trans_congr (AreIsotopic.refl φ)
        rwa [show (φ.symm.trans (Homeomorph.refl Torus)).trans φ = Homeomorph.refl Torus from
          Homeomorph.ext φ.apply_symm_apply] at this
      · rw [show ⇑((φ.symm.trans g).trans φ) = φ ∘ g ∘ φ.symm from rfl, image_comp, image_comp,
          hgm]

/-- Given the surgery theorem, tubes whose exteriors are homeomorphic, boundary torus to boundary
torus, have coarsely equivalent cores. -/
theorem areHomeoEquivalent_of_exteriorHomeomorph
    (hτ : IsTube τ) (hτ' : IsTube τ') (h : knotExterior τ ≃ₜ knotExterior τ')
    (hb : h '' range (hτ.isTubeFamily.boundaryTorus ()) =
      range (hτ'.isTubeFamily.boundaryTorus ())) :
    AreHomeoEquivalent (tubeCore τ) (tubeCore τ') := by
  rcases isUnknot_or_exists_extension hS hτ hτ' h hb with ⟨h₁, h₂⟩ | ⟨H, hH, -⟩
  · exact ((AreAmbientIsotopic.symm h₁).trans h₂).areHomeoEquivalent
  · exact ⟨H, hH⟩

/-- Given the surgery theorem, tubes whose exteriors are homeomorphic, boundary torus to boundary
torus and preserving orientation at one interior point, have ambient isotopic cores. -/
theorem areAmbientIsotopic_of_exteriorHomeomorph
    (hτ : IsTube τ) (hτ' : IsTube τ') (h : knotExterior τ ≃ₜ knotExterior τ')
    (hb : h '' range (hτ.isTubeFamily.boundaryTorus ()) =
      range (hτ'.isTubeFamily.boundaryTorus ()))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : knotExterior τ ∈ 𝓝 (toSphereThree p))
    (hN : (h ⟨toSphereThree p, mem_of_mem_nhds hp⟩ : SphereThree) ≠ northPole)
    (ho : IsOrientationPreservingAt
      (chartExpression fun q : knotExterior τ => (h q : SphereThree)) p) :
    AreAmbientIsotopic (tubeCore τ) (tubeCore τ') := by
  rcases isUnknot_or_exists_extension hS hτ hτ' h hb with ⟨h₁, h₂⟩ | ⟨H, hH, hHh⟩
  · exact (AreAmbientIsotopic.symm h₁).trans h₂
  · refine ⟨H, areIsotopic_refl_of_isOrientationPreservingAt H (a := p) ?_ ?_, hH⟩
    · rwa [hHh ⟨_, mem_of_mem_nhds hp⟩]
    · refine IsOrientationPreservingAt.congr_of_eventuallyEq ho ?_
      filter_upwards [continuous_toSphereThree.continuousAt hp] with x hx
      rw [chartExpression, dif_pos (show toSphereThree x ∈ knotExterior τ from hx), hHh ⟨_, hx⟩]

/-- Given the surgery theorem, tame knots with homeomorphic complements are coarsely equivalent. -/
theorem areHomeoEquivalent_of_homeomorph_compl_of_surgery {K₁ K₂ : Set SphereThree}
    (h₁ : IsTameKnot K₁) (h₂ : IsTameKnot K₂) (e : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ) :
    AreHomeoEquivalent K₁ K₂ := by
  rcases isUnknotInSphere_or_exists_homeomorph_knotExterior h₁ h₂ e with
    ⟨hu₁, hu₂⟩ | ⟨τ₁, τ₂, hτ₁, hτ₂, rfl, rfl, h, θ, hθ, -⟩
  · exact ((AreAmbientIsotopic.symm hu₁).trans hu₂).areHomeoEquivalent
  · exact areHomeoEquivalent_of_exteriorHomeomorph hS hτ₁ hτ₂ h (by
      rw [← range_comp, show h ∘ hτ₁.isTubeFamily.boundaryTorus () =
        hτ₂.isTubeFamily.boundaryTorus () ∘ θ from funext hθ, θ.surjective.range_comp])

/-- Given the surgery theorem, tame knots with complements that are homeomorphic preserving
orientation are ambient isotopic. -/
theorem areAmbientIsotopic_of_orientationPreserving_of_surgery {K₁ K₂ : Set SphereThree}
    (h₁ : IsTameKnot K₁) (h₂ : IsTameKnot K₂) (e : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ)
    (he : IsOrientationPreservingComplementMap e) :
    AreAmbientIsotopic K₁ K₂ := by
  rcases isUnknotInSphere_or_exists_homeomorph_knotExterior h₁ h₂ e with
    ⟨hu₁, hu₂⟩ | ⟨τ₁, τ₂, hτ₁, hτ₂, rfl, rfl, h, θ, hθ, U, hUo, hUn, hU⟩
  · exact (AreAmbientIsotopic.symm hu₁).trans hu₂
  have hd : Dense ({northPole}ᶜ : Set SphereThree) := dense_compl_singleton_iff_not_open.2
    fun ho => by
      have : ConnectedSpace SphereThree := Subtype.connectedSpace
        (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
      have h := IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty _)
      exact toSphereThree_ne_northPole 0 ((Set.ext_iff.1 h (toSphereThree 0)).2 (mem_univ _))
  obtain ⟨x, hxU, hxN⟩ := hd.inter_open_nonempty U hUo hUn
  set V := toSphereThree ⁻¹' U with hV
  have hVo : IsOpen V := hUo.preimage continuous_toSphereThree
  obtain ⟨a, haV, ha⟩ : ∃ a ∈ V, ∀ hx, (h ⟨toSphereThree a, hx⟩ : SphereThree) ≠ northPole := by
    have h0 : ofSphereThree x ∈ V := by
      rw [hV, mem_preimage, toSphereThree_ofSphereThree hxN]; exact hxU
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hVo _ h0
    obtain ⟨v, hv, hvn⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ ‖v‖ < ε := by
      obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
      refine ⟨(ε / (2 * ‖w‖)) • w, smul_ne_zero (by positivity) hw, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        mul_div_mul_right _ _ (norm_ne_zero_iff.2 hw)]
      exact half_lt_self hε
    have hv' : ofSphereThree x + v ∈ V := hεV (by simpa [dist_eq_norm] using hvn)
    by_cases hN : ∀ hx, (h ⟨toSphereThree (ofSphereThree x), hx⟩ : SphereThree) ≠ northPole
    · exact ⟨_, h0, hN⟩
    · push Not at hN
      obtain ⟨hx, hN⟩ := hN
      refine ⟨_, hv', fun hx' hN' => hv ?_⟩
      have := congrArg Subtype.val (h.injective (Subtype.ext (hN.trans hN'.symm)))
      simpa using toSphereThree_injective this
  obtain ⟨hx, hx', hea⟩ := hU _ haV
  refine areAmbientIsotopic_of_exteriorHomeomorph hS hτ₁ hτ₂ h ?_
    (p := a) (mem_of_superset (hUo.mem_nhds haV) fun y hy => (hU y hy).1) (ha _) ?_
  · rw [← range_comp, show h ∘ hτ₁.isTubeFamily.boundaryTorus () =
      hτ₂.isTubeFamily.boundaryTorus () ∘ θ from funext hθ, θ.surjective.range_comp]
  · refine IsOrientationPreservingAt.congr_of_eventuallyEq
      (he.2.2 a hx' fun hN => ha hx (hea.trans hN)) ?_
    filter_upwards [hVo.mem_nhds haV] with y hy
    obtain ⟨hy₁, hy₂, hey⟩ := hU _ hy
    rw [chartExpression, chartExpression, dif_pos hy₁, dif_pos hy₂, hey]

end Canon.GordonLuecke

end
