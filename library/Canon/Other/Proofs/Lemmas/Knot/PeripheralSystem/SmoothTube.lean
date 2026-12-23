import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Tube.Narrowed
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.PreferredFraming
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.SqueezeLift
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening

/-!
# Making a tube smooth

An orientation-preserving tube in the sphere becomes, after a motion of the sphere and a
narrowing, a smooth orientation-preserving tube, and the loops of the boundary tori correspond
under an isomorphism of the groups of the complements.

## Main results

* `Canon.IsTube.exists_smooth`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

open SolidTorus

variable {τ : SolidTorus → SphereThree}

/-- An orientation-preserving tube is carried by a motion to a smooth one, compatibly with the
classes of the loops of the boundary tori; a homeomorphism carries it onto the smooth one, open
part to open part and boundary parameter to boundary parameter. -/
theorem IsTube.exists_smooth (hτ : IsTube τ) (hor : IsOrientationPreservingTube τ) :
    ∃ (ρ : SolidTorus → SphereThree) (hρ : IsTube ρ),
      IsSmoothTube ρ ∧ IsOrientationPreservingTube ρ ∧
      AreAmbientIsotopicParametrized (τ ∘ core) (ρ ∘ core) ∧
      (∃ H : SphereThree ≃ₜ SphereThree, H '' (τ '' openPart) = ρ '' openPart ∧
        ∀ t, H (τ (boundaryMap t)) = ρ (boundaryMap t)) ∧
      ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl 1) ≃*
          FundamentalGroup ↥(tubeCore ρ)ᶜ (hρ.torusToCompl 1),
        ∀ α : FundamentalGroup Torus 1, e (FundamentalGroup.mapOfEq hτ.torusToCompl rfl α) =
          FundamentalGroup.mapOfEq hρ.torusToCompl rfl α := by
  obtain ⟨f, hf, hfτ, -⟩ := id hor
  obtain ⟨Φ, hΦi, r, ⟨hr0, hr1⟩, hsm⟩ :=
    IsTube.exists_isSmoothTube Smoothing.handleStraightens hf
  set ρ : SolidTorus → SphereThree :=
    fun p => Φ (f (squeezeTube r (squeezeTube 1 (p.1, p.2)))) with hρd
  have hρo : IsOrientationPreservingTube ρ := by
    obtain ⟨G, hG, hgG, hdet⟩ := exists_lift_squeezeTube hr0
    refine IsOrientationPreservingTube.homeomorph_comp (h := Φ) (hor.comp_lift
      (τ' := fun p : SolidTorus => f (squeezeTube r (squeezeTube 1 (p.1, p.2))))
      ((isOpenEmbedding_squeezeTube r).comp (isOpenEmbedding_squeezeTube 1)) hG hgG hdet
      fun f' hf' x => ?_) hΦi.isOrientationPreservingEmbedding
    set y := squeezeTube r (squeezeTube 1 (x.1, (x.2 : ℂ)))
    have hy : ‖y.2‖ ≤ 1 := ((norm_squeezeTube_lt hr0 _).trans hr1).le
    exact (hfτ (y.1, ⟨y.2, mem_closedBall_zero_iff.2 hy⟩)).symm.trans (hf' _)
  have hρ : IsTube ρ := let ⟨g, hg, _, _, hgρ⟩ := hsm; ⟨g, hg, hgρ⟩
  have hcore : ∀ z, ρ (core z) = Φ (τ (core z)) := fun z => by
    simp [hρd, hfτ, core]
  obtain ⟨H, hHo, hHb⟩ := exists_homeomorph_narrow hf hr0 hr1.le
  refine ⟨ρ, hρ, hsm, hρo, ⟨Φ, hΦi, fun z => (hcore z).symm⟩, ⟨H.trans Φ, ?_, fun t => ?_⟩, ?_⟩
  · rw [show τ = fun p : SolidTorus => f (p.1, p.2) from funext hfτ,
      show ⇑(H.trans Φ) = Φ ∘ H from rfl,
      image_comp, hHo, ← image_comp]
    rfl
  · exact congrArg Φ ((congrArg H (hfτ _)).trans (hHb t))
  -- the motion carries the complement of one core to that of the other
  have himage : tubeCore ρ = Φ '' tubeCore τ := by
    rw [tubeCore, tubeCore, ← range_comp]
    exact congrArg range (funext hcore)
  let F : ↥(tubeCore τ)ᶜ ≃ₜ ↥(tubeCore ρ)ᶜ := Φ.subtype fun x => by
    rw [himage, mem_compl_iff, mem_compl_iff, Φ.injective.mem_set_image]
  let T : C(Torus, ↥(tubeCore ρ)ᶜ) :=
    (F : C(↥(tubeCore τ)ᶜ, ↥(tubeCore ρ)ᶜ)).comp hτ.torusToCompl
  -- narrowing is a radial homotopy off the core
  have hne : ∀ (t : I) (x : Torus),
      ((1 - (t : ℝ)) + t * (r / √3)) • (x.2 : ℂ) ≠ 0 := fun t x => by
    refine smul_ne_zero ?_ (Circle.coe_ne_zero _)
    have h3 : 0 < r / √3 := by positivity
    rcases t.2.2.lt_or_eq with h | h
    · nlinarith [t.2.1]
    · rw [h]; linarith
  have hmem : ∀ (t : I) (x : Torus),
      Φ (f (x.1, ((1 - (t : ℝ)) + t * (r / √3)) • (x.2 : ℂ))) ∈ (tubeCore ρ)ᶜ := fun t x h => by
    rw [himage] at h
    obtain ⟨_, ⟨z, rfl⟩, he⟩ := h
    exact hne t x (congrArg Prod.snd (hf.injective ((hfτ _).symm.trans (Φ.injective he)))).symm
  have hhom : T.Homotopic hρ.torusToCompl := by
    refine ⟨⟨⟨fun w => ⟨_, hmem w.1 w.2⟩,
      (Φ.continuous.comp (hf.continuous.comp (by fun_prop))).subtype_mk _⟩,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩
    · show Φ (f _) = Φ (τ _)
      rw [hfτ]
      simp [boundaryMap]
    · show Φ (f _) = Φ (f _)
      rw [squeezeTube_squeezeTube hr0]
      simp [boundaryMap, Circle.norm_coe]
      norm_num
  obtain ⟨P, hP⟩ := exists_mulEquiv_of_homotopic hhom (x := (1 : Torus))
    (y := F (hτ.torusToCompl 1)) rfl rfl
  obtain ⟨eF, heF⟩ := exists_mulEquiv_mapOfEq F (rfl : F (hτ.torusToCompl 1) = _)
  refine ⟨eF.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath P), fun α => ?_⟩
  show FundamentalGroup.fundamentalGroupMulEquivOfPath P (eF _) = _
  refine Eq.trans (congrArg _ ?_) (hP α)
  rw [heF]
  exact mapOfEq_comp _ _ _ _ rfl α

end Canon
