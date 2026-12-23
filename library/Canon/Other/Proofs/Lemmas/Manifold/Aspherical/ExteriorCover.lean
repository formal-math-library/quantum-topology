import Canon.Other.Proofs.Lemmas.Manifold.Aspherical.TubeComplement
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Components
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Universal covers of concentric exteriors inside that of a knot complement

The inclusion of a tube's exterior in the complement of the core is a homotopy equivalence, so the
preimage of the exterior in the universal cover of the complement is the exterior's universal
cover. Hence a knot complement is aspherical as soon as the universal covers of its exteriors are
exhausted by balls.

## Main results

* `Canon.isUniversalCover_restrictPreimage`
* `Canon.knot_complement_aspherical_of_exterior_covers`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

/-- Over a retract whose fundamental group maps onto that of the space, a universal cover restricts
to a universal cover. -/
theorem isUniversalCover_restrictPreimage {W X : Type*} [TopologicalSpace W] [TopologicalSpace X]
    {p : W → X} (hp : IsUniversalCover p) {A : Set X} [PathConnectedSpace A] (ρ : C(X, A))
    (hρ : ∀ a : A, ρ a = a)
    (hsurj : ∀ (a : A) (γ : Path (a : X) a),
      ∃ β : Path a a, (β.map continuous_subtype_val).Homotopic γ) :
    IsUniversalCover (A.restrictPreimage p) := by
  have := hp.simplyConnectedSpace
  have hcov : IsCoveringMap (A.restrictPreimage p) :=
    ((isCoveringMap_iff_isCoveringMapOn_univ.1 hp.isCoveringMap).mono (subset_univ A)
      ).isCoveringMap_restrictPreimage
  have honto : Function.Surjective (A.restrictPreimage p) := fun a => by
    obtain ⟨w, hw⟩ := hp.surjective (a : X)
    exact ⟨⟨w, mem_preimage.2 (hw ▸ a.2)⟩, Subtype.ext hw⟩
  refine ⟨hcov, honto, simply_connected_iff_loops_nullhomotopic.2
    ⟨⟨?_, fun x y => ?_⟩, fun x δ => ?_⟩⟩
  · obtain ⟨x, -⟩ := honto (Classical.arbitrary A)
    exact ⟨x⟩
  · -- a path downstairs moves `y` into the fibre of `x`, a loop downstairs moves it on to `x`
    let α := PathConnectedSpace.somePath (A.restrictPreimage p y) (A.restrictPreimage p x)
    let L := hcov.liftPath α.toContinuousMap y α.source
    let y' := L 1
    have hy : Joined y y' := ⟨⟨L, hcov.liftPath_zero .., rfl⟩⟩
    have hy' : p y'.1 = p x.1 := congrArg Subtype.val
      ((congrFun (hcov.liftPath_lifts α.toContinuousMap y α.source) 1).trans α.target)
    let η := PathConnectedSpace.somePath x.1 y'.1
    let γ : Path (A.restrictPreimage p x : X) (A.restrictPreimage p x) :=
      (η.map hp.isCoveringMap.continuous).cast rfl hy'.symm
    obtain ⟨β, hβ⟩ := hsurj (A.restrictPreimage p x) γ
    let B := hcov.liftPath β.toContinuousMap x β.source
    refine Joined.trans ⟨⟨B, hcov.liftPath_zero .., ?_⟩⟩ hy.symm
    have hB : (⟨Subtype.val, continuous_subtype_val⟩ : C(p ⁻¹' A, W)).comp B =
        hp.isCoveringMap.liftPath (β.map continuous_subtype_val).toContinuousMap x.1
          (congrArg Subtype.val β.source) :=
      (hp.isCoveringMap.eq_liftPath_iff' _).2 ⟨funext fun t => congrArg Subtype.val
        (congrFun (hcov.liftPath_lifts β.toContinuousMap x β.source) t),
        congrArg Subtype.val (hcov.liftPath_zero ..)⟩
    have hη : η.toContinuousMap = hp.isCoveringMap.liftPath γ.toContinuousMap x.1 γ.source :=
      (hp.isCoveringMap.eq_liftPath_iff' _).2 ⟨rfl, η.source⟩
    have h1 := hp.isCoveringMap.liftPath_apply_one_eq_of_homotopicRel hβ x.1
      (congrArg Subtype.val β.source) γ.source
    exact Subtype.ext (((DFunLike.congr_fun hB 1).trans h1).trans
      ((DFunLike.congr_fun hη 1).symm.trans η.target))
  · -- a loop upstairs is trivial below in the space, hence in the retract
    refine (hcov.homotopicRel_iff_comp (f₀ := δ.toContinuousMap)
      (f₁ := (Path.refl x).toContinuousMap) ⟨0, by simp, by simp⟩).2 ?_
    have h : ((δ.map continuous_subtype_val).map hp.isCoveringMap.continuous).Homotopic
        (Path.refl (p x.1)) :=
      (SimplyConnectedSpace.paths_homotopic (δ.map continuous_subtype_val) (Path.refl _)).map
        ⟨p, hp.isCoveringMap.continuous⟩
    obtain ⟨H⟩ := h.map ρ
    refine ⟨ContinuousMap.HomotopyRel.cast H ?_ ?_⟩
    · ext t
      exact congrArg Subtype.val (hρ (A.restrictPreimage p (δ t)))
    · ext t
      exact congrArg Subtype.val (hρ (A.restrictPreimage p x))

/-- In a universal cover of the complement of a tube's core, the preimage of the exterior is
exhausted by balls if the universal covers of the exterior are. -/
theorem IsTube.isBallExhausted_preimage_knotExterior {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyPathConnectedSpace X] [PreconnectedSpace X] {τ : SolidTorus → X} (hτ : IsTube τ)
    {n : ℕ} {W : Type} [TopologicalSpace W] {q : W → ↥(tubeCore τ)ᶜ} (hq : IsUniversalCover q)
    (h : ∀ (V : Type) [TopologicalSpace V] (g : V → knotExterior τ),
      IsUniversalCover g → IsBallExhausted n (univ : Set V)) :
    IsBallExhausted n (q ⁻¹' (Subtype.val ⁻¹' knotExterior τ)) := by
  set A : Set ↥(tubeCore τ)ᶜ := Subtype.val ⁻¹' knotExterior τ
  let e : A ≃ₜ knotExterior τ :=
    { toFun := fun a => ⟨a.1.1, a.2⟩
      invFun := fun a => ⟨knotExteriorToCompl τ a, a.2⟩
      left_inv := fun a => rfl
      right_inv := fun a => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (knotExteriorToCompl τ).continuous.subtype_mk _ }
  have := hτ.pathConnectedSpace_knotExterior
  have : PathConnectedSpace A := e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨r, hr, -⟩ := hτ.exists_exteriorRetraction
  have hu : IsUniversalCover (A.restrictPreimage q) :=
    isUniversalCover_restrictPreimage hq ((e.symm : C(knotExterior τ, A)).comp r)
      (fun a => by
        show e.symm (r (knotExteriorToCompl τ (e a))) = a
        rw [hr, e.symm_apply_apply])
      fun a γ => by
        obtain ⟨g, hg⟩ := (hτ.bijective_map_knotExteriorToCompl (e a)).2
          (Path.Homotopic.Quotient.mk γ)
        induction g using Quotient.inductionOn with | _ l
        exact ⟨(l.map e.symm.continuous).cast (e.symm_apply_apply a).symm
          (e.symm_apply_apply a).symm, Path.Homotopic.Quotient.exact hg⟩
  have hV := h (q ⁻¹' A) (e ∘ A.restrictPreimage q)
    ⟨hu.isCoveringMap.homeomorph_comp e, e.surjective.comp hu.surjective, hu.simplyConnectedSpace⟩
  have := hV.range_of_isEmbedding (F := (Subtype.val : q ⁻¹' A → W)) IsEmbedding.subtypeVal
  rwa [Subtype.range_coe] at this

/-- The concentric tube of a given radius. -/
theorem exists_isTube_radius {X : Type*} [TopologicalSpace X] {f : Circle × ℂ → X}
    (hf : IsOpenEmbedding f) {r : ℝ} (hr : 0 < r) :
    ∃ τ : SolidTorus → X, IsTube τ ∧ tubeCore τ = (range fun z => f (z, 0)) ∧
      knotExterior τ = (f '' (univ ×ˢ ball 0 r))ᶜ := by
  let s : Circle × ℂ ≃ₜ Circle × ℂ :=
    (Homeomorph.refl Circle).prodCongr (Homeomorph.smulOfNeZero r hr.ne')
  refine ⟨fun q => (f ∘ s) (q.1, q.2), ⟨f ∘ s, hf.comp s.isOpenEmbedding, fun q => rfl⟩,
    congrArg range (funext fun z => congrArg f (Prod.ext rfl (smul_zero r))), ?_⟩
  simp only [tubeExterior, iUnion_const]
  rw [image_openPart_eq, image_comp, show s '' (univ ×ˢ ball (0 : ℂ) 1) = univ ×ˢ ball (0 : ℂ) r
    from ?_]
  rw [show ⇑s = Prod.map id (r • ·) from rfl, prodMap_image_prod, image_id, image_smul,
    smul_unitBall_of_pos hr]

/-- If the universal covers of all concentric exteriors of a tube in the three-sphere are
exhausted by balls, then the complement of the core is universally covered by space and is
aspherical. -/
theorem knot_complement_aspherical_of_exterior_covers {K : Set SphereThree}
    {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f) (hfK : (range fun z => f (z, 0)) = K)
    (h : ∀ r : ℝ, 0 < r → ∀ (V : Type) [TopologicalSpace V]
      (g : V → ↥(f '' (univ ×ˢ ball (0 : ℂ) r))ᶜ),
        IsUniversalCover g → IsBallExhausted 3 (univ : Set V)) :
    (∀ x : ↥Kᶜ, IsEilenbergMacLaneSpaceOne (FundamentalGroup ↥Kᶜ x) ↥Kᶜ) ∧
      ∃ p : EuclideanSpace ℝ (Fin 3) → ↥Kᶜ, IsUniversalCover p := by
  refine knot_complement_aspherical_of_isBallExhausted hf hfK fun r hr W _ q hq => ?_
  obtain ⟨τ, hτ, hτK, hext⟩ := exists_isTube_radius hf hr
  have hcore : tubeCore τ = K := hτK.trans hfK
  subst hcore
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  rw [← hext]
  refine hτ.isBallExhausted_preimage_knotExterior hq ?_
  rw [hext]
  exact fun V _ g hg => h r hr V g hg

end Canon
