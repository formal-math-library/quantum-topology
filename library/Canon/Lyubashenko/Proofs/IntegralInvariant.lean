import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Bridge.Proofs.Kirby.SurgeryExistence
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lyubashenko.Proofs.Contraction.AbsorbIntegral
import Canon.Lyubashenko.Proofs.Contraction.LinkNumberBridge
import Canon.Lyubashenko.Proofs.Contraction.Opening
import Canon.Lyubashenko.Proofs.CutExistence
import Canon.Lyubashenko.Proofs.SphereLinkBridge
import Canon.Lyubashenko.Proofs.SurgeryAlgebra
import Canon.Lyubashenko.Proofs.UnknotValue
import Canon.TensorCat.CoendTwist

/-!
# The invariant of closed oriented 3-manifolds that an integral of the coend gives

The number of a link of the sphere is the contraction of a framed link of period one. For an
integral of the coend which the antipode fixes it is unchanged by band slides, so that after
division by the values of the kinked circles it is invariant under Kirby equivalence.

## Main results

* `Lyubashenko.exists_connected_isSurgery`, `Lyubashenko.exists_sphereLink_isSurgery`: surgery on
  framed links gives the closed connected oriented 3-manifolds.
* `Lyubashenko.exists_manifoldInvariant`: invariants of manifolds from numbers of framed links.
* `Lyubashenko.exists_integralInvariant`: the invariant that an integral gives.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory MonoidalCategory
open Lyubashenko.Contraction

universe v

namespace Lyubashenko

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {n : ℕ}

/-- Surgery on a framed link of the sphere gives a closed connected oriented manifold. -/
theorem exists_connected_isSurgery
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      ConnectedSpace M.carrier ∧ Kirby.IsSurgery L M.carrier M.orientation := by
  obtain ⟨F, e, h⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨N, -, hS⟩ := Kirby.exists_isSurgery_and_isSurgeryPresentation (F := F) (e := e) h
  exact ⟨{ carrier := N.carrier, orientation := Manifold.Orientation.ofOther N.orientation },
    hS.connectedSpace, hS⟩

/-- Every closed connected oriented manifold is surgery on a framed link of the sphere. -/
theorem exists_sphereLink_isSurgery (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M.carrier M.orientation :=
  let ⟨n, L, h⟩ := Aarhus.exists_isSurgery M
  ⟨n, L.toSphere, h⟩

/-- A framed link of space in period one. -/
noncomputable abbrev periodOne (K : Knot.FramedLink (ℝ × ℝ × ℝ) n) : Canon.SpatialFramedLink :=
  (K.mapLinear TangleB.tripleOfEuclid.symm).toPeriodOneFramed

/-- A number attached to the surgery presentations of manifolds that the oriented manifold
determines is an invariant of the manifold. -/
theorem exists_manifoldInvariant {R : Type*} [Nonempty R]
    (v : ∀ n : ℕ, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → R)
    (hv : ∀ (n n' : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
      (M M' : BordismB.ClosedOrientedManifold 3) (h : M.carrier ≃ₜ M'.carrier),
      Kirby.IsSurgery L M.carrier M.orientation → Kirby.IsSurgery L' M'.carrier M'.orientation →
      M.orientation.HomeomorphPreserves M'.orientation h → v n L = v n' L') :
    ∃ Z : BordismB.ClosedOrientedManifold 3 → R,
      (∀ (M M' : BordismB.ClosedOrientedManifold 3) (h : M.carrier ≃ₜ M'.carrier),
        M.orientation.HomeomorphPreserves M'.orientation h → Z M = Z M') ∧
      ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (M : BordismB.ClosedOrientedManifold 3), Kirby.IsSurgery L M.carrier M.orientation →
          Z M = v n L := by
  classical
  let r (M : BordismB.ClosedOrientedManifold 3) (z : R) : Prop :=
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M.carrier M.orientation ∧ z = v n L
  have hr : ∀ (M M' : BordismB.ClosedOrientedManifold 3) (h : M.carrier ≃ₜ M'.carrier),
      M.orientation.HomeomorphPreserves M'.orientation h → ∀ z : R, r M z → r M' z := by
    rintro M M' h hh z ⟨n, L, hL, rfl⟩
    have := hL.connectedSpace
    have : ConnectedSpace M'.carrier := h.surjective.connectedSpace h.continuous
    obtain ⟨n', L', hL'⟩ := exists_sphereLink_isSurgery M'
    exact ⟨n', L', hL', hv n n' L L' M M' h hL hL' hh⟩
  refine ⟨fun M => Classical.epsilon (r M), fun M M' h hh => ?_, fun n L M hL => ?_⟩
  · have : r M = r M' := funext fun z => propext ⟨hr M M' h hh z, hr M' M h.symm
      (hh.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint) z⟩
    simp only [this]
  · obtain ⟨n', L', hL', h⟩ := Classical.epsilon_spec (p := r M) ⟨v n L, n, L, hL, rfl⟩
    exact h.trans (hv n' n L' L M M (Homeomorph.refl _) hL' hL
      (Manifold.Orientation.homeomorphPreserves_id _))

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {m : F ⊗ F ⟶ F}
  {ε : F ⟶ 𝟙_ C} {γ θF θF' : F ⟶ F} {Λ : 𝟙_ C ⟶ F} {dp dm : k}

/-- **The invariant that an integral of the coend gives.** In a ribbon category with
`End 𝟙 = k` let `Λ` be a two-sided integral of the coend that the antipode fixes, with nonzero
twist values `δ₊` and `δ₋`. These are the values at the unknots with framings `±1`, every framed
link `L` has exactly one value `τ(L, Λ)`, and `δ₊^(-n₊) δ₋^(-n₋) τ(L, Λ)` is an invariant of the
oriented manifold that surgery on `L` gives. -/
theorem exists_integralInvariant (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hθ : TensorCat.IsRibbon θ) (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε)
    (hγ : TensorCat.IsDualCoendAntipode (𝟭 C) F i γ) (hθF : TensorCat.IsCoendTwist θ hF θF)
    (hθF' : TensorCat.IsCoendTwist θ.symm hF θF') (hΛ : TensorCat.IsTwoSidedIntegral m ε Λ)
    (hΛγ : Λ ≫ γ = Λ) (hdp : Λ ≫ θF ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF' ≫ ε = dm • 𝟙 (𝟙_ C))
    (hp0 : dp ≠ 0) (hm0 : dm ≠ 0) :
    IsSphereLinkValue k hθ hF Λ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 1⟩ dp ∧
    IsSphereLinkValue k hθ hF Λ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => -1⟩ dm ∧
    ∃ Z : BordismB.ClosedOrientedManifold 3 → k,
      (∀ (M M' : BordismB.ClosedOrientedManifold 3) (h : M.carrier ≃ₜ M'.carrier),
        M.orientation.HomeomorphPreserves M'.orientation h → Z M = Z M') ∧
      ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        ∃ τ : k, (∀ t : k, IsSphereLinkValue k hθ hF Λ L t ↔ t = τ) ∧
          ∀ M : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L M.carrier M.orientation →
            Z M = (dp ^ ((L.toLink.linkingMatrix L.framing).map
                (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
              (dm ^ ((L.toLink.linkingMatrix L.framing).map
                (Int.cast : ℤ → ℝ)).negInertia)⁻¹ * τ := by
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  have hend : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C) := fun f =>
    (hk.2 f).imp fun c hc => hc.symm.trans (Algebra.algebraMap_eq_smul_one c)
  have hid : ∀ a b : k, a • 𝟙 (𝟙_ C) = b • 𝟙 (𝟙_ C) → a = b := fun a b h =>
    hk.1 ((Algebra.algebraMap_eq_smul_one a).trans
      (Eq.trans h (Algebra.algebraMap_eq_smul_one b).symm))
  let _ := TensorCat.toOtherRibbonCategory θ hθ
  have hj := TensorCat.isRightDualCoend_toRightCoendLeg hF
  have hab := isAbsorbing_integral hθ hF hγ hm he hΛ hΛγ
  have hrev := isReversalFixed_integral hθ hF hγ he hΛγ
  have hkink : ∀ o, kinkVal (TensorCat.toRightCoendLeg i) Λ o =
      (bif o then dp else dm) • 𝟙 (𝟙_ C) := fun o => by
    rw [kinkVal_toRightCoendLeg hθ hF he hθF hθF' Λ o]
    cases o
    exacts [hdm, hdp]
  have hval : ∀ {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      {t : k}, IsSphereLinkValue k hθ hF Λ L t → ∃ K : Knot.FramedLink (ℝ × ℝ × ℝ) n,
        L.IsotopicB (Knot.IntFramedLink.ofPeriodOne (periodOne K) (Equiv.refl _)).toSphere ∧
          linkVal (TensorCat.toRightCoendLeg i) Λ (periodOne K) = t • 𝟙 (𝟙_ C) := by
    rintro n L t ⟨K, hK, f, hf, Φ, hΦ, ht⟩
    exact ⟨K, hK.exists_isotopicB, (linkNumber_eq_linkVal hθ hF hrev hΦ).symm.trans ht⟩
  have hex : ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ τ : k, ∀ t : k, IsSphereLinkValue k hθ hF Λ L t ↔ t = τ := fun n L => by
    obtain ⟨K, f, hK, hf⟩ :=
      exists_presentsSphereLink_isCutTangle_of_opening exists_cutTangle_opening L
    obtain ⟨Φ, hΦ, -⟩ := hf.existsUnique_isInducedMorphism hθ hF
    obtain ⟨τ, ht⟩ := hend (linkNumber hθ (𝟭 C) hΦ Λ)
    have hτ : IsSphereLinkValue k hθ hF Λ L τ := ⟨K, hK, f, hf, Φ, hΦ, ht⟩
    refine ⟨τ, fun t => ⟨fun h => ?_, fun h => h ▸ hτ⟩⟩
    obtain ⟨K, hK, e⟩ := hval hτ
    obtain ⟨K', hK', e'⟩ := hval h
    refine hid _ _ (e'.symm.trans (Eq.trans ?_ e))
    exact linkVal_congr hj hrev ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere
      _ _).2 (hK'.symm.trans hK))
  choose τ hτ using hex
  have hunknot : ∀ o : Bool, IsSphereLinkValue k hθ hF Λ
      ⟨Knot.unknot.toSphere, fun _ : Fin 1 => kinkFraming o⟩ (bif o then dp else dm) := fun o => by
    obtain ⟨K, hK, ht⟩ := hval ((hτ 1 ⟨Knot.unknot.toSphere, fun _ => kinkFraming o⟩ _).2 rfl)
    exact (hτ _ _ _).2 (hid _ _
      (ht.symm.trans ((linkVal_of_isotopicB_unknot hj hrev o hK).trans (hkink o)))).symm
  obtain ⟨Z, hZ, hZL⟩ := exists_manifoldInvariant (fun n L =>
    (dp ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
      (dm ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ * τ n L)
    fun n n' L L' M M' h hS hS' hh => by
      obtain ⟨K, hK, e⟩ := hval ((hτ n L _).2 rfl)
      obtain ⟨K', hK', e'⟩ := hval ((hτ n' L' _).2 rfl)
      have := normLinkVal_eq_of_isKirbyEquivalent hj hrev hab hp0 hm0 hkink
        (isKirbyEquivalent_of_homeomorphPreserves hS hS' hK hK' h hh)
      simp only [normLinkVal, e, e'] at this
      rw [← hK.posInertia_linkingMatrix_eq, ← hK.negInertia_linkingMatrix_eq,
        ← hK'.posInertia_linkingMatrix_eq, ← hK'.negInertia_linkingMatrix_eq,
        Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne,
        Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne,
        Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne,
        Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne]
      exact hid _ _ ((mul_smul _ _ _).trans (this.trans (mul_smul _ _ _).symm))
  exact ⟨hunknot true, hunknot false, Z, hZ, fun n L => ⟨τ n L, hτ n L, hZL n L⟩⟩

end Lyubashenko
