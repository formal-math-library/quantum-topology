import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData
import Canon.Lemmas.MainEquivalence.Torsors.RootValues
import Canon.Lemmas.MainEquivalence.VacuumCharacter.OrbitTransitions
import Canon.Lemmas.MainEquivalence.VacuumCharacter.ScaledCharts
import Canon.Lemmas.MainEquivalence.VacuumCharacter.SimplePoles

/-!
# Normalised charts of the torus bundle of the vacuum

The torus bundle `ρ(ω)` has sections on two charts at a rational point for which the character of
the stack of bundles with this torus bundle takes the function with a simple pole to one, for each
simple root: its line is the canonical bundle, so the value is not zero by the residue theorem, and
constant points of the torus have any values at the simple roots.

## Main results

* `LanglandsStatement.exists_normalisedCharts`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus ClassicalLanglands
open ClassicalLanglands.CurveBridge
open Multiplicative (ofAdd)
open scoped TensorProduct

namespace LanglandsStatement

open BunUnipotent BunUnipotent.Cospan

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  (ht : IsUniformizerAt x t) {θ : X.left.Modules}
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {ι Y : Type u} [Finite ι] [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base}

/-- **Normalised charts** of the bundle `ρ(ω)` at a point: the linear form of each simple root has
the value one at the simple pole. -/
theorem exists_normalisedCharts
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hF : IsRhoTorsor P.toBorelTorus θ F) (hχ : IsRootCharacter P F χ) (hG : IsReductive k H)
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) (hD : D.torus = P.torus)
    (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hb : P.HasBasedRootDatum D.P b) :
    ∃ (R₀ R₁ R : CommAlgCat.{u} k) (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (c : TwoCharts Λ X F R₀ R₁ R a₀ a₁)
      (q : PointParameter ht c.chart₀ c.chart₁) (ξ a : P.simpleRoots → H ⧸ P.borel)
      (l : P.simpleRoots → Module.Dual k R) (i : P.simpleRoots ≃ b.support) (κ : P.simpleRoots → k),
      (∀ β, IsSimpleRootCoordinate P β.1 (ξ β) (a β)) ∧
      (∀ β, D.HasRootValue P (a β) (i β) (κ β)) ∧
      (∀ β o₀ o₁, l β (a₀ o₀ - c.point (ofAdd β.1) * a₁ o₁) = 0) ∧
      (∀ β, κ β * l β (c.point (ofAdd β.1) * ((c.isUnit_parameter q).unit⁻¹ : Rˣ)) = 1) ∧
      ∀ (A : BunUnipotentPoint P.toBorelTorus X F)
        (e₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot)
        (e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot)
        (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A.borel.algebra)),
        (c.frame A.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
          P.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g) →
        lineValue χ A = transitionForm l a g := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h, _, c, hc₀, hc₁, ⟨q⟩⟩ := exists_pointTwoCharts ht F
  obtain ⟨ξ, a, l, hl, hχ'⟩ := hχ.exists_linearForm c hG hr
  let i : P.simpleRoots ≃ b.support := (Equiv.setCongr hb.image_support.symm).trans
    (Equiv.Set.image D.P.root b.support D.P.root.injective).symm
  have hi (β) : D.P.root (i β) = β.1 := congrArg Subtype.val
    ((Equiv.Set.image D.P.root b.support D.P.root.injective).apply_symm_apply _)
  have hP := (hb.isReduced_and_positiveRoots_eq hG).2
  have hκ (β) : ∃ κ : k, κ ≠ 0 ∧ D.HasRootValue P (a β) (i β) κ :=
    (hl β).1.exists_hasRootValue hG hD (fun j hj ↦ hP ▸ Set.mem_image_of_mem _ ((hpos j).1 hj))
      ((hpos _).2 (b.isPos_of_mem_support (i β).2)) (hi β)
  choose κ hκ₀ hκ using hκ
  let R := chartAlg X.hom (U₀ ⊓ U₁)
  let p (β : P.simpleRoots) : R := c.point (ofAdd β.1) * ((c.isUnit_parameter q).unit⁻¹ : Rˣ)
  have hp (β) : l β (p β) ≠ 0 := fun h' ↦ by
    obtain ⟨o₀, o₁, ho⟩ := ((hl β).2.2 _).1 h'
    exact not_exists_simplePole h₀ h₁ hcov h hc₀ hc₁ q ((hF β.1).some ≪≫ eqToIso (congrArg
      (integralPower θ) (finsum_positiveCoroots_eq_two P hG β.2)) ≪≫
        (nonempty_integralPower_two_iso θ).some ≪≫ hθω.some) o₀ o₁ ho
  obtain ⟨s, hs⟩ := b.exists_hom_units_root fun j ↦
    (Units.mk0 _ (mul_ne_zero (hκ₀ (i.symm j)) (hp (i.symm j))))⁻¹
  refine ⟨_, _, _, _, _, c.scale ((Units.coeHom k).comp s), q, ξ, a, l, i, κ, fun β ↦ (hl β).1, hκ,
    fun β o₀ o₁ ↦ ((hl β).2.2 _).2 ⟨o₀, (s (ofAdd β.1) : k) • o₁, ?_⟩, fun β ↦ ?_,
    fun A e₀ e₁ g ht ↦ hχ' A e₀ _ g (c.isTransition_of_scale _
      (torusInclusion_borelProjection hr) ht)⟩
  · refine congrArg (chartAlgRes X.hom inf_le_left o₀ - ·) ?_
    refine Eq.trans ?_ (congrArg (c.point (ofAdd β.1) * ·) (map_smul (chartAlgRes X.hom
      inf_le_right).hom (s (ofAdd β.1) : k) o₁)).symm
    rw [Algebra.smul_def]
    exact mul_assoc _ _ _
  have h : (c.scale ((Units.coeHom k).comp s)).point (ofAdd β.1) *
      (((c.scale ((Units.coeHom k).comp s)).isUnit_parameter q).unit⁻¹ : Rˣ) =
        (s (ofAdd β.1) : k) • p β := by
    rw [Algebra.smul_def]
    exact (mul_right_comm (c.point (ofAdd β.1)) (algebraMap k R (s (ofAdd β.1))) _).trans
      (mul_comm _ _)
  have h' : (s (ofAdd β.1) : k) = (κ β * l β (p β))⁻¹ := by
    have := congrArg Units.val (hs (i β))
    rw [hi, Units.val_inv_eq_inv_val, Units.val_mk0, Equiv.symm_apply_apply] at this
    exact this
  refine (congrArg (fun z ↦ κ β * l β z) h).trans ?_
  rw [map_smul, h', smul_eq_mul, mul_left_comm]
  exact inv_mul_cancel₀ (mul_ne_zero (hκ₀ β) (hp β))

end LanglandsStatement
