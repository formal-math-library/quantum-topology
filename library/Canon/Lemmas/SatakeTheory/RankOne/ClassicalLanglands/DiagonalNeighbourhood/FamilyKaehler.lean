import Canon.Lemmas.ClassicalLanglands.DiagonalNeighbourhood.AffineKaehler
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Crystal.FamilyConnection

/-!
# Differentials along the first factor of a product

For a field `K` over the base field the functions on the product of the first neighbourhood of
`X` with `Spec K` that vanish on the diagonal are, over an affine open of `X_K`, its differentials
over `K`.

## Main results

* `AlgebraicGeometry.Scheme.diagonalNeighbourhood.exists_familyKaehlerSections`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ClassicalLanglands.CurveBridge (constants)

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.diagonalNeighbourhood

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.diagonalNeighbourhood

variable {k : Type u} [Field k]

/-- A description of the square zero kernel of restriction along a section moves along an
isomorphism of schemes. -/
theorem exists_kernelHom_of_iso {Y N₀ N : Scheme.{u}} (v : N₀ ⟶ N) [IsIso v] {p₀ q₀ : N₀ ⟶ Y}
    {δ₀ : Y ⟶ N₀} {p q : N ⟶ Y} {δ : Y ⟶ N} (hp : v ≫ p = p₀) (hq : v ≫ q = q₀)
    (hδ : δ₀ ≫ v = δ) {W : Y.Opens} {U : N.Opens} (hU : U ≤ p ⁻¹ᵁ W) (h₁ : U ≤ q ⁻¹ᵁ W)
    (h₀ : W ≤ δ ⁻¹ᵁ U) (e₀ : v ⁻¹ᵁ U ≤ p₀ ⁻¹ᵁ W) (e₁ : v ⁻¹ᵁ U ≤ q₀ ⁻¹ᵁ W)
    (e₂ : W ≤ δ₀ ⁻¹ᵁ v ⁻¹ᵁ U) {M : Type u} [AddCommGroup M] [Module Γ(Y, W) M]
    (d : Γ(Y, W) → M) (θ : M →+ Γ(N₀, v ⁻¹ᵁ U)) (hi : Function.Injective θ)
    (h0 : ∀ ω, δ₀.appLE _ W e₂ (θ ω) = 0)
    (hs : ∀ x, δ₀.appLE _ W e₂ x = 0 → ∃ ω, θ ω = x)
    (hsq : ∀ x y, δ₀.appLE _ W e₂ x = 0 → δ₀.appLE _ W e₂ y = 0 → x * y = 0)
    (hsmul : ∀ (b : Γ(Y, W)) (ω : M), θ (b • ω) = p₀.appLE W _ e₀ b * θ ω)
    (hD : ∀ b, θ (d b) = q₀.appLE W _ e₁ b - p₀.appLE W _ e₀ b) :
    ∃ θ : M →+ Γ(N, U), Function.Injective θ ∧
      (∀ ω, δ.appLE U W h₀ (θ ω) = 0) ∧
      (∀ x, δ.appLE U W h₀ x = 0 → ∃ ω, θ ω = x) ∧
      (∀ x y, δ.appLE U W h₀ x = 0 → δ.appLE U W h₀ y = 0 → x * y = 0) ∧
      (∀ (b : Γ(Y, W)) (ω : M), θ (b • ω) = p.appLE W U hU b * θ ω) ∧
      ∀ b, θ (d b) = q.appLE W U h₁ b - p.appLE W U hU b := by
  subst hp hq hδ
  let r := v.app U
  have hr : Function.Bijective r := ConcreteCategory.bijective_of_isIso r
  let e := RingEquiv.ofBijective r.hom hr
  have hdiag : ∀ x, (δ₀ ≫ v).appLE _ W h₀ x = δ₀.appLE _ W e₂ (r x) := fun x =>
    (ConcreteCategory.congr_hom (app_comp_appLE_of_eq rfl U W e₂ h₀) x).symm
  have hfst : ∀ b, r (p.appLE W _ hU b) = (v ≫ p).appLE W _ e₀ b := fun b =>
    ConcreteCategory.congr_hom (appLE_comp_app_of_eq rfl W _ hU e₀) b
  have hsnd : ∀ b, r (q.appLE W _ h₁ b) = (v ≫ q).appLE W _ e₁ b := fun b =>
    ConcreteCategory.congr_hom (appLE_comp_app_of_eq rfl W _ h₁ e₁) b
  have hes : ∀ x, r (e.symm x) = x := e.apply_symm_apply
  refine ⟨e.symm.toAddEquiv.toAddMonoidHom.comp θ, e.symm.injective.comp hi,
    fun ω => (hdiag _).trans ((congrArg _ (hes _)).trans (h0 ω)), fun x hx => ?_,
    fun x y hx hy => hr.1 ?_, fun b ω => hr.1 ?_, fun b => hr.1 ?_⟩
  · obtain ⟨ω, hω⟩ := hs (r x) ((hdiag x).symm.trans hx)
    exact ⟨ω, hr.1 ((hes _).trans hω)⟩
  · rw [map_mul, map_zero]
    exact hsq _ _ ((hdiag x).symm.trans hx) ((hdiag y).symm.trans hy)
  · refine (hes _).trans ((hsmul b ω).trans ?_)
    rw [map_mul, hfst]
    exact congrArg _ (hes _).symm
  · refine (hes _).trans ((hD b).trans ?_)
    rw [map_sub, hfst, hsnd]

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {K : Type u} [Field K]
  (t : Spec (.of K) ⟶ Spec (CommRingCat.of k))

/-- The second projection to the parameters is separated. -/
instance isSeparated_snd_left :
    IsSeparated (CartesianMonoidalCategory.snd X (Over.mk t)).left :=
  inferInstanceAs (IsSeparated (pullback.snd X.hom t))

/-- **Over an affine open of `X_K` the functions on the neighbourhood times `Spec K` that vanish
on the diagonal are the differentials over `K`.** -/
theorem exists_familyKaehlerSections {W : (X ⊗ Over.mk t).left.Opens} (hW : IsAffineOpen W)
    (U : (firstOver X ⊗ Over.mk t).left.Opens)
    (hU : U = (firstFst X ▷ Over.mk t).left ⁻¹ᵁ W)
    (h₁ : U ≤ (firstSnd X ▷ Over.mk t).left ⁻¹ᵁ W)
    (h₀ : W ≤ (firstDiag X ▷ Over.mk t).left ⁻¹ᵁ U) :
    letI := (constants (CartesianMonoidalCategory.snd X (Over.mk t)).left W).toAlgebra
    ∃ θ : Ω[Γ((X ⊗ Over.mk t).left, W)⁄K] →+ Γ((firstOver X ⊗ Over.mk t).left, U),
      Function.Injective θ ∧
      (∀ ω, (firstDiag X ▷ Over.mk t).left.appLE U W h₀ (θ ω) = 0) ∧
      (∀ x, (firstDiag X ▷ Over.mk t).left.appLE U W h₀ x = 0 → ∃ ω, θ ω = x) ∧
      (∀ x y, (firstDiag X ▷ Over.mk t).left.appLE U W h₀ x = 0 →
        (firstDiag X ▷ Over.mk t).left.appLE U W h₀ y = 0 → x * y = 0) ∧
      (∀ (b : Γ((X ⊗ Over.mk t).left, W)) (ω : Ω[Γ((X ⊗ Over.mk t).left, W)⁄K]),
        θ (b • ω) = (firstFst X ▷ Over.mk t).left.appLE W U hU.le b * θ ω) ∧
      ∀ b, θ (KaehlerDifferential.D K Γ((X ⊗ Over.mk t).left, W) b) =
        (firstSnd X ▷ Over.mk t).left.appLE W U h₁ b -
          (firstFst X ▷ Over.mk t).left.appLE W U hU.le b := by
  obtain ⟨v, hv₁, hv₂, hv₀, hv⟩ := SchemeTorsor.exists_neighbourhoodMap X (Over.mk t)
  have : IsIso v.left := (Over.forget _).map_isIso v
  let f : (X ⊗ Over.mk t).left ⟶ Spec (.of K) := (CartesianMonoidalCategory.snd X (Over.mk t)).left
  let v₀ : diagonalNeighbourhood f 1 ⟶ (firstOver X ⊗ Over.mk t).left := v.left
  have : IsIso v₀ := this
  have hp : v₀ ≫ (firstFst X ▷ Over.mk t).left = diagonalNeighbourhood.fst f 1 :=
    (congrArg CommaMorphism.left hv₁).trans (Category.comp_id _)
  have hq : v₀ ≫ (firstSnd X ▷ Over.mk t).left = diagonalNeighbourhood.snd f 1 :=
    (congrArg CommaMorphism.left hv₂).trans (Category.comp_id _)
  have hδ : diagonalNeighbourhood.diag f 1 ≫ v₀ = (firstDiag X ▷ Over.mk t).left :=
    (congrArg CommaMorphism.left hv₀).trans (Category.id_comp _)
  have e₀ : v₀ ⁻¹ᵁ U = diagonalNeighbourhood.fst f 1 ⁻¹ᵁ W :=
    by rw [hU, ← Scheme.Hom.comp_preimage, hp]
  have e₁ : v₀ ⁻¹ᵁ U ≤ diagonalNeighbourhood.snd f 1 ⁻¹ᵁ W := by rw [e₀, preimage_fst_eq_snd]
  have e₂ : W ≤ diagonalNeighbourhood.diag f 1 ⁻¹ᵁ v₀ ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, hδ]
    exact h₀
  obtain ⟨θ, hi, h0, hs, hsq, hsmul, hD⟩ :=
    exists_kaehlerSections f hW (v₀ ⁻¹ᵁ U) e₀ e₁ e₂
  let _ := (constants f W).toAlgebra
  exact exists_kernelHom_of_iso v₀ hp hq hδ hU.le h₁ h₀ e₀.le e₁ e₂
    (KaehlerDifferential.D K Γ((X ⊗ Over.mk t).left, W)) θ hi h0 hs hsq hsmul hD

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.diagonalNeighbourhood

end
