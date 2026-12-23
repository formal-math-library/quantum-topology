import Canon.Lemmas.RingTheory.BaseChangeMapPairing
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Approximation.ModuleModel
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.Untwist

/-!
# The adjunct of the comparison `p^* N ⊗ P₀ ⟶ ρ_*(ρ^* p^* N ⊗ P)`

Let `ρ : Z ⟶ Y` be over `X` and `ι₀ : P₀ ⟶ ρ_* P` correspond to an isomorphism `ρ^* P₀ ≅ P`, as
when `P` is the universal line bundle with connection and `P₀` the Poincaré bundle. Then for
quasi-coherent `N` the comparison corresponds to an isomorphism `ρ^*(p^* N ⊗ P₀) ≅ p'^* N ⊗ P`:
on affine opens both sides are base changes of `P₀ ⊗ N`.

## Main results

* `ClassicalLanglands.isIso_homEquiv_symm_pushComparison`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X)
  (M : X.left.Modules) (P : Z.left.Modules) {U : X.left.Opens} {W : Z.left.Opens}
  (h : W ≤ p.left ⁻¹ᵁ U)

/-- The class of `t ⊗ m` is linear over the functions on `Z` in `t`. -/
theorem sheafPair_smul_left (a : Γ(Z.left, W)) (t : Γ(P, W)) (m : Γ(M, U)) :
    sheafPair p M P h (a • t) m = a • sheafPair p M P h t m :=
  (congrArg (Scheme.Modules.sheafificationSection _ _)
    ((moduleBimodule p P).smul_tmul (M := M.val) (V := ⟨U, h⟩) a t m).symm).trans
      (Scheme.Modules.sheafificationSection_smul _ _ _ _)

/-- The class of `t ⊗ m` commutes with restriction on `Z`. -/
theorem res_sheafPair {W' : Z.left.Opens} (hW : W' ≤ W) (t : Γ(P, W)) (m : Γ(M, U)) :
    (relativeTensor p M P).res hW (sheafPair p M P h t m) =
      sheafPair p M P (hW.trans h) (P.res hW t) m :=
  (Scheme.Modules.res_sheafificationSection _ hW _).trans
    (congrArg (Scheme.Modules.sheafificationSection _ _)
      ((moduleBimodule p P).restrict_tmul (M := M.val) (homOfLE hW) ⟨U, h⟩ t m))

end

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))} (p : Y ⟶ X) (ρ : Z ⟶ Y)
  {P₀ : Y.left.Modules} {P : Z.left.Modules} [P₀.IsQuasicoherent] [P.IsQuasicoherent]
  (ι₀ : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P) (N : X.left.Modules) [N.IsQuasicoherent]

open _root_.AlgebraicGeometry.Scheme.Modules (pullbackPushforwardAdjunction pullbackSectionHom
  isBaseChangeMap_pullbackSection)
open SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules (homEquiv_symm_app_pullbackSection)

/-- If `ι₀` corresponds to an isomorphism `ρ^* P₀ ≅ P`, then `pushComparison` corresponds to an
isomorphism `ρ^*(p^* N ⊗ P₀) ≅ p'^* N ⊗ P`. -/
theorem isIso_homEquiv_symm_pushComparison
    (hι : IsIso (((pullbackPushforwardAdjunction ρ.left).homEquiv _ _).symm ι₀)) :
    IsIso (((pullbackPushforwardAdjunction ρ.left).homEquiv _ _).symm
      (pushComparison p ρ ι₀ N)) := by
  let Φ := ((pullbackPushforwardAdjunction ρ.left).homEquiv _ _).symm (pushComparison p ρ ι₀ N)
  let φ₀ := ((pullbackPushforwardAdjunction ρ.left).homEquiv _ _).symm ι₀
  have : (relativeTensor p N P₀).IsQuasicoherent := isQuasicoherent_relativeTensor p N P₀
  have hbasis : ∀ (z : Z.left) (O : Z.left.Opens), z ∈ O → ∃ V : Z.left.Opens,
      (IsAffineOpen V ∧ ∃ (W : Y.left.Opens) (U : X.left.Opens), IsAffineOpen W ∧ IsAffineOpen U ∧
        V ≤ ρ.left ⁻¹ᵁ W ∧ W ≤ p.left ⁻¹ᵁ U) ∧ z ∈ V ∧ V ≤ O := by
    intro z O hz
    obtain ⟨U, hU, hzU, -⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := ⊤) (x := p.left (ρ.left z)) trivial
    obtain ⟨W, hW, hzW, hWU⟩ := Opens.isBasis_iff_nbhd.1 Y.left.isBasis_affineOpens
      (U := p.left ⁻¹ᵁ U) (x := ρ.left z) hzU
    obtain ⟨V, hV, hzV, hle⟩ := Opens.isBasis_iff_nbhd.1 Z.left.isBasis_affineOpens
      (U := O ⊓ ρ.left ⁻¹ᵁ W) (x := z) ⟨hz, hzW⟩
    exact ⟨V, ⟨hV, W, U, hW, hU, hle.trans inf_le_right, hWU⟩, hzV, hle.trans inf_le_left⟩
  refine Scheme.Modules.isIso_of_bijective_app_affine Φ _ hbasis ?_
  rintro V ⟨hV, W, U, hW, hU, hVW, hWU⟩
  have hVU : V ≤ (ρ ≫ p).left ⁻¹ᵁ U := hVW.trans (preimage_le_comp_preimage p ρ hWU)
  let := pulledModule p P₀ hWU
  let := pulledModule (ρ ≫ p) P hVU
  let u : Γ(P₀, W) →+ Γ(P, V) :=
    AddMonoidHom.mk' (fun t => P.res hVW ((ι₀.app W).hom t)) fun a b =>
      (congrArg (P.res hVW) (map_add (ι₀.app W).hom a b)).trans (map_add _ _ _)
  let e₀ : Γ((Scheme.Modules.pullback ρ.left).obj P₀, V) ≃+ Γ(P, V) :=
    AddEquiv.ofBijective (φ₀.app V).hom (ConcreteCategory.bijective_of_isIso (φ₀.app V))
  have hu : (ρ.left.appLE W V hVW).hom.IsBaseChangeMap u :=
    (isBaseChangeMap_pullbackSection ρ.left P₀ hW hV hVW).of_addEquiv (RingEquiv.refl _)
      (RingEquiv.refl _) (fun _ => rfl) (AddEquiv.refl _) e₀ (fun _ _ => rfl)
      (fun s y => Scheme.Modules.Hom.app_smul φ₀ s y)
      fun t => (homEquiv_symm_app_pullbackSection ρ.left ι₀ hVW t).symm
  let e : Γ(P₀, W) ⊗[Γ(X.left, U)] Γ(N, U) →+ Γ(relativeTensor p N P₀, W) :=
    (Scheme.Modules.sheafificationSection ((moduleBimodule p P₀).tensorObj N.val) W).comp
      (presheafPairing p N P₀ hWU)
  let e' : Γ(P, V) ⊗[Γ(X.left, U)] Γ(N, U) →+ Γ(relativeTensor (ρ ≫ p) N P, V) :=
    (Scheme.Modules.sheafificationSection ((moduleBimodule (ρ ≫ p) P).tensorObj N.val) V).comp
      (presheafPairing (ρ ≫ p) N P hVU)
  let v : Γ(relativeTensor p N P₀, W) →+ Γ(relativeTensor (ρ ≫ p) N P, V) :=
    AddMonoidHom.mk'
      (fun z => (relativeTensor (ρ ≫ p) N P).res hVW ((pushComparison p ρ ι₀ N).app W z))
      fun a b => (congrArg ((relativeTensor (ρ ≫ p) N P).res hVW)
        (map_add ((pushComparison p ρ ι₀ N).app W).hom a b)).trans (map_add _ _ _)
  have hv : (ρ.left.appLE W V hVW).hom.IsBaseChangeMap v := by
    refine hu.of_pairing (p.left.appLE U W hWU).hom (fun _ _ => rfl) (fun a m => ?_) e
      (bijective_affinePair p N P₀ hWU hU hW) (fun r t m => sheafPair_smul_left p N P₀ hWU r t m)
      e' (bijective_affinePair (ρ ≫ p) N P hVU hU hV)
      (fun r t m => sheafPair_smul_left (ρ ≫ p) N P hVU r t m) v fun t m => ?_
    · exact congrArg (· • m) (congr($(Scheme.Hom.appLE_comp_appLE ρ.left p.left U W V hWU hVW)
        a)).symm
    · refine (congrArg ((relativeTensor (ρ ≫ p) N P).res hVW)
        ((pushComparison_sheafificationSection p ρ ι₀ N W _).trans
          (pushComparisonApp_tmul p ρ ι₀ N W ⟨U, hWU⟩ t m))).trans ?_
      exact res_sheafPair (ρ ≫ p) N P (preimage_le_comp_preimage p ρ hWU) hVW _ m
  let w : Γ((Scheme.Modules.pullback ρ.left).obj (relativeTensor p N P₀), V) →ₗ[Γ(Z.left, V)]
      Γ(relativeTensor (ρ ≫ p) N P, V) :=
    { toFun := Φ.app V
      map_add' := map_add _
      map_smul' := Scheme.Modules.Hom.app_smul Φ }
  exact (isBaseChangeMap_pullbackSection ρ.left (relativeTensor p N P₀) hW hV hVW).bijective_of_comp
    hv w fun z => homEquiv_symm_app_pullbackSection ρ.left (pushComparison p ρ ι₀ N) hVW z

end SatakeTheory.RankOne.ClassicalLanglands

end
