import Canon.Lemmas.MainEquivalence.RootRatio.TwistedPair
import Canon.Lemmas.LanglandsTheory.DetRatio.LineValues
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback

/-!
# The two-chart complex of a twisted bundle by generators

A line bundle `N` on a curve has generators on two opens.  The products with these identify the
complex of the bundle of a representation, twisted by the function by which they differ, with the
complex of the product of the bundle with `N`.

## Main definitions

* `MainEquivalence.RootRatio.tensorSection`: products with a section of `N`.
* `MainEquivalence.RootRatio.twistSquare`: the map of the complexes.

## Main results

* `MainEquivalence.RootRatio.isQuis_twistSquare`
* `MainEquivalence.RootRatio.twistedBundleComparison_tensorSection`: inverse images of products.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {N : X.left.Modules}

/-- A section from the curve on a box. -/
abbrev curveSection (S : Over (Spec (CommRingCat.of k))) (W : S.left.Opens) {U : X.left.Opens}
    (l : Γ(N, U)) :
    Γ((Scheme.Modules.pullback (X := Total X.hom S) (pullback.fst X.hom S.hom)).obj N,
      box X.hom S U W) :=
  Scheme.Modules.pullbackSectionHom (X := Total X.hom S) (pullback.fst X.hom S.hom) N
    (V := box X.hom S U W) inf_le_left l

/-- Sections from the curve restrict. -/
theorem res_curveSection (S : Over (Spec (CommRingCat.of k))) (W : S.left.Opens)
    {U U' : X.left.Opens} (h : U' ≤ U) (l : Γ(N, U)) :
    Scheme.Modules.res _ (box_mono h le_rfl) (curveSection S W l) =
      curveSection S W (N.res h l) :=
  (Scheme.Modules.res_pullbackSection N _ _ l).trans
    (Scheme.Modules.pullbackSection_res N inf_le_left h l).symm

/-- A multiple of a section from the curve. -/
theorem curveSection_smul (S : Over (Spec (CommRingCat.of k))) (W : S.left.Opens)
    {U : X.left.Opens} (g : Γ(X.left, U)) (l : Γ(N, U)) :
    curveSection S W (g • l) = boxFunction W X.hom U g • curveSection S W l :=
  Scheme.Modules.pullbackSection_smul _ _ _ _

variable (P : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (V : FDComod.{u, u} k H) (W : P.base.left.Opens) {U U₀ U₁ : X.left.Opens}

/-- Products with a section of a line bundle from the curve. -/
def tensorSection (l : Γ(N, U)) :
    Γ((show (Total X.hom P.base).Modules from P.torsor.associatedBundle V),
        box X.hom P.base U W) →ₗ[Γ(P.base.left, W)]
      Γ(Bun.twistedBundle V N P, box X.hom P.base U W) where
  toFun m := Scheme.Modules.tmul (M := P.torsor.associatedBundle V) m (curveSection P.base W l)
  map_add' m m' := Scheme.Modules.add_tmul_left (M := P.torsor.associatedBundle V) m m' _
  map_smul' r m := Scheme.Modules.smul_tmul_left (M := P.torsor.associatedBundle V)
    ((pullback.snd X.hom P.base.hom).appLE W (box X.hom P.base U W) (box_le_preimage U W) r) m _

variable {P V W}

/-- Products restrict. -/
theorem res_tensorSection {U' : X.left.Opens} (h : U' ≤ U) (l : Γ(N, U))
    (m : Γ((show (Total X.hom P.base).Modules from P.torsor.associatedBundle V),
      box X.hom P.base U W)) :
    (Bun.twistedBundle V N P).res (box_mono h le_rfl) (tensorSection P V W l m) =
      tensorSection P V W (N.res h l)
        ((P.torsor.associatedBundle V).res (box_mono (f := X.hom) h le_rfl) m) := by
  refine (Scheme.Modules.res_tmul (M := P.torsor.associatedBundle V) (box_mono h le_rfl) m
    _).trans ?_
  exact congrArg (Scheme.Modules.tmul (M := P.torsor.associatedBundle V) _)
    (res_curveSection P.base W h l)

/-- The product with a multiple of a section. -/
theorem tensorSection_smul (g : Γ(X.left, U)) (l : Γ(N, U))
    (m : Γ((show (Total X.hom P.base).Modules from P.torsor.associatedBundle V),
      box X.hom P.base U W)) :
    tensorSection P V W (g • l) m =
      tensorSection P V W l (boxFunction W X.hom U g • m) := by
  show Scheme.Modules.tmul (M := P.torsor.associatedBundle V) m (curveSection P.base W (g • l)) =
    Scheme.Modules.tmul (M := P.torsor.associatedBundle V) (boxFunction W X.hom U g • m) _
  rw [curveSection_smul]
  exact (Scheme.Modules.tmul_smul_right (M := P.torsor.associatedBundle V) _ m _).trans
    (Scheme.Modules.smul_tmul_left (M := P.torsor.associatedBundle V) _ m _).symm

/-- Products with a generator are bijective over affine opens. -/
theorem bijective_tmul_of_isGenerator {S : Scheme.{u}} {M N : S.Modules} {U : S.Opens}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (hU : IsAffineOpen U) {l : Γ(N, U)}
    (hl : Scheme.Modules.IsGenerator N l) :
    Function.Bijective fun m : Γ(M, U) => Scheme.Modules.tmul m l := by
  let e : Γ(S, U) ≃ₗ[Γ(S, U)] Γ(N, U) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ l) (by
      have h := hl U le_rfl
      simp only [Scheme.Modules.res_self] at h
      exact h)
  have h := (Scheme.Modules.bijective_tmulLinear (M := M) (N := N) hU).comp
    ((TensorProduct.rid Γ(S, U) Γ(M, U)).symm ≪≫ₗ e.lTensor Γ(M, U)).bijective
  convert h using 1
  funext m
  show _ = Scheme.Modules.tmulLinear M N U (m ⊗ₜ[Γ(S, U)] ((1 : Γ(S, U)) • l))
  rw [one_smul]
  rfl

/-- Products with a generator are bijective on affine boxes. -/
theorem bijective_tensorSection [N.IsQuasicoherent] {l : Γ(N, U)}
    (hl : Scheme.Modules.IsGenerator N l) (hA : IsAffineOpen (box X.hom P.base U W)) :
    Function.Bijective (tensorSection P V W l) := by
  have := P.torsor.isQuasicoherent_associatedBundle V
  have := Scheme.Modules.isQuasicoherent_pullback_obj
    (X := Total X.hom P.base) (pullback.fst X.hom P.base.hom) N
  exact bijective_tmul_of_isGenerator (M := P.torsor.associatedBundle V) hA
    (hl.pullbackSection_of_le (X := Total X.hom P.base) _ inferInstance inf_le_left)

variable (P V W) {g : Γ(X.left, U₀ ⊓ U₁)} {l₀ : Γ(N, U₀)} {l₁ : Γ(N, U₁)}

/-- The products with two sections that differ by a function on the overlap, as a map of
complexes. -/
def twistSquare (hg : N.res inf_le_right l₁ = g • N.res inf_le_left l₀) :
    _root_.DetCohomology.Square
      (twistedDiff (f := X.hom) (P.torsor.associatedBundle V) W U₀ U₁ g)
      (pairDiff (Bun.twistedBundle V N P) W U₀ U₁) where
  φ₀ := (tensorSection P V W l₀).prodMap (tensorSection P V W l₁)
  φ₁ := tensorSection P V W (N.res inf_le_left l₀)
  comm m := by
    rw [pairDiff_apply, twistedDiff_apply, map_sub]
    refine congrArg₂ (· - ·) ?_ (res_tensorSection inf_le_left l₀ m.1)
    exact (res_tensorSection inf_le_right l₁ m.2).trans
      ((congrArg (fun l => tensorSection P V W l _) hg).trans (tensorSection_smul g _ _))

/-- A map of complexes with bijective components is bijective on cohomology. -/
theorem isQuis_of_bijective {R : Type*} [CommRing R] {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀]
    [AddCommGroup M₁] [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀]
    [Module R N₁] {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {φ : _root_.DetCohomology.Square d d'}
    (h₀ : Function.Bijective φ.φ₀) (h₁ : Function.Bijective φ.φ₁) : φ.IsQuis where
  inj₀ m _ h := h₀.1 (h.trans (map_zero _).symm)
  surj₀ n hn := by
    obtain ⟨m, rfl⟩ := h₀.2 n
    exact ⟨m, h₁.1 ((φ.comm m).symm.trans (hn.trans (map_zero _).symm)), rfl⟩
  inj₁ y n h := by
    obtain ⟨m, rfl⟩ := h₀.2 n
    exact ⟨m, h₁.1 ((φ.comm m).symm.trans h.symm)⟩
  surj₁ n := by
    obtain ⟨y, rfl⟩ := h₁.2 n
    exact ⟨y, 0, by rw [map_zero, add_zero]⟩

variable {P V W}

/-- **For generators the complexes have the same cohomology.** -/
theorem isQuis_twistSquare [N.IsQuasicoherent]
    (hg : N.res inf_le_right l₁ = g • N.res inf_le_left l₀)
    (hl₀ : Scheme.Modules.IsGenerator N l₀) (hl₁ : Scheme.Modules.IsGenerator N l₁)
    (h₀ : IsAffineOpen (box X.hom P.base U₀ W)) (h₁ : IsAffineOpen (box X.hom P.base U₁ W))
    (h₀₁ : IsAffineOpen (box X.hom P.base (U₀ ⊓ U₁) W)) : (twistSquare P V W hg).IsQuis :=
  isQuis_of_bijective ((bijective_tensorSection hl₀ h₀).prodMap (bijective_tensorSection hl₁ h₁))
    (bijective_tensorSection (hl₀.res inf_le_left) h₀₁)

/-- **Inverse images of products** with a section from the curve. -/
theorem twistedBundleComparison_tensorSection
    {P P' : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : P' ⟶ P)
    {W : P.base.left.Opens} {W' : P'.base.left.Opens} (h : W' ≤ φ.base.left ⁻¹ᵁ W) (l : Γ(N, U))
    (m : Γ((show (Total X.hom P.base).Modules from P.torsor.associatedBundle V),
      box X.hom P.base U W)) :
    (Bun.twistedBundleComparison V N φ).app (box X.hom P'.base U W')
        (DetCohomology.pullbackSectionHom (U := U) φ.base (Bun.twistedBundle V N P) h
          (tensorSection P V W l m)) =
      tensorSection P' V W' l
        (LanglandsSpectral.comparisonHom φ.map V (box_le_preimage_whisker φ.base U h) m) := by
  refine LanglandsTheory.LineValues.app_tmul_of_eq (totalMap X.hom φ.base)
    (M := P.torsor.associatedBundle V)
    (N := (Scheme.Modules.pullback (X := Total X.hom P.base)
      (pullback.fst X.hom P.base.hom)).obj N)
    (M' := P'.torsor.associatedBundle V)
    (N' := (Scheme.Modules.pullback (X := Total X.hom P'.base)
      (pullback.fst X.hom P'.base.hom)).obj N)
    (Bun.associatedBundleMap V φ) _ (Bun.twistedBundleComparison_eq V N φ)
    (box_le_preimage_totalMap φ.base U h) m (curveSection P.base W l)
    (LanglandsTheory.LineValues.res_associatedBundleMap_pullbackSec V φ
      (box_le_preimage_totalMap φ.base U h) (box_le_preimage_whisker φ.base U h) m)
    ((app_resSec _ _ _).symm.trans ?_)
  refine Eq.trans ?_ (Scheme.Modules.pullbackCompCongr_app_pullbackSection (Y := Total X.hom P.base)
    (W := Total X.hom P'.base) (V := box X.hom P.base U W) (totalMap_fst φ.base) N inf_le_left
    (box_le_preimage_totalMap φ.base U h) inf_le_left l)
  exact DFunLike.congr rfl rfl

end MainEquivalence.RootRatio

end
