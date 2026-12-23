import Canon.Lemmas.MainEquivalence.RootRatio.DetValues

/-!
# The determinant lines of representations have natural values

The values of the lines `D(V_P ⊗ N)` at the resolutions of the twisted two-chart complexes of `V_P`
are compatible with morphisms of points.

## Main definitions

* `MainEquivalence.RootRatio.repDetEval`: the values.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

open Scheme.Modules ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : FDComod.{u, u} k H}
  {N : X.left.Modules} {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)}
  {l₀ : Γ(N, U₀.1)} {l₁ : Γ(N, U₁.1)} (hN : N.IsVectorBundle)
  (hg : N.res inf_le_right l₁ = g • N.res inf_le_left l₀)
  (hl₀ : Scheme.Modules.IsGenerator N l₀) (hl₁ : Scheme.Modules.IsGenerator N l₁)
  (hcov : U₀.1 ⊔ U₁.1 = ⊤)

/-- The line along a morphism of points and the values at the two-chart complexes of the twisted
bundles. -/
theorem chartValue_repDetLine_map {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    {W : (testScheme a.algebra).left.affineOpens} {W' : (testScheme b.algebra).left.affineOpens}
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1)
    [(Bun.twistedBundle V N (bunFamily a)).IsQuasicoherent]
    [(Bun.twistedBundle V N (bunFamily b)).IsQuasicoherent]
    [Module.Projective Γ((testScheme a.algebra).left, W.1)
      Γ(Bun.twistedBundle V N (bunFamily a), box X.hom (testScheme a.algebra) (U₀.1 ⊓ U₁.1) W.1)]
    [Module.Projective Γ((testScheme b.algebra).left, W'.1)
      Γ(Bun.twistedBundle V N (bunFamily b), box X.hom (testScheme b.algebra) (U₀.1 ⊓ U₁.1) W'.1)]
    (r : _root_.DetCohomology.Res
      (pairDiff (Bun.twistedBundle V N (bunFamily a)) W.1 U₀.1 U₁.1))
    (x : (repDetLine (X := X) V hN).module a) :
    (chartValue (W := W') hcov (Iso.refl (Bun.twistedBundle V N (bunFamily b)))
        ((repDetLine (X := X) V hN).map φ x)).1
      ⟨_, _root_.DetCohomology.Approx.isQuis_mapAlong
        ((isBaseChangeMap_twistedBoxHom hN φ h U₀.2).prodMap
          (isBaseChangeMap_twistedBoxHom hN φ h U₁.2))
        (isBaseChangeMap_twistedBoxHom hN φ h (infOpen U₀ U₁).2)
        (pairDiff_twistedBoxHom φ h) r.2⟩ =
      (testHom φ.map).left.appLE W.1 W'.1 h ((chartValue (W := W) hcov
        (Iso.refl (Bun.twistedBundle V N (bunFamily a))) x).1 r) := by
  refine chartValue_mapAlong (S := testScheme a.algebra) (S' := testScheme b.algebra)
    (W := W) (W' := W') hcov (Iso.refl (Bun.twistedBundle V N (bunFamily a)))
    (twistedPointIso V N φ) (Iso.refl (Bun.twistedBundle V N (bunFamily b))) h
    (fun U => twistedBoxHom V N φ h U) (fun U m => rfl) _ _ _ x _ (fun c d hcd => ?_) r
  have hV := Bun.isVectorBundle_twistedBundle (bunFamily a) V hN
  let u := twistedPointIso V N φ
  let β := detBaseChange (testHom φ.map) (isBundleFamily_curve hV)
  have hβ : IsDetBaseChange (testHom φ.map) (Bun.twistedBundle V N (bunFamily a)) β :=
    isDetBaseChange_detBaseChange _
  have hη : IsPullbackSection (testHom φ.map)
      (show sections (Bun.twistedBundle V N (bunFamily a)) ⊤ from x)
      (show sections _ _ from
        β.app ⊤ (pullbackSec (testHom φ.map).left _ ⊤ x)) := fun V hVU V' hV' c c' δ hδ => by
    have := hβ ⊤ x V hVU V' hV' c c' δ hδ
    rwa [homEquiv_app, ← unit_app_eq_pullbackSection] at this
  show value ((β ≫ detCohomologyMap u).app ⊤ _) W' le_top d = _
  exact hη.apply (testHom φ.map) le_top h c (d.map u.symm)
    ((congrArg (fun z : Frame _ W'.1 => z.map u.inv) hcd).trans
      (Frame.map_hom_inv u (c.toFrame.pullback (testHom φ.map) h)))

/-- The values of the line are natural in morphisms of points. -/
theorem isNaturalEval_repValue {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    (W : (testScheme a.algebra).left.affineOpens)
    (W' : (testScheme b.algebra).left.affineOpens) (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) :
    IsNaturalEval (L := repDetLine (X := X) V hN) (repValue hN hg hl₀ hl₁ hcov) φ W W' h := by
  intro h₀ h₁ hd _ r x
  have := isQuasicoherent_twistedBundle (V := V) hN a
  have := isQuasicoherent_twistedBundle (V := V) hN b
  have := projective_twistedBundle (V := V) (U₀ := U₀) (U₁ := U₁) hN a W
  have := projective_twistedBundle (V := V) (U₀ := U₀) (U₁ := U₁) hN b W'
  refine Eq.trans ?_ (chartValue_repDetLine_map hN hcov φ h
    (r.push (isQuis_pointSquare hN hg hl₀ hl₁ a W)) x)
  refine congrArg (chartValue (W := W') hcov (Iso.refl (Bun.twistedBundle V N (bunFamily b)))
        ((repDetLine (X := X) V hN).map φ x)).1 (Subtype.ext ?_)
  exact (push_mapAlong (pointSquare hg V a W) (pointSquare hg V b W') h₀ h₁ hd
    ((isBaseChangeMap_twistedBoxHom hN φ h U₀.2).prodMap
      (isBaseChangeMap_twistedBoxHom hN φ h U₁.2))
    (isBaseChangeMap_twistedBoxHom hN φ h (infOpen U₀ U₁).2) (pairDiff_twistedBoxHom φ h)
    (fun m => Prod.ext (twistedBundleComparison_tensorSection (bunFamilyMap φ) h l₀ m.1)
      (twistedBundleComparison_tensorSection (bunFamilyMap φ) h l₁ m.2))
    (fun m => twistedBundleComparison_tensorSection (bunFamilyMap φ) h _ m) r.1).symm

omit [IsAlgClosed k] in
include hN hg hl₀ hl₁ hcov in
/-- The twisted two-chart complexes have resolutions near every point. -/
theorem hasRepRes (a : BunPoint X (hopfGroup k H)) : HasRepRes V g a := by
  intro x
  have := isQuasicoherent_twistedBundle (V := V) hN a
  obtain ⟨W, hx, ⟨r⟩⟩ := exists_resolution_curve (f := X.hom)
    (Bun.isVectorBundle_twistedBundle (bunFamily a) V hN) x
  exact ⟨W, hx, ⟨(_root_.DetCohomology.exists_push_eq (isQuis_pointSquare hN hg hl₀ hl₁ a W)
    (r.res.push (isQuis_toPair W.2 U₀ U₁ hcov))).choose⟩⟩

/-- **The values of the line** `P ↦ D(V_P ⊗ N)` at the resolutions of the twisted complexes. -/
def repDetEval : TwistedEval V g (repDetLine (X := X) V hN) where
  eval := repValue hN hg hl₀ hl₁ hcov
  isSpanning a W :=
    ⟨repValue_smul hN hg hl₀ hl₁ hcov a W, span_range_repValue hN hg hl₀ hl₁ hcov a W⟩
  isNatural := isNaturalEval_repValue hN hg hl₀ hl₁ hcov
  hasRes := hasRepRes hN hg hl₀ hl₁ hcov

end MainEquivalence.RootRatio

end
