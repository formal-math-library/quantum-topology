import Canon.Lemmas.MainEquivalence.RootRatio.TwistSquare

/-!
# Values of the determinant lines of representations

For a representation `V` and a line bundle `N` on the curve the lines `D(V_P ⊗ N)` of bundles `P`
form a line on the stack of bundles.  Given generators of `N` on two opens that cover the curve, its
elements have values at the resolutions of the two-chart complex of `V_P`, twisted by the function
by which the generators differ.

## Main definitions

* `MainEquivalence.RootRatio.repDetLine`: the line.
* `MainEquivalence.RootRatio.TwistedEval`: such values of a line.
* `MainEquivalence.RootRatio.repValue`: those of this line.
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

section Push

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M₀ M₁ N₀ N₁ P₀ P₁ Q₀ Q₁ : Type u}
  [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀]
  [Module R M₁] [Module R N₀] [Module R N₁] [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup Q₀]
  [AddCommGroup Q₁] [Module S P₀] [Module S P₁] [Module S Q₀] [Module S Q₁] {d : M₀ →ₗ[R] M₁}
  {e : N₀ →ₗ[R] N₁} {d' : P₀ →ₗ[S] P₁} {e' : Q₀ →ₗ[S] Q₁} {u₀ : M₀ →+ P₀} {u₁ : M₁ →+ P₁}
  {v₀ : N₀ →+ Q₀} {v₁ : N₁ →+ Q₁}

/-- Images along base change maps are compatible with maps of complexes. -/
theorem push_mapAlong (χ : _root_.DetCohomology.Square d e) (χ' : _root_.DetCohomology.Square d' e')
    (hu₀ : φ.IsBaseChangeMap u₀) (hu₁ : φ.IsBaseChangeMap u₁) (hu : ∀ m, d' (u₀ m) = u₁ (d m))
    (hv₀ : φ.IsBaseChangeMap v₀) (hv₁ : φ.IsBaseChangeMap v₁) (hv : ∀ m, e' (v₀ m) = v₁ (e m))
    (h₀ : ∀ m, v₀ (χ.φ₀ m) = χ'.φ₀ (u₀ m)) (h₁ : ∀ m, v₁ (χ.φ₁ m) = χ'.φ₁ (u₁ m))
    (a : _root_.DetCohomology.Approx d) :
    (a.push χ).mapAlong φ hv₀ hv₁ hv = (a.mapAlong φ hu₀ hu₁ hu).push χ' := by
  simp only [_root_.DetCohomology.Approx.mapAlong, _root_.DetCohomology.Approx.push]
  congr 1 <;> refine _root_.DetCohomology.ext_single fun i => ?_
  · rw [_root_.DetCohomology.ofColumns_single, LinearMap.comp_apply, LinearMap.comp_apply,
      _root_.DetCohomology.ofColumns_single, h₀]
  · rw [_root_.DetCohomology.ofColumns_single, LinearMap.comp_apply, LinearMap.comp_apply,
      _root_.DetCohomology.ofColumns_single, h₁]

end Push

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (V : FDComod.{u, u} k H)

/-- The bundle of a representation at a point of the stack. -/
abbrev repBundle (a : BunPoint X (hopfGroup k H)) : (Total X.hom (testScheme a.algebra)).Modules :=
  a.torsor.associatedBundle V

/-- The map of its sections on a box along a morphism of points. -/
abbrev repBoxHom {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    {W : (testScheme a.algebra).left.affineOpens} {W' : (testScheme b.algebra).left.affineOpens}
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) (U : X.left.Opens) :
    Γ(repBundle V a, box X.hom (testScheme a.algebra) U W.1) →+
      Γ(repBundle V b, box X.hom (testScheme b.algebra) U W'.1) :=
  comparisonHom φ.torsor V (box_le_preimage_whisker (testHom φ.map) U h)

variable {U₀ U₁ : X.left.affineOpens} (g : Γ(X.left, U₀.1 ⊓ U₁.1))

/-- The twisted two-chart complex of the bundle at a point. -/
abbrev repDiff (a : BunPoint X (hopfGroup k H)) (W : (testScheme a.algebra).left.affineOpens) :=
  twistedDiff (repBundle V a) W.1 U₀.1 U₁.1 g

/-- The determinant line of the twisted complex at a point. -/
abbrev RepLine (a : BunPoint X (hopfGroup k H)) (W : (testScheme a.algebra).left.affineOpens) :=
  _root_.DetCohomology.detLine (repDiff V g a W)

/-- Maps from the values of a line to the determinant lines of the twisted complexes. -/
abbrev EvalFamily (L : StackLine (bunStack X (hopfGroup k H))) : Type (u + 1) :=
  ∀ (a : BunPoint X (hopfGroup k H)) (W : (testScheme a.algebra).left.affineOpens),
    L.module a →+ RepLine V g a W

variable {V g} {L : StackLine (bunStack X (hopfGroup k H))} (eval : EvalFamily V g L)

/-- Values at resolutions are semilinear and span. -/
def IsSpanningEval : Prop :=
  ∀ (a : BunPoint X (hopfGroup k H)) (W : (testScheme a.algebra).left.affineOpens),
    (∀ (r : a.algebra) (x : L.module a),
      eval a W (r • x) = openParam a.algebra W r • eval a W x) ∧
    Submodule.span Γ((testScheme a.algebra).left, W.1) (Set.range (eval a W)) = ⊤

/-- Values at resolutions go to those at the images of the resolutions along a morphism. -/
def IsNaturalEval {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    (W : (testScheme a.algebra).left.affineOpens) (W' : (testScheme b.algebra).left.affineOpens)
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) : Prop :=
  ∀ (h₀ : ((testHom φ.map).left.appLE W.1 W'.1 h).hom.IsBaseChangeMap
      ((repBoxHom V φ h U₀.1).prodMap (repBoxHom V φ h U₁.1)))
    (h₁ : ((testHom φ.map).left.appLE W.1 W'.1 h).hom.IsBaseChangeMap
      (repBoxHom V φ h (U₀.1 ⊓ U₁.1)))
    (hd : ∀ m, repDiff V g b W' ((repBoxHom V φ h U₀.1).prodMap (repBoxHom V φ h U₁.1) m) =
      repBoxHom V φ h (U₀.1 ⊓ U₁.1) (repDiff V g a W m))
    [Module.Projective Γ((testScheme a.algebra).left, W.1)
      Γ(repBundle V a, box X.hom (testScheme a.algebra) (U₀.1 ⊓ U₁.1) W.1)]
    (r : _root_.DetCohomology.Res (repDiff V g a W)) (x : L.module a),
    (eval b W' (L.map φ x)).1 ⟨_, _root_.DetCohomology.Approx.isQuis_mapAlong h₀ h₁ hd r.2⟩ =
      (testHom φ.map).left.appLE W.1 W'.1 h ((eval a W x).1 r)

variable (V g) in
/-- The twisted complex at a point has a resolution near every point of the base. -/
def HasRepRes (a : BunPoint X (hopfGroup k H)) : Prop :=
  ∀ x : (testScheme a.algebra).left, ∃ W : (testScheme a.algebra).left.affineOpens, x ∈ W.1 ∧
    Nonempty (_root_.DetCohomology.Res (repDiff V g a W))

variable (V g L) in
/-- Values of a line on the stack of bundles at the resolutions of the twisted two-chart complexes,
which exist near every point: semilinear, spanning and compatible with morphisms of points. -/
structure TwistedEval where
  /-- The values. -/
  eval : EvalFamily V g L
  isSpanning : IsSpanningEval eval
  isNatural {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    (W : (testScheme a.algebra).left.affineOpens) (W' : (testScheme b.algebra).left.affineOpens)
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) : IsNaturalEval eval φ W W' h
  hasRes (a : BunPoint X (hopfGroup k H)) : HasRepRes V g a

variable [IsSmoothProjectiveCurve X.hom] {N : X.left.Modules}

variable (V) in
/-- The line of the sections of `P ↦ D(V_P ⊗ N)`. -/
def repDetLine (hN : N.IsVectorBundle) : StackLine (bunStack X (hopfGroup k H)) :=
  sectionsLine ((Bun.repFamily V hN).isLineBundle_detModule (detBaseChangeData X.hom))

omit [IsSmoothProjectiveCurve X.hom] in
/-- The twisted bundle is quasi-coherent. -/
theorem isQuasicoherent_twistedBundle (hN : N.IsVectorBundle) (a : BunPoint X (hopfGroup k H)) :
    (Bun.twistedBundle V N (bunFamily a)).IsQuasicoherent :=
  (Bun.isVectorBundle_twistedBundle (bunFamily a) V hN).isQuasicoherent

/-- The twisted bundle has projective sections on the product of the overlap and an affine open. -/
theorem projective_twistedBundle (hN : N.IsVectorBundle) (a : BunPoint X (hopfGroup k H))
    (W : (testScheme a.algebra).left.affineOpens) :
    Module.Projective Γ((testScheme a.algebra).left, W.1)
      Γ(Bun.twistedBundle V N (bunFamily a), box X.hom (testScheme a.algebra) (U₀.1 ⊓ U₁.1) W.1) :=
  projective_box_sections (Bun.isVectorBundle_twistedBundle (bunFamily a) V hN)
    (infOpen U₀ U₁).2 W.2

variable {l₀ : Γ(N, U₀.1)} {l₁ : Γ(N, U₁.1)} (hN : N.IsVectorBundle)
  (hg : N.res inf_le_right l₁ = g • N.res inf_le_left l₀)
  (hl₀ : Scheme.Modules.IsGenerator N l₀) (hl₁ : Scheme.Modules.IsGenerator N l₁)
  (hcov : U₀.1 ⊔ U₁.1 = ⊤)

/-- The products with the generators at a point. -/
abbrev pointSquare (V : FDComod.{u, u} k H) (a : BunPoint X (hopfGroup k H))
    (W : (testScheme a.algebra).left.affineOpens) :
    _root_.DetCohomology.Square (repDiff V g a W)
      (pairDiff (Bun.twistedBundle V N (bunFamily a)) W.1 U₀.1 U₁.1) :=
  twistSquare (bunFamily a) V W.1 hg

include hN hl₀ hl₁ in
/-- They are bijective on cohomology. -/
theorem isQuis_pointSquare (a : BunPoint X (hopfGroup k H))
    (W : (testScheme a.algebra).left.affineOpens) : (pointSquare hg V a W).IsQuis :=
  have := hN.isQuasicoherent
  isQuis_twistSquare hg hl₀ hl₁ (isAffineOpen_box U₀.2 W.2) (isAffineOpen_box U₁.2 W.2)
    (isAffineOpen_box (infOpen U₀ U₁).2 W.2)

/-- The values of the line `P ↦ D(V_P ⊗ N)` at a point. -/
def repValue (a : BunPoint X (hopfGroup k H)) (W : (testScheme a.algebra).left.affineOpens) :
    (repDetLine V hN).module a →+ RepLine V g a W :=
  haveI := isQuasicoherent_twistedBundle (V := V) hN a
  haveI := projective_twistedBundle (V := V) (U₀ := U₀) (U₁ := U₁) hN a W
  (_root_.DetCohomology.detLineMap (pointSquare hg V a W)
    (isQuis_pointSquare hN hg hl₀ hl₁ a W)).toAddMonoidHom.comp
      (chartValue (E := Bun.twistedBundle V N (bunFamily a)) hcov (Iso.refl _))

omit [IsSmoothProjectiveCurve X.hom] in
variable (V N) in
/-- The twisted bundle at the target of a morphism of points is the inverse image. -/
def twistedPointIso {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap X.hom (testHom φ.map))).obj
      (Bun.twistedBundle V N (bunFamily a)) ≅ Bun.twistedBundle V N (bunFamily b) :=
  haveI := Bun.isIso_twistedBundleComparison V N (bunFamilyMap φ)
  asIso (Bun.twistedBundleComparison V N (bunFamilyMap φ))

variable (V N) in
/-- The inverse image of sections of the twisted bundle on a box along a morphism of points. -/
def twistedBoxHom {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    {W : (testScheme a.algebra).left.affineOpens} {W' : (testScheme b.algebra).left.affineOpens}
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) (U : X.left.Opens) :
    Γ(Bun.twistedBundle V N (bunFamily a), box X.hom (testScheme a.algebra) U W.1) →+
      Γ(Bun.twistedBundle V N (bunFamily b), box X.hom (testScheme b.algebra) U W'.1) :=
  ((twistedPointIso V N φ).hom.app
    (box X.hom (testScheme b.algebra) U W'.1)).hom.comp
      (DetCohomology.pullbackSectionHom (U := U) (testHom φ.map)
        (Bun.twistedBundle V N (bunFamily a)) h)

include hN in
omit [IsSmoothProjectiveCurve X.hom] in
/-- The inverse image of sections on a product of affine opens is a base change. -/
theorem isBaseChangeMap_twistedBoxHom {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    {W : (testScheme a.algebra).left.affineOpens} {W' : (testScheme b.algebra).left.affineOpens}
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) {U : X.left.Opens} (hU : IsAffineOpen U) :
    ((testHom φ.map).left.appLE W.1 W'.1 h).hom.IsBaseChangeMap (twistedBoxHom V N φ h U) :=
  haveI := isQuasicoherent_twistedBundle (V := V) hN a
  (isBaseChangeMap_pullbackSection (testHom φ.map) (Bun.twistedBundle V N (bunFamily a)) hU W.2
    W'.2 h).of_addEquiv (.refl _) (.refl _) (fun _ => rfl) (.refl _)
      (AddEquiv.ofBijective ((twistedPointIso V N φ).hom.app
        (box X.hom (testScheme b.algebra) U W'.1)).hom (ConcreteCategory.bijective_of_isIso
          ((twistedPointIso V N φ).hom.app (box X.hom (testScheme b.algebra) U W'.1))))
      (fun _ _ => rfl) (app_act (twistedPointIso V N φ).hom) fun _ => rfl

/-- A surjective linear map takes a spanning family to a spanning family. -/
theorem span_range_comp {R A B ι : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] {L : A →ₗ[R] B} (hL : Function.Surjective L) {f : ι → A}
    (hf : Submodule.span R (Set.range f) = ⊤) :
    Submodule.span R (Set.range fun i => L (f i)) = ⊤ := by
  rw [show (fun i => L (f i)) = L ∘ f from rfl, Set.range_comp, ← Submodule.map_span, hf,
    Submodule.map_top, LinearMap.range_eq_top.2 hL]

/-- The values span. -/
theorem span_range_repValue (a : BunPoint X (hopfGroup k H))
    (W : (testScheme a.algebra).left.affineOpens) :
    Submodule.span Γ((testScheme a.algebra).left, W.1)
      (Set.range (repValue (V := V) hN hg hl₀ hl₁ hcov a W)) = ⊤ := by
  have := isQuasicoherent_twistedBundle (V := V) hN a
  have := projective_twistedBundle (V := V) (U₀ := U₀) (U₁ := U₁) hN a W
  have : IsAffine (testScheme a.algebra).left := inferInstanceAs (IsAffine (Spec _))
  have := (isInvertible_detCohomology_curve (Bun.isVectorBundle_twistedBundle (bunFamily a)
    V hN)).isQuasicoherent
  have h := span_range_chartValue (S := testScheme a.algebra) (W := W) hcov
    (Iso.refl (Bun.twistedBundle V N (bunFamily a)))
  exact span_range_comp (_root_.DetCohomology.bijective_detLineMap
    (isQuis_pointSquare hN hg hl₀ hl₁ a W)).2 h

/-- The values are semilinear. -/
theorem repValue_smul (a : BunPoint X (hopfGroup k H))
    (W : (testScheme a.algebra).left.affineOpens) (r : a.algebra)
    (x : (repDetLine (X := X) V hN).module a) :
    repValue hN hg hl₀ hl₁ hcov a W (r • x) =
      openParam a.algebra W r • repValue hN hg hl₀ hl₁ hcov a W x := by
  have := isQuasicoherent_twistedBundle (V := V) hN a
  have := projective_twistedBundle (V := V) (U₀ := U₀) (U₁ := U₁) hN a W
  have h := chartValue_smul (S := testScheme a.algebra) (W := W) hcov
    (Iso.refl (Bun.twistedBundle V N (bunFamily a))) (pointFunctions a r) x
  exact congrArg (_root_.DetCohomology.detLineMap (pointSquare hg V a W)
    (isQuis_pointSquare hN hg hl₀ hl₁ a W)) h

omit [IsSmoothProjectiveCurve X.hom] in
/-- Inverse images of sections commute with the differentials of the two-chart complexes. -/
theorem pairDiff_twistedBoxHom {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    {W : (testScheme a.algebra).left.affineOpens} {W' : (testScheme b.algebra).left.affineOpens}
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) (m) :
    pairDiff (Bun.twistedBundle V N (bunFamily b)) W'.1 U₀.1 U₁.1
        ((twistedBoxHom V N φ h U₀.1).prodMap (twistedBoxHom V N φ h U₁.1) m) =
      twistedBoxHom V N φ h (U₀.1 ⊓ U₁.1)
        (pairDiff (Bun.twistedBundle V N (bunFamily a)) W.1 U₀.1 U₁.1 m) := by
  have key : ∀ {U U' : X.left.Opens} (hle : U' ≤ U) (m),
      resSec (Bun.twistedBundle V N (bunFamily b)) (box_mono hle le_rfl)
          (twistedBoxHom V N φ h U m) = twistedBoxHom V N φ h U'
            (resSec (Bun.twistedBundle V N (bunFamily a)) (box_mono hle le_rfl) m) := by
    intro U U' hle m
    refine (app_resSec (twistedPointIso V N φ).hom (box_mono hle le_rfl) _).symm.trans ?_
    exact congrArg ((twistedPointIso V N φ).hom.app (box X.hom (testScheme b.algebra) U' W'.1))
      (pullbackSectionHom_resSec (testHom φ.map) (Bun.twistedBundle V N (bunFamily a)) hle h m)
  exact (congrArg₂ (· - ·) (key inf_le_right m.2) (key inf_le_left m.1)).trans
    (map_sub (twistedBoxHom V N φ h (U₀.1 ⊓ U₁.1)) _ _).symm

end MainEquivalence.RootRatio

end
