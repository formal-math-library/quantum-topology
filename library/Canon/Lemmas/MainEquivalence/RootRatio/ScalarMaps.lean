import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.ConeMap
import Canon.Lemmas.MainEquivalence.RootRatio.LocalScalar

/-!
# Scalars of maps of determinant lines along maps of bases

Along a map of bases, discs and bundles the scalars of maps between the values of a determinant line
go to those of the images.

## Main results

* `MainEquivalence.RootRatio.IsScalarAt.map`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {V : FDComod.{u, u} k H}
  {R R' : CommAlgCat.{u} k} {ν : R ⟶ R'} {c : DiscSquare H (X ⊗ testScheme R)}
  {c' : DiscSquare H (X ⊗ testScheme R')} {h : DiscSquare.Hom (testHom ν) c c'}
  {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)} {E F G : c.Side} {E' F' G' : c'.Side}
  {gE : DiscSquare.Side.Hom h E E'} {gF : DiscSquare.Side.Hom h F F'}
  {gG : DiscSquare.Side.Hom h G G'} {M M₁ M₂ M' M₁' M₂' p q : ℕ}
  {W : (testScheme R).left.affineOpens} {W' : (testScheme R').left.affineOpens}
  {T : DiscTwist c g} {T' : DiscTwist c' g} (hT : T.IsPulledBack h T') (hcov : U₀.1 ⊔ U₁.1 = ⊤)
  {hF : E.IsLattice F V M M₁} {hG : E.IsLattice G V M M₂} {hF' : E'.IsLattice F' V M' M₁'}
  {hG' : E'.IsLattice G' V M' M₂'} (hgF : IsLatticeHom gE gF V hF hF')
  (hgG : IsLatticeHom gE gG V hG hG') (hW : W'.1 ≤ (testHom ν).left ⁻¹ᵁ W.1)
  {L : StackLine (bunStack X (hopfGroup k H))} (ev : TwistedEval V g L)
  {β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W)}
  {β' : Basis (Fin q) Γ((testScheme R).left, W.1) (ClassModule c E G V M W)}
  {γ : Basis (Fin p) Γ((testScheme R').left, W'.1) (ClassModule c' E' F' V M' W')}
  {γ' : Basis (Fin q) Γ((testScheme R').left, W'.1) (ClassModule c' E' G' V M' W')}

variable (V F W) in
omit [IsSeparated X.hom] in
/-- The sections of the bundle of a side on a product of affine opens are projective. -/
theorem projective_side_box [Algebra.FiniteType k H] (U : X.left.affineOpens) :
    Module.Projective Γ((testScheme R).left, W.1)
      Γ(repBundle V (sidePoint F), box X.hom (testScheme R) U.1 W.1) :=
  projective_box_sections (f := X.hom)
    (Bun.isVectorBundle_associatedBundle (bunFamily (sidePoint F)) V) U.2 W.2

include hT in
/-- The image of a resolution of the lattice is one of the lattice of the images. -/
theorem isQuis_image [Algebra.FiniteType k H]
    (hγ : ∀ i, γ i = classMap gE gF V hW hgF hcov (β i))
    (r : _root_.DetCohomology.Res (twistedLatticeDiff E V M W g)) :
    (imageApprox (latticeHom_smul gE V hW hgF.le (infOpen U₀ U₁))
      (twistedLatticeDiff_latticePairHom gE V hW hgF.le (g := g)) r.1).IsQuis :=
  have := projective_side_box V F W (infOpen U₀ U₁)
  isQuis_imageApprox _ _ (twistedClasses T hcov hF) (twistedClasses T' hcov hF')
    ((isBaseChangeMap_boxHom gF V hW U₀).prodMap (isBaseChangeMap_boxHom gF V hW U₁))
    (isBaseChangeMap_boxHom gF V hW (infOpen U₀ U₁)) (twistedDiff_boxHom gF V hW)
    (twistedInclusion₀_boxHom gE gF V hW hgF hcov) (twistedInclusion₁_boxHom gE gF V hW hgF hcov)
    (twistedClass_boxHom gE gF V hW hgF hcov hT) β γ hγ r

include hT in
/-- The values at the image of a resolution are the images of the values. -/
theorem frameLine_map [Algebra.FiniteType k H]
    (hγ : ∀ i, γ i = classMap gE gF V hW hgF hcov (β i))
    (r : _root_.DetCohomology.Res (twistedLatticeDiff E V M W g)) (x : L.module (sideObj F)) :
    (frameLine T' hcov hF' γ (ev.eval (sidePoint F') W' (L.map (sideMap gF) x))).1
        ⟨_, isQuis_image hT hcov hgF hW hγ r⟩ =
      (testHom ν).left.appLE W.1 W'.1 hW
        ((frameLine T hcov hF β (ev.eval (sidePoint F) W x)).1 r) :=
  have := projective_side_box V F W (infOpen U₀ U₁)
  classLine_image (twistedClasses T hcov hF) β _ _ (twistedClasses T' hcov hF')
    ((isBaseChangeMap_boxHom gF V hW U₀).prodMap (isBaseChangeMap_boxHom gF V hW U₁))
    (isBaseChangeMap_boxHom gF V hW (infOpen U₀ U₁)) (twistedDiff_boxHom gF V hW)
    (twistedInclusion₀_boxHom gE gF V hW hgF hcov) (twistedInclusion₁_boxHom gE gF V hW hgF hcov)
    (twistedClass_boxHom gE gF V hW hgF hcov hT) γ hγ
    (fun b => ev.isNatural (sideMap gF) W W' hW _ _ _ b x) r

/-- Semilinear values in a fixed ratio on a spanning family are so everywhere. -/
theorem eq_mul_of_span {R S P ι : Type*} [CommRing R] [CommRing S] {σ : R →+* S} [AddCommGroup P]
    [Module R P] {u v : P →+ S} (hu : ∀ (r : R) x, u (r • x) = σ r * u x)
    (hv : ∀ (r : R) x, v (r • x) = σ r * v x) {f : ι → P}
    (hf : Submodule.span R (Set.range f) = ⊤) {s : S} (h : ∀ i, v (f i) = s * u (f i)) (x : P) :
    v x = s * u x := by
  induction hf.ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | smul t x _ hx => rw [hv, hu, hx, mul_left_comm]

variable {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
  {a' : L.module (sideObj F') →ₗ[R'] L.module (sideObj G')} {s : Γ((testScheme R).left, W.1)}

include hT in
/-- **Scalars go to their images** along maps of bases, discs and bundles. -/
theorem IsScalarAt.map [Algebra.FiniteType k H]
    (b : _root_.DetCohomology.Res (repDiff V g (sidePoint F) W))
    (hγ : ∀ i, γ i = classMap gE gF V hW hgF hcov (β i))
    (hγ' : ∀ i, γ' i = classMap gE gG V hW hgG hcov (β' i))
    (ha : L.Carries (sideMap gF) (sideMap gG) a a') (hs : IsScalarAt T hcov hF hG ev β β' a s) :
    IsScalarAt T' hcov hF' hG' ev γ γ' a' ((testHom ν).left.appLE W.1 W'.1 hW s) := by
  obtain ⟨r⟩ := exists_res_of_classes (twistedClasses T hcov hF) b β
  let r' : _root_.DetCohomology.Res (twistedLatticeDiff E' V M' W' g) :=
    ⟨_, isQuis_image hT hcov hgF hW hγ r⟩
  have key := eq_mul_of_span (σ := openParam R' W') (u := frameValue T' hcov hF' ev γ r')
    (v := (frameValue T' hcov hG' ev γ' r').comp a'.toAddMonoidHom)
    (frameValue_smul T' hcov hF' ev γ r')
    (fun t x => (congrArg (frameValue T' hcov hG' ev γ' r') (a'.map_smul t x)).trans
      (frameValue_smul T' hcov hG' ev γ' r' t (a' x))) (L.span_range_map (sideMap gF))
    (s := (testHom ν).left.appLE W.1 W'.1 hW s) fun x => ?_
  · exact fun x' => detLine_ext r' (key x')
  · refine (congrArg (frameValue T' hcov hG' ev γ' r') (ha x)).trans
      ((frameLine_map hT hcov hgG hW ev hγ' r (a x)).trans ?_)
    refine ((congrArg (fun z => (testHom ν).left.appLE W.1 W'.1 hW (z.1 r)) (hs x)).trans
      (map_mul _ _ _)).trans ?_
    exact congrArg (_ * ·) (frameLine_map hT hcov hgF hW ev hγ r x).symm

end MainEquivalence.RootRatio

end
