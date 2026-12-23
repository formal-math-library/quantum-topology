import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutAtZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionConstant

/-!
# Restriction through the cut on inverse images along a retraction to a fibre

Let `p` retract the product of a smooth variety `W` with the line onto the slice at a rational
point `c` and present that product as a product of `W` with the line, as the projection does and
as its translates along the line do. The inverse image by `p` of a holonomic module has that
module for fibre at `c` and constant direct image to the line, so following by the cut at `t - c`
is bijective on its classes.

## Main results

* `LanglandsSatake.bijective_comp_cut_modulePullback_retraction`
* `LanglandsSatake.bijective_comp_cut_modulePullback_fst`: the same for the projection.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison LanglandsStatement

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

/-- **Following by the cut is bijective** on the inverse images along a retraction of a product
with the line onto the zeros of a coordinate. -/
theorem bijective_comp_cut_modulePullback_of_isPullback {k R : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    [∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
    {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
    (e : MvPolynomial (Fin 1) k ≃ₐ[k] R) (φ : R →ₐ[k] k) (h0 : φ (e (MvPolynomial.X 0)) = 0)
    {W Z : SmoothVariety k} [Smooth W.obj.hom] {T : Over (Spec (CommRingCat.of k))}
    (hT : Z.obj = T) [Smooth T.hom] {p : Z ⟶ W} {p' : T ⟶ W.obj} (hp' : p.hom ≍ p')
    {π : Z ⟶ parameterVariety k R}
    (h : IsPullback (toSchemeHom p) (toSchemeHom π) (toSchemeHom (toPoint W))
      (toSchemeHom (toPoint (parameterVariety k R))))
    (hd : SmoothOfRelativeDimension 1 (parameterVariety k R).obj.hom)
    (i : W ⟶ Z) [IsClosedImmersion (toSchemeHom i)] (hp : i ≫ p = 𝟙 W) {s : Γ(Z.obj.left, ⊤)}
    {s' : Γ(T.left, ⊤)} (hs' : s ≍ s')
    (hs : s = π.hom.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (e (MvPolynomial.X 0))))
    (hpre : toSchemeHom i ⁻¹ᵁ Z.obj.left.basicOpen s = ⊥)
    (hzero : ∀ x : point ⟶ Z, pointImage x ∉ Z.obj.left.basicOpen s → ∃ x', x' ≫ i = x)
    {M : SheafOfModules.{u} (differentialOperatorSheaf W.obj)} (hM : IsHolonomicDModule M)
    (m : ℕ) :
    Function.Bijective fun x : Ext.{u} (structureModule T)
      ((modulePullback p').obj M) m => x.comp (cut s' _) rfl := by
  obtain ⟨hK, hc⟩ := constant_push_modulePullback I p π h 1 hM
  have : SmoothOfRelativeDimension 1 (toSchemeHom p) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback h.flip hd
  obtain ⟨a⟩ := nonempty_holPull_section_iso I i p hp 1 (holonomicComplexes_single _ hM)
  refine bijective_comp_cut_of_zeros I e φ h0 h i hs hpre hzero hK a hc hT hs' ?_ m
  subst hT
  cases hp'
  rfl

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]]
  (W : SmoothVariety k) [Smooth W.obj.hom] [Smooth (W.obj ⨯ baseOver k k[X]).hom] (c : k)
  {M : SheafOfModules.{u} (differentialOperatorSheaf W.obj)} (hM : IsHolonomicDModule M)

section Retraction

variable (p : prodVariety W (parameterVariety k k[X]) ⟶ W)
  (h : IsPullback (toSchemeHom p) (toSchemeHom (prodVarietySnd W (parameterVariety k k[X])))
    (toSchemeHom (toPoint W)) (toSchemeHom (toPoint (parameterVariety k k[X]))))
  (hp : rationalSlice (Polynomial.aeval c) W.obj ≫ p.hom = 𝟙 W.obj)

include hM h hp in
/-- **Following by the cut at `t - c` is bijective** on the classes of an inverse image along a
retraction to the fibre at `c`. -/
theorem bijective_comp_cut_modulePullback_retraction (m : ℕ) :
    Function.Bijective fun x : Ext.{u} (structureModule (W.obj ⨯ baseOver k k[X]))
      ((modulePullback p.hom).obj M) m =>
        x.comp (cut (parameterFunction W.obj (X - C c : k[X])) _) rfl := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  let S := parameterVariety k k[X]
  have : Smooth (prodVariety W S).obj.hom := ‹Smooth (W.obj ⨯ baseOver k k[X]).hom›
  let φ : k[X] →ₐ[k] k := Polynomial.aeval c
  let e₁ : MvPolynomial (Fin 1) k ≃ₐ[k] k[X] :=
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).trans (Polynomial.algEquivAevalXAddC (-c))
  have he₁ : e₁ (MvPolynomial.X 0) = X - C c := by
    simp [e₁, sub_eq_add_neg]
  have h0 : φ (X - C c) = 0 := by simp [φ, Polynomial.C_eq_algebraMap]
  have huniq : ∀ φ' : k[X] →ₐ[k] k, φ' (X - C c) = 0 → φ' = φ := fun φ' h =>
    Polynomial.algHom_ext (by simpa [φ, sub_eq_zero, Polynomial.C_eq_algebraMap] using h)
  let i : W ⟶ prodVariety W S := ObjectProperty.homMk (rationalSlice φ W.obj)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  exact bijective_comp_cut_modulePullback_of_isPullback I e₁ φ (he₁ ▸ h0) (Z := prodVariety W S)
    (T := W.obj ⨯ baseOver k k[X]) rfl (p := p) HEq.rfl h
    (smoothOfRelativeDimension_line k) i (ObjectProperty.hom_ext _ hp)
    (s := parameterFunction W.obj (X - C c : k[X])) HEq.rfl (by rw [he₁]; rfl)
    (preimage_rationalSlice_basicOpen φ h0 W.obj) (exists_comp_rationalSlice_eq φ huniq W) hM m

end Retraction

include hM in
/-- **Following by the cut at `t - c` is bijective** on the classes of an inverse image by the
projection. -/
theorem bijective_comp_cut_modulePullback_fst (m : ℕ) :
    Function.Bijective fun x : Ext.{u} (structureModule (W.obj ⨯ baseOver k k[X]))
      ((modulePullback (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _)).obj M) m =>
        x.comp (cut (parameterFunction W.obj (X - C c : k[X])) _) rfl :=
  bijective_comp_cut_modulePullback_retraction W c hM (prodVarietyFst W _)
    (isPullback_prodVariety W _) (prod.lift_fst _ _) m

end SatakePackage.LanglandsSatake

end
