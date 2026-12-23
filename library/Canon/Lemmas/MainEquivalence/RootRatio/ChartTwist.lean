import Canon.Lemmas.MainEquivalence.RootRatio.ScalarTwist
import Canon.Lemmas.SatakeTheory.Existence.Spinor.HalfFormChart

/-!
# Half forms on a disc

A square root of the canonical bundle has generators on two opens of the curve.  On a disc in a
chart they are multiples of the generator of the chart by units.  In another chart the units are
multiplied by the quotient of the generators, and they restrict along maps of discs.

## Main definitions

* `MainEquivalence.RootRatio.chartTwist`: the units.

## Main results

* `MainEquivalence.RootRatio.isQuotient_chartTwist`
* `MainEquivalence.RootRatio.isPulledBack_chartTwist`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

section Quotient

variable {Y : Scheme.{u}} {M : Y.Modules} {A B : Y.Opens} {s : Γ(M, A)} {l : Γ(M, B)}

/-- The quotient of two generators of a line bundle, where both are defined. -/
def generatorQuotient (hl : IsGenerator M l) (hs : IsGenerator M s) : Γ(Y, B ⊓ A)ˣ :=
  ((hs.res inf_le_right).exists_isUnit_smul (hl.res inf_le_left)).choose_spec.1.unit

theorem generatorQuotient_smul (hl : IsGenerator M l) (hs : IsGenerator M s) {W : Y.Opens}
    (h : W ≤ B ⊓ A) :
    Y.presheaf.map (homOfLE h).op (generatorQuotient hl hs : Γ(Y, B ⊓ A)) •
      M.res (h.trans inf_le_right) s = M.res (h.trans inf_le_left) l := by
  have e := congrArg (M.res h)
    ((hs.res inf_le_right).exists_isUnit_smul (hl.res inf_le_left)).choose_spec.2
  rwa [res_smul, res_res, res_res] at e

end Quotient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom]
  {S S' : Over (Spec (CommRingCat.of k))} {θ : CanonicalSquareRoot X.hom}
  {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)} {l₀ : Γ(θ.lineBundle.obj, U₀.1)}
  {l₁ : Γ(θ.lineBundle.obj, U₁.1)} {c : DiscSquare H (X ⊗ S)} {c' : DiscSquare H (X ⊗ S')}

section Functions

variable {A A' : X.left.Opens} {B B' : c.D.left.Opens}

variable (c) in
/-- A function on an open of the curve on a smaller open of the disc. -/
abbrev discFunction (h : B ≤ discOver c A) : Γ(X.left, A) →+* Γ(c.D.left, B) :=
  ((c.j.left ≫ pullback.fst X.hom S.hom).appLE A B h).hom

omit [SmoothOfRelativeDimension 1 X.hom] in
theorem resDisc_discFunction (h : B ≤ discOver c A) (hB : B' ≤ B) (a : Γ(X.left, A)) :
    resDisc c hB (discFunction c h a) = discFunction c (hB.trans h) a := by
  simp only [resDisc, discFunction, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]

omit [SmoothOfRelativeDimension 1 X.hom] in
theorem discFunction_res (h : B ≤ discOver c A') (hA : A' ≤ A) (a : Γ(X.left, A)) :
    discFunction c h (X.left.presheaf.map (homOfLE hA).op a) =
      discFunction c (h.trans (discOver_mono hA)) a := by
  simp only [discFunction, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- A part of the disc over two opens of the curve lies over their intersection. -/
theorem le_discOver_inf (h : B ≤ discOver c A) (h' : B ≤ discOver c A') :
    B ≤ discOver c (A ⊓ A') :=
  fun _ hx => ⟨h hx, h' hx⟩

end Functions

variable (C C' : HalfFormChart θ)

variable (hl₀ : IsGenerator θ.lineBundle.obj l₀) (hl₁ : IsGenerator θ.lineBundle.obj l₁)
  (hg : θ.lineBundle.obj.res inf_le_right l₁ = g • θ.lineBundle.obj.res inf_le_left l₀)
  (hC : ⊤ ≤ discOver c C.domain)

/-- **The generators of a square root of the canonical bundle on a disc in a chart**, as multiples
of the generator of the chart. -/
def chartTwist : DiscTwist c g where
  unit₀ := discFunction c (le_discOver_inf le_rfl (le_top.trans hC))
    (generatorQuotient hl₀ C.isGenerator)
  unit₁ := discFunction c (le_discOver_inf le_rfl (le_top.trans hC))
    (generatorQuotient hl₁ C.isGenerator)
  isUnit₀ := (Units.isUnit _).map _
  isUnit₁ := (Units.isUnit _).map _
  res_unit₁ := by
    have h : U₀.1 ⊓ U₁.1 ⊓ C.domain ≤ U₀.1 ⊓ U₁.1 := inf_le_left
    have h₀ : U₀.1 ⊓ U₁.1 ⊓ C.domain ≤ U₀.1 ⊓ C.domain := inf_le_inf_right _ inf_le_left
    have h₁ : U₀.1 ⊓ U₁.1 ⊓ C.domain ≤ U₁.1 ⊓ C.domain := inf_le_inf_right _ inf_le_right
    have hU : discOver c (U₀.1 ⊓ U₁.1) ≤ discOver c (U₀.1 ⊓ U₁.1 ⊓ C.domain) :=
      le_discOver_inf le_rfl (le_top.trans hC)
    have e : X.left.presheaf.map (homOfLE h₁).op
        (generatorQuotient hl₁ C.isGenerator : Γ(X.left, U₁.1 ⊓ C.domain)) =
        X.left.presheaf.map (homOfLE h).op g * X.left.presheaf.map (homOfLE h₀).op
          (generatorQuotient hl₀ C.isGenerator : Γ(X.left, U₀.1 ⊓ C.domain)) := by
      refine (C.isGenerator _ inf_le_right).1 ?_
      dsimp only
      have e₁ := congrArg (θ.lineBundle.obj.res h) hg
      rw [res_smul, res_res, res_res] at e₁
      rw [mul_smul, generatorQuotient_smul hl₁ C.isGenerator h₁,
        generatorQuotient_smul hl₀ C.isGenerator h₀]
      exact e₁
    have e' := congrArg (discFunction c hU) e
    rw [map_mul, discFunction_res, discFunction_res, discFunction_res] at e'
    rw [resDisc_discFunction, resDisc_discFunction]
    exact e'

section Change

variable {A : X.left.Opens} {l : Γ(θ.lineBundle.obj, A)} (hl : IsGenerator θ.lineBundle.obj l)

/-- The quotients of a section by the generators of two charts. -/
theorem discFunction_generatorQuotient {B : c.D.left.Opens} (h : B ≤ discOver c (A ⊓ C.domain))
    (h' : B ≤ discOver c (A ⊓ C'.domain)) (h₁ : B ≤ discOver c (C.domain ⊓ C'.domain)) :
    discFunction c h' (generatorQuotient hl C'.isGenerator) =
      discFunction c h₁ (C.change C') * discFunction c h (generatorQuotient hl C.isGenerator) := by
  let W := A ⊓ (C.domain ⊓ C'.domain)
  have hW : W ≤ A ⊓ C.domain := inf_le_inf_left _ inf_le_left
  have hW' : W ≤ A ⊓ C'.domain := inf_le_inf_left _ inf_le_right
  have hW₁ : W ≤ C.domain ⊓ C'.domain := inf_le_right
  have hB : B ≤ discOver c W := fun x hx => ⟨(h hx).1, h₁ hx⟩
  have e : X.left.presheaf.map (homOfLE hW').op
      (generatorQuotient hl C'.isGenerator : Γ(X.left, A ⊓ C'.domain)) =
      X.left.presheaf.map (homOfLE hW₁).op (C.change C' : Γ(X.left, C.domain ⊓ C'.domain)) *
        X.left.presheaf.map (homOfLE hW).op
          (generatorQuotient hl C.isGenerator : Γ(X.left, A ⊓ C.domain)) := by
    refine (C'.isGenerator _ (hW'.trans inf_le_right)).1 ?_
    dsimp only
    rw [mul_comm, mul_smul, C.res_change_smul C' hW₁, generatorQuotient_smul hl C'.isGenerator hW',
      generatorQuotient_smul hl C.isGenerator hW]
  have e' := congrArg (discFunction c hB) e
  rw [map_mul, discFunction_res, discFunction_res, discFunction_res] at e'
  exact e'

end Change

/-- **In another chart the units are multiplied by the quotient of the generators.** -/
theorem isQuotient_chartTwist {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)}
    (hC : ⊤ ≤ discOver c C.domain) (hC' : ⊤ ≤ discOver c C'.domain) {η : DiscFunctions c}
    (hη : η = discFunction c (le_discOver_inf (le_top.trans hC) (le_top.trans hC'))
      (C.change C')) :
    (chartTwist C hl₀ hl₁ hg hC).IsQuotient (chartTwist C' hl₀ hl₁ hg hC') η := by
  subst hη
  refine ⟨?_, ?_⟩
  · exact (discFunction_generatorQuotient C C' hl₀ _ _ _).trans
      (congrArg (· * _) (resDisc_discFunction _ _ _).symm)
  · exact (discFunction_generatorQuotient C C' hl₁ _ _ _).trans
      (congrArg (· * _) (resDisc_discFunction _ _ _).symm)

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- Functions on the curve restrict along maps of discs. -/
theorem discPull_discFunction {σ : S' ⟶ S} (h : DiscSquare.Hom σ c c') {A U : X.left.Opens}
    (hU : discOver c U ≤ discOver c A) (hU' : discOver c' U ≤ discOver c' A) (a : Γ(X.left, A)) :
    discPull h U (discFunction c hU a) = discFunction c' hU' a := by
  have e₀ : (X ◁ σ).left ≫ pullback.fst X.hom S.hom = pullback.fst X.hom S'.hom := by
    rw [Bun.whiskerLeft_left_eq_totalMap]
    exact pullback.lift_fst _ _ _
  have e₁ : h.π.left ≫ c.j.left = c'.j.left ≫ (X ◁ σ).left :=
    congrArg (fun t : c'.D ⟶ X ⊗ S => t.left) h.comm
  have e : h.π.left ≫ c.j.left ≫ pullback.fst X.hom S.hom =
      c'.j.left ≫ pullback.fst X.hom S'.hom := by
    rw [← e₀, ← Category.assoc, e₁, Category.assoc]
  refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE h.π.left
    (c.j.left ≫ pullback.fst X.hom S.hom) A (discOver c U) (discOver c' U) hU (discOver_le h U))
    a).trans ?_
  simp only [e]

/-- **The units restrict along maps of discs.** -/
theorem isPulledBack_chartTwist {σ : S' ⟶ S} (h : DiscSquare.Hom σ c c')
    (hC₁ : ⊤ ≤ discOver c' C.domain) :
    (chartTwist C hl₀ hl₁ hg hC).IsPulledBack h (chartTwist C hl₀ hl₁ hg hC₁) :=
  ⟨discPull_discFunction h _ _ _, discPull_discFunction h _ _ _⟩

end MainEquivalence.RootRatio
