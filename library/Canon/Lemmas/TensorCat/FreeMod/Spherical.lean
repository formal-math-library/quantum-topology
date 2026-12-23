/-
The spherical structure of the category of modules over a commutative algebra with trivial
twist, and its positivity.
-/
import Canon.Lemmas.TensorCat.FreeMod.Pivotal
import Canon.Lemmas.TensorCat.PositiveSphericalTwist
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.RibbonSpherical

/-!
# Modules over a condensable algebra with trivial twist: sphericity and positivity

Let `C` be a braided monoidal category with duals, `θ` a ribbon structure of `C` and `A` a
commutative algebra of `C` with `θ_A = 𝟙`.  The category `ProjMod A` of retracts of free
`A`-modules has the pivotal structure `TensorCat.ProjMod.pivotal` of
`Canon.Lemmas.TensorCat.FreeMod.Pivotal`.  This file shows that it is spherical, computes its
dimensions, and shows that it is positive when `θ` is.

* `TensorCat.IsPositiveTwist.exists_pos_map_ribbonScalarDim`: for a positive ribbon structure,
  the dimension of every object that is not zero is a real cyclotomic number with a positive
  image.
* `TensorCat.FreeMod.rightTrace_hom_comp_whiskerLeft`,
  `TensorCat.FreeMod.leftTrace_hom_comp_whiskerLeft`: the traces of an endomorphism
  `g : V ⟶ V ⊗ A` of a free module, followed by a morphism `φ : A ⟶ 𝟙` of `C`, are the traces in
  `C` of `g` followed by `φ`.
* `TensorCat.FreeMod.leftTrace_eq_rightTrace`, `TensorCat.ProjMod.isSpherical`,
  `TensorCat.ProjMod.isSpherical_of_isFusion`: for a ribbon structure the left and the right
  trace agree, when the morphisms `A ⟶ 𝟙` separate the morphisms `𝟙 ⟶ A`, as in a fusion
  category.
* `TensorCat.FreeMod.traceForm`, `TensorCat.FreeMod.rightTrace_hom_comp_traceForm`,
  `TensorCat.ProjMod.smul_ribbonDim_eq_ribbonTrace`: the trace formula
  `tr_A(f) · dim A = tr_C(f)`, where on the right `f` is read as a morphism of `C`.
* `TensorCat.ProjMod.scalarDim_mul_ribbonScalarDim`: `dim_A P · dim A = dim M` for a module `P`
  with underlying object `M`.
* `TensorCat.ProjMod.isPositiveSpherical`, `TensorCat.ProjMod.isPositiveSpherical_toReal`: for a
  positive ribbon structure `θ` of a braided fusion category and a condensable algebra `A`
  with `θ_A = 𝟙`, the spherical structure of the fusion category of `A`-modules is positive.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Pivotal CenterInduction

universe w v u

namespace TensorCat

section Positive

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- For a positive ribbon structure, the dimension of every object that is not zero is a real
cyclotomic number with a positive image: the object is a direct sum of simple objects. -/
theorem IsPositiveTwist.exists_pos_map_ribbonScalarDim {φ : k →+* ℂ} (h : IsPositiveTwist φ θ)
    {X : C} (hX : 𝟙 X ≠ 0) :
    ribbonScalarDim k θ X ∈ maxCyclotomicReal k ∧
      ∃ r : ℝ, 0 < r ∧ φ (ribbonScalarDim k θ X) = (r : ℂ) := by
  have hF : IsFusion k C := h.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
  have hsum : ribbonScalarDim k θ X = ∑ j, ribbonScalarDim k θ (S j) := by
    have hd : ribbonDim θ X = ∑ j, ribbonDim θ (S j) :=
      ribbonDim_eq_sum_of_decomposition θ Finset.univ S (fun j => e.hom ≫ b.π j)
        (fun j => b.ι j ≫ e.inv)
        (by
          have h1 : ∀ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv = e.hom ≫ (b.π j ≫ b.ι j) ≫ e.inv :=
            fun j => by simp
          simp only [h1]
          rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb]
          simp)
        (fun j _ => by simp)
    rw [ribbonScalarDim, hd, endScalar_sum hU]
    rfl
  have hpos := ((isPositiveTwist_iff_forall_simple φ θ).1 h).2
  choose r hr hφ using fun j => hpos (S j) (hS j)
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra hne
    rw [not_nonempty_iff] at hne
    apply hX
    rw [← cancel_mono e.hom, ← cancel_epi e.inv]
    have h0 : 𝟙 b.pt = 0 := by
      rw [← IsBilimit.total hb]
      exact Finset.sum_of_isEmpty _
    simp [h0]
  refine ⟨?_, ∑ j, r j, Finset.sum_pos (fun j _ => hr j) hn, ?_⟩
  · rw [hsum]
    exact sum_mem fun j _ =>
      haveI := hS j
      h.1.ribbonScalarDim_mem_maxCyclotomicReal k (S j)
  · rw [hsum, map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => hφ j

end Positive

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace FreeMod

variable {A : C} [MonObj A] [IsCommMonObj A]

omit [MonObj A] [IsCommMonObj A] in
/-- Moving the factor `A` to the right and mapping it to the unit object by a morphism of `C`
is mapping it to the unit object. -/
@[reassoc]
theorem slide_comp_whiskerLeft (V W : C) (φ : A ⟶ 𝟙_ C) :
    slide A V W ≫ (V ⊗ W) ◁ φ = (V ◁ φ ≫ (ρ_ V).hom) ▷ W ≫ (ρ_ (V ⊗ W)).inv := by
  have h : slide A V W ≫ (V ⊗ W) ◁ φ =
      (α_ V A W).hom ≫ V ◁ ((β_ W A).inv ≫ W ◁ φ) ≫ (α_ V W (𝟙_ C)).inv := by
    simp only [slide]
    monoidal
  rw [h, ← BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
  monoidal

section Twist

variable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The right trace of an endomorphism `g : V ⟶ V ⊗ A` of a free module, followed by a morphism
`φ : A ⟶ 𝟙` of `C`, is the right trace in `C` of `g` followed by `φ`. -/
theorem rightTrace_hom_comp_whiskerLeft {V : FreeMod A} (g : V ⟶ V) (φ : A ⟶ 𝟙_ C) :
    (@rightTrace (FreeMod A) _ _ V (Vᘁ : FreeMod A) _ (twistedPairing θ V) g).hom ≫
        𝟙_ C ◁ φ ≫ (ρ_ (𝟙_ C)).hom =
      @rightTrace C _ _ V.obj (V.objᘁ : C) _ (TensorCat.twistedPairing θ V.obj)
        (g.hom ≫ V.obj ◁ φ ≫ (ρ_ V.obj).hom) := by
  have hη : η_ V (Vᘁ : FreeMod A) = inc (η_ V.obj (V.objᘁ : C)) := rfl
  have hε : @ExactPairing.evaluation (FreeMod A) _ _ (Vᘁ : FreeMod A) V (twistedPairing θ V) =
      inc (@ExactPairing.evaluation C _ _ (V.objᘁ : C) V.obj
        (TensorCat.twistedPairing θ V.obj)) := rfl
  dsimp only [rightTrace]
  rw [hη, hε, inc_comp_hom, comp_inc_hom, whiskerRight_hom]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  have hs : ∀ {Z : C} (h : V.obj ⊗ (V.objᘁ : C) ⟶ Z),
      slide A V.obj (Vᘁ : FreeMod A).obj ≫ (V ⊗ (Vᘁ : FreeMod A)).obj ◁ φ ≫
          h ▷ 𝟙_ C ≫ (ρ_ Z).hom =
        (V.obj ◁ φ ≫ (ρ_ V.obj).hom) ▷ (V.objᘁ : C) ≫ h := by
    intro Z h
    exact (slide_comp_whiskerLeft_assoc (A := A) V.obj (V.objᘁ : C) φ
      (h ▷ 𝟙_ C ≫ (ρ_ Z).hom)).trans (by rw [rightUnitor_naturality, Iso.inv_hom_id_assoc])
  rw [hs]
  simp only [comp_whiskerRight, Category.assoc]
  rfl

/-- The left trace of an endomorphism `g : V ⟶ V ⊗ A` of a free module, followed by a morphism
`φ : A ⟶ 𝟙` of `C`, is the left trace in `C` of `g` followed by `φ`. -/
theorem leftTrace_hom_comp_whiskerLeft {V : FreeMod A} (g : V ⟶ V) (φ : A ⟶ 𝟙_ C) :
    (@leftTrace (FreeMod A) _ _ V (Vᘁ : FreeMod A) _ (twistedPairing θ V) g).hom ≫
        𝟙_ C ◁ φ ≫ (ρ_ (𝟙_ C)).hom =
      @leftTrace C _ _ V.obj (V.objᘁ : C) _ (TensorCat.twistedPairing θ V.obj)
        (g.hom ≫ V.obj ◁ φ ≫ (ρ_ V.obj).hom) := by
  have hη : @ExactPairing.coevaluation (FreeMod A) _ _ (Vᘁ : FreeMod A) V (twistedPairing θ V) =
      inc (@ExactPairing.coevaluation C _ _ (V.objᘁ : C) V.obj
        (TensorCat.twistedPairing θ V.obj)) := rfl
  have hε : ε_ V (Vᘁ : FreeMod A) = inc (ε_ V.obj (V.objᘁ : C)) := rfl
  dsimp only [leftTrace]
  rw [hη, hε, inc_comp_hom, comp_inc_hom, whiskerLeft_hom]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [whiskerLeft_comp, Category.assoc]
  monoidal

variable {θ}

/-- **Sphericity for free modules.**  For a ribbon structure `θ` of `C`, the left and the right
trace of an endomorphism of a free `A`-module agree, for the duality twisted by `θ`, when the
morphisms from `A` to the unit object separate the morphisms from the unit object to `A`. -/
theorem leftTrace_eq_rightTrace (hθ : IsRibbon θ)
    (hsep : ∀ h₁ h₂ : 𝟙_ C ⟶ 𝟙_ C ⊗ A,
      (∀ φ : A ⟶ 𝟙_ C, h₁ ≫ 𝟙_ C ◁ φ = h₂ ≫ 𝟙_ C ◁ φ) → h₁ = h₂)
    {V : FreeMod A} (g : V ⟶ V) :
    @leftTrace (FreeMod A) _ _ V (Vᘁ : FreeMod A) _ (twistedPairing θ V) g =
      @rightTrace (FreeMod A) _ _ V (Vᘁ : FreeMod A) _ (twistedPairing θ V) g := by
  apply hom_ext
  refine hsep _ _ fun φ => ?_
  have h := (leftTrace_hom_comp_whiskerLeft θ g φ).trans
    ((hθ.leftTrace_eq_rightTrace V.obj (V.objᘁ : C) _).trans
      (rightTrace_hom_comp_whiskerLeft θ g φ).symm)
  rw [← cancel_mono (ρ_ (𝟙_ C)).hom]
  simpa only [Category.assoc] using h

/-- The trace form of the algebra `A`, for the duality twisted by `θ`: the morphism `A ⟶ 𝟙`
that closes the second input of the multiplication `A ⊗ A ⟶ A` with its output. -/
def traceForm (θ : 𝟭 C ≅ 𝟭 C) (A : C) [MonObj A] : A ⟶ 𝟙_ C :=
  @rightPartialTrace C _ _ A (Aᘁ : C) _ (TensorCat.twistedPairing θ A) A (𝟙_ C)
    (μ[A] ≫ (λ_ A).inv)

omit [IsCommMonObj A] in
/-- The trace form on the unit of the algebra is the dimension of the algebra. -/
theorem one_comp_traceForm (θ : 𝟭 C ≅ 𝟭 C) : η[A] ≫ traceForm θ A = ribbonDim θ A := by
  let _ := TensorCat.twistedPairing θ A
  have h : (𝟙 (𝟙_ C) ⊗ₘ 𝟙 A) = η[A] ▷ A ≫ μ[A] ≫ (λ_ A).inv := by
    rw [MonObj.one_mul_assoc, Iso.hom_inv_id, id_tensorHom_id]
  rw [traceForm, ← rightPartialTrace_comp_left, ← h, rightPartialTrace_tensorHom, ribbonDim,
    ribbonTrace_eq_rightTrace, Category.id_comp, ← unitors_equal, leftUnitor_naturality,
    unitors_equal, Iso.inv_hom_id_assoc]

omit [IsCommMonObj A] in
/-- The partial trace over `A` of the morphism of underlying objects given by an endomorphism
`g : V ⟶ V ⊗ A` of a free module is `g` followed by the trace form of `A`. -/
theorem rightPartialTrace_undMap (θ : 𝟭 C ≅ 𝟭 C) {V : FreeMod A} (g : V ⟶ V) :
    @rightPartialTrace C _ _ A (Aᘁ : C) _ (TensorCat.twistedPairing θ A) V.obj V.obj (undMap g) =
      g.hom ≫ V.obj ◁ traceForm θ A ≫ (ρ_ V.obj).hom := by
  let _ := TensorCat.twistedPairing θ A
  have h : undMap g = g.hom ▷ A ≫ ((α_ V.obj A A).hom ≫ V.obj ◁ (μ[A] ≫ (λ_ A).inv) ≫
      (α_ V.obj (𝟙_ C) A).inv) ≫ (ρ_ V.obj).hom ▷ A := by
    simp only [undMap, act]
    monoidal
  rw [h, rightPartialTrace_comp_left, rightPartialTrace_comp_right,
    rightPartialTrace_whiskerLeft]
  rfl

/-- **The trace formula for free modules.**  For a twist `θ`, the right trace of an
endomorphism `g` of a free `A`-module, followed by the trace form of `A`, is the trace in `C`
of the morphism of underlying objects given by `g`. -/
theorem rightTrace_hom_comp_traceForm {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {V : FreeMod A}
    (g : V ⟶ V) :
    (@rightTrace (FreeMod A) _ _ V (Vᘁ : FreeMod A) _ (twistedPairing θ V) g).hom ≫
        𝟙_ C ◁ traceForm θ A ≫ (ρ_ (𝟙_ C)).hom = ribbonTrace θ (undMap g) := by
  rw [rightTrace_hom_comp_whiskerLeft, ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ,
    ribbonTrace_eq_rightTrace, rightPartialTrace_undMap]

end Twist

section Separation

variable [Preadditive C]

omit [BraidedCategory C] in
/-- If every morphism from the unit object to `A` is von Neumann regular, the morphisms from
`A` to the unit object separate the morphisms from the unit object to `𝟙 ⊗ A`. -/
theorem eq_of_forall_comp_whiskerLeft_eq {A : C}
    (hreg : ∀ f : 𝟙_ C ⟶ A, ∃ g : A ⟶ 𝟙_ C, f ≫ g ≫ f = f) (h₁ h₂ : 𝟙_ C ⟶ 𝟙_ C ⊗ A)
    (h : ∀ φ : A ⟶ 𝟙_ C, h₁ ≫ 𝟙_ C ◁ φ = h₂ ≫ 𝟙_ C ◁ φ) : h₁ = h₂ := by
  obtain ⟨g, hg⟩ := hreg ((h₁ - h₂) ≫ (λ_ A).hom)
  have h0 : ((h₁ - h₂) ≫ (λ_ A).hom) ≫ g = 0 := by
    rw [Category.assoc, ← leftUnitor_naturality, ← Category.assoc, Preadditive.sub_comp, h g,
      sub_self, zero_comp]
  have h1 : (h₁ - h₂) ≫ (λ_ A).hom = 0 := by
    rw [← hg, ← Category.assoc, h0, zero_comp]
  have h2 : h₁ - h₂ = 0 := by
    rw [← cancel_mono (λ_ A).hom, h1, zero_comp]
  exact sub_eq_zero.1 h2

end Separation

end FreeMod

namespace ProjMod

open CategoryTheory.Idempotents

variable {A : C} [MonObj A] [IsCommMonObj A] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The category of modules over a commutative algebra with trivial twist is spherical.**
For a ribbon structure `θ` of `C` and a commutative algebra `A` with `θ_A = 𝟙`, the pivotal
structure `ProjMod.pivotal` of the category of retracts of free `A`-modules is spherical, when
the morphisms from `A` to the unit object separate the morphisms from the unit object to
`A`. -/
theorem isSpherical (hθ : IsRibbon θ) (hA : θ.hom.app A = 𝟙 A)
    (hsep : ∀ h₁ h₂ : 𝟙_ C ⟶ 𝟙_ C ⊗ A,
      (∀ φ : A ⟶ 𝟙_ C, h₁ ≫ 𝟙_ C ◁ φ = h₂ ≫ 𝟙_ C ◁ φ) → h₁ = h₂) :
    @IsSpherical (ProjMod A) _ _ _ (pivotal hθ.1 hA) := by
  let _ := pivotal hθ.1 hA
  refine ⟨fun {P} f => ?_⟩
  apply Karoubi.hom_ext
  rw [leftTrace_pivotal_f, rightTrace_pivotal_f]
  exact FreeMod.leftTrace_eq_rightTrace hθ hsep f.f

/-- The pivotal structure of the category of modules over a commutative algebra with trivial
twist of a braided fusion category with a ribbon structure is spherical. -/
theorem isSpherical_of_isFusion (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [IsFusion k C] (hθ : IsRibbon θ) (hA : θ.hom.app A = 𝟙 A) :
    @IsSpherical (ProjMod A) _ _ _ (pivotal hθ.1 hA) :=
  isSpherical hθ hA (FreeMod.eq_of_forall_comp_whiskerLeft_eq fun f =>
    SemisimpleAbelian.exists_regular_of_isSemisimple k f)

section Linear

variable {k : Type w} [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- **The trace formula for modules.**  If the right trace of an endomorphism `f` of a retract
of a free `A`-module is the scalar `c`, then `c · dim A` is the trace in `C` of the morphism of
underlying objects given by `f`. -/
theorem smul_ribbonDim_eq_ribbonTrace (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) {P : ProjMod A}
    (f : P ⟶ P) {c : k}
    (hc : @PivotalCategoryB.rightTrace (ProjMod A) _ _ _ (pivotal hθ hA) P f =
      c • 𝟙 (𝟙_ (ProjMod A))) :
    c • ribbonDim θ A = ribbonTrace θ (FreeMod.undMap f.f) := by
  have h1 : @Pivotal.rightTrace (FreeMod A) _ _ P.X (P.Xᘁ : FreeMod A) _
      (FreeMod.twistedPairing θ P.X) f.f = c • 𝟙 (𝟙_ (FreeMod A)) := by
    rw [← rightTrace_pivotal_f hθ hA, hc]
    rfl
  have h2 := FreeMod.rightTrace_hom_comp_traceForm hθ f.f
  rw [h1] at h2
  rw [← h2, ← FreeMod.one_comp_traceForm]
  have h3 : (c • 𝟙 (𝟙_ (FreeMod A))).hom = c • FreeMod.unit A (𝟙_ C) := rfl
  rw [h3, Linear.smul_comp, FreeMod.unit]
  congr 1
  simp only [Category.assoc, ← whiskerLeft_comp_assoc]
  rw [← unitors_equal, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]

/-- **The dimension of a module.**  Let `θ` be a ribbon structure of a braided fusion category
and `A` a connected commutative algebra with `θ_A = 𝟙`.  For a retract `P` of a free
`A`-module whose underlying object is `M` (the image of the idempotent of `C` given by `P`),
`dim_A P · dim A = dim M`. -/
theorem scalarDim_mul_ribbonScalarDim [IsFusion k C] (hθ : IsRibbon θ) (hA : θ.hom.app A = 𝟙 A)
    (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1) (P : ProjMod A) {M : C} (i : M ⟶ P.X.obj ⊗ A)
    (p : P.X.obj ⊗ A ⟶ M) (hip : i ≫ p = 𝟙 M) (hpi : p ≫ i = FreeMod.undMap P.p) :
    @PivotalCategoryB.scalarDim (ProjMod A) _ _ _ k _ _ _ (pivotal hθ.1 hA) P *
      ribbonScalarDim k θ A = ribbonScalarDim k θ M := by
  let _ := pivotal hθ.1 hA
  have hS : IsSpherical (ProjMod A) := isSpherical_of_isFusion k hθ hA
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have hU' : Function.Bijective (algebraMap k (End (𝟙_ (ProjMod A)))) :=
    bijective_algebraMap_end_unit k hconn
  have hc : PivotalCategoryB.rightTrace (𝟙 P) =
      PivotalCategoryB.scalarDim k P • 𝟙 (𝟙_ (ProjMod A)) := by
    rw [← hS.leftTrace_eq_rightTrace]
    exact (endScalar_smul_id_eq hU' _).symm
  have h := smul_ribbonDim_eq_ribbonTrace hθ.1 hA (𝟙 P) hc
  have h' : ribbonTrace θ (FreeMod.undMap (𝟙 P : P ⟶ P).f) = ribbonDim θ M := by
    change ribbonTrace θ (FreeMod.undMap P.p) = _
    rw [← hpi, ribbonTrace_comm, hip]
    rfl
  rw [h'] at h
  have h'' := congrArg (endScalar k) h
  rw [endScalar_smul hU] at h''
  exact h''

/-- **Modules over a condensable algebra with trivial twist form a positive spherical
category.**  Let `θ` be a positive ribbon structure of a braided fusion category `C` over an
algebraically closed field of characteristic zero, for a homomorphism `φ` from the field to
`ℂ` whose restriction to the real cyclotomic numbers is the embedding `ϕ`, and let `A` be a
condensable algebra of `C` with `θ_A = 𝟙`.  Then the spherical structure `ProjMod.pivotal` of
the fusion category of retracts of free `A`-modules is positive for `ϕ`: the dimension of a
module is the dimension of its underlying object divided by the dimension of `A`. -/
theorem isPositiveSpherical [IsAlgClosed k] [CharZero k] {ϕ : maxCyclotomicReal k →+* ℝ}
    {φ : k →+* ℂ} (hφ : ∀ z : maxCyclotomicReal k, φ z = (ϕ z : ℂ)) (hθ : IsPositiveTwist φ θ)
    (hA : IsCondensable k A) (hA' : θ.hom.app A = 𝟙 A) :
    @IsPositiveSpherical k _ ϕ (ProjMod A) _ _ _ _ _ (pivotal hθ.1.2.1 hA') := by
  have hF : IsFusion k C := hθ.1.1
  have hrib : IsRibbon θ := hθ.1.2
  let _ := pivotal hrib.1 hA'
  have hS : IsSpherical (ProjMod A) := isSpherical_of_isFusion k hrib hA'
  have hFA : IsFusion k (ProjMod A) := isFusion k hA
  have hconn : Module.finrank k (𝟙_ C ⟶ A) = 1 := hA.2.2
  refine (isPositiveSpherical_iff_forall_simple ϕ).2 ⟨hFA, hS, fun P hP => ?_⟩
  -- the underlying object of `P`
  have hic : IsIdempotentComplete C := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  obtain ⟨M, i, p, hip, hpi⟩ := hic.idempotents_split _ (FreeMod.undMap P.p)
    (by rw [← FreeMod.undMap_comp, P.idem])
  have hdim := scalarDim_mul_ribbonScalarDim hrib hA' hconn P i p hip hpi
  -- the algebra and the underlying object are not zero
  have hA0 : 𝟙 A ≠ 0 := by
    intro h0
    have hsub : Subsingleton (𝟙_ C ⟶ A) :=
      ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, h0, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at hconn
    exact zero_ne_one hconn
  have hM0 : 𝟙 M ≠ 0 := by
    intro h0
    apply id_nonzero P
    apply Karoubi.Hom.ext
    apply FreeMod.hom_ext
    change P.p.hom = 0
    rw [← FreeMod.unit_comp_undMap, ← hpi, ← Category.comp_id p, h0, comp_zero, zero_comp,
      comp_zero]
  obtain ⟨hAmem, rA, hrA, hφA⟩ := hθ.exists_pos_map_ribbonScalarDim hA0
  obtain ⟨hMmem, rM, hrM, hφM⟩ := hθ.exists_pos_map_ribbonScalarDim hM0
  have hne : ribbonScalarDim k θ A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hφA
    exact hrA.ne' (Complex.ofReal_eq_zero.1 hφA.symm)
  have hd : ribbonScalarDim k θ M / ribbonScalarDim k θ A = PivotalCategoryB.scalarDim k P :=
    (eq_div_of_mul_eq hne hdim).symm
  refine ⟨⟨_, div_mem hMmem hAmem⟩, hd, ?_⟩
  have h1 : ((ϕ ⟨_, div_mem hMmem hAmem⟩ : ℝ) : ℂ) = ((rM / rA : ℝ) : ℂ) := by
    rw [← hφ, map_div₀, hφM, hφA, Complex.ofReal_div]
  rw [Complex.ofReal_injective h1]
  exact div_pos hrM hrA

end Linear

section Complex

variable [Preadditive C] [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]

/-- Over the complex numbers: for a positive ribbon structure `θ` of a braided fusion category
and a condensable algebra `A` with `θ_A = 𝟙`, the spherical structure of the fusion category of
retracts of free `A`-modules is positive for the inclusion of the real cyclotomic numbers into
`ℝ`. -/
theorem isPositiveSpherical_toReal (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hA : IsCondensable ℂ A) (hA' : θ.hom.app A = 𝟙 A) :
    @IsPositiveSpherical ℂ _ maxCyclotomicReal.toReal (ProjMod A) _ _ _ _ _
      (pivotal hθ.1.2.1 hA') :=
  isPositiveSpherical (fun z => (RealCyclotomic.ofReal_re z.2).symm) hθ hA hA'

end Complex

end ProjMod

end TensorCat
