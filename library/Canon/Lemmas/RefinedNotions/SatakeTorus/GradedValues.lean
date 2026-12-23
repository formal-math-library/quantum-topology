import Canon.Lemmas.RefinedNotions.SatakeTorus.ConvolutionUnique
import Canon.Lemmas.StatementNotions.SatakeTorus.StalksConvolution

/-!
# The values of a convolution of D-modules on the Grassmannian of a torus

The values at the rational points of the affine Grassmannian carry the convolution of equivariant
D-modules to the tensor product of graded vector spaces: the value of `A ⋆ B` at `y` is the sum of
the `A_a ⊗ B_b` with `a + b = y`, and in it `v ⋆ w` is `v ⊗ w`.

## Main definitions

* `RefinedNotions.TorusDModule.valuesConvolution`: the convolution whose values are the graded tensor
  products of the values.

## Main results

* `RefinedNotions.TorusDModule.exists_monoidal_rationalValues`: so it is for every convolution.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement
open StatementNotions.SatakeTorus LanglandsSatake.Torus GradedObject.Monoidal

namespace RefinedNotions.TorusDModule

open scoped Classical TensorProduct

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (M : Type u) [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The monoidal structure on the D-modules carried over from the graded tensor product of their
values at the rational points. -/
@[instance_reducible]
def valuesMonoidal : MonoidalCategory (TorusDModule k M) :=
  Monoidal.transport (rationalValues k M).asEquivalence.symm

/-- For it the values at the rational points are a monoidal functor. -/
@[instance_reducible]
def monoidalRationalValues : letI := valuesMonoidal k M; (rationalValues k M).Monoidal :=
  (inferInstance : (Monoidal.equivalenceTransported
    (rationalValues k M).asEquivalence.symm).inverse.Monoidal)

variable {k M}

/-- The values of a D-module at the rational points, as a graded space. -/
abbrev valueFamily (A : TorusDModule k M) : Stalks k M := fun y => rationalValue A.crystal y

/-- The values of a tensor product are the graded tensor product of the values. -/
def tensorValues (A B : TorusDModule k M) :
    letI := valuesMonoidal k M
    (valueFamily A ⊗ valueFamily B : Stalks k M) ≅ valueFamily (A ⊗ B) :=
  letI := valuesMonoidal k M
  letI := monoidalRationalValues k M
  (IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso (Functor.Monoidal.μIso (rationalValues k M) A B)

/-- A map on the values at the rational points. -/
abbrev valueMaps {A B : TorusDModule k M} (φ : A ⟶ B) : valueFamily A ⟶ valueFamily B :=
  valueFamilyMap φ

/-- The comparison is natural. -/
theorem tensorValues_natural {A A' B B' : TorusDModule k M} (φ : A ⟶ A') (ψ : B ⟶ B') :
    letI := valuesMonoidal k M
    (tensorValues A B).hom ≫ valueMaps (φ ⊗ₘ ψ) =
      (valueMaps φ ⊗ₘ valueMaps ψ) ≫ (tensorValues A' B').hom := by
  let := valuesMonoidal k M
  let := monoidalRationalValues k M
  exact congrArg (IsTorusSatakeFamily (k := k) (M := M)).ι.map
    (Functor.LaxMonoidal.μ_natural (rationalValues k M) φ ψ).symm

/-- The comparison respects the associativity constraints. -/
theorem tensorValues_whisker_assoc (A B C : TorusDModule k M) :
    letI := valuesMonoidal k M
    ((tensorValues A B).hom ▷ valueFamily C) ≫ (tensorValues (A ⊗ B) C).hom ≫
        valueMaps (α_ A B C).hom =
      (α_ (valueFamily A) (valueFamily B) (valueFamily C)).hom ≫
        (valueFamily A ◁ (tensorValues B C).hom) ≫ (tensorValues A (B ⊗ C)).hom := by
  let := valuesMonoidal k M
  let := monoidalRationalValues k M
  exact congrArg (IsTorusSatakeFamily (k := k) (M := M)).ι.map
    (Functor.LaxMonoidal.associativity (rationalValues k M) A B C)

/-- The comparison respects the associativity constraints, written with tensor products of maps. -/
theorem tensorValues_assoc (A B C : TorusDModule k M) :
    letI := valuesMonoidal k M
    ((tensorValues A B).hom ⊗ₘ 𝟙 (valueFamily C)) ≫ (tensorValues (A ⊗ B) C).hom ≫
        valueMaps (α_ A B C).hom =
      (α_ (valueFamily A) (valueFamily B) (valueFamily C)).hom ≫
        (𝟙 (valueFamily A) ⊗ₘ (tensorValues B C).hom) ≫ (tensorValues A (B ⊗ C)).hom := by
  let := valuesMonoidal k M
  have h₁ : ((tensorValues A B).hom ⊗ₘ 𝟙 (valueFamily C)) =
      (tensorValues A B).hom ▷ valueFamily C := tensorHom_id _ _
  have h₂ : (𝟙 (valueFamily A) ⊗ₘ (tensorValues B C).hom) =
      valueFamily A ◁ (tensorValues B C).hom := id_tensorHom _ _
  refine (congrArg (· ≫ (tensorValues (A ⊗ B) C).hom ≫ valueMaps (α_ A B C).hom) h₁).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => (α_ (valueFamily A) (valueFamily B) (valueFamily C)).hom ≫
    t ≫ (tensorValues A (B ⊗ C)).hom) h₂.symm)
  exact tensorValues_whisker_assoc A B C

/-- The tensor product of two values, as bilinear maps at the rational points. -/
def valuesBilinear (A B : TorusDModule k M) :
    letI := valuesMonoidal k M
    RationalBilinear A.crystal B.crystal (A ⊗ B).crystal :=
  fun a b => summandBilinear (Iso.refl (valueFamily A)) (Iso.refl (valueFamily B))
    (tensorValues A B).hom a b (a + b) rfl

/-- **The tensor product of two D-modules is a convolution product.** -/
def valuesProduct (A B : TorusDModule k M) :
    letI := valuesMonoidal k M
    ConvolutionProduct A B (A ⊗ B) :=
  letI := valuesMonoidal k M
  productOfRational (valuesBilinear A B) fun W q' =>
    existsUnique_summandBilinear_factor (Iso.refl (valueFamily A)) (Iso.refl (valueFamily B))
      (tensorValues A B) W q'

/-- The convolution of maps on the elements. -/
theorem valuesProduct_natural {A A' B B' : TorusDModule k M} (φ : A ⟶ A') (ψ : B ⟶ B')
    {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (a : A.crystal.value R x)
    (b : B.crystal.value R y) :
    letI := valuesMonoidal k M
    Crystal.valueMap (φ ⊗ₘ ψ).1 R z ((valuesProduct A B).mul h a b) =
      (valuesProduct A' B').mul h (Crystal.valueMap φ.1 R x a) (Crystal.valueMap ψ.1 R y b) := by
  let := valuesMonoidal k M
  rw [valuesProduct, valuesProduct, productOfRational_mul, productOfRational_mul]
  refine valueMap_pairAt φ.1 ψ.1 (φ ⊗ₘ ψ).1 (valuesBilinear A B) (valuesBilinear A' B')
    (fun a b v w => ?_) x y z a b
  have hf {A B : TorusDModule k M} (φ : A ⟶ B) : valueMaps φ ≫ (Iso.refl (valueFamily B)).hom =
      (Iso.refl (valueFamily A)).hom ≫ valueMaps φ := by
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact map_summandBilinear (eX := Iso.refl (valueFamily A)) (eY := Iso.refl (valueFamily B))
    (eX' := Iso.refl (valueFamily A')) (eY' := Iso.refl (valueFamily B'))
    (θ := (tensorValues A B).hom) (θ' := (tensorValues A' B').hom)
    (valueMaps φ) (valueMaps ψ) (valueMaps (φ ⊗ₘ ψ)) (tensorValues_natural φ ψ)
    (fX := valueMaps φ) (gY := valueMaps ψ) (hf φ) (hf ψ) a b (a + b) rfl v w

/-- The convolution of three elements. -/
theorem valuesProduct_assoc (A B C : TorusDModule k M) {R : CommAlgCat.{u} k}
    {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y w xy yw xyw : DRPoint k M R}
    {p p' q q' : TwistedDRPoint k M R} (h : IsTwistedClass g x y xy p)
    (h' : IsTwistedClass (g * g') xy w xyw p') (j : IsTwistedClass g' y w yw q)
    (j' : IsTwistedClass g x yw xyw q') (a : A.crystal.value R x) (b : B.crystal.value R y)
    (c : C.crystal.value R w) :
    letI := valuesMonoidal k M
    Crystal.valueMap (α_ A B C).hom.1 R xyw
        ((valuesProduct (A ⊗ B) C).mul h' ((valuesProduct A B).mul h a b) c) =
      (valuesProduct A (B ⊗ C)).mul j' a ((valuesProduct B C).mul j b c) := by
  let := valuesMonoidal k M
  rw [valuesProduct, valuesProduct, valuesProduct, valuesProduct, productOfRational_mul,
    productOfRational_mul, productOfRational_mul, productOfRational_mul]
  refine pairAt_assoc (valuesBilinear A B) (valuesBilinear (A ⊗ B) C)
    (valuesBilinear B C) (valuesBilinear A (B ⊗ C)) (α_ A B C).hom.1 h.degree_eq j.degree_eq
    (fun a b c v w t => ?_) a b c
  have hcongr : ∀ (j : TorusGrassmannianPoints k M) (hj : a + b + c = j),
      part (A ⊗ (B ⊗ C)).crystal xyw (a + b + c)
          ((valueMaps (α_ A B C).hom (a + b + c)).hom
            (valuesBilinear (A ⊗ B) C (a + b) c (valuesBilinear A B a b v w) t)) =
        part (A ⊗ (B ⊗ C)).crystal xyw j
          ((valueMaps (α_ A B C).hom j).hom
            (summandBilinear (Iso.refl (valueFamily (A ⊗ B))) (Iso.refl (valueFamily C))
              (tensorValues (A ⊗ B) C).hom (a + b) c j hj (valuesBilinear A B a b v w) t)) := by
    intro j hj
    subst hj
    rfl
  refine (hcongr (a + (b + c)) (add_assoc a b c)).trans
    (congrArg (part _ xyw (a + (b + c))) ?_)
  have key := summandBilinear_assoc (eX := Iso.refl (valueFamily A))
    (eY := Iso.refl (valueFamily B))
    (eZ := Iso.refl (valueFamily C)) (eU := Iso.refl (valueFamily (A ⊗ B)))
    (eU' := Iso.refl (valueFamily (B ⊗ C))) (τ := (tensorValues A B).hom)
    (τ' := (tensorValues B C).hom) (valueMaps (α_ A B C).hom) (tensorValues_assoc A B C)
    a b c (a + (b + c)) (add_assoc a b c) rfl v w t
  rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.comp_id] at key
  exact key

/-- **Convolution, given by the graded tensor product of the values.** -/
def valuesConvolution : ConvolutionStructure k M where
  toMonoidalCategory := valuesMonoidal k M
  product A B := valuesProduct A B
  natural φ ψ := valuesProduct_natural φ ψ
  mul_assoc A B C := valuesProduct_assoc A B C

/-- At the rational points the convolution of two values is their tensor product. -/
theorem valuesProduct_mul {A B : TorusDModule k M} {a b : TorusGrassmannianPoints k M}
    {g : LoopGroup k (AddMonoidAlgebra k M) (Red (CommAlgCat.of k k))}
    {p : TwistedDRPoint k M (CommAlgCat.of k k)}
    (h : IsTwistedClass g (constPoint _ a) (constPoint _ b) (constPoint _ (a + b)) p)
    (v : rationalValue A.crystal a) (w : rationalValue B.crystal b) :
    (valuesProduct A B).mul h v w = ((tensorValues A B).hom (a + b)).hom
      ((ιTensorObj (valueFamily A) (valueFamily B) a b (a + b) rfl).hom (v ⊗ₜ[k] w)) := by
  let := valuesMonoidal k M
  rw [valuesProduct, productOfRational_mul]
  exact pairAt_congr (valuesBilinear A B) rfl rfl rfl v w

/-- **The values at the rational points carry convolution to the graded tensor product**, for every
convolution: the value of `A ⋆ B` at `y` is the sum of the `A_a ⊗ B_b` with `a + b = y`, and there
`v ⋆ w` is `v ⊗ w`. -/
theorem exists_monoidal_rationalValues (c : ConvolutionStructure k M) :
    letI := c.toMonoidalCategory
    ∃ F : (rationalValues k M).Monoidal, ∀ (A B : TorusDModule k M)
      {a b : TorusGrassmannianPoints k M}
      {g : LoopGroup k (AddMonoidAlgebra k M) (Red (CommAlgCat.of k k))}
      {p : TwistedDRPoint k M (CommAlgCat.of k k)}
      (h : IsTwistedClass g (constPoint _ a) (constPoint _ b) (constPoint _ (a + b)) p)
      (v : rationalValue A.crystal a) (w : rationalValue B.crystal b),
      ((F.μ A B).hom (a + b)).hom
          ((ιTensorObj (valueFamily A) (valueFamily B) a b (a + b) rfl).hom (v ⊗ₜ[k] w)) =
        (c.product A B).mul h v w := by
  let c' : ConvolutionStructure k M := valuesConvolution
  obtain ⟨F, hF, -⟩ := SatakeTorus.existsUnique_monoidal_identity c c'
  let G : Convolved c' ⥤ (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory :=
    rationalValues k M
  let _ : G.Monoidal := monoidalRationalValues k M
  refine ⟨(inferInstance : (Convolved.identity c c' ⋙ G).Monoidal), fun A B a b g p h v w => ?_⟩
  refine Eq.trans ?_ (hF A B h v w)
  exact congrArg (Crystal.valueMap (F.μ A B).1 (CommAlgCat.of k k) (constPoint _ (a + b)))
    (valuesProduct_mul h v w).symm

end RefinedNotions.TorusDModule

end
