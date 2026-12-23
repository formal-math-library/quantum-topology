import Canon.Lemmas.TensorCat.CutNetsSemisimple
import Canon.TensorCat.TubeCategory

/-!
# String nets on the annulus over a fusion category

The space `TensorCat.Tube.Hom k V W` of string nets on the annulus is, by definition, the space
of cut nets modulo slides of `Canon.Lemmas.TensorCat.CutNetsSemisimple`. Hence
the loops coloured by isomorphic objects agree (`TensorCat.Tube.mk_loop_of_iso`) and,
for a fusion category over an algebraically closed field, it is the direct sum over the classes
`a` of simple objects of the spaces of morphisms `a ⊗ V ⟶ W ⊗ a`
(`TensorCat.Tube.fusionEquiv`), and the nets on the annulus without boundary points form a
space whose dimension is the number of classes of simple objects
(`TensorCat.Tube.finrank_hom_unit`).
-/

universe w v u

noncomputable section

namespace TensorCat.Tube

open CategoryTheory MonoidalCategory DirectSum

/-- The loops around the annulus coloured by two isomorphic objects are the same net. -/
theorem mk_loop_of_iso (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X Y : C}
    (e : X ≅ Y) :
    mk k X ((ρ_ X).hom ≫ (λ_ X).inv) = mk k Y ((ρ_ Y).hom ≫ (λ_ Y).inv) :=
  CutNets.mk_loop_of_iso k e

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

open scoped Classical in
/-- **Nets on the annulus over a fusion category**: the space of nets from `V` to `W` is the
direct sum, over the classes `a` of simple objects, of the spaces of morphisms
`a ⊗ V ⟶ W ⊗ a`. -/
def fusionEquiv (V W : C) : (⨁ a : SimpleClass C, (a.out ⊗ V ⟶ W ⊗ a.out)) ≃ₗ[k] Hom k V W :=
  CutNets.fusionEquiv k V W

open scoped Classical in
/-- The equivalence `fusionEquiv` sends a morphism `f : a.out ⊗ V ⟶ W ⊗ a.out` in the summand of the
class `a` to the net with the strand `a.out` across the radius and `f` in the rectangle. -/
theorem fusionEquiv_lof (V W : C) (a : SimpleClass C) (f : a.out ⊗ V ⟶ W ⊗ a.out) :
    fusionEquiv k V W (lof k (SimpleClass C) (fun a => (a.out ⊗ V ⟶ W ⊗ a.out)) a f) =
      mk k a.out f :=
  CutNets.fusionEquiv_lof k V W a f

/-- Over a fusion category, the nets on the annulus without boundary points form a space whose
dimension is the number of classes of simple objects: one net for each simple object, the
circle around the annulus coloured by it. -/
theorem finrank_hom_unit : Module.finrank k (Hom k (𝟙_ C) (𝟙_ C)) = Nat.card (SimpleClass C) :=
  CutNets.finrank_hom_unit k

end TensorCat.Tube
