import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization

/-!
# Morphisms of finite-dimensional representations on pure tensors

The values of the tensor product of morphisms, the whiskerings, the associator and the unitors of
the monoidal category `Rep.FinDim k G` on pure tensors, and the evaluation of sums and scalar
multiples of its morphisms. All of them hold by unfolding.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Rep.FinDim

variable {k : Type u} [Field k] {G : Type u} [Group G]

/-- A composite `f ≫ g` of morphisms of `Rep.FinDim k G` sends a vector `u` to `g (f u)`. -/
theorem comp_hom_apply {U V W : FinDim k G} (f : U ⟶ V) (g : V ⟶ W) (u : U.obj) :
    (f ≫ g).hom.hom u = g.hom.hom (f.hom.hom u) := rfl

/-- The identity morphism of an object of `Rep.FinDim k G` fixes every vector. -/
theorem id_hom_apply (V : FinDim k G) (v : V.obj) : (𝟙 V : V ⟶ V).hom.hom v = v := rfl

/-- The tensor product `f ⊗ₘ g` of morphisms of `Rep.FinDim k G` sends a pure tensor `v ⊗ₜ w` to the
pure tensor `f v ⊗ₜ g w`. -/
theorem tensorHom_hom_tmul {V V' W W' : FinDim k G} (f : V ⟶ V') (g : W ⟶ W') (v : V.obj)
    (w : W.obj) : (f ⊗ₘ g).hom.hom (v ⊗ₜ[k] w) = f.hom.hom v ⊗ₜ[k] g.hom.hom w := rfl

/-- The whiskering `f ▷ W` in `Rep.FinDim k G` sends a pure tensor `v ⊗ₜ w` to `f v ⊗ₜ w`. -/
theorem whiskerRight_hom_tmul {V V' : FinDim k G} (f : V ⟶ V') (W : FinDim k G) (v : V.obj)
    (w : W.obj) : (f ▷ W).hom.hom (v ⊗ₜ[k] w) = f.hom.hom v ⊗ₜ[k] w := rfl

/-- The whiskering `V ◁ g` in `Rep.FinDim k G` sends a pure tensor `v ⊗ₜ w` to `v ⊗ₜ g w`. -/
theorem whiskerLeft_hom_tmul (V : FinDim k G) {W W' : FinDim k G} (g : W ⟶ W') (v : V.obj)
    (w : W.obj) : (V ◁ g).hom.hom (v ⊗ₜ[k] w) = v ⊗ₜ[k] g.hom.hom w := rfl

/-- The associator of `Rep.FinDim k G` sends `(u ⊗ₜ v) ⊗ₜ w` to `u ⊗ₜ (v ⊗ₜ w)`. -/
theorem associator_hom_hom_tmul (U V W : FinDim k G) (u : U.obj) (v : V.obj) (w : W.obj) :
    (α_ U V W).hom.hom.hom ((u ⊗ₜ[k] v) ⊗ₜ[k] w) = u ⊗ₜ[k] (v ⊗ₜ[k] w) := rfl

/-- The left unitor of `Rep.FinDim k G` sends `c ⊗ₜ v` to `c • v`. -/
theorem leftUnitor_hom_hom_tmul (V : FinDim k G) (c : k) (v : V.obj) :
    (λ_ V).hom.hom.hom (c ⊗ₜ[k] v) = c • v := rfl

/-- The right unitor of `Rep.FinDim k G` sends `v ⊗ₜ c` to `c • v`. -/
theorem rightUnitor_hom_hom_tmul (V : FinDim k G) (v : V.obj) (c : k) :
    (ρ_ V).hom.hom.hom (v ⊗ₜ[k] c) = c • v := rfl

/-- The inverse of the left unitor of `Rep.FinDim k G` sends `v` to `1 ⊗ₜ v`. -/
theorem leftUnitor_inv_hom_apply (V : FinDim k G) (v : V.obj) :
    (λ_ V).inv.hom.hom v = (1 : k) ⊗ₜ[k] v := rfl

/-- The inverse of the right unitor of `Rep.FinDim k G` sends `v` to `v ⊗ₜ 1`. -/
theorem rightUnitor_inv_hom_apply (V : FinDim k G) (v : V.obj) :
    (ρ_ V).inv.hom.hom v = v ⊗ₜ[k] (1 : k) := rfl

/-- The braiding of `Rep.FinDim k G` sends a pure tensor `v ⊗ₜ w` to `w ⊗ₜ v`. -/
theorem braiding_hom_hom_tmul (V W : FinDim k G) (v : V.obj) (w : W.obj) :
    (β_ V W).hom.hom.hom (v ⊗ₜ[k] w) = w ⊗ₜ[k] v := rfl

/-- A sum `f + g` of morphisms of `Rep.FinDim k G` is evaluated pointwise. -/
theorem add_hom_apply {V W : FinDim k G} (f g : V ⟶ W) (v : V.obj) :
    (f + g).hom.hom v = f.hom.hom v + g.hom.hom v := rfl

/-- A scalar multiple `c • f` of a morphism of `Rep.FinDim k G` is evaluated pointwise. -/
theorem smul_hom_apply {V W : FinDim k G} (c : k) (f : V ⟶ W) (v : V.obj) :
    (c • f).hom.hom v = c • f.hom.hom v := rfl

/-- The zero morphism of `Rep.FinDim k G` sends every vector to `0`. -/
theorem zero_hom_apply {V W : FinDim k G} (v : V.obj) : (0 : V ⟶ W).hom.hom v = 0 := rfl

/-- A finite sum of morphisms of `Rep.FinDim k G` is evaluated pointwise. -/
theorem sum_hom_apply {ι : Type*} (s : Finset ι) {V W : FinDim k G} (f : ι → (V ⟶ W))
    (v : V.obj) : (∑ i ∈ s, f i).hom.hom v = ∑ i ∈ s, (f i).hom.hom v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_hom_apply, ih]

end Rep.FinDim
