/-
The invariant vectors of the functions on a group tensored with a representation.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.Lemmas.RepresentationTheory.FinDimTensor
import Canon.Lemmas.TensorCat.Gauging.Recovery.InvariantPoint
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Invariant vectors in `Fun(G) ⊗ V`

The invariant vectors `∑ₕ δₕ ⊗ h x` of `Fun(G) ⊗ V` are natural in the representation `V`,
multiplicative and carried into one another by the right translations; they identify `Fun(G) ⊗ V`
with the free `Fun(G)`-module on the space `V`.

* `TensorCat.Gauging.regularCoord`: the coordinate of a linear form.
* `TensorCat.Gauging.regularExchange`: the product of two free modules, as a morphism.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct

universe u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- Morphisms from the trivial representation are determined by their value at one. -/
theorem unit_hom_ext {W : Rep.FinDim k G} {f f' : 𝟙_ (Rep.FinDim k G) ⟶ W}
    (h : f.hom.hom (1 : k) = f'.hom.hom (1 : k)) : f = f' := by
  ext : 2
  exact Representation.IntertwiningMap.ext (LinearMap.ext_ring h)

/-- The invariant vectors are natural. -/
theorem invariantPoint_natural {V W : Rep.FinDim k G} (f : V ⟶ W) (x : V.obj.V) :
    invariantPoint W (f.hom.hom x) =
      invariantPoint V x ≫ (Rep.FinDim.regularAlgebraMon k G).X ◁ f := by
  have key : TensorProduct.map (LinearMap.id : (G → k) →ₗ[k] (G → k)) f.hom.hom.toLinearMap
      (∑ h : G, (Pi.single h (1 : k) : G → k) ⊗ₜ[k] V.obj.ρ h x) =
        ∑ h : G, (Pi.single h (1 : k) : G → k) ⊗ₜ[k] W.obj.ρ h (f.hom.hom x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [TensorProduct.map_tmul]
    exact congrArg ((Pi.single h (1 : k) : G → k) ⊗ₜ[k] ·)
      (LinearMap.congr_fun (f.hom.hom.isIntertwining' h) x)
  exact unit_hom_ext ((invariantPoint_one _ _).trans (key.symm.trans (congrArg
    (fun t : (G → k) ⊗[k] V.obj.V => TensorProduct.map LinearMap.id f.hom.hom.toLinearMap t)
    (invariantPoint_one V x)).symm))

/-- The right translation by `g` carries the vector of `x` to that of `g x`. -/
theorem invariantPoint_translation (V : Rep.FinDim k G) (g : G) (x : V.obj.V) :
    invariantPoint V x ≫ (Rep.FinDim.regularAlgebraTranslation k G g).hom ▷ V =
      invariantPoint V (V.obj.ρ g x) := by
  refine unit_hom_ext (Eq.trans (congrArg (fun t : (G → k) ⊗[k] V.obj.V => TensorProduct.map
    (LinearMap.funLeft k k (· * g)) LinearMap.id t) (invariantPoint_one V x)) ?_)
  rw [invariantPoint_one, map_sum]
  refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun h => ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply, Equiv.coe_mulRight, ← Module.End.mul_apply,
    ← map_mul, inv_mul_cancel_right]
  congr 1
  funext z
  simp [LinearMap.funLeft_apply, Pi.single_apply, eq_mul_inv_iff_mul_eq]

/-- The vector of one in the trivial representation is the unit. -/
theorem invariantPoint_unit :
    invariantPoint (𝟙_ (Rep.FinDim k G)) (1 : k) =
      η[(Rep.FinDim.regularAlgebraMon k G).X] ≫
        (ρ_ (Rep.FinDim.regularAlgebraMon k G).X).inv := by
  refine unit_hom_ext ((invariantPoint_one _ _).trans ?_)
  change ∑ h : G, (Pi.single h (1 : k) : G → k) ⊗ₜ[k] (1 : k) = (1 : G → k) ⊗ₜ[k] (1 : k)
  rw [← TensorProduct.sum_tmul, Finset.univ_sum_single]
  rfl

/-- The product of two free modules `(A ⊗ V) ⊗ (A ⊗ W) ⟶ A ⊗ (V ⊗ W)`: the second coefficient
braided past `V` and multiplied. -/
def regularExchange (V W : Rep.FinDim k G) :
    ((Rep.FinDim.regularAlgebraMon k G).X ⊗ V) ⊗ ((Rep.FinDim.regularAlgebraMon k G).X ⊗ W) ⟶
      (Rep.FinDim.regularAlgebraMon k G).X ⊗ (V ⊗ W) :=
  (α_ _ _ _).inv ≫
    ((β_ (Rep.FinDim.regularAlgebraMon k G).X ((Rep.FinDim.regularAlgebraMon k G).X ⊗ V)).inv ≫
      (α_ _ _ _).inv ≫ μ[(Rep.FinDim.regularAlgebraMon k G).X] ▷ V) ▷ W ≫ (α_ _ _ _).hom

omit [DecidableEq G] in
/-- The exchange on elementary tensors. -/
theorem regularExchange_apply (V W : Rep.FinDim k G) (f f' : G → k) (v : V.obj.V) (w : W.obj.V) :
    (regularExchange V W).hom.hom ((f ⊗ₜ[k] v) ⊗ₜ[k] (f' ⊗ₜ[k] w)) =
      (f' * f) ⊗ₜ[k] (v ⊗ₜ[k] w) :=
  rfl

/-- The vector of a tensor product is the exchange of the vectors. -/
theorem invariantPoint_tensor (V W : Rep.FinDim k G) (x : V.obj.V) (y : W.obj.V) :
    invariantPoint (V ⊗ W) (x ⊗ₜ[k] y) =
      (λ_ (𝟙_ (Rep.FinDim k G))).inv ≫ (invariantPoint V x ⊗ₘ invariantPoint W y) ≫
        regularExchange V W := by
  refine unit_hom_ext ((invariantPoint_one _ _).trans ?_)
  change _ = (regularExchange V W).hom.hom
    ((invariantPoint V x).hom.hom (1 : k) ⊗ₜ[k] (invariantPoint W y).hom.hom (1 : k))
  refine Eq.trans ?_ (congrArg₂ (fun (a : (G → k) ⊗[k] V.obj.V) (b : (G → k) ⊗[k] W.obj.V) =>
    (regularExchange V W).hom.hom (a ⊗ₜ[k] b))
      (invariantPoint_one V x)
      (invariantPoint_one W y)).symm
  refine Eq.trans ?_ (congrArg (regularExchange V W).hom.hom
    ((TensorProduct.sum_tmul _ _ _).trans
      (Finset.sum_congr rfl fun h _ => TensorProduct.tmul_sum _ _ _))).symm
  refine Eq.trans ?_ ((map_sum _ _ _).trans (Finset.sum_congr rfl fun h _ => map_sum _ _ _)).symm
  refine Finset.sum_congr rfl fun g _ => ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun h _ =>
    (regularExchange_apply V W _ _ _ _).symm)
  refine Eq.trans ?_ (Finset.sum_eq_single g ?_ ?_).symm
  · have : (Pi.single g (1 : k) : G → k) * Pi.single g 1 = Pi.single g 1 := by
      rw [← Pi.single_mul, _root_.mul_one]
    rw [this]
    rfl
  · intro h _ hh
    have : (Pi.single h (1 : k) : G → k) * Pi.single g 1 = 0 := by
      funext z
      by_cases hz : z = h
      · subst hz; simp [hh]
      · simp [hz]
    rw [this, TensorProduct.zero_tmul]
    rfl
  · simp

/-- The coordinate `v ↦ (h ↦ φ (h⁻¹ v))` of a linear form. -/
def regularCoord (V : Rep.FinDim k G) (φ : V.obj.V →ₗ[k] k) :
    V ⟶ (Rep.FinDim.regularAlgebraMon k G).X :=
  ObjectProperty.homMk (Rep.ofHom ⟨LinearMap.pi fun h => φ.comp (V.obj.ρ h⁻¹), fun g => by
    refine LinearMap.ext fun v => funext fun h => ?_
    change φ (V.obj.ρ h⁻¹ (V.obj.ρ g v)) = φ (V.obj.ρ (g⁻¹ * h)⁻¹ v)
    rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]⟩)

/-- The coordinate of a vector is the value of the form. -/
theorem invariantPoint_coord (V : Rep.FinDim k G) (x : V.obj.V) (φ : V.obj.V →ₗ[k] k) :
    invariantPoint V x ≫ (Rep.FinDim.regularAlgebraMon k G).X ◁ regularCoord V φ ≫
        μ[(Rep.FinDim.regularAlgebraMon k G).X] =
      φ x • η[(Rep.FinDim.regularAlgebraMon k G).X] := by
  have key : LinearMap.mul' k (G → k) (TensorProduct.map LinearMap.id
      (LinearMap.pi fun h => φ.comp (V.obj.ρ h⁻¹))
      (∑ h : G, (Pi.single h (1 : k) : G → k) ⊗ₜ[k] V.obj.ρ h x)) = φ x • (1 : G → k) := by
    funext z
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
      Finset.sum_apply, Pi.mul_apply]
    rw [Finset.sum_eq_single z]
    · simp [← Module.End.mul_apply, ← map_mul]
    · intro h _ hh
      simp [hh]
    · simp
  exact unit_hom_ext ((congrArg (fun t : (G → k) ⊗[k] V.obj.V => LinearMap.mul' k (G → k)
    (TensorProduct.map LinearMap.id (LinearMap.pi fun h => φ.comp (V.obj.ρ h⁻¹)) t))
      (invariantPoint_one V x)).trans key)

omit [DecidableEq G] in
/-- Multiplication of the coefficient, on elementary tensors. -/
theorem regular_smul_apply (V : Rep.FinDim k G) (f : G → k) (t : (G → k) ⊗[k] V.obj.V) :
    ((α_ _ _ V).inv ≫ μ[(Rep.FinDim.regularAlgebraMon k G).X] ▷ V).hom.hom (f ⊗ₜ[k] t) =
      TensorProduct.map (LinearMap.mulLeft k f) LinearMap.id t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    exact (congrArg _ (TensorProduct.tmul_zero _ _)).trans ((map_zero _).trans (map_zero _).symm)
  | tmul f' v => rfl
  | add t t' h h' =>
    exact (congrArg _ (TensorProduct.tmul_add _ _ _)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) h h').trans (map_add _ _ _).symm))

/-- A representation is spanned by the invariant vectors of a basis over the functions. -/
theorem sum_coord_invariantPoint {ι : Type*} [Fintype ι] (V : Rep.FinDim k G)
    (b : Module.Basis ι k V.obj.V) :
    ∑ j, regularCoord V (b.coord j) ≫ (ρ_ (Rep.FinDim.regularAlgebraMon k G).X).inv ≫
        (Rep.FinDim.regularAlgebraMon k G).X ◁ invariantPoint V (b j) ≫ (α_ _ _ _).inv ≫
          μ[(Rep.FinDim.regularAlgebraMon k G).X] ▷ V =
      (λ_ V).inv ≫ η[(Rep.FinDim.regularAlgebraMon k G).X] ▷ V := by
  ext : 2
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
  have key : ∑ j, TensorProduct.map (LinearMap.mulLeft k fun h => b.coord j (V.obj.ρ h⁻¹ v))
      LinearMap.id (∑ h : G, (Pi.single h (1 : k) : G → k) ⊗ₜ[k] V.obj.ρ h (b j)) =
        (1 : G → k) ⊗ₜ[k] v := by
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulLeft_apply]
    rw [Finset.sum_comm, ← Finset.univ_sum_single (1 : G → k), TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hδ : ∀ j, (fun h' => b.coord j (V.obj.ρ h'⁻¹ v)) * Pi.single h (1 : k) =
        b.coord j (V.obj.ρ h⁻¹ v) • (Pi.single h (1 : k) : G → k) := fun j => by
      funext z
      by_cases hz : z = h
      · subst hz; simp
      · simp [hz]
    simp only [hδ, TensorProduct.smul_tmul, ← map_smul, ← TensorProduct.tmul_sum, ← map_sum]
    simp only [Module.Basis.coord_apply, b.sum_repr, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply, Pi.one_apply]
  refine (Rep.FinDim.sum_hom_apply _ _ v).trans (Eq.trans ?_ key)
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (regular_smul_apply V (fun h => b.coord j (V.obj.ρ h⁻¹ v))
    ((invariantPoint V (b j)).hom.hom (1 : k))).trans
      (congrArg _ (invariantPoint_one V (b j)))

end TensorCat.Gauging

end
