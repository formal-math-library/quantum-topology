import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Encodable.Basic

/-!
# Cofree simplicial sets

The cofree simplicial set on a type `κ` has as `n`-simplices the families of elements of `κ`
indexed by the simplices of `Δ[n]`. A map into it is a family of functions, one on the simplices of
each dimension, with no condition. Hence maps extend along monomorphisms, every simplicial set
with few enough simplices embeds in one, and two simplices of a cofree simplicial set can be
encoded in one element of `κ` when `κ` is a type of sequences.
-/

universe u

open CategoryTheory Simplicial Limits Opposite HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace TangleGeneral

variable {κ : Type u}

/-- The cofree simplicial set on `κ`. -/
def cofree (κ : Type u) : SSet.{u} where
  obj n := ∀ m : SimplexCategory, (m ⟶ n.unop) → κ
  map θ := ↾fun v m φ => v m (φ ≫ θ.unop)

/-- The map into a cofree simplicial set with given values. -/
def cofreeLift {K : SSet.{u}} (c : ∀ m : SimplexCategory, K.obj (op m) → κ) : K ⟶ cofree κ where
  app _ := ↾fun x m φ => c m (K.map φ.op x)
  naturality n n' θ := by
    ext x
    funext m φ
    change c m (K.map φ.op (K.map θ x)) = c m (K.map (φ ≫ θ.unop).op x)
    rw [← Functor.map_comp_apply]
    rfl

/-- The value of a map given by `cofreeLift` at the identity. -/
theorem cofreeLift_app_id {K : SSet.{u}} (c : ∀ m : SimplexCategory, K.obj (op m) → κ)
    (m : SimplexCategory) (x : K.obj (op m)) :
    (cofreeLift c).app (op m) x m (𝟙 m) = c m x := by
  change c m (K.map (𝟙 (op m)) x) = c m x
  rw [Functor.map_id_apply]

/-- Maps into a cofree simplicial set are determined by their values at the identities. -/
theorem cofree_hom_ext {K : SSet.{u}} {f g : K ⟶ cofree κ}
    (h : ∀ (m : SimplexCategory) (x : K.obj (op m)),
      f.app (op m) x m (𝟙 m) = g.app (op m) x m (𝟙 m)) : f = g := by
  ext n x
  funext m φ
  have hf := congrFun (congrFun (NatTrans.naturality_apply f φ.op x) m) (𝟙 m)
  have hg := congrFun (congrFun (NatTrans.naturality_apply g φ.op x) m) (𝟙 m)
  refine Eq.trans ?_ ((hf.symm.trans ((h m (K.map φ.op x)).trans hg)).trans ?_)
  · exact (congrArg (f.app n x m) (Category.id_comp φ)).symm
  · exact congrArg (g.app n x m) (Category.id_comp φ)

/-- Maps into a cofree simplicial set extend along monomorphisms. -/
theorem rlp_monomorphisms_from_cofree [Nonempty κ] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from (cofree κ)) := by
  intro A K j hj
  refine ⟨fun {f _} _ => ?_⟩
  have : Mono j := hj
  let l : K ⟶ cofree κ := cofreeLift fun m =>
    Function.extend (j.app (op m)) (fun y => f.app (op m) y m (𝟙 m))
      fun _ => Classical.arbitrary κ
  refine CommSq.HasLift.mk' ⟨l, cofree_hom_ext fun m y => ?_, terminal.hom_ext _ _⟩
  change l.app (op m) (j.app (op m) y) m (𝟙 m) = f.app (op m) y m (𝟙 m)
  rw [cofreeLift_app_id]
  exact ((mono_iff_injective _).1 (inferInstanceAs (Mono (j.app (op m))))).extend_apply _ _ y

/-- A cofree simplicial set is a Kan complex. -/
theorem kanComplex_cofree [Nonempty κ] : SSet.KanComplex (cofree κ) :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2 (fun _ _ i hi =>
    rlp_monomorphisms_from_cofree i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)))

/-- The indices of the values of two simplices of a cofree simplicial set of sequences. -/
instance countable_sigma_hom (m : SimplexCategory) :
    Countable (Σ m' : SimplexCategory, (m' ⟶ m) × ℕ) := by
  have : Countable SimplexCategory :=
    Function.Injective.countable (f := SimplexCategory.len) fun _ _ h => SimplexCategory.ext h
  have : ∀ m' : SimplexCategory, Countable (m' ⟶ m) := fun m' =>
    Function.Injective.countable (f := fun φ => (φ.toOrderHom : Fin (m'.len + 1) → Fin (m.len + 1)))
      fun φ ψ h => SimplexCategory.Hom.ext φ ψ (OrderHom.ext _ _ h)
  infer_instance

/-- Two simplices of a cofree simplicial set on a type of sequences are encoded in one
sequence. -/
theorem exists_injective_pair (κ₀ : Type u) [Nonempty κ₀] (m : SimplexCategory) :
    ∃ e : (cofree (ℕ → κ₀)).obj (op m) × (cofree (ℕ → κ₀)).obj (op m) → (ℕ → κ₀),
      Function.Injective e := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat
    ((Σ m' : SimplexCategory, (m' ⟶ m) × ℕ) ⊕ (Σ m' : SimplexCategory, (m' ⟶ m) × ℕ))
  refine ⟨fun x => Function.extend g
    (Sum.elim (fun i => x.1 i.1 i.2.1 i.2.2) fun i => x.2 i.1 i.2.1 i.2.2)
    fun _ => Classical.arbitrary κ₀, fun x y hxy => ?_⟩
  have key := fun i => congrFun hxy (g i)
  simp only [hg.extend_apply] at key
  refine Prod.ext ?_ ?_ <;> funext m' φ n
  · exact key (.inl ⟨m', φ, n⟩)
  · exact key (.inr ⟨m', φ, n⟩)

end TangleGeneral
