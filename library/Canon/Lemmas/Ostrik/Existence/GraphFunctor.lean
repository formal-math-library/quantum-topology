/-
The endofunctor of a finite graph on families of vector spaces and its pairing with itself.
-/
import Canon.Lemmas.CategoryTheory.LinearEndofunctors
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Complex.Basic

/-!
# The endofunctor of a finite graph

For a finite simple graph `Gr` on `I`, the endofunctor `F` of the families `x` of
finite-dimensional complex vector spaces indexed by `I` is `(F x)_w = ∏_{v ~ w} x_v`. Numbers
`c w v` with `c w v * c v w = -1` on the edges give a pairing of `F` with itself: the cup takes
`a` in `x_w` to `c w v • a` in the summand of the walk `w ~ v ~ w`, and the cap takes this
summand back with the factor `-c w v`. The loop value is `-∑_{v ~ w} (c w v) ^ 2`.

* `TensorCat.Ostrik.GraphModule.graphEndo`: the endofunctor, as a linear endofunctor.
* `TensorCat.Ostrik.GraphModule.exactPairing`: the pairing.
* `TensorCat.Ostrik.GraphModule.cup_comp_cap`: the loop value.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat.Ostrik.GraphModule

attribute [local instance] endofunctorMonoidalCategory

variable {I : Type} [Fintype I] [DecidableEq I] (Gr : SimpleGraph I) [DecidableRel Gr.Adj]

/-- The families of finite-dimensional complex vector spaces indexed by `I`. -/
abbrev Fam (I : Type) : Type 1 := Discrete I ⥤ FGModuleCat.{0} ℂ

/-- The endofunctor `x ↦ (∏_{v ~ w} x_v)_w` of a graph. -/
def graphFunctor : Fam I ⥤ Fam I where
  obj x := Discrete.functor fun w => FGModuleCat.of ℂ (∀ v : {v // Gr.Adj v w}, x.obj ⟨v⟩)
  map {x y} f := Discrete.natTrans fun w => FGModuleCat.ofHom
    (LinearMap.pi fun v : {v // Gr.Adj v w.as} =>
      (f.app ⟨v.1⟩).hom.hom ∘ₗ LinearMap.proj v)

/-- The endofunctor of a graph is additive. -/
instance graphFunctor_additive : (graphFunctor Gr).Additive where
  map_add {x y f g} := by
    ext w : 2
    rfl

/-- The endofunctor of a graph is linear. -/
instance graphFunctor_linear : (graphFunctor Gr).Linear ℂ where
  map_smul {x y} f r := by
    ext w : 2
    rfl

/-- The endofunctor of a graph among the linear endofunctors. -/
def graphEndo : LinearEndofunctor ℂ (Fam I) :=
  ⟨graphFunctor Gr, inferInstance, inferInstance⟩

variable (c : I → I → ℝ)

section Vectors

variable (V : I → Type) [∀ u, AddCommGroup (V u)] [∀ u, Module ℂ (V u)]

/-- The cup at a vertex `w`, on vectors: `a` goes to `c w v • a` on the walk `w ~ v ~ w`. -/
noncomputable def cupMap (w : I) :
    V w →ₗ[ℂ] ∀ v : {v // Gr.Adj v w}, ∀ u : {u // Gr.Adj u v.1}, V u.1 :=
  LinearMap.pi fun v : {v // Gr.Adj v w} => (c w v : ℂ) •
    LinearMap.single ℂ (fun u : {u // Gr.Adj u v.1} => V u.1) ⟨w, v.2.symm⟩

/-- The cap at a vertex `w`, on vectors: `t ↦ -∑_{v ~ w} c w v • t v w`. -/
noncomputable def capMap (w : I) :
    (∀ v : {v // Gr.Adj v w}, ∀ u : {u // Gr.Adj u v.1}, V u.1) →ₗ[ℂ] V w where
  toFun t := ∑ v : {v // Gr.Adj v w}, (-(c w v) : ℂ) • t v ⟨w, v.2.symm⟩
  map_add' t t' := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r t := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm r]

omit [Fintype I] [DecidableRel Gr.Adj] in
/-- The cup commutes with maps of the vertex spaces. -/
theorem cupMap_natural (W : I → Type) [∀ u, AddCommGroup (W u)] [∀ u, Module ℂ (W u)]
    (g : ∀ u, V u →ₗ[ℂ] W u) (w : I) (a : V w) :
    cupMap Gr c W w (g w a) = fun v u => g u.1 (cupMap Gr c V w a v u) := by
  funext v u
  simp only [cupMap, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.single_apply,
    Pi.smul_apply, map_smul]
  congr 1
  rcases eq_or_ne u ⟨w, v.2.symm⟩ with rfl | hu
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hu, map_zero]

omit [DecidableEq I] in
/-- The cap commutes with maps of the vertex spaces. -/
theorem capMap_natural (W : I → Type) [∀ u, AddCommGroup (W u)] [∀ u, Module ℂ (W u)]
    (g : ∀ u, V u →ₗ[ℂ] W u) (w : I)
    (t : ∀ v : {v // Gr.Adj v w}, ∀ u : {u // Gr.Adj u v.1}, V u.1) :
    capMap Gr c W w (fun v u => g u.1 (t v u)) = g w (capMap Gr c V w t) := by
  simp [capMap, map_sum]

variable {c}

/-- A cup and then a cap on the overlapping steps is the identity, first zigzag. -/
theorem capMap_cupMap (hc : ∀ w v, Gr.Adj v w → c w v * c v w = -1) (w : I)
    (a : ∀ v : {v // Gr.Adj v w}, V v.1) (v : {v // Gr.Adj v w}) :
    capMap Gr c V v.1 (cupMap Gr c (fun u => ∀ z : {z // Gr.Adj z u}, V z.1) w a v) = a v := by
  simp only [capMap, cupMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.single_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single ⟨w, v.2.symm⟩]
  · rw [Pi.single_eq_same, smul_smul, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      neg_mul, mul_comm, hc w v v.2]
    simp
  · intro u _ hu
    rw [Pi.single_eq_of_ne hu, Pi.zero_apply, smul_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A cup and then a cap on the overlapping steps is the identity, second zigzag. -/
theorem capMap_cupMap' (hc : ∀ w v, Gr.Adj v w → c w v * c v w = -1) (w : I)
    (a : ∀ v : {v // Gr.Adj v w}, V v.1) :
    capMap Gr c (fun u => ∀ z : {z // Gr.Adj z u}, V z.1) w
      (fun v => cupMap Gr c V v.1 (a v)) = a := by
  funext u
  simp only [capMap, cupMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.single_apply, Pi.smul_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single u]
  · rw [Pi.single_eq_same, smul_smul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, neg_mul,
      hc w u u.2]
    simp
  · intro v _ hv
    rw [Pi.single_eq_of_ne (fun h => hv (Subtype.ext (congrArg Subtype.val h).symm)), smul_zero,
      smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A cup followed by its cap is the loop value `-∑_{v ~ w} (c w v) ^ 2`. -/
theorem capMap_cupMap_loop {δ : ℝ} (hδ : ∀ w, -∑ v : {v // Gr.Adj v w}, c w v ^ 2 = δ) (w : I)
    (a : V w) : capMap Gr c V w (cupMap Gr c V w a) = (δ : ℂ) • a := by
  simp only [capMap, cupMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.single_apply, Pi.smul_apply, Pi.single_eq_same, smul_smul]
  rw [← Finset.sum_smul, ← hδ w]
  congr 1
  simp only [sq, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, neg_inj]
  exact ((map_sum Complex.ofRealHom _ _).trans
    (Finset.sum_congr rfl fun v _ => map_mul Complex.ofRealHom _ _)).symm

end Vectors

/-- The cup: `a` in `x_w` goes to `c w v • a` on the walk `w ~ v ~ w`. -/
noncomputable def cupNat : 𝟭 (Fam I) ⟶ graphFunctor Gr ⋙ graphFunctor Gr where
  app x := Discrete.natTrans fun w =>
    FGModuleCat.ofHom (cupMap Gr c (fun u => x.obj ⟨u⟩) w.as)
  naturality x y f := by
    ext ⟨w⟩ a
    exact cupMap_natural Gr c (fun u => x.obj ⟨u⟩) (fun u => y.obj ⟨u⟩)
      (fun u => (f.app ⟨u⟩).hom.hom) w a

/-- The cap: the summand of the walk `w ~ v ~ w` goes to `x_w` with the factor `-c w v`. -/
noncomputable def capNat : graphFunctor Gr ⋙ graphFunctor Gr ⟶ 𝟭 (Fam I) where
  app x := Discrete.natTrans fun w =>
    FGModuleCat.ofHom (capMap Gr c (fun u => x.obj ⟨u⟩) w.as)
  naturality x y f := by
    ext ⟨w⟩ t
    exact capMap_natural Gr c (fun u => x.obj ⟨u⟩) (fun u => y.obj ⟨u⟩)
      (fun u => (f.app ⟨u⟩).hom.hom) w t

/-- The cup in the category of linear endofunctors. -/
noncomputable def cup :
    𝟙_ (LinearEndofunctor ℂ (Fam I)) ⟶ graphEndo Gr ⊗ graphEndo Gr :=
  ObjectProperty.homMk (cupNat Gr c)

/-- The cap in the category of linear endofunctors. -/
noncomputable def cap :
    graphEndo Gr ⊗ graphEndo Gr ⟶ 𝟙_ (LinearEndofunctor ℂ (Fam I)) :=
  ObjectProperty.homMk (capNat Gr c)

variable {c}

/-- The endofunctor of a graph is paired with itself by the cup and the cap. -/
@[instance_reducible]
noncomputable def exactPairing (hc : ∀ w v, Gr.Adj v w → c w v * c v w = -1) :
    ExactPairing (graphEndo Gr) (graphEndo Gr) where
  coevaluation' := cup Gr c
  evaluation' := cap Gr c
  coevaluation_evaluation' := by
    ext x ⟨w⟩ a
    funext v
    exact capMap_cupMap Gr (fun u => x.obj ⟨u⟩) hc w a v
  evaluation_coevaluation' := by
    ext x ⟨w⟩ a
    exact capMap_cupMap' Gr (fun u => x.obj ⟨u⟩) hc w a

/-- **The loop value of the pairing.** -/
theorem cup_comp_cap {δ : ℝ} (hδ : ∀ w, -∑ v : {v // Gr.Adj v w}, c w v ^ 2 = δ) :
    cup Gr c ≫ cap Gr c = (δ : ℂ) • 𝟙 (𝟙_ (LinearEndofunctor ℂ (Fam I))) := by
  ext x ⟨w⟩ a
  exact capMap_cupMap_loop Gr (fun u => x.obj ⟨u⟩) hδ w a

end TensorCat.Ostrik.GraphModule
