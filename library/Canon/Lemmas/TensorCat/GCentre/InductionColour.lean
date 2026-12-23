import Canon.Lemmas.Semisimple.SplitProj
import Canon.Lemmas.TensorCat.GCentre.InductionAdjoint
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The Kirby colour of a component of the `G`-centre in induced objects

Let `y` represent the simple objects of degree `g` of a pivotal graded category. Their inductions
lie in degree `g`, and as induction is adjoint to the forgetful functor, a simple object `A` of the
centre occurs in the induction of `y j` as often as `y j` occurs in the object below `A`. So the
inductions, weighted by the dimensions of the `y j`, contain `A` with the weight of its dimension.

* `Grading.GCentre.component_induced`: the induction keeps the degree.
* `Grading.GCentre.sum_scalarDim_mul_finrank_induced`: the weight of a simple object.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CenterInduction
open CategoryTheory.PivotalCategoryB (scalarDim scalarTrace)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}
  {n : ℕ} {S : Fin n → C} (h : γ.IsRepresentativeSimples k 1 S)
  [∀ V : C, HasBiproduct (summand S (duals S) V)]

/-- The induction of an object of degree `g` has degree `g`. -/
theorem component_induced {g : G} {V : C} (hV : γ.component g V) :
    γ.component g (induced h V).1 := by
  refine γ.of_forall_hom_eq_zero fun a Z ha hZ (f : indObj S (duals S) V ⟶ Z) => ?_
  refine biproduct.hom_ext' _ _ fun i => ?_
  refine Eq.trans ?_ comp_zero.symm
  have hmem := γ.tensor_mem (γ.rightDual_mem (h.mem i) : γ.component 1 ((S i)ᘁ : C))
    (γ.tensor_mem hV (h.mem i))
  rw [one_mul, mul_one] at hmem
  exact γ.eq_zero_of_ne (Ne.symm ha) hmem hZ _

/-- **The Kirby colour in induced objects**: over the simple objects `y j` of degree `g`, the
multiplicities of a simple object `R l` of the centre in their inductions, weighted by the
dimensions of the `y j`, add up to the dimension of the object below `R l`. -/
theorem sum_scalarDim_mul_finrank_induced
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {g : G} {m : ℕ} {y : Fin m → C}
    (hy : γ.IsRepresentativeSimples k g y) {A : Type*} [Fintype A] {R : A → γ.GCentre}
    (oR : HomOrthogonal R) (hsR : ∀ l (f : R l ⟶ R l), ∃ c : k, f = c • 𝟙 (R l))
    (hR0 : ∀ l, 𝟙 (R l) ≠ 0) (hdec : ∀ j, Nonempty (Decomposition R (induced h (y j)))) (l : A)
    (hl : γ.component g (R l).1) :
    ∑ j, scalarDim k (y j) * (Module.finrank k (R l ⟶ induced h (y j)) : k) =
      scalarDim k (R l).1 := by
  have hsy : ∀ i (f : y i ⟶ y i), ∃ c : k, f = c • 𝟙 (y i) := fun i f => by
    obtain ⟨c, hc⟩ := (hy.end_scalar i).2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have hy0 : ∀ i, 𝟙 (y i) ≠ 0 := fun i he => one_ne_zero (α := k) ((hy.end_scalar i).1 (by
    rw [map_one, map_zero]; exact he))
  obtain ⟨D⟩ := hy.nonempty_decomposition hl
  refine Eq.trans ?_ (D.cyclic_id_eq_sum_finrank_smul hy.homOrthogonal hsy hy0
    (fun _ f => scalarTrace k f) (fun X => PivotalCategoryB.scalarTrace_zero k X)
    (fun X a b => PivotalCategoryB.scalarTrace_add k hunit a b)
    (fun X X' a b => PivotalCategoryB.scalarTrace_comp_comm k a b)).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨E⟩ := hdec j
  rw [nsmul_eq_mul, ← PivotalCategoryB.scalarDim_eq_scalarTrace_id, mul_comm]
  exact congrArg (fun a : ℕ => (a : k) * scalarDim k (y j))
    ((E.finrank_hom_comm oR hsR hR0 l).symm.trans (finrank_induced_hom h (y j) (R l)))

end TensorCat.Grading.GCentre
