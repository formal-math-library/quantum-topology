/-
The dumbbells of a tetrahedron and the bases of its fusion space have the same contraction.
-/
import Canon.Lemmas.SharedLemmasB.SimpleExpansion
import Canon.Lemmas.CraneYetter.BasisIndependence

/-!
# The dumbbells of a tetrahedron

In the state sum of Crane, Kauffman and Yetter a tetrahedron carries a label and two basis vectors,
which make two dumbbells, morphisms in opposite directions between the objects on its faces; in the
sum of Crane, Yetter and Kauffman over the states it carries a vector of a basis of the space of
these morphisms and its dual vector.  The sum of a bilinear form over the dumbbells, each weighted
by the inverse dimension of its label, is the sum over the basis and its dual vectors.

* `SharedLemmasB.dumbbell`, `SharedLemmasB.dumbbellBack`: the two morphisms.
* `SharedLemmasB.sum_dumbbell_eq`: the two sums of a bilinear form.
-/

open CategoryTheory MonoidalCategory TensorCat CraneYetter CraneYetter.fifteenJ

universe w v u

namespace SharedLemmasB

/-- A family of vectors of `V` and of `W` that expands every vector of `V` through the pairing `p`
has the contraction of a basis of `V` and its dual family. -/
theorem sum_expansion_eq {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
    (p β : V →ₗ[R] W →ₗ[R] R) (hp : ∀ w, (∀ v, p v w = 0) → w = 0) (c : Module.Basis ι R V)
    (d : ι → W) (hd : ∀ i j, p (c j) (d i) = if j = i then 1 else 0) (v : ν → V) (w : ν → W)
    (h : ∀ x, ∑ n, p x (w n) • v n = x) : ∑ n, β (v n) (w n) = ∑ i, β (c i) (d i) := by
  have hw : ∀ n, w n = ∑ i, p (c i) (w n) • d i := fun n => by
    refine sub_eq_zero.1 (hp _ fun x => ?_)
    have hflip : p.flip (w n - ∑ i, p (c i) (w n) • d i) = 0 := c.ext fun j => by
      simp [map_sum, hd]
    exact LinearMap.congr_fun hflip x
  calc ∑ n, β (v n) (w n) = ∑ n, ∑ i, p (c i) (w n) • β (v n) (d i) :=
        Finset.sum_congr rfl fun n _ => by
          conv_lhs => rw [hw n]
          simp only [map_sum, map_smul]
    _ = ∑ i, ∑ n, p (c i) (w n) • β (v n) (d i) := Finset.sum_comm
    _ = ∑ i, β (c i) (d i) := Finset.sum_congr rfl fun i _ => by
        conv_rhs => rw [← h (c i)]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

section Dumbbell

variable {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c)) {a₀ a₁ a₂ a₃ : I}

/-- The dumbbell of a label and two basis vectors: the second vector followed by the splitting of
the first, between two braidings. -/
noncomputable def dumbbell (n : Σ j, ι a₀ a₂ j × ι a₁ a₃ j) : S a₃ ⊗ S a₁ ⟶ S a₂ ⊗ S a₀ :=
  (β_ (S a₃) (S a₁)).hom ≫ B _ _ _ n.2.2 ≫ splitting k (B _ _ _) n.2.1 ≫
    (β_ (S a₀) (S a₂)).hom

/-- The dumbbell in the other direction: the first vector followed by the splitting of the second,
between the inverses of the two braidings. -/
noncomputable def dumbbellBack (n : Σ j, ι a₀ a₂ j × ι a₁ a₃ j) : S a₂ ⊗ S a₀ ⟶ S a₃ ⊗ S a₁ :=
  (β_ (S a₀) (S a₂)).inv ≫ B _ _ _ n.2.1 ≫ splitting k (B _ _ _) n.2.2 ≫
    (β_ (S a₃) (S a₁)).inv

end Dumbbell

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ) {S : SimpleClass C → C}
  (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
  (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1) [Fintype (SimpleClass C)]
  {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*} [∀ a b c, Fintype (ι a b c)]
  (B : ∀ a b c, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c)) {a₀ a₁ a₂ a₃ : SimpleClass C}

include hθ hS hend

/-- A morphism between the objects on the faces of a tetrahedron is the combination of the dumbbells
by its traces against those in the other direction, divided by the dimensions of the labels. -/
theorem sum_trace_smul_dumbbell (f : S a₃ ⊗ S a₁ ⟶ S a₂ ⊗ S a₀) :
    ∑ n, endScalar k (ribbonTrace θ (f ≫ ((ribbonScalarDim k θ (S n.1))⁻¹ •
        dumbbellBack S B n))) • dumbbell S B n = f := by
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have h := sum_trace_smul_comp_splitting hS hend hθ (fun a => B a₁ a₃ a) (fun a => B a₀ a₂ a)
    ((β_ (S a₃) (S a₁)).inv ≫ f ≫ (β_ (S a₀) (S a₂)).inv)
  have h' := congrArg (fun g => (β_ (S a₃) (S a₁)).hom ≫ g ≫ (β_ (S a₀) (S a₂)).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc] at h'
  refine Eq.trans ?_ h'
  rw [Fintype.sum_sigma, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type_right, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Linear.smul_comp, Linear.comp_smul, ribbonTrace_comm θ (β_ (S a₃) (S a₁)).inv]
  simp only [dumbbell, dumbbellBack, Category.assoc, Linear.comp_smul, Linear.smul_comp]

/-- The sum of a bilinear form over the dumbbells of a tetrahedron, weighted by the inverse
dimensions of the labels, is its sum over a basis of the fusion space and the dual vectors. -/
theorem sum_dumbbell_eq {κ : Type*} [Fintype κ]
    (b : Module.Basis κ k (S a₃ ⊗ S a₁ ⟶ S a₂ ⊗ S a₀))
    (β : (S a₃ ⊗ S a₁ ⟶ S a₂ ⊗ S a₀) →ₗ[k] (S a₂ ⊗ S a₀ ⟶ S a₃ ⊗ S a₁) →ₗ[k] k) :
    ∑ n, (ribbonScalarDim k θ (S n.1))⁻¹ * β (dumbbell S B n) (dumbbellBack S B n) =
      ∑ i, β (b i) (IsInvariantValue.dualVector k θ b i) := by
  classical
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have hall := fun (X : C) [Simple X] => finrank_end_eq_one_of_simple hS hend X
  rw [← sum_expansion_eq (tracePairing hF.unit_end θ _ _) β
    (eq_zero_of_forall_trace_comp_eq_zero_of_isPremodular hθ hall) b _
    (fun i j => IsInvariantValue.trace_comp_dualVector_of_isPremodular hθ hall b i j)
    (dumbbell S B) (fun n => (ribbonScalarDim k θ (S n.1))⁻¹ • dumbbellBack S B n)
    (sum_trace_smul_dumbbell hθ hS hend B)]
  simp only [map_smul, smul_eq_mul]

end SharedLemmasB
