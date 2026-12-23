import Canon.Lemmas.Jacobi.TensorColours.Symmetrization
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.LieSuper.SymmetricAlgebra

/-!
# The two symmetrization maps

The symmetrization map of Jacobi diagrams, `Jacobi.symmetrization`, and that of a Lie algebra,
`LieSuper.symmetrization`, correspond to each other. Let `eₐ` be elements of a Lie algebra `g` whose
brackets are given by a structure tensor, such as an orthonormal basis for an invariant form. The
tensor is put on the trivalent vertices of a diagram and the `eₐ` on its legs. This sends the
diagrams with free legs to `S(g)` and those with legs on an interval to `U(g)`, and it carries the
first symmetrization map to the second.

## Main definitions and results

* `SharedLemmasB.LieWeights.symmetricWeight`: diagrams with free legs as elements of `S(g)`.
* `SharedLemmasB.LieWeights.envelopingWeight`: diagrams on an interval as elements of `U(g)`.
* `SharedLemmasB.LieWeights.envelopingWeight_symmetrization`: the comparison.
-/

noncomputable section

namespace SharedLemmasB.LieWeights

open Jacobi LieSuper Finset

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ι → ι → k}

section Site

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- Two vectors at which every linear functional agrees are equal. -/
theorem eq_of_dual {x y : M} (h : ∀ ψ : M →ₗ[k] k, ψ x = ψ y) : x = y :=
  Module.eval_apply_injective k (LinearMap.ext h)

/-- The value of a diagram with one site: the sum over the colourings of its legs of the state sums
of the graph times the values of `φ` at the lists of colours. -/
def value (f : ι → ι → ι → k) (φ : List ι → M) (D : TangleDiagram Unit) : M :=
  ∑ c : D.L → ι, D.graph.stateSum f c • φ ((D.legs ()).map c)

/-- A linear functional of the value is a state sum. -/
theorem dual_value (φ : List ι → M) (ψ : M →ₗ[k] k) (D : TangleDiagram Unit) :
    ψ (value f φ D) = D.tensorSum f fun _ l => ψ (φ l) := by
  simp [value, TangleDiagram.tensorSum]

/-- The weight system with values in a module, on the diagrams with one site. -/
def weight {κ : SiteKind} (hκ : κ ≠ SiteKind.circledAsterisk) (hf : IsStructureTensor f)
    (φ : List ι → M) (hiso : ∀ l l', κ.SameLegs l l' → φ l = φ l')
    (hstu : κ = SiteKind.interval ∨ κ = SiteKind.circle → ∀ (m₁ m₂ : List ι) (a b : ι),
      ∑ e, f e b a • φ (m₁ ++ e :: m₂) = φ (m₁ ++ a :: b :: m₂) - φ (m₁ ++ b :: a :: m₂)) :
    TangleSpace k (fun _ : Unit => κ) →ₗ[k] M :=
  TangleSpace.lift (value f φ)
    (fun D E h => eq_of_dual (k := k) fun ψ => by
      rw [dual_value, dual_value]
      exact TangleDiagram.tensorSum_iso f _ (fun _ l l' hl => congrArg ψ (hiso l l' hl)) h)
    (fun D v i j hij => eq_of_dual (k := k) fun ψ => by
      rw [map_neg, dual_value, dual_value]
      exact TangleDiagram.tensorSum_swapSlots hf _ D v hij)
    (fun D v w hD hvw => eq_of_dual (k := k) fun ψ => by
      rw [map_add, dual_value, dual_value, dual_value]
      exact TangleDiagram.tensorSum_ihx hf _ D hD hvw)
    (fun D s l₁ l₂ p q hpq hs hl => eq_of_dual (k := k) fun ψ => by
      rw [map_sub, dual_value, dual_value, dual_value]
      refine TangleDiagram.tensorSum_fuse f _ D hpq hl fun m₁ m₂ a b => ?_
      rw [← map_sub, ← hstu hs, map_sum]
      simp only [map_smul, smul_eq_mul])
    (fun _ _ _ hs _ => absurd hs hκ)

/-- The weight system on the class of a diagram. -/
theorem weight_of {κ : SiteKind} (hκ : κ ≠ SiteKind.circledAsterisk) (hf : IsStructureTensor f)
    (φ : List ι → M) (hiso) (hstu) (D : TangleDiagram Unit) :
    weight hκ hf φ hiso hstu (TangleSpace.of k (fun _ => κ) D) = value f φ D :=
  TangleSpace.lift_of _ _ _ _ _ _ D

end Site

section Lie

variable [CharZero k] {L : Type*} [AddCommGroup L] [Module k L] {g : LieSuperalgebraB k L}
  {e : ι → L}

omit [Fintype ι] [DecidableEq ι] in
/-- The symmetrization map of a Lie algebra on a product of elements: the average of the products in
all orders. -/
theorem symmetrization_prod_map (he : ∀ a, e a ∈ g.part 0) (l : List ι) :
    LieSuper.symmetrization g (l.map fun a => SuperSymmetricAlgebra.ι g (e a)).prod =
      (l.length.factorial : k)⁻¹ •
        (l.permutations.map fun p => (p.map fun a => UniversalEnveloping.ι g (e a)).prod).sum := by
  have h := symmetrization_prod_eq_sum_perm (g := g) l.length (fun i => e (l.get i)) fun i => he _
  have hS : (l.map fun a => SuperSymmetricAlgebra.ι g (e a)) =
      List.ofFn fun i => SuperSymmetricAlgebra.ι g (e (l.get i)) := by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [hS, h]
  congr 1
  conv_rhs => rw [← List.map_get_finRange l]
  rw [← List.map_permutations, List.map_map, List.sum_map_permutations_eq_sum_equiv
    (List.nodup_finRange _) List.mem_finRange List.length_finRange]
  refine sum_congr rfl fun σ _ => ?_
  rw [Function.comp_apply, List.map_ofFn, List.map_ofFn]
  rfl

variable (g) in
/-- Diagrams with free legs as elements of `S(g)`: the elements `eₐ` are put on the legs. -/
def symmetricWeight (he : ∀ a, e a ∈ g.part 0) (hf : IsStructureTensor f) :
    TangleSpace k (fun _ : Unit => SiteKind.asterisk) →ₗ[k] SuperSymmetricAlgebra g :=
  weight (by decide) hf (fun l => (l.map fun a => SuperSymmetricAlgebra.ι g (e a)).prod)
    (fun l l' h => (List.Perm.map _ h).prod_eq' <| List.pairwise_map.2 <|
      List.pairwise_of_forall fun a b => SuperSymmetricAlgebra.ι_mul_ι_of_even (he a) (he b))
    (fun h => by simp at h)

/-- The class of a diagram with free legs as an element of `S(g)`. -/
theorem symmetricWeight_of (he : ∀ a, e a ∈ g.part 0) (hf : IsStructureTensor f)
    (D : TangleDiagram Unit) :
    symmetricWeight g he hf (TangleSpace.of k (fun _ => SiteKind.asterisk) D) =
      ∑ c : D.L → ι, D.graph.stateSum f c •
        (((D.legs ()).map c).map fun a => SuperSymmetricAlgebra.ι g (e a)).prod :=
  weight_of _ _ _ _ _ D

variable (g) in
/-- Diagrams with legs on an interval as elements of `U(g)`: the elements `eₐ`, whose brackets are
given by the tensor, are put on the legs. -/
def envelopingWeight (he : ∀ a, e a ∈ g.part 0) (hf : IsStructureTensor f)
    (hb : ∀ a b, g.bracket (e a) (e b) = ∑ c, f c b a • e c) :
    TangleSpace k (fun _ : Unit => SiteKind.interval) →ₗ[k] UniversalEnveloping g :=
  weight (by decide) hf (fun l => (l.map fun a => UniversalEnveloping.ι g (e a)).prod)
    (fun l l' (h : l = l') => h ▸ rfl)
    (fun _ m₁ m₂ a b => by
      have h := UniversalEnveloping.ι_mul_ι (he a) (he b)
      rw [hb, map_sum, ZMod.val_zero, mul_zero, pow_zero, one_smul, ← sub_eq_iff_eq_add'] at h
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ← mul_assoc]
      simp only [mul_assoc _ (UniversalEnveloping.ι g (e _)) (UniversalEnveloping.ι g (e _)),
        ← sub_mul, ← mul_sub, h, mul_sum, sum_mul, map_smul, mul_smul_comm, smul_mul_assoc])

omit [CharZero k] in
/-- The class of a diagram on an interval as an element of `U(g)`. -/
theorem envelopingWeight_of (he : ∀ a, e a ∈ g.part 0) (hf : IsStructureTensor f)
    (hb : ∀ a b, g.bracket (e a) (e b) = ∑ c, f c b a • e c) (D : TangleDiagram Unit) :
    envelopingWeight g he hf hb (TangleSpace.of k (fun _ => SiteKind.interval) D) =
      ∑ c : D.L → ι, D.graph.stateSum f c •
        (((D.legs ()).map c).map fun a => UniversalEnveloping.ι g (e a)).prod :=
  weight_of _ _ _ _ _ D

/-- The weight system of a Lie algebra carries the symmetrization map of Jacobi diagrams to the
symmetrization map of the Lie algebra. -/
theorem envelopingWeight_symmetrization (he : ∀ a, e a ∈ g.part 0) (hf : IsStructureTensor f)
    (hb : ∀ a b, g.bracket (e a) (e b) = ∑ c, f c b a • e c)
    (z : TangleSpace k (fun _ : Unit => SiteKind.asterisk)) :
    envelopingWeight g he hf hb (Jacobi.symmetrization k [()] _ _ (List.nodup_singleton ())
        (fun _ _ => ⟨rfl, rfl⟩) (fun _ ht => absurd (List.mem_singleton.2 rfl) ht) z) =
      LieSuper.symmetrization g (symmetricWeight g he hf z) := by
  refine LinearMap.congr_fun (f := (envelopingWeight g he hf hb).comp
    (Jacobi.symmetrization k [()] _ _ (List.nodup_singleton ()) (fun _ _ => ⟨rfl, rfl⟩)
      fun _ ht => absurd (List.mem_singleton.2 rfl) ht))
    (g := (LieSuper.symmetrization g).comp (symmetricWeight g he hf))
    (TangleSpace.hom_ext fun D => ?_) z
  refine eq_of_dual (k := k) fun ψ => ?_
  have hU (E : TangleDiagram Unit) := dual_value (f := f)
    (fun l => (l.map fun a => UniversalEnveloping.ι g (e a)).prod) ψ E
  have hS := dual_value (f := f)
    (fun l => (l.map fun a => SuperSymmetricAlgebra.ι g (e a)).prod)
    (ψ ∘ₗ LieSuper.symmetrization g) D
  simp only [value] at hU hS
  simp only [LinearMap.comp_apply] at hS ⊢
  rw [symmetrization_of, map_smul, map_smul, map_list_sum, map_list_sum, List.map_map, List.map_map,
    symmetricWeight_of, hS]
  simp only [Function.comp_def, envelopingWeight_of, hU]
  rw [TangleDiagram.sum_map_tensorSum_reorderings f _ (List.nodup_singleton ())]
  simp only [symmetrization_prod_map he, TangleDiagram.tensorSum]
  rw [smul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [univ_unique, prod_singleton, List.mem_singleton, if_true, List.map_singleton,
    List.prod_singleton, smul_eq_mul, map_smul, map_list_sum, List.length_map]
  rw [List.map_map]
  exact mul_left_comm _ _ _

end Lie

end SharedLemmasB.LieWeights
