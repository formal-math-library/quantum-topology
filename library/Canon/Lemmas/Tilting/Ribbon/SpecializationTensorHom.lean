/-
The identification of the specialised tensor lattice is linear over the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Ribbon.SpecializationAction
import Canon.Lemmas.Tilting.Ribbon.TensorTransportFiltration
import Canon.Lemmas.Tilting.Ribbon.GlobalFamily
import Canon.Lemmas.Tilting.TensorFiltration
import Canon.Lemmas.QuantumGroup.RestrictedHopf

/-!
# The specialised tensor lattice as a tensor product module

Let `V_A'(n) ⊗ V_A'(m)` be the lattice `Tilting.tensorModuleRationalForm C n m` of the tensor
product module `V(n) ⊗ V(m)` of the generic quantum group, a module over Lusztig's form `U_A'`,
`A' = ℚ[q, q⁻¹]`, and let `ζ` be a unit of a field `k` of characteristic zero.  A linear
isomorphism `j` from the specialisation `k ⊗_A' (V_A'(n) ⊗ V_A'(m))` to the tensor product of the
specialisations of `V_A'(n)` and `V_A'(m)` with `j (c ⊗ (x ⊗ y)) = (c ⊗ x) ⊗ (1 ⊗ y)` is linear
over the restricted quantum group at `ζ`, which acts on the target through its coproduct
(`Tilting.smul_linearEquiv_specialization_tensorModuleRationalForm`).

## Proof

Both sides are linear over `k` in the element of the restricted quantum group and in the vector,
so (`LinearMap.map_smul_of_span_eq_top`) it suffices to compare them for the image `1 ⊗ u` of an
element `u` of Lusztig's form over `ℤ[q, q⁻¹]` and a vector `1 ⊗ (x ⊗ y)`
(`QuantumGroup.RestrictedUq.span_range_ofLusztigForm`,
`Tilting.span_mk_one_tmul_eq_top`).  The coproduct of `u` is a finite sum `∑ u_p ⊗ u'_p` of
tensors of elements of that form (`QuantumGroup.Uq.exists_comul_eq_sum_lusztigForm`), the
coproduct of `1 ⊗ u` is the sum of the `(1 ⊗ u_p) ⊗ (1 ⊗ u'_p)`, and both sides are
`∑ (1 ⊗ u_p x) ⊗ (1 ⊗ u'_p y)`.
-/

universe u

open scoped TensorProduct

/-- A linear map between modules over an algebra commutes with the action of the algebra as soon
as it does so for a spanning set of the algebra acting on a spanning set of the source. -/
theorem LinearMap.map_smul_of_span_eq_top {k U M N : Type*} [CommSemiring k] [Semiring U]
    [Algebra k U] [AddCommMonoid M] [Module k M] [Module U M] [IsScalarTower k U M]
    [AddCommMonoid N] [Module k N] [Module U N] [IsScalarTower k U N] (f : M →ₗ[k] N)
    {S : Set U} {G : Set M} (hS : Submodule.span k S = ⊤) (hG : Submodule.span k G = ⊤)
    (h : ∀ u ∈ S, ∀ t ∈ G, f (u • t) = u • f t) (u : U) (t : M) : f (u • t) = u • f t := by
  have hu : u ∈ Submodule.span k S := hS ▸ Submodule.mem_top
  have ht : t ∈ Submodule.span k G := hG ▸ Submodule.mem_top
  induction hu using Submodule.span_induction generalizing t with
  | mem u hu =>
    induction ht using Submodule.span_induction with
    | mem t ht => exact h u hu t ht
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add x y _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | smul c x _ hx => rw [smul_comm u c x, map_smul, hx, map_smul, smul_comm]
  | zero => rw [zero_smul, map_zero, zero_smul]
  | add v w _ _ hv hw => rw [add_smul, map_add, hv t ht, hw t ht, add_smul]
  | smul c v _ hv => rw [smul_assoc, map_smul, hv t ht, smul_assoc]

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The coproduct of a member of Lusztig's form over `ℤ[q, q⁻¹]` is a finite sum of tensors of
two members of that form. -/
theorem Uq.exists_comul_eq_sum_lusztigForm (x : Uq.lusztigForm ℤ ℚ R) :
    ∃ s : Finset (Uq.lusztigForm ℤ ℚ R × Uq.lusztigForm ℤ ℚ R),
      Coalgebra.comul (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
        ∑ p ∈ s, (p.1 : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
          (p.2 : Uq (RatFunc ℚ) (genericParameter ℚ) R) := by
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  obtain ⟨w, hw⟩ := Uq.comul_mem_range_tensorVal_lusztigForm
    (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
    (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) x
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset w
  refine ⟨s, ?_⟩
  rw [← hw, map_sum]
  rfl

/-- The restricted quantum group is spanned over the base ring by the images `1 ⊗ u` of the
elements `u` of Lusztig's form over `ℤ[q, q⁻¹]`. -/
theorem RestrictedUq.span_range_ofLusztigForm (B : Type*) [CommRing B] (ζ : Bˣ) :
    Submodule.span B (Set.range (RestrictedUq.ofLusztigForm R B ζ)) = ⊤ := by
  let _ := specializationAlgebra B ζ
  have key : ∀ w : RestrictedUq R B ζ,
      w ∈ Submodule.span B (Set.range (RestrictedUq.ofLusztigForm R B ζ)) := by
    intro w
    refine TensorProduct.induction_on w (zero_mem _) (fun b u => ?_)
      (fun a b ha hb => add_mem ha hb)
    have e : (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u : RestrictedUq R B ζ) =
        b • RestrictedUq.ofLusztigForm R B ζ u := by
      change _ = b • ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] u)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ b (Submodule.subset_span ⟨u, rfl⟩)
  exact eq_top_iff.mpr fun w _ => key w

end QuantumGroup

namespace Hopf

/-- On a tensor product of two representations of a bialgebra, an element whose coproduct is
`∑ x_i ⊗ y_i` sends `v ⊗ w` to `∑ x_i v ⊗ y_i w`. -/
theorem tensorRep_apply_tmul_of_comul_eq_sum {R A V W : Type*} [CommSemiring R] [Semiring A]
    [Bialgebra R A] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) {a : A} {ι : Type*}
    (s : Finset ι) (x y : ι → A) (h : Coalgebra.comul (R := R) a = ∑ i ∈ s, x i ⊗ₜ[R] y i)
    (v : V) (w : W) :
    tensorRep ρ σ a (v ⊗ₜ[R] w) = ∑ i ∈ s, ρ (x i) v ⊗ₜ[R] σ (y i) w := by
  rw [tensorRep_apply, h, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
  rfl

end Hopf

namespace Tilting

open QuantumGroup IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I)

/-- The tensor of a vector of `V_A'(n)` and a vector of `V_A'(m)` lies in the lattice of the
tensor product module. -/
theorem mk_tmul_mem_tensorModuleRationalForm (n m : I → ℕ) (X : RationalWeyl C n)
    (Y : RationalWeyl C m) :
    TensorModule.mk (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)
        (X.1 ⊗ₜ[RatFunc ℚ] Y.1) ∈ tensorModuleRationalForm C n m :=
  Submodule.subset_span ⟨X.1, (mem_rationalForm_iff_mem_span_lusztigForm C n X.1).mpr X.2, Y.1,
    (mem_rationalForm_iff_mem_span_lusztigForm C m Y.1).mpr Y.2, rfl⟩

/-- An element of Lusztig's form over `ℤ[q, q⁻¹]` whose coproduct is `∑ a_p ⊗ b_p` acts on the
tensor `x ⊗ y` of the lattice of the tensor product module as `∑ a_p x ⊗ b_p y`. -/
theorem smul_mk_tmul_eq_sum (n m : I → ℕ)
    (x₀ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (s : Finset (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) ×
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)))
    (hs : Coalgebra.comul (R := RatFunc ℚ)
        (x₀ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) =
      ∑ p ∈ s, (p.1 : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        ⊗ₜ[RatFunc ℚ] (p.2 : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)))
    (X : RationalWeyl C n) (Y : RationalWeyl C m) :
    (⟨x₀.1, Uq.lusztigForm_le_of_algebra ℤ ℚ (RootDatum.rootLattice C) x₀.2⟩ :
        Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) •
      (⟨_, mk_tmul_mem_tensorModuleRationalForm C n m X Y⟩ : tensorModuleRationalForm C n m) =
      ∑ p ∈ s, (⟨_, mk_tmul_mem_tensorModuleRationalForm C n m
        ((⟨p.1.1, Uq.lusztigForm_le_of_algebra ℤ ℚ (RootDatum.rootLattice C) p.1.2⟩ :
          Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) • X)
        ((⟨p.2.1, Uq.lusztigForm_le_of_algebra ℤ ℚ (RootDatum.rootLattice C) p.2.2⟩ :
          Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) • Y)⟩ :
        tensorModuleRationalForm C n m) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change (x₀ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) •
    TensorModule.mk (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)
      (X.1 ⊗ₜ[RatFunc ℚ] Y.1) = _
  rw [TensorModule.smul_mk, Hopf.tensorRep_apply_tmul_of_comul_eq_sum _ _ s _ _ hs, map_sum]
  rfl

section Field

variable {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The specialisation of the lattice of the tensor product module is spanned by the elements
`1 ⊗ (x ⊗ y)`, `x` in `V_A'(n)` and `y` in `V_A'(m)`. -/
theorem span_mk_one_tmul_eq_top (n m : I → ℕ) :
    Submodule.span k (Set.range fun p : RationalWeyl C n × RationalWeyl C m =>
      Specialization.mk C k ζ (tensorModuleRationalForm C n m) 1
        ⟨_, mk_tmul_mem_tensorModuleRationalForm C n m p.1 p.2⟩) = ⊤ := by
  -- the vectors `1 ⊗ l`, by induction on the member `l` of the lattice
  have lat : ∀ (l : TensorModule (RatFunc ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m))
      (hl : l ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        (Set.image2 (fun x y => TensorModule.mk (RatFunc ℚ)
          (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m) (x ⊗ₜ[RatFunc ℚ] y))
          (rationalForm C n) (rationalForm C m))),
      Specialization.mk C k ζ (tensorModuleRationalForm C n m) 1
          (⟨l, hl⟩ : tensorModuleRationalForm C n m) ∈
        Submodule.span k (Set.range fun p : RationalWeyl C n × RationalWeyl C m =>
          Specialization.mk C k ζ (tensorModuleRationalForm C n m) 1
            ⟨_, mk_tmul_mem_tensorModuleRationalForm C n m p.1 p.2⟩) := by
    intro l hl
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hl
      exact Submodule.subset_span
        ⟨((⟨x, (mem_rationalForm_iff_mem_span_lusztigForm C n x).mp hx⟩ : RationalWeyl C n),
          (⟨y, (mem_rationalForm_iff_mem_span_lusztigForm C m y).mp hy⟩ : RationalWeyl C m)),
          rfl⟩
    | zero =>
      have h0 : Specialization.mk C k ζ (tensorModuleRationalForm C n m) 1
          (⟨0, zero_mem _⟩ : tensorModuleRationalForm C n m) = 0 :=
        Specialization.mk_zero C k ζ _ 1
      rw [h0]
      exact zero_mem _
    | add l₁ l₂ hl₁ hl₂ ih₁ ih₂ =>
      have h0 : Specialization.mk C k ζ (tensorModuleRationalForm C n m) 1
          (⟨l₁ + l₂, add_mem hl₁ hl₂⟩ : tensorModuleRationalForm C n m) =
          Specialization.mk C k ζ _ 1 (⟨l₁, hl₁⟩ : tensorModuleRationalForm C n m) +
            Specialization.mk C k ζ _ 1 (⟨l₂, hl₂⟩ : tensorModuleRationalForm C n m) :=
        Specialization.mk_add C k ζ (tensorModuleRationalForm C n m) 1 ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
      rw [h0]
      exact add_mem ih₁ ih₂
    | smul a l hl ih =>
      have h0 : (⟨a • l, Submodule.smul_mem _ a hl⟩ : tensorModuleRationalForm C n m) =
          algebraMap (laurentSubalgebra ℚ ℚ) (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) a •
            (⟨l, hl⟩ : tensorModuleRationalForm C n m) :=
        Subtype.ext (algebraMap_laurentSubalgebra_smul C a l).symm
      rw [h0, Specialization.mk_algebraMap_smul, ← Specialization.smul_mk]
      exact Submodule.smul_mem _ _ ih
  have all : ∀ t : Specialization C k ζ (tensorModuleRationalForm C n m),
      t ∈ Submodule.span k (Set.range fun p : RationalWeyl C n × RationalWeyl C m =>
        Specialization.mk C k ζ (tensorModuleRationalForm C n m) 1
          ⟨_, mk_tmul_mem_tensorModuleRationalForm C n m p.1 p.2⟩) := by
    intro t
    induction t using Specialization.induction_on C k ζ with
    | zero => exact zero_mem _
    | mk c l =>
      have h := Specialization.smul_mk C k ζ (tensorModuleRationalForm C n m) c 1 l
      rw [mul_one] at h
      rw [← h]
      exact Submodule.smul_mem _ c (lat l.1 l.2)
    | add s t hs ht => exact add_mem hs ht
  exact eq_top_iff.mpr fun t _ => all t

/-- The step of the linearity on the generators: the image `1 ⊗ x₀` in the restricted quantum
group of an element of Lusztig's form over `ℤ[q, q⁻¹]` and the vector `1 ⊗ (x ⊗ y)`. -/
theorem ofLusztigForm_smul_linearEquiv_specialization_tmul (n m : I → ℕ)
    (j : Specialization C k ζ (tensorModuleRationalForm C n m) ≃ₗ[k]
      Specialization C k ζ (RationalWeyl C n) ⊗[k] Specialization C k ζ (RationalWeyl C m))
    (hj : ∀ (c : k) (t : tensorModuleRationalForm C n m) (x : RationalWeyl C n)
      (y : RationalWeyl C m),
      (t : TensorModule (RatFunc ℚ)
          (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)) =
        TensorModule.mk (RatFunc ℚ)
          (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)
          (x.1 ⊗ₜ[RatFunc ℚ] y.1) →
      j (Specialization.mk C k ζ _ c t) =
        Specialization.mk C k ζ _ c x ⊗ₜ[k] Specialization.mk C k ζ _ 1 y)
    (x₀ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (X : RationalWeyl C n) (Y : RationalWeyl C m) :
    TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (Specialization C k ζ (RationalWeyl C n)) (Specialization C k ζ (RationalWeyl C m))
        (j (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ x₀ •
          Specialization.mk C k ζ (tensorModuleRationalForm C n m) 1
            ⟨_, mk_tmul_mem_tensorModuleRationalForm C n m X Y⟩)) =
      RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ x₀ •
        TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ)
          (Specialization C k ζ (RationalWeyl C n)) (Specialization C k ζ (RationalWeyl C m))
          (j (Specialization.mk C k ζ (tensorModuleRationalForm C n m) 1
            ⟨_, mk_tmul_mem_tensorModuleRationalForm C n m X Y⟩)) := by
  let _ := specializationAlgebra k ζ
  obtain ⟨s, hs⟩ := Uq.exists_comul_eq_sum_lusztigForm (RootDatum.rootLattice C) x₀
  rw [Specialization.ofLusztigForm_smul_mk, smul_mk_tmul_eq_sum C n m x₀ s hs X Y,
    Specialization.mk_sum, map_sum, map_sum]
  have hΔ : Coalgebra.comul (R := k)
      (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ x₀) =
      ∑ p ∈ s, RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ p.1 ⊗ₜ[k]
        RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ p.2 :=
    RestrictedUq.comul_tmul (RootDatum.rootLattice C) k ζ s Prod.fst Prod.snd 1 x₀ hs
  rw [hj 1 _ X Y rfl, TensorModule.smul_mk,
    Hopf.tensorRep_apply_tmul_of_comul_eq_sum _ _ s _ _ hΔ, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hj 1 _ _ _ rfl]
  have h1 := Specialization.ofLusztigForm_smul_mk C p.1 (1 : k) X (ζ := ζ)
  have h2 := Specialization.ofLusztigForm_smul_mk C p.2 (1 : k) Y (ζ := ζ)
  rw [← h1, ← h2]
  rfl

/-- **The identification of the specialised lattice of a tensor product with the tensor product
of the specialised lattices is linear over the restricted quantum group**: a linear isomorphism
`j` with `j (c ⊗ (x ⊗ y)) = (c ⊗ x) ⊗ (1 ⊗ y)` intertwines the action on the specialisation of
the lattice `V_A'(n) ⊗ V_A'(m)` with the action on the tensor product module. -/
theorem smul_linearEquiv_specialization_tensorModuleRationalForm (n m : I → ℕ)
    (j : Specialization C k ζ (tensorModuleRationalForm C n m) ≃ₗ[k]
      Specialization C k ζ (RationalWeyl C n) ⊗[k] Specialization C k ζ (RationalWeyl C m))
    (hj : ∀ (c : k) (t : tensorModuleRationalForm C n m) (x : RationalWeyl C n)
      (y : RationalWeyl C m),
      (t : TensorModule (RatFunc ℚ)
          (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)) =
        TensorModule.mk (RatFunc ℚ)
          (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)
          (x.1 ⊗ₜ[RatFunc ℚ] y.1) →
      j (Specialization.mk C k ζ _ c t) =
        Specialization.mk C k ζ _ c x ⊗ₜ[k] Specialization.mk C k ζ _ 1 y)
    (u : RestrictedUq (RootDatum.rootLattice C) k ζ)
    (t : Specialization C k ζ (tensorModuleRationalForm C n m)) :
    TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (Specialization C k ζ (RationalWeyl C n)) (Specialization C k ζ (RationalWeyl C m))
        (j (u • t)) =
      u • TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (Specialization C k ζ (RationalWeyl C n)) (Specialization C k ζ (RationalWeyl C m))
        (j t) := by
  refine LinearMap.map_smul_of_span_eq_top
    ((TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (Specialization C k ζ (RationalWeyl C n))
      (Specialization C k ζ (RationalWeyl C m))).toLinearMap ∘ₗ j.toLinearMap)
    (RestrictedUq.span_range_ofLusztigForm (RootDatum.rootLattice C) k ζ)
    (span_mk_one_tmul_eq_top C ζ n m) ?_ u t
  rintro _ ⟨x₀, rfl⟩ _ ⟨p, rfl⟩
  exact ofLusztigForm_smul_linearEquiv_specialization_tmul C ζ n m j hj x₀ p.1 p.2

end Field

end Tilting
