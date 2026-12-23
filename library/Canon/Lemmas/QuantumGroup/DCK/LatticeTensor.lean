/-
The De Concini–Kac algebra of a lattice as a tensor product over the Laurent polynomials.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeDecomposition
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The De Concini–Kac algebra of a lattice is a tensor product

The De Concini–Kac form of a quantum group with the torus of a lattice is an algebra over the
Laurent polynomials `k[q, q⁻¹]`.  Its quotient by `q - ζ` is its tensor product with `k`, on which
`q` acts as `ζ`.

## Main results

* `QuantumGroup.Uq.latticeSpecialization.exists_algEquiv_tensorProduct`
-/

open scoped TensorProduct

noncomputable section

namespace QuantumGroup.Uq.latticeSpecialization

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (k : Type*) [Field k]
  (R : LatticeDatum C Λ) (ζ : kˣ)

/-- A Laurent polynomial acts on the De Concini–Kac algebra by its value at `ζ`. -/
private theorem mk_algebraMap (f : laurentSubalgebra k k →ₐ[k] k)
    (hf : ∀ v : laurentSubalgebra k k, (v : RatFunc k) = RatFunc.X → f v = ζ)
    (c : laurentSubalgebra k k) :
    mk k R ζ (algebraMap (laurentSubalgebra k k) (deConciniKacForm k k R) c) =
      algebraMap k _ (f c) := by
  let v : laurentSubalgebra k k := ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let w : laurentSubalgebra k k :=
    ⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hvw : v * w = 1 := Subtype.ext (Units.mul_inv (genericParameter k))
  let φ : laurentSubalgebra k k →ₐ[k] latticeSpecialization k R ζ :=
    (mk k R ζ).comp (IsScalarTower.toAlgHom k (laurentSubalgebra k k) (deConciniKacForm k k R))
  let ψ : laurentSubalgebra k k →ₐ[k] latticeSpecialization k R ζ := (Algebra.ofId k _).comp f
  have hv : φ v = ψ v := mk_parameter.trans (congrArg (algebraMap k _) (hf v rfl).symm)
  have h : φ = ψ := AlgHom.adjoin_ext fun x hx => by
    rcases hx with rfl | rfl
    · exact hv
    · exact left_inv_eq_right_inv (a := φ v) (b := φ w) (c := ψ w)
        (by rw [← map_mul, mul_comm, hvw, map_one]) (by rw [hv, ← map_mul, hvw, map_one])
  exact DFunLike.congr_fun h c

/-- **The De Concini–Kac algebra at `ζ` is the De Concini–Kac form with `ζ` in place of `q`**: the
tensor product of the form with `k` over the Laurent polynomials, which act on `k` by a map of
algebras with value `ζ` at `q`. -/
theorem exists_algEquiv_tensorProduct [Algebra (laurentSubalgebra k k) k]
    [IsScalarTower k (laurentSubalgebra k k) k] (hζ : ∀ v : laurentSubalgebra k k,
      (v : RatFunc k) = RatFunc.X → algebraMap (laurentSubalgebra k k) k v = ζ) :
    ∃ e : latticeSpecialization k R ζ ≃ₐ[k] k ⊗[laurentSubalgebra k k] deConciniKacForm k k R,
      ∀ x, e (mk k R ζ x) = 1 ⊗ₜ ⟨x, x.2⟩ := by
  let L := laurentSubalgebra k k
  let A := deConciniKacForm k k R
  let := Algebra.compHom (latticeSpecialization k R ζ) (algebraMap L k)
  have : IsScalarTower L k (latticeSpecialization k R ζ) := .of_algebraMap_eq fun _ => rfl
  let φ : A →ₐ[L] latticeSpecialization k R ζ :=
    { (mk k R ζ).toRingHom with commutes' := mk_algebraMap k R ζ (IsScalarTower.toAlgHom k L k) hζ }
  let h : k ⊗[L] A →ₐ[k] latticeSpecialization k R ζ :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) φ fun c x => Algebra.commutes c _
  have hh (x : A) : h (1 ⊗ₜ x) = φ x :=
    (Algebra.TensorProduct.lift_tmul _ _ _ 1 x).trans (by rw [map_one, one_mul])
  let f : deConciniKacFormBase k R →ₐ[k] k ⊗[L] A :=
    (Algebra.TensorProduct.includeRight : A →ₐ[L] k ⊗[L] A).restrictScalars k
  have hf ⦃a b⦄ (hab : deConciniKacSpecializationRel k R ζ a b) : f a = f b := by
    obtain ⟨rfl, rfl⟩ := hab
    let v : L := ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    exact ((Algebra.TensorProduct.tmul_one_eq_one_tmul (A := k) (B := A) v).symm.trans
      (congrArg (· ⊗ₜ 1) (hζ v rfl))).trans (f.commutes (ζ : k)).symm
  let g : latticeSpecialization k R ζ →ₐ[k] k ⊗[L] A := RingQuot.liftAlgHom k ⟨f, hf⟩
  have hg (x) : g (mk k R ζ x) = f x := RingQuot.liftAlgHom_mkAlgHom_apply k f hf x
  refine ⟨.ofAlgHom g h ?_ ?_, hg⟩
  · refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun x => ?_)
    exact (congrArg g (hh x)).trans (hg x)
  · refine AlgHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := mk_surjective x
    exact (congrArg h (hg x)).trans (hh x)

end QuantumGroup.Uq.latticeSpecialization

end
