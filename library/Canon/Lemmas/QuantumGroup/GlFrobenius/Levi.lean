/-
The Levi embedding of the quantum group of gl_N into that of sl_(N+1).
-/
import Canon.QuantumGroup.GlDatum
import Canon.QuantumGroup.RootLatticeLusztigForm
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# The quantum group of `gl_N` inside that of `sl_(N+1)`

A map of lattice data along an inclusion of Dynkin diagrams induces a map of quantum groups and
of their restricted forms.  For `gl_N` the coweight lattice is the root lattice of `sl_(N+1)`, a
coweight `μ` going to the sum over `b` of `μ (ε_0 + ⋯ + ε_b)` times the simple root `b`.

* `QuantumGroup.Uq.mapSubdatum`, `QuantumGroup.RestrictedUq.mapSubdatum`: the maps.
* `QuantumGroup.ReductiveDatum.glLevi`: the map of lattices for `gl_N`.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup

variable {I J : Type*} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] {D : CartanDatum J}
  {C : CartanDatum I}

/-- A map of lattice data along an inclusion of Dynkin diagrams: it respects the symmetrizers,
the Cartan integers, the simple roots and the pairings with them. -/
structure SubdatumHom (R : LatticeDatum D Λ) (R' : LatticeDatum C Λ') where
  /-- The inclusion of the vertices. -/
  index : J ↪ I
  /-- The map of lattices. -/
  lattice : Λ →+ Λ'
  d_eq : ∀ j, C.d (index j) = D.d j
  cartan_eq : ∀ i j, C.cartan (index i) (index j) = D.cartan i j
  root_eq : ∀ j, lattice (R.root j) = R'.root (index j)
  pairing_eq : ∀ j μ, R'.pairing (index j) (lattice μ) = R.pairing j μ

variable {R : LatticeDatum D Λ} {R' : LatticeDatum C Λ'} (S : SubdatumHom R R')

namespace Uq

variable {k : Type*} [Field k] (q : kˣ)

/-- The map of quantum groups of a map of lattice data along an inclusion of Dynkin diagrams. -/
def mapSubdatum : Uq k q R →ₐ[k] Uq k q R' :=
  lift (fun j => E k q R' (S.index j)) (fun j => F k q R' (S.index j))
    (fun μ => K k q R' (S.lattice μ))
    (by rw [map_zero, K_zero])
    (fun μ ν => by rw [K_mul_K, map_add])
    (fun μ j => by rw [K_mul_E, S.pairing_eq])
    (fun μ j => by rw [K_mul_F, S.pairing_eq])
    (fun j => by
      rw [E_mul_F_sub, map_neg, S.root_eq, S.d_eq])
    (fun _ _ h => E_mul_F_comm (S.index.injective.ne h))
    (fun i j h => by
      rw [← S.d_eq, show D.serreExp i j = C.serreExp (S.index i) (S.index j) by
        rw [CartanDatum.serreExp, CartanDatum.serreExp, S.cartan_eq]]
      exact qSerre_E (S.index.injective.ne h))
    (fun i j h => by
      rw [← S.d_eq, show D.serreExp i j = C.serreExp (S.index i) (S.index j) by
        rw [CartanDatum.serreExp, CartanDatum.serreExp, S.cartan_eq]]
      exact qSerre_F (S.index.injective.ne h))

@[simp]
theorem mapSubdatum_E (j : J) : mapSubdatum S q (E k q R j) = E k q R' (S.index j) :=
  lift_E ..

@[simp]
theorem mapSubdatum_F (j : J) : mapSubdatum S q (F k q R j) = F k q R' (S.index j) :=
  lift_F ..

@[simp]
theorem mapSubdatum_K (μ : Λ) : mapSubdatum S q (K k q R μ) = K k q R' (S.lattice μ) :=
  lift_K ..

/-- The map carries Lusztig's integral form into Lusztig's integral form. -/
theorem mapSubdatum_mem_lusztigForm {x : Uq (RatFunc ℚ) (genericParameter ℚ) R}
    (hx : x ∈ lusztigForm ℤ ℚ R) :
    mapSubdatum S (genericParameter ℚ) x ∈ lusztigForm ℤ ℚ R' := by
  change x ∈ lusztigFormOver _ _ _ at hx
  unfold lusztigFormOver at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩
    · rw [map_dividedPower, mapSubdatum_E, ← S.d_eq]
      exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, n, rfl⟩))
    · rw [map_dividedPower, mapSubdatum_F, ← S.d_eq]
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨_, n, rfl⟩))
    · rw [mapSubdatum_K]
      exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one]
    change mapSubdatum S (genericParameter ℚ) ((a : RatFunc ℚ) • 1) ∈ _
    rw [map_smul, map_one]
    exact Subalgebra.smul_mem _ (one_mem _) a
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

/-- The map between Lusztig's integral forms. -/
def lusztigFormMapSubdatum :
    lusztigForm ℤ ℚ R →ₐ[laurentSubalgebra ℤ ℚ] lusztigForm ℤ ℚ R' where
  toFun x := ⟨mapSubdatum S (genericParameter ℚ) x.1, mapSubdatum_mem_lusztigForm S x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  commutes' a := Subtype.ext (by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change mapSubdatum S (genericParameter ℚ) ((a : RatFunc ℚ) • 1) = (a : RatFunc ℚ) • 1
    rw [map_smul, map_one])

end Uq

namespace RestrictedUq

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The map of restricted quantum groups of a map of lattice data along an inclusion of Dynkin
diagrams. -/
def mapSubdatum : RestrictedUq R B ζ →ₐ[B] RestrictedUq R' B ζ :=
  letI := specializationAlgebra B ζ
  Algebra.TensorProduct.map (AlgHom.id B B) (Uq.lusztigFormMapSubdatum S)

/-- The map fixes the divided powers of the `E_j`. -/
theorem mapSubdatum_E (j : J) (n : ℕ) :
    mapSubdatum S B ζ (E R B ζ j n) = E R' B ζ (S.index j) n :=
  congrArg (ofLusztigForm R' B ζ) (Subtype.ext
    ((map_dividedPower _ _ (Uq.mapSubdatum S (genericParameter ℚ)) n).trans
      (by rw [Uq.mapSubdatum_E, ← S.d_eq])))

/-- The map fixes the divided powers of the `F_j`. -/
theorem mapSubdatum_F (j : J) (n : ℕ) :
    mapSubdatum S B ζ (F R B ζ j n) = F R' B ζ (S.index j) n :=
  congrArg (ofLusztigForm R' B ζ) (Subtype.ext
    ((map_dividedPower _ _ (Uq.mapSubdatum S (genericParameter ℚ)) n).trans
      (by rw [Uq.mapSubdatum_F, ← S.d_eq])))

/-- The map sends `K_μ` to the `K` of the image of `μ`. -/
theorem mapSubdatum_K (μ : Λ) : mapSubdatum S B ζ (K R B ζ μ) = K R' B ζ (S.lattice μ) :=
  congrArg (ofLusztigForm R' B ζ) (Subtype.ext (Uq.mapSubdatum_K S _ μ))

end RestrictedUq

namespace ReductiveDatum

/-- The sum of the coordinate vectors up to `b`. -/
def initialSum (N : ℕ) (b : Fin N) : Fin N → ℤ := fun a => if a ≤ b then 1 else 0

theorem initialSum_apply (N : ℕ) (b a : Fin N) :
    initialSum N b a = if (a : ℕ) ≤ b then 1 else 0 :=
  rfl

/-- The Levi embedding of `gl_N` into `sl_(N+1)`: a coweight `μ` goes to the element of the root
lattice with coefficient `μ (ε_0 + ⋯ + ε_b)` at the simple root `b`. -/
def glLevi (N : ℕ) :
    SubdatumHom (gl N).latticeDatum (CartanDatum.typeA N).rootLatticeDatum where
  index := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  lattice := AddMonoidHom.mk'
    (fun μ => Finsupp.equivFunOnFinite.symm fun b => μ (initialSum N b))
    (fun μ ν => by ext b; simp)
  d_eq _ := rfl
  cartan_eq i j := by
    change CartanMatrix.A N _ _ = CartanMatrix.A (N - 1) i j
    simp [CartanMatrix.A, Fin.ext_iff]
  root_eq j := by
    ext b
    change ((1 : ℕ) : ℤ) • ((initialSum N b) ⟨j, _⟩ - (initialSum N b) ⟨j + 1, _⟩) =
      (Finsupp.single _ (1 : ℤ)) b
    simp only [initialSum_apply, Finsupp.single_apply, Function.Embedding.coeFn_mk, Fin.ext_iff,
      Fin.val_castLE, Nat.cast_one, one_smul]
    have := j.isLt
    split_ifs <;> omega
  pairing_eq j μ := by
    have hroot : (gl N).root j =
        ∑ b : Fin N, ((CartanDatum.typeA N).cartan b (Fin.castLE (by omega) j)) • initialSum N b := by
      funext a
      have hj := j.isLt
      have hb : ∀ b : Fin N, (CartanDatum.typeA N).cartan b (Fin.castLE (by omega) j) *
          initialSum N b a =
          ((if (b : ℕ) = j then 2 * initialSum N b a else 0) -
            if (b : ℕ) = j + 1 then initialSum N b a else 0) -
            if (b : ℕ) + 1 = j then initialSum N b a else 0 := by
        intro b
        simp only [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply,
          Fin.ext_iff, Fin.val_castLE]
        split_ifs <;> first | (exfalso; omega) | ring
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, Finset.sum_sub_distrib]
      have h1 : ∀ (g : Fin N → ℤ) (c : ℕ) (hc : c < N),
          (∑ b : Fin N, if (b : ℕ) = c then g b else 0) = g ⟨c, hc⟩ := by
        intro g c hc
        rw [Finset.sum_eq_single (⟨c, hc⟩ : Fin N) (fun b _ hne => if_neg fun h => hne (Fin.ext h))
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      rw [h1 (fun b => 2 * initialSum N b a) j (by omega),
        h1 (fun b => initialSum N b a) (j + 1) (by omega)]
      have h2 : (∑ b : Fin N, if (b : ℕ) + 1 = j then initialSum N b a else 0) =
          if (a : ℕ) < j then 1 else 0 := by
        by_cases h0 : (j : ℕ) = 0
        · rw [Finset.sum_eq_zero fun b _ => if_neg (by omega), if_neg (by omega)]
        · have : ∀ b : Fin N, ((b : ℕ) + 1 = j) ↔ (b : ℕ) = j - 1 := fun b => by omega
          simp only [this]
          rw [h1 (fun b => initialSum N b a) (j - 1) (by omega), initialSum_apply]
          change (if (a : ℕ) ≤ j - 1 then (1 : ℤ) else 0) = _
          exact if_congr (by omega) rfl rfl
      rw [h2]
      simp only [gl, Pi.sub_apply, Pi.single_apply, initialSum_apply, Fin.ext_iff]
      split_ifs <;> omega
    change ((Finsupp.liftAddHom fun i => zmultiplesHom ℤ
        (((1 : ℕ) : ℤ) * (CartanDatum.typeA N).cartan i (Fin.castLE (Nat.sub_le N 1) j))) _ : ℤ) =
      μ ((gl N).root j)
    rw [hroot, map_sum, Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ fun i => map_zero _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_zsmul, zmultiplesHom_apply]
    simp [Finsupp.equivFunOnFinite, mul_comm]
    exact Or.inl rfl

end ReductiveDatum

end QuantumGroup

end
