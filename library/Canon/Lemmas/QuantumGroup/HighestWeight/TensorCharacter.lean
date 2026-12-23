/-
Tensor products and finite products of modules over the quantum group: weights and characters.
-/
import Canon.Hopf.Representation
import Canon.QuantumGroup.Hopf
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.QuantumGroup.HighestWeight.ReducedVerma
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.QuantumGroup.TypeOne

/-!
# Characters of tensor products of modules over `U_q(𝔤)`

Let `q` be not a root of unity.  The quantum group `QuantumGroup.Uq k q R` acts on the tensor
product `V ⊗ W` of two modules through its coproduct (`Hopf.tensorRep`); the module so obtained
is `RepModule (Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W))`.

* `character_eq_sum_of_basis`: the formal character of a module with a finite basis of weight
  vectors is the sum of the exponentials of the weights of the basis vectors, and
  `exists_basis_mem_weightSpace`: a finite-dimensional module spanned by its weight spaces has
  such a basis.
* `Uq.tensorRep_K_tmul`, `tmul_mem_weightSpace_tensorRep`: the generators `K μ` act diagonally
  on a tensor product, so that weights add.
* `isTypeOne_tensorRep`, `character_tensorRep`: the tensor product of two finite-dimensional
  modules of type 1 is of type 1, and its character is the product of the characters.
* `character_pi`: the character of a finite product of finite-dimensional modules is the sum of
  the characters.
* `exists_tensorRep_simpleModule_equiv`: for a Cartan datum of finite type the tensor product of
  two simple modules of dominant highest weights is a finite direct sum of such modules, with
  the multiplicities of the product of the two Weyl characters.
-/

noncomputable section

namespace QuantumGroup

open TensorProduct
open scoped Pointwise

section WeightBasis

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- In a basis of weight vectors the generators `K μ` act diagonally: the coordinate of
`K μ • v` at a basis vector of weight `wt i` is `q ^ (wt i μ)` times that of `v`. -/
theorem repr_K_smul_of_mem_weightSpace {ι : Type*} (b : Module.Basis ι k V)
    (wt : ι → Λ →+ ℤ) (hb : ∀ i, b i ∈ weightSpace q R V (wt i)) (μ : Λ) (v : V) (i : ι) :
    b.repr (Uq.K k q R μ • v) i = ((q ^ wt i μ : kˣ) : k) * b.repr v i := by
  classical
  have h : (b.coord i) ∘ₗ (Algebra.lsmul k k V (Uq.K k q R μ)) =
      ((q ^ wt i μ : kˣ) : k) • b.coord i := by
    refine b.ext fun j => ?_
    have h1 : Algebra.lsmul k k V (Uq.K k q R μ) (b j) = ((q ^ wt j μ : kˣ) : k) • b j := hb j μ
    rw [LinearMap.comp_apply, h1, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with hji
    · rw [hji]
    · rw [smul_zero, smul_zero]
  have h2 := LinearMap.congr_fun h v
  rw [LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    Module.Basis.coord_apply, smul_eq_mul] at h2
  exact h2

/-- If `q` is not a root of unity, a vector of weight `c` has zero coordinates, in a basis of
weight vectors, at the basis vectors of the other weights. -/
theorem repr_eq_zero_of_mem_weightSpace {ι : Type*} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (b : Module.Basis ι k V) (wt : ι → Λ →+ ℤ) (hb : ∀ i, b i ∈ weightSpace q R V (wt i))
    {c : Λ →+ ℤ} {v : V} (hv : v ∈ weightSpace q R V c) {i : ι} (hi : wt i ≠ c) :
    b.repr v i = 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Λ, ((q ^ wt i μ : kˣ) : k) ≠ ((q ^ c μ : kˣ) : k) := by
    by_contra hcon
    exact hi (injective_zpow_weight (q := q) hq (funext fun μ => not_not.mp fun h => hcon ⟨μ, h⟩))
  have h1 := repr_K_smul_of_mem_weightSpace b wt hb μ v i
  rw [hv μ, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 : (((q ^ wt i μ : kˣ) : k) - ((q ^ c μ : kˣ) : k)) * b.repr v i = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hμ)

/-- If `q` is not a root of unity, the dimension of a weight space of a module with a finite
basis of weight vectors is the number of basis vectors of that weight. -/
theorem finrank_weightSpace_of_basis {ι : Type*} [Fintype ι] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (b : Module.Basis ι k V) (wt : ι → Λ →+ ℤ) (hb : ∀ i, b i ∈ weightSpace q R V (wt i))
    (c : Λ →+ ℤ) :
    Module.finrank k (weightSpace q R V c) = Nat.card {i // wt i = c} := by
  classical
  have hspan : weightSpace q R V c =
      Submodule.span k (Set.range fun i : {i // wt i = c} => b i) := by
    refine le_antisymm (fun v hv => ?_) ?_
    · rw [← b.sum_repr v]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : wt i = c
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [repr_eq_zero_of_mem_weightSpace hq b wt hb hv hi, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact hi ▸ hb i
  have hli : LinearIndependent k fun i : {i // wt i = c} => b i :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [hspan, finrank_span_eq_card hli, Nat.card_eq_fintype_card]

/-- If `q` is not a root of unity, the formal character of a module with a finite basis of
weight vectors is the sum of the exponentials of the weights of the basis vectors. -/
theorem character_eq_sum_of_basis {ι : Type*} [Fintype ι] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (b : Module.Basis ι k V) (wt : ι → Λ →+ ℤ) (hb : ∀ i, b i ∈ weightSpace q R V (wt i)) :
    character q R V = ∑ i, AddMonoidAlgebra.single (wt i) (1 : ℤ) := by
  classical
  have : FiniteDimensional k V := Module.Finite.of_basis b
  apply AddMonoidAlgebra.coeff_injective
  ext c
  rw [coeff_character hq, finrank_weightSpace_of_basis hq b wt hb, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- If `q` is not a root of unity, a finite-dimensional module spanned by its weight spaces at
the weights of a set `S` has a finite basis of weight vectors with weights in `S`. -/
theorem exists_basis_mem_weightSpace [FiniteDimensional k V]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {S : Set (Λ →+ ℤ)}
    (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k V) (wt : Fin n → Λ →+ ℤ),
      ∀ i, wt i ∈ S ∧ b i ∈ weightSpace q R V (wt i) := by
  classical
  have htop : ⨆ wt, weightSpace q R V wt = ⊤ := by
    rw [eq_top_iff, ← hV]
    exact iSup₂_le fun wt _ => le_iSup (weightSpace q R V) wt
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace (q := q) (R := R) (V := V) hq) htop
  let B := hint.collectedBasis fun wt => Module.finBasis k (weightSpace q R V wt)
  have hfin : Finite (Σ wt : Λ →+ ℤ, Fin (Module.finrank k (weightSpace q R V wt))) :=
    Module.Finite.finite_basis B
  let e := Finite.equivFin (Σ wt : Λ →+ ℤ, Fin (Module.finrank k (weightSpace q R V wt)))
  refine ⟨_, B.reindex e, fun i => (e.symm i).1, fun i => ?_⟩
  have hmem : B.reindex e i ∈ weightSpace q R V (e.symm i).1 := by
    rw [Module.Basis.reindex_apply]
    exact hint.collectedBasis_mem _ _
  refine ⟨?_, hmem⟩
  by_contra hS
  have hbot := weightSpace_eq_bot_of_notMem hq hV hS
  rw [hbot] at hmem
  exact (B.reindex e).ne_zero i ((Submodule.mem_bot k).mp hmem)

end WeightBasis

section Tensor

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]
variable {W : Type*} [AddCommGroup W] [Module k W] [Module (Uq k q R) W]
  [IsScalarTower k (Uq k q R) W]

/-- The generator `K μ` acts on a tensor product of two modules as `K μ ⊗ K μ`. -/
theorem Uq.tensorRep_K_tmul (μ : Λ) (v : V) (w : W) :
    Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W) (Uq.K k q R μ) (v ⊗ₜ[k] w) =
      (Uq.K k q R μ • v) ⊗ₜ[k] (Uq.K k q R μ • w) := by
  rw [Hopf.tensorRep_of_isGroupLikeElem _ _ (Uq.isGroupLikeElem_K μ), TensorProduct.map_tmul]
  rfl

/-- The tensor product of a vector of weight `a` and a vector of weight `b` has weight
`a + b` in the tensor product module. -/
theorem tmul_mem_weightSpace_tensorRep {a b : Λ →+ ℤ} {v : V} {w : W} (hv : v ∈ weightSpace q R V a)
    (hw : w ∈ weightSpace q R W b) :
    RepModule.of (Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W)) (v ⊗ₜ[k] w) ∈
      weightSpace q R
        (RepModule (Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W) :
          Uq k q R →ₐ[k] Module.End k (V ⊗[k] W))) (a + b) := by
  intro μ
  rw [RepModule.smul_of, Uq.tensorRep_K_tmul, hv μ, hw μ, TensorProduct.smul_tmul_smul,
    AddMonoidHom.add_apply, zpow_add, Units.val_mul, ← map_smul]

/-- If `q` is not a root of unity, the tensor product of two finite-dimensional modules that
are spanned by their weight spaces at the weights of `S` and of `S'` has a finite basis of
weight vectors whose weights are sums of a weight of `S` and a weight of `S'`, and the formal
character of the tensor product is the product of the formal characters. -/
theorem exists_basis_tensorRep [FiniteDimensional k V] [FiniteDimensional k W]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {S S' : Set (Λ →+ ℤ)}
    (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤) (hW : ⨆ wt ∈ S', weightSpace q R W wt = ⊤) :
    (⨆ wt ∈ S + S', weightSpace q R
      (RepModule (Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W) :
        Uq k q R →ₐ[k] Module.End k (V ⊗[k] W))) wt = ⊤) ∧
    character q R (RepModule (Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W) :
        Uq k q R →ₐ[k] Module.End k (V ⊗[k] W))) = character q R V * character q R W := by
  classical
  obtain ⟨n, b, wt, hb⟩ := exists_basis_mem_weightSpace hq hV
  obtain ⟨m, b', wt', hb'⟩ := exists_basis_mem_weightSpace hq hW
  let B := (b.tensorProduct b').map
    (RepModule.of (Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W) :
      Uq k q R →ₐ[k] Module.End k (V ⊗[k] W)))
  have hB : ∀ ij : Fin n × Fin m, B ij ∈ weightSpace q R _ (wt ij.1 + wt' ij.2) := by
    intro ij
    have h1 : B ij = RepModule.of _ (b ij.1 ⊗ₜ[k] b' ij.2) := by
      rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply]
    rw [h1]
    exact tmul_mem_weightSpace_tensorRep (hb ij.1).2 (hb' ij.2).2
  constructor
  · rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
    rintro _ ⟨ij, rfl⟩
    exact Submodule.mem_iSup_of_mem (wt ij.1 + wt' ij.2) (Submodule.mem_iSup_of_mem
      (Set.add_mem_add (hb ij.1).1 (hb' ij.2).1) (hB ij))
  · rw [character_eq_sum_of_basis hq B (fun ij => wt ij.1 + wt' ij.2) hB,
      character_eq_sum_of_basis hq b wt fun i => (hb i).2,
      character_eq_sum_of_basis hq b' wt' fun i => (hb' i).2, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, mul_one]

/-- The tensor product of two finite-dimensional modules of type 1 is of type 1, if `q` is not
a root of unity. -/
theorem isTypeOne_tensorRep [FiniteDimensional k V] [FiniteDimensional k W]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hV : IsTypeOne q R V) (hW : IsTypeOne q R W) :
    IsTypeOne q R (RepModule (Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W) :
      Uq k q R →ₐ[k] Module.End k (V ⊗[k] W))) := by
  have h := (exists_basis_tensorRep hq (S := {wt | ∀ i, (C.d i : ℤ) ∣ wt (R.root i)})
    (S' := {wt | ∀ i, (C.d i : ℤ) ∣ wt (R.root i)}) ((isTypeOne_iff_iSup q R V).1 hV)
    ((isTypeOne_iff_iSup q R W).1 hW)).1
  rw [isTypeOne_iff_iSup, eq_top_iff, ← h]
  refine iSup₂_le fun wt hwt => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hwt
  exact le_iSup₂_of_le (a + b) (fun i => by
    rw [AddMonoidHom.add_apply]
    exact dvd_add (ha i) (hb i)) le_rfl

/-- The formal character of the tensor product of two finite-dimensional modules of type 1 is
the product of their formal characters, if `q` is not a root of unity. -/
theorem character_tensorRep [FiniteDimensional k V] [FiniteDimensional k W]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hV : IsTypeOne q R V) (hW : IsTypeOne q R W) :
    character q R (RepModule (Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W) :
      Uq k q R →ₐ[k] Module.End k (V ⊗[k] W))) = character q R V * character q R W :=
  (exists_basis_tensorRep hq (S := {wt | ∀ i, (C.d i : ℤ) ∣ wt (R.root i)})
    (S' := {wt | ∀ i, (C.d i : ℤ) ∣ wt (R.root i)}) ((isTypeOne_iff_iSup q R V).1 hV)
    ((isTypeOne_iff_iSup q R W).1 hW)).2

end Tensor

section Pi

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ j, AddCommGroup (M j)]
  [∀ j, Module k (M j)] [∀ j, Module (Uq k q R) (M j)] [∀ j, IsScalarTower k (Uq k q R) (M j)]

/-- A weight space of a product of modules is the product of the weight spaces of the
factors. -/
def weightSpacePiEquiv (c : Λ →+ ℤ) :
    weightSpace q R (∀ j, M j) c ≃ₗ[k] ∀ j, weightSpace q R (M j) c where
  toFun v := fun j => ⟨v.1 j, fun μ => congrFun (v.2 μ) j⟩
  invFun w := ⟨fun j => (w j).1, fun μ => funext fun j => (w j).2 μ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- If `q` is not a root of unity, the formal character of a finite product of
finite-dimensional modules is the sum of the formal characters of the factors. -/
theorem character_pi [∀ j, FiniteDimensional k (M j)] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    character q R (∀ j, M j) = ∑ j, character q R (M j) := by
  apply AddMonoidAlgebra.coeff_injective
  ext c
  rw [coeff_character hq, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    (weightSpacePiEquiv M c).finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => (coeff_character hq c).symm

end Pi

section Fusion

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [IsAlgClosed k]
  {q : kˣ}

/-- **Tensor products of simple modules.**  For a Cartan datum of finite type, `q` not a root
of unity and an algebraically closed field in which `2 ≠ 0`, the tensor product of two simple
modules of dominant highest weights `x` and `y` is isomorphic, as a representation, to a finite
direct sum of simple modules of dominant highest weights `z j`, and the multiplicities are
those of the product of the Weyl characters: `χ_x * χ_y = ∑ j, χ_(z j)`. -/
theorem exists_tensorRep_simpleModule_equiv (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x y : I → ℤ} (hx : C.IsDominant x)
    (hy : C.IsDominant y) :
    ∃ (n : ℕ) (z : Fin n → I → ℤ), (∀ j, C.IsDominant (z j)) ∧
      (∃ f : (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
            SimpleModule q (RootDatum.rootLattice C) (C.weight y)) ≃ₗ[k]
          ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))),
        Hopf.IsRepHom (A := Uq k q (RootDatum.rootLattice C))
          (Hopf.tensorRep
            (Algebra.lsmul k k (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
            (Algebra.lsmul k k (SimpleModule q (RootDatum.rootLattice C) (C.weight y))))
          (Algebra.lsmul k k
            ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))))
          (f : _ →ₗ[k] _)) ∧
      C.weylCharacter x * C.weylCharacter y = ∑ j, C.weylCharacter (z j) := by
  classical
  have hfx := finiteDimensional_simpleModule hC hq hx
  have hfy := finiteDimensional_simpleModule hC hq hy
  have htx := isTypeOne_simpleModule (C := C) (q := q) x
  have hty := isTypeOne_simpleModule (C := C) (q := q) y
  let ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        SimpleModule q (RootDatum.rootLattice C) (C.weight y)) :=
    Hopf.tensorRep (Algebra.lsmul k k _) (Algebra.lsmul k k _)
  have hfin : FiniteDimensional k (RepModule ρ) :=
    inferInstanceAs (FiniteDimensional k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        SimpleModule q (RootDatum.rootLattice C) (C.weight y)))
  have hss : IsSemisimpleModule (Uq k q (RootDatum.rootLattice C)) (RepModule ρ) :=
    Uq.isSemisimpleModule_of_finiteDimensional h2 hC hq
      (addSubgroup_closure_range_single_one I)
  obtain ⟨n, z, hz, ⟨e⟩⟩ := exists_equiv_pi_simpleModule hC hq
    (isTypeOne_tensorRep hq htx hty)
  refine ⟨n, z, hz, ⟨(RepModule.of ρ).trans (e.restrictScalars k), fun u => ?_⟩, ?_⟩
  · refine LinearMap.ext fun t => ?_
    show e (RepModule.of ρ (ρ u t)) = u • e (RepModule.of ρ t)
    rw [← RepModule.smul_of, map_smul]
  · have hfz : ∀ j, FiniteDimensional k
        (SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) :=
      fun j => finiteDimensional_simpleModule hC hq (hz j)
    have h1 := character_tensorRep hq htx hty
    rw [character_congr e, character_pi _ hq, character_simpleModule hC hq hx,
      character_simpleModule hC hq hy] at h1
    simp only [character_simpleModule hC hq (hz _)] at h1
    let φ := AddMonoidAlgebra.mapDomainNonUnitalRingHom ℤ
      (⟨C.weight, C.weight_add⟩ : AddHom (I → ℤ) ((I →₀ ℤ) →+ ℤ))
    have h3 : φ (∑ j, C.weylCharacter (z j)) = φ (C.weylCharacter x * C.weylCharacter y) := by
      rw [map_sum, map_mul]
      exact h1
    exact (AddMonoidAlgebra.mapDomain_injective C.weight_injective h3).symm

end Fusion

end QuantumGroup
