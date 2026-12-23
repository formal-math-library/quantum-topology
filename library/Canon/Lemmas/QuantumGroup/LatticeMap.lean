/-
The map of quantum groups induced by a map of lattice data.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.HopfOpposite
import Canon.Lemmas.QuantumGroup.PBW.TriangularBasis
import Canon.Lemmas.QuantumGroup.TriangularDecomposition

/-!
# Maps of quantum groups induced by maps of lattice data

Let `R` and `R'` be lattice data of one Cartan datum, on groups `Λ` and `Λ'`, and let
`f : Λ → Λ'` be an additive map which carries `root i` to `root i` and respects the pairings
with the simple roots.  Then `E_i ↦ E_i`, `F_i ↦ F_i`, `K_μ ↦ K_(f μ)` is an algebra map
`Uq.mapLattice f` from the quantum group of `R` to the quantum group of `R'`.

## Main results

* `Uq.comul_mapLattice`, `Uq.counit_mapLattice`, `Uq.antipode_mapLattice`: the map respects the
  coproduct, the counit and the antipode, and likewise the opposite coproduct and its antipode
  (`Uq.comulOp_mapLattice`, `Uq.antipodeOp_mapLattice`).
* `Uq.mapLattice_injective`: if `f` is injective, so is the map of quantum groups.  The proof
  compares the triangular decompositions: the quantum group of `R'` is also the tensor product
  of the negative part of the quantum group of `R`, its own Cartan part and the positive part
  of the quantum group of `R`.
* `Uq.span_K_mul_mapLattice`: the quantum group of `R'` is spanned by the products of a
  group-like generator `K_λ` and an element of the image.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

open TensorProduct Triangular

variable {I : Type*} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ} {R' : LatticeDatum C Λ'}

/-- The algebra map between the quantum groups of two lattice data that an additive map `f` of
the lattices induces, when `f` carries `root i` to `root i` and respects the pairings with the
simple roots: it sends `E i` to `E i`, `F i` to `F i` and `K μ` to `K (f μ)`. -/
def mapLattice (f : Λ →+ Λ') (hroot : ∀ i, f (R.root i) = R'.root i)
    (hpair : ∀ i μ, R'.pairing i (f μ) = R.pairing i μ) : Uq k q R →ₐ[k] Uq k q R' :=
  lift (E k q R') (F k q R') (fun μ => K k q R' (f μ)) (by rw [map_zero, K_zero])
    (fun μ ν => by rw [K_mul_K, map_add])
    (fun μ i => by rw [K_mul_E, hpair])
    (fun μ i => by rw [K_mul_F, hpair])
    (fun i => by rw [E_mul_F_sub, ← hroot, map_neg])
    (fun _ _ hij => E_mul_F_comm hij) (fun _ _ hij => qSerre_E hij) (fun _ _ hij => qSerre_F hij)

variable (f : Λ →+ Λ') (hroot : ∀ i, f (R.root i) = R'.root i)
  (hpair : ∀ i μ, R'.pairing i (f μ) = R.pairing i μ)

/-- The induced map sends `E i` to `E i`. -/
@[simp]
theorem mapLattice_E (i : I) :
    mapLattice (k := k) (q := q) f hroot hpair (E k q R i) = E k q R' i :=
  lift_E ..

/-- The induced map sends `F i` to `F i`. -/
@[simp]
theorem mapLattice_F (i : I) :
    mapLattice (k := k) (q := q) f hroot hpair (F k q R i) = F k q R' i :=
  lift_F ..

/-- The induced map sends `K μ` to `K (f μ)`. -/
@[simp]
theorem mapLattice_K (μ : Λ) :
    mapLattice (k := k) (q := q) f hroot hpair (K k q R μ) = K k q R' (f μ) :=
  lift_K ..

/-- The induced map respects the coproducts. -/
theorem comul_mapLattice (x : Uq k q R) :
    comul k q R' (mapLattice f hroot hpair x) =
      Algebra.TensorProduct.map (mapLattice f hroot hpair) (mapLattice f hroot hpair)
        (comul k q R x) := by
  have h : (comul k q R').comp (mapLattice f hroot hpair) =
      (Algebra.TensorProduct.map (mapLattice f hroot hpair) (mapLattice f hroot hpair)).comp
        (comul k q R) := by
    apply hom_ext <;> intro <;> simp [← hroot]
  exact DFunLike.congr_fun h x

/-- The induced map respects the opposite coproducts. -/
theorem comulOp_mapLattice (x : Uq k q R) :
    comulOp k q R' (mapLattice f hroot hpair x) =
      Algebra.TensorProduct.map (mapLattice f hroot hpair) (mapLattice f hroot hpair)
        (comulOp k q R x) := by
  have h : (comulOp k q R').comp (mapLattice f hroot hpair) =
      (Algebra.TensorProduct.map (mapLattice f hroot hpair) (mapLattice f hroot hpair)).comp
        (comulOp k q R) := by
    apply hom_ext <;> intro <;> simp [← hroot]
  exact DFunLike.congr_fun h x

/-- The induced map respects the counits. -/
theorem counit_mapLattice (x : Uq k q R) :
    counit k q R' (mapLattice f hroot hpair x) = counit k q R x := by
  have h : (counit k q R').comp (mapLattice f hroot hpair) = counit k q R := by
    apply hom_ext <;> intro <;> simp
  exact DFunLike.congr_fun h x

/-- The induced map respects the antipodes. -/
theorem antipode_mapLattice (x : Uq k q R) :
    antipode k q R' (mapLattice f hroot hpair x) =
      MulOpposite.op (mapLattice f hroot hpair (antipode k q R x).unop) := by
  have h : (antipode k q R').comp (mapLattice f hroot hpair) =
      (AlgHom.op (mapLattice f hroot hpair)).comp (antipode k q R) := by
    apply hom_ext <;> intro <;> simp [← hroot]
  exact DFunLike.congr_fun h x

/-- The induced map respects the antipodes of the opposite coproducts. -/
theorem antipodeOp_mapLattice (x : Uq k q R) :
    antipodeOp k q R' (mapLattice f hroot hpair x) =
      MulOpposite.op (mapLattice f hroot hpair (antipodeOp k q R x).unop) := by
  have h : (antipodeOp k q R').comp (mapLattice f hroot hpair) =
      (AlgHom.op (mapLattice f hroot hpair)).comp (antipodeOp k q R) := by
    apply hom_ext <;> intro <;> simp [← hroot]
  exact DFunLike.congr_fun h x

/-- The quantum group of `R'` is spanned by the products `K_λ * x` of a group-like generator
and an element `x` of the image of the quantum group of `R`. -/
theorem span_K_mul_mapLattice :
    Submodule.span k {y : Uq k q R' | ∃ (lam : Λ') (x : Uq k q R),
      y = K k q R' lam * mapLattice f hroot hpair x} = ⊤ := by
  set S : Submodule k (Uq k q R') := Submodule.span k {y : Uq k q R' | ∃ (lam : Λ')
    (x : Uq k q R), y = K k q R' lam * mapLattice f hroot hpair x} with hS
  have hmem : ∀ (lam : Λ') (x : Uq k q R), K k q R' lam * mapLattice f hroot hpair x ∈ S :=
    fun lam x => Submodule.subset_span ⟨lam, x, rfl⟩
  -- `S` is stable under left multiplication by the generators
  have hE : ∀ (i : I) (y : Uq k q R'), y ∈ S → E k q R' i * y ∈ S := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨lam, x, rfl⟩ := hy
      have h1 : E k q R' i * K k q R' lam =
          ((q ^ (-R'.pairing i lam) : kˣ) : k) • (K k q R' lam * E k q R' i) := by
        rw [K_mul_E, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_smul]
      rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, ← mapLattice_E f hroot hpair, ← map_mul]
      exact S.smul_mem _ (hmem _ _)
    | zero => rw [mul_zero]; exact S.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact S.add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact S.smul_mem c hy
  have hF : ∀ (i : I) (y : Uq k q R'), y ∈ S → F k q R' i * y ∈ S := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨lam, x, rfl⟩ := hy
      have h1 : F k q R' i * K k q R' lam =
          ((q ^ (R'.pairing i lam) : kˣ) : k) • (K k q R' lam * F k q R' i) := by
        rw [K_mul_F, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, one_smul]
      rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, ← mapLattice_F f hroot hpair, ← map_mul]
      exact S.smul_mem _ (hmem _ _)
    | zero => rw [mul_zero]; exact S.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact S.add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact S.smul_mem c hy
  have hK : ∀ (mu : Λ') (y : Uq k q R'), y ∈ S → K k q R' mu * y ∈ S := by
    intro mu y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨lam, x, rfl⟩ := hy
      rw [← mul_assoc, K_mul_K]
      exact hmem _ _
    | zero => rw [mul_zero]; exact S.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact S.add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact S.smul_mem c hy
  have hone : (1 : Uq k q R') ∈ S := by
    have h := hmem 0 1
    rwa [K_zero, map_one, mul_one] at h
  -- hence under left multiplication by every element
  have hall : ∀ u : Uq k q R', ∀ y ∈ S, u * y ∈ S := by
    intro u
    induction u using induction_on with
    | algebraMap r =>
      intro y hy
      rw [← Algebra.smul_def]
      exact S.smul_mem r hy
    | E i => exact hE i
    | F i => exact hF i
    | K mu => exact hK mu
    | add u v hu hv =>
      intro y hy
      rw [add_mul]
      exact S.add_mem (hu y hy) (hv y hy)
    | mul u v hu hv =>
      intro y hy
      rw [mul_assoc]
      exact hu _ (hv y hy)
  refine eq_top_iff.mpr fun u _ => ?_
  have h := hall u 1 hone
  rwa [mul_one] at h

section Injective

variable (k q R) in
/-- The Cartan part of the quantum group of `R`, mapped by `mapLattice` to the Cartan part of
the quantum group of `R'`. -/
def cartanMap :
    Algebra.adjoin k (Set.range (K k q R)) →ₗ[k] Algebra.adjoin k (Set.range (K k q R')) :=
  ((mapLattice (k := k) (q := q) f hroot hpair).toLinearMap.comp
    (Algebra.adjoin k (Set.range (K k q R))).val.toLinearMap).codRestrict
    (Subalgebra.toSubmodule (Algebra.adjoin k (Set.range (K k q R')))) (by
      rintro ⟨x, hx⟩
      show mapLattice f hroot hpair x ∈ Algebra.adjoin k (Set.range (K k q R'))
      have h1 : (Algebra.adjoin k (Set.range (K k q R))).map (mapLattice f hroot hpair) ≤
          Algebra.adjoin k (Set.range (K k q R')) := by
        rw [AlgHom.map_adjoin]
        refine Algebra.adjoin_mono ?_
        rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
        exact ⟨f μ, (mapLattice_K f hroot hpair μ).symm⟩
      exact h1 ⟨x, hx, rfl⟩)

/-- The map of the Cartan parts is the restriction of `mapLattice`. -/
theorem coe_cartanMap (y : Algebra.adjoin k (Set.range (K k q R))) :
    (cartanMap k q R f hroot hpair y : Uq k q R') = mapLattice f hroot hpair y :=
  rfl

/-- The map of the Cartan parts is injective when `f` is. -/
theorem cartanMap_injective (hf : Function.Injective f) :
    Function.Injective (cartanMap k q R f hroot hpair) := by
  obtain ⟨b, hb⟩ := exists_basis_adjoin_K k q R
  have hli : LinearIndependent k fun μ : Λ => K k q R' (f μ) :=
    (linearIndependent_K k q R').comp f hf
  have h1 : (Algebra.adjoin k (Set.range (K k q R'))).val.toLinearMap ∘ₗ
      cartanMap k q R f hroot hpair =
      Finsupp.linearCombination k (fun μ : Λ => K k q R' (f μ)) ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun μ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, b.repr_self,
      Finsupp.linearCombination_single, one_smul]
    show mapLattice f hroot hpair (b μ : Uq k q R) = _
    rw [hb, mapLattice_K]
  have hli' : Function.Injective (Finsupp.linearCombination k fun μ : Λ => K k q R' (f μ)) :=
    hli
  have h2 : Function.Injective ((Algebra.adjoin k (Set.range (K k q R'))).val.toLinearMap ∘ₗ
      cartanMap k q R f hroot hpair) := by
    rw [h1, LinearMap.coe_comp]
    exact hli'.comp b.repr.injective
  rw [LinearMap.coe_comp] at h2
  exact Function.Injective.of_comp h2

/-- **A map of quantum groups induced by an injective map of lattices is injective.** -/
theorem mapLattice_injective (hf : Function.Injective f) :
    Function.Injective (mapLattice (k := k) (q := q) f hroot hpair) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_triangular_equiv k q R
  have hsn : ∀ i j : I, i ≠ j →
      (serreDatum k q R').serre i j (negGen k q R i) (negGen k q R j) = 0 := fun i j hij => by
    rw [serreDatum_serre hij, ← serreDatum_serre (k := k) (q := q) (R := R) hij]
    exact serre_negGen hij
  have hsp : ∀ i j : I, i ≠ j →
      (serreDatum k q R').serre i j (posGen k q R i) (posGen k q R j) = 0 := fun i j hij => by
    rw [serreDatum_serre hij, ← serreDatum_serre (k := k) (q := q) (R := R) hij]
    exact serre_posGen hij
  obtain ⟨φ', hφ'⟩ := exists_equiv_of_rep (serreDatum k q R')
    ((mapLattice (k := k) (q := q) f hroot hpair).comp
      (Algebra.adjoin k (Set.range (F k q R))).val)
    (Algebra.adjoin k (Set.range (K k q R'))).val
    ((mapLattice (k := k) (q := q) f hroot hpair).comp
      (Algebra.adjoin k (Set.range (E k q R))).val)
    (fA := negGen k q R) (gA := cartanGen k q R') (eA := posGen k q R)
    (E := E k q R') (F := F k q R') (K := K k q R')
    (fun i => mapLattice_F f hroot hpair i) (fun _ => rfl)
    (fun i => mapLattice_E f hroot hpair i)
    (isRep_generators (k := k) (q := q) (R := R')).toIsPreRep adjoin_generators
    (adjoin_range_negGen k q R) (adjoin_range_cartanGen k q R') (adjoin_range_posGen k q R)
    hsn (cartanGen_zero k q R') (cartanGen_add k q R')
    (liftOfIsRep (isRep_triMod (serreDatum k q R') (posGen k q R) hsp))
    (fun i => liftOfIsRep_E _ i) (fun i => liftOfIsRep_F _ i) (fun μ => liftOfIsRep_K _ μ)
  have key : (mapLattice (k := k) (q := q) f hroot hpair).toLinearMap ∘ₗ φ.toLinearMap =
      φ'.toLinearMap ∘ₗ TensorProduct.map
        (TensorProduct.map LinearMap.id (cartanMap k q R f hroot hpair)) LinearMap.id := by
    refine TensorProduct.ext_threefold fun x y z => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply,
      TensorProduct.map_tmul, LinearMap.id_apply]
    rw [hφ, hφ', map_mul, map_mul]
    rfl
  have hm : Function.Injective (TensorProduct.map
      (TensorProduct.map (LinearMap.id : Algebra.adjoin k (Set.range (F k q R)) →ₗ[k] _)
        (cartanMap k q R f hroot hpair))
      (LinearMap.id : Algebra.adjoin k (Set.range (E k q R)) →ₗ[k] _)) :=
    TensorProduct.map_injective_of_flat_flat _ _
      (TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id
        (cartanMap_injective f hroot hpair hf))
      Function.injective_id
  have h3 : Function.Injective ((mapLattice (k := k) (q := q) f hroot hpair).toLinearMap ∘ₗ
      φ.toLinearMap) := by
    rw [key]
    exact φ'.injective.comp hm
  exact (Function.Injective.of_comp_iff' _ φ.bijective).mp h3

end Injective

section Range

open AddMonoidAlgebra

variable (k q R') in
/-- The algebra map from the quantum group of `R'` to its polynomial algebra over the quotient
of the lattice by a subgroup `H` that contains the elements `root i`: it keeps `E i` and `F i`
at `0` and places `K μ` at the class of `μ`. -/
def classHom (H : AddSubgroup Λ') (hH : ∀ i, R'.root i ∈ H) :
    Uq k q R' →ₐ[k] AddMonoidAlgebra (Uq k q R') (Λ' ⧸ H) :=
  have h0 : ∀ i, ((R'.root i : Λ') : Λ' ⧸ H) = 0 := fun i =>
    (QuotientAddGroup.eq_zero_iff _).mpr (hH i)
  lift (fun i => single 0 (E k q R' i)) (fun i => single 0 (F k q R' i))
    (fun μ => single (μ : Λ' ⧸ H) (K k q R' μ))
    (by rw [K_zero, QuotientAddGroup.mk_zero, one_def])
    (fun μ ν => by rw [single_mul_single, K_mul_K, QuotientAddGroup.mk_add])
    (fun μ i => by
      rw [single_mul_single, single_mul_single, smul_single, zero_add, add_zero, K_mul_E])
    (fun μ i => by
      rw [single_mul_single, single_mul_single, smul_single, zero_add, add_zero, K_mul_F])
    (fun i => by
      rw [single_mul_single, single_mul_single, add_zero, QuotientAddGroup.mk_neg, h0, neg_zero,
        ← single_sub, ← single_sub, smul_single, E_mul_F_sub])
    (fun i j hij => by rw [single_mul_single, single_mul_single, E_mul_F_comm hij])
    (fun i j hij => by rw [qSerre_single, qSerre_E hij, single_zero])
    (fun i j hij => by rw [qSerre_single, qSerre_F hij, single_zero])

/-- The class map keeps `E i` at `0`. -/
@[simp]
theorem classHom_E (H : AddSubgroup Λ') (hH : ∀ i, R'.root i ∈ H) (i : I) :
    classHom k q R' H hH (E k q R' i) = single 0 (E k q R' i) := by
  simp [classHom]

/-- The class map keeps `F i` at `0`. -/
@[simp]
theorem classHom_F (H : AddSubgroup Λ') (hH : ∀ i, R'.root i ∈ H) (i : I) :
    classHom k q R' H hH (F k q R' i) = single 0 (F k q R' i) := by
  simp [classHom]

/-- The class map places `K μ` at the class of `μ`. -/
@[simp]
theorem classHom_K (H : AddSubgroup Λ') (hH : ∀ i, R'.root i ∈ H) (μ : Λ') :
    classHom k q R' H hH (K k q R' μ) = single (μ : Λ' ⧸ H) (K k q R' μ) := by
  simp [classHom]

/-- A group-like generator `K_λ` of the quantum group of `R'` lies in the image of the quantum
group of `R` exactly when `λ` lies in the image of the lattice of `R`. -/
theorem K_mem_range_mapLattice_iff (lam : Λ') :
    K k q R' lam ∈ Set.range (mapLattice (k := k) (q := q) f hroot hpair) ↔
      lam ∈ Set.range f := by
  constructor
  · rintro ⟨x, hx⟩
    have hH : ∀ i, R'.root i ∈ f.range := fun i => ⟨R.root i, hroot i⟩
    have h1 : (classHom k q R' f.range hH).comp (mapLattice f hroot hpair) =
        (singleZeroAlgHom : Uq k q R' →ₐ[k] AddMonoidAlgebra (Uq k q R') (Λ' ⧸ f.range)).comp
          (mapLattice f hroot hpair) := by
      apply hom_ext
      · intro i
        simp
      · intro i
        simp
      · intro μ
        have h2 : ((f μ : Λ') : Λ' ⧸ f.range) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr ⟨μ, rfl⟩
        simp [h2]
    have h3 := DFunLike.congr_fun h1 x
    simp only [AlgHom.comp_apply, hx] at h3
    rw [classHom_K] at h3
    have h5 : ((lam : Λ') : Λ' ⧸ f.range) = 0 :=
      (single_left_inj (K_ne_zero k q R' lam)).mp h3
    exact (QuotientAddGroup.eq_zero_iff _).mp h5
  · rintro ⟨μ, rfl⟩
    exact ⟨K k q R μ, mapLattice_K f hroot hpair μ⟩

end Range

end Uq

end QuantumGroup

end
