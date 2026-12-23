import Canon.Lemmas.Links5.Proofs.FilteredBasis
import Canon.Published5.AssociatedGraded
import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# The two versions of the associated graded bialgebra

`Canon.Published5.AssociatedGraded` defines the associated graded bialgebra of a filtered bialgebra
from the source, on the sum of the factors of the filtration. The proofs work with a bialgebra that
has a basis with weights, and put the structure of the associated graded bialgebra on the space
itself: their operations are the leading parts of those of the bialgebra. The two are isomorphic.

## Main results

* `Links5.isFilteredBialgebra`, `Links5.hasFilteredCounit`: the official associated graded bialgebra
  is defined for a filtered basis of the proofs.
* `Links5.existsUnique_assocGraded_equiv`: the isomorphism of the two spaces.
* `Links5.apply_grMul`, `Links5.grMulₗ_apply`, `Links5.apply_grComul`, `Links5.grCounit_apply`: it
  carries the official operations to those of the proofs.
* `Links5.existsUnique_bialgEquiv`: the isomorphism of the two bialgebras.
-/

open TensorProduct GarsideBaxter.FiniteGeneration.Pointed

namespace Links5

open Published5

section Space

variable {k M σ : Type*} [Field k] [AddCommGroup M] [Module k M] (B : WeightedBasis k M σ)

/-- The associated graded space of the weight filtration is the space itself: exactly one linear
isomorphism carries the class of a vector in degree `n` to its part of weight `n`. -/
theorem existsUnique_assocGraded_equiv : ∃! e :
    (VectorSpaceFiltration.decreasing (weightFiltration B.basis B.weight)).AssocGraded ≃ₗ[k] M,
      ∀ n a, e (symbol _ n a) = B.part n a := by
  set F := VectorSpaceFiltration.decreasing (weightFiltration B.basis B.weight)
  let f : F.AssocGraded →ₗ[k] M := liftSymbol F (fun n => B.part n ∘ₗ (step F n).subtype)
    fun n a ha => B.part_eq_zero n.lt_succ_self ha
  have hf : ∀ n a, f (symbol F n a) = B.part n a := fun n a => liftSymbol_symbol ..
  let g : M →ₗ[k] F.AssocGraded := B.basis.constr k fun i =>
    symbol F (B.weight i) ⟨B.basis i, B.basis_mem_above le_rfl⟩
  have hg : ∀ i, g (B.basis i) = symbol F (B.weight i) ⟨B.basis i, B.basis_mem_above le_rfl⟩ :=
    fun i => B.basis.constr_basis k _ i
  have hfg : f ∘ₗ g = LinearMap.id := B.basis.ext fun i => by
    rw [LinearMap.comp_apply, hg, hf, B.part_basis, if_pos rfl]
    rfl
  have key : ∀ n a (ha : a ∈ step F n), g (B.part n a) = symbol F n ⟨a, ha⟩ := fun n a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, (hi : n ≤ B.weight i), rfl⟩ := hx
      rw [B.part_basis]
      rcases eq_or_lt_of_le hi with h | h
      · subst h
        rw [if_pos rfl, hg]
      · rw [if_neg h.ne', map_zero]
        exact ((symbol_eq_zero_iff F n ⟨B.basis i, B.basis_mem_above hi⟩).2
          (B.basis_mem_above (n := n + 1) h)).symm
    | zero =>
      rw [map_zero, map_zero]
      exact (map_zero (symbol F n)).symm
    | add x y hx hy ihx ihy =>
      rw [map_add, map_add, ihx, ihy]
      exact (map_add (symbol F n) _ _).symm
    | smul c x hx ih =>
      rw [map_smul, map_smul, ih]
      exact (map_smul (symbol F n) c _).symm
  have hgf : g ∘ₗ f = LinearMap.id := hom_ext_symbol F fun n a => by
    rw [LinearMap.comp_apply, hf, key n a a.2]
    rfl
  exact ⟨LinearEquiv.ofLinearMap f g hfg hgf, hf, fun e he => LinearEquiv.toLinearMap_injective <|
    hom_ext_symbol F fun n a => (he n a).trans (hf n a).symm⟩

end Space

variable {k A σ : Type*} [Field k] [Ring A] [Bialgebra k A] (D : FilteredBasis k A σ)

/-- The weight filtration of a filtered basis makes the bialgebra a filtered bialgebra. -/
instance isFilteredBialgebra :
    IsFilteredBialgebra (.decreasing (weightFiltration D.basis D.weight)) :=
  ((isFilteredBasis_iff_exists_filteredBasis _ _).2 ⟨D, rfl, rfl⟩).toIsFilteredBialgebra

/-- The counit of a bialgebra with a filtered basis respects the weight filtration. -/
instance hasFilteredCounit :
    Fact (HasFilteredCounit (.decreasing (weightFiltration D.basis D.weight))) := by
  refine ⟨fun a ha => ?_⟩
  refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker
    (Coalgebra.counit (R := k) (A := A)))).2 ?_ ha)
  rintro _ ⟨i, hi, rfl⟩
  exact D.counit_eq_zero i hi

open WeightedBasis in
/-- The part of weight `n` of a scalar. -/
theorem part_scalar (n : ℕ) (c : k) : (scalar k).part n c = if n = 0 then c else 0 := by
  have h : (scalar k).part n 1 = if n = 0 then 1 else 0 := by
    rw [← scalar_basis (), part_basis]
    exact if_congr eq_comm rfl rfl
  rw [← mul_one c, ← smul_eq_mul, map_smul, h, smul_ite, smul_zero]

section Operations

variable {D} {e : (VectorSpaceFiltration.decreasing (weightFiltration D.basis D.weight)).AssocGraded
  ≃ₗ[k] A} (he : ∀ n a, e (symbol _ n a) = D.part n a)

include he

/-- The official product of the associated graded space is the one of the proofs. -/
theorem apply_grMul (x y) : e ((isFilteredBialgebra D).grMul x y) = D.grMul (e x ⊗ₜ e y) := by
  induction x using symbol_induction with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero, zero_tmul, map_zero]
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hx', map_add, add_tmul, map_add]
  | symbol p a =>
    induction y using symbol_induction with
    | zero => rw [map_zero, map_zero, tmul_zero, map_zero]
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, tmul_add, map_add]
    | symbol q b =>
      rw [IsFilteredAlgebra.grMul_symbol, he, he, he]
      exact D.symbol_mul a.2 b.2

/-- The official product of the associated graded space is the one of the proofs, as a bilinear
map. -/
theorem grMulₗ_apply (x y) :
    D.grMulₗ (D.toGr (e x)) (D.toGr (e y)) = D.toGr (e ((isFilteredBialgebra D).grMul x y)) :=
  congrArg D.toGr (apply_grMul he x y).symm

/-- The official coproduct of the associated graded space is the one of the proofs. -/
theorem apply_grComul (x) : TensorProduct.map e.toLinearMap e.toLinearMap
    ((isFilteredBialgebra D).grComul x) = D.grComul (e x) := by
  induction x using symbol_induction with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | symbol n a =>
    rw [he]
    refine Eq.trans ?_ (D.isFiltered_comul.lead_part a.2).symm
    refine ((isFilteredBialgebra D).isTensorSymbol_comul n a).induction
      (P := fun x z => TensorProduct.map e.toLinearMap e.toLinearMap z =
        (D.tensor D.toWeightedBasis).part n x) ?_ ?_ ?_
    · rw [map_zero, map_zero]
    · exact fun x y z w h h' => by rw [map_add, h, h', map_add]
    · rintro p q rfl a b
      rw [map_tmul, WeightedBasis.part_tmul a.2 b.2]
      exact congrArg₂ _ (he p a) (he q b)

/-- The official counit of the associated graded space is the one of the proofs. -/
theorem grCounit_apply (x) : D.grCounit (e x) = (hasFilteredCounit D).out.grCounit x := by
  induction x using symbol_induction with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | symbol n a =>
    rw [he]
    refine (D.isFiltered_counit.lead_part a.2).trans ?_
    rw [part_scalar]
    split_ifs with hn
    · subst hn
      exact ((hasFilteredCounit D).out.grCounit_symbol_zero a).symm
    · exact ((hasFilteredCounit D).out.grCounit_symbol_of_ne hn a).symm

end Operations

/-- **The two associated graded bialgebras of a filtered basis are isomorphic**, by exactly one
isomorphism that carries classes to symbols. -/
theorem existsUnique_bialgEquiv :
    ∃! e : Gr (.decreasing (weightFiltration D.basis D.weight)) ≃ₐc[k] D.Gr,
      ∀ n a, e (toGr _ n a) = D.symbol n a := by
  set F := VectorSpaceFiltration.decreasing (weightFiltration D.basis D.weight)
  obtain ⟨e, he, -⟩ := existsUnique_assocGraded_equiv D.toWeightedBasis
  let l : Gr F ≃ₗ[k] D.Gr := e ≪≫ₗ D.toGr
  have hl : ∀ n a, l (toGr F n a) = D.symbol n a := fun n a => congrArg D.toGr (he n a)
  let f : Gr F ≃ₐ[k] D.Gr := AlgEquiv.ofLinearEquiv l
    ((hl 0 ⟨1, (isFilteredBialgebra D).one_mem⟩).trans D.symbol_zero_one) (apply_grMul he)
  refine ⟨.ofAlgEquiv f ?_ ?_, hl, fun e' he' => DFunLike.ext _ _ fun x => ?_⟩
  · exact AlgHom.ext fun x => grCounit_apply he x
  · exact AlgHom.ext fun x => apply_grComul he x
  · induction x using symbol_induction with
    | zero => exact (map_zero e').trans (map_zero l).symm
    | add x y hx hy => exact (map_add e' x y).trans ((congrArg₂ _ hx hy).trans (map_add l x y).symm)
    | symbol n a => exact (he' n a).trans (hl n a).symm

end Links5
