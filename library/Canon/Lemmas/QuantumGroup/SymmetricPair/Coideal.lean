/-
Admissible pairs give right coideal subalgebras.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.CoidealComm

/-!
# The coideal property for admissible pairs

For an admissible pair `(X, τ)`, a longest word `w` in `X` and a parameter transcendental over
`ℚ`:

* every `derR j`, `j ∈ X`, kills `T_w (E_i)`, `i ∉ X` (`Uq.derRU_braidImageE_eq_zero`);
* `T_w (E_i)` lies in `U⁺U⁰` (`Uq.braidImageE_mem_borelPart`);
* `B_{c,s}` is a right coideal subalgebra (`Uq.isRightCoideal_of_isAdmissiblePair`).
-/

open scoped TensorProduct

namespace QuantumGroup.Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {σ : RatFunc ℚ →+* k} {X : Set I} {τ : Equiv.Perm I} {w : List I}

/-- `derR j`, `j ∈ X`, kills `T_(w_X) (E_i)` for `i` outside `X`. -/
theorem derRU_braidImageE_eq_zero (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hw : C.IsLongestWordIn X w) {i j : I} (hi : i ∉ X) (hj : j ∈ X) :
    derRU q (RootDatum.rootLattice C) j (braidImageE k q C w i) = 0 := by
  have hq := pow_ne_one_of_map_X hσ
  obtain ⟨v, hv⟩ := hw.exists_cons hj
  rw [braidImageE_eq_of_isLongestWordIn hσ hC hw hv i]
  have h := derRU_braidImageE_cons (k := k) hC hq (hv.isReducedWord_append_singleton hi)
  exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2

/-- `T_(w_X) (E_i)` lies in `U⁺U⁰` for `i` outside `X`. -/
theorem braidImageE_mem_borelPart (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hw : C.IsLongestWordIn X w) {i : I} (hi : i ∉ X) :
    braidImageE k q C w i ∈ borelPart k q C := by
  have hq := pow_ne_one_of_map_X hσ
  have h := (braidImageE_mem_posSub_and_gradedPart (k := k) hC hq
    (hw.isReducedWord_append_singleton hi)).1
  rw [posSub_eq_posPart] at h
  exact Algebra.adjoin_mono Set.subset_union_left h

variable {c s : {i // i ∉ X} → k}

/-- The coproduct of `B_i` for an admissible pair. -/
theorem comulOp_coidealGen_sub_mem_of_isAdmissiblePair (hσ : σ RatFunc.X = q)
    (hC : C.IsFiniteType) (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) (i : I) :
    comulOp k q (RootDatum.rootLattice C) (coidealGen k q C X τ w c s i) -
        coidealGen k q C X τ w c s i ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ∈
      AlgHom.range (Algebra.TensorProduct.map (Subalgebra.val (thetaPositive k q C X τ w))
        (AlgHom.id k (Uq k q (RootDatum.rootLattice C)))) :=
  comulOp_coidealGen_sub_mem hC (pow_ne_one_of_map_X hσ) hadm.apply_mem_iff
    (fun _ hj => hadm.thetaWord_single_of_mem hw hj) (hadm.thetaWord_thetaWord hw) hw.1
    (fun _ hi => hw.isReducedWord_append_singleton hi)
    (fun _ hi _ hj => derRU_braidImageE_eq_zero hσ hC hw hi hj) i

/-- **`B_{c,s}` is a right coideal subalgebra** for an admissible pair; the
involution need not preserve the symmetrizers. -/
theorem isRightCoideal_of_isAdmissiblePair (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hadm : C.IsAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) :
    @Bialgebra.IsRightCoideal k _ _ _ (bialgebraCop k q (RootDatum.rootLattice C))
      (wordSubalgebra k q C X τ w c s) :=
  wordSubalgebra_isRightCoideal hC (pow_ne_one_of_map_X hσ) hadm.apply_mem_iff
    (fun _ hj => hadm.thetaWord_single_of_mem hw hj) (hadm.thetaWord_thetaWord hw) hw.1
    (fun _ hi => hw.isReducedWord_append_singleton hi)
    fun _ hi _ hj => derRU_braidImageE_eq_zero hσ hC hw hi hj

/-- `T_(w_X) (E_(τ i)) K_i⁻¹` commutes with `E_j`, `j ∈ X`, for an admissible pair. -/
theorem commute_E_braidImageE_mul_K_of_isAdmissiblePair (hσ : σ RatFunc.X = q)
    (hC : C.IsFiniteType) (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    {i j : I} (hi : i ∉ X) (hj : j ∈ X) :
    Commute (E k q (RootDatum.rootLattice C) j)
      (braidImageE k q C w (τ i) *
        K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) :=
  commute_E_braidImageE_mul_K hC (pow_ne_one_of_map_X hσ) hadm.isFormAutomorphism
    hadm.involutive hadm.apply_mem_iff (fun a ha => hadm.wordProd_single w hw a ha)
    (fun _ ha => braidWord_F_of_mem hσ hC (pow_ne_one_of_map_X hσ) hadm hw ha) hi hj

/-- `B_i P_Θ ⊆ P_Θ B_i + P_Θ` for an admissible pair and admissible parameters. -/
theorem coidealGen_mul_mem_of_isAdmissiblePair (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hcs : C.IsWordAdmissibleParameters X τ w c s) (i : I)
    {a : Uq k q (RootDatum.rootLattice C)} (ha : a ∈ thetaPositive k q C X τ w) :
    ∃ a₁ ∈ thetaPositive k q C X τ w, ∃ a₀ ∈ thetaPositive k q C X τ w,
      coidealGen k q C X τ w c s i * a = a₁ * coidealGen k q C X τ w c s i + a₀ :=
  coidealGen_mul_mem hC (pow_ne_one_of_map_X hσ) hadm.isFormAutomorphism hadm.involutive
    hadm.apply_mem_iff (fun _ hj => hadm.thetaWord_single_of_mem hw hj) hw.1
    hw.wordProd_wordProd
    (fun _ ha => braidWord_F_of_mem hσ hC (pow_ne_one_of_map_X hσ) hadm hw ha)
    (fun j hj => (hcs.2.2 j hj).1) i ha

end QuantumGroup.Uq
