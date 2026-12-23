/-
The generic cokernel of the R-matrix on the product of an object and a baby Verma module.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeReduction
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrixLaws
import Canon.Lemmas.StatementNotions.GenusOne.LowestQuotient
import Canon.Lemmas.StatementNotions.GenusOne.TriangularMatrix

/-!
# The R-matrix on the product of an object and a baby Verma module

The matrix of `R₂₁ R` on an object `V` of `Rep_q(G)` acts on `V ⊗ Z` for every module `Z` of the
quantum group.  Let `Z` be the baby Verma module of a generic weight.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.exists_forall_coker`: for the eigenvalue of the
  lowest weight of `V` the cokernel is `Z`, up to torsion.
-/

open Module QuantumGroup TensorProduct ChainFactorization FurtherTheory.CharacterVariety
open QuantumGroup.Uq.latticeSpecialization (E F K monomial)

noncomputable section

namespace StatementNotions.GenusOne

/-- The matrices with entries in an algebra act on the families in a module. -/
theorem exists_entryAction {k ι A V Z B : Type*} [Field k] [Fintype ι] [CommRing A] [Algebra k A]
    [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module A Z] [Module k Z] [IsScalarTower k A Z]
    [Ring B] [Algebra k B] (b : Basis ι k V) (π : B →ₐ[k] End A Z) :
    ∃ Θ : End k V ⊗[k] B →ₐ[k] End A (ι → Z), ∀ M z i,
      Θ M z i = ∑ j, π (entriesOf M (b.coord i ∘ₗ LinearMap.applyₗ (b j))) (z j) := by
  classical
  let f : End k V ⊗[k] B →ₗ[k] End A (ι → Z) :=
    { toFun M := .pi fun i => ∑ j, π (entriesOf M (b.coord i ∘ₗ LinearMap.applyₗ (b j))) ∘ₗ .proj j
      map_add' M M' := by
        ext
        simp [Finset.sum_add_distrib]
      map_smul' c M := by
        ext
        simp [Finset.smul_sum] }
  have hf (M) (z : ι → Z) (i) : f M z i =
      ∑ j, π (entriesOf M (b.coord i ∘ₗ LinearMap.applyₗ (b j))) (z j) := by
    simp [f]
  have hf' (e : End k V) (c : B) (z : ι → Z) (i) :
      f (e ⊗ₜ c) z i = ∑ j, b.coord i (e (b j)) • π c (z j) := by
    simp [hf, entriesOf_tmul]
  refine ⟨Algebra.TensorProduct.algHomOfLinearMapTensorProduct f (fun e e' c c' => ?_) ?_, hf⟩
  · refine LinearMap.ext fun z => funext fun i => ?_
    have h (j) : b.coord i (e (e' (b j))) = ∑ l, b.coord i (e (b l)) * b.coord l (e' (b j)) := by
      conv_lhs => rw [← b.sum_repr (e' (b j))]
      simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, mul_comm]
    simp only [hf', Module.End.mul_apply, h, map_mul, Finset.sum_smul, mul_smul, map_sum,
      Finset.smul_sum, LinearMap.map_smul_of_tower]
    exact Finset.sum_comm
  · refine LinearMap.ext fun z => funext fun i => ?_
    simp [hf', Finsupp.single_apply, eq_comm]

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [Fact (G.IsFrobeniusOrder q)]
  {P : HalfRMatrix G q} {w : List I}

/-- The coproducts of `E_i` and of `F_i` with the first leg on `V`. -/
private def comulMatrix (V : FreeLusztigRep G ℂ q) : I ⊕ I →
    Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q :=
  Sum.elim
    (fun i => V.obj.ρ (RestrictedUq.E _ ℂ q i 1) ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (G.root i) +
      1 ⊗ₜ Uq.latticeSpecialization.E ℂ _ q i)
    fun i => V.obj.ρ (RestrictedUq.F _ ℂ q i 1) ⊗ₜ 1 +
      V.obj.ρ (RestrictedUq.K _ ℂ q (-G.latticeDatum.root i)) ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i

/-- **The generic cokernel of `R₂₁ R` on `V ⊗ Z`**, for the eigenvalue of the lowest weight of `V`,
is the baby Verma module `Z`, and the `b_j ⊗ v` of other weights are torsion there. -/
theorem HalfRMatrix.IsQuasi.exists_forall_coker (hP : P.IsQuasi) (D : RibbonDatum G ℂ q)
    {hC : G.cartan.IsFiniteType} {hg : Uq.IsGoodValue G.cartan q} {hw : G.cartan.IsLongestWord w}
    (V : FreeLusztigRep G ℂ q) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V.obj.V)
    {μ : Λ} {ν : ι → I →₀ ℕ}
    (hb : ∀ i, b i ∈ V.obj.weight (μ + Finsupp.linearCombination ℕ G.root (ν i))) {j₀ : ι}
    (hν : ∀ j, ν j = 0 ↔ j = j₀) :
    ∃ a : ℂ, ∀ {A Z : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [AddCommGroup Z]
      [Module A Z] [Module ℂ Z] [IsScalarTower ℂ A Z]
      (π : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End A Z) (v : Z)
      (c : Multiplicative Λ →* A) {l : ℕ} (e : Basis (Fin w.length → Fin l) A Z),
      (∀ i, π (E ℂ _ q i) v = 0) → (∀ x, π (K ℂ _ q x) v = c (.ofAdd x) • v) →
      (∀ a, e a = π (monomial G.weightDatum hC hg hw (fun r => a r, 0, 0)) v) →
      (∀ x ≠ 0, Transcendental ℂ (c (.ofAdd x))) →
      ∀ δ : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End A (ι → Z),
      (∀ i z j, δ (F ℂ _ q i) z j = ∑ j', π (entriesOf (comulMatrix V (.inr i))
        (b.coord j ∘ₗ LinearMap.applyₗ (b j'))) (z j')) →
      (∀ a, ∃ s : A, δ (monomial G.weightDatum hC hg hw (l • a, 0, 0)) = algebraMap A _ s) →
      (∀ (z₀ : Z) (z : ι → Z), (∀ i, (if i = j₀ then z₀ else 0) =
        ∑ j, π (entriesOf (P.matrix V) (b.coord i ∘ₗ LinearMap.applyₗ (b j))) (z j) -
          (a • c (.ofAdd (-(2 • μ)))) • z i) → z₀ = 0) ∧
      (∀ z' : ι → Z, ∃ s : A, s ≠ 0 ∧ ∃ (z₀ : Z) (z : ι → Z), ∀ i,
        s • (z' i - if i = j₀ then z₀ else 0) =
        ∑ j, π (entriesOf (P.matrix V) (b.coord i ∘ₗ LinearMap.applyₗ (b j))) (z j) -
          (a • c (.ofAdd (-(2 • μ)))) • z i) ∧
      ∀ j ≠ j₀, ∃ s : A, s ≠ 0 ∧ ∃ z : ι → Z, ∀ i, (if i = j then s • v else 0) =
        ∑ j', π (entriesOf (P.matrix V) (b.coord i ∘ₗ LinearMap.applyₗ (b j'))) (z j') -
          (a • c (.ofAdd (-(2 • μ)))) • z i := by
  obtain ⟨x, hx, hxF, -⟩ := hP.isRMatrix.exists_triangular b hb
  let wt (j : ι) : I →₀ ℤ := (ν j).mapRange (↑) Nat.cast_zero
  have hwt (j) : Finsupp.linearCombination ℤ G.root (wt j) =
      Finsupp.linearCombination ℕ G.root (ν j) := by
    simp [wt, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index]
  have h0 : wt j₀ = 0 := by
    simp [wt, (hν j₀).2]
  -- the entries below the diagonal are combinations of words
  have hlift (i j) : ∃ f ∈ Submodule.span ℂ {f : FreeAlgebra ℂ I | ∃ s : List I,
      (s.map fun i => Finsupp.single i (1 : ℤ)).sum = wt i - wt j ∧
        (s.map (FreeAlgebra.ι ℂ)).prod = f},
      FreeAlgebra.lift ℂ (F ℂ G.weightDatum q) f = x i j := by
    have h : x i j ∈ Submodule.map (FreeAlgebra.lift ℂ (F ℂ G.weightDatum q)).toLinearMap
        (Submodule.span ℂ {f : FreeAlgebra ℂ I | ∃ s : List I,
          (s.map fun i => Finsupp.single i (1 : ℤ)).sum = wt i - wt j ∧
            (s.map (FreeAlgebra.ι ℂ)).prod = f}) := by
      rw [Submodule.map_span]
      refine Submodule.span_mono ?_ (hxF i j)
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨_, ⟨s, G.linearCombination_root_injective ?_, rfl⟩, ?_⟩
      · rw [add_assoc, add_right_inj] at hs
        simp [map_list_sum, Function.comp_def, hwt, ← hs]
      · simp [map_list_prod, Function.comp_def]
    exact h
  choose x' hx' hx'F using hlift
  -- the lowering operators on `V`
  let r (i : I) : Matrix ι ι ℂ := .of fun a j =>
    b.coord a (V.obj.ρ (RestrictedUq.F _ ℂ q i 1) (b j))
  have hr (i a j) (h : r i a j ≠ 0) : wt a + Finsupp.single i 1 = wt j := by
    have h1 : μ + Finsupp.linearCombination ℕ G.root (ν j) - 1 • G.root i =
        μ + Finsupp.linearCombination ℕ G.root (ν a) := by
      by_contra h1
      exact h (coord_eq_zero hb h1 (V.obj.F_mem i 1 _ _ (hb j)))
    refine G.linearCombination_root_injective ?_
    rw [one_smul, add_sub_assoc, add_right_inj] at h1
    simp [hwt, ← h1]
  let κ (i : I) (j : ι) : ℂˣ := q ^ (-G.latticeDatum.root i)
    (μ + Finsupp.linearCombination ℕ G.root (ν j))
  obtain ⟨a, ha⟩ := StatementNotions.GenusOne.exists_forall_coker.{0, 0} (ht := Finsupp.degree)
    (α := fun i : I => Finsupp.single i (1 : ℤ)) (fun i => Finsupp.degree_single i 1) (wt := wt)
    (j₀ := j₀) (fun j hj => by
      have h1 : (wt j).degree = (ν j).degree := by
        simp [wt, Finsupp.degree_eq_sum]
      rw [h0, map_zero, h1]
      have h2 : (ν j).degree ≠ 0 := fun h => hj ((hν j).1 ((Finsupp.degree_eq_zero_iff _).1 h))
      omega) hr κ hx'
  refine ⟨a, fun {A Z} _ _ _ _ _ _ _ π v c l e hE hK he hc δ hδ hδs => ?_⟩
  rcases isEmpty_or_nonempty (Fin w.length → Fin l) with hl | hl
  · have : Subsingleton Z := e.repr.toEquiv.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, one_ne_zero, 0, 0, fun _ =>
      Subsingleton.elim _ _⟩, fun _ _ => ⟨1, one_ne_zero, 0, fun _ => Subsingleton.elim _ _⟩⟩
  have hlift {M : Type} [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
      (ψ : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End A M) (f : FreeAlgebra ℂ I) :
      FreeAlgebra.lift ℂ (fun i => ψ (F ℂ _ q i)) f =
        ψ (FreeAlgebra.lift ℂ (F ℂ G.weightDatum q) f) :=
    DFunLike.congr_fun (FreeAlgebra.hom_ext (f := FreeAlgebra.lift ℂ fun i => ψ (F ℂ _ q i))
      (g := ψ.comp (FreeAlgebra.lift ℂ (F ℂ G.weightDatum q))) (by ext; simp)) f
  have hu (j : Fin w.length → Fin l) : ∃ f, FreeAlgebra.lift ℂ (F ℂ G.weightDatum q) f =
      monomial G.weightDatum hC hg hw (fun r => j r, 0, 0) := by
    have h := (Uq.latticeSpecialization.adjoin_F_eq_span_monomial G.weightDatum hC hg hw).ge
      (Submodule.subset_span ⟨fun r => j r, rfl⟩)
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_range_eq_range_freeAlgebra_lift] at h
    exact h
  choose u hu using hu
  obtain ⟨Θ, hΘ⟩ := exists_entryAction b π
  have hΘF (i) : Θ (comulMatrix V (.inr i)) = δ (F ℂ _ q i) :=
    LinearMap.ext fun z => funext fun j => (hΘ _ _ _).trans (hδ i z j).symm
  have hv (y) (hy : y ∈ Ideal.span (Set.range (E ℂ G.weightDatum q))) : π y v = 0 := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hE i
    | zero => simp
    | add y y' _ _ hy hy' => rw [map_add, LinearMap.add_apply, hy, hy', add_zero]
    | smul y y' _ hy => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hy, map_zero]
  obtain ⟨h1, h2, h3⟩ := ha (A := A) (Z := Z) (J := Fin w.length → Fin l)
    (fun i => π (F ℂ _ q i)) (fun i => δ (F ℂ _ q i)) (fun i z j => by
      have hκ (j') : V.obj.ρ (RestrictedUq.K _ ℂ q (-G.latticeDatum.root i)) (b j') =
          (κ i j').val • b j' := V.obj.K_apply _ _ _ (hb j')
      simp only [hδ, comulMatrix, Sum.elim_inr, map_add, LinearMap.add_apply, entriesOf_tmul,
        LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, hκ, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (by simp [r]) ((Finset.sum_eq_single j
        (fun j' _ h => by simp [h]) (by simp)).trans (by simp [Units.smul_def]))) u (fun f => by
      simp only [hlift, hu]
      refine Uq.latticeSpecialization.exists_apply_eq_sum G.weightDatum hC hg hw hl hδs ?_
      rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
      exact ⟨f, rfl⟩) v e (fun j => by rw [he, hlift, hu])
    (fun y => c.toHomUnits (.ofAdd (-(2 • (μ + Finsupp.linearCombination ℤ G.root y)))))
    (fun j hj => by
      rw [← map_div, ← ofAdd_sub, MonoidHom.coe_toHomUnits]
      refine hc _ fun h => hj ((hν j).1 (linearCombination_root_injective G ?_))
      have : IsAddTorsionFree Λ := .of_isTorsionFree ℤ Λ
      rw [h0, map_zero, hwt, sub_eq_zero, neg_inj, add_zero] at h
      simpa using h) (Θ (P.matrix V)) (((Module.End.isUnit_iff _).1
        (((hP.isRMatrix.isLoopFamily D).isUnit (isRMatrixFamily_rFamily D) V).map Θ.toRingHom)).2)
    (fun i => by
      rw [← hΘF]
      exact (hP.commute_matrix V (.inr i)).map Θ) (fun j => funext fun i => by
      have h2 := hv _ (hx i j)
      rw [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, hK, map_smul] at h2
      rw [hΘ, Finset.sum_eq_single j (fun j' _ h => by rw [Pi.single_eq_of_ne h, map_zero])
        (by simp), Pi.single_eq_same, sub_eq_zero.1 h2, hlift, hx'F, hwt]
      rfl)
  have hL (z : ι → Z) (i) : (Θ (P.matrix V) - a • (c.toHomUnits (.ofAdd (-(2 • (μ +
      Finsupp.linearCombination ℤ G.root (wt j₀)))))).val • 1) z i =
        ∑ j, π (entriesOf (P.matrix V) (b.coord i ∘ₗ LinearMap.applyₗ (b j))) (z j) -
          (a • c (.ofAdd (-(2 • μ)))) • z i := by
    rw [h0, map_zero, add_zero, LinearMap.sub_apply, Pi.sub_apply, hΘ, smul_assoc]
    rfl
  refine ⟨fun z₀ z h => h1 z₀ ⟨z, funext fun i => ?_⟩, fun z' => ?_, fun j hj => ?_⟩
  · rw [hL, ← h, Pi.single_apply]
  · obtain ⟨s, hs, z₀, z, h⟩ := h2 z'
    refine ⟨s, hs, z₀, z, fun i => ?_⟩
    rw [← hL, h, Pi.smul_apply, Pi.sub_apply, Pi.single_apply]
  · obtain ⟨s, hs, z, h⟩ := h3 j hj
    refine ⟨s, hs, z, fun i => ?_⟩
    rw [← hL, h, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]

end StatementNotions.GenusOne

end
