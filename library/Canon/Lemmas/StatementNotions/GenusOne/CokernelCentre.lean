/-
The centre of the quantum group on the generic cokernel of the R-matrix.
-/
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrixLaws
import Canon.Lemmas.StatementNotions.GenusOne.HighestTrace
import Canon.Lemmas.StatementNotions.GenusOne.QuantumConnection
import Canon.Lemmas.StatementNotions.GenusOne.VermaCokernel

/-!
# The Harish-Chandra centre on the generic cokernel

The matrix of `R₂₁ R` on an object `V` of `Rep_q(G)` acts on `V ⊗ Z`, for a baby Verma module `Z` of
a generic weight.  Its cokernel at the eigenvalue of the lowest weight of `V` is `Z` up to torsion,
with a highest vector of another weight.  The quantum group acts on it by the coproduct, and its
Harish-Chandra centre by one character.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.exists_smul_centre_sub`
-/

open ChainFactorization Module QuantumGroup
open FurtherNotions.QuantumGroup.ReductiveDatum
open Multiplicative (ofAdd)
open QuantumGroup.Uq.latticeSpecialization (E F K monomial)
open StatementNotions.SmallHopf (quantumTrace)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [Fact (G.IsFrobeniusOrder q)]
  {P : HalfRMatrix G q} {w : List I}

omit [DecidableEq I] in
/-- The coproduct of `K_x` with the first leg on an object. -/
private theorem firstLeg_K (D : RibbonDatum G ℂ q) (V : FreeLusztigRep G ℂ q) (x : Λ) :
    firstLeg (weightAction D V.obj) (K ℂ _ q x) =
      weightAction D V.obj (K ℂ _ q x) ⊗ₜ K ℂ _ q x := by
  rw [firstLeg, AlgHom.comp_apply, comulAlgHom_K]
  simp

omit [DecidableEq I] in
/-- The matrix of `R₂₁ R` commutes with the coproducts. -/
private theorem commute_firstLeg (hP : P.IsQuasi) (D : RibbonDatum G ℂ q)
    (V : FreeLusztigRep G ℂ q) (u) :
    P.matrix V * firstLeg (weightAction D V.obj) u =
      firstLeg (weightAction D V.obj) u * P.matrix V := by
  obtain ⟨hE, hF, -, -⟩ := firstLeg_weightAction D V
  have h (x : I ⊕ I) := hP.commute_matrix V x
  refine mul_eq_of_generators (φ := firstLeg (weightAction D V.obj)) (fun i => ?_) (fun i => ?_)
    (fun x => ?_) u
  · rw [hE]
    exact h (.inl i)
  · rw [hF]
    exact h (.inr i)
  · rw [firstLeg_K]
    exact (P.commute_upperMatrix D V x).mul_left (P.commute_lowerMatrix D V x)

/-- **The centre on the generic cokernel of `R₂₁ R`** on `V ⊗ Z`: the invariant functions act by
their values at one point. -/
theorem HalfRMatrix.IsQuasi.exists_smul_centre_sub (hP : P.IsQuasi) (D : RibbonDatum G ℂ q)
    {hC : G.cartan.IsFiniteType} {hg : Uq.IsGoodValue G.cartan q} {hw : G.cartan.IsLongestWord w}
    -- the object
    (V : FreeLusztigRep G ℂ q) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V.obj.V)
    {μ : Λ} {ν : ι → I →₀ ℕ}
    (hb : ∀ i, b i ∈ V.obj.weight (μ + Finsupp.linearCombination ℕ G.root (ν i))) {j₀ : ι}
    (hν : ∀ j, ν j = 0 ↔ j = j₀)
    -- the baby Verma module
    {A Z : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [AddCommGroup Z] [Module A Z] [Module ℂ Z]
    [IsScalarTower ℂ A Z] {π : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End A Z} {v : Z}
    {c : Multiplicative Λ →* A} {l : ℕ} {e : Basis (Fin w.length → Fin l) A Z}
    (hE : ∀ i, π (E ℂ _ q i) v = 0) (hK : ∀ x, π (K ℂ _ q x) v = c (ofAdd x) • v)
    (he : ∀ a, e a = π (monomial G.weightDatum hC hg hw (fun r => a r, 0, 0)) v)
    -- the cokernel is `Z`, up to torsion
    {t : A} (h₂ : ∀ z' : ι → Z, ∃ s : A, s ≠ 0 ∧ ∃ (z₀ : Z) (z : ι → Z), ∀ i,
      s • (z' i - if i = j₀ then z₀ else 0) =
        ∑ j, π (basisMatrix b (P.matrix V) i j) (z j) - t • z i)
    (h₃ : ∀ j ≠ j₀, ∃ s : A, s ≠ 0 ∧ ∃ z : ι → Z, ∀ i, (if i = j then s • v else 0) =
      ∑ j', π (basisMatrix b (P.matrix V) i j') (z j') - t • z i)
    -- the centre
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    {h : torusInvariants ℂ W →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V (f : torusInvariants ℂ W), (f : AddMonoidAlgebra ℂ Λ) = repCharacter V →
      h f = entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    (hhc : ∀ f u, h f * u = u * h f)
    {d : Multiplicative Λ →* A} (hd : ∀ x, d (ofAdd x) = algebraMap ℂ A
      ((q ^ (-G.twoRhoCoweight x) * D.bicharacter (-(2 • x)) μ : ℂˣ) : ℂ) * c (ofAdd (-(2 • x))))
    (f : torusInvariants ℂ W) (m : ι → Z) : ∃ s : A, s ≠ 0 ∧ ∃ z : ι → Z, ∀ i,
      s • (∑ j, π (basisMatrix b (firstLeg (weightAction D V.obj) (h f)) i j) (m j) -
        AddMonoidAlgebra.lift ℂ A Λ d f • m i) =
          ∑ j, π (basisMatrix b (P.matrix V) i j) (z j) - t • z i := by
  subst hW
  obtain ⟨Θ, hΘ⟩ := exists_entryAction b π
  simp only [← basisMatrix_apply] at hΘ
  have hΘ' (a : End ℂ V.obj.V) (u) (z : Z) :
      Θ (a ⊗ₜ u) (Pi.single j₀ z) = fun i => b.coord i (a (b j₀)) • π u z := funext fun i => by
    rw [hΘ, Finset.sum_eq_single j₀ (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
      (by simp), Pi.single_eq_same, basisMatrix_apply, entriesOf_tmul]
    simp
  let Δ := Θ.comp (firstLeg (weightAction D V.obj))
  obtain ⟨hΔE, hΔF, -, -⟩ := firstLeg_weightAction D V
  -- the submodule of the torsion of the cokernel
  let L : End A (ι → Z) := Θ (P.matrix V) - t • 1
  have hL (z : ι → Z) (i) : L z i = ∑ j, π (basisMatrix b (P.matrix V) i j) (z j) - t • z i :=
    congrArg (· - _) (hΘ _ _ _)
  have hLΔ (u) : Commute L (Δ u) :=
    (Commute.map (commute_firstLeg hP D V u) Θ).sub_left ((Commute.one_left (Δ u)).smul_left t)
  let T : Submodule A (ι → Z) :=
    { carrier := {m | ∃ s : A, s ≠ 0 ∧ ∃ z, s • m = L z}
      zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
      add_mem' := fun {m m'} ⟨s, hs, z, h⟩ ⟨s', hs', z', h'⟩ =>
        ⟨s * s', mul_ne_zero hs hs', s' • z + s • z', by
          rw [map_add, map_smul, map_smul, ← h, ← h', smul_add, smul_smul, smul_smul, mul_comm s']⟩
      smul_mem' := fun a m ⟨s, hs, z, h⟩ => ⟨s, hs, a • z, by rw [map_smul, ← h, smul_comm]⟩ }
  have hT (u) : T ≤ T.comap (Δ u) := fun m ⟨s, hs, z, h⟩ =>
    ⟨s, hs, Δ u z, by
      rw [← map_smul, h]
      exact (LinearMap.congr_fun (hLΔ u).eq z).symm⟩
  suffices Δ (h f) m - AddMonoidAlgebra.lift ℂ A Λ d f • m ∈ T by
    obtain ⟨s, hs, z, h⟩ := this
    refine ⟨s, hs, z, fun i => ?_⟩
    rw [← hL, ← h, ← hΘ]
    rfl
  let π' : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End A ((ι → Z) ⧸ T) :=
    { toFun u := T.mapQ T (Δ u) (hT u)
      map_one' := by ext; simp
      map_mul' u u' := by ext; simp
      map_zero' := by ext; simp
      map_add' u u' := by ext; simp
      commutes' r := by ext; simp }
  -- the highest vector
  have hE' (i) : π' (E ℂ _ q i) (T.mkQ (Pi.single j₀ v)) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero T).2 ?_
    change Θ (firstLeg _ _) _ ∈ T
    rw [hΔE]
    change Θ (_ + _) _ ∈ T
    rw [map_add, LinearMap.add_apply, hΘ', hΘ', hE, hK,
      ← Finset.univ_sum_single (_ + _)]
    refine sum_mem fun j _ => ?_
    rw [Pi.add_apply, smul_zero, add_zero]
    by_cases hj : j = j₀
    · rw [coord_eq_zero hb (fun h => ?_) (V.obj.E_mem i 1 _ _ (hb j₀)), zero_smul, Pi.single_zero]
      · exact T.zero_mem
      · simpa [G.coroot_root, G.cartan.cartan_diag] using
          congrArg (G.coroot i) (add_eq_left.1 (h.trans (by rw [hj])))
    · obtain ⟨s, hs, z, h⟩ := h₃ j hj
      have h1 : Pi.single j v ∈ T := ⟨s, hs, z, funext fun i => by
        rw [hL, ← h, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]⟩
      rw [Pi.single_smul, Pi.single_smul]
      exact T.smul_of_tower_mem _ (T.smul_mem _ h1)
  let c' : Multiplicative Λ →* A :=
    { toFun x := algebraMap ℂ A (D.bicharacter x.toAdd μ : ℂˣ) * c x
      map_one' := by simp [RibbonDatum.bicharacter]
      map_mul' x y := by simp [(bicharacter_add D _ _ _).1, mul_mul_mul_comm] }
  have hK' (x) : π' (K ℂ _ q x) (T.mkQ (Pi.single j₀ v)) =
      c' (ofAdd x) • T.mkQ (Pi.single j₀ v) := by
    refine congrArg T.mkQ (?_ : Θ (firstLeg _ _) _ = _)
    rw [firstLeg_K, hΘ', hK]
    funext i
    rw [weightAction_K, V.obj.scale_apply_of_mem _ (hb j₀), (hν j₀).2 rfl, map_zero, add_zero]
    simp [c', Finsupp.single_apply, Pi.single_apply, eq_comm, mul_smul]
  have hF (i) (z : Z) : ∃ κ : ℂˣ, Δ (F ℂ _ q i) (Pi.single j₀ z) =
      κ.val • Pi.single j₀ (π (F ℂ _ q i) z) := by
    refine ⟨q ^ (-G.latticeDatum.root i) μ, ?_⟩
    change Θ (firstLeg _ _) _ = _
    rw [hΔF]
    change Θ (_ + _) _ = _
    rw [map_add, LinearMap.add_apply, hΘ', hΘ',
      V.obj.K_apply _ _ _ (hb j₀), (hν j₀).2 rfl, map_zero, add_zero]
    funext j
    rw [Pi.add_apply, coord_eq_zero hb (fun h => ?_) (V.obj.F_mem i 1 _ _ (hb j₀)), zero_smul,
      zero_add]
    · simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    · rw [(hν j₀).2 rfl, map_zero, add_zero, sub_eq_add_neg, add_right_inj] at h
      have h1 := linearCombination_root_injective G (a₁ := ν j + Finsupp.single i 1) (a₂ := 0) (by
        rw [map_add, Finsupp.linearCombination_single, ← h, neg_add_cancel, map_zero])
      simpa using congrArg (· i) h1
  -- the values of the characters
  have hval (f) : π' (h f) (T.mkQ (Pi.single j₀ v)) =
      AddMonoidAlgebra.lift ℂ A Λ d f • T.mkQ (Pi.single j₀ v) := by
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (mem_span_repCharacter q (mem_torusInvariants_iff.1 f.2))
    have h1 : f = a.sum fun V r => r • ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ :=
      Subtype.ext (by rw [← ha]; simp [Finsupp.sum])
    have h2 (V' : FreeLusztigRep G ℂ q) :
        π' (h ⟨repCharacter V', repCharacter_mem_torusInvariants V'⟩) (T.mkQ (Pi.single j₀ v)) =
          AddMonoidAlgebra.lift ℂ A Λ d (repCharacter V') • T.mkQ (Pi.single j₀ v) := by
      rw [hh V' _ rfl, hP.isRMatrix.apply_quantumTrace_matrix hE' hK', AddMonoidAlgebra.lift_apply,
        finsum_eq_sum_of_support_subset (s := (repCharacter V').coeff.support) _ fun x hx => ?_]
      · refine congrArg (· • _) (Finset.sum_congr rfl fun x _ => ?_)
        beta_reduce
        rw [hd, coeff_repCharacter, Algebra.smul_def]
        simp [c', mul_assoc]
      · rw [Finset.mem_coe, Finsupp.mem_support_iff, coeff_repCharacter]
        intro h0
        rw [Function.mem_support, h0, zero_mul, map_zero, zero_mul] at hx
        exact hx rfl
    rw [h1]
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h2,
      AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, Finset.sum_smul, smul_assoc]
  -- the rest of the module
  have hN (f) (m : ι → Z) : π' (h f) (T.mkQ m) = AddMonoidAlgebra.lift ℂ A Λ d f • T.mkQ m := by
    let g := T.mkQ ∘ₗ LinearMap.single A (fun _ => Z) j₀
    let S := LinearMap.eqLocus (π' (h f) ∘ₗ g) (AddMonoidAlgebra.lift ℂ A Λ d f • g)
    have hS (y) (hy : y ∈ Algebra.adjoin ℂ (Set.range (F ℂ G.weightDatum q))) :
        ∀ z ∈ S, π y z ∈ S := by
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        intro z (hz : π' (h f) (g z) = AddMonoidAlgebra.lift ℂ A Λ d f • g z)
        obtain ⟨κ, hκ⟩ := hF i z
        have h1 : π' (F ℂ _ q i) (g z) = κ.val • g (π (F ℂ _ q i) z) := congrArg T.mkQ hκ
        have h2 : κ.val • π' (h f) (g (π (F ℂ _ q i) z)) =
            κ.val • AddMonoidAlgebra.lift ℂ A Λ d f • g (π (F ℂ _ q i) z) := by
          rw [← LinearMap.map_smul_of_tower, ← h1, ← Module.End.mul_apply, ← map_mul, hhc, map_mul,
            Module.End.mul_apply, hz, map_smul, h1, smul_comm]
        exact smul_right_injective _ κ.ne_zero h2
      | algebraMap r => exact fun z hz => by simpa using S.smul_of_tower_mem r hz
      | add y y' _ _ hy hy' => exact fun z hz => by simpa using S.add_mem (hy z hz) (hy' z hz)
      | mul y y' _ _ hy hy' => exact fun z hz => by simpa using hy _ (hy' z hz)
    have hS' : S = ⊤ := by
      rw [← top_le_iff, ← e.span_eq, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      rw [he]
      exact hS _ ((Uq.latticeSpecialization.adjoin_F_eq_span_monomial G.weightDatum hC hg hw).ge
        (Submodule.subset_span ⟨fun r => a r, rfl⟩)) v (hval f)
    obtain ⟨s, hs, z₀, z, h⟩ := h₂ m
    have h1 : T.mkQ m = g z₀ := (Submodule.Quotient.eq T).2 ⟨s, hs, z, funext fun i => by
      rw [hL, ← h, Pi.smul_apply, Pi.sub_apply, ← Pi.single_apply]
      rfl⟩
    rw [h1]
    exact hS'.ge trivial
  have h1 := hN f m
  rw [← sub_eq_zero, ← map_smul] at h1
  exact (Submodule.Quotient.mk_eq_zero T).1 h1

end StatementNotions.GenusOne
