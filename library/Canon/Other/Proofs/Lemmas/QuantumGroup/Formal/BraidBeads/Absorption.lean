import Canon.Other.Proofs.Lemmas.Braid.Plat.Absorption
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BraidBeads.Hexagon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BraidBeads.PairCancel
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.BlockMerge
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Braiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.CapPairs

/-!
# The beads of a loop round a cap or a cup are absorbed

By the hexagons the beads of a strand taken round two neighbours are a comultiplied element on
these two and an element on the strand; at the two ends of a maximum or of a minimum the
comultiplied element becomes its counit, and the counit of the R-matrix is `1`. So the value of a
plat depends on a pure braid only up to such loops.

## Main statements

* `Canon.FormalQuantumGroup.capPairs_braidValue_mul_pairLoop`: loops round the maxima.
* `Canon.FormalQuantumGroup.apply_capPairs_braidValue_mul_pairLoop`: loops round the minima.
* `Canon.FormalQuantumGroup.apply_capPairs_braidValue_mem`,
  `blockMerge_capPairs_braidValue_mem`: reduction to commutators.
-/

open scoped TensorProduct commutatorElement
open PowerSeries Canon.BraidGroup

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*}

section Placing

variable {a : I → I → ℤ} {d : I → kˣ} {m n : ℕ}

/-- Placing renames the legs of a support. -/
theorem rootPlace_mem_legSupp_map (σ : Fin m ↪ Fin n) {S : Finset (Fin m)} {x : RootPower a d m}
    (hx : x ∈ legSupp a d S) : rootPlace a d σ x ∈ legSupp a d (S.map σ) := by
  obtain ⟨u, hu, rfl⟩ := mem_legSupp.1 hx
  refine mem_legSupp.2 ⟨_, fun j ↦ ?_, (rootPlace_rootMk σ u).symm⟩
  rw [mapAlgHom_apply, coeff_map]
  have hle : LegMerge.legSubalgebra k (Free I k) S ≤
      (LegMerge.legSubalgebra k (Free I k) (S.map σ)).comap (placeLegs σ) := by
    refine Algebra.adjoin_le ?_
    simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
    intro i hi y
    show placeLegs (k := k) (A := Free I k) σ (LegMerge.inLeg i y) ∈
      LegMerge.legSubalgebra k (Free I k) (S.map σ)
    rw [show placeLegs (k := k) (A := Free I k) σ (LegMerge.inLeg i y) = LegMerge.inLeg (σ i) y from
      tensorPowerLift_single _ _ i y]
    exact LegMerge.inLeg_mem (Finset.mem_map_of_mem σ hi) y
  exact hle (hu j)

end Placing

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ} {w : List I}
  (h : IsStandardData D d w) {n N M m : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- Projecting to one leg after exchanging the legs is projecting to the other. -/
theorem rootProject_swap (x : RootPower D.a d 2) :
    rootProject D.a d (singleLeg (1 : Fin 2))
        (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) x) =
      rootProject D.a d (singleLeg (0 : Fin 2)) x := by
  have key : (rootProject D.a d (singleLeg (1 : Fin 2))).comp
      (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))) =
        rootProject D.a d (singleLeg (0 : Fin 2)) := by
    refine rootPower_algHom_ext fun i y ↦ ?_
    obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) y
    rw [AlgHom.comp_apply]
    change rootProject D.a d (singleLeg (1 : Fin 2))
        (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
          (rootLeg D.a d i (FormalQuantumGroup.mk D.a d u))) =
      rootProject D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d i (FormalQuantumGroup.mk D.a d u))
    rw [rootPlace_rootLeg]
    have e : ∀ j : Fin 2, rootLeg D.a d j (FormalQuantumGroup.mk D.a d u) =
        rootPlace D.a d (singleLeg j) (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d u)) :=
      fun j ↦ by rw [rootPlace_rootLeg, show (singleLeg j) (0 : Fin 1) = j from rfl]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [pairLeg_zero]
      exact ((congrArg (rootProject D.a d (singleLeg (1 : Fin 2))) (e 1)).trans
        (rootProject_rootPlace _ _)).trans
          ((congrArg (rootProject D.a d (singleLeg (0 : Fin 2))) (e 0)).trans
            (rootProject_rootPlace _ _)).symm
    · rw [pairLeg_one]
      exact (rootProject_rootLeg_of_forall_ne (singleLeg (1 : Fin 2))
        (fun i ↦ by simp [singleLeg]) u).trans
          (rootProject_rootLeg_of_forall_ne (singleLeg (0 : Fin 2))
            (fun i ↦ by simp [singleLeg]) u).symm
  exact DFunLike.congr_fun key x

/-- The counit in either leg takes the R-matrix to `1`. -/
theorem rootProject_rootRMatrix (j : Fin 2) :
    rootProject D.a d (singleLeg j) (rootRMatrix h : RootPower D.a d 2) = 1 := by
  have he := (isStandardRMatrix_rMatrixSeries h).sub_mem
    (isUniversalR_universalRMatrix h.isFiniteType (symmetrizes_scaling h) h.isLongestWord)
  rw [coe_rootRMatrix, rootMk_squareParameter_eq he, rootProject_rootMk,
    HAdic.mapAlgHom_squareParameter]
  have e : ∃ l : Fin 2, projectLegs k I (singleLeg j) = HAdic.counitLeg (counit I k) l := by
    refine ⟨if j = 0 then 1 else 0, PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_⟩
    simp only [AlgHom.comp_apply]
    rw [projectLegs_single, HAdic.counitLeg, tensorPowerLift_single]
    fin_cases j <;> fin_cases i <;>
      simp [projectLeg, singleLeg, Fin.insertNth, Fin.succAboveCases,
        Subsingleton.elim _ (0 : Fin 1)]
  obtain ⟨l, hl⟩ := e
  rw [hl, counit_universalRMatrix, map_one, map_one]

/-- The two clasps project to `1`. -/
theorem rootProject_clasp :
    rootProject D.a d (singleLeg 1) ((rootRMatrix h : RootPower D.a d 2) *
        rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) (rootRMatrix h)) = 1 ∧
      rootProject D.a d (singleLeg 1)
        (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) (rootRMatrix h) *
          (rootRMatrix h : RootPower D.a d 2)) = 1 := by
  simp [rootProject_swap, rootProject_rootRMatrix]

section Cancel

variable {σ : Fin N → Fin M} {side : Fin N → Bool}
  (hinj : ∀ i j, i ≠ j → σ i ≠ σ j ∨ side i ≠ side j)
  {A B K : Fin N} (hAB : A ≠ B) (hAK : A ≠ K) (hBK : B ≠ K) {S : Finset (Fin N)}
  (hA : A ∉ S) (hB : B ∉ S) (hK : K ∈ S) {U : (RootPower D.a d N)ˣ}
  (hU : (U : RootPower D.a d N) ∈ legSupp D.a d S)
  (hU' : (↑U⁻¹ : RootPower D.a d N) ∈ legSupp D.a d S)

/-- Three legs in the order of a pair and a further one. -/
def tripleLeg : Fin 3 ↪ Fin N :=
  ⟨![A, B, K], fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hAB, hAK, hBK, hAB.symm, hAK.symm, hBK.symm]⟩

include hA hB hK hU hU' in
omit [Fintype I] [DecidableEq I] in
/-- A conjugate of a comultiplied element with a further leg, split. -/
theorem conj_rootComulFirst_eq (x y : RootPower D.a d 1) :
    ∃ r : PowerSeries k, (∀ M, rootCounit D.a d M x = algebraMap (PowerSeries k) _ r) ∧
      ∃ Q : RootPower D.a d N,
        Commute Q (rootPlace D.a d (pairLeg hAB) (h.rootComul x)) ∧
        (U : RootPower D.a d N) * rootPlace D.a d (tripleLeg hAB hAK hBK) (h.rootComulFirst
          (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y)) * ↑U⁻¹ =
            Q * rootPlace D.a d (pairLeg hAB) (h.rootComul x) ∧
        (U : RootPower D.a d N) * rootPlace D.a d (singleLeg K)
          (rootProject D.a d (singleLeg (1 : Fin 2))
            (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y)) * ↑U⁻¹ =
            r • Q := by
  obtain ⟨r, hr⟩ := exists_rootCounit_eq (a := D.a) (d := d) x
  set P := rootPlace D.a d (pairLeg hAB) (h.rootComul x)
  set Q := (U : RootPower D.a d N) * rootPlace D.a d (singleLeg K) y * ↑U⁻¹
  have hP : P ∈ legSupp D.a d {A, B} := legSupp_mono (fun z hz ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    fin_cases i <;> simp) (rootPlace_mem_legSupp _ _)
  have hγ : rootPlace D.a d (singleLeg K) y ∈ legSupp D.a d S := legSupp_mono (fun z hz ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact hK) (rootPlace_mem_legSupp _ _)
  have hdis : Disjoint ({A, B} : Finset (Fin N)) S := by
    simp [Finset.disjoint_left, hA, hB]
  have hQ : Q ∈ legSupp D.a d S := mul_mem (mul_mem hU hγ) hU'
  refine ⟨r, hr, Q, (commute_of_mem_legSupp hdis hP hQ).symm, ?_, ?_⟩
  · have e₀ : (pairLeg (show (0 : Fin 3) ≠ 1 by decide)).trans (tripleLeg hAB hAK hBK) =
        pairLeg hAB := Function.Embedding.ext fun i ↦ by fin_cases i <;> rfl
    have e₂ : (singleLeg (2 : Fin 3)).trans (tripleLeg hAB hAK hBK) = singleLeg K :=
      Function.Embedding.ext fun _ ↦ rfl
    rw [map_mul, rootComulFirst_singleLeg_zero, rootComulFirst_singleLeg_one, map_mul,
      rootPlace_rootPlace, rootPlace_rootPlace, e₀, e₂]
    calc (U : RootPower D.a d N) * (P * rootPlace D.a d (singleLeg K) y) * ↑U⁻¹
        = P * Q := by
          rw [← mul_assoc (U : RootPower D.a d N), ← (commute_of_mem_legSupp hdis hP hU).eq]
          simp only [Q, mul_assoc]
      _ = Q * P := (commute_of_mem_legSupp hdis hP hQ).eq
  · have e : rootProject D.a d (singleLeg (1 : Fin 2)) (rootPlace D.a d (singleLeg 0) x) =
        rootCounit D.a d 1 x :=
      DFunLike.congr_fun (rootPower_algHom_ext
        (φ := (rootProject D.a d (singleLeg (1 : Fin 2))).comp (rootPlace D.a d (singleLeg 0)))
        (ψ := rootCounit D.a d 1) fun i z ↦ by
          obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) z
          obtain rfl : i = 0 := Subsingleton.elim i 0
          change rootProject D.a d (singleLeg (1 : Fin 2)) (rootPlace D.a d (singleLeg 0)
              (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d u))) =
            rootCounit D.a d 1 (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d u))
          rw [rootPlace_rootLeg, rootProject_rootLeg_of_forall_ne _ (fun i ↦ by simp [singleLeg]),
            rootCounit_rootLeg]) x
    rw [map_mul (rootProject D.a d (singleLeg 1)), e, hr 1, rootProject_rootPlace,
      ← Algebra.smul_def, map_smul, mul_smul_comm, smul_mul_assoc]

include hA hB hK hU hU' in
/-- A conjugated loop at a maximum. -/
theorem legAction_conj_cap (hsA : side A = false) (hsB : side B = true) (hσ : σ A = σ B)
    (z : RootPower D.a d 2) (hz : rootProject D.a d (singleLeg 1) z = 1) :
    legAction h hinj ((U : RootPower D.a d N) *
      rootPlace D.a d (tripleLeg hAB hAK hBK) (h.rootComulFirst z) * ↑U⁻¹) 1 = 1 := by
  have key : ((legAction h hinj).toLinearMap.flip 1) ∘ₗ LinearMap.mulRight (PowerSeries k)
        (↑U⁻¹ : RootPower D.a d N) ∘ₗ LinearMap.mulLeft (PowerSeries k) (U : RootPower D.a d N) ∘ₗ
      (rootPlace D.a d (tripleLeg hAB hAK hBK)).toLinearMap ∘ₗ h.rootComulFirst.toLinearMap =
    ((legAction h hinj).toLinearMap.flip 1) ∘ₗ LinearMap.mulRight (PowerSeries k)
        (↑U⁻¹ : RootPower D.a d N) ∘ₗ LinearMap.mulLeft (PowerSeries k) (U : RootPower D.a d N) ∘ₗ
      (rootPlace D.a d (singleLeg K)).toLinearMap ∘ₗ
        (rootProject D.a d (singleLeg (1 : Fin 2))).toLinearMap := by
    refine linearMap_ext_pair fun x y ↦ ?_
    obtain ⟨r, hr, Q, -, e₁, e₂⟩ :=
      conj_rootComulFirst_eq h hAB hAK hBK hA hB hK hU hU' x y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, LinearMap.flip_apply]
    rw [e₁, e₂, map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply,
      show legAction h hinj (rootPlace D.a d (pairLeg hAB) (h.rootComul x)) 1 =
        rootCounit D.a d M x from legAction_rootComul_cap h hinj hAB hsA hsB hσ x, hr M,
      Algebra.algebraMap_eq_smul_one, map_smul]
  refine (LinearMap.congr_fun key z).trans ?_
  simp [hz]

include hA hB hK hU hU' in
/-- A conjugated loop at a minimum. -/
theorem legAction_conj_cup (hsA : side A = true) (hsB : side B = false) (hσ : σ A ≠ σ B)
    (Φ : RootPower D.a d M →ₗ[PowerSeries k] RootPower D.a d m)
    (hΦ : ∀ z, Φ (rootMerge D.a d (σ A) (σ B) z) = Φ z)
    (z : RootPower D.a d 2) (hz : rootProject D.a d (singleLeg 1) z = 1)
    (Z : RootPower D.a d M) :
    Φ (legAction h hinj ((U : RootPower D.a d N) *
      rootPlace D.a d (tripleLeg hAB hAK hBK) (h.rootComulFirst z) * ↑U⁻¹) Z) = Φ Z := by
  have key : Φ ∘ₗ ((legAction h hinj).toLinearMap.flip Z) ∘ₗ LinearMap.mulRight (PowerSeries k)
        (↑U⁻¹ : RootPower D.a d N) ∘ₗ LinearMap.mulLeft (PowerSeries k) (U : RootPower D.a d N) ∘ₗ
      (rootPlace D.a d (tripleLeg hAB hAK hBK)).toLinearMap ∘ₗ h.rootComulFirst.toLinearMap =
    Φ ∘ₗ ((legAction h hinj).toLinearMap.flip Z) ∘ₗ LinearMap.mulRight (PowerSeries k)
        (↑U⁻¹ : RootPower D.a d N) ∘ₗ LinearMap.mulLeft (PowerSeries k) (U : RootPower D.a d N) ∘ₗ
      (rootPlace D.a d (singleLeg K)).toLinearMap ∘ₗ
        (rootProject D.a d (singleLeg (1 : Fin 2))).toLinearMap := by
    refine linearMap_ext_pair fun x y ↦ ?_
    obtain ⟨r, hr, Q, hQ, e₁, e₂⟩ :=
      conj_rootComulFirst_eq h hAB hAK hBK hA hB hK hU hU' x y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, LinearMap.flip_apply]
    rw [e₁, e₂, hQ.eq, map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply, map_smul,
      Algebra.smul_def, ← hr m]
    exact legAction_rootComul_cup h hinj hAB hsA hsB hσ Φ hΦ x _
  refine (LinearMap.congr_fun key z).trans ?_
  simp [hz]

end Cancel

section Beads

/-- The beads of a braid away from a pair lie away from it. -/
theorem braidValue_mem_legSupp {a : ℕ} {g : BraidGroup n} (hg : g ∈ awayFromPair n a) :
    (braidValue h g : RootPower D.a d n) ∈
        legSupp D.a d (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ≠ a ∧ (i : ℕ) ≠ a + 1) ∧
      (↑(braidValue h g)⁻¹ : RootPower D.a d n) ∈
        legSupp D.a d (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ≠ a ∧ (i : ℕ) ≠ a + 1) := by
  set S := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ≠ a ∧ (i : ℕ) ≠ a + 1 with hS
  have hmove : ∀ {g : BraidGroup n}, g ∈ awayFromPair n a → ∀ {x : RootPower D.a d n},
      x ∈ legSupp D.a d S → rootPlace D.a d ((toPerm g)⁻¹).toEmbedding x ∈ legSupp D.a d S := by
    intro g hg x hx
    refine legSupp_mono (fun i hi ↦ ?_) (rootPlace_mem_legSupp_map _ hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · have := toPerm_apply_of_mem_awayFromPair hg (x := (toPerm g)⁻¹ j) (.inl e)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      exact hj.1 (by rw [this]; exact e)
    · have := toPerm_apply_of_mem_awayFromPair hg (x := (toPerm g)⁻¹ j) (.inr e)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      exact hj.2 (by rw [this]; exact e)
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    unfold natGen
    split_ifs with hi'
    · rw [braidValue_σ]
      have hsub : ({right ⟨i, hi'⟩, left ⟨i, hi'⟩} : Finset (Fin n)) ≤ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [hS, left, right] <;> omega
      exact ⟨legSupp_mono hsub (legBead_mem h _ _).1, legSupp_mono hsub (legBead_mem h _ _).2⟩
    · simp [braidValue_one, one_mem]
  | one => simp [braidValue_one, one_mem]
  | mul x y hx hy ihx ihy =>
    rw [braidValue_mul, mul_inv_rev, Units.val_mul, Units.val_mul,
      ← map_inv (legPermute D.a d _), coe_legPermute, coe_legPermute]
    exact ⟨mul_mem ihy.1 (hmove hy ihx.1), mul_mem (hmove hy ihx.2) ihy.2⟩
  | inv x hx ihx =>
    have e : braidValue h x⁻¹ = legPermute D.a d (toPerm x⁻¹)⁻¹ (braidValue h x)⁻¹ := by
      have h1 := braidValue_mul h x x⁻¹
      rw [mul_inv_cancel, braidValue_one] at h1
      rw [map_inv (legPermute D.a d _), eq_inv_of_mul_eq_one_left h1.symm]
    rw [e, ← map_inv (legPermute D.a d _), inv_inv, coe_legPermute, coe_legPermute]
    exact ⟨hmove (inv_mem hx) ihx.2, hmove (inv_mem hx) ihx.1⟩

/-- A conjugate of a pure braid has a conjugate value. -/
theorem braidValue_conj {L : BraidGroup n} (hL : L ∈ pureBraidGroup n) (g : BraidGroup n) :
    braidValue h (g * L * g⁻¹) =
      braidValue h g⁻¹ * legPermute D.a d (toPerm g) (braidValue h L) *
        (braidValue h g⁻¹)⁻¹ := by
  have h1 := braidValue_mul h g g⁻¹
  rw [mul_inv_cancel, braidValue_one] at h1
  rw [mul_assoc g, braidValue_mul h g (L * g⁻¹), braidValue_mul h L g⁻¹, map_mul toPerm,
    show toPerm L = 1 from hL, one_mul, map_inv toPerm, inv_inv]
  rw [map_inv toPerm, inv_inv] at h1
  rw [← eq_inv_of_mul_eq_one_right h1.symm]

/-- The beads of a loop round two neighbours. -/
theorem braidValue_loop {i j : Fin (n - 1)} :
    braidValue h (σ i * σ j ^ 2 * σ i) =
      legBead h (right i) (left i) *
        (legBead h (Equiv.swap (left i) (right i) (right j))
            (Equiv.swap (left i) (right i) (left j)) *
          legBead h (Equiv.swap (left i) (right i) (left j))
            (Equiv.swap (left i) (right i) (right j))) *
        legBead h (left i) (right i) := by
  set s := Equiv.swap (left i) (right i) with hs
  have hj2 : braidValue h (σ j ^ 2) =
      legBead h (right j) (left j) * legBead h (left j) (right j) := by
    rw [pow_two, braidValue_mul, braidValue_σ, toPerm_σ, Equiv.swap_inv, legPermute_legBead,
      Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hperm : (toPerm (σ j ^ 2) : Equiv.Perm (Fin n))⁻¹ = 1 := by
    rw [pow_two, map_mul, toPerm_σ, Equiv.swap_mul_self, inv_one]
  rw [mul_assoc, braidValue_mul h (σ i), map_mul toPerm, mul_inv_rev, toPerm_σ, Equiv.swap_inv,
    hperm, mul_one, braidValue_mul h _ (σ i), toPerm_σ, Equiv.swap_inv, hj2, braidValue_σ, ← hs]
  simp only [map_mul, legPermute_legBead]
  rw [hs, Equiv.swap_apply_right, Equiv.swap_apply_left, mul_assoc]

/-- A conjugated loop round a pair as a conjugated comultiplied element. -/
theorem exists_braidValue_pairLoop_eq {a : ℕ} (ha : a + 1 < n) {w' g : BraidGroup n}
    (hw : w' ∈ awayFromPair n a)
    (hg : 1 ≤ a ∧ g = w' * pairLoopLeft n a * w'⁻¹ ∨
      a + 2 < n ∧ g = w' * pairLoopRight n a * w'⁻¹) :
    ∃ (K : Fin n) (hAK : (⟨a, by omega⟩ : Fin n) ≠ K) (hBK : (⟨a + 1, ha⟩ : Fin n) ≠ K)
      (z : RootPower D.a d 2), rootProject D.a d (singleLeg 1) z = 1 ∧
        (braidValue h g : RootPower D.a d n) =
          (braidValue h w'⁻¹ : RootPower D.a d n) *
            rootPlace D.a d (tripleLeg (Fin.ne_of_val_ne (by simp) :
              (⟨a, by omega⟩ : Fin n) ≠ ⟨a + 1, ha⟩) hAK hBK) (h.rootComulFirst z) *
            ↑(braidValue h w'⁻¹)⁻¹ := by
  have hA := toPerm_apply_of_mem_awayFromPair hw (x := ⟨a, by omega⟩) (.inl rfl)
  have hB := toPerm_apply_of_mem_awayFromPair hw (x := ⟨a + 1, ha⟩) (.inr rfl)
  set π := toPerm w' with hπ
  have key : ∀ (c : Fin n) (hAc : (⟨a, by omega⟩ : Fin n) ≠ c)
      (hBc : (⟨a + 1, ha⟩ : Fin n) ≠ c) (i j : Fin 3),
      (legPermute D.a d π (legBead h
        (tripleLeg (Fin.ne_of_val_ne (by simp)) hAc hBc i)
        (tripleLeg (Fin.ne_of_val_ne (by simp)) hAc hBc j)) : RootPower D.a d n) =
      rootPlace D.a d (tripleLeg (Fin.ne_of_val_ne (by simp) :
          (⟨a, by omega⟩ : Fin n) ≠ ⟨a + 1, ha⟩)
          (fun e ↦ hAc (π.injective (hA.trans e)))
          (fun e ↦ hBc (π.injective (hB.trans e)))) (legBead h i j : RootPower D.a d 3) := by
    intro c hAc hBc i j
    rw [legPermute_legBead]
    refine Eq.trans ?_ (congrArg Units.val (map_rootPlace_legBead h _ i j)).symm
    have e : ∀ l, π (tripleLeg (Fin.ne_of_val_ne (by simp)) hAc hBc l) =
        tripleLeg (Fin.ne_of_val_ne (by simp) : (⟨a, by omega⟩ : Fin n) ≠ ⟨a + 1, ha⟩)
          (fun e ↦ hAc (π.injective (hA.trans e)))
          (fun e ↦ hBc (π.injective (hB.trans e))) l := by
      intro l
      fin_cases l
      exacts [hA, hB, rfl]
    rw [e, e]
  have hsplit : h.rootComulFirst
      (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) (rootRMatrix h)) =
        (legBead h (2 : Fin 3) 1 : RootPower D.a d 3) * legBead h (2 : Fin 3) 0 := by
    rw [rootComulFirst_swap, rootComulSecond_rootRMatrix, map_mul]
    exact congrArg₂ (· * ·)
      (congrArg Units.val (map_rootPlace_legBead h (⟨![2, 0, 1], by decide⟩ : Fin 3 ↪ Fin 3) 0 2))
      (congrArg Units.val (map_rootPlace_legBead h (⟨![2, 0, 1], by decide⟩ : Fin 3 ↪ Fin 3) 0 1))
  have hpure : ∀ i j : Fin (n - 1), σ i * σ j ^ 2 * σ i ∈ pureBraidGroup n := fun i j ↦ by
    show toPerm _ = 1
    simp [pow_two]
  rcases hg with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
  · have hAc : (⟨a, by omega⟩ : Fin n) ≠ ⟨a - 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
    have hBc : (⟨a + 1, ha⟩ : Fin n) ≠ ⟨a - 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
    refine ⟨π ⟨a - 1, by omega⟩, fun e ↦ hAc (π.injective (hA.trans e)),
      fun e ↦ hBc (π.injective (hB.trans e)), _, (rootProject_clasp h).1, ?_⟩
    rw [pairLoopLeft, natGen_of_lt (show a - 1 < n - 1 by omega),
      natGen_of_lt (show a < n - 1 by omega), braidValue_conj h (hpure _ _), Units.val_mul,
      Units.val_mul, braidValue_loop, ← hπ]
    congr 2
    have e₁ : left (n := n) ⟨a - 1, by omega⟩ = ⟨a - 1, by omega⟩ := rfl
    have e₂ : right (n := n) ⟨a - 1, by omega⟩ = ⟨a, by omega⟩ := Fin.ext (by simp [right]; omega)
    have e₃ : left (n := n) ⟨a, by omega⟩ = ⟨a, by omega⟩ := rfl
    have e₄ : right (n := n) ⟨a, by omega⟩ = ⟨a + 1, ha⟩ := rfl
    rw [e₁, e₂, e₃, e₄, Equiv.swap_apply_of_ne_of_ne hBc
      (Fin.ne_of_val_ne (by simp) : (⟨a + 1, ha⟩ : Fin n) ≠ ⟨a, by omega⟩),
      Equiv.swap_apply_right]
    simp only [map_mul, Units.val_mul, rootComulFirst_rootRMatrix, hsplit, mul_assoc]
    rw [← key _ hAc hBc 0 2, ← key _ hAc hBc 1 2, ← key _ hAc hBc 2 1, ← key _ hAc hBc 2 0]
    rfl
  · have hAc : (⟨a, by omega⟩ : Fin n) ≠ ⟨a + 2, h2⟩ := Fin.ne_of_val_ne (by simp)
    have hBc : (⟨a + 1, ha⟩ : Fin n) ≠ ⟨a + 2, h2⟩ := Fin.ne_of_val_ne (by simp)
    refine ⟨π ⟨a + 2, h2⟩, fun e ↦ hAc (π.injective (hA.trans e)),
      fun e ↦ hBc (π.injective (hB.trans e)), _, (rootProject_clasp h).2, ?_⟩
    rw [pairLoopRight, natGen_of_lt (show a + 1 < n - 1 by omega),
      natGen_of_lt (show a < n - 1 by omega), braidValue_conj h (hpure _ _), Units.val_mul,
      Units.val_mul, braidValue_loop, ← hπ]
    congr 2
    have e₁ : left (n := n) ⟨a + 1, by omega⟩ = ⟨a + 1, ha⟩ := rfl
    have e₂ : right (n := n) ⟨a + 1, by omega⟩ = ⟨a + 2, h2⟩ := rfl
    have e₃ : left (n := n) ⟨a, by omega⟩ = ⟨a, by omega⟩ := rfl
    have e₄ : right (n := n) ⟨a, by omega⟩ = ⟨a + 1, ha⟩ := rfl
    rw [e₁, e₂, e₃, e₄, Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by simp) : (⟨a, by omega⟩ : Fin n) ≠ ⟨a + 1, ha⟩) hAc,
      Equiv.swap_apply_left]
    simp only [map_mul, Units.val_mul, rootComulFirst_rootRMatrix, hsplit, mul_assoc]
    rw [← key _ hAc hBc 0 2, ← key _ hAc hBc 1 2, ← key _ hAc hBc 2 1, ← key _ hAc hBc 2 0]
    rfl

end Beads

section Plat

variable {κ : Type*} (c : Fin m → κ)

/-- The block of a position. -/
abbrev positionBlock (i : Fin (m * 2)) : κ := c ⟨(i : ℕ) / 2, by omega⟩

/-- The beads of a pure braid below come first. -/
theorem braidValue_mul_of_mem_pure {x : BraidGroup n} (hx : x ∈ pureBraidGroup n)
    (g : BraidGroup n) : braidValue h (g * x) = braidValue h x * braidValue h g := by
  rw [braidValue_mul, show toPerm x = 1 from hx, inv_one, map_one, MulAut.one_apply]

/-- A loop round a maximum put on top is absorbed. -/
theorem capPairs_braidValue_mul_pairLoop {g : BraidGroup (m * 2)}
    (hg : g ∈ pairLoops (positionBlock c) Even) {x : BraidGroup (m * 2)}
    (hx : x ∈ pureBraidGroup (m * 2)) :
    capPairs h (braidValue h (g * x) : RootPower D.a d (m * 2)) =
      capPairs h (braidValue h x : RootPower D.a d (m * 2)) := by
  obtain ⟨a, ha, hev, -, w', hw, hgw⟩ := hg
  rw [braidValue_mul_of_mem_pure h hx, Units.val_mul]
  refine capPairs_mul_eq h _ ?_
  obtain ⟨K, hAK, hBK, z, hz, e⟩ := exists_braidValue_pairLoop_eq h ha hw hgw
  rw [e]
  have hK : K ∈ Finset.univ.filter fun i : Fin (m * 2) ↦ (i : ℕ) ≠ a ∧ (i : ℕ) ≠ a + 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e ↦ hAK (Fin.ext e.symm), fun e ↦ hBK (Fin.ext e.symm)⟩
  have hU := braidValue_mem_legSupp h (inv_mem hw)
  obtain ⟨b, rfl⟩ := hev
  refine legAction_conj_cap h _ _ hAK hBK (by simp) (by simp) hK hU.1 hU.2 ?_ ?_ ?_ z hz
  · simp; omega
  · simp; omega
  · simp only [Fin.mk.injEq]; omega

/-- A loop round a minimum put below is absorbed by what multiplies the values of neighbouring
maxima of a block. -/
theorem apply_capPairs_braidValue_mul_pairLoop
    (Φ : RootPower D.a d m →ₗ[PowerSeries k] RootPower D.a d n)
    (hΦ : ∀ i j : Fin m, (j : ℕ) = i + 1 → c i = c j → ∀ z, Φ (rootMerge D.a d i j z) = Φ z)
    {g : BraidGroup (m * 2)} (hg : g ∈ pairLoops (positionBlock c) fun a ↦ ¬Even a)
    {x : BraidGroup (m * 2)} :
    Φ (capPairs h (braidValue h (x * g) : RootPower D.a d (m * 2))) =
      Φ (capPairs h (braidValue h x : RootPower D.a d (m * 2))) := by
  have hgp := pairLoops_subset_pureBraidGroup _ _ hg
  obtain ⟨a, ha, hodd, hc, w', hw, hgw⟩ := hg
  rw [braidValue_mul_of_mem_pure h hgp, Units.val_mul, capPairs_mul]
  obtain ⟨K, hAK, hBK, z, hz, e⟩ := exists_braidValue_pairLoop_eq h ha hw hgw
  rw [e]
  have hK : K ∈ Finset.univ.filter fun i : Fin (m * 2) ↦ (i : ℕ) ≠ a ∧ (i : ℕ) ≠ a + 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e ↦ hAK (Fin.ext e.symm), fun e ↦ hBK (Fin.ext e.symm)⟩
  have hU := braidValue_mem_legSupp h (inv_mem hw)
  obtain ⟨b, rfl⟩ := Nat.not_even_iff_odd.1 hodd
  refine legAction_conj_cup h _ _ hAK hBK (by simp) (by simp) hK hU.1 hU.2 ?_ ?_ ?_ Φ ?_ z hz _
  · simp
  · simp; omega
  · simp only [ne_eq, Fin.mk.injEq]; omega
  · exact hΦ _ _ (by simp; omega) hc

open scoped _root_.Classical in
/-- A value of plats that multiplies the values of the maxima of each block takes, at a pure
braid with vanishing alternating counts between the blocks, a value that it takes at a product of
commutators. -/
theorem apply_capPairs_braidValue_mem
    (hblock : ∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → c i = c l → c j = c i)
    (Φ : RootPower D.a d m →ₗ[PowerSeries k] RootPower D.a d n)
    (hΦ : ∀ i j : Fin m, (j : ℕ) = i + 1 → c i = c j → ∀ z, Φ (rootMerge D.a d i j z) = Φ z)
    (s : Set (RootPower D.a d n))
    (hs : ∀ g ∈ ⁅pureBraidGroup (m * 2), pureBraidGroup (m * 2)⁆,
      Φ (capPairs h (braidValue h g : RootPower D.a d (m * 2))) ∈ s)
    (p : pureBraidGroup (m * 2))
    (hp : ∀ i j : κ, (∑ x : Fin (m * 2) × Fin (m * 2),
      if x.1 < x.2 ∧ positionBlock c x.1 = i ∧ positionBlock c x.2 = j then
        (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) *
          crossingCount (p : BraidGroup (m * 2)) id s(x.1, x.2) else 0) = 0) :
    Φ (capPairs h (braidValue h (p : BraidGroup (m * 2)) : RootPower D.a d (m * 2))) ∈ s :=
  apply_mem_of_absorbs
    (fun g ↦ Φ (capPairs h (braidValue h g : RootPower D.a d (m * 2)))) s (positionBlock c)
    (fun _ _ _ hij hjl ↦ hblock (Nat.div_le_div_right hij) (Nat.div_le_div_right hjl))
    (fun _ hg _ hx ↦ congrArg Φ (capPairs_braidValue_mul_pairLoop h c hg hx))
    (fun _ hg _ _ ↦ apply_capPairs_braidValue_mul_pairLoop h c Φ hΦ hg) hs p hp

/-- The value of a serpentine plat, at a pure braid with vanishing alternating counts between the
components, is one that it takes at a product of commutators. -/
theorem blockMerge_capPairs_braidValue_mem (f : Fin m → Fin n)
    (hblock : ∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → f i = f l → f j = f i)
    (s : Set (RootPower D.a d n))
    (hs : ∀ g ∈ ⁅pureBraidGroup (m * 2), pureBraidGroup (m * 2)⁆,
      blockMerge D.a d f (capPairs h (braidValue h g : RootPower D.a d (m * 2))) ∈ s)
    (p : pureBraidGroup (m * 2))
    (hp : ∀ i j : Fin n, (∑ x : Fin (m * 2) × Fin (m * 2),
      if x.1 < x.2 ∧ positionBlock f x.1 = i ∧ positionBlock f x.2 = j then
        (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) *
          crossingCount (p : BraidGroup (m * 2)) id s(x.1, x.2) else 0) = 0) :
    blockMerge D.a d f
      (capPairs h (braidValue h (p : BraidGroup (m * 2)) : RootPower D.a d (m * 2))) ∈ s :=
  apply_capPairs_braidValue_mem h f hblock (blockMerge D.a d f)
    (fun _ _ hij hf z ↦ blockMerge_rootMerge f hij hf z) s hs p (by convert hp)

end Plat

end Canon.FormalQuantumGroup

end
