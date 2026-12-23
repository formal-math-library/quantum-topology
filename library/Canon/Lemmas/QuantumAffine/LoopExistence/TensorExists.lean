import Canon.Lemmas.QuantumAffine.LoopExistence.CartanSeries
import Canon.Lemmas.QuantumAffine.LoopExistence.Extend
import Canon.Lemmas.QuantumAffine.LoopExistence.FiniteRestriction
import Canon.Lemmas.QuantumAffine.LoopExistence.LowestVector
import Canon.Lemmas.QuantumAffine.LoopExistence.Presentation
import Canon.Lemmas.QuantumAffine.LoopExistence.SeedExists
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorModule
import Canon.Lemmas.QuantumAffine.LoopExistence.TopVectors
import Canon.Lemmas.QuantumGroup.HighestWeight.Multiplicity

/-!
# Existence of the action on a tensor product

The two modules and finitely many others are put side by side with the tensor product, where the
finite quantum group acts by its coproduct.  The two top vectors extend there to a seed, hence to
an action of the quantum affine algebra, whose last component is the tensor product.

## Main statements

* `QuantumGroup.QuantumAffine.exists_isTensorAction`, `exists_isTensorProduct`.
-/

open Module QuantumGroup TensorProduct

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [DecidableEq I] in
/-- The image of a monomial under an algebra map that restricts to `σ`. -/
theorem map_kWeight_eq {A : Type*} [Ring A] [Algebra ℂ A] {π : QuantumAffine C q →ₐ[ℂ] A}
    {σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] A} (h : π.comp (ofFinite C q) = σ) (μ : I → ℤ) :
    π (kWeight C q μ : QuantumAffine C q) =
      σ (Uq.K ℂ q _ (Finsupp.equivFunOnFinite.symm μ)) := by
  rw [← h, AlgHom.comp_apply]
  exact congrArg π (show ofFinite C q (Uq.K ℂ q _ _) = _ from Uq.lift_K ..).symm

omit [Fintype I] [DecidableEq I] in
/-- The adjoint representations commute with algebra maps. -/
theorem map_adjointHom {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (p : A →ₐ[ℂ] B) (σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] A)
    (u : Uq ℂ q (RootDatum.rootLattice C)) (a : A) :
    p (adjointHom σ u a) = adjointHom (p.comp σ) u (p a) := by
  simp only [adjointHom, AlgHom.comp_apply]
  induction Uq.comul ℂ q (RootDatum.rootLattice C) u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul s t => simp [rightAntipode]

omit [DecidableEq I] in
/-- A joint eigenvector of the conjugations by the `K i` is one of all the `K μ`. -/
theorem exists_adjointHom_K_eq_smul {A : Type*} [Ring A] [Algebra ℂ A] {k : I → Aˣ}
    {σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] A}
    (hk : ∀ i, σ (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = k i)
    {Z : A} {μ : I → ℤ} (hZ : Z ∈ adWeight C (qPow C q) k μ) (ν : I →₀ ℤ) :
    ∃ c : ℂ, adjointHom σ (Uq.K ℂ q _ ν) Z = c • Z := by
  induction ν using Finsupp.induction_linear with
  | zero => exact ⟨1, by rw [Uq.K_zero, map_one, End.one_apply, one_smul]⟩
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    exact ⟨c' * c, by rw [← Uq.K_mul_K, map_mul, End.mul_apply, hc', map_smul, hc, smul_smul]⟩
  | single i n =>
    have hone : ∀ t : ℤˣ, ∃ c : ℂ,
        adjointHom σ (Uq.K ℂ q _ ((t : ℤ) • (RootDatum.rootLattice C).root i)) Z = c • Z := by
      intro t
      rcases Int.units_eq_one_or t with rfl | rfl
      · refine ⟨((qPow C q i ^ C.toWeight μ i : ℂˣ) : ℂ), ?_⟩
        rw [Units.val_one, one_smul, adjointHom_K, hk, map_K_neg_root hk, mem_adWeight.1 hZ i,
          smul_mul_assoc, Units.mul_inv_cancel_right]
      · refine ⟨(((qPow C q i ^ C.toWeight μ i)⁻¹ : ℂˣ) : ℂ), ?_⟩
        rw [Units.val_neg, Units.val_one, neg_one_smul, adjointHom_K, neg_neg, hk,
          map_K_neg_root hk, inv_mul_smul (mem_adWeight.1 hZ i), smul_mul_assoc, mul_assoc,
          Units.inv_mul, mul_one]
    have hs : Finsupp.single i n = n • (RootDatum.rootLattice C).root i := by
      simp [RootDatum.rootLattice]
    rw [hs]
    clear hs
    induction n with
    | zero => exact ⟨1, by rw [zero_smul, Uq.K_zero, map_one, End.one_apply, one_smul]⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := hone 1
      refine ⟨c' * c, ?_⟩
      rw [add_smul, ← Uq.K_mul_K, map_mul, End.mul_apply, show (1 : ℤ) = ((1 : ℤˣ) : ℤ) from rfl,
        hc', map_smul, hc, smul_smul]
    | pred m ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := hone (-1)
      refine ⟨c' * c, ?_⟩
      rw [sub_eq_add_neg, add_smul, ← Uq.K_mul_K, map_mul, End.mul_apply,
        show (-1 : ℤ) = ((-1 : ℤˣ) : ℤ) from rfl, hc', map_smul, hc, smul_smul]

omit [DecidableEq I] in
/-- An algebra map is injective on the orbit of a lowest vector that it does not kill. -/
theorem adjointHom_eq_zero_of_map_eq_zero {A B : Type*} [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] [Ring B] [Algebra ℂ B] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {k : I → Aˣ} (p : A →ₐ[ℂ] B)
    {σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] A}
    (hk : ∀ i, σ (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = k i)
    {Z : A} {μ : I → ℤ} (hZ : Z ∈ adWeight C (qPow C q) k μ)
    (hlow : ∀ i, adLower (σ (Uq.F ℂ q _ i)) (k i) Z = 0) (hf : p Z = 0 → Z = 0)
    (u : Uq ℂ q (RootDatum.rootLattice C)) (hu : p (adjointHom σ u Z) = 0) :
    adjointHom σ u Z = 0 := by
  choose χ hχ using exists_adjointHom_K_eq_smul hk hZ
  exact Uq.rep_eq_zero_of_map_eq_zero_of_lowest hC hq (adjointHom σ) (adjointHom (p.comp σ))
    p.toLinearMap (map_adjointHom p σ) (fun i => (adjointHom_F hk i Z).trans (hlow i)) hχ hf u hu

omit [Fintype I] [DecidableEq I] in
/-- An algebra map out of the finite quantum group has units above the `K i`. -/
theorem exists_units_map_K {A : Type*} [Ring A] [Algebra ℂ A]
    (σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] A) :
    ∃ k : I → Aˣ, ∀ i, σ (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = k i :=
  ⟨fun i => ⟨σ (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)),
    σ (Uq.K ℂ q _ (-(RootDatum.rootLattice C).root i)),
    by rw [← map_mul, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, map_one],
    by rw [← map_mul, Uq.K_neg_mul_K, map_one]⟩, fun _ => rfl⟩

omit [DecidableEq I] in
/-- The restriction of a tensor product is of type one. -/
theorem isTypeOne_tensorRestrict (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (V W : TypeOneModule C q) :
    QuantumGroup.IsTypeOne q (RootDatum.rootLattice C)
      (RepModule (tensorRestrict (Algebra.lsmul ℂ ℂ V : QuantumAffine C q →ₐ[ℂ] End ℂ V)
        (Algebra.lsmul ℂ ℂ W : QuantumAffine C q →ₐ[ℂ] End ℂ W))) :=
  Uq.isTypeOne_tensor hq (restrict C q V) (restrict C q W)
    (isTypeOne_character_restrict hq V.typeOne).1 (isTypeOne_character_restrict hq W.typeOne).1

/-- **The action on a tensor product exists.** -/
theorem exists_isTensorAction (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (V W : TypeOneModule C q) :
    ∃ (ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)) (l : List I) (j : I),
      IsTensorAction C q ρ l j := by
  have hq' : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  have hqn : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn h =>
    hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)
  set πV : QuantumAffine C q →ₐ[ℂ] End ℂ V := Algebra.lsmul ℂ ℂ V
  set πW : QuantumAffine C q →ₐ[ℂ] End ℂ W := Algebra.lsmul ℂ ℂ W
  obtain ⟨n, M, hM⟩ := exists_typeOne_family hC hqn (tensorRestrict πV πW)
    (isTypeOne_tensorRestrict hqn V W)
  set πM := AlgHom.pi fun a => (Algebra.lsmul ℂ ℂ (M a) : QuantumAffine C q →ₐ[ℂ] _)
  let π : QuantumAffine C q →ₐ[ℂ] End ℂ V × End ℂ W × (∀ a, End ℂ (M a)) :=
    πV.prod (πW.prod πM)
  have hcV : πV (cHalf C q 1) = 1 := LinearMap.ext V.typeOne.1
  have hcW : πW (cHalf C q 1) = 1 := LinearMap.ext W.typeOne.1
  have hπ : π (cHalf C q 1) = 1 :=
    Prod.ext hcV (Prod.ext hcW (funext fun a => LinearMap.ext (M a).typeOne.1))
  let σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ]
      (End ℂ V × End ℂ W × (∀ a, End ℂ (M a))) × End ℂ (V ⊗[ℂ] W) :=
    (π.comp (ofFinite C q)).prod (tensorRestrict πV πW)
  let p := AlgHom.fst ℂ (End ℂ V × End ℂ W × (∀ a, End ℂ (M a))) (End ℂ (V ⊗[ℂ] W))
  let snd' := AlgHom.snd ℂ (End ℂ V × End ℂ W × (∀ a, End ℂ (M a))) (End ℂ (V ⊗[ℂ] W))
  have hσ : p.comp σ = π.comp (ofFinite C q) := rfl
  obtain ⟨kk, hk⟩ := exists_units_map_K σ
  have hroot : ∀ i, (RootDatum.rootLattice C).root i = Finsupp.single i 1 := fun i => by
    simp [RootDatum.rootLattice]
  have hofK : ∀ i, ofFinite C q (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = k C q 1 i :=
    fun i => by
      rw [ofFinite_K_eq, hroot, kMonomial_single, zpow_one]
      rfl
  have hkp : ∀ i, Units.map (p : _ →* _) (kk i) = kImage π i := fun i => Units.ext <| by
    rw [kImage_val, ← hofK i, ← AlgHom.comp_apply, ← hσ, AlgHom.comp_apply, hk]
    rfl
  let kT : I → (End ℂ (V ⊗[ℂ] W))ˣ := fun i => Units.map (snd' : _ →* _) (kk i)
  have hkT : ∀ i, tensorRestrict πV πW
      (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = kT i := fun i => congrArg snd' (hk i)
  have hker : ∀ u, p (σ u) = 0 → σ u = 0 := fun u h => Prod.ext h <| hM u fun a m =>
    LinearMap.congr_fun (congrFun (congrArg (fun z => z.2.2) h) a) m
  obtain ⟨l, j, lam, -, hpath, hcom⟩ := exists_path_commutator.{0} (q := q) hC hind hq'
  set θ := pathSum l j
  set e := eZero C q l j
  set f := fZero C q l j
  set K := kTheta C q l j 1
  set K' := kTheta C q l j (-1)
  obtain ⟨hpZ, hZA, hZA'⟩ := top_lowering hπ hC hind hq' hpath
  obtain ⟨hpB, hBA, hBA'⟩ := top_raising hπ hC hind hq' hpath
  obtain ⟨hZT, hZT'⟩ := tensor_top_lowering hkT hcV hcW hC hind hq' hpath
  obtain ⟨hBT, hBT'⟩ := tensor_top_raising hkT hcV hcW hC hind hq' hpath
  let Z := (π (e * K), endTensor ℂ V W (πV (e * K)) 1 + endTensor ℂ V W (πV K) (πW (e * K)))
  let B := (π (K' * f), endTensor ℂ V W (πV (K' * f)) (πW K') + endTensor ℂ V W 1 (πW (K' * f)))
  have hweight : ∀ {μ : I → ℤ} {y : _ × _}, y.1 ∈ adWeight C (qPow C q) (kImage π) μ →
      y.2 ∈ adWeight C (qPow C q) kT μ → y ∈ adWeight C (qPow C q) kk μ := fun h1 h2 =>
    mem_adWeight.2 fun i => by
      have h1' := mem_adWeight.1 h1 i
      rw [← hkp i] at h1'
      exact Prod.ext h1' (mem_adWeight.1 h2 i)
  have hZw : Z ∈ adWeight C (qPow C q) kk (-θ) := hweight hZA hZT
  have hBw : B ∈ adWeight C (qPow C q) kk θ := hweight hBA hBT
  have hlower : ∀ (y : (End ℂ V × End ℂ W × (∀ a, End ℂ (M a))) × End ℂ (V ⊗[ℂ] W)) u z,
      p (adLower y u z) = adLower (p y) (Units.map (p : _ →* _) u) (p z) ∧
      snd' (adLower y u z) = adLower (snd' y) (Units.map (snd' : _ →* _) u) (snd' z) :=
    fun y u z => ⟨by simp [adLower_apply, ← map_inv], by simp [adLower_apply, ← map_inv]⟩
  have hZlow : ∀ i, adLower (σ (Uq.F ℂ q _ i)) (kk i) Z = 0 := fun i => by
    refine Prod.ext ((hlower _ _ _).1.trans ?_) ((hlower _ _ _).2.trans (hZT' i))
    rw [hkp, show p (σ (Uq.F ℂ q _ i)) = π (x C q (-1) i 0) from congrArg π (ofFinite_F_eq i)]
    exact hZA' i
  have hBlow : ∀ i, adLower (σ (Uq.E ℂ q _ i)) (kk i)⁻¹ B = 0 := fun i => by
    refine Prod.ext ((hlower _ _ _).1.trans ?_) ((hlower _ _ _).2.trans ?_)
    · rw [map_inv, hkp, show p (σ (Uq.E ℂ q _ i)) = π (x C q 1 i 0) from
        congrArg π (ofFinite_E_eq i)]
      exact hBA' i
    · rw [map_inv]
      exact hBT' i
  have hZB : ⁅Z, B⁆ ∈ σ.range := by
    refine ⟨lam • (Uq.K ℂ q _ (Finsupp.equivFunOnFinite.symm (-θ)) -
      Uq.K ℂ q _ (Finsupp.equivFunOnFinite.symm θ)), ?_⟩
    show σ (lam • _) = ⁅Z, B⁆
    rw [map_smul, map_sub, Ring.lie_def]
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (top_commutator hπ hC hind hq' hpath (hcom _ π hπ)).symm
      rw [kTheta_one, kTheta_neg_one, map_kWeight_eq (π := π) rfl, map_kWeight_eq (π := π) rfl]
      rfl
    · exact (tensor_top_commutator hcV hcW hC hind hq' hpath (hcom _ πV hcV) (hcom _ πW hcW)).symm
  have hinjZ := adjointHom_eq_zero_of_map_eq_zero hC hqn p hk hZw hZlow fun h => by
    have h1 : πV (e * K) = 0 := congrArg (fun z => z.1) h
    have h2 : πW (e * K) = 0 := congrArg (fun z => z.2.1) h
    exact Prod.ext h (by simp only [Z, h1, h2, map_zero, LinearMap.zero_apply, add_zero]; rfl)
  have hinjB := adjointHom_eq_zero_of_map_eq_zero hC hqn p
    (σ := σ.comp (Uq.chevalleyHom ℂ q _)) (k := fun i => (kk i)⁻¹)
    (fun i => by rw [AlgHom.comp_apply, Uq.chevalleyHom_K, map_K_neg_root hk])
    (Z := B) (μ := -θ) (mem_adWeight_inv (by rwa [neg_neg]))
    (fun i => by simpa using hBlow i) fun h => by
      have h1 : πV (K' * f) = 0 := congrArg (fun z => z.1) h
      have h2 : πW (K' * f) = 0 := congrArg (fun z => z.2.1) h
      exact Prod.ext h (by simp only [B, h1, h2, map_zero, LinearMap.zero_apply, add_zero]; rfl)
  obtain ⟨x', H, hseed, hE, hF, hZfold, hBfold⟩ := exists_loopSeed (Z := Z) (B := B) hC hind hq' hπ
    hσ hk hker hpath hZw hBw hZlow hBlow hpZ hpB hZB hinjZ hinjB
  obtain ⟨y, hy, hyx⟩ := hseed.exists_loopShifts hC hq'
  obtain ⟨φ, hφ⟩ := hy.exists_loopRelations hC hq'
  obtain ⟨R, hRc, hRk, hRx⟩ := hφ.exists_algHom hq'
  have hR0 : ∀ s i r, |r| ≤ 1 → R (x C q s i r) = x' s i r := fun s i r hr =>
    (hRx s i r).trans (hyx s i r hr)
  have hkR : ∀ i, kImage R i = kk i := fun i => Units.ext (hRk i)
  have hRσ : R.comp (ofFinite C q) = σ := by
    refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, ofFinite_E_eq, hR0 1 i 0 (by simp), hE]
    · rw [AlgHom.comp_apply, ofFinite_F_eq, hR0 (-1) i 0 (by simp), hF]
    · rw [← hroot i, AlgHom.comp_apply, hofK, hRk, hk]
  have hRK : ∀ μ : I → ℤ, snd' (R (kWeight C q μ : QuantumAffine C q)) =
      endTensor ℂ V W (πV (kWeight C q μ : QuantumAffine C q))
        (πW (kWeight C q μ : QuantumAffine C q)) := fun μ => by
    rw [map_kWeight_eq hRσ]
    exact tensorRestrict_K πV πW μ
  have hRZ : R (e * K) = Z := by
    refine (top_lowering hRc hC hind hq' hpath).1.trans (Eq.trans ?_ hZfold)
    simp only [hkR, hR0 _ _ 0 (by simp : |(0 : ℤ)| ≤ 1), hR0 _ _ 1 (by simp : |(1 : ℤ)| ≤ 1)]
  have hRB : R (K' * f) = B := by
    refine (top_raising hRc hC hind hq' hpath).1.trans (Eq.trans ?_ hBfold)
    simp only [hkR, hR0 _ _ 0 (by simp : |(0 : ℤ)| ≤ 1), hR0 _ _ (-1) (by simp : |(-1 : ℤ)| ≤ 1)]
  have hKK' : K * K' = 1 := by
    simp only [K, K', kTheta_one, kTheta_neg_one, kWeight_mul_neg]
  have he : e * K * K' = e := by rw [mul_assoc, hKK', mul_one]
  have hf : K * (K' * f) = f := by rw [← mul_assoc, hKK', one_mul]
  refine ⟨snd'.comp R, l, j, V.typeOne.1, W.typeOne.1, congrArg snd' hRc, hpath, fun i => ?_,
    fun i => ?_, fun s i => ?_, ?_, ?_⟩
  · exact (congrArg snd' ((hR0 1 i 0 (by simp)).trans (hE i))).trans (tensorRestrict_E πV πW i)
  · exact (congrArg snd' ((hR0 (-1) i 0 (by simp)).trans (hF i))).trans (tensorRestrict_F πV πW i)
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact (congrArg snd' (hRk i)).trans (k_val hkT i)
    · exact (congrArg (fun u : _ˣ => snd' u.val) (by rw [hkR] : (kImage R i)⁻¹ = (kk i)⁻¹)).trans
        ((show snd' ((kk i)⁻¹).val = ((kT i)⁻¹).val from rfl).trans (k_inv_val hkT i))
  · have hK : snd' (R K') = endTensor ℂ V W (πV K') (πW K') := by
      simp only [K', kTheta_neg_one]
      exact hRK _
    show snd' (R e) = endTensor ℂ V W (πV e) (πW K') + endTensor ℂ V W 1 (πW e)
    rw [← he, map_mul R, hRZ, map_mul snd', hK, AlgHom.snd_apply]
    show (endTensor ℂ V W (πV (e * K)) 1 + endTensor ℂ V W (πV K) (πW (e * K))) *
      endTensor ℂ V W (πV K') (πW K') = _
    rw [add_mul, endTensor_mul, endTensor_mul, ← map_mul, ← map_mul, ← map_mul, one_mul,
      hKK', map_one]
  · have hK : snd' (R K) = endTensor ℂ V W (πV K) (πW K) := by
      simp only [K, kTheta_one]
      exact hRK _
    show snd' (R f) = endTensor ℂ V W (πV f) 1 + endTensor ℂ V W (πV K) (πW f)
    rw [← hf, map_mul R, hRB, map_mul snd', hK, AlgHom.snd_apply]
    show endTensor ℂ V W (πV K) (πW K) *
      (endTensor ℂ V W (πV (K' * f)) (πW K') + endTensor ℂ V W 1 (πW (K' * f))) = _
    rw [mul_add, endTensor_mul, endTensor_mul, ← map_mul, ← map_mul, ← map_mul, mul_one,
      hKK', map_one]

/-- **Tensor products of type one modules exist.** -/
theorem exists_isTensorProduct (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (V W : TypeOneModule C q) : ∃ T, IsTensorProduct C q V W T :=
  let ⟨_, _, _, H⟩ := exists_isTensorAction hC hind hq V W
  H.exists_isTensorProduct

end QuantumGroup.QuantumAffine
