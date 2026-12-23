/-
The braiding of modules of quantum `sl₂`.
-/
import Canon.Bridge.Proofs.QuantumGroup.Modules
import Canon.Lemmas.QuantumGroup.GlFrobenius.Levi
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiRRankOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.BraidingMap
import Canon.QuantumGroup.LusztigRepQuasiRBraiding

/-!
# The braiding of modules of quantum `sl₂`

Some proofs braid two modules `X`, `Y` of type one of quantum `sl₂`, at a parameter with a square
root `s`, by the map `Canon.LusztigSpecialisation.rMatrixSwap` from `X ⊗ Y` to `Y ⊗ X`.  Such
modules are objects of the official category `Rep_q(SL₂)`, and the map is the inverse of the
official braiding `QuantumGroup.LusztigRep.quasiRBraiding`, read through the exchange of the two
factors.

## Main definitions and results

* `lusztigRep`: a module of type one as an object of `Rep_q(SL₂)`.
* `rMatrixSwap_comp_quasiRBraiding`: the two braidings are inverse to each other.
-/

noncomputable section

namespace Published3.Links.RankOneBraiding

open Canon (FinDimModule LusztigSpecialisation lusztigForm qBinom qBinom_symm rankOneRCoeff
  rankOneRCoeffInv)
open Canon.CartanDatum (typeA)
open Canon.LusztigSpecialisation QuantumGroup QuantumGroup.ReductiveDatum TensorProduct

/-! ### Modules -/

/-- The coweights of `SL₂` are the elements of the root lattice of type `A₁`. -/
def coweightHom :
    SubdatumHom sl2.latticeDatum (RootDatum.rootLattice (QuantumGroup.CartanDatum.typeA 1)) where
  index := Function.Embedding.refl _
  lattice := (Finsupp.singleAddHom 0).comp (AddMonoidHom.eval 1)
  d_eq _ := rfl
  cartan_eq _ _ := rfl
  root_eq j := by
    obtain rfl := Subsingleton.elim j 0
    change Finsupp.single 0 (((1 : ℕ) : ℤ) • (1 : ℤ)) = Finsupp.single 0 1
    simp
  pairing_eq j μ := by
    obtain rfl := Subsingleton.elim j 0
    change Finsupp.liftAddHom _ (Finsupp.single 0 (μ 1)) = μ ((1 : ℤ) + 1)
    rw [Finsupp.liftAddHom_apply_single, map_add]
    change μ 1 • (((1 : ℕ) : ℤ) * 2) = _
    simp [mul_two]

variable {k : Type} [Field k]

/-- The map of quantum groups that `coweightHom` induces respects the binomial elements. -/
theorem mapSubdatum_kBinomial (ζ : kˣ) (i : Fin 1) (c : ℤ) (t : ℕ) :
    RestrictedUq.mapSubdatum coweightHom k ζ
        (RestrictedUq.kBinomial sl2.latticeDatum k ζ i c t) =
      RestrictedUq.kBinomial (RootDatum.rootLattice (QuantumGroup.CartanDatum.typeA 1)) k ζ i c
        t := by
  refine congrArg (RestrictedUq.ofLusztigForm _ k ζ) (Subtype.ext ?_)
  change Uq.mapSubdatum coweightHom (genericParameter ℚ) (kBinom _ _ _ c t) = kBinom _ _ _ c t
  rw [map_kBinom, Uq.mapSubdatum_K, Uq.mapSubdatum_K, map_neg, coweightHom.root_eq]
  rfl

variable [CharZero k] {ζ : kˣ}

section

variable (X : FinDimModule k (LusztigSpecialisation (typeA 1) ζ))

/-- The official quantum group of `SL₂` acts on a module of the proofs. -/
def rep : RestrictedUq sl2.latticeDatum k ζ →ₐ[k] Module.End k X :=
  X.action.comp ((RestrictedUq.otherEquiv (QuantumGroup.CartanDatum.typeA 1) k ζ).toAlgHom.comp
    (RestrictedUq.mapSubdatum coweightHom k ζ))

/-- The official `E^(r)` acts as the `E^(r)` of the proofs. -/
theorem rep_E (i : Fin 1) (r : ℕ) :
    rep X (RestrictedUq.E sl2.latticeDatum k ζ i r) = eAct X r := by
  obtain rfl := Subsingleton.elim i 0
  exact congrArg X.action ((congrArg _ (RestrictedUq.mapSubdatum_E coweightHom k ζ 0 r)).trans
    (RestrictedUq.otherEquiv_E (QuantumGroup.CartanDatum.typeA 1) k ζ 0 r))

/-- The official `F^(r)` acts as the `F^(r)` of the proofs. -/
theorem rep_F (i : Fin 1) (r : ℕ) :
    rep X (RestrictedUq.F sl2.latticeDatum k ζ i r) = fAct X r := by
  obtain rfl := Subsingleton.elim i 0
  exact congrArg X.action ((congrArg _ (RestrictedUq.mapSubdatum_F coweightHom k ζ 0 r)).trans
    (RestrictedUq.otherEquiv_F (QuantumGroup.CartanDatum.typeA 1) k ζ 0 r))

/-- The official `K_μ` acts as the `K ^ (μ 1)` of the proofs. -/
theorem rep_K (μ : ℤ →+ ℤ) : rep X (RestrictedUq.K sl2.latticeDatum k ζ μ) =
    X.action (ofForm (typeA 1) ζ (lusztigForm.K (typeA 1) (Finsupp.single 0 (μ 1)))) :=
  congrArg X.action ((congrArg _ (RestrictedUq.mapSubdatum_K coweightHom k ζ μ)).trans
    (RestrictedUq.otherEquiv_K (QuantumGroup.CartanDatum.typeA 1) k ζ _))

/-- The official binomial elements act as those of the proofs. -/
theorem rep_kBinomial (i : Fin 1) (c : ℤ) (t : ℕ) :
    rep X (RestrictedUq.kBinomial sl2.latticeDatum k ζ i c t) =
      X.action (ofForm (typeA 1) ζ (lusztigForm.kBinom (typeA 1) i c t)) :=
  congrArg X.action ((congrArg _ (mapSubdatum_kBinomial ζ i c t)).trans
    (RestrictedUq.otherEquiv_kBinomial (QuantumGroup.CartanDatum.typeA 1) k ζ i c t))

end

variable {X : FinDimModule k (LusztigSpecialisation (typeA 1) ζ)}

/-- Almost all `F^(m)` act by zero. -/
theorem exists_fAct_eq_zero (hX : IsTypeOne (typeA 1) ζ X) : ∃ B, ∀ m, B ≤ m → fAct X m = 0 := by
  classical
  obtain ⟨N, hN⟩ := ((finite_weights (V := X) (D := typeA 1) (ζ := ζ)).image
    fun μ => (μ 0).natAbs).bddAbove
  refine ⟨N + 1, fun m hm => ext_weight hX fun μ x hx => ?_⟩
  by_contra h
  have h1 : weightSpace (typeA 1) ζ X μ ≠ ⊥ := fun e => h (by
    rw [(Submodule.eq_bot_iff _).1 e x hx, map_zero, LinearMap.zero_apply])
  have h2 : weightSpace (typeA 1) ζ X (fun j => μ j - 2 * m) ≠ ⊥ := fun e =>
    h ((Submodule.eq_bot_iff _).1 e _ (fAct_mem hx m))
  have h3 : (μ 0).natAbs ≤ N := hN ⟨μ, h1, rfl⟩
  have h4 : (μ 0 - 2 * (m : ℤ)).natAbs ≤ N := hN ⟨_, h2, rfl⟩
  omega

/-- A module of type one of the proofs as an object of the official category `Rep_q(SL₂)`: the same
space, with the same weight spaces. -/
def lusztigRep (hX : IsTypeOne (typeA 1) ζ X) : LusztigRep sl2 k ζ where
  V := X
  ρ := rep X
  weight n := weightSpace (typeA 1) ζ X fun _ => n
  iSupIndep_weight := iSupIndep_weightSpace.comp fun _ _ h => congrFun h 0
  iSup_weight := by
    refine top_le_iff.1 (hX.ge.trans (iSup_le fun μ => ?_))
    rw [show μ = fun _ => μ 0 from funext fun i => congrArg μ (Subsingleton.elim _ _)]
    exact le_iSup (fun n : ℤ => weightSpace (typeA 1) ζ X fun _ => n) (μ 0)
  K_apply μ x v hv := by
    have h : μ x = μ 1 * x := by
      have := map_zsmul μ x 1
      rwa [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at this
    rw [rep_K, ← FinDimModule.smul_def, K_single_smul_of_mem hv, h]
    exact congrArg (fun u : kˣ => ((u ^ (μ 1 * x) : kˣ) : k) • v) (pow_one ζ)
  kBinomial_apply i c t x v hv := by
    rw [rep_kBinomial, ← FinDimModule.smul_def, kBinom_smul_of_mem hv, otherQChoose_eq]
    rfl
  E_mem i r x v hv := by
    have e : x + r • sl2.root i = x + 2 * r := congrArg (x + ·) ((nsmul_eq_mul _ _).trans
      (mul_comm _ _))
    rw [rep_E, e]
    exact eAct_mem hv r
  F_mem i r x v hv := by
    have e : x - r • sl2.root i = x - 2 * r := congrArg (x - ·) ((nsmul_eq_mul _ _).trans
      (mul_comm _ _))
    rw [rep_F, e]
    exact fAct_mem hv r
  finite_E i v := by
    refine (Set.finite_Iio (raisingBound hX)).subset fun r hr =>
      Set.mem_Iio.2 (lt_of_not_ge fun h => (Set.mem_ofPred_eq ▸ hr) ?_)
    rw [rep_E, eAct_eq_zero_of_le hX h, LinearMap.zero_apply]
  finite_F i v := by
    obtain ⟨B, hB⟩ := exists_fAct_eq_zero hX
    refine (Set.finite_Iio B).subset fun r hr =>
      Set.mem_Iio.2 (lt_of_not_ge fun h => (Set.mem_ofPred_eq ▸ hr) ?_)
    rw [rep_F, hB r h, LinearMap.zero_apply]

/-! ### The braiding -/

omit [CharZero k] in
/-- The coefficients of the official quasi-R-matrix. -/
theorem coefficient_eq (ζ : kˣ) (n : ℕ) :
    (-1) ^ n * ((ζ ^ (-(n.choose 2 : ℤ)) : kˣ) : k) * curlyQFactorial ζ n =
      rankOneRCoeffInv ζ n := by
  have h : rankOneRCoeff ζ n = ((ζ ^ (n.choose 2 : ℤ) : kˣ) : k) * curlyQFactorial ζ n := by
    induction n with
    | zero => simp [curlyQFactorial]
    | succ n ih =>
      have e : ((ζ ^ ((n + 1).choose 2 : ℤ) : kˣ) : k) =
          ((ζ ^ (n : ℤ) : kˣ) : k) * ((ζ ^ (n.choose 2 : ℤ) : kˣ) : k) := by
        rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.cast_add, zpow_add, Units.val_mul]
      rw [Canon.rankOneRCoeff_succ, ih, e, curlyQFactorial, curlyQFactorial,
        Finset.prod_range_succ, zpow_neg, ← Nat.cast_add_one, zpow_natCast ζ (n + 1)]
      ring
  have h2 : (n : ℤ) * ((n : ℤ) - 1) = 2 * (n.choose 2 : ℤ) := by
    have h := Nat.cast_choose_two ℚ n
    rw [eq_div_iff two_ne_zero, mul_comm] at h
    exact_mod_cast h.symm
  rw [rankOneRCoeffInv, h, h2, mul_assoc, mul_assoc, ← mul_assoc (Units.val _), ← Units.val_mul,
    ← zpow_add]
  congr 4
  ring

omit [CharZero k] in
/-- The official braiding on vectors of weights `μ` and `ν`. -/
theorem quasiRBraiding_tmul (s : kˣ) (V W : LusztigRep sl2 k (s ^ 2)) [Module.Finite k V.V]
    {μ ν : ℤ} {v : V.V} {w : W.V} (hv : v ∈ V.weight μ) (hw : w ∈ W.weight ν) :
    LusztigRep.quasiRBraiding (LusztigRep.sl2RibbonDatum k s) V W [0] (w ⊗ₜ[k] v) =
      unitZpow s (-(μ * ν)) • ∑ᶠ n : ℕ, rankOneRCoeffInv (s ^ 2) n •
        (V.ρ (RestrictedUq.F sl2.latticeDatum k (s ^ 2) 0 n) v ⊗ₜ[k]
          W.ρ (RestrictedUq.E sl2.latticeDatum k (s ^ 2) 0 n) w) := by
  have h : (s ^ 2) ^ sl2.cartan.d 0 = s ^ 2 := pow_one _
  rw [LusztigRep.quasiRBraiding, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, LusztigRep.quasiRMatrix, LinearMap.comp_apply,
    LusztigRep.bidegreeScale_tmul _ hv hw, map_smul, LusztigRep.quasiR_rankOne_apply_tmul,
    LusztigRep.sl2RibbonDatum_bicharacter, unitZpow, zpow_neg]
  simp only [h, coefficient_eq]

variable {s : kˣ} {X Y : FinDimModule k (LusztigSpecialisation (typeA 1) (s ^ 2))}
  (hX : IsTypeOne (typeA 1) (s ^ 2) X) (hY : IsTypeOne (typeA 1) (s ^ 2) Y)

/-- **The braiding of quantum `sl₂`.**  The braiding `X ⊗ Y → Y ⊗ X` of the proofs is inverse to
`τ ∘ c ∘ τ`, where `c : X ⊗ Y → Y ⊗ X` is the official braiding and `τ` exchanges the factors. -/
theorem rMatrixSwap_comp_quasiRBraiding :
    rMatrixSwap hX hY s ∘ₗ (TensorProduct.comm k Y X).toLinearMap ∘ₗ
      LusztigRep.quasiRBraiding (LusztigRep.sl2RibbonDatum k s) (lusztigRep hY) (lusztigRep hX)
        [0] ∘ₗ (TensorProduct.comm k Y X).toLinearMap = LinearMap.id := by
  refine ext_weight_tmul hY hX fun ν y hy μ x hx => ?_
  have hμ : μ = fun _ => μ 0 := funext fun i => congrArg μ (Subsingleton.elim _ _)
  have hν : ν = fun _ => ν 0 := funext fun i => congrArg ν (Subsingleton.elim _ _)
  obtain ⟨B, hB⟩ : ∃ B, ∀ (z : X) (m : ℕ), B + 1 ≤ m → eAct X m z = 0 :=
    ⟨raisingBound hX, fun z m hm => by
      rw [eAct_eq_zero_of_le hX (by omega), LinearMap.zero_apply]⟩
  have hfin : Module.Finite k (lusztigRep hY).V := inferInstanceAs (Module.Finite k Y)
  have hc : LusztigRep.quasiRBraiding (LusztigRep.sl2RibbonDatum k s) (lusztigRep hY)
      (lusztigRep hX) [0] (x ⊗ₜ[k] y) = unitZpow s (-(ν 0 * μ 0)) •
        ∑ n ∈ Finset.range (B + 1),
          rankOneRCoeffInv (s ^ 2) n • (fAct Y n y ⊗ₜ[k] eAct X n x) := by
    refine (quasiRBraiding_tmul s (lusztigRep hY) (lusztigRep hX) (hν ▸ hy : y ∈ _)
      (hμ ▸ hx : x ∈ _)).trans (congrArg _ ?_)
    refine (finsum_congr fun n => congrArg (rankOneRCoeffInv (s ^ 2) n • ·)
      (congrArg₂ (fun (f : Y →ₗ[k] Y) (g : X →ₗ[k] X) => f y ⊗ₜ[k] g x) (rep_F Y 0 n)
        (rep_E X 0 n))).trans (finsum_eq_sum_of_support_subset _ fun n hn => ?_)
    rw [Finset.coe_range, Set.mem_Iio]
    refine lt_of_not_ge fun h => hn ?_
    change rankOneRCoeffInv (s ^ 2) n • (fAct Y n y ⊗ₜ[k] eAct X n x) = 0
    rw [hB x n h, TensorProduct.tmul_zero, smul_zero]
  let T : ℕ → Y ⊗[k] X := fun N =>
    unitZpow s ((μ 0 + 2 * N) * (ν 0 - 2 * N)) • (fAct Y N y ⊗ₜ[k] eAct X N x)
  let g : ℕ → ℕ → Y ⊗[k] X := fun n m => (rankOneRCoeff (s ^ 2) m * rankOneRCoeffInv (s ^ 2) n *
    qBinom (s ^ 2) (n + m) n * qBinom (s ^ 2) (n + m) n) • T (n + m)
  have hg (n : ℕ) (hn : n < B + 1) : rMatrixSwap hX hY s (rankOneRCoeffInv (s ^ 2) n •
      (eAct X n x ⊗ₜ[k] fAct Y n y)) = ∑ m ∈ Finset.range (B + 1 - n), g n m := by
    rw [map_smul, rMatrixSwap_tmul hX hY (eAct_mem hx n) (fAct_mem hy n) (B := B + 1 - n)
      fun m hm => by rw [eAct_eAct, hB x _ (by omega), smul_zero], Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsymm := qBinom_symm (s ^ 2) (show n ≤ n + m by omega)
    have e : (μ 0 + 2 * (n : ℤ) + 2 * m) * (ν 0 - 2 * (n : ℤ) - 2 * m) =
        (μ 0 + 2 * ((n + m : ℕ) : ℤ)) * (ν 0 - 2 * ((n + m : ℕ) : ℤ)) := by
      push_cast
      ring
    rw [Nat.add_sub_cancel_left] at hsymm
    simp only [g, T]
    rw [eAct_eAct, fAct_fAct, TensorProduct.smul_tmul_smul, smul_smul, smul_smul, smul_smul,
      add_comm m n, hsymm, e]
    congr 1
    ring
  have hT (N : ℕ) (hN : N ≠ 0) : ∑ n ∈ Finset.range (N + 1), g n (N - n) = 0 := by
    have h : ∀ n ∈ Finset.range (N + 1), g n (N - n) = (rankOneRCoeff (s ^ 2) (N - n) *
        rankOneRCoeffInv (s ^ 2) n * qBinom (s ^ 2) N n * qBinom (s ^ 2) N n) • T N := by
      intro n hn
      simp only [g]
      rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hn)]
    rw [Finset.sum_congr rfl h, ← Finset.sum_smul,
      Canon.sum_rankOneRCoeff_mul_inv _ (Nat.one_le_iff_ne_zero.2 hN), zero_smul]
  have h0 : ∑ n ∈ Finset.range (0 + 1), g n (0 - n) = unitZpow s (μ 0 * ν 0) • (y ⊗ₜ[k] x) := by
    simp [g, T, rankOneRCoeffInv, eAct, fAct, lusztigForm.dividedE_zero, lusztigForm.dividedF_zero]
  refine (congrArg (fun t => rMatrixSwap hX hY s (TensorProduct.comm k Y X t)) hc).trans ?_
  rw [map_smul, map_sum, map_smul, map_sum]
  simp only [map_smul (TensorProduct.comm k Y X), TensorProduct.comm_tmul]
  rw [Finset.sum_congr rfl fun n hn => hg n (Finset.mem_range.1 hn), ← Finset.sum_range_diag_flip,
    Finset.sum_eq_single 0 (fun N _ => hT N) fun h => absurd (by simp) h, h0, smul_smul,
    unitZpow_mul, mul_comm (ν 0), neg_add_cancel, unitZpow, zpow_zero, Units.val_one, one_smul,
    LinearMap.id_apply]

end Published3.Links.RankOneBraiding
