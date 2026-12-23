/-
The anomaly of the category of SU(N) at level K.
-/
import Canon.TopologicalTheories.ConformalBlocks.Frame
import Canon.Lemmas.Export.Invariant.TypeALevelDimension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.Category
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.WeylGaussSum
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron
import Canon.Lemmas.Tilting.LowRank.Twist

/-!
# The anomaly of the category of `SU(N)` at level `K`

With `D` the positive root of the dimension and `Δ₋` the Gauss sum of the inverse twists of the
category of the skein modular functor, `D / Δ₋` is `exp(πi c / 4)`, `c` the central charge of
`sl(N)` at level `K`: the Gauss sum over the weights of a level is a sum over the alcove of the
phase of a weight times the square of its product of sines.

## Main results

* `FarTopology.ConformalBlocks.Skein.gaussSum_quantumGroup_typeA`: both Gauss sums of the
  category of the quantum group of type A at a level.
* `FarTopology.ConformalBlocks.Skein.positiveRoot_div_gaussSum_level`: the anomaly.
* `FarTopology.ConformalBlocks.Skein.zpow_neg_anomaly_eq_frameFactor`: its powers are the frame
  factors.
-/

open CategoryTheory MonoidalCategory Finset QuantumGroup QuantumGroup.CartanDatum

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

variable {n : ℕ}

/-- The coordinates `i ↦ ∑_{l ≥ i} (x l + 1)` of the weight `x + ρ`. -/
def tailSum (x : Fin n → ℤ) (i : Fin (n + 1)) : ℤ :=
  ∑ l : Fin n, if (i : ℕ) ≤ l then x l + 1 else 0

/-- They have the weight `x + ρ`. -/
theorem typeAWeight_tailSum (x : Fin n → ℤ) :
    typeAWeight n (tailSum x) = x + (typeA n).rho := by
  funext k
  rw [typeAWeight_apply, tailSum, tailSum, ← sum_sub_distrib, sum_eq_single k]
  · simp [rho]
  · intro i _ hi
    have hne : (i : ℕ) ≠ k := fun e => hi (Fin.ext e)
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · intro h
    exact absurd (mem_univ k) h

/-- The coordinates of `ρ`. -/
theorem tailSum_zero : tailSum (0 : Fin n → ℤ) = rhoPoint (n + 1) := by
  funext i
  simp only [tailSum, Pi.zero_apply]
  rw [Fin.sum_univ_eq_sum_range fun l => if (i : ℕ) ≤ l then (0 : ℤ) + 1 else 0,
    ← sum_filter, show (range n).filter ((i : ℕ) ≤ ·) = Ico (i : ℕ) n by ext; simp [and_comm],
    sum_const, Nat.card_Ico, nsmul_eq_mul, rhoPoint]
  have := i.isLt
  push_cast
  omega

/-- The last coordinate is `0`. -/
theorem tailSum_last (x : Fin n → ℤ) : tailSum x (Fin.last n) = 0 :=
  sum_eq_zero fun l _ => if_neg (by simp)

/-- For a non-negative weight the coordinates lie between `0` and `∑ x + n`. -/
theorem tailSum_le {x : Fin n → ℤ} (hx : ∀ l, 0 ≤ x l) (i : Fin (n + 1)) :
    0 ≤ tailSum x i ∧ tailSum x i ≤ ∑ l, x l + n := by
  refine ⟨sum_nonneg fun l _ => ?_, (sum_le_sum fun l _ => ?_).trans_eq
    (show ∑ l : Fin n, (x l + 1) = ∑ l, x l + n by simp [sum_add_distrib])⟩
  · have := hx l
    split_ifs <;> omega
  · have := hx l
    split_ifs <;> omega

/-- Non-negative weights have decreasing coordinates. -/
theorem tailSum_strictAnti {x : Fin n → ℤ} (hx : ∀ l, 0 ≤ x l) : StrictAnti (tailSum x) := by
  refine Fin.strictAnti_iff_succ_lt.2 fun l => ?_
  have h := congrFun (typeAWeight_tailSum x) l
  rw [typeAWeight_apply, Pi.add_apply] at h
  have := hx l
  simp only [rho] at h
  omega

/-- The coordinates are determined by the weight and the last one. -/
theorem eq_tailSum {y : Fin (n + 1) → ℤ} {x : Fin n → ℤ} (hlast : y (Fin.last n) = 0)
    (hy : typeAWeight n y = x + (typeA n).rho) : y = tailSum x := by
  funext i
  induction i using Fin.reverseInduction with
  | last => rw [hlast, tailSum_last]
  | cast l ih =>
    have h := congrFun (hy.trans (typeAWeight_tailSum x).symm) l
    rw [typeAWeight_apply, typeAWeight_apply] at h
    omega

/-- The product over pairs of coordinates is a power of `2` times Weyl's product of sines. -/
theorem pairSines_tailSum (κ : ℕ) (x : Fin n → ℤ) :
    pairSines κ (tailSum x) =
      2 ^ (Export.orderedPairs n).card * (typeA n).sinWeylProduct κ (x + (typeA n).rho) := by
  rw [Export.sinWeylProduct_typeA, pairSines, ← prod_const, ← prod_mul_distrib,
    Finset.prod_finset_product (Export.orderedPairs n) univ (fun i => Ioi i)
      (fun p => by simp [Export.orderedPairs])]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
  have hij : (i : ℕ) < j := Fin.lt_def.1 (mem_Ioi.1 hj)
  congr 4
  rw [← Int.cast_sub, tailSum, tailSum, ← sum_sub_distrib, Export.pairForm, sum_filter]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [Pi.add_apply, rho]
  split_ifs <;> omega

/-- The twist exponent of a weight is a difference of the phases of `x + ρ` and `ρ`. -/
theorem twistExponent_eq (x : Fin n → ℤ) :
    (typeA n).scaledWeightForm x x + 2 * (typeA n).scaledWeightForm x (typeA n).rho =
      (((n : ℤ) + 1) * ∑ k, tailSum x k ^ 2 - (∑ k, tailSum x k) ^ 2) -
        (((n : ℤ) + 1) * ∑ k, rhoPoint (n + 1) k ^ 2 - (∑ k, rhoPoint (n + 1) k) ^ 2) := by
  have hρ : typeAWeight n (rhoPoint (n + 1)) = (typeA n).rho := by
    rw [← tailSum_zero, typeAWeight_tailSum, zero_add]
  have hx : typeAWeight n (tailSum x - rhoPoint (n + 1)) = x := by
    rw [map_sub, typeAWeight_tailSum, hρ, add_sub_cancel_right]
  conv_lhs => rw [← hx, ← hρ]
  simp only [scaledWeightForm_typeAWeight, Pi.sub_apply, pow_two, sub_mul, mul_sub,
    sum_sub_distrib, mul_comm (rhoPoint (n + 1) _) (tailSum x _)]
  ring

open Complex in
/-- **The Gauss sums of the category of the quantum group of `sl(n+1)` at level `K`.** -/
theorem gaussSum_quantumGroup_typeA (K : ℕ) (hn : 1 ≤ n) (s : ℂˣ)
    (hs : (s : ℂ) = cexp (Real.pi * I / ((n + 1 : ℕ) * (K + (n + 1) : ℕ))))
    [BraidedCategory (Tilting.quantumGroupCategory (typeA n) (s ^ (typeA n).index))]
    [RightRigidCategory (Tilting.quantumGroupCategory (typeA n) (s ^ (typeA n).index))]
    {θ : 𝟭 (Tilting.quantumGroupCategory (typeA n) (s ^ (typeA n).index)) ≅
      𝟭 (Tilting.quantumGroupCategory (typeA n) (s ^ (typeA n).index))}
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon (typeA n) s θ)
    (hmod : TensorCat.IsModular ℂ θ)
    (hcard : Nat.card ((typeA n).levelWeights K) = Nat.card
      (TensorCat.SimpleClass (Tilting.quantumGroupCategory (typeA n) (s ^ (typeA n).index)))) :
    ∃ R : ℝ, 0 < R ∧
      TensorCat.gaussSum ℂ θ 1 = R * cexp (Real.pi * I * centralCharge (n + 1) K / 4) ∧
      TensorCat.gaussSum ℂ θ (-1) = R * cexp (-(Real.pi * I * centralCharge (n + 1) K / 4)) := by
  have hC := isSimple_typeA hn
  set κ := K + (n + 1) with hκdef
  have : NeZero κ := ⟨by omega⟩
  have hκ : (typeA n).dualCoxeterNumber ≤ κ := by rw [typeA_dualCoxeterNumber]; omega
  have hlac : (typeA n).lacingNumber = 1 := typeA_lacingNumber hn
  have hs' : (s : ℂ) = cexp (Real.pi * I / ((typeA n).lacingNumber * κ * (typeA n).index)) := by
    rw [hs, hlac, index_typeA]
    push_cast
    ring_nf
  have hlev : (typeA n).alcove ((typeA n).lacingNumber * κ) = (typeA n).levelWeights K := by
    rw [← Tilting.alcove_lacingNumber_mul_eq_levelWeights (typeA n) hC K,
      typeA_dualCoxeterNumber]
  have := hmod.1.1
  have hfin : Finite (TensorCat.SimpleClass
      (Tilting.quantumGroupCategory (typeA n) (s ^ (typeA n).index))) := hmod.2.1
  let _ := Fintype.ofFinite (TensorCat.SimpleClass
      (Tilting.quantumGroupCategory (typeA n) (s ^ (typeA n).index)))
  choose x hx T hT hiso htw using fun a : TensorCat.SimpleClass
      (Tilting.quantumGroupCategory (typeA n) (s ^ (typeA n).index)) =>
    Tilting.quantumGroupCategory.exists_twistScalar_eq_of_eq_exp (typeA n) hC hκ hs' hθ a.out
      inferInstance
  let φ : TensorCat.SimpleClass (Tilting.quantumGroupCategory (typeA n) (s ^ (typeA n).index)) →
      (typeA n).levelWeights K := fun a => ⟨x a, hlev ▸ hx a⟩
  have hinj : Function.Injective φ := fun a b h => by
    have hxab : x a = x b := congrArg Subtype.val h
    obtain ⟨e⟩ := Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType (typeA n)
      (s ^ (typeA n).index) hC.1 (hT a) (hxab ▸ hT b)
    rw [← Quotient.out_eq a, ← Quotient.out_eq b]
    exact Quotient.sound ⟨(hiso a).some ≪≫
      (Tilting.quantumGroupCategory.functor (typeA n) (s ^ (typeA n).index)).mapIso
        ((Tilting.quantumGroupCategory.tilting (typeA n) (s ^ (typeA n).index)).isoMk e) ≪≫
      (hiso b).some.symm⟩
  have : Finite ((typeA n).levelWeights K) := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact Nat.card_ne_zero.2 ⟨⟨Quotient.mk _ ⟨𝟙_ _, hmod.1.1.simple_unit⟩⟩, hfin⟩)
  have hφ : Function.Bijective φ := hinj.bijective_of_nat_card_le hcard.le
  let _ := Fintype.ofFinite ((typeA n).levelWeights K)
  set P := pairSines κ (rhoPoint (n + 1)) with hP
  have hPpos : 0 < P := by
    rw [hP, ← tailSum_zero, pairSines_tailSum]
    exact mul_pos (by positivity) (hC.sinWeylProduct_add_rho_pos
      (fun i => (hC.d_dvd_lacingNumber i).mul_right κ |>.trans (by rw [hlac, one_mul]))
      (by simpa [hlac] using Tilting.zero_mem_alcove_lacingNumber_mul hC hκ))
  have hd : ∀ a, TensorCat.ribbonScalarDim ℂ θ a.out =
      ((pairSines κ (tailSum (x a)) / P : ℝ) : ℂ) := fun a => by
    rw [TensorCat.ribbonScalarDim_eq_of_iso ℂ θ (hiso a).some,
      Tilting.quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim (typeA n) hC hκ hs'
        hθ (hx a) (hT a), hP, ← tailSum_zero, pairSines_tailSum, pairSines_tailSum,
      mul_div_mul_left _ _ (by positivity), zero_add, hlac, one_mul]
    rfl
  have ht : ∀ a, TensorCat.twistScalar ℂ θ a.out =
      weightPhase κ (tailSum (x a)) / weightPhase κ (rhoPoint (n + 1)) := fun a => by
    rw [htw a, Units.val_zpow_eq_zpow_val, hs, ← exp_int_mul, twistExponent_eq, weightPhase,
      weightPhase, ← exp_sub]
    congr 1
    push_cast
    ring
  set S := ∑ y ∈ alcovePoints n κ, alcoveTerm κ (fun i => ((y i : ℕ) : ℤ)) with hS
  have hsum : ∑ a, weightPhase κ (tailSum (x a)) *
      ((pairSines κ (tailSum (x a)) : ℝ) : ℂ) ^ 2 = S := by
    rw [hφ.sum_comp fun w : (typeA n).levelWeights K =>
      weightPhase κ (tailSum w.1) * ((pairSines κ (tailSum w.1) : ℝ) : ℂ) ^ 2]
    have hw : ∀ w : (typeA n).levelWeights K, (∀ i, 0 ≤ w.1 i) ∧ ∑ i, w.1 i ≤ K := fun w =>
      (mem_levelWeights_typeA_iff hn).1 w.2
    have hlt : ∀ (w : (typeA n).levelWeights K) i, (tailSum w.1 i).toNat < κ := fun w i => by
      have h1 := tailSum_le (hw w).1 i
      have h2 := (hw w).2
      omega
    have hcast : ∀ (w : (typeA n).levelWeights K),
        (fun i => (((⟨_, hlt w i⟩ : Fin κ) : ℕ) : ℤ)) = tailSum w.1 := fun w =>
      funext fun i => Int.toNat_of_nonneg (tailSum_le (hw w).1 i).1
    have hback : ∀ y ∈ alcovePoints n κ, (fun l : Fin n => ((y l.castSucc : ℕ) : ℤ) -
        (y l.succ : ℕ) - 1) ∈ (typeA n).levelWeights K := fun y hy => by
      obtain ⟨-, ha, h0⟩ := mem_filter.1 hy
      have hnn : ∀ l : Fin n, 0 ≤ ((y l.castSucc : ℕ) : ℤ) - (y l.succ : ℕ) - 1 := fun l => by
        have : (y l.succ : ℕ) < y l.castSucc := ha Fin.castSucc_lt_succ
        omega
      refine (mem_levelWeights_typeA_iff hn).2 ⟨hnn, ?_⟩
      have h1 := eq_tailSum (y := fun i => ((y i : ℕ) : ℤ))
        (x := fun l => ((y l.castSucc : ℕ) : ℤ) - (y l.succ : ℕ) - 1) (by simp [h0])
        (funext fun l => by simp [typeAWeight_apply, rho])
      have h2 : ∑ l : Fin n, ((((y l.castSucc : ℕ) : ℤ) - (y l.succ : ℕ) - 1) + 1) =
          ((y 0 : ℕ) : ℤ) := by
        rw [congrFun h1 0, tailSum]
        exact sum_congr rfl fun l _ => (if_pos (by simp)).symm
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_one] at h2
      have := (y 0).isLt
      omega
    refine sum_bij' (fun w _ i => (⟨_, hlt w i⟩ : Fin κ)) (fun y hy => ⟨_, hback y hy⟩)
      ?_ (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro w _
      refine mem_filter.2 ⟨mem_univ _, fun a b hab => ?_, Fin.ext ?_⟩
      · have := tailSum_strictAnti (hw w).1 hab
        have := (tailSum_le (hw w).1 b).1
        show (tailSum w.1 b).toNat < (tailSum w.1 a).toNat
        omega
      · simp [tailSum_last]
    · intro w _
      refine Subtype.ext (funext fun l => ?_)
      have h := congrFun (typeAWeight_tailSum w.1) l
      rw [typeAWeight_apply, Pi.add_apply] at h
      simp only [rho] at h
      have e1 := congrFun (hcast w) l.castSucc
      have e2 := congrFun (hcast w) l.succ
      simp only at e1 e2 ⊢
      omega
    · intro y hy
      obtain ⟨-, -, h0⟩ := mem_filter.1 hy
      have h1 := eq_tailSum (y := fun i => ((y i : ℕ) : ℤ))
        (x := fun l => ((y l.castSucc : ℕ) : ℤ) - (y l.succ : ℕ) - 1) (by simp [h0])
        (funext fun l => by simp [typeAWeight_apply, rho])
      funext i
      refine Fin.ext ?_
      have e := congrFun h1 i
      simp only at e ⊢
      omega
    · intro w _
      rw [alcoveTerm, hcast w, weylNormSq_eq]
  have hphase : weightPhase κ (rhoPoint (n + 1)) = cexp (Real.pi * I *
      (((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - 1) / (12 * κ))) := by
    have hrev : rhoPoint (n + 1) =
        (fun k : Fin (n + 1) => ((k : ℕ) : ℤ)) ∘ Fin.revPerm := funext fun k => by
      simp only [rhoPoint, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
      have := k.isLt
      omega
    rw [hrev, weightPhase_comp, weightPhase]
    congr 1
    simp only [Int.cast_natCast, sum_sq_fin, sum_id_fin]
    push_cast
    have : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne κ)
    have : ((n : ℂ) + 1) ≠ 0 := n.cast_add_one_ne_zero
    field_simp
    ring
  have hplus : TensorCat.gaussSum ℂ θ 1 =
      ((√((n + 1 : ℕ) : ℝ) * √(κ : ℝ) ^ n / P : ℝ) : ℂ) *
        cexp (Real.pi * I * centralCharge (n + 1) K / 4) := by
    rw [hmod.1.gaussSum_eq_sum ℂ]
    have e : ∀ a, TensorCat.twistScalar ℂ θ a.out ^ ((1 : ℤˣ) : ℤ) *
        TensorCat.ribbonScalarDim ℂ θ a.out ^ 2 =
        weightPhase κ (tailSum (x a)) * ((pairSines κ (tailSum (x a)) : ℝ) : ℂ) ^ 2 /
          (weightPhase κ (rhoPoint (n + 1)) * (P : ℂ) ^ 2) := fun a => by
      rw [Units.val_one, zpow_one, hd, ht, ofReal_div, div_pow, div_mul_div_comm]
    rw [sum_congr rfl fun a _ => e a, ← sum_div, hsum, hS, sum_alcove_phase_mul_normSq, hphase,
      mul_comm (Complex.ofReal _) _, mul_div_mul_comm, ← exp_sub, mul_comm]
    have hP0 : (P : ℂ) ≠ 0 := ofReal_ne_zero.2 hPpos.ne'
    have hexp : cexp (Real.pi * I * ((n : ℂ) / 4 + ((n : ℂ) + 1) * n / 4 -
          ((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - 1) / (6 * κ)) -
        Real.pi * I * (((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - 1) / (12 * κ))) =
        cexp (Real.pi * I * centralCharge (n + 1) K / 4) := by
      congr 1
      simp only [centralCharge, hκdef]
      have : ((K : ℂ) + ((n : ℂ) + 1)) ≠ 0 := by
        exact_mod_cast (show K + (n + 1) ≠ 0 by omega)
      push_cast
      field_simp
      ring
    rw [← hP, hexp]
    push_cast
    field_simp
  refine ⟨√((n + 1 : ℕ) : ℝ) * √(κ : ℝ) ^ n / P, div_pos (mul_pos (by positivity)
    (pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos κ))) n)) hPpos, hplus, ?_⟩
  have hconj : TensorCat.gaussSum ℂ θ (-1) =
      starRingEnd ℂ (TensorCat.gaussSum ℂ θ 1) := by
    rw [hmod.1.gaussSum_eq_sum ℂ, hmod.1.gaussSum_eq_sum ℂ, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Units.val_neg, Units.val_one, zpow_one, zpow_neg_one, map_mul, map_pow, hd, conj_ofReal,
      ht, weightPhase, weightPhase, ← exp_sub, ← exp_neg, ← exp_conj]
    congr 2
    simp only [map_sub, map_div₀, map_mul, map_pow, map_sum, map_intCast, map_natCast, conj_I,
      conj_ofReal]
    ring
  rw [hconj, hplus, map_mul, conj_ofReal, ← exp_conj]
  congr 2
  simp [centralCharge, conj_I, conj_ofReal, map_div₀, map_mul, map_sub, map_pow, map_add,
    map_ofNat, neg_div]

open Complex in
/-- **The anomaly `D / Δ₋` of the category of `SU(N)` at level `K` is `exp(πi c / 4)`.** -/
theorem positiveRoot_div_gaussSum_level {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    let θ := TensorCat.additiveTwist
      (Homfly.SUNSkeinCategory.twist (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K))
    (positiveRoot (TensorCat.premodularDim ℂ θ) : ℂ) / TensorCat.gaussSum ℂ θ (-1) =
      cexp (Real.pi * I * centralCharge N K / 4) := by
  intro θ
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨hmod, e, -⟩ := SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein
    (k := ℂ) hN hK _ _ (isPrimitiveRoot_level hN hK).1 (isPrimitiveRoot_level hN hK).2
  obtain ⟨⟨b, r, θQ, hθQ, hmodQ, hdim, hgauss, -⟩, -⟩ :=
    Homfly.exists_unitaryModel_sunSkein (n + 1) K hN hK (levelFraming (n + 1) K)
      (levelParameter (n + 1) K) rfl rfl (typeA n) rfl (fun _ => rfl) hmod (Nat.card_congr e).symm
  have hs : (((levelFraming (n + 1) K)⁻¹ : ℂˣ) : ℂ) =
      cexp (Real.pi * I / ((n + 1 : ℕ) * (K + (n + 1) : ℕ))) := by
    rw [Units.val_inv_eq_inv_val, levelFraming, Units.val_mk0, ← exp_neg]
    push_cast
    ring_nf
  obtain ⟨-, -, -, -, -, -, -, eQ, -⟩ := Verlinde.exists_levelCategory (typeA n)
    (isSimple_typeA hn) K (levelFraming (n + 1) K)⁻¹ (by
      rw [hs, typeA_lacingNumber hn, typeA_dualCoxeterNumber, index_typeA]
      push_cast
      ring_nf)
  obtain ⟨R, hR, hp, hm⟩ :=
    gaussSum_quantumGroup_typeA K hn _ hs hθQ hmodQ (Nat.card_congr eQ)
  have := hmodQ.1.1
  let _ := @Fintype.ofFinite _ hmodQ.2.1
  have hdimR : TensorCat.premodularDim ℂ θQ = ((R ^ 2 : ℝ) : ℂ) := by
    rw [← hmodQ.gaussSum_mul_gaussSum, hp, hm, mul_mul_mul_comm, ← exp_add, add_neg_cancel,
      exp_zero, mul_one, ofReal_pow, sq]
  have hg : TensorCat.gaussSum ℂ θ (-1) = TensorCat.gaussSum ℂ θQ (-1) := hgauss (-1)
  rw [show TensorCat.premodularDim ℂ θ = _ from hdim.trans hdimR, hg, hm, positiveRoot, ofReal_re,
    Real.sqrt_sq hR.le, ← div_div, div_self (ofReal_ne_zero.2 hR.ne'), one_div, ← exp_neg, neg_neg]

open Complex in
/-- **The powers of the anomaly are the frame factors**: `(id, s)` acts by
`exp(-πi c s / 4)`. -/
theorem zpow_neg_anomaly_eq_frameFactor {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (s : ℤ) :
    let θ := TensorCat.additiveTwist
      (Homfly.SUNSkeinCategory.twist (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K))
    ((positiveRoot (TensorCat.premodularDim ℂ θ) : ℂ) / TensorCat.gaussSum ℂ θ (-1)) ^ (-s) =
      frameFactor (centralCharge N K) 0 s := by
  intro θ
  rw [positiveRoot_div_gaussSum_level hN hK, ← exp_int_mul, frameFactor]
  congr 1
  push_cast
  ring

end FarTopology.ConformalBlocks.Skein

end
