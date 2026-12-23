/-
Wedge, splitting, pairings and pivot of the quantum exterior powers commute with `U_q(sl_n)`.
-/
import Canon.QuantumGroup.ExteriorPower
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Duality
import Canon.Lemmas.QuantumGroup.HopfAlgebra

/-!
# The maps of quantum exterior powers are homomorphisms of representations

* `QuantumGroup.exteriorPower.toWedge`: the degree `k` part inside the wedges on all subsets.
* `QuantumGroup.exteriorPower.isRepHom_wedge`, `isRepHom_comultiply`,
  `isRepHom_complementPairing`, `isRepHom_top`: wedge, comultiplication, pairing of complementary
  degrees and the wedge of all letters commute with the action.
* `QuantumGroup.exteriorPower.isRepHom_pivotPairing`, `isRepHom_pivotCopairing`: so do the
  pairing and copairing through `K_{2ρ}`.
-/

open TensorProduct HopfAlgebra

namespace QuantumGroup

namespace exteriorPower

variable {K : Type} [Field K] {n : ℕ} (k l : ℕ) (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The two letters of a node are neighbours. -/
theorem lower_covBy_upper (i : Fin (n - 1)) : lower i ⋖ upper i :=
  ⟨Fin.lt_def.2 (Nat.lt_succ_self _), fun c h h' => by
    simp only [lower, upper, Fin.lt_def] at h h'
    omega⟩

/-- The vectors of degree `k` as combinations of subsets. -/
noncomputable def toWedge : (Subsets n k →₀ K) →ₗ[K] (Finset (Fin n) →₀ K) :=
  Finsupp.lmapDomain K K Subtype.val

/-- A basis vector as a subset. -/
@[simp] theorem toWedge_single (S : Subsets n k) (c : K) :
    toWedge k (Finsupp.single S c) = Finsupp.single S.1 c :=
  Finsupp.mapDomain_single

/-- A vector of degree `k` is determined by its combination of subsets. -/
theorem toWedge_injective : Function.Injective (toWedge (K := K) (n := n) k) :=
  Finsupp.mapDomain_injective Subtype.val_injective

/-- The coordinates of a vector of degree `k`. -/
theorem toWedge_apply (w : Subsets n k →₀ K) (S : Subsets n k) : toWedge k w S.1 = w S :=
  Finsupp.mapDomain_apply Subtype.val_injective w S

/-- Replacing a letter, read on subsets. -/
theorem toWedge_move (x y : Fin n) (w : Subsets n k →₀ K) :
    toWedge k (move k x y w) = ExteriorWebs.move x y (toWedge k w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single S c =>
    rw [move_single, map_smul, toWedge_single, ← Finsupp.smul_single_one S.1, map_smul,
      show (Finsupp.single S.1 (1 : K)) = ExteriorWebs.bas S.1 from rfl, ExteriorWebs.move_bas]
    congr 1
    by_cases h : y ∈ S.1 ∧ x ∉ S.1
    · obtain ⟨T, hT, e⟩ := moved_of (K := K) k h
      rw [e, toWedge_single, ExteriorWebs.moveBas, if_pos h, hT]
      rfl
    · rw [moved_of_not (K := K) k h, map_zero, ExteriorWebs.moveBas, if_neg h]

/-- The generator `E_i` on subsets. -/
theorem toWedge_rep_E (i : Fin (n - 1)) (w : Subsets n k →₀ K) :
    toWedge k ((rep n k q hq.out) (Uq.E K q _ i) w) =
      ExteriorWebs.move (lower i) (upper i) (toWedge k w) := by
  rw [show (rep n k q hq.out) (Uq.E K q _ i) = move k (lower i) (upper i) from
    by rw [rep]; apply Uq.liftRootLattice_E]
  exact toWedge_move k _ _ w

/-- The generator `F_i` on subsets. -/
theorem toWedge_rep_F (i : Fin (n - 1)) (w : Subsets n k →₀ K) :
    toWedge k ((rep n k q hq.out) (Uq.F K q _ i) w) =
      ExteriorWebs.move (upper i) (lower i) (toWedge k w) := by
  rw [show (rep n k q hq.out) (Uq.F K q _ i) = move k (upper i) (lower i) from
    by rw [rep]; apply Uq.liftRootLattice_F]
  exact toWedge_move k _ _ w

/-- `K_i` is the torus operator. -/
theorem rep_K_single (i : Fin (n - 1)) :
    (rep n k q hq.out) (Uq.K K q _ (Finsupp.single i (1 : ℤ))) =
      diagonal k q fun S => torusExponent i S.1 := by
  rw [rep]
  apply Uq.liftRootLattice_K_single

omit hq in
/-- A torus operator, read on subsets. -/
theorem toWedge_diagonal (i : Fin (n - 1)) (w : Subsets n k →₀ K) :
    toWedge k (diagonal k q (fun S => torusExponent i S.1) w) =
      ExteriorWebs.torus q (lower i) (upper i) (toWedge k w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single S c =>
    rw [diagonal_single, toWedge_single, toWedge_single, ← Finsupp.smul_single_one S.1 c, map_smul,
      show (Finsupp.single S.1 (1 : K)) = ExteriorWebs.bas S.1 from rfl, ExteriorWebs.torus_bas,
      smul_smul, ← Finsupp.smul_single_one S.1 (c * _)]
    rfl

/-- The generator `K_i` on subsets. -/
theorem toWedge_rep_K (i : Fin (n - 1)) (w : Subsets n k →₀ K) :
    toWedge k ((rep n k q hq.out) (Uq.K K q _ (Finsupp.single i (1 : ℤ))) w) =
      ExteriorWebs.torus q (lower i) (upper i) (toWedge k w) := by
  rw [rep_K_single]
  exact toWedge_diagonal k q i w

/-- The inverse of `K_i` on subsets. -/
theorem toWedge_rep_K_neg (i : Fin (n - 1)) (w : Subsets n k →₀ K) :
    toWedge k ((rep n k q hq.out) (Uq.K K q _ (-Finsupp.single i (1 : ℤ))) w) =
      ExteriorWebs.torus q (upper i) (lower i) (toWedge k w) := by
  have h := toWedge_rep_K k q i ((rep n k q hq.out) (Uq.K K q _ (-Finsupp.single i (1 : ℤ))) w)
  rw [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, map_one,
    Module.End.one_apply] at h
  rw [h, ExteriorWebs.torus_torus]

omit hq in
/-- A linear map commutes with `U_q(sl_n)` as soon as it commutes with the `E_i`, the `F_i` and
the `K_i`. -/
theorem isRepHom_of_generators {V W : Type} [AddCommMonoid V] [Module K V] [AddCommMonoid W]
    [Module K W] {ρ : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K]
        Module.End K V}
    {σ : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K] Module.End K W}
    {f : V →ₗ[K] W}
    (hE : ∀ i x, f (ρ (Uq.E K q _ i) x) = σ (Uq.E K q _ i) (f x))
    (hF : ∀ i x, f (ρ (Uq.F K q _ i) x) = σ (Uq.F K q _ i) (f x))
    (hK : ∀ i x, f (ρ (Uq.K K q _ (Finsupp.single i (1 : ℤ))) x) =
        σ (Uq.K K q _ (Finsupp.single i (1 : ℤ))) (f x)) :
    Hopf.IsRepHom ρ σ f := by
  refine Hopf.isRepHom_of_adjoin_eq_top Uq.adjoin_generators ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · exact LinearMap.ext (hE i)
  · exact LinearMap.ext (hF i)
  · refine LinearMap.ext ?_
    induction μ using Finsupp.induction_linear with
    | zero => simp [Uq.K_zero]
    | add a b ha hb =>
      intro x
      simp only [LinearMap.comp_apply, ← Uq.K_mul_K, map_mul, Module.End.mul_apply] at ha hb ⊢
      rw [ha, hb]
    | single i z =>
      induction z using Int.induction_on with
      | zero => simp [Uq.K_zero]
      | succ z hz =>
        intro x
        simp only [LinearMap.comp_apply, Finsupp.single_add, ← Uq.K_mul_K, map_mul,
          Module.End.mul_apply] at hz ⊢
        rw [hz, hK]
      | pred z hz =>
        intro x
        simp only [LinearMap.comp_apply, sub_eq_add_neg, Finsupp.single_add, Finsupp.single_neg,
          ← Uq.K_mul_K, map_mul, Module.End.mul_apply] at hz ⊢
        rw [hz]
        congr 1
        have h := hK i (ρ (Uq.K K q _ (-Finsupp.single i (1 : ℤ))) x)
        rw [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K, add_neg_cancel, Uq.K_zero,
          map_one, Module.End.one_apply] at h
        rw [h, ← Module.End.mul_apply, ← map_mul, Uq.K_mul_K, neg_add_cancel, Uq.K_zero,
          map_one, Module.End.one_apply]

omit hq in
/-- `E_i` on a tensor product: `E ⊗ K + 1 ⊗ E`. -/
theorem tensorRep_E {V W : Type} [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (ρ : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K] Module.End K V)
    (σ : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K] Module.End K W)
        (i : Fin (n - 1)) (x : V) (y : W) :
    Hopf.tensorRep ρ σ (Uq.E K q _ i) (x ⊗ₜ y) =
      ρ (Uq.E K q _ i) x ⊗ₜ σ (Uq.K K q _ (Finsupp.single i (1 :
          ℤ))) y + x ⊗ₜ σ (Uq.E K q _ i) y := by
  rw [Hopf.tensorRep_eq_extTensorRep, Uq.comul_apply, Uq.comul_E, map_add,
    Hopf.extTensorRep_tmul, Hopf.extTensorRep_tmul, LinearMap.add_apply, map_tmul, map_tmul,
    map_one, Module.End.one_apply]
  rfl

omit hq in
/-- `F_i` on a tensor product: `F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem tensorRep_F {V W : Type} [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (ρ : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K] Module.End K V)
    (σ : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K] Module.End K W)
        (i : Fin (n - 1)) (x : V) (y : W) :
    Hopf.tensorRep ρ σ (Uq.F K q _ i) (x ⊗ₜ y) =
      ρ (Uq.F K q _ i) x ⊗ₜ y + ρ (Uq.K K q _ (-Finsupp.single i (1 :
          ℤ))) x ⊗ₜ σ (Uq.F K q _ i) y := by
  rw [Hopf.tensorRep_eq_extTensorRep, Uq.comul_apply, Uq.comul_F, map_add,
    Hopf.extTensorRep_tmul, Hopf.extTensorRep_tmul, LinearMap.add_apply, map_tmul, map_tmul,
    map_one, Module.End.one_apply]
  rfl

omit hq in
/-- `K_i` on a tensor product: `K ⊗ K`. -/
theorem tensorRep_K {V W : Type} [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (ρ : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K] Module.End K V)
    (σ : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K] Module.End K W)
        (i : Fin (n - 1)) (x : V) (y : W) :
    Hopf.tensorRep ρ σ (Uq.K K q _ (Finsupp.single i (1 : ℤ))) (x ⊗ₜ y) =
      ρ (Uq.K K q _ (Finsupp.single i (1 : ℤ))) x ⊗ₜ σ (Uq.K K q _ (Finsupp.single i (1 :
          ℤ))) y := by
  rw [Hopf.tensorRep_eq_extTensorRep, Uq.comul_apply, Uq.comul_K, Hopf.extTensorRep_tmul,
    map_tmul]

omit hq in
/-- The wedge is the merge on subsets. -/
theorem toWedge_wedge (z : (Subsets n k →₀ K) ⊗[K] (Subsets n l →₀ K)) :
    toWedge (k + l) (wedge q k l z) =
      ExteriorWebs.mul q (TensorProduct.map (toWedge k) (toWedge l) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [add_tmul, map_add, hf, hg]
    | single S a =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [tmul_add, map_add, hf, hg]
      | single T b =>
        by_cases h : Disjoint S.1 T.1 <;>
          simp [wedge, ExteriorWebs.mul, ExteriorWebs.mulBas, ExteriorWebs.signPow,
            ExteriorWebs.bas, h]

/-- The wedge commutes with the action. -/
theorem isRepHom_wedge :
    Hopf.IsRepHom (Hopf.tensorRep (rep n k q hq.out) (rep n l q hq.out))
      (rep n (k + l) q hq.out) (wedge q k l) := by
  apply isRepHom_of_generators q <;> intro i z <;>
    refine TensorProduct.induction_on z (by simp) (fun x y => ?_)
      (fun a b ha hb => by rw [map_add, map_add, ha, hb, map_add, map_add]) <;>
    apply toWedge_injective
  · rw [tensorRep_E, toWedge_rep_E, toWedge_wedge, toWedge_wedge]
    have h := LinearMap.congr_fun
      (ExteriorWebs.mul_comp_comulE q (lower_covBy_upper i)) (toWedge k x ⊗ₜ toWedge l y)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_tmul, LinearMap.id_apply] at h
    simp only [map_add, map_tmul, toWedge_rep_E, toWedge_rep_K]
    rw [← map_add]
    exact h
  · rw [tensorRep_F, toWedge_rep_F, toWedge_wedge, toWedge_wedge]
    have h := LinearMap.congr_fun
      (ExteriorWebs.mul_comp_comulF q (lower_covBy_upper i)) (toWedge k x ⊗ₜ toWedge l y)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_tmul, LinearMap.id_apply] at h
    simp only [map_add, map_tmul, toWedge_rep_F, toWedge_rep_K_neg]
    rw [← map_add]
    exact h
  · rw [tensorRep_K, toWedge_rep_K, toWedge_wedge, toWedge_wedge]
    simp only [map_tmul, toWedge_rep_K]
    exact LinearMap.congr_fun (ExteriorWebs.mul_comp_torus q (lower i) (upper i))
      (toWedge k x ⊗ₜ toWedge l y)

omit hq in
/-- The comultiplication is the split on subsets. -/
theorem toWedge_comultiply (w : Subsets n (k + l) →₀ K) :
    TensorProduct.map (toWedge k) (toWedge l) (comultiply q k l w) =
      ExteriorWebs.split q k (toWedge (k + l) w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single S c =>
    rw [toWedge_single, ← Finsupp.smul_single_one S.1, ← Finsupp.smul_single_one S, map_smul,
      map_smul, map_smul, comultiply, Finsupp.linearCombination_single, one_smul, map_smul,
      map_sum, show (Finsupp.single S.1 (1 : K)) = ExteriorWebs.bas S.1 from rfl,
      ExteriorWebs.split_bas, ExteriorWebs.splitBas, S.2, Nat.add_sub_cancel_left,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Subsets n k => T.1 ⊆ S.1),
      Finset.sum_eq_zero (s := Finset.univ.filter fun T : Subsets n k => ¬T.1 ⊆ S.1)
        (fun T hT => by rw [dif_neg (Finset.mem_filter.1 hT).2, map_zero]), add_zero]
    congr 2
    refine Finset.sum_bij (fun T _ => T.1) (fun T hT => Finset.mem_powersetCard.2
      ⟨(Finset.mem_filter.1 hT).2, T.2⟩) (fun _ _ _ _ h => Subtype.ext h)
      (fun T hT => ⟨⟨T, (Finset.mem_powersetCard.1 hT).2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_powersetCard.1 hT).1⟩, rfl⟩)
      fun T hT => ?_
    rw [dif_pos (Finset.mem_filter.1 hT).2, map_smul, map_tmul, toWedge_single, toWedge_single]
    simp [ExteriorWebs.signPow, ExteriorWebs.bas, ← inv_pow, inv_neg]

/-- A pair of vectors of degrees `k`, `l` is determined by its combination of pairs of subsets. -/
theorem map_toWedge_injective :
    Function.Injective (TensorProduct.map (toWedge (K := K) (n := n) k) (toWedge (n := n) l)) := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 (toWedge_injective (K := K) (n := n) k))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 (toWedge_injective (K := K) (n := n) l))
  exact Function.LeftInverse.injective (g := TensorProduct.map f g) fun z => by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hf, hg, TensorProduct.map_id,
      LinearMap.id_apply]

/-- The comultiplication commutes with the action. -/
theorem isRepHom_comultiply :
    Hopf.IsRepHom (rep n (k + l) q hq.out)
      (Hopf.tensorRep (rep n k q hq.out) (rep n l q hq.out)) (comultiply q k l) := by
  apply isRepHom_of_generators q <;> intro i x <;> apply map_toWedge_injective k l
  · rw [toWedge_comultiply, toWedge_rep_E]
    refine (LinearMap.congr_fun (ExteriorWebs.comulE_comp_split q k (lower_covBy_upper i))
      (toWedge (k + l) x)).symm.trans ?_
    rw [LinearMap.comp_apply, ← toWedge_comultiply]
    generalize comultiply q k l x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [tensorRep_E]
      simp only [LinearMap.add_apply, map_add, map_tmul, LinearMap.id_apply, toWedge_rep_E,
        toWedge_rep_K]
  · rw [toWedge_comultiply, toWedge_rep_F]
    refine (LinearMap.congr_fun (ExteriorWebs.comulF_comp_split q k (lower_covBy_upper i))
      (toWedge (k + l) x)).symm.trans ?_
    rw [LinearMap.comp_apply, ← toWedge_comultiply]
    generalize comultiply q k l x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [tensorRep_F]
      simp only [LinearMap.add_apply, map_add, map_tmul, LinearMap.id_apply, toWedge_rep_F,
        toWedge_rep_K_neg]
  · rw [toWedge_comultiply, toWedge_rep_K]
    refine (LinearMap.congr_fun (ExteriorWebs.torus_comp_split q k (lower i) (upper i))
      (toWedge (k + l) x)).symm.trans ?_
    rw [LinearMap.comp_apply, ← toWedge_comultiply]
    generalize comultiply q k l x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [tensorRep_K]
      simp only [map_tmul, toWedge_rep_K]

/-- The wedge of all letters is invariant. -/
theorem isRepHom_top (S : Subsets n k) (hS : S.1 = Finset.univ) :
    Hopf.IsRepHom (Hopf.trivialRep K (Uq K q (RootDatum.rootLattice (glCartan n))))
        (rep n k q hq.out)
      (LinearMap.toSpanSingleton K _ (Finsupp.single S (1 : K))) := by
  apply isRepHom_of_generators q <;> intro i c <;> apply toWedge_injective
  all_goals
    simp only [Hopf.trivialRep_apply, Uq.counit_apply, Uq.counit_E, Uq.counit_F, Uq.counit_K,
      zero_mul, one_mul, map_zero, LinearMap.toSpanSingleton_apply, map_smul]
  · rw [toWedge_rep_E]
    simp [hS, ExteriorWebs.move, ExteriorWebs.moveBas]
  · rw [toWedge_rep_F]
    simp [hS, ExteriorWebs.move, ExteriorWebs.moveBas]
  · rw [toWedge_rep_K]
    simp [hS, ExteriorWebs.torus, ExteriorWebs.torusWeight, ExteriorWebs.bas]

omit hq in
/-- The pairing of complementary degrees is the tag on subsets. -/
theorem complementPairing_eq_tag (h : k + l = n) (x : Subsets n k →₀ K)
    (y : Subsets n l →₀ K) :
    complementPairing q k l x y = ExteriorWebs.tag q (toWedge k x) (toWedge l y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | single S a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single T b =>
      rw [ExteriorWebs.tag_apply, toWedge_single, toWedge_single]
      by_cases hd : Disjoint S.1 T.1
      · have hu : S.1 ∪ T.1 = Finset.univ := Finset.eq_univ_of_card _ (by
          rw [Finset.card_union_of_disjoint hd, S.2, T.2, h, Fintype.card_fin])
        simp [complementPairing, ExteriorWebs.mul, ExteriorWebs.mulBas, ExteriorWebs.bas,
          ExteriorWebs.signPow, hd, hu, mul_comm]
      · simp [complementPairing, ExteriorWebs.mul, ExteriorWebs.mulBas, hd]

/-- The pairing of complementary degrees commutes with the action. -/
theorem isRepHom_complementPairing (h : k + l = n) :
    Hopf.IsRepHom (rep n k q hq.out) (Hopf.dualRep (rep n l q hq.out))
      (complementPairing q k l) := by
  apply isRepHom_of_generators q <;> intro i x <;> refine LinearMap.ext fun y => ?_ <;>
    rw [Hopf.dualRep_apply_apply]
  · rw [Uq.antipode_apply, Uq.antipode_E, MulOpposite.unop_op, map_neg, LinearMap.neg_apply,
      map_neg, map_mul, Module.End.mul_apply, complementPairing_eq_tag k l q h,
      complementPairing_eq_tag k l q h]
    rw [show (RootDatum.rootLattice (glCartan n)).root i =
        Finsupp.single i (1 : ℤ) from rfl,
      toWedge_rep_E, toWedge_rep_E, toWedge_rep_K_neg]
    exact ExteriorWebs.tag_moveE q (lower_covBy_upper i) _ _
  · rw [Uq.antipode_apply, Uq.antipode_F, MulOpposite.unop_op, map_neg, LinearMap.neg_apply,
      map_neg, map_mul, Module.End.mul_apply, complementPairing_eq_tag k l q h,
      complementPairing_eq_tag k l q h]
    rw [show (RootDatum.rootLattice (glCartan n)).root i =
        Finsupp.single i (1 : ℤ) from rfl,
      toWedge_rep_F, toWedge_rep_K, toWedge_rep_F]
    exact ExteriorWebs.tag_moveF q (lower_covBy_upper i) _ _
  · rw [Uq.antipode_apply, Uq.antipode_K, MulOpposite.unop_op,
      complementPairing_eq_tag k l q h, complementPairing_eq_tag k l q h]
    rw [toWedge_rep_K, toWedge_rep_K_neg]
    exact ExteriorWebs.tag_torus q _ _ _ _

omit hq in
/-- The value of `K_{2ρ}` through the exponent of the pivot. -/
theorem pivotValue_eq (S : Subsets n k) :
    pivotValue q k S = q ^ ExteriorWebs.pivotExp S.1 := by
  rw [pivotValue, ExteriorWebs.pivotExp]
  congr 1
  have h := congrArg (Nat.cast : ℕ → ℤ)
    (ExteriorWebs.cross_add_cross (disjoint_compl_right (a := S.1)))
  rw [Finset.card_compl, S.2, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (S.2 ▸ card_finset_fin_le S.1)] at h
  linarith

/-- The action of `K_{2ρ}` on the degree `k`. -/
noncomputable def pivotEnd : Module.End K (Subsets n k →₀ K) :=
  diagonal k q fun S => ExteriorWebs.pivotExp S.1

omit hq in
/-- The action of `K_{2ρ}`, read on subsets. -/
theorem toWedge_pivotEnd (w : Subsets n k →₀ K) :
    toWedge k (pivotEnd k q w) = ExteriorWebs.pivot q (toWedge k w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single S c =>
    rw [pivotEnd, diagonal_single, toWedge_single, toWedge_single]
    simp [ExteriorWebs.pivot, ExteriorWebs.bas]

omit hq in
/-- Conjugating `E_i` by `K_i` on subsets. -/
theorem torus_move_torus (i : Fin (n - 1)) (w : Finset (Fin n) →₀ K) :
    ExteriorWebs.torus q (lower i) (upper i) (ExteriorWebs.move (lower i) (upper i)
        (ExteriorWebs.torus q (upper i) (lower i) w)) =
      ((q ^ (2 : ℤ) : Kˣ) : K) • ExteriorWebs.move (lower i) (upper i) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, smul_add, hf, hg]
  | single S c =>
    have h := lower_ne_upper i
    rw [← Finsupp.smul_single_one S c, show Finsupp.single S (1 : K) = ExteriorWebs.bas S from rfl]
    simp only [map_smul, ExteriorWebs.torus_bas, ExteriorWebs.move_bas, ExteriorWebs.moveBas]
    by_cases hS : upper i ∈ S ∧ lower i ∉ S
    · rw [if_pos hS, ExteriorWebs.torus_bas, smul_smul, smul_smul, smul_smul]
      congr 1
      simp [ExteriorWebs.torusWeight, hS, h, h.symm]
      ring
    · simp [hS]

omit hq in
/-- Conjugating `F_i` by `K_i` on subsets. -/
theorem torus_move_torus' (i : Fin (n - 1)) (w : Finset (Fin n) →₀ K) :
    ExteriorWebs.torus q (lower i) (upper i) (ExteriorWebs.move (upper i) (lower i)
        (ExteriorWebs.torus q (upper i) (lower i) w)) =
      ((q ^ (-2 : ℤ) : Kˣ) : K) • ExteriorWebs.move (upper i) (lower i) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, smul_add, hf, hg]
  | single S c =>
    have h := lower_ne_upper i
    rw [← Finsupp.smul_single_one S c, show Finsupp.single S (1 : K) = ExteriorWebs.bas S from rfl]
    simp only [map_smul, ExteriorWebs.torus_bas, ExteriorWebs.move_bas, ExteriorWebs.moveBas]
    by_cases hS : lower i ∈ S ∧ upper i ∉ S
    · rw [if_pos hS, ExteriorWebs.torus_bas, smul_smul, smul_smul, smul_smul]
      congr 1
      simp [ExteriorWebs.torusWeight, hS, h, h.symm]
      ring
    · simp [hS]

omit hq in
/-- The square of the antipode at `E_i`. -/
theorem antipode_antipode_E (i : Fin (n - 1)) :
    antipode K (antipode K (Uq.E K q _ i :
        (Uq K q (RootDatum.rootLattice (glCartan n))))) =
      Uq.K K q _ (Finsupp.single i (1 : ℤ)) * (
          Uq.E K q _ i * Uq.K K q _ (-Finsupp.single i (1 : ℤ))) := by
  simp only [Uq.antipode_apply, Uq.antipode_E, MulOpposite.unop_op, map_neg, map_mul,
    MulOpposite.unop_mul, Uq.antipode_K, neg_neg, mul_neg]
  rfl

omit hq in
/-- The square of the antipode at `F_i`. -/
theorem antipode_antipode_F (i : Fin (n - 1)) :
    antipode K (antipode K (Uq.F K q _ i :
        (Uq K q (RootDatum.rootLattice (glCartan n))))) =
      Uq.K K q _ (Finsupp.single i (1 : ℤ)) * (
          Uq.F K q _ i * Uq.K K q _ (-Finsupp.single i (1 : ℤ))) := by
  simp only [Uq.antipode_apply, Uq.antipode_F, MulOpposite.unop_op, map_neg, map_mul,
    MulOpposite.unop_mul, Uq.antipode_K, neg_neg, neg_mul]
  rw [mul_assoc]
  rfl

/-- `K_{2ρ}` followed by the evaluation is a map to the double dual. -/
theorem isRepHom_pivotDualEval :
    Hopf.IsRepHom (rep n k q hq.out)
      (Hopf.dualRep (Hopf.dualRep (rep n k q hq.out)))
      (Module.Dual.eval K (Subsets n k →₀ K) ∘ₗ pivotEnd k q) := by
  apply isRepHom_of_generators q <;> intro i x <;> refine LinearMap.ext fun φ => ?_ <;>
    rw [Hopf.dualRep_apply_apply] <;>
    simp only [LinearMap.comp_apply, Module.Dual.eval_apply, Hopf.dualRep_apply_apply] <;>
    refine congrArg φ (toWedge_injective k ?_)
  · rw [antipode_antipode_E, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      toWedge_pivotEnd, toWedge_rep_E, toWedge_rep_K, toWedge_rep_E, toWedge_rep_K_neg,
      toWedge_pivotEnd, torus_move_torus]
    exact LinearMap.congr_fun (ExteriorWebs.pivot_comp_moveE q (lower_covBy_upper i)) _
  · rw [antipode_antipode_F, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      toWedge_pivotEnd, toWedge_rep_F, toWedge_rep_K, toWedge_rep_F, toWedge_rep_K_neg,
      toWedge_pivotEnd, torus_move_torus']
    exact LinearMap.congr_fun (ExteriorWebs.pivot_comp_moveF q (lower_covBy_upper i)) _
  · simp only [Uq.antipode_apply, Uq.antipode_K, MulOpposite.unop_op, neg_neg]
    rw [toWedge_pivotEnd, toWedge_rep_K, toWedge_rep_K, toWedge_pivotEnd]
    exact LinearMap.congr_fun (ExteriorWebs.pivot_comp_torus q (lower i) (upper i)) _

omit hq in
/-- The pivot pairing evaluates after `K_{2ρ}`. -/
theorem pivotPairing_eq :
    pivotPairing q k = contractLeft K (Module.Dual K (Subsets n k →₀ K)) ∘ₗ
      TensorProduct.map (Module.Dual.eval K (Subsets n k →₀ K) ∘ₗ pivotEnd k q) LinearMap.id := by
  refine TensorProduct.ext' fun x φ => ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [add_tmul, map_add, hf, hg]
  | single S c =>
    simp only [pivotPairing, LinearMap.comp_apply, map_tmul, contractLeft_apply,
      Module.Dual.eval_apply, LinearMap.id_apply, lift.tmul, Finsupp.linearCombination_single,
      LinearMap.smul_apply, pivotEnd, diagonal_single, smul_eq_mul, pivotValue_eq]
    rw [← Finsupp.smul_single_one S (c * _), map_smul, smul_eq_mul]
    ring

/-- The pivot pairing commutes with the action. -/
theorem isRepHom_pivotPairing :
    Hopf.IsRepHom (Hopf.tensorRep (rep n k q hq.out)
        (Hopf.dualRep (rep n k q hq.out)))
      (Hopf.trivialRep K (Uq K q (RootDatum.rootLattice (glCartan n))))
          (pivotPairing q k) := by
  rw [pivotPairing_eq]
  exact (Hopf.isRepHom_contractLeft _).comp
    ((isRepHom_pivotDualEval k q).tensor (Hopf.IsRepHom.id _))

/-- The pivot copairing commutes with the action. -/
theorem isRepHom_pivotCopairing :
    Hopf.IsRepHom (Hopf.trivialRep K (Uq K q (RootDatum.rootLattice (glCartan n))))
      (Hopf.tensorRep (Hopf.dualRep (rep n k q hq.out)) (rep n k q hq.out))
      (pivotCopairing q k) := by
  set f := TensorProduct.map (LinearMap.id : Module.Dual K (Subsets n k →₀ K) →ₗ[K] _)
    (Module.Dual.eval K (Subsets n k →₀ K) ∘ₗ pivotEnd k q) with hf
  have hfi : Function.Injective f := by
    have hj : Function.Injective (Module.Dual.eval K (Subsets n k →₀ K) ∘ₗ pivotEnd k q) := by
      refine (Module.eval_apply_injective K).comp ?_
      refine Function.LeftInverse.injective
        (g := diagonal k q fun S => -ExteriorWebs.pivotExp S.1) fun w => ?_
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single S c => simp [pivotEnd, diagonal_single, zpow_ne_zero]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hj
  have he : f ∘ₗ pivotCopairing q k = coevaluation K (Module.Dual K (Subsets n k →₀ K)) := by
    refine LinearMap.ext_ring (LinearMap.tensorDualToEnd_injective ?_)
    rw [LinearMap.tensorDualToEnd_coevaluation]
    refine LinearMap.ext fun φ => Finsupp.lhom_ext fun T c => ?_
    simp only [LinearMap.comp_apply, pivotCopairing, LinearMap.toSpanSingleton_apply, one_smul,
      hf, map_sum, map_smul, map_tmul, LinearMap.id_apply, pivotEnd, diagonal_single,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.tensorDualToEnd_tmul,
      Module.Dual.eval_apply, Finsupp.lapply_apply, smul_eq_mul, pivotValue_eq]
    rw [Finset.sum_eq_single T]
    · rw [← Finsupp.smul_single_one T ((1 : K) * _), ← Finsupp.smul_single_one T c, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul]
      simp [← mul_assoc, mul_comm, zpow_ne_zero]
    · intro S _ hS
      simp [hS]
    · simp
  intro a
  refine LinearMap.ext fun x => hfi ?_
  have h₁ := LinearMap.congr_fun
    (Hopf.isRepHom_coevaluation (Hopf.dualRep (rep n k q hq.out)) a) x
  have h₂ := ((Hopf.IsRepHom.id (Hopf.dualRep (rep n k q hq.out))).tensor
    (isRepHom_pivotDualEval k q)).apply a (pivotCopairing q k x)
  rw [← he] at h₁
  exact h₁.trans h₂.symm

end exteriorPower

end QuantumGroup
