import Canon.Lemmas.QuantumAffine.Borel.Coproduct
import Canon.Lemmas.QuantumAffine.RMatrixFirstComponents
import Canon.Lemmas.QuantumAffine.Transfer.WordKernel
import Canon.Lemmas.QuantumGroup.Reducibility.Casimir
import Canon.Lemmas.QuantumGroup.Reducibility.CasimirLocal

/-!
# The R-matrix family exists and is unique

The component of degree `β` is the canonical element of the form on affine words of that degree,
read at the `e_o` and at the `f_o`, with the sign `(-1)^{|β|}`.

## Main statements

* `QuantumGroup.QuantumAffine.Loop.exists_isRaisingIntertwiner`: existence.
* `QuantumGroup.QuantumAffine.Loop.isRaisingIntertwiner_unique`: uniqueness.
* `QuantumGroup.QuantumAffine.Loop.intertwinesCoproductLowering`: the relations of the `f_o`.
* `QuantumGroup.QuantumAffine.Loop.existsUnique_isRaisingIntertwiner`: both, with the pair.
-/

open Module TensorProduct Finsupp

namespace QuantumGroup.QuantumAffine.Loop

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The monomials of the nodes. -/
theorem nodeK_eq_kBorel (s : ℤˣ) (o : Option I) :
    nodeK C q s o = kBorel C q ((s : ℤ) • nodeRoot C o) := by
  cases o with
  | some i => exact (kBorel_single s i).symm
  | none =>
    refine Subtype.ext ?_
    show _ = toLoop C q (kWeight C q ((s : ℤ) • nodeRoot C none) : QuantumAffine C q)
    simp only [kWeight, nodeRoot, nodeK, Borel.kZero]
    congr
    funext i
    simp

/-- A linear functional on the left factor separates. -/
theorem eq_zero_of_forall_dual_left {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (t : V ⊗[ℂ] W)
    (h : ∀ P : Dual ℂ V, TensorProduct.lid ℂ W (LinearMap.rTensor W P t) = 0) : t = 0 := by
  classical
  let b := Basis.ofVectorSpace ℂ V
  have hker : ∀ (u : V ⊗[ℂ] W) (a : _),
      TensorProduct.equivFinsuppOfBasisLeft b u a =
        TensorProduct.lid ℂ W (LinearMap.rTensor W (b.coord a) u) := by
    intro u a
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp [map_add, hx, hy]
  exact (TensorProduct.equivFinsuppOfBasisLeft b).map_eq_zero_iff.1
    (Finsupp.ext fun a => by rw [hker, h, Finsupp.zero_apply])

omit [DecidableEq I] in
/-- Reversal keeps the weight. -/
theorem rev_mem_wt' {J : Type*} {ν : Multiset J} {x : List J →₀ ℂ} (hx : x ∈ Words.wt ℂ ν) :
    Words.rev x ∈ Words.wt ℂ ν := by
  refine Submodule.mem_comap.1 (Words.wt_le_comap Words.rev (Words.wt ℂ ν) ν (fun w hw => ?_) hx)
  rw [Words.rev_single, ← hw, ← Multiset.coe_reverse w]
  exact Words.single_mem_wt _ _

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {e₀ : borel C q} {f₀ : QuantumLoop C q} (hpair : IsNodeZeroPair C q e₀ f₀)

/-- `flip` inverts the monomials. -/
theorem flip_kmono (μ : I → ℤ) :
    flip C q (kmono C q μ : QuantumLoop C q) = (kmono C q (-μ) : QuantumLoop C q) := by
  have h : ∀ ν : I →₀ ℤ, Units.map (flip C q : QuantumLoop C q →* QuantumLoop C q)
      (kmono C q ν) = kmono C q (-(ν : I → ℤ)) := by
    intro ν
    induction ν using Finsupp.induction_linear with
    | zero => simp [kmono_zero]
    | add a b ha hb => rw [Finsupp.coe_add, kmono_add, map_mul, ha, hb, neg_add, kmono_add]
    | single i n =>
      rw [Finsupp.single_eq_pi_single, kmono_single, map_zpow, ← Pi.single_neg, kmono_single,
        show Units.map (flip C q : QuantumLoop C q →* QuantumLoop C q) (kgen C q i) =
          (kgen C q i)⁻¹ from Units.ext (flip_kgen i), inv_zpow, zpow_neg]
  simpa using congrArg Units.val (h (Finsupp.equivFunOnFinite.symm μ))

include hC hind hq hpair

/-- `flip` exchanges the generators of the nodes up to nonzero scalars. -/
theorem exists_flip_nodeE : ∃ d : Option I → ℂ, (∀ o, d o ≠ 0) ∧
    ∀ o, flip C q (nodeE C q e₀ o : QuantumLoop C q) = d o • nodeF C q f₀ o := by
  obtain ⟨l, j, hpath, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := hpair
  set Z : QuantumAffine C q := l.foldr (wOperator C q (-1)) (x C q (-1) j 1)
  set Z' : QuantumAffine C q := l.foldr (wOperator C q 1) (x C q 1 j (-1))
  have hk : ∀ s i, flip C q (toLoop C q (k C q s i)) = toLoop C q (k C q (-s) i) := by
    intro s i
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact flip_kgen i
    · rw [neg_neg]
      have h := congrArg (flip C q) (flip_kgen (C := C) (q := q) i)
      rw [flip_flip] at h
      exact h.symm
  have hx : ∀ s i r, flip C q (toLoop C q (x C q s i r)) = toLoop C q (x C q (-s) i (-r)) :=
    fun s i r => flip_xgen s i r
  have hZ : flip C q (toLoop C q Z) = toLoop C q Z' := by
    suffices h : ∀ t : List I, flip C q (toLoop C q (t.foldr (wOperator C q (-1))
        (x C q (-1) j 1))) = toLoop C q (t.foldr (wOperator C q 1) (x C q 1 j (-1))) from h l
    intro t
    induction t with
    | nil => simp only [List.foldr_nil, hx, neg_neg]
    | cons i t ih =>
      simp only [List.foldr_cons, wOperator, map_sub, map_mul, hk, hx, ih, neg_neg, neg_zero]
  set K : (QuantumLoop C q)ˣ := kmono C q (pathSum l j)
  have hK : ∀ s : ℤˣ, toLoop C q (kTheta C q l j s) =
      (kmono C q (fun x => (s : ℤ) * pathSum l j x) : QuantumLoop C q) := fun s => rfl
  have hK1 : toLoop C q (kTheta C q l j 1) = (K : QuantumLoop C q) := by
    rw [hK]
    simp only [K, Units.val_one, one_mul]
  have hfZ : toLoop C q (fZero C q l j) = (K : QuantumLoop C q) * toLoop C q Z' := by
    rw [fZero, map_mul, hK1]
  have hflip : flip C q (toLoop C q (eZero C q l j)) = toLoop C q Z' * (K : QuantumLoop C q) := by
    rw [eZero, map_mul, map_mul, hZ, hK, flip_kmono]
    congr 3
    funext x
    simp
  obtain ⟨-, hcomm⟩ := toLoop_kWeight_mul_zero hC hind hq hpath (pathSum l j)
  set σ : ℂˣ := q ^ (∑ i, pathSum l j i * ((C.d i : ℤ) * C.toWeight C.highestRoot i))
  have hswap : toLoop C q Z' * (K : QuantumLoop C q) =
      ((σ⁻¹ : ℂˣ) : ℂ) • toLoop C q (fZero C q l j) := by
    have h1 : (K : QuantumLoop C q) * toLoop C q (fZero C q l j) =
        (σ : ℂ) • (toLoop C q (fZero C q l j) * (K : QuantumLoop C q)) := hcomm
    have h2 := congrArg (fun z => ((σ⁻¹ : ℂˣ) : ℂ) • (((K⁻¹ : _) : QuantumLoop C q) * z)) h1
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_smul_comm, smul_smul, one_smul] at h2
    rw [h2, hfZ, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨fun o => o.elim ((a : ℂ) * ((σ⁻¹ : ℂˣ) : ℂ) * ((b⁻¹ : ℂˣ) : ℂ)) fun _ => 1, ?_, ?_⟩
  · rintro (_ | i)
    exacts [mul_ne_zero (mul_ne_zero a.ne_zero (Units.ne_zero _)) (Units.ne_zero _), one_ne_zero]
  · rintro (_ | i)
    · show flip C q (e₀ : QuantumLoop C q) = _
      rw [ha, map_smul, hflip, hswap, nodeF, hb, smul_smul, smul_smul]
      simp [mul_assoc]
    · show flip C q (toLoop C q (x C q 1 i 0)) = _
      rw [hx, neg_zero]
      simp [nodeF]

/-- The radical vanishes at the lowering generators of the nodes. -/
theorem evalRev_nodeF_eq_zero {x : List (Option I) →₀ ℂ}
    (hx : x ∈ Words.radical q (C.affineExtension hC hind)) :
    Words.evalRev (nodeF C q f₀) x = 0 := by
  obtain ⟨d, hd, hde⟩ := exists_flip_nodeE hC hind hq hpair
  set y := Words.scale (fun m => (m.map fun o => (d o)⁻¹).prod) (Words.rev x) with hy
  have h0 := congrArg (flip C q) (congrArg Subtype.val (eval_nodeE_eq_zero hC hind hpair hq
    (x := y) (Words.scale_mem_radical q _ _ (Words.rev_mem_radical q _ hx))))
  rw [← Subalgebra.coe_val, Words.map_eval, Words.map_eval] at h0
  simp only [Subalgebra.coe_val, hde, map_zero] at h0
  rw [hy, ← eval_smul_family] at h0
  simp only [smul_smul, inv_mul_cancel₀ (hd _), one_smul] at h0
  rw [Words.evalRev_eq_eval_rev]
  exact h0

/-- **The generators of the nodes satisfy the relations of the affine quantum group.** -/
theorem isPreRep_nodes :
    Triangular.IsPreRep (Words.preDatum q (nodeLattice (affineExtension_pairing_eq hC hind)))
      (fun o => (nodeE C q e₀ o : QuantumLoop C q)) (nodeF C q f₀)
      (fun μ => (kmono C q μ : QuantumLoop C q)) where
  g_zero := by rw [kmono_zero, Units.val_one]
  g_add μ ν := by rw [kmono_add, Units.val_mul]
  g_e μ o := congrArg Subtype.val (kBorel_mul_nodeE hpair μ o)
  g_f μ o := by
    obtain ⟨d, hd, hde⟩ := exists_flip_nodeE hC hind hq hpair
    have h := congrArg (flip C q) (congrArg Subtype.val (kBorel_mul_nodeE hpair (-μ) o))
    simp only [MulMemClass.coe_mul, SetLike.val_smul, coe_kBorel, map_mul, map_smul, flip_kmono,
      neg_neg, hde, mul_smul_comm, smul_mul_assoc] at h
    rw [smul_comm] at h
    exact smul_right_injective _ (hd o) h
  e_f o := by
    obtain ⟨h, -⟩ := hpair.node_relations hC hind hq o
    rw [sub_eq_iff_eq_add'] at h
    have hd : nodeParameter C q o = q ^ (C.affineExtension hC hind).d o := by
      cases o with
      | some i => rfl
      | none =>
        obtain ⟨h1, -⟩ := CartanDatum.rootNorm_highestRoot_eq hC hind
        show q ^ (C.rootNorm C.highestRoot / 2) = q ^ C.affineScale none
        rw [h1, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast]
    rw [hd, nodeK_eq_kBorel, nodeK_eq_kBorel, Units.val_one, one_smul, Units.val_neg,
      Units.val_one, neg_smul, one_smul] at h
    exact h
  e_f_ne := by
    obtain ⟨l, j, hpath, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := hpair
    rintro (_ | i) (_ | i') hne
    · exact absurd rfl hne
    · show (e₀ : QuantumLoop C q) * toLoop C q (x C q (-1) i' 0) = _
      rw [ha, smul_mul_assoc, ← toLoop_x_neg_mul_eZero hC hind hq hpath i']
      simp only [nodeF, nodeE, ha, mul_smul_comm]
    · show toLoop C q (x C q 1 i 0) * nodeF C q f₀ none = _
      simp only [nodeF, nodeE, Borel.e, hb, mul_smul_comm, smul_mul_assoc,
        toLoop_x_pos_mul_fZero hC hind hq hpath i]
    · exact (xgen_commute_of_ne (fun h => hne (congrArg some h)) 0 0).eq

omit hC hind hq hpair in
/-- The multiset of the letters of a degree. -/
theorem count_degree (β : Option I → ℕ) (o : Option I) :
    (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm β)).count o = β o := by
  rw [Finsupp.count_toMultiset]
  simp

omit hpair in
/-- The scalars of the commutation are nonzero. -/
theorem cst_affineExtension_ne_zero (o : Option I) :
    Words.cst q (C.affineExtension hC hind) o ≠ 0 :=
  Words.cst_ne_zero (C := C.affineExtension hC hind)
    (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)) o

omit hC hind hq hpair in
/-- A family of scalars in front of the letters, on words of one weight. -/
theorem evalRev_smul_family_of_mem_wt {A : Type*} [Ring A] [Algebra ℂ A] (c : Option I → ℂ)
    (a : Option I → A) {ν : Multiset (Option I)} {x : List (Option I) →₀ ℂ}
    (hx : x ∈ Words.wt ℂ ν) :
    Words.evalRev (fun o => c o • a o) x = (ν.map c).prod • Words.evalRev a x := by
  have h := Words.wt_le_comap
    (Words.evalRev (fun o => c o • a o) - (ν.map c).prod • Words.evalRev a) (⊥ : Submodule ℂ A) ν
    (fun w hw => ?_) hx
  · simpa [sub_eq_zero] using h
  · rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero,
      Words.evalRev_eq_eval_rev, Words.rev_single, eval_smul_family, Words.scale_single,
      Words.evalRev_eq_eval_rev, Words.rev_single, ← map_smul, ← hw, Finsupp.smul_single',
      Multiset.coe_reverse]

/-- The exchange of the factors along `flip`, which exchanges the generators `e_o` and `f_o`. -/
noncomputable def swapFlip : QuantumLoop C q ⊗[ℂ] QuantumLoop C q →ₐ[ℂ]
    QuantumLoop C q ⊗[ℂ] QuantumLoop C q :=
  (Algebra.TensorProduct.comm ℂ _ _).toAlgHom.comp
    (Algebra.TensorProduct.map (flip C q) (flip C q))

omit hC hind hq hpair in
/-- Its value on pure tensors. -/
theorem swapFlip_tmul (u v : QuantumLoop C q) :
    swapFlip (u ⊗ₜ v) = flip C q v ⊗ₜ flip C q u := rfl

/-- An R-matrix family exists that `swapFlip` fixes. -/
theorem exists_isRaisingIntertwiner_swapFlip : ∃ Θ, IsRaisingIntertwiner C q e₀ f₀ Θ ∧
    ∀ β, swapFlip (Algebra.TensorProduct.map (borel C q).val (AlgHom.id ℂ _) (Θ β)) =
      Algebra.TensorProduct.map (borel C q).val (AlgHom.id ℂ _) (Θ β) := by
  classical
  set D := C.affineExtension hC hind
  set R := nodeLattice (affineExtension_pairing_eq hC hind)
  have hrep := isPreRep_nodes hC hind hq hpair
  choose n b b' hb using fun ν => Words.exists_isDualPair (k := ℂ) q D ν
  let φ : (List (Option I) →₀ ℂ) →ₗ[ℂ] borel C q := Words.evalRev (nodeE C q e₀)
  let ψ : (List (Option I) →₀ ℂ) →ₗ[ℂ] QuantumLoop C q := Words.evalRev (nodeF C q f₀)
  let P : Multiset (Option I) → borel C q ⊗[ℂ] QuantumLoop C q := fun ν =>
    ((-1 : ℂ) ^ ν.card) • ∑ s, φ (b ν s) ⊗ₜ ψ (b' ν s)
  let deg : (Option I → ℕ) → Multiset (Option I) := fun β =>
    Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm β)
  refine ⟨fun β => P (deg β), ⟨hpair, ?_, fun β => ?_, fun β o => ?_⟩, fun β => ?_⟩
  · have h := Words.pairSum_zero (A := borel C q ⊗[ℂ] QuantumLoop C q)
      (fun o => nodeE C q e₀ o ⊗ₜ[ℂ] (1 : QuantumLoop C q))
      (fun o => (1 : borel C q) ⊗ₜ[ℂ] nodeF C q f₀ o) (hb 0)
    have h0 : deg 0 = 0 := Multiset.ext.2 fun o => by simp [deg]
    simp only [h0, P, Multiset.card_zero, pow_zero, one_smul]
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [φ, ψ]
    rw [Words.eq_single_nil_of_mem_wt_zero ((hb 0).mem s),
      Words.eq_single_nil_of_mem_wt_zero ((hb 0).mem' s)]
    simp [Algebra.TensorProduct.one_def, smul_tmul']
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ => ?_)
    set T := Submodule.span ℂ {t : borel C q ⊗[ℂ] QuantumLoop C q | ∃ l l' : List (Option I),
      (∀ o, l.count o = β o) ∧ (∀ o, l'.count o = β o) ∧
        t = (l.map (nodeE C q e₀)).prod ⊗ₜ[ℂ] (l'.map (nodeF C q f₀)).prod}
    refine Submodule.mem_comap.1 (Words.wt_le_comap
      ((TensorProduct.mk ℂ _ _).flip (ψ (b' (deg β) s)) ∘ₗ φ) T (deg β) (fun w hw => ?_)
      ((hb _).mem s))
    refine Submodule.mem_comap.1 (Words.wt_le_comap
      (TensorProduct.mk ℂ (borel C q) (QuantumLoop C q) (φ (single w 1)) ∘ₗ ψ) T (deg β)
      (fun w' hw' => ?_) ((hb _).mem' s))
    refine Submodule.subset_span ⟨w.reverse, w'.reverse, fun o => ?_, fun o => ?_, ?_⟩
    · rw [List.count_reverse, ← count_degree β o,
        show Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm β) = (w : Multiset _) from hw.symm]
      simp only [Multiset.coe_count]
      congr
      exact lawful_beq_subsingleton _ _
    · rw [List.count_reverse, ← count_degree β o,
        show Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm β) = (w' : Multiset _) from hw'.symm]
      simp only [Multiset.coe_count]
      congr
      exact lawful_beq_subsingleton _ _
    · simp [φ, ψ]
  · set ν := deg β with hν
    set u : borel C q ⊗[ℂ] QuantumLoop C q := 1 ⊗ₜ (nodeE C q e₀ o : QuantumLoop C q) with hu
    set g : QuantumLoop C q := (kmono C q (nodeRoot C o) : QuantumLoop C q) with hg
    set g' : QuantumLoop C q := (kmono C q (-nodeRoot C o) : QuantumLoop C q) with hg'
    have hk : (nodeK C q 1 o : QuantumLoop C q) = g ∧
        (nodeK C q (-1) o : QuantumLoop C q) = g' := by
      rw [nodeK_eq_kBorel, nodeK_eq_kBorel, Units.val_one, one_smul, Units.val_neg, Units.val_one,
        neg_smul, one_smul]
      exact ⟨rfl, rfl⟩
    rw [IntertwinesCoproduct, hk.1, hk.2]
    have hPu : u * P ν - P ν * u = ((-1 : ℂ) ^ ν.card * Words.cst q D o) •
        ((∑ s, φ (b ν s) ⊗ₜ[ℂ] (g * ψ (Words.derR q D o (b' ν s)))) -
          ∑ s, φ (b ν s) ⊗ₜ[ℂ] (ψ (Words.derL q D o (b' ν s)) * g')) := by
      have hterm : ∀ s, u * φ (b ν s) ⊗ₜ[ℂ] ψ (b' ν s) - φ (b ν s) ⊗ₜ[ℂ] ψ (b' ν s) * u =
          Words.cst q D o • (φ (b ν s) ⊗ₜ[ℂ] (g * ψ (Words.derR q D o (b' ν s))) -
            φ (b ν s) ⊗ₜ[ℂ] (ψ (Words.derL q D o (b' ν s)) * g')) := by
        intro s
        rw [hu, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, ← tmul_sub, ← tmul_sub, ← tmul_smul]
        exact congrArg (φ (b ν s) ⊗ₜ[ℂ] ·) (Words.e_mul_evalRev_f hrep o (b' ν s))
      have hsum : u * (∑ s, φ (b ν s) ⊗ₜ[ℂ] ψ (b' ν s)) -
          (∑ s, φ (b ν s) ⊗ₜ[ℂ] ψ (b' ν s)) * u = Words.cst q D o •
            ((∑ s, φ (b ν s) ⊗ₜ[ℂ] (g * ψ (Words.derR q D o (b' ν s)))) -
              ∑ s, φ (b ν s) ⊗ₜ[ℂ] (ψ (Words.derL q D o (b' ν s)) * g')) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ => hterm s
      simp only [P, mul_smul_comm, smul_mul_assoc]
      rw [mul_smul, ← hsum]
      module
    by_cases hβ : β o = 0
    · have ho : o ∉ ν := by
        rw [← Multiset.count_eq_zero, hν, count_degree, hβ]
      rw [if_pos hβ, zero_mul, mul_zero, add_zero, add_zero]
      have h0 : u * P ν - P ν * u = 0 := by
        rw [hPu, Finset.sum_eq_zero (fun s _ => by
          rw [Words.derR_eq_zero_of_notMem q D ((hb ν).mem' s) ho, map_zero, mul_zero,
            tmul_zero]), Finset.sum_eq_zero (fun s _ => by
          rw [Words.derL_eq_zero_of_notMem q D ((hb ν).mem' s) ho, map_zero, zero_mul,
            tmul_zero]), sub_zero, smul_zero]
      exact (sub_eq_zero.1 h0).symm
    · set ν' := deg (β - Pi.single o 1) with hν'
      have hcons : ν = o ::ₘ ν' := Multiset.ext.2 fun p => by
        rw [Multiset.count_cons, hν, hν', count_degree, count_degree]
        by_cases hp : p = o
        · subst hp
          simp only [if_true, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [hp]
      have hb2 : Words.IsDualPair q D (o ::ₘ ν') (b ν) (b' ν) := hcons ▸ hb ν
      have hrφ : ∀ y ∈ Words.radical q D, φ y = 0 := fun y hy => by
        rw [show φ y = Words.eval (nodeE C q e₀) (Words.rev y) from
          Words.evalRev_eq_eval_rev _ y]
        exact eval_nodeE_eq_zero hC hind hpair hq (Words.rev_mem_radical q D hy)
      have hrψ : ∀ y ∈ Words.radical q D, ψ y = 0 := fun y hy =>
        evalRev_nodeF_eq_zero hC hind hq hpair hy
      have hc := cst_affineExtension_ne_zero hC hind hq o
      have hR := hb2.sum_derR' (hb ν') hc (((TensorProduct.mk ℂ _ _).comp φ).compl₂
          (LinearMap.mulLeft ℂ g ∘ₗ ψ))
        (fun y _ hy x => by simp [hrφ y hy]) (fun y x _ hx => by simp [hrψ x hx])
      have hL := hb2.sum_derL' (hb ν') hc (((TensorProduct.mk ℂ _ _).comp φ).compl₂
          (LinearMap.mulRight ℂ g' ∘ₗ ψ))
        (fun y _ hy x => by simp [hrφ y hy]) (fun y x _ hx => by simp [hrψ x hx])
      simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, φ, Words.evalRev_snocR,
        Words.evalRev_consL] at hR hL
      rw [if_neg hβ]
      have hcard : (-1 : ℂ) ^ ν.card = -((-1 : ℂ) ^ ν'.card) := by
        rw [hcons, Multiset.card_cons, pow_succ, mul_neg, mul_one]
      have key : u * P ν - P ν * u =
          P ν' * (nodeE C q e₀ o ⊗ₜ g') - (nodeE C q e₀ o ⊗ₜ g) * P ν' := by
        rw [hPu, hR, hL, ← smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hc, mul_one, hcard]
        simp only [P, φ, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
          Algebra.TensorProduct.tmul_mul_tmul]
        module
      linear_combination (norm := noncomm_ring) -key
  · obtain ⟨d, hd, hde⟩ := exists_flip_nodeE hC hind hq hpair
    let E : (List (Option I) →₀ ℂ) →ₗ[ℂ] QuantumLoop C q := (borel C q).val.toLinearMap ∘ₗ φ
    have hE : ∀ x, E x = Words.evalRev (fun o => (nodeE C q e₀ o : QuantumLoop C q)) x := fun x =>
      Words.map_evalRev (borel C q).val _ x
    have hψ : ∀ x ∈ Words.wt ℂ (deg β), flip C q (E x) = ((deg β).map d).prod • ψ x := by
      intro x hx
      rw [hE, Words.map_evalRev]
      simp only [hde]
      exact evalRev_smul_family_of_mem_wt d _ hx
    have hφ : ∀ x ∈ Words.wt ℂ (deg β), flip C q (ψ x) = ((deg β).map d).prod⁻¹ • E x := by
      intro x hx
      have h := congrArg (flip C q) (hψ x hx)
      rw [flip_flip, map_smul] at h
      rw [h, smul_smul, inv_mul_cancel₀, one_smul]
      simp [Multiset.prod_eq_zero_iff, hd]
    have hd0 : ((deg β).map d).prod ≠ 0 := by simp [Multiset.prod_eq_zero_iff, hd]
    simp only [P, map_smul, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
    congr 1
    refine (Finset.sum_congr rfl fun s _ => ?_).trans
      ((hb (deg β)).symm.sum_eq (hb (deg β)) (((TensorProduct.mk ℂ _ _).comp E).compl₂ ψ)
        (fun y _ hy x => ?_) fun y x _ hx => ?_)
    · rw [swapFlip_tmul]
      show flip C q (ψ _) ⊗ₜ[ℂ] flip C q (E _) = E _ ⊗ₜ[ℂ] ψ _
      rw [hψ _ ((hb _).mem s), hφ _ ((hb _).mem' s), TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        smul_smul, mul_inv_cancel₀ hd0, one_smul]
    · have h0 : φ y = 0 := by
        rw [show φ y = Words.eval (nodeE C q e₀) (Words.rev y) from Words.evalRev_eq_eval_rev _ y]
        exact eval_nodeE_eq_zero hC hind hpair hq (Words.rev_mem_radical q D hy)
      simp [E, h0]
    · simp [show ψ x = 0 from evalRev_nodeF_eq_zero hC hind hq hpair hx]

/-- **An R-matrix family exists.** -/
theorem exists_isRaisingIntertwiner : ∃ Θ, IsRaisingIntertwiner C q e₀ f₀ Θ :=
  (exists_isRaisingIntertwiner_swapFlip hC hind hq hpair).imp fun _ => And.left

/-- **Only zero commutes with all the `e_o` in a nonzero degree of lowering monomials.** -/
theorem eq_zero_of_commute_nodeE {ν : Multiset (Option I)} (hν : ν ≠ 0)
    {y : List (Option I) →₀ ℂ} (hy : y ∈ Words.wt ℂ ν)
    (h : ∀ o, (nodeE C q e₀ o : QuantumLoop C q) * Words.evalRev (nodeF C q f₀) y -
      Words.evalRev (nodeF C q f₀) y * (nodeE C q e₀ o : QuantumLoop C q) = 0) :
    Words.evalRev (nodeF C q f₀) y = 0 := by
  classical
  set D := C.affineExtension hC hind
  have hrep := isPreRep_nodes hC hind hq hpair
  obtain ⟨d, hd, hde⟩ := exists_flip_nodeE hC hind hq hpair
  refine evalRev_nodeF_eq_zero hC hind hq hpair
    (Words.mem_radical_of_derL_eq_zero q D (Words.apply_nil_of_mem_wt hy hν) fun o => ?_)
  have hcomm := h o
  have hc := cst_affineExtension_ne_zero hC hind hq o
  rw [Words.e_mul_evalRev_f hrep o y, smul_eq_zero, or_iff_right hc] at hcomm
  by_cases ho : o ∈ ν
  swap
  · rw [Words.derL_eq_zero_of_notMem q D hy ho]
    exact zero_mem _
  obtain ⟨ν', hν'⟩ := Multiset.exists_cons_of_mem ho
  have hR : Words.derR q D o y ∈ Words.wt ℂ ν' := Words.derR_mem_wt q D (hν' ▸ hy)
  set μ := nodeRoot C o
  -- the flipped relation, a combination of raising words times monomials
  let σ : (List (Option I) →₀ ℂ) → List (Option I) →₀ ℂ := fun z =>
    Words.scale (fun m => (m.map fun o => (d o)⁻¹).prod) (Words.rev z)
  have hflip : ∀ z, flip C q (Words.evalRev (nodeF C q f₀) z) =
      (Words.eval (nodeE C q e₀) (σ z) : borel C q) := by
    intro z
    rw [Words.evalRev_eq_eval_rev, Words.map_eval, ← Subalgebra.coe_val, Words.map_eval,
      ← eval_smul_family]
    refine congrArg (fun f => Words.eval f (Words.rev z)) (funext fun p => ?_)
    have hp := congrArg (flip C q) (hde p)
    rw [flip_flip, map_smul] at hp
    rw [Subalgebra.coe_val, hp, smul_smul, inv_mul_cancel₀ (hd p), one_smul]
  have hσ : σ (Words.derR q D o y) ∈ Words.wt ℂ ν' := by
    refine Submodule.mem_comap.1 (Words.wt_le_comap (Words.scale _) (Words.wt ℂ ν') ν'
      (fun w hw => ?_) (rev_mem_wt' hR))
    rw [Words.scale_single, ← hw]
    exact Words.single_mem_wt _ _
  have hbor : kBorel C q (-μ) * Words.eval (nodeE C q e₀) (σ (Words.derR q D o y)) *
      kBorel C q (-μ) = Words.eval (nodeE C q e₀) (σ (Words.derL q D o y)) := by
    refine Subtype.ext ?_
    have h1 := congrArg (flip C q) (sub_eq_zero.1 hcomm)
    simp only [map_mul, hflip, flip_kmono] at h1
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_kBorel]
    rw [show (nodeLattice (affineExtension_pairing_eq hC hind)).root o = μ from rfl] at h1
    rw [h1, neg_neg, mul_assoc, ← Units.val_mul, ← kmono_add, add_neg_cancel, kmono_zero,
      Units.val_one, mul_one]
  obtain ⟨c, hc'⟩ : ∃ c : ℂ, kBorel C q (-μ) * Words.eval (nodeE C q e₀)
      (σ (Words.derR q D o y)) = c • (Words.eval (nodeE C q e₀) (σ (Words.derR q D o y)) *
        kBorel C q (-μ)) := by
    refine ⟨((q ^ (ν'.map fun p => (nodeLattice (affineExtension_pairing_eq hC hind)).pairing p
      (-μ)).sum : ℂˣ) : ℂ), Subtype.ext ?_⟩
    have h2 := Words.g_mul_eval_e_of_mem_wt hrep (-μ) hσ
    simp only [MulMemClass.coe_mul, SetLike.val_smul, coe_kBorel]
    rw [← Subalgebra.coe_val, Words.map_eval]
    exact h2
  have hne : -μ + -μ ≠ 0 := by
    intro h0
    have hμ : μ = 0 := funext fun i => by
      have := congrFun h0 i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this ⊢
      omega
    cases o with
    | none => exact C.ne_zero_of_mem_roots (hC.isGreatest_highestRoot hind).1 (neg_eq_zero.1 hμ)
    | some i => simpa [μ, nodeRoot] using congrFun hμ i
  have hrad := mem_radical_of_sum_eval_nodeE_eq_zero hC hind hpair hq {-μ + -μ, 0}
    (fun p => if p = 0 then -σ (Words.derL q D o y) else c • σ (Words.derR q D o y)) ?_
    (ν := (0 : I → ℤ)) (by simp)
  · rw [if_pos rfl, neg_mem_iff] at hrad
    have h3 := Words.rev_mem_radical q D
      (Words.scale_mem_radical q D (fun m => (m.map fun o => d o).prod) hrad)
    convert h3 using 1
    refine (congrArg Words.rev (Finsupp.ext fun w => ?_)).trans (Words.rev_rev _) |>.symm
    rw [Words.scale_apply, Words.scale_apply, ← mul_assoc, ← Multiset.prod_map_mul]
    simp [mul_inv_cancel₀ (hd _)]
  · rw [Finset.sum_pair hne, if_neg hne, if_pos rfl, map_smul, map_neg, kBorel_zero, mul_one,
      smul_mul_assoc, kBorel_add, ← mul_assoc, ← smul_mul_assoc, ← hc', hbor, add_neg_cancel]


/-- **An R-matrix family is unique.** -/
theorem isRaisingIntertwiner_unique {Θ Θ' : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}
    (h : IsRaisingIntertwiner C q e₀ f₀ Θ) (h' : IsRaisingIntertwiner C q e₀ f₀ Θ') : Θ = Θ' := by
  classical
  funext β
  induction hn : ∑ o, β o using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  rcases eq_or_ne β 0 with rfl | hβ0
  · rw [h.2.1, h'.2.1]
  subst hn
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_dual_left _ fun P => ?_
  set ν := Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm β) with hν
  let L : borel C q ⊗[ℂ] QuantumLoop C q →ₗ[ℂ] QuantumLoop C q :=
    (TensorProduct.lid ℂ _).toLinearMap ∘ₗ LinearMap.rTensor _ P
  have hmem : L (Θ β - Θ' β) ∈ (Words.wt ℂ ν).map (Words.evalRev (nodeF C q f₀)) := by
    refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_)
      (Submodule.sub_mem _ (h.2.2.1 β) (h'.2.2.1 β)))
    rintro _ ⟨w, w', -, hw', rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, L, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    refine Submodule.smul_mem _ _ ⟨single w'.reverse 1, ?_, by simp⟩
    have hw : ((w'.reverse : List (Option I)) : Multiset (Option I)) = ν :=
      Multiset.ext.2 fun o => by
        rw [hν, count_degree, ← hw' o]
        simp only [Multiset.coe_count, List.count_reverse]
        congr
        exact lawful_beq_subsingleton _ _
    exact hw ▸ Words.single_mem_wt _ _
  obtain ⟨y, hy, hLy⟩ := hmem
  show L (Θ β - Θ' β) = 0
  rw [← hLy]
  refine eq_zero_of_commute_nodeE hC hind hq hpair (fun h0 => hβ0 ?_) hy fun o => ?_
  · funext o
    rw [← count_degree β o, ← hν, h0]
    rfl
  have e := congrArg₂ (· - ·) (h.2.2.2 β o) (h'.2.2.2 β o)
  have hlow : (if β o = 0 then 0 else Θ (β - Pi.single o 1)) =
      (if β o = 0 then 0 else Θ' (β - Pi.single o 1)) := by
    split_ifs with hb
    · rfl
    · refine ih _ ?_ _ rfl
      refine Finset.sum_lt_sum (fun p _ => Nat.sub_le _ _) ⟨o, Finset.mem_univ o, ?_⟩
      simp only [Pi.sub_apply, Pi.single_eq_same]
      omega
  simp only [hlow, add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub] at e
  have hL : ∀ (z : borel C q ⊗[ℂ] QuantumLoop C q) (w : QuantumLoop C q),
      L ((1 ⊗ₜ w) * z) = w * L z ∧ L (z * (1 ⊗ₜ w)) = L z * w := by
    intro z w
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [L]
    | add a c ha hc =>
      simp only [mul_add, add_mul, map_add, ha.1, ha.2, hc.1, hc.2, and_self]
  rw [hLy, ← (hL _ _).1, ← (hL _ _).2, e, sub_self]

/-- **An R-matrix family intertwines the coproducts of the `f_o` as well.** -/
theorem intertwinesCoproductLowering {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}
    (h : IsRaisingIntertwiner C q e₀ f₀ Θ) (β : Option I → ℕ) (o : Option I) :
    IntertwinesCoproductLowering C q f₀ Θ β o := by
  obtain ⟨Θ', hΘ', hfix⟩ := exists_isRaisingIntertwiner_swapFlip hC hind hq hpair
  obtain rfl := isRaisingIntertwiner_unique hC hind hq hpair h hΘ'
  obtain ⟨d, hd, hde⟩ := exists_flip_nodeE hC hind hq hpair
  set ι := Algebra.TensorProduct.map (borel C q).val (AlgHom.id ℂ (QuantumLoop C q)) with hι
  have hK : ∀ (s : ℤˣ), flip C q (nodeK C q s o : QuantumLoop C q) =
      (nodeK C q (-s) o : QuantumLoop C q) := fun s => by
    rw [nodeK_eq_kBorel, nodeK_eq_kBorel, coe_kBorel, coe_kBorel, flip_kmono, Units.val_neg,
      neg_smul]
  have hL : ι (if β o = 0 then 0 else Θ (β - Pi.single o 1)) =
      if β o = 0 then 0 else ι (Θ (β - Pi.single o 1)) := by
    split_ifs <;> simp
  have e := congrArg (fun z => (d o)⁻¹ • swapFlip (ι z)) (h.2.2.2 β o)
  have hS : swapFlip (if β o = 0 then 0 else ι (Θ (β - Pi.single o 1))) =
      if β o = 0 then 0 else ι (Θ (β - Pi.single o 1)) := by
    split_ifs
    · exact map_zero _
    · exact hfix _
  simp only [map_add, map_mul, hL, hfix, hS] at e
  simp only [hι, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
    id_eq, map_one, swapFlip_tmul, Subalgebra.coe_val, hK, neg_neg, hde, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', mul_smul_comm, smul_mul_assoc, ← smul_add, smul_smul,
    inv_mul_cancel₀ (hd o), one_smul] at e
  exact e

omit hpair in
/-- **The R-matrix family exists and is unique for some pair of generators of the node `0`.** -/
theorem existsUnique_isRaisingIntertwiner :
    ∃ e₀ f₀, IsNodeZeroPair C q e₀ f₀ ∧ ∃! Θ, IsRaisingIntertwiner C q e₀ f₀ Θ := by
  obtain ⟨e₀, f₀, hpair⟩ := exists_nodeZeroPair hC hind hq
  obtain ⟨Θ, hΘ⟩ := exists_isRaisingIntertwiner hC hind hq hpair
  exact ⟨e₀, f₀, hpair, Θ, hΘ, fun Θ' h' => isRaisingIntertwiner_unique hC hind hq hpair h' hΘ⟩

end QuantumGroup.QuantumAffine.Loop
