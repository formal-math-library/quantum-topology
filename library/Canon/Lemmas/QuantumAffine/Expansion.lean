import Canon.Lemmas.QuantumAffine.ScreeningImage
import Canon.Lemmas.QuantumAffine.SlTwoSimple
import Canon.QuantumGroup.QuantumAffineAlgorithm

/-!
# The expansions at a node

A `j`-dominant monomial has one expansion at the node `j`. It has coefficient one at the monomial,
lives below it, and has for coefficients the dimensions of the eigenspaces of the simple rank-one
module at the node.

## Main statements

* `QuantumGroup.QuantumAffine.exists_isSl2Expansion`.
* `QuantumGroup.QuantumAffine.IsSl2Expansion.eq`.
* `QuantumGroup.QuantumAffine.aProduct_eq_zero`.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine _root_.QuantumAffine.RankOne

variable {I : Type}

/-- A dominant monomial in one set of variables is a product of variables, and its polynomial is
the product of their factors. -/
theorem exists_variables_eq {M : Fin 1 × ℂˣ →₀ ℤ} (hM : ∀ x, 0 ≤ M x) :
    ∃ μ : Multiset ℂˣ, variablesAt 0 μ = M ∧ nodePolynomial M =
      (μ.map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod := by
  classical
  suffices h : ∀ N : Fin 1 × ℂˣ →₀ ℕ, ∃ μ : Multiset ℂˣ,
      variablesAt 0 μ = N.mapRange Nat.cast Nat.cast_zero ∧
      (μ.map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod =
        N.prod fun x n => (1 - Polynomial.C (x.2 : ℂ) * Polynomial.X) ^ n by
    obtain ⟨μ, h1, h2⟩ := h (M.mapRange Int.toNat Int.toNat_zero)
    refine ⟨μ, h1.trans (Finsupp.ext fun x => by simp [Int.toNat_of_nonneg (hM x)]), ?_⟩
    rw [h2, nodePolynomial, Finsupp.prod_mapRange_index fun _ => pow_zero _]
  intro N
  induction N using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [variablesAt]⟩
  | add f g hf hg =>
    obtain ⟨μ, hμ1, hμ2⟩ := hf
    obtain ⟨ν, hν1, hν2⟩ := hg
    refine ⟨μ + ν, ?_, ?_⟩
    · rw [Finsupp.mapRange_add (fun a b => Nat.cast_add a b), ← hμ1, ← hν1]
      simp [variablesAt]
    · rw [Multiset.map_add, Multiset.prod_add, hμ2, hν2,
        Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ a b => pow_add _ a b]
  | single x n =>
    obtain ⟨i, b⟩ := x
    obtain rfl := Fin.eq_zero i
    exact ⟨Multiset.replicate n b, by simp [variablesAt],
      by simp [Finsupp.prod_single_index]⟩

/-- The part at a node has the exponents of the node. -/
theorem nodeExponent_nodePart (j : I) (m : I × ℂˣ →₀ ℤ) :
    nodeExponent (0 : Fin 1) (nodePart j m) = nodeExponent j m :=
  Finsupp.ext fun ⟨(), _⟩ => rfl

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {j : I}
  {m : I × ℂˣ →₀ ℤ}

/-- A sum of `k` negated root exponents of `sl₂` is minus a nonnegative combination of them. -/
theorem exists_of_mem_rootSums {r : ℂˣ} :
    ∀ (k : ℕ), ∀ x ∈ LoopAction.rootSums (fun i j => CartanDatum.slTwo.cartan i j)
      CartanDatum.slTwo.d r k, ∃ β : ℂˣ →₀ ℕ,
        x = -β.sum fun b k => k • aExponent CartanDatum.slTwo r 0 b := by
  intro k
  induction k with
  | zero => rintro x rfl; exact ⟨0, by simp⟩
  | succ k ih =>
    rintro _ ⟨x, hx, i, c, rfl⟩
    obtain rfl := Fin.eq_zero i
    obtain ⟨β, rfl⟩ := ih x hx
    refine ⟨β + Finsupp.single c 1, ?_⟩
    rw [Finsupp.sum_add_index' (h := fun b k => k • aExponent CartanDatum.slTwo r 0 b)
        (fun _ => zero_smul ℕ _) fun _ _ _ => add_smul _ _ _,
      Finsupp.sum_single_index (h := fun b k => k • aExponent CartanDatum.slTwo r 0 b)
        (zero_smul ℕ _), one_smul, neg_add, ← sub_eq_add_neg]
    rfl

/-- The part at a node of a translate by root exponents of the node. -/
theorem nodePart_sub (β : ℂˣ →₀ ℕ) :
    nodeExponent (0 : Fin 1) (nodePart j m -
        β.sum fun b k => k • aExponent CartanDatum.slTwo (qPow C q j) 0 b) =
      nodeExponent j (m - β.sum fun b k => k • aExponent C q j b) := by
  have h : nodeExponent (0 : Fin 1) (β.sum fun b k =>
      k • aExponent CartanDatum.slTwo (qPow C q j) 0 b) =
      nodeExponent j (β.sum fun b k => k • aExponent C q j b) := by
    rw [map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [map_nsmul, map_nsmul, aExponent, aExponent, nodeExponent_rootExponent,
      nodeExponent_rootExponent]
    congr 2
    exact pow_one _
  rw [map_sub, map_sub, nodeExponent_nodePart, h]

omit [DecidableEq I] [Fintype I] in
/-- The exponents of one set of variables are determined by those of its node. -/
theorem nodeExponent_zero_injective :
    Function.Injective (nodeExponent (K := ℂ) (0 : Fin 1)) := fun x y h =>
  Finsupp.ext fun ⟨i, b⟩ => by
    obtain rfl := Fin.eq_zero i
    simpa using DFunLike.congr_fun h ((), b)

/-- A combination of root exponents of the node as a value of `nodeRoots`. -/
theorem sub_sum_eq_add_nodeRoots (β : ℂˣ →₀ ℕ) :
    m - (β.sum fun b k => k • aExponent C q j b) =
      m + nodeRoots (fun i j => C.cartan i j) C.d q j
        (-β.mapRange Nat.cast Nat.cast_zero) := by
  rw [map_neg, ← sub_eq_add_neg]
  congr 1
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.sum_add_index' (h := fun b k => k • aExponent C q j b)
        (fun _ => zero_smul ℕ _) fun _ _ _ => add_smul _ _ _,
      Finsupp.mapRange_add (fun a b => Nat.cast_add a b), map_add, hf, hg]
  | single c k =>
    rw [Finsupp.sum_single_index (h := fun b k => k • aExponent C q j b) (zero_smul ℕ _),
      Finsupp.mapRange_single, nodeRoots_single,
      natCast_zsmul]
    rfl

/-- The node exponents of a translate of the part of a monomial at a node. -/
theorem nodeExponent_nodePart_add (n : ℂˣ →₀ ℤ) :
    nodeExponent (0 : Fin 1) (nodePart j m +
        nodeRoots (fun i j => CartanDatum.slTwo.cartan i j) CartanDatum.slTwo.d
          (qPow C q j) 0 n) =
      nodeExponent j (m + nodeRoots (fun i j => C.cartan i j) C.d q j n) := by
  rw [map_add, map_add, nodeExponent_nodePart]
  refine congrArg (nodeExponent j m + ·) ((nodeExponent_nodeRoots _ _ _ _ n).trans
    (Eq.trans ?_ (nodeExponent_nodeRoots _ _ _ _ n).symm))
  exact congrArg (fun r => nodeRoots (fun _ _ : Unit => (2 : ℤ)) (fun _ => 1) r () n) (pow_one _)

/-- Translates by different combinations of root exponents of a node differ. -/
theorem injective_sub_sum (hq : ¬ IsOfFinOrder q) :
    Function.Injective fun β : ℂˣ →₀ ℕ =>
      nodeExponent j (m - β.sum fun b k => k • aExponent C q j b) := fun β β' h => by
  simp only [sub_sum_eq_add_nodeRoots] at h
  exact Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective
    (neg_injective (nodeRoots_eq_of_nodeExponent_eq (C.d_pos j) hq h))

/-- The q-character of the simple module of `sl₂` with highest monomial the part of `m` at `j`:
it lives below that monomial, has coefficient one there and has for coefficients the dimensions of
the eigenspaces of any simple rank-one action with that highest monomial. -/
theorem qCharacter_slTwo_of_highest (hq : ¬ IsOfFinOrder q) (hm : IsDominantAt j m)
    (W : TypeOneModule CartanDatum.slTwo (qPow C q j))
    (hW : IsSimpleModule (QuantumAffine CartanDatum.slTwo (qPow C q j)) W) {v : W}
    (hv : IsHighestLWeightVector CartanDatum.slTwo (qPow C q j) W
      (fun _ => nodePolynomial (nodePart j m)) v) :
    (qCharacter CartanDatum.slTwo (qPow C q j) W).coeff (nodePart j m) = 1 ∧
    (∀ x, (qCharacter CartanDatum.slTwo (qPow C q j) W).coeff x ≠ 0 → ∃ β : ℂˣ →₀ ℕ,
      x = nodePart j m - β.sum fun b k => k • aExponent CartanDatum.slTwo (qPow C q j) 0 b) ∧
    ∀ g : (CartanIndex Unit → ℂ) → ℤ,
      (∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
        (B : LoopAction slTwoCartan slTwoSymmetriser (qPow C q j) U) (u : U), B.IsFull →
        B.IsSimple → u ≠ 0 → (∀ i l, B.xPlus i l u = 0) →
        (∀ x, B.cartan x u =
          monomialEigen slTwoSymmetriser (qPow C q j) (nodeExponent j m) x • u) →
        ∀ p, (finrank ℂ (B.lSpace p) : ℤ) = g p) →
      ∀ n, (qCharacter CartanDatum.slTwo (qPow C q j) W).coeff (nodePart j m +
          nodeRoots (fun i j => CartanDatum.slTwo.cartan i j) CartanDatum.slTwo.d
            (qPow C q j) 0 n) =
        g (monomialEigen slTwoSymmetriser (qPow C q j)
          (nodeExponent j (m + nodeRoots (fun i j => C.cartan i j) C.d q j n))) := by
  have hr1 : ¬ IsOfFinOrder (qPow C q j) := fun h => hq (h.of_pow (C.d_pos j).ne')
  obtain ⟨μ, hμ1, hμ2⟩ := exists_variables_eq (M := nodePart j m) fun ⟨i, b⟩ => hm b
  set hq' := qPow_sub_inv_ne_zero (C := CartanDatum.slTwo) hr1
  set A := loopAction CartanDatum.slTwo (qPow C q j) W W.typeOne.1 hq'
  have hA : A.IsSimple := isSimple_loopAction W.typeOne.1 hq'
  have hvp : ∀ i n, A.xPlus i n v = 0 := fun i n => hv.2.2.1 i n
  have hvm : ∀ y, A.cartan y v =
      monomialEigen CartanDatum.slTwo.d (qPow C q j) (nodePart j m) y • v := fun y => by
    rw [cartan_eq_of_isHighestLWeightVector W.typeOne.1 hq' (μ := fun _ => μ)
      (fun _ => hμ2) hv y, Fin.sum_univ_one, hμ1]
  have hsh : ShortStrings CartanDatum.slTwo.cartan CartanDatum.slTwo.d := fun i k hki =>
    absurd (Subsingleton.elim k i) hki
  have hd' : ∀ i, (qPow C q j : ℂ) ^ CartanDatum.slTwo.d i -
      ((qPow C q j : ℂ) ^ CartanDatum.slTwo.d i)⁻¹ ≠ 0 :=
    fun i => sub_inv_pow_ne_zero hr1 (CartanDatum.slTwo.d_pos i)
  have htop := A.iSup_layer_eq_top hd' hvm hvp hv.1 hA
  have hlayer := A.layer_le_iSup_lSpace CartanDatum.slTwo.cartan_diag
    CartanDatum.slTwo.cartan_nonpos CartanDatum.slTwo.d_pos hr1 hvm
  have hcoeff := coeff_qCharacter W.typeOne hr1
  refine ⟨?_, fun x hx => ?_, fun g hg n => ?_⟩
  · rw [hcoeff, show A.lSpace _ = Submodule.span ℂ {v} from le_antisymm ?_ ?_,
      finrank_span_singleton hv.1, Nat.cast_one]
    · intro u hu
      have hle : (⨆ k, A.layer v k) ≤
          Submodule.span ℂ {v} ⊔ A.otherSpaces
            (monomialEigen CartanDatum.slTwo.d (qPow C q j) (nodePart j m)) := by
        refine iSup_le fun k => ?_
        rcases k with - | k
        · exact le_sup_left
        · exact (A.layer_succ_le_otherSpaces CartanDatum.slTwo.cartan_diag
            CartanDatum.slTwo.cartan_nonpos CartanDatum.slTwo.d_pos hr1 hsh hvm k).trans
              le_sup_right
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle (htop ▸ Submodule.mem_top (x := u)))
      have ha' : a ∈ A.lSpace (monomialEigen CartanDatum.slTwo.d (qPow C q j) (nodePart j m)) :=
        (Submodule.span_singleton_le_iff_mem _ _).2 ((Submodule.mem_iInf _).2 fun y =>
          End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hvm y))) ha
      rw [Submodule.disjoint_def.1 (A.iSupIndep_lSpace _) b
        ((Submodule.add_mem_iff_right _ ha').1 hu) hb, add_zero]
      exact ha
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 ((Submodule.mem_iInf _).2 fun y =>
        End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hvm y)))
  · rw [hcoeff, Ne, Nat.cast_eq_zero, Submodule.finrank_eq_zero] at hx
    by_contra hne
    push Not at hne
    refine hx (eq_bot_iff.2 fun u hu => ?_)
    refine Submodule.disjoint_def.1 (A.iSupIndep_lSpace _) u hu ?_
    refine ((iSup_le fun k => (hlayer k).trans (iSup₂_le ?_)) :
      (⨆ k, A.layer v k) ≤ A.otherSpaces (monomialEigen CartanDatum.slTwo.d (qPow C q j) x))
      (htop ▸ Submodule.mem_top (x := u))
    rintro _ ⟨y, hy, rfl⟩
    refine le_biSup A.lSpace fun h => ?_
    obtain ⟨β, rfl⟩ := exists_of_mem_rootSums k y hy
    exact hne β ((monomialEigen_injective CartanDatum.slTwo.d_pos hr1 h).symm.trans
      (sub_eq_add_neg _ _).symm)
  · have hA1 : A.OnlyNode 0 := fun i hi => absurd (Subsingleton.elim i 0) hi
    have hAf : A.FullAt 0 := isFull_loopAction W.typeOne.1 hq' 0
    obtain ⟨hBs, -, hspace⟩ := A.rankOne_of_simple CartanDatum.slTwo.cartan_diag
      CartanDatum.slTwo.cartan_nonpos CartanDatum.slTwo.d_pos hr1 hsh
      hA1 hAf hA hv.1 hvm hvp
    have key : ∀ r' : ℂˣ, r' = qPow C q j →
        ∀ B : LoopAction slTwoCartan slTwoSymmetriser r' W, B.IsFull → B.IsSimple →
        (∀ i l, B.xPlus i l v = 0) →
        (∀ y, B.cartan y v = monomialEigen slTwoSymmetriser r' (nodeExponent j m) y • v) →
        ∀ M, (finrank ℂ (B.lSpace (monomialEigen slTwoSymmetriser r' M)) : ℤ) =
          g (monomialEigen slTwoSymmetriser (qPow C q j) M) := by
      rintro _ rfl B h1 h2 h3 h4 M
      exact hg W B v h1 h2 hv.1 h3 h4 _
    rw [hcoeff,
      show A.lSpace (monomialEigen CartanDatum.slTwo.d (qPow C q j) _) = _ from hspace n]
    refine (key (qPow C q j ^ CartanDatum.slTwo.d 0) (pow_one (qPow C q j)) _
      (A.isFull_rankOne 0 _ hAf) hBs (fun _ l => hvp 0 l)
      (fun y => ?_) _).trans ?_
    · show _ = monomialEigen (fun _ => 1) (qPow C q j ^ CartanDatum.slTwo.d 0) _ y • v
      rw [← nodeExponent_nodePart j m, monomialEigen_nodeExponent]
      exact hvm _
    · exact congrArg (fun M => g (monomialEigen slTwoSymmetriser (qPow C q j) M))
        (nodeExponent_nodePart_add n)

/-- **Expansions exist.** -/
theorem exists_isSl2Expansion (hq : ¬ IsOfFinOrder q) (hm : IsDominantAt j m) :
    ∃ L, IsSl2Expansion C q j m L := by
  classical
  obtain ⟨μ, -, hμ⟩ := exists_variables_eq (M := nodePart j m) fun ⟨i, b⟩ => hm b
  obtain ⟨W, hW, v, hv⟩ := exists_slTwo_simple_highest (r := qPow C q j)
    (fun h => hq (h.of_pow (C.d_pos j).ne')) μ
  simp only [← hμ] at hv
  obtain ⟨-, hsupp, -⟩ := qCharacter_slTwo_of_highest hq hm W hW hv
  set f := fun β : ℂˣ →₀ ℕ =>
    nodePart j m - β.sum fun b k => k • aExponent CartanDatum.slTwo (qPow C q j) 0 b with hf
  have hinj : Function.Injective f := fun β β' h => injective_sub_sum (C := C) (j := j) (m := m) hq
    (by simpa only [hf, nodePart_sub] using congrArg (nodeExponent (0 : Fin 1)) h)
  set χ := qCharacter CartanDatum.slTwo (qPow C q j) W with hχ
  have hnn : ∀ x, 0 ≤ χ.coeff x := fun x => by
    rw [hχ, coeff_qCharacter W.typeOne fun h => hq (h.of_pow (C.d_pos j).ne')]
    exact Nat.cast_nonneg _
  set T := (χ.coeff.comapDomain f hinj.injOn).mapRange Int.toNat Int.toNat_zero with hT
  refine ⟨_, hm, W, hW, ⟨v, hv⟩, T, ?_, rfl⟩
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [← hχ, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hx : ∃ β, x = f β
  · obtain ⟨β, rfl⟩ := hx
    rw [Finset.sum_eq_single β]
    · simp [hT, hf, Int.toNat_of_nonneg (hnn _)]
    · intro b _ hb
      simp only [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne fun h => hb (hinj h).symm
    · intro h
      simp [Finsupp.notMem_support_iff.1 h]
  · have h0 : χ.coeff x = 0 := not_not.1 fun h => hx (hsupp x h)
    rw [h0, Finset.sum_eq_zero fun b _ => by
      simp only [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne fun h => hx ⟨b, h⟩]

/-- The coefficients of an expansion: it lives below its monomial, has coefficient one there, and
otherwise the dimensions of the eigenspaces of a simple rank-one action. -/
theorem IsSl2Expansion.spec (hq : ¬ IsOfFinOrder q) {L : (I × ℂˣ →₀ ℤ) →₀ ℕ}
    (hL : IsSl2Expansion C q j m L) :
    L m = 1 ∧
    (∀ r, L r ≠ 0 → ∃ β : ℂˣ →₀ ℕ, r = m - β.sum fun b k => k • aExponent C q j b) ∧
    ∀ g : (CartanIndex Unit → ℂ) → ℤ,
      (∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
        (B : LoopAction slTwoCartan slTwoSymmetriser (qPow C q j) U) (u : U), B.IsFull →
        B.IsSimple → u ≠ 0 → (∀ i l, B.xPlus i l u = 0) →
        (∀ x, B.cartan x u =
          monomialEigen slTwoSymmetriser (qPow C q j) (nodeExponent j m) x • u) →
        ∀ p, (finrank ℂ (B.lSpace p) : ℤ) = g p) →
      ∀ n, (L (m + nodeRoots (fun i j => C.cartan i j) C.d q j n) : ℤ) =
        g (monomialEigen slTwoSymmetriser (qPow C q j)
          (nodeExponent j (m + nodeRoots (fun i j => C.cartan i j) C.d q j n))) := by
  classical
  obtain ⟨hm, W, hW, ⟨v, hv⟩, T, hχ, rfl⟩ := hL
  obtain ⟨h1, h2, h3⟩ := qCharacter_slTwo_of_highest hq hm W hW hv
  set f := fun β : ℂˣ →₀ ℕ =>
    nodePart j m - β.sum fun b k => k • aExponent CartanDatum.slTwo (qPow C q j) 0 b
  set e := fun β : ℂˣ →₀ ℕ => m - β.sum fun b k => k • aExponent C q j b
  have hinje : Function.Injective e := fun β β' h =>
    injective_sub_sum hq (congrArg (nodeExponent j) h)
  have hinjf : Function.Injective f := fun β β' h => injective_sub_sum (C := C) (j := j) (m := m) hq
    (by simpa only [f, nodePart_sub] using congrArg (nodeExponent (0 : Fin 1)) h)
  set χ := qCharacter CartanDatum.slTwo (qPow C q j) W
  have hTχ : ∀ β, χ.coeff (f β) = T β := fun β => by
    rw [hχ, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single β]
    · simp [f]
    · intro b _ hb
      simp only [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne fun h => hb (hinjf h).symm
    · intro h
      simp [Finsupp.notMem_support_iff.1 h]
  have hTL : ∀ β, (T.sum fun β t => Finsupp.single (e β) t) (e β) = T β := fun β => by
    show T.mapDomain e (e β) = _
    exact Finsupp.mapDomain_apply hinje T β
  have hoff : ∀ r, (∀ β, r ≠ e β) → (T.sum fun β t => Finsupp.single (e β) t) r = 0 :=
    fun r hr => Finsupp.mapDomain_of_notMem_range T r fun ⟨β, h⟩ => hr β h.symm
  refine ⟨?_, fun r hr => ?_, fun g hg n => ?_⟩
  · have he : e 0 = m := by simp [e]
    have hfz : f 0 = nodePart j m := by simp [f]
    have := hTχ 0
    rw [hfz, h1] at this
    rw [show (fun β t => Finsupp.single (m - β.sum fun b k => k • aExponent C q j b) t) =
      fun β t => Finsupp.single (e β) t from rfl]
    calc (T.sum fun β t => Finsupp.single (e β) t) m = T 0 := he ▸ hTL 0
      _ = 1 := by exact_mod_cast this.symm
  · by_contra h
    push Not at h
    exact hr (hoff r h)
  · rw [← h3 g hg n]
    have hiff : ∀ β, m + nodeRoots (fun i j => C.cartan i j) C.d q j n = e β ↔
        nodePart j m + nodeRoots (fun i j => CartanDatum.slTwo.cartan i j) CartanDatum.slTwo.d
          (qPow C q j) 0 n = f β := by
      intro β
      have hn := nodeExponent_nodePart_add (C := C) (q := q) (j := j) (m := m) n
      refine ⟨fun h => nodeExponent_zero_injective ?_, fun h => ?_⟩
      · rw [hn, h, nodePart_sub]
      · have h' := congrArg (nodeExponent (0 : Fin 1)) h
        rw [hn, nodePart_sub, sub_sum_eq_add_nodeRoots] at h'
        rw [nodeRoots_eq_of_nodeExponent_eq (C.d_pos j) hq h']
        exact (sub_sum_eq_add_nodeRoots β).symm
    by_cases hn : ∃ β, m + nodeRoots (fun i j => C.cartan i j) C.d q j n = e β
    · obtain ⟨β, hβ⟩ := hn
      rw [(hiff β).1 hβ, hTχ, hβ]
      exact congrArg Nat.cast (hTL β)
    · push Not at hn
      rw [show (T.sum fun β t => Finsupp.single (m - β.sum fun b k => k • aExponent C q j b) t)
        (m + nodeRoots (fun i j => C.cartan i j) C.d q j n) = 0 from hoff _ hn, Nat.cast_zero]
      by_contra h
      obtain ⟨β, hβ⟩ := h2 _ (Ne.symm h)
      exact hn β ((hiff β).2 hβ)

/-- **Expansions are unique.** -/
theorem IsSl2Expansion.eq (hq : ¬ IsOfFinOrder q) {L L' : (I × ℂˣ →₀ ℤ) →₀ ℕ}
    (hL : IsSl2Expansion C q j m L) (hL' : IsSl2Expansion C q j m L') : L = L' := by
  obtain ⟨-, hs, hv⟩ := hL.spec hq
  obtain ⟨-, hs', hv'⟩ := hL'.spec hq
  obtain ⟨g, -, -, hg⟩ := RankOne.exists_mult_of_isSimple (k := ℂ) (q := qPow C q j)
    (qPow_sub_inv_ne_zero hq j) (fun h => hq (h.of_pow (C.d_pos j).ne'))
    (m := nodeExponent j m) fun b => hL.1 b
  ext r
  by_cases hr : ∃ n, r = m + nodeRoots (fun i j => C.cartan i j) C.d q j n
  · obtain ⟨n, rfl⟩ := hr
    exact_mod_cast (hv g hg n).trans (hv' g hg n).symm
  · have h0 : ∀ K : (I × ℂˣ →₀ ℤ) →₀ ℕ, (∀ r, K r ≠ 0 → ∃ β : ℂˣ →₀ ℕ,
        r = m - β.sum fun b k => k • aExponent C q j b) → K r = 0 := fun K hK => by
      by_contra h
      obtain ⟨β, hβ⟩ := hK r h
      exact hr ⟨_, hβ.trans (sub_sum_eq_add_nodeRoots β)⟩
    rw [h0 L hs, h0 L' hs']

/-- Products of factors `A` multiply. -/
theorem aProduct_add (β β' : I × ℂˣ →₀ ℕ) :
    aProduct C q (β + β') = aProduct C q β + aProduct C q β' := by
  unfold aProduct
  refine Finsupp.sum_add_index' ?_ ?_
  · exact fun x => zero_nsmul (aExponent C q x.1 x.2)
  · exact fun x a b => add_nsmul (aExponent C q x.1 x.2) a b

/-- A translate by root exponents of one node lies below by a product of factors `A`. -/
theorem sub_sum_add_aProduct (β : ℂˣ →₀ ℕ) :
    m - (β.sum fun b k => k • aExponent C q j b) +
      aProduct C q (β.mapDomain (Prod.mk j)) = m := by
  suffices h : aProduct C q (β.mapDomain (Prod.mk j)) =
      β.sum fun b k => k • aExponent C q j b by rw [h, sub_add_cancel]
  induction β using Finsupp.induction_linear with
  | zero => simp [aProduct]
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, aProduct_add, hf, hg,
      Finsupp.sum_add_index' (h := fun b k => k • aExponent C q j b)
        (fun _ => zero_smul ℕ _) fun _ _ _ => add_smul _ _ _]
  | single c k => simp [Finsupp.mapDomain_single, aProduct]

/-- A product of factors `A` is trivial only when it is empty. -/
theorem aProduct_eq_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {β : I × ℂˣ →₀ ℕ}
    (h : aProduct C q β = 0) : β = 0 := by
  classical
  by_contra hβ
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hβ
  have hrn : ∀ (y : I × ℂˣ) (k : ℕ), RightNegative q (k • -aExponent C q y.1 y.2) := fun y k =>
    (rightNegative_neg_rootExponent hq C.d_pos hC.shortStrings y.1 y.2).nsmul k
  have hsum : β.sum (fun y k => k • -aExponent C q y.1 y.2) = 0 := by
    rw [← neg_eq_zero.2 h, aProduct, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    simp only [smul_neg]
  rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hx] at hsum
  refine (hrn x (β x)).add_ne_zero (RightNegative.sum _ fun y _ => hrn y _) (fun h0 => ?_) hsum
  have h1 := DFunLike.congr_fun h0 (x.1, x.2 * q ^ C.d x.1)
  rw [Finsupp.smul_apply, Finsupp.neg_apply, aExponent,
    rootExponent_apply_top hq (C.d_pos x.1)] at h1
  simp [Finsupp.mem_support_iff.1 hx] at h1

end QuantumGroup.QuantumAffine
