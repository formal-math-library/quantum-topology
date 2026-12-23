/-
The action of U_q(sl_3) on the states of A2 webs.
-/
import Canon.Lemmas.QuantumGroup.ExteriorPowerHom
import Canon.Lemmas.QuantumGroup.ExteriorWordRep
import Canon.Lemmas.Skein.Spider.A2.QWeights
import Mathlib.Tactic.Module

/-!
# The action of `U_q(sl_3)` on states

A state `(true, j)` stands for the vector `x_j` of the natural module and `(false, 2 - j)` for the
multiple of the dual vector of `x_j` by which the plain evaluation has the weight of the upper
arc. On lists of states the generators act through the coproducts `E ⊗ K + 1 ⊗ E`,
`F ⊗ 1 + K⁻¹ ⊗ F` and `K ⊗ K`, and they commute with the state sums of cups, caps and vertices.

## Main definitions

* `Skein.A2Layers.repOf`, `Skein.A2Layers.coordOf`: the modules of the ends and their coordinates.
* `Skein.A2Layers.actE`, `Skein.A2Layers.actF`, `Skein.A2Layers.actK`: the action on lists.

## Main results

* `Skein.A2Layers.coordOf_rho` and its analogues: the action on one end.
* `Skein.A2Layers.loc_comm_E` and its analogues: the pieces commute with the action.
-/

noncomputable section

namespace Skein.A2Layers

open Finsupp QuantumGroup

/-- The component of a weight at a node. -/
def comp (i : Fin 2) (w : ℤ × ℤ) : ℤ :=
  if i = 0 then w.1 else w.2

/-- The state from which `E i` leads and to which `F i` leads is the successor of this one. -/
def node (i : Fin 2) (x : Bool) : Fin 2 :=
  if x then i else i.rev

/-- The weight of an end at a node. -/
theorem comp_weight (i : Fin 2) (x : Bool) (j : Fin 3) :
    comp i (weight (x, j)) = (if j = (node i x).castSucc then 1 else 0) -
      (if j = (node i x).succ then 1 else 0) := by
  fin_cases i <;> cases x <;> fin_cases j <;> rfl

variable {K : Type} [Field K]

/-- The sign of the raising operators on an end. -/
def sgn (x : Bool) : K :=
  if x then 1 else -1

variable (q : Kˣ)

/-- The raising operator of a node on a list of ends. -/
def stateE (i : Fin 2) : List End → List End →₀ K
  | [] => 0
  | e :: σ =>
      (if e.2 = (node i e.1).succ then
          single ((e.1, (node i e.1).castSucc) :: σ) (sgn e.1 * (q : K) ^ comp i (wsum σ))
        else 0) + (stateE i σ).mapDomain (List.cons e)

/-- The lowering operator of a node on a list of ends. -/
def stateF (i : Fin 2) : List End → List End →₀ K
  | [] => 0
  | e :: σ =>
      (if e.2 = (node i e.1).castSucc then
          single ((e.1, (node i e.1).succ) :: σ) (sgn e.1)
        else 0) + (q : K) ^ (-comp i (weight e)) • (stateF i σ).mapDomain (List.cons e)

/-- The raising operator of a node on combinations of lists. -/
def actE (i : Fin 2) : (List End →₀ K) →ₗ[K] (List End →₀ K) :=
  linearCombination K (stateE q i)

/-- The lowering operator of a node on combinations of lists. -/
def actF (i : Fin 2) : (List End →₀ K) →ₗ[K] (List End →₀ K) :=
  linearCombination K (stateF q i)

/-- The torus operator of a node on combinations of lists. -/
def actK (i : Fin 2) : (List End →₀ K) →ₗ[K] (List End →₀ K) :=
  linearCombination K fun σ => single σ ((q : K) ^ comp i (wsum σ))

/-- The raising operator on a single list. -/
@[simp] theorem actE_single (i : Fin 2) (σ : List End) (r : K) :
    actE q i (single σ r) = r • stateE q i σ := by
  simp [actE]

/-- The lowering operator on a single list. -/
@[simp] theorem actF_single (i : Fin 2) (σ : List End) (r : K) :
    actF q i (single σ r) = r • stateF q i σ := by
  simp [actF]

/-- The torus operator on a single list. -/
@[simp] theorem actK_single (i : Fin 2) (σ : List End) (r : K) :
    actK q i (single σ r) = single σ (r * (q : K) ^ comp i (wsum σ)) := by
  simp [actK]

omit q in
/-- A single state as a multiple of a basis state. -/
theorem single_eq_smul_lsingle (τ : List End) (r : K) :
    single τ r = r • lsingle (R := K) τ (1 : K) :=
  (smul_single_one τ r).symm

/-- Cups and vertices make vectors that the raising operators kill. -/
theorem loc_comm_E (i : Fin 2) (k : Kind) {σ : List End} (hσ : letters σ = k.dom) :
    actE q i (loc (qWeights q) k σ) =
      linearCombination K (loc (qWeights q) k) (stateE q i σ) := by
  have hq : (q : K) ≠ 0 := q.ne_zero
  cases k with
  | cup x =>
    obtain rfl : σ = [] := by simpa [Kind.dom] using hσ
    fin_cases i <;> cases x <;>
      simp [loc, Fin.sum_univ_three, stateE, node, sgn, comp, wsum, weight, qWeights, arcWeight,
        map_add, mapDomain_single, smul_single, Units.val_inv_eq_inv_val, hq, ← single_add,
        -single_neg]
  | cap x =>
    obtain ⟨⟨y, a⟩, ⟨z, b⟩, rfl⟩ : ∃ e e', σ = [e, e'] :=
      List.length_eq_two.1 (by simpa [Kind.dom] using congrArg List.length hσ)
    obtain ⟨rfl, rfl⟩ : y = x ∧ z = !x := by simpa [Kind.dom] using hσ
    fin_cases i <;> cases y <;> fin_cases a <;> fin_cases b <;>
      simp [loc, stateE, node, sgn, comp, wsum, weight, qWeights, arcWeight, map_add,
        mapDomain_single, smul_single, Units.val_inv_eq_inv_val, hq, zpow_neg]
  | vert x =>
    obtain rfl : σ = [] := by simpa [Kind.dom] using hσ
    fin_cases i <;> cases x <;>
      simp [loc, Fin.sum_univ_three, stateE, node, sgn, comp, wsum, weight, qWeights,
        inversions, vertexScale, map_add, mapDomain_single, smul_single,
        Units.val_inv_eq_inv_val, ← single_neg] <;>
      simp only [single_eq_smul_lsingle] <;>
      match_scalars <;> field_simp <;> ring

/-- Cups and vertices make vectors that the lowering operators kill. -/
theorem loc_comm_F (i : Fin 2) (k : Kind) {σ : List End} (hσ : letters σ = k.dom) :
    actF q i (loc (qWeights q) k σ) =
      linearCombination K (loc (qWeights q) k) (stateF q i σ) := by
  have hq : (q : K) ≠ 0 := q.ne_zero
  cases k with
  | cup x =>
    obtain rfl : σ = [] := by simpa [Kind.dom] using hσ
    fin_cases i <;> cases x <;>
      simp [loc, Fin.sum_univ_three, stateF, node, sgn, comp, weight, qWeights, arcWeight,
        map_add, mapDomain_single, smul_single, Units.val_inv_eq_inv_val, hq, ← single_add,
        -single_neg]
  | cap x =>
    obtain ⟨⟨y, a⟩, ⟨z, b⟩, rfl⟩ : ∃ e e', σ = [e, e'] :=
      List.length_eq_two.1 (by simpa [Kind.dom] using congrArg List.length hσ)
    obtain ⟨rfl, rfl⟩ : y = x ∧ z = !x := by simpa [Kind.dom] using hσ
    fin_cases i <;> cases y <;> fin_cases a <;> fin_cases b <;>
      simp [loc, stateF, node, sgn, comp, weight, qWeights, arcWeight, map_add,
        mapDomain_single, smul_single, Units.val_inv_eq_inv_val, hq, zpow_neg]
  | vert x =>
    obtain rfl : σ = [] := by simpa [Kind.dom] using hσ
    fin_cases i <;> cases x <;>
      simp [loc, Fin.sum_univ_three, stateF, node, sgn, comp, weight, qWeights,
        inversions, vertexScale, map_add, mapDomain_single, smul_single,
        Units.val_inv_eq_inv_val, zpow_neg, ← single_neg] <;>
      simp only [single_eq_smul_lsingle] <;>
      match_scalars <;> field_simp <;> ring

/-- The pieces keep the weights. -/
theorem loc_comm_K (i : Fin 2) (k : Kind) (σ : List End) :
    actK q i (loc (qWeights q) k σ) =
      linearCombination K (loc (qWeights q) k) (actK q i (single σ 1)) := by
  rw [actK_single, linearCombination_single, one_mul]
  conv_lhs => rw [← (loc (qWeights q) k σ).sum_single]
  conv_rhs => rw [← (loc (qWeights q) k σ).sum_single]
  rw [map_finsuppSum, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun τ hτ => ?_
  rw [actK_single, smul_single, smul_eq_mul, mul_comm,
    (letters_of_mem_support_loc _ hτ).2.2]

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The module of an end: the natural module for an upward one, else its dual. -/
def repOf : Bool → Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))
  | true => exteriorPower 3 q 1
  | false => Hopf.FDRep.dual (exteriorPower 3 q 1)

/-- The letters as the basis of the natural module. -/
def letterEquiv : Fin 3 ≃ exteriorPower.Subsets 3 1 :=
  Equiv.ofBijective _ (exteriorPower.letterSet_bijective 3)

/-- The coordinates of the modules of the ends. -/
def coordOf : ∀ x : Bool, (repOf q x).V →ₗ[K] (End →₀ K)
  | true => lmapDomain K K fun S => (true, letterEquiv.symm S)
  | false => ∑ j : Fin 3, lsingle (false, j.rev) ∘ₗ
      ((arcWeight q j : K) • LinearMap.applyₗ (single (letterEquiv j) (1 : K)))

/-- The coordinates of a basis vector of the natural module. -/
theorem coordOf_true_single (j : Fin 3) (r : K) :
    coordOf q true (single (letterEquiv j) r) = single (true, j) r := by
  refine (mapDomain_single (f := fun S => (true, letterEquiv.symm S))).trans ?_
  rw [Equiv.symm_apply_apply]

/-- The coordinates of a functional at a dual state. -/
theorem coordOf_false_apply (φ : Module.Dual K (exteriorPower.Subsets 3 1 →₀ K)) (e : End) :
    coordOf q false φ e =
      if e.1 = false then (arcWeight q e.2.rev : K) * φ (single (letterEquiv e.2.rev) 1) else 0 := by
  change ((∑ j : Fin 3, lsingle (false, j.rev) ∘ₗ
      ((arcWeight q j : K) • LinearMap.applyₗ (single (letterEquiv j) (1 : K))) :
        Module.Dual K (exteriorPower.Subsets 3 1 →₀ K) →ₗ[K] (End →₀ K)) φ) e = _
  simp only [Fin.sum_univ_three]
  obtain ⟨x, k⟩ := e
  cases x <;> fin_cases k <;> simp [Fin.ext_iff]

/-- The coordinates determine a vector. -/
theorem coordOf_injective : ∀ x, Function.Injective (coordOf q x)
  | true => mapDomain_injective fun S T h => letterEquiv.symm.injective (Prod.ext_iff.1 h).2
  | false => fun (φ : Module.Dual K (exteriorPower.Subsets 3 1 →₀ K))
      (ψ : Module.Dual K (exteriorPower.Subsets 3 1 →₀ K)) h => by
    refine Finsupp.lhom_ext fun S r => ?_
    obtain ⟨j, rfl⟩ := letterEquiv.surjective S
    have hj : coordOf q false φ (false, j.rev) = coordOf q false ψ (false, j.rev) :=
      congrArg (fun w : End →₀ K => w (false, j.rev)) h
    erw [coordOf_false_apply, coordOf_false_apply] at hj
    simp only [if_true, Fin.rev_rev] at hj
    rw [← smul_single_one _ r]
    exact (map_smul φ _ _).trans ((congrArg (r • ·)
      (mul_left_cancel₀ (Units.ne_zero _) hj)).trans (map_smul ψ _ _).symm)

/-- The coordinates are the combinations of the states with the letter. -/
theorem range_coordOf (x : Bool) :
    LinearMap.range (coordOf q x) = supported K K {e : End | e.1 = x} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine (mem_supported' K _).2 fun e he => ?_
    cases x with
    | true =>
      refine mapDomain_of_notMem_range _ _ ?_
      rintro ⟨S, rfl⟩
      exact he rfl
    | false =>
      erw [coordOf_false_apply]
      exact if_neg he
  · rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨⟨y, j⟩, rfl, rfl⟩
    cases y with
    | true => exact ⟨single (letterEquiv j) 1, coordOf_true_single q j 1⟩
    | false =>
      refine ⟨((((arcWeight q j.rev)⁻¹ : Kˣ) : K) • lapply (R := K) (letterEquiv j.rev) :
        Module.Dual K (exteriorPower.Subsets 3 1 →₀ K)), ?_⟩
      ext e
      erw [coordOf_false_apply]
      obtain ⟨z, k⟩ := e
      cases z
      · by_cases hk : k = j
        · subst hk; simp [LinearMap.smul_apply]
        · simp [hk, LinearMap.smul_apply, Finsupp.single_eq_of_ne]
      · simp

/-- The generators on a letter. -/
theorem rho_letterEquiv (i : Fin 2) (j : Fin 3) :
    (exteriorPower.rep 3 1 q hq.out (Uq.E K q _ i) (single (letterEquiv j) 1) =
        if j = i.succ then single (letterEquiv i.castSucc) 1 else 0) ∧
      (exteriorPower.rep 3 1 q hq.out (Uq.F K q _ i) (single (letterEquiv j) 1) =
        if j = i.castSucc then single (letterEquiv i.succ) 1 else 0) ∧
      (exteriorPower.rep 3 1 q hq.out (Uq.K K q _ (Finsupp.single i 1)) (single (letterEquiv j) 1) =
        single (letterEquiv j) ((q : K) ^ comp i (weight (true, j)))) ∧
      exteriorPower.rep 3 1 q hq.out (Uq.K K q _ (-Finsupp.single i 1)) (single (letterEquiv j) 1) =
        single (letterEquiv j) ((q : K) ^ (-comp i (weight (true, j)))) := by
  obtain ⟨hE, hF, hK, hK'⟩ := exteriorPower.rep_generators 3 q i
  have hne := exteriorPower.lower_ne_upper (n := 3) i
  have ht : exteriorPower.torusExponent (n := 3) i (exteriorPower.letterSet 3 j).1 =
      comp i (weight (true, j)) := by
    rw [exteriorPower.torusExponent_letterSet, comp_weight]
    simp [node, exteriorPower.lower, exteriorPower.upper, Fin.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · erw [hE]
    exact exteriorPower.move_letterSet 3 _ _ j hne
  · erw [hF]
    exact exteriorPower.move_letterSet 3 _ _ j hne.symm
  · erw [hK]
    refine (exteriorPower.diagonal_single 1 q _ _ _).trans ?_
    rw [one_mul, Units.val_zpow_eq_zpow_val]
    exact congrArg (fun n : ℤ => single (letterEquiv j) ((q : K) ^ n)) ht
  · erw [hK']
    refine (exteriorPower.diagonal_single 1 q _ _ _).trans ?_
    rw [one_mul, Units.val_zpow_eq_zpow_val]
    exact congrArg (fun n : ℤ => single (letterEquiv j) ((q : K) ^ (-n))) ht

omit hq in
/-- The simple root of a node in the root lattice. -/
theorem root_eq_single (i : Fin (3 - 1)) :
    (RootDatum.rootLattice (glCartan 3)).root i = Finsupp.single i (1 : ℤ) :=
  rfl

/-- The raising operator on one end. -/
def endE (i : Fin 2) : (End →₀ K) →ₗ[K] (End →₀ K) :=
  linearCombination K fun e =>
    if e.2 = (node i e.1).succ then single (e.1, (node i e.1).castSucc) (sgn e.1) else 0

/-- The lowering operator on one end. -/
def endF (i : Fin 2) : (End →₀ K) →ₗ[K] (End →₀ K) :=
  linearCombination K fun e =>
    if e.2 = (node i e.1).castSucc then single (e.1, (node i e.1).succ) (sgn e.1) else 0

/-- A power of the torus operator on one end. -/
def endK (i : Fin 2) (n : ℤ) : (End →₀ K) →ₗ[K] (End →₀ K) :=
  linearCombination K fun e => single e ((q : K) ^ (n * comp i (weight e)))

/-- The generators on the coordinates of one end. -/
theorem coordOf_rho (i : Fin 2) (x : Bool) (v : (repOf q x).V) :
    coordOf q x ((repOf q x).ρ (Uq.E K q _ i) v) = endE i (coordOf q x v) ∧
      coordOf q x ((repOf q x).ρ (Uq.F K q _ i) v) = endF i (coordOf q x v) ∧
      coordOf q x ((repOf q x).ρ (Uq.K K q _ (Finsupp.single i 1)) v) =
        endK q i 1 (coordOf q x v) ∧
      coordOf q x ((repOf q x).ρ (Uq.K K q _ (-Finsupp.single i 1)) v) =
        endK q i (-1) (coordOf q x v) := by
  cases x with
  | true =>
    suffices h : ∀ j : Fin 3,
        coordOf q true ((exteriorPower.rep 3 1 q hq.out) (Uq.E K q _ i)
          (single (letterEquiv j) 1)) = endE i (single (true, j) 1) ∧
        coordOf q true ((exteriorPower.rep 3 1 q hq.out) (Uq.F K q _ i)
          (single (letterEquiv j) 1)) = endF i (single (true, j) 1) ∧
        coordOf q true ((exteriorPower.rep 3 1 q hq.out) (Uq.K K q _ (Finsupp.single i 1))
          (single (letterEquiv j) 1)) = endK q i 1 (single (true, j) 1) ∧
        coordOf q true ((exteriorPower.rep 3 1 q hq.out) (Uq.K K q _ (-Finsupp.single i 1))
          (single (letterEquiv j) 1)) = endK q i (-1) (single (true, j) 1) by
      have ext : ∀ (f : Module.End K (exteriorPower.Subsets 3 1 →₀ K))
          (g : (End →₀ K) →ₗ[K] (End →₀ K)),
          (∀ j, coordOf q true (f (single (letterEquiv j) 1)) = g (single (true, j) 1)) →
            ∀ w : exteriorPower.Subsets 3 1 →₀ K, coordOf q true (f w) = g (coordOf q true w) := by
        intro f g hfg w
        suffices he : (coordOf q true).comp f = g.comp (coordOf q true) from
          LinearMap.congr_fun he w
        refine Finsupp.lhom_ext fun S r => ?_
        obtain ⟨j, rfl⟩ := letterEquiv.surjective S
        rw [← smul_single_one _ r]
        refine (congrArg (coordOf q true) (map_smul f r _)).trans ?_
        refine ((coordOf q true).map_smul r _).trans ?_
        refine Eq.trans ?_ (((congrArg g ((coordOf q true).map_smul r _))).trans
          (map_smul g r _)).symm
        rw [hfg]
        exact congrArg (fun z => r • g z) (coordOf_true_single q j 1).symm
      exact ⟨ext _ _ (fun j => (h j).1) v, ext _ _ (fun j => (h j).2.1) v,
        ext _ _ (fun j => (h j).2.2.1) v, ext _ _ (fun j => (h j).2.2.2) v⟩
    intro j
    obtain ⟨hE, hF, hK, hK'⟩ := rho_letterEquiv q i j
    refine ⟨?_, ?_, ?_, ?_⟩
    · erw [hE]
      simp only [endE, linearCombination_single, one_smul, node, sgn, if_true]
      split_ifs
      · exact coordOf_true_single q _ _
      · exact map_zero _
    · erw [hF]
      simp only [endF, linearCombination_single, one_smul, node, sgn, if_true]
      split_ifs
      · exact coordOf_true_single q _ _
      · exact map_zero _
    · erw [hK, coordOf_true_single]
      simp [endK]
    · erw [hK', coordOf_true_single]
      simp [endK]
  | false =>
    obtain ⟨φ, rfl⟩ : ∃ φ : Module.Dual K (exteriorPower.Subsets 3 1 →₀ K), φ = v := ⟨v, rfl⟩
    have h₀ := coordOf_false_apply q φ
    have hsum : coordOf q false φ = ∑ j : Fin 3, single (false, j.rev)
        ((arcWeight q j : K) * φ (single (letterEquiv j) 1)) := by
      ext ⟨z, k⟩
      refine (h₀ _).trans ?_
      cases z <;> fin_cases k <;> simp [Fin.sum_univ_three, Fin.ext_iff]
    have hq' : (q : K) ≠ 0 := q.ne_zero
    have hl := fun j => rho_letterEquiv q i j
    have hφ : ∀ (S : exteriorPower.Subsets 3 1) (r : K), φ (single S r) = r * φ (single S 1) :=
      fun S r => by rw [← smul_eq_mul r, ← map_smul, smul_single_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      ext ⟨z, k⟩ <;>
      refine (coordOf_false_apply q
        (Hopf.dualRep (exteriorPower.rep 3 1 q hq.out) _ φ) _).trans ?_ <;>
      rw [Hopf.dualRep_apply_apply, hsum]
    · rw [Uq.antipode_apply, Uq.antipode_E, MulOpposite.unop_op, map_neg, LinearMap.neg_apply,
        map_mul, Module.End.mul_apply, root_eq_single, (hl _).2.2.2, ← smul_single_one _ ((q : K) ^ _),
        map_smul, (hl _).1]
      fin_cases i <;> cases z <;> fin_cases k <;>
        simp [endE, node, sgn, comp, weight, arcWeight, Fin.sum_univ_three, Fin.ext_iff,
          Units.val_inv_eq_inv_val, hq', hφ _ (q : K)]
    · rw [Uq.antipode_apply, Uq.antipode_F, MulOpposite.unop_op, map_neg, LinearMap.neg_apply,
        map_mul, Module.End.mul_apply, root_eq_single, (hl _).2.1]
      simp only [apply_ite ((exteriorPower.rep 3 1 q hq.out) (Uq.K K q _ (Finsupp.single i 1))),
        map_zero, (hl _).2.2.1]
      fin_cases i <;> cases z <;> fin_cases k <;>
        simp [endF, node, sgn, comp, weight, arcWeight, Fin.sum_univ_three, Fin.ext_iff,
          Units.val_inv_eq_inv_val, hq', hφ _ ((q : K)⁻¹)]
    · rw [Uq.antipode_apply, Uq.antipode_K, MulOpposite.unop_op, (hl _).2.2.2]
      fin_cases i <;> cases z <;> fin_cases k <;>
        simp [endK, comp, weight, Fin.sum_univ_three, Fin.ext_iff, 
          hφ _ ((q : K)⁻¹), hφ _ (q : K), mul_comm, mul_left_comm]
    · rw [Uq.antipode_apply, Uq.antipode_K, MulOpposite.unop_op, neg_neg, (hl _).2.2.1]
      fin_cases i <;> cases z <;> fin_cases k <;>
        simp [endK, comp, weight, Fin.sum_univ_three, Fin.ext_iff, 
          hφ _ ((q : K)⁻¹), hφ _ (q : K), mul_comm, mul_left_comm]

end Skein.A2Layers
