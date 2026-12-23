/-
Lusztig's operators on the objects of `O_int`.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Basic
import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule
import Canon.Lemmas.RootSystem.LongestWordWeights
import Canon.Lemmas.RootSystem.WeylCharacterValue

/-!
# Lusztig's operators on `O_int`

On a finite-dimensional object of `O_int` the operator `braidOp M i` is the braid element of a
module over quantum `sl₂`.  Hence it is invertible, it commutes with the homomorphisms, it
implements the braid automorphism `T_i`, and the operator of a word moves the weights by the word
(Lusztig, Introduction to Quantum Groups, 5.2, 37.1).

## Main results

* `QuantumGroup.OIntRep.isSl2WeightModule`: the quantum `sl₂` of one index on `M`.
* `QuantumGroup.OIntRep.isUnit_wordOp`, `comp_wordOp`, `wordOp_mul`,
  `wordOp_mem_weightPiece`.
-/

universe u

namespace QuantumGroup

namespace IsSl2WeightModule

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {v : kˣ} {E F K K' : Module.End k V} {P : ℤ → Module.End k V}
  {E₂ F₂ K₂ K₂' : Module.End k W} {P₂ : ℤ → Module.End k W}

/-- A linear map between two modules over quantum `sl₂` with finitely many weights that commutes
with `E`, `F` and `K` commutes with their braid elements. -/
theorem comp_braidElt (h : IsSl2WeightModule v E F K K' P)
    (h₂ : IsSl2WeightModule v E₂ F₂ K₂ K₂' P₂) {f : V →ₗ[k] W} (hE : f ∘ₗ E = E₂ ∘ₗ f)
    (hF : f ∘ₗ F = F₂ ∘ₗ f) (hK : f ∘ₗ K = K₂ ∘ₗ f) :
    f ∘ₗ braidElt v (dividedPowerB v E) (dividedPowerB v F) P =
      braidElt v (dividedPowerB v E₂) (dividedPowerB v F₂) P₂ ∘ₗ f := by
  set S := LinearMap.eqLocus (f ∘ₗ braidElt v (dividedPowerB v E) (dividedPowerB v F) P)
    (braidElt v (dividedPowerB v E₂) (dividedPowerB v F₂) P₂ ∘ₗ f) with hS
  have hmem : ∀ N η, K η = (v : k) ^ ((N : ℕ) : ℤ) • η → E η = 0 → ∀ j, j ≤ N →
      dividedPowerB v F j η ∈ S := by
    intro N η hη hE0 j hj
    have hFj : ∀ t, f (dividedPowerB v F t η) = dividedPowerB v F₂ t (f η) := fun t => by
      have hpow : ∀ n : ℕ, ∀ x, f ((F ^ n) x) = (F₂ ^ n) (f x) := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          intro x
          rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih,
            show f (F x) = F₂ (f x) from LinearMap.congr_fun hF x]
      simp [dividedPowerB, hpow]
    have hK₂ : K₂ (f η) = (v : k) ^ (N : ℤ) • f η := by
      rw [← LinearMap.comp_apply, ← hK, LinearMap.comp_apply, hη, map_smul]
    have hE₂ : E₂ (f η) = 0 := by
      rw [← LinearMap.comp_apply, ← hE, LinearMap.comp_apply, hE0, map_zero]
    rw [hS, LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply,
      h.braidElt_apply_string hη hE0 hj, map_smul, hFj, hFj,
      h₂.braidElt_apply_string hK₂ hE₂ hj]
  obtain ⟨T, hT⟩ := S.exists_isCompl
  have hp : (1 : Module.End k V) = S.subtype ∘ₗ S.projectionOnto T hT :=
    h.ext_string fun N η hη hE0 j hj =>
      (congrArg Subtype.val
        (Submodule.projectionOnto_apply_left hT ⟨_, hmem N η hη hE0 j hj⟩)).symm
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ S := by
    rw [← Module.End.one_apply (R := k) (M := V) x, hp]
    exact (S.projectionOnto T hT x).2
  exact hx

end IsSl2WeightModule

namespace OIntRep

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [hfin : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

omit [DecidableEq I] in
/-- The action of `K_i` on a weight vector. -/
theorem K_single_apply {M : OIntRep C q} {x : I → ℤ} {v : M.V} (hv : v ∈ M.weightPiece x)
    (i : I) : M.ρ (Uq.K k q (RootDatum.rootLattice C) (single i 1)) v =
      ((q ^ C.d i : kˣ) : k) ^ x i • v := by
  rw [mem_weightPiece.1 hv, ← Units.val_zpow_eq_zpow_val, ← zpow_natCast q, ← zpow_mul]
  simp [CartanDatum.weight]

omit [DecidableEq I] in
/-- An object of `O_int` of finite dimension is, for every index, a module over quantum `sl₂`
with finitely many weights, with the projections used in `braidOp`. -/
theorem isSl2WeightModule (M : OIntRep C q) [FiniteDimensional k M.V] (i : I) :
    IsSl2WeightModule (q ^ C.d i) (M.ρ (Uq.E k q (RootDatum.rootLattice C) i))
      (M.ρ (Uq.F k q (RootDatum.rootLattice C) i))
      (M.ρ (Uq.K k q (RootDatum.rootLattice C) (single i 1)))
      (M.ρ (Uq.K k q (RootDatum.rootLattice C) (single i (-1))))
      (fun n => diag M fun x => if x i = n then 1 else 0) := by
  classical
  have hP : ∀ {x : I → ℤ} {v : M.V}, v ∈ M.weightPiece x → ∀ n,
      diag M (fun y => if y i = n then 1 else 0) v = if x i = n then v else 0 := fun hv n => by
    rw [diag_apply _ hv]
    split_ifs <;> simp
  have hfin : {n | diag M (fun y => if y i = n then 1 else 0) ≠ 0}.Finite := by
    refine ((Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightPiece M)).image
      fun x => x i).subset fun n hn => ?_
    by_contra hcon
    refine hn (ext_weightPiece fun x v hv => ?_)
    rw [hP hv, LinearMap.zero_apply]
    split_ifs with h1
    · by_contra h0
      exact hcon ⟨x, fun h2 => h0 (by rwa [h2, Submodule.mem_bot] at hv), h1⟩
    · rfl
  refine ⟨Uq.pow_ne_one_of_not_root (C := C) hq.out i, ?_, ?_, ?_, ?_, ?_, fun m n => ?_, hfin,
    ?_, fun n => ?_⟩
  · rw [← map_mul, Uq.K_mul_K, ← single_add, add_neg_cancel, single_zero, Uq.K_zero, map_one]
  · rw [← map_mul, Uq.K_mul_K, ← single_add, neg_add_cancel, single_zero, Uq.K_zero, map_one]
  · rw [← map_mul, Uq.K_single_mul_E i i 1, one_mul, C.cartan_diag, map_smul, map_mul,
      Units.val_zpow_eq_zpow_val]
  · rw [← map_mul, Uq.K_single_mul_F i i 1, one_mul, C.cartan_diag, map_smul, map_mul,
      Units.val_zpow_eq_zpow_val]
  · rw [← map_mul, ← map_mul, ← map_sub, Uq.E_mul_F_sub, map_smul, map_sub,
      Units.val_inv_eq_inv_val, single_neg]
    rfl
  · rw [diag_mul]
    split_ifs with h
    · subst h
      congr 1
      funext x
      simp
    · refine ext_weightPiece fun x v hv => ?_
      rw [diag_apply _ hv, LinearMap.zero_apply, Pi.mul_apply]
      split_ifs with h1 h2 <;> simp_all
  · refine ext_weightPiece fun x v hv => ?_
    rw [finsum_eq_sum _ hfin, LinearMap.sum_apply, Module.End.one_apply,
      Finset.sum_eq_single (x i)]
    · rw [hP hv, if_pos rfl]
    · intro n _ hn
      rw [hP hv, if_neg (Ne.symm hn)]
    · intro hn
      have h1 : diag M (fun y => if y i = x i then 1 else 0) = 0 := by
        by_contra h2
        exact hn (hfin.mem_toFinset.2 h2)
      rw [h1, LinearMap.zero_apply]
  · refine ext_weightPiece fun x v hv => ?_
    rw [Module.End.mul_apply, LinearMap.smul_apply, hP hv]
    split_ifs with h1
    · rw [K_single_apply hv, h1]
    · rw [map_zero, smul_zero]

omit [DecidableEq I] in
/-- Lusztig's operators are invertible. -/
theorem isUnit_braidOp (M : OIntRep C q) [FiniteDimensional k M.V] (i : I) :
    IsUnit (braidOp M i) :=
  (isSl2WeightModule M i).isUnit_braidElt

omit [DecidableEq I] in
/-- The operators of words are invertible. -/
theorem isUnit_wordOp (M : OIntRep C q) [FiniteDimensional k M.V] (w : List I) :
    IsUnit (wordOp M w) :=
  List.prod_isUnit fun t ht => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
    exact isUnit_braidOp M i

omit [DecidableEq I] in
/-- The operators of words commute with the homomorphisms. -/
theorem comp_wordOp {M N : OIntRep C q} [FiniteDimensional k M.V] [FiniteDimensional k N.V]
    {f : M.V →ₗ[k] N.V} (hf : Hopf.IsRepHom M.ρ N.ρ f) (w : List I) :
    f ∘ₗ wordOp M w = wordOp N w ∘ₗ f := by
  induction w with
  | nil => rw [wordOp_nil, wordOp_nil, Module.End.one_eq_id, Module.End.one_eq_id,
      LinearMap.comp_id, LinearMap.id_comp]
  | cons i w ih =>
    rw [wordOp_cons, wordOp_cons, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, braidOp,
      (isSl2WeightModule M i).comp_braidElt (isSl2WeightModule N i) (hf _) (hf _) (hf _),
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
    rfl

/-- The operator of a word implements its braid automorphism. -/
theorem wordOp_mul (hC : C.IsFiniteType) (M : OIntRep C q) [FiniteDimensional k M.V]
    (w : List I) (u : Uq k q (RootDatum.rootLattice C)) :
    wordOp M w * M.ρ u = M.ρ (Uq.braidWord k q hC hq.out w u) * wordOp M w :=
  Uq.prod_map_mul_map_eq hC hq.out
    (fun i x => Uq.braidElt_mul_map_eq_map_braid hC hq.out i (P := fun i n =>
      diag M fun y => if y i = n then 1 else 0) (isSl2WeightModule M i) x) w u

/-- The operator of a word acts on the weights by the word. -/
theorem wordOp_mem_weightPiece (hC : C.IsFiniteType) {M : OIntRep C q}
    [FiniteDimensional k M.V] (w : List I) {x : I → ℤ} {v : M.V} (hv : v ∈ M.weightPiece x) :
    wordOp M w v ∈ M.weightPiece (C.weightWord w x) := by
  refine mem_weightPiece.2 fun μ => ?_
  have h := LinearMap.congr_fun (wordOp_mul hC M w
    (Uq.K k q (RootDatum.rootLattice C) (C.wordProd w.reverse μ))) v
  rw [Module.End.mul_apply, Module.End.mul_apply, mem_weightPiece.1 hv, map_smul,
    Uq.braidWord_K, C.wordProd_apply_reverse] at h
  rw [← h, C.weight_weightWord]

end OIntRep

end QuantumGroup
