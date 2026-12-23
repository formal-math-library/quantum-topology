/-
Sums over the graded cuts of a pair on cells.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CellPair
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Invariance
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Preimage
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceTorus

/-!
# Sums over graded cuts

The scalings by contents multiply the operator of a pair on cells by a scalar and keep the
covector, so its symmetric function is a sum over the graded cuts.  A function on a set of
subspaces with finitely many constructible pieces of constancy is simple; the sums of simple
functions are linear and follow the embeddings of smaller sets of cells.

## Main definitions

* `SkeinStructure.PlaneCurve.IsSimpleOn`.

## Main results

* `SkeinStructure.PlaneCurve.omega_shiftOp`.
* `SkeinStructure.PlaneCurve.isSimpleOn_types`.
* `SkeinStructure.PlaneCurve.IsSimpleOn.sum_ite`, `SkeinStructure.PlaneCurve.subspaceSum_map`.
* `SkeinStructure.PlaneCurve.subspaceSum_comap_restrictCells`,
  `SkeinStructure.PlaneCurve.subspaceSum_map_extendCells`.
-/

open Set Module Matrix
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

section Smul

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A non-zero multiple of an operator has the blocks of the operator. -/
theorem blockProd_smul {A : Type*} [CommMonoid A] (g : ℕ → A) (a : End ℂ V) {s : ℂ} (hs : s ≠ 0) :
    blockProd g (s • a) = blockProd g a := by
  have h : ∀ c k, blocksAtLeast (s • a) (s * c) k = blocksAtLeast a c k := fun c k => by
    rw [blocksAtLeast, blocksAtLeast, mul_smul, ← smul_sub, smul_pow, smul_pow,
      LinearMap.ker_smul _ _ (pow_ne_zero _ hs), LinearMap.ker_smul _ _ (pow_ne_zero _ hs)]
  rw [blockProd, ← finprod_comp_equiv (Equiv.mulLeft₀ s hs)]
  simp only [Equiv.mulLeft₀_apply, h]
  rfl

/-- A non-zero multiple of an operator has the terms of the operator. -/
theorem omegaTerm_smul (a : End ℂ V) (U : Submodule ℂ V) {s : ℂ} (hs : s ≠ 0) :
    omegaTerm (s • a) U = omegaTerm a U := by
  have hiff : U ≤ U.comap (s • a) ↔ U ≤ U.comap a :=
    forall₂_congr fun x _ => by simp [U.smul_mem_iff hs]
  by_cases h : U ≤ U.comap a
  · rw [omegaTerm, dif_pos (hiff.2 h), omegaTerm, dif_pos h,
      show (s • a).restrict (hiff.2 h) = s • a.restrict h from rfl,
      show U.mapQ U (s • a) (hiff.2 h) = s • U.mapQ U a h from
        Submodule.linearMap_qext _ (LinearMap.ext fun x => rfl),
      blockProd_smul _ _ hs, blockProd_smul _ _ hs]
  · rw [omegaTerm, dif_neg (hiff.not.2 h), omegaTerm, dif_neg h]

end Smul

section Simple

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type*}

/-- Finitely many constructible pieces on each of which the function is constant. -/
def IsSimpleOn (S : Set (Submodule ℂ (ι → ℂ))) (φ : Submodule ℂ (ι → ℂ) → A) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Set (Submodule ℂ (ι → ℂ))) (v : Fin m → A),
    (∀ k, IsConstructible (subspaceCoord '' P k)) ∧
      (Pairwise fun k k' => Disjoint (P k) (P k')) ∧
      S = ⋃ k, P k ∧ ∀ k, ∀ W ∈ P k, φ W = v k

variable {S : Set (Submodule ℂ (ι → ℂ))} {φ ψ : Submodule ℂ (ι → ℂ) → A}

/-- Simplicity depends only on the values on the set. -/
theorem IsSimpleOn.congr (hφ : IsSimpleOn S φ) (h : ∀ W ∈ S, ψ W = φ W) : IsSimpleOn S ψ := by
  obtain ⟨m, P, v, hP, hd, hS, hv⟩ := hφ
  exact ⟨m, P, v, hP, hd, hS, fun k W hW =>
    (h W (hS ▸ mem_iUnion.2 ⟨k, hW⟩)).trans (hv k W hW)⟩

/-- The set of a simple function is constructible. -/
theorem IsSimpleOn.isConstructible (hφ : IsSimpleOn S φ) :
    IsConstructible (subspaceCoord '' S) := by
  obtain ⟨m, P, v, hP, hd, rfl, hv⟩ := hφ
  rw [image_iUnion]
  simpa using IsConstructible.iUnion_finset Finset.univ fun k _ => hP k

/-- A constant on a constructible set is simple. -/
theorem isSimpleOn_const (hS : IsConstructible (subspaceCoord '' S)) (a : A) :
    IsSimpleOn S fun _ => a :=
  ⟨1, fun _ => S, fun _ => a, fun _ => hS, fun k k' h => (h (Subsingleton.elim k k')).elim,
    (iUnion_const S).symm, fun _ _ _ => rfl⟩

variable [AddCommGroup A]

/-- The sum of a simple function depends only on the values on the set. -/
theorem subspaceSum_congr (hφ : IsSimpleOn S φ) (h : ∀ W ∈ S, ψ W = φ W) :
    subspaceSum S ψ = subspaceSum S φ := by
  obtain ⟨m, P, v, hP, hd, hS, hv⟩ := hφ
  rw [subspaceSum_eq_sum P v hP hd hS hv, subspaceSum_eq_sum P v hP hd hS fun k W hW =>
    (h W (hS ▸ mem_iUnion.2 ⟨k, hW⟩)).trans (hv k W hW)]

/-- Simple functions add, and so do their sums. -/
theorem IsSimpleOn.add (hφ : IsSimpleOn S φ) (hψ : IsSimpleOn S ψ) :
    IsSimpleOn S (fun W => φ W + ψ W) ∧
      subspaceSum S (fun W => φ W + ψ W) = subspaceSum S φ + subspaceSum S ψ := by
  obtain ⟨m, P, v, hP, hd, hS, hv⟩ := hφ
  obtain ⟨n, Q, w, hQ, hd', hS', hw⟩ := hψ
  let R : Fin (m * n) → Set (Submodule ℂ (ι → ℂ)) := fun k =>
    P (finProdFinEquiv.symm k).1 ∩ Q (finProdFinEquiv.symm k).2
  have hR : ∀ k, IsConstructible (subspaceCoord '' R k) := fun k => by
    rw [image_inter subspaceCoord_injective]
    exact (hP _).inter (hQ _)
  have hdR : Pairwise fun k k' => Disjoint (R k) (R k') := fun k k' hne =>
    Set.disjoint_left.2 fun W hW hW' => hne <| finProdFinEquiv.symm.injective <| Prod.ext
      (by_contra fun h => Set.disjoint_left.1 (hd h) hW.1 hW'.1)
      (by_contra fun h => Set.disjoint_left.1 (hd' h) hW.2 hW'.2)
  have hSR : S = ⋃ k, R k := by
    ext W
    simp only [R, mem_iUnion, mem_inter_iff]
    refine ⟨fun h => ?_, fun ⟨k, hk, _⟩ => hS ▸ mem_iUnion.2 ⟨_, hk⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hS ▸ h)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hS' ▸ h)
    exact ⟨finProdFinEquiv (i, j), by simpa using hi, by simpa using hj⟩
  have hvw : ∀ k, ∀ W ∈ R k, φ W + ψ W =
      v (finProdFinEquiv.symm k).1 + w (finProdFinEquiv.symm k).2 := fun k W hW => by
    rw [hv _ W hW.1, hw _ W hW.2]
  refine ⟨⟨_, R, _, hR, hdR, hSR, hvw⟩, ?_⟩
  rw [subspaceSum_eq_sum R _ hR hdR hSR hvw,
    subspaceSum_eq_sum R _ hR hdR hSR fun k W hW => hv _ W hW.1,
    subspaceSum_eq_sum R _ hR hdR hSR fun k W hW => hw _ W hW.2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => smul_add _ _ _

open scoped Classical in
/-- A simple function on a part extends by zero. -/
theorem IsSimpleOn.extend {C : Submodule ℂ (ι → ℂ) → Prop} (hφ : IsSimpleOn {W ∈ S | C W} φ)
    (hS : IsConstructible (subspaceCoord '' S)) :
    IsSimpleOn S (fun W => if C W then φ W else 0) ∧
      subspaceSum S (fun W => if C W then φ W else 0) = subspaceSum {W ∈ S | C W} φ := by
  have hC := hφ.isConstructible
  obtain ⟨m, P, v, hP, hd, hS', hv⟩ := hφ
  let R : Fin (m + 1) → Set (Submodule ℂ (ι → ℂ)) := Fin.cons (S \ {W ∈ S | C W}) P
  have hR : ∀ k, IsConstructible (subspaceCoord '' R k) := by
    refine Fin.cases ?_ fun k => hP k
    show IsConstructible (subspaceCoord '' (S \ {W ∈ S | C W}))
    rw [image_sdiff subspaceCoord_injective]
    exact hS.diff hC
  have hPS : ∀ k, P k ⊆ {W ∈ S | C W} := fun k W hW => by
    rw [hS']
    exact mem_iUnion.2 ⟨k, hW⟩
  have hdR : Pairwise fun k k' => Disjoint (R k) (R k') := by
    intro k k' hne
    induction k using Fin.cases with
    | zero =>
      induction k' using Fin.cases with
      | zero => exact absurd rfl hne
      | succ k' => exact Set.disjoint_left.2 fun W hW hW' => hW.2 (hPS k' hW')
    | succ k =>
      induction k' using Fin.cases with
      | zero => exact Set.disjoint_left.2 fun W hW hW' => hW'.2 (hPS k hW)
      | succ k' => exact hd fun h => hne (congrArg Fin.succ h)
  have hSR : S = ⋃ k, R k := by
    ext W
    rw [mem_iUnion, Fin.exists_fin_succ]
    simp only [R, Fin.cons_zero, Fin.cons_succ]
    constructor
    · intro h
      by_cases hW : C W
      · exact Or.inr (mem_iUnion.1 (hS' ▸ (⟨h, hW⟩ : W ∈ {W ∈ S | C W})))
      · exact Or.inl ⟨h, fun h' => hW h'.2⟩
    · rintro (h | ⟨k, hk⟩)
      exacts [h.1, (hPS k hk).1]
  have hvR : ∀ k, ∀ W ∈ R k, (if C W then φ W else 0) = (Fin.cons 0 v : Fin (m + 1) → A) k := by
    refine Fin.cases (fun W hW => ?_) fun k W hW => ?_
    · rw [Fin.cons_zero, if_neg fun h => hW.2 ⟨hW.1, h⟩]
    · rw [Fin.cons_succ, if_pos (hPS k hW).2, hv k W hW]
  refine ⟨⟨_, R, _, hR, hdR, hSR, hvR⟩, ?_⟩
  rw [subspaceSum_eq_sum R _ hR hdR hSR hvR, Fin.sum_univ_succ, subspaceSum_eq_sum P v hP hd hS' hv]
  simp [R]

open scoped Classical in
/-- Sums over parts of a set. -/
theorem IsSimpleOn.sum_ite {τ : Type*} (s : Finset τ) (C : τ → Submodule ℂ (ι → ℂ) → Prop)
    (φ : τ → Submodule ℂ (ι → ℂ) → A) (h : ∀ t ∈ s, IsSimpleOn {W ∈ S | C t W} (φ t))
    (hS : IsConstructible (subspaceCoord '' S)) :
    subspaceSum S (fun W => ∑ t ∈ s, if C t W then φ t W else 0) =
      ∑ t ∈ s, subspaceSum {W ∈ S | C t W} (φ t) := by
  suffices IsSimpleOn S (fun W => ∑ t ∈ s, if C t W then φ t W else 0) ∧
      subspaceSum S (fun W => ∑ t ∈ s, if C t W then φ t W else 0) =
        ∑ t ∈ s, subspaceSum {W ∈ S | C t W} (φ t) from this.2
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨isSimpleOn_const hS 0, ?_⟩
    simp [subspaceSum_eq_sum (fun _ : Fin 1 => S) (fun _ => (0 : A)) (fun _ => hS)
      (fun k k' h => (h (Subsingleton.elim k k')).elim) (iUnion_const S).symm
      (φ := fun _ => (0 : A)) fun _ _ _ => rfl]
  | insert t s ht ih =>
    obtain ⟨h1, e1⟩ := (h t (Finset.mem_insert_self t s)).extend hS
    obtain ⟨h2, e2⟩ := ih fun t' ht' => h t' (Finset.mem_insert_of_mem ht')
    simp only [Finset.sum_insert ht]
    obtain ⟨h3, e3⟩ := h1.add h2
    exact ⟨h3, e3.trans (by rw [e1, e2])⟩

/-- An additive map commutes with the sums of simple functions. -/
theorem subspaceSum_map {B : Type*} [AddCommGroup B] (L : A →+ B) (h : IsSimpleOn S φ) :
    IsSimpleOn S (fun W => L (φ W)) ∧
      subspaceSum S (fun W => L (φ W)) = L (subspaceSum S φ) := by
  obtain ⟨m, P, v, hP, hd, hS, hv⟩ := h
  have hv' : ∀ k, ∀ W ∈ P k, L (φ W) = L (v k) := fun k W hW => congrArg L (hv k W hW)
  refine ⟨⟨m, P, _, hP, hd, hS, hv'⟩, ?_⟩
  rw [subspaceSum_eq_sum P _ hP hd hS hv', subspaceSum_eq_sum P v hP hd hS hv, map_sum]
  exact Finset.sum_congr rfl fun k _ => (map_zsmul L _ _).symm

/-- An injective map that keeps constructibility and Euler characteristics keeps sums. -/
theorem IsSimpleOn.transfer {κ : Type} [Fintype κ] [DecidableEq κ]
    {ψ : Submodule ℂ (κ → ℂ) → A} (F : Submodule ℂ (ι → ℂ) → Submodule ℂ (κ → ℂ))
    (hF : Function.Injective F)
    (hFc : ∀ T, IsConstructible (subspaceCoord '' T) → IsConstructible (subspaceCoord '' (F '' T)))
    (hFchi : ∀ T, IsConstructible (subspaceCoord '' T) → subspaceChi (F '' T) = subspaceChi T)
    (hφ : IsSimpleOn S φ) (h : ∀ W ∈ S, ψ (F W) = φ W) :
    IsSimpleOn (F '' S) ψ ∧ subspaceSum (F '' S) ψ = subspaceSum S φ := by
  obtain ⟨m, P, v, hP, hd, hS, hv⟩ := hφ
  have hd' : Pairwise fun k k' => Disjoint (F '' P k) (F '' P k') := fun k k' hne =>
    (disjoint_image_iff hF).2 (hd hne)
  have hS' : F '' S = ⋃ k, F '' P k := by rw [hS, image_iUnion]
  have hv' : ∀ k, ∀ U ∈ F '' P k, ψ U = v k := by
    rintro k _ ⟨W, hW, rfl⟩
    exact (h W (hS ▸ mem_iUnion.2 ⟨k, hW⟩)).trans (hv k W hW)
  refine ⟨⟨m, _, v, fun k => hFc _ (hP k), hd', hS', hv'⟩, ?_⟩
  rw [subspaceSum_eq_sum _ v (fun k => hFc _ (hP k)) hd' hS' hv',
    subspaceSum_eq_sum P v hP hd hS hv]
  exact Finset.sum_congr rfl fun k _ => by rw [hFchi _ (hP k)]

/-- The subspaces whose projectors have given entries at given places form an algebraic set. -/
theorem isConstructible_setOf_entries {τ : Type*} [Fintype τ] (i k : τ → ι) (c : τ → ℂ) :
    IsConstructible (subspaceCoord ''
      {U : Submodule ℂ (ι → ℂ) | ∀ p, toMatrix (subspaceCoord U) (i p) (k p) = c p}) := by
  refine IsAlgebraic.isConstructible ?_
  convert isAlgebraic_range_subspaceCoord.inter (isAlgebraic_setOf_forall_eval_eq_zero
    fun p : τ => genericMatrix ι ι (i p) (k p) - MvPolynomial.C (c p)) using 1
  ext x
  have he : ∀ a b, MvPolynomial.eval (fun t => (x t : ℂ)) (genericMatrix ι ι a b) =
      toMatrix x a b :=
    fun a b => by rw [← map_genericMatrix x]; rfl
  simp only [mem_image, mem_inter_iff, mem_ofPred_eq, map_sub, MvPolynomial.eval_C, sub_eq_zero,
    he, mem_range]
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨⟨U, rfl⟩, hU⟩
  · rintro ⟨⟨U, rfl⟩, hU⟩
    exact ⟨U, hU, rfl⟩

end Simple

section Cells

variable {β : Type} [DecidableEq β] (K : Finset (β × ℤ))

/-- A subspace holds the parts of each content of its vectors exactly when it is fixed by the
scalings by contents. -/
theorem map_coordScale_eq_iff_graded (U : Submodule ℂ (K → ℂ)) :
    (∀ t : ℂ, t ≠ 0 → U.map (coordScale (fun q : K => q.1.2) t) = U) ↔
      ∀ c, U ≤ U.comap (contentProj K c) := by
  classical
  constructor
  · intro h c v hv
    have hP := (map_coordScale_eq_self_iff _ U).1 h
    rw [Submodule.mem_comap, ← toMatrix_subspaceCoord_mulVec_eq_self_iff U]
    funext p
    conv_rhs => rw [contentProj_apply, ← (toMatrix_subspaceCoord_mulVec_eq_self_iff U v).2 hv]
    simp only [Matrix.mulVec, dotProduct, contentProj_apply]
    split_ifs with hp
    · refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hq
      · rfl
      · rw [hP p q (hp ▸ Ne.symm hq), zero_mul, zero_mul]
    · refine Finset.sum_eq_zero fun q _ => ?_
      split_ifs with hq
      · rw [hP p q (hq.symm ▸ hp), zero_mul]
      · exact mul_zero _
  · intro h t ht
    have hle : U.map (coordScale (fun q : K => q.1.2) t) ≤ U := by
      rintro _ ⟨v, hv, rfl⟩
      have e : coordScale (fun q : K => q.1.2) t v =
          ∑ c ∈ Finset.univ.image (fun q : K => q.1.2), t ^ c • contentProj K c v := by
        funext q
        rw [coordScale_apply, Finset.sum_apply, Finset.sum_eq_single q.1.2]
        · simp [contentProj_apply]
        · intro c _ hc
          simp [contentProj_apply, Ne.symm hc]
        · simp
      rw [e]
      exact U.sum_mem fun c _ => U.smul_mem _ (h c hv)
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    refine (Submodule.equivMapOfInjective _ (fun v w e => funext fun q => ?_) U).finrank_eq.symm
    have e' := congrFun e q
    rw [coordScale_apply, coordScale_apply] at e'
    exact mul_left_cancel₀ (zpow_ne_zero _ ht) e'

/-- Conditions on the types, on the graded subspaces killed by the covector, are constructible. -/
theorem isConstructible_gradedTypes (P : ℕ → MvPolynomial ℕ ℤ → MvPolynomial ℕ ℤ → Prop) :
    IsConstructible (subspaceCoord '' {U ∈ gradedCuts K | ∃ h : U ≤ U.comap (shiftOp K),
      P (finrank ℂ U) (blockProd (fun k => complete ℤ k) ((shiftOp K).restrict h))
        (blockProd (fun k => complete ℤ k) (U.mapQ U (shiftOp K) h))}) := by
  have h := (isConstructible_setOf_entries (τ := {p : K × K // p.1.1.2 ≠ p.2.1.2})
    (fun p => p.1.1) (fun p => p.1.2) fun _ => 0).inter
    (isConstructible_setOf_types (shiftOp K) (markDual K) P)
  rw [← image_inter subspaceCoord_injective] at h
  convert h using 2
  ext U
  simp only [mem_inter_iff, mem_ofPred_eq, gradedCuts]
  rw [← map_coordScale_eq_iff_graded, map_coordScale_eq_self_iff]
  exact ⟨fun ⟨⟨_, hk, hP⟩, hs, hp⟩ => ⟨fun p => hP p.1.1 p.1.2 p.2, hk, hs, hp⟩,
    fun ⟨hP, hk, hs, hp⟩ => ⟨⟨hs, hk, fun a b hab => hP ⟨(a, b), hab⟩⟩, hs, hp⟩⟩

open scoped Classical in
/-- A function of the types is simple on the graded cuts. -/
theorem isSimpleOn_types {A : Type*} [Zero A]
    (F : ℕ → MvPolynomial ℕ ℤ → MvPolynomial ℕ ℤ → A) :
    IsSimpleOn (gradedCuts K) fun U => if h : U ≤ U.comap (shiftOp K) then
      F (finrank ℂ U) (blockProd (fun k => complete ℤ k) ((shiftOp K).restrict h))
        (blockProd (fun k => complete ℤ k) (U.mapQ U (shiftOp K) h)) else 0 := by
  set T := Finset.range (Fintype.card K + 1) ×ˢ
    (typeSet (Fintype.card K) ×ˢ typeSet (Fintype.card K))
  refine ⟨T.card, fun k => {U ∈ gradedCuts K | ∃ h : U ≤ U.comap (shiftOp K),
      (finrank ℂ U, blockProd (fun k => complete ℤ k) ((shiftOp K).restrict h),
        blockProd (fun k => complete ℤ k) (U.mapQ U (shiftOp K) h)) = (T.equivFin.symm k).1},
    fun k => F (T.equivFin.symm k).1.1 (T.equivFin.symm k).1.2.1 (T.equivFin.symm k).1.2.2,
    fun k => isConstructible_gradedTypes K fun d x y => (d, x, y) = (T.equivFin.symm k).1,
    fun k k' hk => Set.disjoint_left.2 ?_, Set.ext fun U => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rintro U ⟨-, _, h⟩ ⟨-, _, h'⟩
    exact hk (T.equivFin.symm.injective (Subtype.ext (h.symm.trans h')))
  · have hmem : (finrank ℂ U, blockProd (fun k => complete ℤ k) ((shiftOp K).restrict h.1),
        blockProd (fun k => complete ℤ k) (U.mapQ U (shiftOp K) h.1)) ∈ T := by
      simp only [T, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (U.finrank_le.trans_eq (Module.finrank_fintype_fun_eq_card ℂ)),
        types_mem_typeSet h.1⟩
    exact mem_iUnion.2 ⟨T.equivFin ⟨_, hmem⟩, h, h.1, by simp⟩
  · obtain ⟨_, hU, -⟩ := mem_iUnion.1 h
    exact hU
  · rintro k U ⟨-, hs, h⟩
    simp only [← h]
    rw [dif_pos hs]

/-- The symmetric function is the sum over the graded cuts. -/
theorem omega_shiftOp :
    omega (shiftOp K) (markDual K) = subspaceSum (gradedCuts K) (omegaTerm (shiftOp K)) := by
  rw [omega_eq_subspaceSum_self]
  refine finsum_congr fun v => ?_
  congr 1
  set T := {U | U ≤ U.comap (shiftOp K) ∧ U ≤ LinearMap.ker (markDual K)} ∩
    omegaTerm (shiftOp K) ⁻¹' {v} with hT
  have hTc : IsConstructible (subspaceCoord '' T) := by
    convert isConstructible_setOf_types (shiftOp K) (markDual K)
      (fun d x y => (-1) ^ d * elementaryHom x * y = v) using 2
    ext U
    simp only [T, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨⟨hs, hk⟩, hv⟩ => ⟨hk, hs, ?_⟩, fun ⟨hk, hs, hv⟩ => ⟨⟨hs, hk⟩, ?_⟩⟩
    · rwa [omegaTerm, dif_pos hs, blockProd_elementary] at hv
    · rwa [omegaTerm, dif_pos hs, blockProd_elementary]
  rw [subspaceChi_eq_fixed (fun q : K => q.1.2) hTc fun t ht U hU => ?_]
  · congr 1
    ext U
    simp only [T, gradedCuts, mem_inter_iff, mem_ofPred_eq]
    rw [← map_coordScale_eq_iff_graded]
    exact ⟨fun ⟨⟨⟨hs, hk⟩, hv⟩, hf⟩ => ⟨⟨hs, hk, hf⟩, hv⟩,
      fun ⟨⟨hs, hk, hf⟩, hv⟩ => ⟨⟨⟨hs, hk⟩, hv⟩, hf⟩⟩
  change U.map (coordScale _ t) ∈ T
  let D : (K → ℂ) ≃ₗ[ℂ] K → ℂ :=
    LinearEquiv.piCongrRight fun q => LinearEquiv.smulOfNeZero ℂ ℂ (t ^ q.1.2) (zpow_ne_zero _ ht)
  have hD : D.toLinearMap = coordScale (fun q : K => q.1.2) t := rfl
  have hconj : D.toLinearMap ∘ₗ shiftOp K ∘ₗ D.symm.toLinearMap = t⁻¹ • shiftOp K := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨u, rfl⟩ := D.surjective x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.smul_apply]
    funext q
    show t ^ q.1.2 * _ = t⁻¹ * _
    rw [shiftOp_apply, shiftOp_apply]
    split_ifs with h
    · show _ = t⁻¹ * (t ^ (q.1.2 + 1) * _)
      rw [zpow_add_one₀ ht]
      field_simp
    · simp
  obtain ⟨⟨hs, hk⟩, hv⟩ := hU
  have hs' := (map_le_comap_conj_iff D (shiftOp K) U).2 hs
  rw [hconj, hD] at hs'
  refine ⟨⟨fun x hx => ?_, ?_⟩, ?_⟩
  · exact Submodule.mem_comap.2 <| (Submodule.smul_mem_iff _ (inv_ne_zero ht)).1
      (show t⁻¹ • shiftOp K x ∈ U.map (coordScale (fun q : K => q.1.2) t) from
      (hs' hx :))
  · rintro _ ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker, markDual_apply]
    have h0 := LinearMap.mem_ker.1 (hk hu)
    rw [markDual_apply] at h0
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h0
    split_ifs with hq
    · simp [coordScale_apply, hq]
    · rfl
  · rw [mem_preimage, mem_singleton_iff, ← omegaTerm_smul _ _ (inv_ne_zero ht), ← hD, ← hconj,
      omegaTerm_map]
    exact hv

variable {K} {K' : Finset (β × ℤ)} (hK : K' ⊆ K) {A : Type*} [AddCommGroup A]

omit [DecidableEq β] in
/-- The inclusion of the cells of a smaller set. -/
theorem injective_inclusion_cells : Function.Injective fun q : K' => (⟨q.1, hK q.2⟩ : K) :=
  fun _ _ h => Subtype.ext (congrArg (fun q : K => q.1) h)

/-- Sums follow the preimages under the restriction of cells. -/
theorem subspaceSum_comap_restrictCells {S : Set (Submodule ℂ (K' → ℂ))}
    {ψ : Submodule ℂ (K → ℂ) → A} {φ : Submodule ℂ (K' → ℂ) → A} (hφ : IsSimpleOn S φ)
    (h : ∀ W ∈ S, ψ (W.comap (restrictCells hK)) = φ W) :
    IsSimpleOn ((fun W => W.comap (restrictCells hK)) '' S) ψ ∧
      subspaceSum ((fun W => W.comap (restrictCells hK)) '' S) ψ = subspaceSum S φ :=
  hφ.transfer _ (Submodule.comap_injective_of_surjective
      (LinearMap.funLeft_surjective_of_injective ℂ ℂ _ (injective_inclusion_cells hK)))
    (fun _ hT => isConstructible_image_comap_funLeft (injective_inclusion_cells hK) hT)
    (fun _ hT => subspaceChi_image_comap_funLeft (injective_inclusion_cells hK) hT) h

/-- Sums follow the extensions by zero. -/
theorem subspaceSum_map_extendCells {S : Set (Submodule ℂ (K' → ℂ))}
    {ψ : Submodule ℂ (K → ℂ) → A} {φ : Submodule ℂ (K' → ℂ) → A} (hK : K' ⊆ K)
    (hφ : IsSimpleOn S φ) (h : ∀ W ∈ S, ψ (W.map (extendCells (K := K))) = φ W) :
    IsSimpleOn ((fun W => W.map (extendCells (K := K))) '' S) ψ ∧
      subspaceSum ((fun W => W.map (extendCells (K := K))) '' S) ψ = subspaceSum S φ := by
  classical
  set R := selectMatrix fun q : K' => (⟨q.1, hK q.2⟩ : K)
  have hR : R * Rᵀ = 1 := selectMatrix_mul_transpose (injective_inclusion_cells hK)
  have hE : ∀ v, extendCells (K := K) v = Rᵀ *ᵥ v := fun v => funext fun q => by
    rw [extendCells, LinearMap.pi_apply, Matrix.mulVec, dotProduct]
    by_cases hq : q.1 ∈ K'
    · rw [dif_pos hq, Finset.sum_eq_single ⟨q.1, hq⟩]
      · simp [R, selectMatrix]
      · intro p _ hp
        have : (⟨p.1, hK p.2⟩ : K) ≠ q := fun e => hp (Subtype.ext (congrArg Subtype.val e :))
        simp [R, selectMatrix, this]
      · simp
    · rw [dif_neg hq, Finset.sum_eq_zero fun p _ => ?_, LinearMap.zero_apply]
      have : (⟨p.1, hK p.2⟩ : K) ≠ q := fun e => hq (e ▸ p.2)
      simp [R, selectMatrix, this]
  have hcoord : ∀ W : Submodule ℂ (K' → ℂ), subspaceCoord (W.map (extendCells (K := K))) =
      matrixCoord (Rᵀ * toMatrix (subspaceCoord W) * R) := fun W => by
    refine subspaceCoord_eq_matrixCoord _ ?_ ?_ fun v => ?_
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R, hR, Matrix.one_mul, ← Matrix.mul_assoc (toMatrix _),
        toMatrix_subspaceCoord_mul_self]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        conjTranspose_toMatrix_subspaceCoord, ← conjTranspose_selectMatrix,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      constructor
      · intro hv
        rw [← hv, ← hE]
        exact Submodule.mem_map_of_mem (toMatrix_subspaceCoord_mulVec_mem W _)
      · rintro ⟨w, hw, rfl⟩
        rw [hE, Matrix.mulVec_mulVec w R, hR, Matrix.one_mulVec,
          (toMatrix_subspaceCoord_mulVec_eq_self_iff W w).2 hw]
  have hback : ∀ W, matrixCoord (R * toMatrix (subspaceCoord (W.map (extendCells (K := K)))) *
      Rᵀ) = subspaceCoord W := fun W => by
    rw [hcoord, toMatrix_matrixCoord, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.one_mul,
      Matrix.mul_assoc, hR, Matrix.mul_one]
    exact matrixCoord_toMatrix _
  have hg : IsRegularOn (fun x : K × K × Bool → ℝ =>
      matrixCoord (R * toMatrix x * Rᵀ)) univ :=
    isRegularOn_matrixCoord fun i k => by
      simp only [Matrix.mul_apply]
      exact IsRationalOn.sum _ fun a _ => (IsRationalOn.sum _ fun b _ =>
        (IsRationalOn.const _ _).mul (isRationalOn_toMatrix id _ b a)).mul (IsRationalOn.const _ _)
  have hf : IsRegularOn (fun x : K' × K' × Bool → ℝ => matrixCoord (Rᵀ * toMatrix x * R)) univ :=
    isRegularOn_matrixCoord fun i k => by
      simp only [Matrix.mul_apply]
      exact IsRationalOn.sum _ fun a _ => (IsRationalOn.sum _ fun b _ =>
        (IsRationalOn.const _ _).mul (isRationalOn_toMatrix id _ b a)).mul (IsRationalOn.const _ _)
  have hinj : Function.Injective
      fun W : Submodule ℂ (K' → ℂ) => W.map (extendCells (K := K) (K' := K')) :=
    fun W W' e => subspaceCoord_injective (by
      rw [← hback W, ← hback W']
      exact congrArg (fun U => matrixCoord (R * toMatrix (subspaceCoord U) * Rᵀ)) e)
  have hcons : ∀ T, IsConstructible (subspaceCoord '' T) → IsConstructible (subspaceCoord ''
      ((fun W : Submodule ℂ (K' → ℂ) => W.map (extendCells (K := K) (K' := K'))) '' T)) :=
      fun T hT => by
    let A : Matrix K' K (MvPolynomial (K × K × Bool) ℂ) := R.map MvPolynomial.C
    convert (hg.isConstructible_preimage isConstructible_univ hT).inter
      (isAlgebraic_setOf_map_eq (genericMatrix K K)
        (Aᵀ * (A * genericMatrix K K * Aᵀ) * A)).isConstructible using 1
    ext x
    have hC : A.map (MvPolynomial.eval fun i => (x i : ℂ)) = R :=
      Matrix.ext fun i k => by simp [A]
    have hCt : Aᵀ.map (MvPolynomial.eval fun i => (x i : ℂ)) = Rᵀ :=
      Matrix.ext fun i k => by simp [A]
    simp only [image_image, mem_image, mem_inter_iff, mem_univ, true_and, mem_preimage,
      mem_ofPred_eq, map_genericMatrix, Matrix.map_mul, hC, hCt]
    constructor
    · rintro ⟨W, hW, rfl⟩
      refine ⟨⟨W, hW, (hback W).symm⟩, ?_⟩
      have e := congrArg toMatrix (hback W)
      rw [toMatrix_matrixCoord] at e
      rw [e, hcoord, toMatrix_matrixCoord]
    · rintro ⟨⟨W, hW, hx⟩, he⟩
      refine ⟨W, hW, ?_⟩
      rw [hcoord, hx, toMatrix_matrixCoord, ← he, matrixCoord_toMatrix]
  refine hφ.transfer _ hinj hcons (fun T hT => ?_) h
  refine (chi_subspaceCoord_eq_of_bijOn (fun W => subspaceCoord (W.map (extendCells (K := K)))) hT
    (hcons T hT) ⟨fun W hW => ⟨_, ⟨W, hW, rfl⟩, rfl⟩, ?_, ?_⟩
    ⟨_, hf.mono (subset_univ _), fun W _ => (hcoord W).symm⟩
    ⟨_, hg.mono (subset_univ _), fun W _ => hback W⟩).symm
  · exact fun W _ W' _ e => hinj (subspaceCoord_injective e)
  · rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨W, hW, rfl⟩

end Cells

end SkeinStructure.PlaneCurve

end
