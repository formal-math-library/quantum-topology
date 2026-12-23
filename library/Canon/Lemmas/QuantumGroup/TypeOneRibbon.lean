/-
The ribbon element of a quantum group on modules of type one.
-/
import Canon.Lemmas.QuantumGroup.TypeOneGeneration
import Canon.Lemmas.QuantumGroup.LOperatorExtreme
import Canon.Lemmas.QuantumGroup.LOperatorTensor
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.QuantumDModule.DrinfeldOperator

/-!
# The ribbon element on modules of type one

Let `μ` be an element of the lattice with `⟨α_i, μ⟩ = 2 d_i`, such as `2ρ`. On a module of type
one the operator `ν = K_μ⁻¹ u`, with `u` the Drinfeld element of the L-operator, is central and
multiplies a highest weight vector of weight `x` by `(χ x x · χ x μ)⁻¹`. As these scalars separate
comparable dominant weights, `ν` is a Casimir operator: the highest weight vectors generate every
module of type one, over any field, so `ν` is invertible, and it is compatible with duals as soon
as its scalar is the same at the two extreme weights of a cyclic module.

## Main definitions

* `Uq.ribbonVal`: the scalar.
* `Uq.ribbonOp`: the operator.

## Main results

* `Uq.ribbonOp_apply_of_highest`, `Uq.ribbonOp_natural`.
* `Uq.wordSpan_highest_eq_top`: complete reducibility in the form of generation.
* `Uq.isUnit_ribbonOp`, `Uq.ribbonOp_dual`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ]
  {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {χ : Λ → Λ → kˣ}

/-- The scalar of the ribbon element at a highest weight `x`. -/
def ribbonVal (χ : Λ → Λ → kˣ) (μ x : Λ) : kˣ :=
  (χ x x * χ x μ)⁻¹

section form

variable (hχ : IsTorusForm q R χ)
include hχ

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] in
/-- The form at a sum of simple roots in the first variable. -/
theorem chi_sum_root (w : List I) (y : Λ) :
    χ (w.map R.root).sum y = q ^ (w.map fun i => R.pairing i y).sum := by
  induction w with
  | nil => simpa [hχ.symm 0 y] using hχ.zero_right y
  | cons i w ih =>
    simp only [List.map_cons, List.sum_cons, hχ.add_left, hχ.root_left, ih, zpow_add]

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {μ : Λ}
  (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ))
include hq hμ

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] in
/-- The scalars separate comparable dominant weights. -/
theorem ribbonVal_add_sum_root_ne {x : Λ} {w : List I} (hw : w ≠ [])
    (hx : ∀ i, 0 ≤ R.pairing i x) (hz : ∀ i, 0 ≤ R.pairing i (x + (w.map R.root).sum)) :
    ribbonVal χ μ (x + (w.map R.root).sum) ≠ ribbonVal χ μ x := by
  set β := (w.map R.root).sum
  intro h
  have e : χ (x + β) (x + β) * χ (x + β) μ = χ x x * χ x μ * χ β ((x + β) + x + μ) := by
    simp only [hχ.add_left, hχ.add_right, hχ.symm x β]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h' : χ x x * χ x μ * χ β ((x + β) + x + μ) = χ x x * χ x μ * 1 := by
    rw [← e, mul_one]
    exact inv_injective h
  have h1 := mul_left_cancel h'
  rw [chi_sum_root hχ, ← zpow_zero q] at h1
  have h2 := Words.zpow_injective_of_not_root hq h1
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hw
  have hpos : ∀ j, 0 < R.pairing j ((x + β) + x + μ) := fun j => by
    rw [map_add, map_add _ (x + β), hμ]
    have : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
    linarith [hx j, hz j]
  have h3 : 0 < (w.map fun j => R.pairing j ((x + β) + x + μ)).sum := by
    refine List.sum_pos _ (fun a ha => ?_) (by simpa using hw)
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    exact hpos j
  exact absurd h2 h3.ne'

end form

section operator

variable {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W]
  [Module k W] [FiniteDimensional k W] {π : Uq k q R →ₐ[k] Module.End k V}
  {σ : Uq k q R →ₐ[k] Module.End k W} (hC : C.IsFiniteType)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hχ : IsTorusForm q R χ) (μ : Λ)

/-- The operator `ν = K_μ⁻¹ u` of a module of type one. -/
noncomputable def ribbonOp (hπ : IsTypeOne χ π) : Module.End k V :=
  Hopf.twistOp (K k q R μ) π (lPlusOp hχ hπ)

variable (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ)) (hπ : IsTypeOne χ π)
include hC hq

/-- `ν` on a highest weight vector. -/
theorem ribbonOp_apply_of_highest {x : Λ} {v : V} (hv : v ∈ torusWeightSpace χ π x)
    (hE : ∀ i, π (E k q R i) v = 0) :
    ribbonOp hχ μ hπ v = (ribbonVal χ μ x : k) • v := by
  rw [ribbonOp, Hopf.twistOp, Module.End.mul_apply, Hopf.drinfeldOp_apply,
    rTensor_applyₗ_lPlusOp hC hq hχ hπ hv hE]
  simp only [TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, hopfAntipode_K, K_apply_of_mem hv, map_smul, smul_smul,
    ← Units.val_mul]
  rw [ribbonVal, hχ.neg_left, hχ.neg_left, hχ.symm μ x, ← mul_inv]

include hμ in
/-- `ν` is central. -/
theorem isRepHom_ribbonOp : Hopf.IsRepHom π π (ribbonOp hχ μ hπ) :=
  Hopf.isRepHom_twistOp (isGroupLikeElem_K μ)
    (fun x => by rw [hopfAntipode_K]; exact antipode_antipode_eq_conj μ hμ x)
    fun x => lPlusOp_mul_comul hC hq hχ hπ x

/-- `ν` is natural. -/
theorem ribbonOp_natural (hσ : IsTypeOne χ σ) {f : V →ₗ[k] W} (hf : Hopf.IsRepHom π σ f) :
    f ∘ₗ ribbonOp hχ μ hπ = ribbonOp hχ μ hσ ∘ₗ f :=
  Hopf.twistOp_natural hf (lPlusOp_natural hC hq hχ hπ hσ hf)

include hμ in
/-- `Δ(ν) R₂₁ R = ν ⊗ ν`. -/
theorem ribbonOp_tensor (hσ : IsTypeOne χ σ) (hπσ : IsTypeOne χ (Hopf.tensorRep π σ)) :
    ribbonOp hχ μ hπσ *
        ((TensorProduct.comm k W V).conj (Hopf.actOn k W (Uq k q R) π (lPlusOp hχ hσ)) *
          Hopf.actOn k V (Uq k q R) σ (lPlusOp hχ hπ)) =
      TensorProduct.map (ribbonOp hχ μ hπ) (ribbonOp hχ μ hσ) := by
  rw [ribbonOp, lPlusOp_tensor hC hq hχ hπ hσ]
  refine Hopf.twistOp_tensor (isGroupLikeElem_K μ)
    (fun x => by rw [hopfAntipode_K]; exact antipode_antipode_eq_conj μ hμ x)
    (isUnit_lPlusOp hC hq hχ hπ) (isUnit_lPlusOp hC hq hχ hσ)
    (fun x => lPlusOp_mul_comul hC hq hχ hπ x) (fun x => lPlusOp_mul_comul hC hq hχ hσ x)
    (fun f hf => ?_) (fun f hf => ?_) (comul_lPlusOp hC hq hχ hπ) (comul_lPlusOp hC hq hχ hσ)
  · have h := lPlusOp_natural hC hq hχ hπ hπ hf
    rwa [Hopf.llcomp_rTensor_eq_mul, Hopf.lcomp_rTensor_eq_mul] at h
  · have h := lPlusOp_natural hC hq hχ hσ hσ hf
    rwa [Hopf.llcomp_rTensor_eq_mul, Hopf.lcomp_rTensor_eq_mul] at h

end operator

section casimir

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] in
/-- The transpose of an endomorphism of a module is one of the dual module. -/
private theorem isRepHom_dualMap {V : Type*} [AddCommGroup V] [Module k V]
    {π : Uq k q R →ₐ[k] Module.End k V} {f : Module.End k V} (hf : Hopf.IsRepHom π π f) :
    Hopf.IsRepHom (Hopf.dualRep π) (Hopf.dualRep π) f.dualMap := fun a =>
  LinearMap.ext fun φ => LinearMap.ext fun v => by
    simp [hf.apply]

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] in
/-- The sum of the negatives of a list of simple roots. -/
private theorem sum_map_neg_root (w : List I) :
    (w.map fun i => -R.root i).sum = -(w.map R.root).sum := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {π : Uq k q R →ₐ[k] Module.End k V} (hC : C.IsFiniteType)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hχ : IsTorusForm q R χ) {μ : Λ}
  (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ)) (hπ : IsTypeOne χ π)

variable (χ π) in
/-- The set of highest weight vectors. -/
def highestVectors : Set V :=
  {v | ∃ x, v ∈ torusWeightSpace χ π x ∧ ∀ i, π (E k q R i) v = 0}

include hχ hπ hC hq hμ

/-- `ν` is the scalar of `z` on the translates of a highest weight vector of weight `z`. -/
theorem ribbonOp_map_apply_of_highest {z : Λ} {v : V} (hv : v ∈ torusWeightSpace χ π z)
    (hE : ∀ i, π (E k q R i) v = 0) (a : Uq k q R) :
    ribbonOp hχ μ hπ (π a v) = (ribbonVal χ μ z : k) • π a v := by
  rw [(isRepHom_ribbonOp hC hq hχ μ hμ hπ).apply, ribbonOp_apply_of_highest hC hq hχ μ hπ hv hE,
    map_smul]

/-- The translates of the highest weight vectors that have weight `x + β`, for a dominant `x` and
`β` a non-empty sum of simple roots, avoid the eigenvalue of `x`. -/
theorem torusProj_wordSpan_highest {x : Λ} (hx : ∀ i, 0 ≤ R.pairing i x) {s : Set V}
    (hs : s ⊆ highestVectors χ π) {l : List I} (hl : l ≠ []) {u : V}
    (hu : u ∈ wordSpan π (F k q R) s) :
    torusProj hχ hπ (x + (l.map R.root).sum) u ∈
      ⨆ (c : k) (_ : c ≠ (ribbonVal χ μ x : k)),
        Module.End.eigenspace (ribbonOp hχ μ hπ) c := by
  refine (Submodule.span_le (p := (⨆ (c : k) (_ : c ≠ (ribbonVal χ μ x : k)),
    Module.End.eigenspace (ribbonOp hχ μ hπ) c).comap
      (torusProj hχ hπ (x + (l.map R.root).sum)))).mpr ?_ hu
  rintro _ ⟨w, v, hvs, rfl⟩
  obtain ⟨z, hz, hE⟩ := hs hvs
  have hw := prod_map_mem_torusWeightSpace (γ := fun i => -R.root i)
    (fun i y v hv => by simpa [← sub_eq_add_neg] using F_mem_torusWeightSpace hχ i hv) w hz
  rw [SetLike.mem_coe, Submodule.mem_comap, torusProj_apply_of_mem hχ hπ _ hw]
  split_ifs with hzx
  · by_cases hv0 : v = 0
    · rw [hv0, map_zero]
      exact zero_mem _
    have hzd := pairing_nonneg_of_highest hχ hC hq hz hv0 hE
    have hzeq : z = x + ((l ++ w).map R.root).sum := by
      rw [sum_map_neg_root, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hzx
      rw [hzx, List.map_append, List.sum_append, add_assoc]
    refine Submodule.mem_iSup_of_mem (ribbonVal χ μ z : k) (Submodule.mem_iSup_of_mem ?_ ?_)
    · intro h
      refine ribbonVal_add_sum_root_ne hχ hq hμ (w := l ++ w) (by simp [hl]) hx ?_
        (hzeq ▸ Units.ext h)
      exact hzeq ▸ hzd
    · exact Module.End.mem_eigenspace_iff.mpr (ribbonOp_map_apply_of_highest hC hq hχ hμ hπ hz hE _)
  · exact zero_mem _

/-- **The highest weight vectors generate.** Modules of type one are completely reducible. -/
theorem wordSpan_highest_eq_top : wordSpan π (F k q R) (highestVectors χ π) = ⊤ := by
  set S := wordSpan π (F k q R) (highestVectors χ π) with hSdef
  have hst : ∀ u, ∀ v ∈ S, π u v ∈ S := mapsTo_wordSpan_F fun v hv => hv
  set ν := ribbonOp hχ μ hπ
  by_contra hS
  -- the quotient by `S` and a highest weight vector in it
  let σ : Uq k q R →ₐ[k] Module.End k (V ⧸ S) :=
    AlgHom.ofLinearMap
      { toFun := fun u => S.mapQ S (π u) fun v hv => hst u v hv
        map_add' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp)
        map_smul' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp) }
      (Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp))
      (fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp))
  have hmk : Hopf.IsRepHom π σ S.mkQ := fun a => LinearMap.ext fun v => rfl
  have hσ : IsTypeOne χ σ := by
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨v, rfl⟩ := S.mkQ_surjective y
    have hv : v ∈ ⨆ x, torusWeightSpace χ π x := hπ ▸ trivial
    induction hv using Submodule.iSup_induction' with
    | mem x v hv => exact Submodule.mem_iSup_of_mem x (map_mem_torusWeightSpace hmk hv)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem (ha trivial) (hb trivial)
  have : Nontrivial (V ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hS
  obtain ⟨x, y, -, hy, hy0, hyE⟩ := exists_highest hχ hσ hC hq (p := ⊤)
    (fun _ _ _ => Submodule.mem_top) top_ne_bot
  have hx := pairing_nonneg_of_highest hχ hC hq hy hy0 hyE
  -- a lift of weight `x`
  obtain ⟨v₀, rfl⟩ := S.mkQ_surjective y
  set v := torusProj hχ hπ x v₀ with hvdef
  have hproj : ∀ a b, torusProj hχ hπ a b ∈ torusWeightSpace χ π a := fun a b => by
    have hb : b ∈ ⨆ x, torusWeightSpace χ π x := hπ ▸ trivial
    induction hb using Submodule.iSup_induction' with
    | mem z b hb =>
      rw [torusProj_apply_of_mem hχ hπ a hb]
      split_ifs with h
      · exact h ▸ hb
      · exact zero_mem _
    | zero => simp
    | add c d _ _ hc hd =>
      rw [map_add]
      exact add_mem hc hd
  have hcomm : S.mkQ ∘ₗ torusProj hχ hπ x = torusProj hχ hσ x ∘ₗ S.mkQ :=
    (hπ.isInternal hχ).linearMap_ext fun z b hb => by
      simp only [LinearMap.comp_apply, torusProj_apply_of_mem hχ hπ x hb,
        torusProj_apply_of_mem hχ hσ x (map_mem_torusWeightSpace hmk hb)]
      split_ifs
      · rfl
      · rw [map_zero]
  have hv : S.mkQ v = S.mkQ v₀ := by
    have h := LinearMap.congr_fun hcomm v₀
    simp only [LinearMap.comp_apply, torusProj_apply_of_mem hχ hσ x hy, if_pos] at h
    exact h
  set c : k := (ribbonVal χ μ x : k)
  have hu : ν v - c • v ∈ S := by
    rw [← Submodule.ker_mkQ S, LinearMap.mem_ker, map_sub, map_smul]
    have h := LinearMap.congr_fun (ribbonOp_natural hC hq hχ μ hπ hσ hmk) v
    simp only [LinearMap.comp_apply] at h
    rw [h, hv, ribbonOp_apply_of_highest hC hq hχ μ hσ hy hyE, sub_self]
  -- remove from the lift what lies in other eigenspaces
  have key : ∀ u ∈ S, ∃ t ∈ S, t ∈ torusWeightSpace χ π x ∧
      ∀ i, π (E k q R i) (ν t - c • t - torusProj hχ hπ x u) = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, v', hv', rfl⟩ := hu
      obtain ⟨z, hz, hE⟩ := hv'
      have hw := prod_map_mem_torusWeightSpace (γ := fun i => -R.root i)
        (fun i y v hv => by simpa [← sub_eq_add_neg] using F_mem_torusWeightSpace hχ i hv) w hz
      rw [torusProj_apply_of_mem hχ hπ x hw]
      split_ifs with hzx
      · rcases eq_or_ne w [] with rfl | hw0
        · exact ⟨0, zero_mem _, zero_mem _, fun i => by simp [hE]⟩
        by_cases hv0 : v' = 0
        · exact ⟨0, zero_mem _, zero_mem _, fun i => by simp [hv0]⟩
        have hzd := pairing_nonneg_of_highest hχ hC hq hz hv0 hE
        have hzeq : z = x + (w.map R.root).sum := by
          rwa [sum_map_neg_root, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hzx
        have hne : (ribbonVal χ μ z : k) - c ≠ 0 := sub_ne_zero.mpr fun h =>
          ribbonVal_add_sum_root_ne hχ hq hμ hw0 hx (hzeq ▸ hzd) (hzeq ▸ Units.ext h)
        refine ⟨((ribbonVal χ μ z : k) - c)⁻¹ • π (w.map (F k q R)).prod v',
          S.smul_mem _ (Submodule.subset_span ⟨w, v', ⟨z, hz, hE⟩, rfl⟩),
          Submodule.smul_mem _ _ (hzx ▸ hw), fun i => ?_⟩
        have e : ν (π (w.map (F k q R)).prod v') =
            (ribbonVal χ μ z : k) • π (w.map (F k q R)).prod v' :=
          ribbonOp_map_apply_of_highest hC hq hχ hμ hπ hz hE _
        rw [map_smul, e, smul_comm c, ← smul_sub, ← sub_smul, smul_smul,
          inv_mul_cancel₀ hne, one_smul, sub_self, map_zero]
      · exact ⟨0, zero_mem _, zero_mem _, fun i => by simp⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _, fun i => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨t, ht, htx, htE⟩ := ha
      obtain ⟨t', ht', htx', htE'⟩ := hb
      refine ⟨t + t', add_mem ht ht', add_mem htx htx', fun i => ?_⟩
      have h := congrArg₂ (· + ·) (htE i) (htE' i)
      rw [add_zero, ← map_add] at h
      convert h using 2
      simp only [map_add, smul_add]
      abel
    | smul r a _ ha =>
      obtain ⟨t, ht, htx, htE⟩ := ha
      refine ⟨r • t, S.smul_mem _ ht, Submodule.smul_mem _ _ htx, fun i => ?_⟩
      rw [map_smul, map_smul, smul_comm c, ← smul_sub, ← smul_sub, map_smul, htE, smul_zero]
  obtain ⟨t, ht, htx, htE⟩ := key _ hu
  have hνx : ν v ∈ torusWeightSpace χ π x :=
    map_mem_torusWeightSpace (isRepHom_ribbonOp hC hq hχ μ hμ hπ) (hproj x v₀)
  rw [torusProj_apply_of_mem hχ hπ x (sub_mem hνx (Submodule.smul_mem _ c (hproj x v₀))),
    if_pos rfl] at htE
  -- the corrected lift is a highest weight vector
  refine hy0 ?_
  rw [← hv, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hE' : ∀ i, π (E k q R i) (v - t) = 0 := fun i => by
    set y := π (E k q R i) (v - t) with hydef
    have hyS : y ∈ S := by
      rw [hydef, map_sub]
      refine sub_mem ?_ (hst _ _ ht)
      rw [← Submodule.ker_mkQ S, LinearMap.mem_ker]
      have h := LinearMap.congr_fun (hmk (E k q R i)) v
      simp only [LinearMap.comp_apply] at h
      rw [h, hv, hyE]
    have hyx : y ∈ torusWeightSpace χ π (x + R.root i) :=
      E_mem_torusWeightSpace hχ i (sub_mem (hproj x v₀) htx)
    have hyc : y ∈ Module.End.eigenspace ν c := by
      rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero, hydef,
        (isRepHom_ribbonOp hC hq hχ μ hμ hπ).apply, ← map_smul, ← map_sub]
      have h := htE i
      have e : ν (v - t) - c • (v - t) = -(ν t - c • t - (ν v - c • v)) := by
        rw [map_sub, smul_sub]
        abel
      rw [e, map_neg, h, neg_zero]
    have hyT := torusProj_wordSpan_highest hC hq hχ hμ hπ hx (le_refl (highestVectors χ π))
      (l := [i]) (by simp) hyS
    rw [List.map_singleton, List.sum_singleton, torusProj_apply_of_mem hχ hπ _ hyx,
      if_pos rfl] at hyT
    exact Submodule.disjoint_def.mp
      (Module.End.eigenspaces_iSupIndep ν c) y hyc hyT
  have hvt : v - t ∈ S := subset_wordSpan _ _ ⟨x, sub_mem (hproj x v₀) htx, hE'⟩
  simpa using add_mem hvt ht

/-- `ν` is invertible. -/
theorem isUnit_ribbonOp : IsUnit (ribbonOp hχ μ hπ) := by
  set ν := ribbonOp hχ μ hπ
  rw [LinearMap.isUnit_iff_ker_eq_bot, eq_bot_iff]
  intro v hv
  have h : (⊤ : Submodule k V) ≤ ⨆ (c : k) (_ : c ≠ 0), Module.End.eigenspace ν c := by
    rw [← wordSpan_highest_eq_top hC hq hχ hμ hπ, wordSpan, Submodule.span_le]
    rintro _ ⟨w, v', ⟨z, hz, hE⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem (ribbonVal χ μ z : k)
      (Submodule.mem_iSup_of_mem (Units.ne_zero _)
        (Module.End.mem_eigenspace_iff.mpr
          (ribbonOp_map_apply_of_highest hC hq hχ hμ hπ hz hE _)))
  exact Submodule.mem_bot k |>.mpr (Submodule.disjoint_def.mp
    (Module.End.eigenspaces_iSupIndep ν 0) v
    (Module.End.mem_eigenspace_iff.mpr (by simpa using hv)) (h trivial))

omit hπ in
/-- **`S ν = ν`.** The operator of the dual module is the transpose, if the scalar agrees at the
two extreme weights of every submodule generated by either of its extreme vectors. -/
theorem ribbonOp_dual (hπ : IsTypeOne χ π)
    (hext : ∀ (N : Submodule k V), (∀ u, ∀ v ∈ N, π u v ∈ N) → ∀ z v y w,
      v ∈ torusWeightSpace χ π z → v ∈ N → v ≠ 0 → (∀ i, π (E k q R i) v = 0) →
      w ∈ torusWeightSpace χ π y → w ∈ N → w ≠ 0 → (∀ i, π (F k q R i) w = 0) →
      (∀ p : Submodule k V, (∀ u, ∀ a ∈ p, π u a ∈ p) → v ∈ p → N ≤ p) →
      (∀ p : Submodule k V, (∀ u, ∀ a ∈ p, π u a ∈ p) → w ∈ p → N ≤ p) →
      ribbonVal χ μ z = ribbonVal χ μ (-y)) :
    ribbonOp hχ μ (hπ.dual hχ) = (ribbonOp hχ μ hπ).dualMap := by
  set ν := ribbonOp hχ μ hπ
  set ν' := ribbonOp hχ μ (hπ.dual hχ)
  have hν := isRepHom_ribbonOp hC hq hχ μ hμ hπ
  have hν' := isRepHom_ribbonOp hC hq hχ μ hμ (hπ.dual hχ)
  -- it is enough to compare the two on highest weight vectors of the dual
  suffices h : ∀ f ∈ highestVectors χ (Hopf.dualRep π), ν' f = ν.dualMap f by
    refine LinearMap.ext fun f => ?_
    have hf : f ∈ wordSpan (Hopf.dualRep π) (Uq.F k q R)
        (highestVectors χ (Hopf.dualRep π)) := by
      rw [wordSpan_highest_eq_top hC hq hχ hμ (hπ.dual hχ)]
      trivial
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨w, g, hg, rfl⟩ := hf
      rw [hν'.apply, h g hg, (isRepHom_dualMap hν).apply]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => simp [ha]
  rintro f ⟨y, hf, hfE⟩
  rw [ribbonOp_apply_of_highest hC hq hχ μ (hπ.dual hχ) hf hfE]
  have hfK : ∀ μ' u, f (π (K k q R μ') u) = (χ (-μ') y : k) • f u := fun μ' u => by
    have h := LinearMap.congr_fun (K_apply_of_mem hf (-μ')) u
    rw [Hopf.dualRep_apply_apply, hopfAntipode_K, neg_neg, LinearMap.smul_apply] at h
    exact h
  have hfkillE : ∀ i u, f (π (E k q R i) u) = 0 := fun i u => by
    have hK : K k q R (-R.root i) * K k q R (R.root i) = 1 := by
      rw [K_mul_K, neg_add_cancel, K_zero]
    have h := LinearMap.congr_fun (hfE i) (π (K k q R (R.root i)) u)
    rw [Hopf.dualRep_apply_apply, hopfAntipode_E, LinearMap.zero_apply, ← Module.End.mul_apply,
      ← map_mul, neg_mul, mul_assoc, hK, mul_one, map_neg, LinearMap.neg_apply, map_neg,
      neg_eq_zero] at h
    exact h
  -- compare on the translates of a highest weight vector
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.dualMap_apply, LinearMap.smul_apply]
  have hu : u ∈ wordSpan π (Uq.F k q R) (highestVectors χ π) := by
    rw [wordSpan_highest_eq_top hC hq hχ hμ hπ]
    trivial
  induction hu using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, smul_add, ha, hb]
  | smul r a _ ha => rw [map_smul, map_smul, map_smul, ← ha, smul_comm]
  | mem u hu =>
    obtain ⟨w, v, ⟨z, hz, hE⟩, rfl⟩ := hu
    rw [ribbonOp_map_apply_of_highest hC hq hχ hμ hπ hz hE, map_smul]
    by_cases hfu : f (π (w.map (Uq.F k q R)).prod v) = 0
    · rw [hfu, smul_zero, smul_zero]
    congr 2
    have hv0 : v ≠ 0 := fun h => hfu (by rw [h, map_zero, map_zero])
    have hzd := pairing_nonneg_of_highest hχ hC hq hz hv0 hE
    set N := wordSpan π (Uq.F k q R) {v} with hN
    have hNst : ∀ a, ∀ b ∈ N, π a b ∈ N := mapsTo_wordSpan_F (χ := χ) fun b hb => by
      obtain rfl := Set.mem_singleton_iff.mp hb
      exact ⟨z, hz, hE⟩
    have hvN : v ∈ N := subset_wordSpan _ _ rfl
    -- the submodule of a highest weight vector is simple
    have hsimple : ∀ p : Submodule k V, (∀ a, ∀ b ∈ p, π a b ∈ p) → ∀ h ∈ p, h ∈ N → h ≠ 0 →
        N ≤ p := by
      intro p hp h hhp hhN hh0
      obtain ⟨x', v', ⟨hv'p, hv'N⟩, hv', hv'0, hv'E⟩ := exists_highest hχ hπ hC hq
        (p := p ⊓ N) (fun a b hb => ⟨hp a b hb.1, hNst a b hb.2⟩)
        ((Submodule.ne_bot_iff _).mpr ⟨h, ⟨hhp, hhN⟩, hh0⟩)
      have hx'd := pairing_nonneg_of_highest hχ hC hq hv' hv'0 hv'E
      have hle : N ≤ Module.End.eigenspace ν (ribbonVal χ μ z : k) := Submodule.span_le.mpr (by
        rintro _ ⟨w', b, hb, rfl⟩
        obtain rfl := Set.mem_singleton_iff.mp hb
        exact Module.End.mem_eigenspace_iff.mpr
          (ribbonOp_map_apply_of_highest hC hq hχ hμ hπ hz hE _))
      have hc : (ribbonVal χ μ x' : k) = ribbonVal χ μ z := by
        have e := Module.End.mem_eigenspace_iff.mp (hle hv'N)
        rw [ribbonOp_apply_of_highest hC hq hχ μ hπ hv' hv'E] at e
        exact smul_left_injective k hv'0 e
      -- so it is a multiple of the generator
      have hline : torusProj hχ hπ x' v' ∈ Submodule.span k {v} := by
        refine (Submodule.span_le (p := (Submodule.span k {v}).comap (torusProj hχ hπ x'))).mpr
          ?_ hv'N
        rintro _ ⟨w', b, hb, rfl⟩
        obtain rfl := Set.mem_singleton_iff.mp hb
        have hw := prod_map_mem_torusWeightSpace (γ := fun i => -R.root i)
          (fun i y v hv => by simpa [← sub_eq_add_neg] using F_mem_torusWeightSpace hχ i hv) w' hz
        rw [SetLike.mem_coe, Submodule.mem_comap, torusProj_apply_of_mem hχ hπ _ hw]
        split_ifs with hx'
        · rcases eq_or_ne w' [] with rfl | hw'
          · simp [Submodule.mem_span_singleton_self]
          rw [sum_map_neg_root, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hx'
          exact absurd (hx' ▸ Units.ext hc.symm)
            (ribbonVal_add_sum_root_ne hχ hq hμ hw' hx'd (hx' ▸ hzd))
        · exact zero_mem _
      rw [torusProj_apply_of_mem hχ hπ x' hv', if_pos rfl] at hline
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hline
      refine wordSpan_le _ (Set.singleton_subset_iff.mpr ?_) hp
      exact (p.smul_mem_iff (left_ne_zero_of_smul hv'0)).mp hv'p
    -- its lowest weight vector sees the form
    obtain ⟨y', v', hv'N, hv', hv'0, hv'F⟩ := exists_lowest hχ hπ hC hq hNst
      ((Submodule.ne_bot_iff _).mpr ⟨v, hvN, hv0⟩)
    have huN : π (w.map (Uq.F k q R)).prod v ∈ wordSpan π (Uq.E k q R) {v'} := by
      refine hsimple (wordSpan π (Uq.E k q R) ({v'} : Set V))
        (mapsTo_wordSpan_E (χ := χ) fun b hb => ?_) v' (subset_wordSpan _ _ rfl) hv'N hv'0
        (hNst _ _ hvN)
      obtain rfl := Set.mem_singleton_iff.mp hb
      exact ⟨y', hv', hv'F⟩
    have hfv' : f v' ≠ 0 := fun h0 => hfu (by
      refine (Submodule.span_le (p := LinearMap.ker f)).mpr ?_ huN
      rintro _ ⟨w', b, hb, rfl⟩
      obtain rfl := Set.mem_singleton_iff.mp hb
      rcases w' with _ | ⟨i, w'⟩
      · simpa using h0
      · simp [hfkillE])
    have hy : y = -y' := hχ.separating _ _ fun μ' => by
      have h := hfK μ' v'
      rw [K_apply_of_mem hv', map_smul] at h
      have h' : (χ μ' y' : k) = χ (-μ') y := smul_left_injective k hfv' h
      rw [hχ.neg_right, Units.ext h', hχ.neg_left, inv_inv]
    rw [hy]
    exact (hext N hNst z v y' v' hz hvN hv0 hE hv' hv'N hv'0 hv'F
      (fun p hp hvp => hsimple p hp v hvp hvN hv0)
      (fun p hp hwp => hsimple p hp v' hwp hv'N hv'0)).symm

end casimir

end Uq

end QuantumGroup
