/-
The signature read on the cycles of a subcomplex that carries the cohomology.
-/
import Canon.Lemmas.Inertia.CommonPullback
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.DualChain
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SignatureTransfer

/-!
# The signature on cycles

In a coloured oriented 4-complex let restriction of cohomology classes to the triangles of a set
`A` be injective and every cycle on them have a dual cocycle.  Then each class of the pair pairs
as the dual of one cycle, and the signature is that of any form on the cycles which gives the
values of the dual cocycles on their cycles.

## Main results

* `SimplicialCochain.exists_frontCycle`: the cycle of a class.
* `SimplicialCochain.signature_eq_of_dualCocycles`: the signature.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex Equiv

namespace SimplicialCochain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  {hK : K.faces.Finite} {col : E → Fin 5} {A : Set E} {ω : K.Orientation 4}

/-- A cocycle of a pair is one of the complex. -/
theorem mem_cocycles_bot {L : SimplicialComplex ℝ E} {n : ℕ} {φ : (Fin (n + 1) → E) → ℝ}
    (h : φ ∈ cocycles K L n) : φ ∈ cocycles K ⊥ n :=
  ⟨⟨h.1.1, h.1.2.1, fun _ hv => hv.2.elim⟩, h.2⟩

variable (hinj : ∀ s ∈ K.faces, Set.InjOn col s)
  (hres : ∀ χ ∈ cocycles K ⊥ 2, (∀ t ∈ fronts hK col A, χ t = 0) → χ ∈ coboundaries K ⊥ 1)
include hres

/-- Every class of the pair pairs as a cycle on the triangles of `A`. -/
theorem exists_frontCycle {φ : (Fin 3 → E) → ℝ} (hφ : φ ∈ cocycles K (K.boundary 4) 2) :
    ∃ n : (Fin 3 → E) → ℝ, IsFrontCycle (fronts hK col A) n ∧ ∀ χ ∈ cocycles K ⊥ 2,
      cupSum hK ω.toFun χ φ = 120 * ∑ t ∈ fronts hK col A, χ t * n t := by
  classical
  set S := fronts hK col A with hS
  let R : cocycles K ⊥ 2 →ₗ[ℝ] (S → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : S → (Fin 3 → E))).comp (cocycles K ⊥ 2).subtype
  let Λ : cocycles K ⊥ 2 →ₗ[ℝ] ℝ :=
    { toFun := fun χ => (120 : ℝ)⁻¹ * cupSum hK ω.toFun χ φ
      map_add' := fun χ χ' => by rw [Submodule.coe_add, cupSum_add_left, mul_add]
      map_smul' := fun r χ => by
        simp only [cupSum, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_sum,
          RingHom.id_apply]
        exact sum_congr rfl fun _ _ => by ring }
  have hker : LinearMap.ker R ≤ LinearMap.ker Λ := fun χ hχ => by
    have hχ' : ∀ t ∈ S, (χ : (Fin 3 → E) → ℝ) t = 0 := fun t ht =>
      congrFun (LinearMap.mem_ker.1 hχ) ⟨t, ht⟩
    exact LinearMap.mem_ker.2
      (mul_eq_zero_of_right _ (cupSum_coboundary hK ω (hres χ χ.2 hχ') hφ))
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend
    (((LinearMap.ker R).liftQ Λ hker).comp R.quotKerEquivRange.symm.toLinearMap)
  have hval : ∀ χ : cocycles K ⊥ 2, Φ (R χ) = Λ χ := fun χ => by
    have h := LinearMap.congr_fun hΦ ⟨R χ, LinearMap.mem_range_self R χ⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at h
    rw [h, show R.quotKerEquivRange.symm ⟨R χ, LinearMap.mem_range_self R χ⟩ =
      Submodule.Quotient.mk χ from R.quotKerEquivRange.symm_apply_eq.2 rfl,
      Submodule.liftQ_apply]
  let n : (Fin 3 → E) → ℝ := fun t => if h : t ∈ S then Φ (Pi.single ⟨t, h⟩ 1) else 0
  have hsum : ∀ χ : (Fin 3 → E) → ℝ, ∀ h : χ ∈ cocycles K ⊥ 2,
      (120 : ℝ)⁻¹ * cupSum hK ω.toFun χ φ = ∑ t ∈ S, χ t * n t := fun χ h => by
    refine (hval ⟨χ, h⟩).symm.trans ?_
    have hdec : R ⟨χ, h⟩ = ∑ t : S, χ t • (Pi.single t (1 : ℝ) : S → ℝ) := by
      funext s
      simp [R, Finset.sum_apply, Pi.single_apply, LinearMap.funLeft_apply]
    rw [hdec, map_sum, ← sum_coe_sort S (fun t => χ t * n t)]
    exact sum_congr rfl fun t _ => by simp [n]
  refine ⟨n, fun j g => ?_, fun χ h => by rw [← hsum χ h]; ring⟩
  by_cases hg : ∃ t ∈ S, t ∘ j.succAbove = g
  swap
  · exact sum_eq_zero fun t ht => absurd ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩ hg
  obtain ⟨t₀, ht₀, hg₀⟩ := hg
  rw [hS, mem_fronts] at ht₀
  let ψ : (Fin 2 → E) → ℝ := alternation fun x => if x = g then 2 else 0
  have hgf : K.IsOrderedFace g := hg₀ ▸ isOrderedFace_comp ht₀.1 Fin.succAbove_right_injective
  have hψ : ψ ∈ cochains K ⊥ 1 := by
    refine ⟨isAlternating_alternation _, fun x hx => ?_, fun _ hv => hv.2.elim⟩
    refine mul_eq_zero_of_right _ (sum_eq_zero fun π _ => ?_)
    refine mul_eq_zero_of_right _ (if_neg ?_)
    rintro rfl
    exact hx ((isOrderedFace_comp_perm x π).1 hgf)
  let χ : (Fin 3 → E) → ℝ := fun v => if K.IsOrderedFace v then coboundary E 1 ψ v else 0
  have hχm : χ ∈ cocycles K ⊥ 2 := by
    refine ⟨⟨(hψ.1.coboundary).indicator isOrderedFace_comp_perm, fun v hv => if_neg hv,
      fun _ hv => hv.2.elim⟩, fun u hu => ?_⟩
    rw [coboundary_apply, ← coboundary_coboundary ψ u, coboundary_apply]
    exact sum_congr rfl fun i _ => by
      simp only [χ, if_pos (isOrderedFace_comp hu Fin.succAbove_right_injective)]
  have h0 : cupSum hK ω.toFun χ φ = 0 :=
    cupSum_coboundary hK ω (L := ⊥) ⟨ψ, hψ, fun v hv => if_pos hv⟩ hφ
  have h1 := hsum χ hχm
  rw [h0, mul_zero] at h1
  have hexp : ∀ t ∈ S, χ t = if t ∘ j.succAbove = g then (-1 : ℝ) ^ (j : ℕ) else 0 := by
    intro t ht
    rw [hS, mem_fronts] at ht
    have hψv : ∀ i : Fin 3, ψ (t ∘ i.succAbove) = if t ∘ i.succAbove = g then 1 else 0 := by
      intro i
      have hu : (univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
      have hne : (t ∘ i.succAbove) ∘ ⇑(swap (0 : Fin 2) 1) ≠ g := fun e => by
        have ha : ∀ k, (col (g k) : ℕ) = j.succAbove k := fun k =>
          (congrArg (fun x : E => (col x : ℕ)) (congrFun hg₀ k).symm).trans (ht₀.2 _).2
        have hb : ∀ k, (col (g k) : ℕ) = i.succAbove (swap (0 : Fin 2) 1 k) := fun k =>
          (congrArg (fun x : E => (col x : ℕ)) (congrFun e k).symm).trans (ht.2 _).2
        have l1 : (j.succAbove 0 : ℕ) < j.succAbove 1 :=
          Fin.lt_def.1 (Fin.strictMono_succAbove j (by decide))
        have l2 : (i.succAbove 0 : ℕ) < i.succAbove 1 :=
          Fin.lt_def.1 (Fin.strictMono_succAbove i (by decide))
        have e0 := (ha 0).symm.trans (hb 0)
        have e1 := (ha 1).symm.trans (hb 1)
        simp at e0 e1
        omega
      simp only [ψ, alternation, hu, sum_insert (show (1 : Perm (Fin 2)) ∉ {swap 0 1} by decide),
        sum_singleton, if_neg hne, Perm.coe_one, Function.comp_id]
      split_ifs with h <;> simp [h, Nat.factorial]
    simp only [χ]
    rw [if_pos ht.1, coboundary_apply, sum_eq_single j]
    · rw [hψv]
      split_ifs <;> simp
    · intro i _ hij
      rw [hψv, if_neg, mul_zero]
      intro e
      refine hij (Fin.succAbove_left_injective (funext fun k => Fin.ext ?_))
      rw [← (ht.2 (i.succAbove k)).2, ← (ht₀.2 (j.succAbove k)).2]
      exact congrArg (fun x : E => (col x : ℕ)) ((congrFun e k).trans (congrFun hg₀ k).symm)
    · simp
  rw [sum_congr rfl fun t ht => by rw [hexp t ht, ite_mul, zero_mul], ← sum_filter, ← mul_sum] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ (by norm_num))

variable (hdown : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, col x < col y → y ∈ A → x ∈ A)
  (hex : ∀ n, IsFrontCycle (fronts hK col A) n →
    ∃ φ ∈ cocycles K (K.boundary 4) 2, (∀ u, (∀ i, u i ∉ A) → φ u = 0) ∧
      ∀ t ∈ fronts hK col A, dualChain hK ω.toFun col φ t = n t)
include hinj hdown hex

/-- **The signature on cycles.** -/
theorem signature_eq_of_dualCocycles {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [FiniteDimensional ℝ Z] (π : Z →ₗ[ℝ] ((Fin 3 → E) → ℝ)) (q : QuadraticForm ℝ Z)
    (hπ : ∀ z, IsFrontCycle (fronts hK col A) (π z))
    (hsurj : ∀ n, IsFrontCycle (fronts hK col A) n →
      ∃ z, ∀ t ∈ fronts hK col A, π z t = n t)
    (hq : ∀ z, ∀ φ ∈ cocycles K (K.boundary 4) 2, (∀ u, (∀ i, u i ∉ A) → φ u = 0) →
      (∀ t ∈ fronts hK col A, dualChain hK ω.toFun col φ t = π z t) →
      ∑ t ∈ fronts hK col A, φ t * π z t = q z) :
    ω.signature = (sigPos q : ℤ) - sigNeg q := by
  have := finiteDimensional_relativeTwoCocycles hK
  set S := fronts hK col A with hS
  have hmem : ∀ φ : K.relativeTwoCocycles, φ.1 ∈ cocycles K (K.boundary 4) 2 := fun φ =>
    relativeTwoCocycles_eq K ▸ φ.2
  let T : Submodule ℝ (K.relativeTwoCocycles × Z) :=
    { carrier := {p | ∀ χ ∈ cocycles K ⊥ 2,
        cupSum hK ω.toFun χ p.1.1 = 120 * ∑ t ∈ S, χ t * π p.2 t}
      zero_mem' := fun χ _ => by simp [cupSum]
      add_mem' := fun {p p'} h h' χ hχ => by
        rw [Prod.fst_add, Submodule.coe_add, cupSum_add_right, h χ hχ, h' χ hχ, Prod.snd_add,
          map_add]
        simp [mul_add, sum_add_distrib]
      smul_mem' := fun r p h χ hχ => by
        have e : cupSum hK ω.toFun χ (r • p.1.1) = r * cupSum hK ω.toFun χ p.1.1 := by
          simp only [cupSum, Pi.smul_apply, smul_eq_mul, mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        rw [Prod.smul_fst, Submodule.coe_smul, e, h χ hχ, Prod.smul_snd, map_smul]
        simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  have hdual : ∀ z : Z, ∃ φ : K.relativeTwoCocycles, (φ, z) ∈ T ∧
      ω.intersectionForm φ = q z := fun z => by
    obtain ⟨φ, hφ, hsupp, hd⟩ := hex _ (hπ z)
    refine ⟨⟨φ, (relativeTwoCocycles_eq K).symm ▸ hφ⟩, fun χ hχ => ?_, ?_⟩
    · rw [cupSum_eq_dualChain hdown hsupp hinj hφ hχ.1.1 hχ.2]
      exact congrArg (120 * ·) (sum_congr rfl fun t ht => by rw [hd t ht])
    · rw [intersectionForm_eq_cupSum hK, cupSum_eq_dualChain hdown hsupp hinj hφ hφ.1.1 hφ.2,
        ← mul_assoc, inv_mul_cancel₀ (by norm_num : (120 : ℝ) ≠ 0), one_mul,
        sum_congr rfl fun t ht => by rw [hd t ht]]
      exact hq z φ hφ hsupp hd
  let p₁ : T →ₗ[ℝ] K.relativeTwoCocycles := (LinearMap.fst ℝ _ _).comp T.subtype
  let p₂ : T →ₗ[ℝ] Z := (LinearMap.snd ℝ _ _).comp T.subtype
  have h₁ : Function.Surjective p₁ := fun φ => by
    obtain ⟨n, hn, hnφ⟩ := exists_frontCycle (ω := ω) hres (hmem φ)
    obtain ⟨z, hz⟩ := hsurj n hn
    exact ⟨⟨(φ, z), fun χ hχ => by
      rw [hnφ χ hχ]
      exact congrArg (120 * ·) (sum_congr rfl fun t ht => by rw [hz t ht])⟩, rfl⟩
  have h₂ : Function.Surjective p₂ := fun z => by
    obtain ⟨φ, hφ, -⟩ := hdual z
    exact ⟨⟨(φ, z), hφ⟩, rfl⟩
  let qK : QuadraticForm ℝ K.relativeTwoCocycles := ω.intersectionForm
  have hc : qK.comp p₁ = q.comp p₂ := QuadraticMap.ext fun ⟨⟨φ, z⟩, h⟩ => by
    obtain ⟨ψ, hψ, hψq⟩ := hdual z
    show ω.intersectionForm φ = q z
    rw [← hψq, intersectionForm_eq_cupSum hK, intersectionForm_eq_cupSum hK]
    congr 1
    rw [h _ (mem_cocycles_bot (hmem φ)), ← hψ _ (mem_cocycles_bot (hmem φ)),
      cupSum_comm hK ω (hmem φ).1.1 (hmem ψ).1.1, h _ (mem_cocycles_bot (hmem ψ)),
      ← hψ _ (mem_cocycles_bot (hmem ψ))]
  have e1 := @QuadraticForm.sigPos_eq_of_comp_eq ℝ T K.relativeTwoCocycles Z
    _ _ _ _ _ _ _ _ _ _ qK q p₁ p₂ h₁ h₂ hc
  have e2 := @QuadraticForm.sigNeg_eq_of_comp_eq ℝ T K.relativeTwoCocycles Z
    _ _ _ _ _ _ _ _ _ _ qK q p₁ p₂ h₁ h₂ hc
  show (sigPos qK : ℤ) - sigNeg qK = _
  rw [e1, e2]

end SimplicialCochain
