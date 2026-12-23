import Canon.Lemmas.QuantumAffine.CategoryO.Recurrence
import Canon.Lemmas.QuantumAffine.CategoryO.Simple

/-!
# Finite weight spaces of the simple modules with rational ℓ-weight

By induction on the height below the top, the sequences `φ⁺_{i,n}` on a weight space of a simple
module of rational highest ℓ-weight are recurrent.  Below that weight the `x⁺_{p,r}` are then
recurrent in `r`, so finitely many of them embed the weight space in finitely many higher ones.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.finite_weightSpace_lower`.
* `QuantumGroup.QuantumAffine.CategoryO.isCategoryO_of_isRational`.
-/

open Module Polynomial

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine _root_.QuantumAffine.Recurrent

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

variable (C q) in
/-- The sequences `n ↦ φ⁺_{i,n} u` on the vectors of weight `χ` have a common recurrence. -/
def PhiRecurrent (hB : BorelModes C q) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] (χ : I → ℂˣ) : Prop :=
  ∀ i, ∃ p : ℂ[X], p ≠ 0 ∧ ∀ u ∈ Borel.weightSpace C q V χ,
    aeval (shift V) p (fun n => (⟨_, hB.phi_mem i n⟩ : borel C q) • u) = 0

variable (hB : BorelModes C q) (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
  {Ψ : I → PowerSeries ℂ} {v : V} {ω : I → ℂˣ}

include hB hC hq in
/-- A vector raised by `α_p` has weight `-(β - α_p)` below the top, or is zero. -/
theorem exists_eq_of_raise_ne_bot (hv : IsHighestVector C q Ψ v)
    (hω : v ∈ Borel.weightSpace C q V ω) (hgen : Submodule.span (borel C q) {v} = ⊤)
    {p : I} {β : I → ℕ}
    (h : Borel.weightSpace C q V (lowerWeight C q ω β * rootShift C q (Pi.single p 1)) ≠ ⊥) :
    ∃ γ, γ + Pi.single p 1 = β ∧
      lowerWeight C q ω β * rootShift C q (Pi.single p 1) = lowerWeight C q ω γ := by
  obtain ⟨γ, hγ⟩ := exists_eq_lowerWeight hB hq hv hω hgen h
  refine ⟨γ, lowerWeight_injective hC hq ω ?_, hγ⟩
  rw [lowerWeight_add, ← hγ, mul_assoc, ← rootShift_add]
  convert mul_one (lowerWeight C q ω β) using 2
  funext i
  have : (Pi.single p 1 : I → ℤ) + -(fun j => ((Pi.single p 1 : I → ℕ) j : ℤ)) = 0 := by
    funext j
    rcases eq_or_ne j p with rfl | hj <;> simp [*]
  simp [rootShift, this, C.toWeight_zero]

/-- A common recurrence of the sequences on a weight space, `1` if there is none. -/
noncomputable def recurrencePoly (hB : BorelModes C q) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] (χ : I → ℂˣ) (i : I) : ℂ[X] :=
  open Classical in
  if h : PhiRecurrent C q hB V χ then (h i).choose else 1

/-- `recurrencePoly` is not zero. -/
theorem recurrencePoly_ne_zero (χ : I → ℂˣ) (i : I) : recurrencePoly hB V χ i ≠ 0 := by
  unfold recurrencePoly
  split_ifs with h
  exacts [(h i).choose_spec.1, one_ne_zero]

/-- `recurrencePoly` annihilates. -/
theorem aeval_recurrencePoly {χ : I → ℂˣ} (h : PhiRecurrent C q hB V χ) (i : I) {u : V}
    (hu : u ∈ Borel.weightSpace C q V χ) :
    aeval (shift V) (recurrencePoly hB V χ i)
      (fun n => (⟨_, hB.phi_mem i n⟩ : borel C q) • u) = 0 := by
  rw [recurrencePoly, dif_pos h]
  exact (h i).choose_spec.2 u hu

/-- The product of the recurrences of all weights strictly between the top and `β`. -/
noncomputable def lowerPoly (hB : BorelModes C q) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] (ω : I → ℂˣ) (β : I → ℕ) : ℂ[X] :=
  ∏ γ ∈ (Finset.Iic β).erase β, ∏ i, recurrencePoly hB V (lowerWeight C q ω γ) i

/-- `lowerPoly` is not zero. -/
theorem lowerPoly_ne_zero (β : I → ℕ) : lowerPoly hB V ω β ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ =>
    Finset.prod_ne_zero_iff.2 fun _ _ => recurrencePoly_ne_zero hB _ _

/-- `lowerPoly` annihilates the sequences of the higher weights. -/
theorem aeval_lowerPoly {β γ : I → ℕ} (hle : γ ≤ β) (hne : γ ≠ β)
    (h : PhiRecurrent C q hB V (lowerWeight C q ω γ)) (i : I) {u : V}
    (hu : u ∈ Borel.weightSpace C q V (lowerWeight C q ω γ)) :
    aeval (shift V) (lowerPoly hB V ω β)
      (fun n => (⟨_, hB.phi_mem i n⟩ : borel C q) • u) = 0 :=
  aeval_eq_zero_of_dvd (aeval_recurrencePoly hB h i hu)
    ((Finset.dvd_prod_of_mem (fun j => recurrencePoly hB V (lowerWeight C q ω γ) j)
      (Finset.mem_univ i)).trans (Finset.dvd_prod_of_mem
      (fun γ => ∏ j, recurrencePoly hB V (lowerWeight C q ω γ) j)
      (Finset.mem_erase.2 ⟨hne, Finset.mem_Iic.2 hle⟩)))

include hB hC hq in
/-- **The raising modes on a weight space are recurrent in the mode.** -/
theorem aeval_x_smul (hv : IsHighestVector C q Ψ v) (hω : v ∈ Borel.weightSpace C q V ω)
    (hgen : Submodule.span (borel C q) {v} = ⊤) {β : I → ℕ}
    (hrec : ∀ γ ≤ β, γ ≠ β → PhiRecurrent C q hB V (lowerWeight C q ω γ)) (p : I) {u : V}
    (hu : u ∈ Borel.weightSpace C q V (lowerWeight C q ω β)) :
    aeval (shift V) (X ^ (∑ i, β i) * lowerPoly hB V ω β)
      (fun r => (⟨_, hB.x_mem p r⟩ : borel C q) • u) = 0 := by
  have hπ := toLoop_cHalf_one C q
  set P := X ^ (∑ i, β i) * lowerPoly hB V ω β with hP
  rw [hv.mem_negWeight hB hC hq hω hgen β] at hu
  induction hu using Submodule.span_induction with
  | zero => simp only [smul_zero]; exact map_zero _
  | add u u' _ _ hu hu' =>
    simp only [smul_add]
    exact (map_add (aeval (shift V) P) _ _).trans (by rw [hu, hu', add_zero])
  | smul c u _ hu =>
    simp only [smul_comm _ c u]
    exact (map_smul (aeval (shift V) P) c _).trans (by rw [hu, smul_zero])
  | mem u hu =>
    obtain ⟨b, n, hb, rfl⟩ := hu
    obtain ⟨F, hF, hFr⟩ := exists_bracket_eq hπ p (Submodule.subset_span hb :
      (b : QuantumLoop C q) ∈ negPart (toLoop C q) β n)
    obtain ⟨cK, hcK⟩ := hv.exists_k_smul hB 1 p
    suffices key : ∃ hmem : ∀ r : ℕ, F r ∈ borel C q,
        aeval (shift V) P (fun r => (⟨F r, hmem r⟩ : borel C q) • cK • v) = 0 by
      obtain ⟨hmem, h⟩ := key
      rw [← h]
      congr 1
      funext r
      have e : (⟨_, hB.x_mem p r⟩ : borel C q) * b =
          b * ⟨_, hB.x_mem p r⟩ + ⟨F r, hmem r⟩ * Borel.k C q 1 p := Subtype.ext <| by
        show toLoop C q (x C q 1 p (r : ℤ)) * (b : QuantumLoop C q) =
          (b : QuantumLoop C q) * toLoop C q (x C q 1 p (r : ℤ)) +
            F r * toLoop C q (k C q 1 p)
        rw [← hFr, adRaise_apply, ← kImage_val, Units.inv_mul_cancel_right, add_sub_cancel]
      rw [← mul_smul, e, add_smul, mul_smul, mul_smul, hv.x_smul_eq_zero hB hq p r _, smul_zero,
        zero_add, hcK]
    clear hFr
    induction hF using Submodule.span_induction with
    | zero =>
      refine ⟨fun r => zero_mem _, ?_⟩
      simp only [show ∀ h, (⟨(0 : ℤ → QuantumLoop C q) _, h⟩ : borel C q) = 0 from fun h => rfl,
        zero_smul]
      exact map_zero _
    | add F G _ _ hF hG =>
      obtain ⟨hF', hF⟩ := hF
      obtain ⟨hG', hG⟩ := hG
      refine ⟨fun r => add_mem (hF' r) (hG' r), ?_⟩
      simp only [show ∀ r : ℕ, (⟨(F + G) r, add_mem (hF' r) (hG' r)⟩ : borel C q) =
        ⟨F r, hF' r⟩ + ⟨G r, hG' r⟩ from fun r => rfl, add_smul]
      exact (map_add (aeval (shift V) P) _ _).trans (by rw [hF, hG, add_zero])
    | smul c F _ hF =>
      obtain ⟨hF', hF⟩ := hF
      refine ⟨fun r => Subalgebra.smul_mem _ (hF' r) c, ?_⟩
      simp only [show ∀ r : ℕ, (⟨(c • F) r, Subalgebra.smul_mem _ (hF' r) c⟩ : borel C q) =
        c • ⟨F r, hF' r⟩ from fun r => rfl, smul_assoc]
      exact (map_smul (aeval (shift V) P) c _).trans (by rw [hF, smul_zero])
    | mem F hF =>
      obtain ⟨β₁, β₂, n₁, n₂, s, a, b', ha, hb', hβ, -, hs, rfl⟩ := hF
      have ha' : a ∈ borel C q := hB.negative_le (negPart_le _ _ ha)
      have hb'' : b' ∈ borel C q := hB.negative_le (negPart_le _ _ hb')
      have hψ : ∀ t, psi (toLoop C q) p t ∈ borel C q := fun t => by
        rcases lt_or_ge t 0 with ht | ht
        · rw [psi_eq_zero p ht]; exact zero_mem _
        · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht
          exact mul_mem (hB.phi_mem p m) (toLoop_k_mem (-1) p)
      refine ⟨fun r => mul_mem (mul_mem ha' (hψ _)) hb'', ?_⟩
      set z := Borel.k C q (-1) p • (⟨b', hb''⟩ : borel C q) • cK • v
      have hz : z ∈ Borel.weightSpace C q V (lowerWeight C q ω β₂) := by
        have h1 := smul_mem_weightSpace (b := (⟨b', hb''⟩ : borel C q))
          (negPart_le_adWeight β₂ n₂ hb') ((Borel.weightSpace C q V ω).smul_mem cK hω)
        have h2 := smul_mem_weightSpace (b := Borel.k C q (-1) p)
          (cartanPos_le_adWeight ((Subalgebra.mem_toSubmodule _).2 (map_k_mem_cartanPos (-1) p))) h1
        rwa [show rootShift C q (0 : I → ℤ) = 1 from
          funext fun i => by simp [rootShift, C.toWeight_zero], mul_one] at h2
      have hle : β₂ ≤ β := by rw [← hβ]; exact le_add_right le_add_self
      have hne : β₂ ≠ β := fun h => by
        have := congrFun (h.trans hβ.symm) p
        simp at this
        omega
      have hann := aeval_X_pow_mul_of_shift
        (aeval_lowerPoly hB hle hne (hrec β₂ hle hne) p hz) (N := ∑ i, β i) hs
        (g := fun r => (⟨psi (toLoop C q) p (r + s), hψ _⟩ : borel C q) •
          (⟨b', hb''⟩ : borel C q) • cK • v)
        (fun r hr => by
          show _ = (⟨_, hB.phi_mem p _⟩ : borel C q) • Borel.k C q (-1) p • _
          rw [← mul_smul (⟨_, hB.phi_mem p _⟩ : borel C q)]
          congr 1
          refine Subtype.ext ?_
          show psi (toLoop C q) p ((r : ℤ) + s) = _
          rw [psi, kImage_inv_val]
          congr 3
          exact (Int.toNat_of_nonneg hr).symm)
      funext t
      have h := congrArg (fun f => Algebra.lsmul ℂ ℂ V (⟨a, ha'⟩ : borel C q) (f t)) hann
      simp only [← aeval_shift_comp, Pi.zero_apply, map_zero] at h
      rw [Pi.zero_apply, ← h]
      refine congrArg (fun f => aeval (shift V) P f t) (funext fun r => ?_)
      rw [Algebra.lsmul_apply, ← mul_smul, ← mul_smul]
      congr 1

variable [IsSimpleModule (borel C q) V]

include hB hC hq in
/-- **The step of the induction: finiteness.** -/
theorem finite_weightSpace_step (hv : IsHighestVector C q Ψ v)
    (hω : v ∈ Borel.weightSpace C q V ω) (h0 : v ≠ 0) {β : I → ℕ} (hβ : β ≠ 0)
    (hrec : ∀ γ ≤ β, γ ≠ β → PhiRecurrent C q hB V (lowerWeight C q ω γ))
    (hfin : ∀ γ ≤ β, γ ≠ β → Module.Finite ℂ (Borel.weightSpace C q V (lowerWeight C q ω γ))) :
    Module.Finite ℂ (Borel.weightSpace C q V (lowerWeight C q ω β)) := by
  have hgen := IsSimpleModule.span_singleton_eq_top (borel C q) h0
  set P := X ^ (∑ i, β i) * lowerPoly hB V ω β
  set W := Borel.weightSpace C q V (lowerWeight C q ω β)
  set U : I → Submodule ℂ V := fun p =>
    Borel.weightSpace C q V (lowerWeight C q ω β * rootShift C q (Pi.single p 1))
  have hU : ∀ p, Module.Finite ℂ (U p) := fun p => by
    by_cases hp : U p = ⊥
    · rw [hp]; infer_instance
    obtain ⟨γ, hγ, hγ'⟩ := exists_eq_of_raise_ne_bot hB hC hq hv hω hgen hp
    show Module.Finite ℂ (Borel.weightSpace C q V _)
    rw [hγ']
    refine hfin γ (hγ ▸ le_self_add) fun h => ?_
    rw [← h] at hγ
    simpa using congrFun hγ p
  have hmap : ∀ (p : I) (r : ℕ), ∀ u ∈ W, (⟨_, hB.x_mem p r⟩ : borel C q) • u ∈ U p :=
    fun p r u hu => by
      refine smul_mem_weightSpace (μ := Pi.single p 1) ?_ hu
      simpa using map_x_mem_adWeight (toLoop C q) 1 p (r : ℤ)
  let G : W →ₗ[ℂ] (∀ p : I, Fin P.natDegree → U p) := LinearMap.pi fun p => LinearMap.pi fun r =>
    LinearMap.codRestrict (U p)
      ((Algebra.lsmul ℂ ℂ V (⟨_, hB.x_mem p r⟩ : borel C q)).comp W.subtype)
      fun u => hmap p r u u.2
  have hG : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun u hu => Subtype.ext ?_
    refine eq_zero_of_x_smul_eq_zero hB hC hq hv hω h0 hβ u.2 fun p r _ => ?_
    exact congrFun (eq_zero_of_initial (mul_ne_zero (pow_ne_zero _ X_ne_zero) (lowerPoly_ne_zero hB
        β))
      (aeval_x_smul hB hC hq hv hω hgen hrec p u.2)
      fun t ht => congrArg Subtype.val (congrFun (congrFun hu p) ⟨t, ht⟩)) r
  exact FiniteDimensional.of_injective G hG

include hB hC hq in
/-- **The step of the induction: recurrence.** -/
theorem phiRecurrent_step (hv : IsHighestVector C q Ψ v)
    (hω : v ∈ Borel.weightSpace C q V ω) (h0 : v ≠ 0) {β : I → ℕ} (hβ : β ≠ 0)
    (hrec : ∀ γ ≤ β, γ ≠ β → PhiRecurrent C q hB V (lowerWeight C q ω γ))
    (hfinβ : Module.Finite ℂ (Borel.weightSpace C q V (lowerWeight C q ω β))) :
    PhiRecurrent C q hB V (lowerWeight C q ω β) := by
  intro i
  have hπ := toLoop_cHalf_one C q
  have hgen := IsSimpleModule.span_singleton_eq_top (borel C q) h0
  set P := X ^ (∑ i, β i) * lowerPoly hB V ω β
  set W := Borel.weightSpace C q V (lowerWeight C q ω β)
  have hphiW : ∀ n, ∀ u ∈ W, Algebra.lsmul ℂ ℂ V (⟨_, hB.phi_mem i n⟩ : borel C q) u ∈ W :=
    fun n u hu => by
      have h := smul_mem_weightSpace (b := (⟨_, hB.phi_mem i n⟩ : borel C q)) (μ := 0) ?_ hu
      · rwa [show rootShift C q (0 : I → ℤ) = 1 from
          funext fun l => by simp [rootShift, C.toWeight_zero], mul_one] at h
      rw [mem_adWeight]
      intro l
      rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val,
        ← phi_zero 1 l]
      exact map_phi_comm hπ _ _ _ _ _ _
  let E : ℕ → End ℂ W := fun n => (Algebra.lsmul ℂ ℂ V (⟨_, hB.phi_mem i n⟩ : borel C q)).restrict
    (hphiW n)
  set c : I → ℂ := fun p => ((qPow C q i ^ C.cartan i p : ℂˣ) : ℂ)
  set xs : I → ℕ → (W →ₗ[ℂ] V) := fun p r =>
    (Algebra.lsmul ℂ ℂ V (⟨_, hB.x_mem p r⟩ : borel C q)).comp W.subtype
  let G : W →ₗ[ℂ] (I → Fin P.natDegree → V) :=
    LinearMap.pi fun p => LinearMap.pi fun r => c p • xs p r
  let G' : W →ₗ[ℂ] (I → Fin P.natDegree → V) :=
    LinearMap.pi fun p => LinearMap.pi fun r => xs p (r + 1)
  have hG : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun u hu => Subtype.ext ?_
    refine eq_zero_of_x_smul_eq_zero hB hC hq hv hω h0 hβ u.2 fun p r _ => ?_
    refine congrFun (eq_zero_of_initial (mul_ne_zero (pow_ne_zero _ X_ne_zero) (lowerPoly_ne_zero hB
        β))
      (aeval_x_smul hB hC hq hv hω hgen hrec p u.2) fun t ht => ?_) r
    exact (smul_eq_zero.1 (congrFun (congrFun hu p) ⟨t, ht⟩)).resolve_left (Units.ne_zero _)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective G (LinearMap.ker_eq_bot.2 hG)
  let R₀ : ℕ → (W →ₗ[ℂ] (I → Fin P.natDegree → V)) := fun n => LinearMap.pi fun p =>
    LinearMap.pi fun r =>
      (Algebra.lsmul ℂ ℂ V (⟨_, hB.phi_mem i (n + 1)⟩ : borel C q)).comp (xs p r) -
        c p • (Algebra.lsmul ℂ ℂ V (⟨_, hB.phi_mem i n⟩ : borel C q)).comp (xs p (r + 1))
  have hstep : ∀ n, E (n + 1) = L.comp G' * E n + L.comp (R₀ n) := by
    intro n
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.add_apply, End.mul_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
    conv_lhs => rw [← LinearMap.id_apply (R := ℂ) (E (n + 1) u), ← hL, LinearMap.comp_apply]
    congr 1
    funext p r
    have hex : (⟨_, hB.phi_mem i (n + 1)⟩ : borel C q) * ⟨_, hB.x_mem p r⟩ -
        c p • ((⟨_, hB.phi_mem i n⟩ : borel C q) * ⟨_, hB.x_mem p ((r : ℕ) + 1)⟩) =
        c p • ((⟨_, hB.x_mem p r⟩ : borel C q) * ⟨_, hB.phi_mem i (n + 1)⟩) -
          (⟨_, hB.x_mem p ((r : ℕ) + 1)⟩ : borel C q) * ⟨_, hB.phi_mem i n⟩ := by
      refine Subtype.ext ?_
      have h := map_phi_exchange hπ 1 i p (n : ℤ) ((r : ℕ) : ℤ)
      simpa [c] using h
    have h := congrArg (· • (u : V)) hex
    simp only [sub_smul, smul_assoc, mul_smul] at h
    show c p • (⟨_, hB.x_mem p r⟩ : borel C q) • (⟨_, hB.phi_mem i (n + 1)⟩ : borel C q) • (u : V) =
      (⟨_, hB.x_mem p ((r : ℕ) + 1)⟩ : borel C q) • (⟨_, hB.phi_mem i n⟩ : borel C q) • (u : V) +
        ((⟨_, hB.phi_mem i (n + 1)⟩ : borel C q) • (⟨_, hB.x_mem p r⟩ : borel C q) • (u : V) -
          c p • (⟨_, hB.phi_mem i n⟩ : borel C q) • (⟨_, hB.x_mem p ((r : ℕ) + 1)⟩ : borel C q) •
              (u : V))
    rw [h, add_sub_cancel]
  have hker : ∀ (u : W) (p : I) (r : ℕ) (d : ℕ),
      aeval (shift V) (lowerPoly hB V ω β)
        (fun n => (⟨_, hB.phi_mem i (n + d)⟩ : borel C q) • xs p r u) = 0 := by
    intro u p r d
    by_cases hz : xs p r u = 0
    · simp only [hz, smul_zero]
      exact map_zero _
    have hmem : xs p r u ∈
        Borel.weightSpace C q V (lowerWeight C q ω β * rootShift C q (Pi.single p 1)) := by
      refine smul_mem_weightSpace (μ := Pi.single p 1) ?_ u.2
      simpa using map_x_mem_adWeight (toLoop C q) 1 p (r : ℤ)
    obtain ⟨γ, hγ, hγ'⟩ := exists_eq_of_raise_ne_bot hB hC hq hv hω hgen
      fun h => hz ((Submodule.mem_bot ℂ).1 (h ▸ hmem))
    have hne : γ ≠ β := fun h => by
      rw [← h] at hγ
      simpa using congrFun hγ p
    have hann := aeval_lowerPoly hB (hγ ▸ le_self_add : γ ≤ β) hne
      (hrec γ (hγ ▸ le_self_add) hne) i (u := xs p r u) (by rw [← hγ']; exact hmem)
    funext t
    have h := congrFun hann (t + d)
    rw [aeval_shift_apply, Pi.zero_apply] at h ⊢
    simpa [Polynomial.sum_def, add_right_comm t _ d] using h
  have hR : aeval (shift (End ℂ W)) (lowerPoly hB V ω β) (fun n => L.comp (R₀ n)) = 0 := by
    funext t
    refine LinearMap.ext fun u => ?_
    rw [Pi.zero_apply, LinearMap.zero_apply]
    rw [aeval_shift_apply]
    simp only [Polynomial.sum_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [← Finset.sum_congr rfl fun a _ => map_smul L ((lowerPoly hB V ω β).coeff a) (R₀ (t + a) u),
      ← map_sum]
    refine (congrArg L (funext fun p => funext fun r => ?_)).trans (map_zero L)
    have h1 := congrFun (hker u p r 1) t
    have h2 := congrFun (hker u p ((r : ℕ) + 1) 0) t
    rw [aeval_shift_apply, Pi.zero_apply, Polynomial.sum_def] at h1 h2
    simp only [Finset.sum_apply, Pi.smul_apply, R₀, LinearMap.pi_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, Algebra.lsmul_apply, smul_sub,
      Finset.sum_sub_distrib, Pi.zero_apply, smul_comm _ (c p)]
    rw [← Finset.smul_sum]
    simp only [add_zero] at h2
    rw [h1, h2, smul_zero, sub_zero]
  obtain ⟨r, hr, hE⟩ := exists_annihilator_of_step (L.comp G') hstep (lowerPoly_ne_zero hB β) hR
  refine ⟨r, hr, fun u hu => ?_⟩
  funext t
  have h := congrArg (fun f => ((f t : End ℂ W) ⟨u, hu⟩ : V)) hE
  rw [aeval_shift_apply, Pi.zero_apply] at *
  simpa [Polynomial.sum_def, E] using h

include hB hC hq in
/-- **Finite weight spaces.** -/
theorem finite_weightSpace_lower (hv : IsHighestVector C q Ψ v)
    (hω : v ∈ Borel.weightSpace C q V ω) (h0 : v ≠ 0) (hΨ : Borel.IsRationalLWeight Ψ)
    (β : I → ℕ) :
    Module.Finite ℂ (Borel.weightSpace C q V (lowerWeight C q ω β)) ∧
      PhiRecurrent C q hB V (lowerWeight C q ω β) := by
  induction hn : ∑ i, β i using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  rcases eq_or_ne β 0 with rfl | hβ
  · have hW := hv.mem_negWeight hB hC hq hω (IsSimpleModule.span_singleton_eq_top (borel C q) h0) 0
    have : Module.Finite ℂ (Borel.weightSpace C q V (lowerWeight C q ω 0)) :=
      Submodule.finiteDimensional_of_le (hW.le.trans (negWeight_zero_le v))
    refine ⟨this, fun i => ?_⟩
    obtain ⟨p, hp, hann⟩ := (exists_annihilator_coeff_iff (Ψ i)).2 (hΨ i).2
    refine ⟨p, hp, fun u hu => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ((hW.le.trans (negWeight_zero_le v)) hu)
    funext t
    have h := congrArg (fun f => LinearMap.toSpanSingleton ℂ V (c • v) (f t)) hann
    simp only [← aeval_shift_comp, Pi.zero_apply, map_zero] at h
    rw [Pi.zero_apply, ← h]
    refine congrArg (fun f => aeval (shift V) p f t) (funext fun m => ?_)
    rw [smul_comm _ c, hv.2 i m _, LinearMap.toSpanSingleton_apply, smul_comm]
  have hlt : ∀ γ ≤ β, γ ≠ β → ∑ i, γ i < n := fun γ hle hne => by
    rw [← hn]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    exact Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) hj⟩
  have hrec : ∀ γ ≤ β, γ ≠ β → PhiRecurrent C q hB V (lowerWeight C q ω γ) :=
    fun γ hle hne => (ih _ (hlt γ hle hne) γ rfl).2
  have hfin := finite_weightSpace_step hB hC hq hv hω h0 hβ hrec
    fun γ hle hne => (ih _ (hlt γ hle hne) γ rfl).1
  exact ⟨hfin, phiRecurrent_step hB hC hq hv hω h0 hβ hrec hfin⟩

include hB hC hq in
/-- **A simple module of rational highest ℓ-weight lies in category `O`.** -/
theorem isCategoryO_of_isRational (hv : IsHighestVector C q Ψ v) (h0 : v ≠ 0)
    (hΨ : Borel.IsRationalLWeight Ψ) : Borel.IsCategoryO C q V := by
  set ω : I → ℂˣ := fun i => Units.mk0 _ (hv.constantCoeff_ne_zero hB h0 i)
  have hω := hv.mem_weightSpace hB (ω := ω) fun i => rfl
  have hgen := IsSimpleModule.span_singleton_eq_top (borel C q) h0
  refine ⟨iSup_weightSpace_eq_top hB hq hv hω hgen, fun χ => ?_, {ω}, fun χ hχ => ?_⟩
  · by_cases hχ : Borel.weightSpace C q V χ = ⊥
    · rw [hχ]; infer_instance
    obtain ⟨β, rfl⟩ := exists_eq_lowerWeight hB hq hv hω hgen hχ
    exact (finite_weightSpace_lower hB hC hq hv hω h0 hΨ β).1
  · obtain ⟨β, rfl⟩ := exists_eq_lowerWeight hB hq hv hω hgen hχ
    exact ⟨ω, Finset.mem_singleton_self ω, β, lowerWeight_eq_prod ω β⟩

end QuantumGroup.QuantumAffine.CategoryO
