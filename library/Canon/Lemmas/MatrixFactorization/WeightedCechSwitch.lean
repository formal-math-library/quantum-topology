/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCech

/-!
# Exchanging the factors of a square of the differential

Let a module with weights have a differential with `d * d = x * u` for commuting injective maps
`x` and `u` that commute with `d`, of which `x` changes the weights by a character `w`.  Then the
differential squares to zero modulo the image of `x` and modulo that of `u`, and the Čech
complexes of the two quotients have the same homology, shifted in weight by `δ⁻¹ w⁻¹`: a cycle
modulo `x` lifts to `n` with `T n = x m` for the differential `T` of the cover, and `m` is a cycle
modulo `u`.  As `T m = u n`, the two quotients play the same part.

## Main results

* `LocalizedCech.WeightedModule.nonempty_homology_switch`: the two homologies are isomorphic.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech

namespace WeightedModule

variable {ι : Type} [LinearOrder ι] {Γ : Type*} [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}
  {M M' MA MB : WeightedModule χ δ}

/-- A map changes the weights by a character. -/
def ShiftsWeights (f : M.carrier →ₗ[MvPolynomial ι ℂ] M'.carrier) (w : Γ →* ℂˣ) : Prop :=
  ∀ s m, M'.action s (f m) = (w s : ℂ) • f (M.action s m)

variable {f : M.carrier →ₗ[MvPolynomial ι ℂ] M'.carrier} {w c : Γ →* ℂˣ}

omit [LinearOrder ι] in
theorem ShiftsWeights.map_mem (hf : ShiftsWeights f w) {m : M.carrier}
    (hm : m ∈ M.weightSpace c) : f m ∈ M'.weightSpace (c * w) := fun s => by
  rw [hf s m, M.mem_weightSpace.1 hm s, LinearMap.map_smul_of_tower, smul_smul]
  exact congrArg (· • f m) (mul_comm _ _)

omit [LinearOrder ι] in
theorem ShiftsWeights.mem_of_map_mem (hf : ShiftsWeights f w) (hinj : Function.Injective f)
    {m : M.carrier} (hm : f m ∈ M'.weightSpace (c * w)) : m ∈ M.weightSpace c := fun s => by
  refine hinj (smul_right_injective _ (w s).ne_zero ?_)
  show (w s : ℂ) • f (M.action s m) = (w s : ℂ) • f ((c s : ℂ) • m)
  rw [← hf s m, M'.mem_weightSpace.1 hm s, LinearMap.map_smul_of_tower, smul_smul]
  exact congrArg (· • f m) (mul_comm _ _)

theorem ShiftsWeights.cochainMap_mem_graded (hf : ShiftsWeights f w) {I : Finset ι}
    {z : M.Cochain} (hz : z ∈ M.graded I c) : cochainMap f z ∈ M'.graded I (c * w) := by
  refine ⟨fun J hJ => by rw [cochainMap_apply, hz.1 J hJ, map_zero], fun J => ?_⟩
  obtain ⟨k, m, hm, hk⟩ := hz.2 J
  refine ⟨k, f m, M'.weightSpace_congr (fun s => ?_) (hf.map_mem hm), ?_⟩
  · simp [mul_comm, mul_assoc]
  · rw [cochainMap_apply, ← map_smul, hk, localMap_toLocal]

omit [LinearOrder ι] in
theorem cochainMap_injective (hinj : Function.Injective f) :
    Function.Injective (cochainMap f) := fun _ _ h => funext fun J =>
  IsLocalizedModule.map_injective (Submonoid.powers (indexProd J)) (M.toLocal J) (M'.toLocal J) f
    hinj (congrFun h J)

/-- A surjection that shifts the weights by a character is surjective on the cochains of every
weight. -/
theorem ShiftsWeights.exists_cochainMap_eq (hf : ShiftsWeights f w)
    (hsurj : Function.Surjective f) {I : Finset ι} {y : M'.Cochain}
    (hy : y ∈ M'.graded I (c * w)) : ∃ z ∈ M.graded I c, cochainMap f z = y := by
  have hint : IntertwinesUpTo M.action M'.action w (f.restrictScalars ℂ) := hf
  have h : ∀ J, ∃ z : M.Local J, z ∈ M.localWeight J (c * δ ^ J.card) ∧
      (J ∉ cover I → z = 0) ∧
      IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (M'.toLocal J) f z =
        y J := by
    intro J
    by_cases hJ : J ∈ cover I
    swap
    · exact ⟨0, Submodule.zero_mem _, fun _ => rfl, by rw [map_zero, hy.1 J hJ]⟩
    obtain ⟨k, m', hm', hk⟩ := hy.2 J
    obtain ⟨m, rfl⟩ := hsurj m'
    set p := weightProjection M.iSup_weightVectors
      (toCharacter (c * δ ^ J.card * weightProd χ J ^ k)) m
    have hfp : f p = f m := by
      refine (hint.map_weightProjection M.iSup_weightVectors M'.iSup_weightVectors _ m).trans ?_
      refine weightProjection_of_mem M'.iSup_weightVectors fun s => ?_
      refine (hm' s).trans (congrArg (· • f m) ?_)
      simp [mul_comm, mul_assoc]
    obtain ⟨z, hz⟩ := M.exists_smul_pow_eq J k p
    exact ⟨z, ⟨k, p, weightProjection_mem _ _ _, hz⟩, fun h => absurd hJ h,
      M'.smul_pow_injective J k (by
        simp only; rw [← map_smul, hz, localMap_toLocal, hfp, hk])⟩
  choose z hz hz0 hzy using h
  exact ⟨z, ⟨hz0, hz⟩, funext hzy⟩

/-- A surjection that keeps the action is surjective on the cochains of every weight. -/
theorem exists_cochainMap_eq_of_surjective (hf : ∀ s m, M'.action s (f m) = f (M.action s m))
    (hsurj : Function.Surjective f) {I : Finset ι} {y : M'.Cochain} (hy : y ∈ M'.graded I c) :
    ∃ z ∈ M.graded I c, cochainMap f z = y :=
  ShiftsWeights.exists_cochainMap_eq (w := 1) (fun s m => (hf s m).trans (one_smul ℂ _).symm)
    hsurj ((congrArg (y ∈ M'.graded I ·) (mul_one c)).mpr hy)

variable {x u : Module.End (MvPolynomial ι ℂ) M.carrier}
  {rA : M.carrier →ₗ[MvPolynomial ι ℂ] MA.carrier}
  {rB : M.carrier →ₗ[MvPolynomial ι ℂ] MB.carrier}

/-- A cochain of a weight that dies modulo the image of an injective map comes from one of the
weight shifted back. -/
theorem exists_cochainMap_eq_of_mem_ker {g : M'.carrier →ₗ[MvPolynomial ι ℂ] M.carrier}
    (hx : ShiftsWeights g w) (hxinj : Function.Injective g)
    (hker : LinearMap.ker rA = LinearMap.range g) {I : Finset ι}
    {z : M.Cochain} (hz : z ∈ M.graded I (c * w)) (h0 : cochainMap rA z = 0) :
    ∃ y ∈ M'.graded I c, cochainMap g y = z := by
  have h : ∀ J, ∃ y : M'.Local J, y ∈ M'.localWeight J (c * δ ^ J.card) ∧
      (J ∉ cover I → y = 0) ∧
      IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M'.toLocal J) (M.toLocal J) g y =
        z J := by
    intro J
    by_cases hJ : J ∈ cover I
    swap
    · exact ⟨0, Submodule.zero_mem _, fun _ => rfl, by rw [map_zero, hz.1 J hJ]⟩
    obtain ⟨k, m, hm, hk⟩ := hz.2 J
    have hrm : MA.toLocal J (rA m) = 0 := by
      rw [← localMap_toLocal rA J m, ← hk, map_smul, ← cochainMap_apply, h0, Pi.zero_apply,
        smul_zero]
    obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (indexProd J))
      (MA.toLocal J)).1 hrm
    have hmem : indexProd J ^ l • m ∈ LinearMap.range g := by
      rw [← hker, LinearMap.mem_ker, map_smul]
      exact hl
    obtain ⟨n, hn⟩ := hmem
    have hxn : g n ∈ M.weightSpace (c * δ ^ J.card * weightProd χ J ^ (k + l) * w) := by
      rw [hn]
      exact M.weightSpace_congr (fun s => by simp [pow_add, mul_assoc, mul_comm])
        (M.smul_pow_mem_weightSpace J l hm)
    obtain ⟨y, hy⟩ := M'.exists_smul_pow_eq J (k + l) n
    refine ⟨y, ⟨k + l, n, hx.mem_of_map_mem hxinj hxn, hy⟩, fun h => absurd hJ h,
      M.smul_pow_injective J (k + l) ?_⟩
    simp only
    rw [← map_smul, hy, localMap_toLocal, hn, map_smul, ← hk, smul_smul, ← pow_add, add_comm l]
  choose y hy hy0 hyz using h
  exact ⟨y, ⟨hy0, hy⟩, funext hyz⟩

/-- The differential of the cover squares to the localization of the square of the differential. -/
theorem coverDifferential_coverDifferential (hsq : M.differential * M.differential = x * u)
    {I : Finset ι} {z : M.Cochain} (hz : ∀ J ∉ cover I, z J = 0) :
    M.coverDifferential I (M.coverDifferential I z) = cochainMap x (cochainMap u z) := by
  funext J
  by_cases hJ : J ∈ cover I
  · rw [coverDifferential_apply, proj_apply_of_mem hJ, coverDifferential_apply,
      differential_proj_differential_apply _ _ _ (ordConnected_cover I) hz hJ, hsq, localEnd_mul]
    rfl
  · rw [coverDifferential_apply, proj_apply_of_notMem hJ, cochainMap_apply, cochainMap_apply,
      hz J hJ, map_zero, map_zero]

/-- The data of the exchange: the square of the differential is `x * u`, both injective and
commuting with the differential and with each other, `x` changes the weights by `w` and `u` by
`w'`, and the images of `x` and `u` are the kernels of the surjections `rA` and `rB`. -/
structure IsSwitch (x u : Module.End (MvPolynomial ι ℂ) M.carrier)
    (rA : M.carrier →ₗ[MvPolynomial ι ℂ] MA.carrier)
    (rB : M.carrier →ₗ[MvPolynomial ι ℂ] MB.carrier) (w w' : Γ →* ℂˣ) : Prop where
  injective : Function.Injective x ∧ Function.Injective u
  comm : x * u = u * x
  comm_differential : x * M.differential = M.differential * x ∧
    u * M.differential = M.differential * u
  sq : M.differential * M.differential = x * u
  shift : ShiftsWeights (M' := M) x w ∧ ShiftsWeights (M' := M) u w'
  surjective : Function.Surjective rA ∧ Function.Surjective rB
  action : (∀ s m, MA.action s (rA m) = rA (M.action s m)) ∧
    ∀ s m, MB.action s (rB m) = rB (M.action s m)
  differential : (∀ m, rA (M.differential m) = MA.differential (rA m)) ∧
    ∀ m, rB (M.differential m) = MB.differential (rB m)
  ker : LinearMap.ker rA = LinearMap.range x ∧ LinearMap.ker rB = LinearMap.range u

variable {w' : Γ →* ℂˣ} {I : Finset ι}

omit [LinearOrder ι] in
/-- The hypotheses are symmetric in the two factors. -/
theorem IsSwitch.symm (h : IsSwitch x u rA rB w w') : IsSwitch u x rB rA w' w where
  injective := h.injective.symm
  comm := h.comm.symm
  comm_differential := h.comm_differential.symm
  sq := h.sq.trans h.comm
  shift := h.shift.symm
  surjective := h.surjective.symm
  action := h.action.symm
  differential := h.differential.symm
  ker := h.ker.symm

/-- The pairs `(n, m)` of weights `c` and `e` with `T n = x m`. -/
def switchPairs (x : Module.End (MvPolynomial ι ℂ) M.carrier) (I : Finset ι) (c e : Γ →* ℂˣ) :
    Submodule ℂ (M.Cochain × M.Cochain) :=
  (M.graded I c).prod (M.graded I e) ⊓ LinearMap.ker
    (M.coverDifferential I ∘ₗ LinearMap.fst ℂ _ _ -
      (cochainMap x).restrictScalars ℂ ∘ₗ LinearMap.snd ℂ _ _)

theorem mem_switchPairs {e : Γ →* ℂˣ} {p : M.Cochain × M.Cochain} :
    p ∈ switchPairs x I c e ↔ (p.1 ∈ M.graded I c ∧ p.2 ∈ M.graded I e) ∧
      M.coverDifferential I p.1 = cochainMap x p.2 := by
  simp [switchPairs, sub_eq_zero]

theorem IsSwitch.coverDifferential_comm (h : IsSwitch x u rA rB w w') (z : M.Cochain) :
    cochainMap x (M.coverDifferential I z) = M.coverDifferential I (cochainMap x z) :=
  cochainMap_coverDifferential (fun m => LinearMap.congr_fun h.comm_differential.1 m) I z

omit [LinearOrder ι] in
theorem cochainMap_comp_eq_zero (hker : LinearMap.ker rA = LinearMap.range x) (z : M.Cochain) :
    cochainMap rA (cochainMap x z) = 0 := by
  funext J
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (indexProd J)) (M.toLocal J)
    (j := IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (MA.toLocal J) rA ∘ₗ
      IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (M.toLocal J) x)
    (k := 0) (fun y => IsLocalizedModule.map_units (MA.toLocal J) y)
    (LinearMap.ext fun m => ?_)) (z J)
  have hm : x m ∈ LinearMap.ker rA := hker ▸ LinearMap.mem_range_self x m
  show IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (MA.toLocal J) rA
    (IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (M.toLocal J) x
      (M.toLocal J m)) = 0
  rw [localMap_toLocal, localMap_toLocal, LinearMap.mem_ker.1 hm, map_zero]

variable {e : Γ →* ℂˣ}

/-- The two equations of a pair imply each other. -/
theorem IsSwitch.swap_mem (h : IsSwitch x u rA rB w w') {p : M.Cochain × M.Cochain}
    (hp : p ∈ switchPairs x I c e) : p.swap ∈ switchPairs u I e c := by
  obtain ⟨⟨hn, hm⟩, hT⟩ := mem_switchPairs.1 hp
  refine mem_switchPairs.2 ⟨⟨hm, hn⟩, cochainMap_injective h.injective.1 ?_⟩
  rw [h.coverDifferential_comm, Prod.fst_swap, Prod.snd_swap, ← hT,
    coverDifferential_coverDifferential h.sq hn.1]

/-- A pair gives a cycle modulo `x`. -/
theorem IsSwitch.cochainMap_fst_mem (h : IsSwitch x u rA rB w w') {p : M.Cochain × M.Cochain}
    (hp : p ∈ switchPairs x I c e) : cochainMap rA p.1 ∈ MA.cycles I c := by
  obtain ⟨⟨hn, _⟩, hT⟩ := mem_switchPairs.1 hp
  refine ⟨?_, LinearMap.mem_ker.2 ?_⟩
  · have := ShiftsWeights.cochainMap_mem_graded (f := rA) (w := 1)
      (fun s m => by rw [h.action.1 s m]; exact (one_smul ℂ _).symm) hn
    exact (congrArg (_ ∈ MA.graded I ·) (mul_one c)).mp this
  · rw [← cochainMap_coverDifferential h.differential.1, hT, cochainMap_comp_eq_zero h.ker.1]

/-- The class modulo `x` of a pair. -/
def IsSwitch.toHomology (h : IsSwitch x u rA rB w w') :
    switchPairs x I c e →ₗ[ℂ] MA.Homology I c :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict (MA.cycles I c)
    ((cochainMap rA).restrictScalars ℂ ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ (switchPairs x I c e).subtype)
    fun p => h.cochainMap_fst_mem p.2

theorem IsSwitch.toHomology_eq_zero (h : IsSwitch x u rA rB w w') (p : switchPairs x I c e) :
    h.toHomology p = 0 ↔ cochainMap rA p.1.1 ∈ MA.boundaries I c := by
  rw [show h.toHomology p = MA.homologyClass
    ⟨cochainMap rA p.1.1, h.cochainMap_fst_mem p.2⟩ from rfl, Submodule.Quotient.mk_eq_zero]
  rfl

/-- The swap of the pairs. -/
def IsSwitch.swapPairs (h : IsSwitch x u rA rB w w') :
    switchPairs x I c e →ₗ[ℂ] switchPairs u I e c :=
  LinearMap.codRestrict _
    ((LinearEquiv.prodComm ℂ M.Cochain M.Cochain).toLinearMap ∘ₗ (switchPairs x I c e).subtype)
    fun p => h.swap_mem p.2

theorem IsSwitch.toHomology_surjective (h : IsSwitch x u rA rB w w') (he : e * δ * w = c) :
    Function.Surjective (h.toHomology (I := I) (c := c) (e := e)) := by
  intro a
  induction a using Submodule.Quotient.induction_on with
  | _ y =>
    obtain ⟨n, hn, hny⟩ := exists_cochainMap_eq_of_surjective h.action.1 h.surjective.1 y.2.1
    have hn' : n ∈ M.graded I (e * w * δ) :=
      (congrArg (n ∈ M.graded I ·) ((mul_right_comm e w δ).trans he)).mpr hn
    obtain ⟨m, hm, hmn⟩ := exists_cochainMap_eq_of_mem_ker h.shift.1 h.injective.1 h.ker.1
      (M.coverDifferential_mem_graded I hn') (by
        rw [cochainMap_coverDifferential h.differential.1, hny]
        exact LinearMap.mem_ker.1 y.2.2)
    exact ⟨⟨(n, m), mem_switchPairs.2 ⟨⟨hn, hm⟩, hmn.symm⟩⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext hny)⟩

theorem IsSwitch.ker_toHomology_le (h : IsSwitch x u rA rB w w') (he : e * δ * w = c) :
    LinearMap.ker (h.toHomology (I := I) (c := c) (e := e)) ≤
      LinearMap.ker (h.symm.toHomology.comp h.swapPairs) := by
  intro p hp
  obtain ⟨⟨hn, hm⟩, hT⟩ := mem_switchPairs.1 p.2
  obtain ⟨y, hy, hy'⟩ := (h.toHomology_eq_zero p).1 (LinearMap.mem_ker.1 hp)
  obtain ⟨a, ha, rfl⟩ := exists_cochainMap_eq_of_surjective h.action.1 h.surjective.1 hy
  have hTy : MA.coverDifferential I (cochainMap rA a) = cochainMap rA p.1.1 := hy'
  obtain ⟨b, hb, hb'⟩ := exists_cochainMap_eq_of_mem_ker h.shift.1 h.injective.1 h.ker.1
    (z := p.1.1 - M.coverDifferential I a) (c := e * δ) (by
      rw [he]
      exact sub_mem hn (M.coverDifferential_mem_graded I ha))
    (by rw [map_sub, cochainMap_coverDifferential h.differential.1, hTy, sub_self])
  rw [LinearMap.mem_ker, LinearMap.comp_apply, h.symm.toHomology_eq_zero]
  refine ⟨cochainMap rB b, ?_, ?_⟩
  · have := ShiftsWeights.cochainMap_mem_graded (f := rB) (w := 1)
      (fun s m => by rw [h.action.2 s m]; exact (one_smul ℂ _).symm) hb
    exact (congrArg (_ ∈ MB.graded I ·) (mul_one (e * δ))).mp this
  show MB.coverDifferential I (cochainMap rB b) = cochainMap rB p.1.2
  rw [← cochainMap_coverDifferential h.differential.2]
  have hmb : p.1.2 = cochainMap u a + M.coverDifferential I b := by
    refine cochainMap_injective h.injective.1 ?_
    rw [map_add, h.coverDifferential_comm, hb', map_sub, ← hT,
      coverDifferential_coverDifferential h.sq ha.1, add_sub_cancel]
  rw [hmb, map_add, cochainMap_comp_eq_zero h.ker.2, zero_add]

/-- **Exchange of the factors.**  When `d * d = x * u`, the Čech homologies of the quotients by
the images of `x` and of `u` agree after a shift of the weight by `δ⁻¹ w⁻¹`, `w` the weight of
`x`. -/
theorem nonempty_homology_switch (hxinj : Function.Injective x) (huinj : Function.Injective u)
    (hcomm : x * u = u * x) (hxd : x * M.differential = M.differential * x)
    (hud : u * M.differential = M.differential * u)
    (hsq : M.differential * M.differential = x * u)
    (hx : ∀ s m, M.action s (x m) = (w s : ℂ) • x (M.action s m))
    (hrA : Function.Surjective rA) (hrB : Function.Surjective rB)
    (hactA : ∀ s m, MA.action s (rA m) = rA (M.action s m))
    (hactB : ∀ s m, MB.action s (rB m) = rB (M.action s m))
    (hdA : ∀ m, rA (M.differential m) = MA.differential (rA m))
    (hdB : ∀ m, rB (M.differential m) = MB.differential (rB m))
    (hkA : LinearMap.ker rA = LinearMap.range x) (hkB : LinearMap.ker rB = LinearMap.range u)
    (I : Finset ι) (c : Γ →* ℂˣ) :
    Nonempty (MA.Homology I c ≃ₗ[ℂ] MB.Homology I (c * δ⁻¹ * w⁻¹)) := by
  have hu : ShiftsWeights (M' := M) u (w⁻¹ * δ⁻¹ * δ⁻¹) := fun s m => by
    refine hxinj (smul_right_injective _ (mul_ne_zero (mul_ne_zero (w s).ne_zero (δ s).ne_zero)
      (δ s).ne_zero) ?_)
    have hdd : ∀ a, x (u a) = M.differential (M.differential a) := fun a => by
      rw [← Module.End.mul_apply, ← hsq, Module.End.mul_apply]
    show ((w s : ℂ) * δ s * δ s) • x (M.action s (u m)) =
      ((w s : ℂ) * δ s * δ s) • x ((((w⁻¹ * δ⁻¹ * δ⁻¹) s : ℂˣ) : ℂ) • u (M.action s m))
    have h1 : (w s : ℂ) • x (M.action s (u m)) = M.action s (M.differential (M.differential m)) :=
      by rw [← hdd, hx]
    have h2 : ((δ s : ℂ) * δ s) • M.action s (M.differential (M.differential m)) =
        M.differential (M.differential (M.action s m)) := by
      rw [M.differential_action s m, LinearMap.map_smul_of_tower, M.differential_action,
        smul_smul]
    rw [mul_assoc, mul_comm, ← smul_smul, h1, h2, ← hdd, LinearMap.map_smul_of_tower, smul_smul]
    refine ((congrArg (· • x (u (M.action s m))) ?_).trans (one_smul ℂ _)).symm
    simp
    field_simp
  have h : IsSwitch x u rA rB w (w⁻¹ * δ⁻¹ * δ⁻¹) :=
    ⟨⟨hxinj, huinj⟩, hcomm, ⟨hxd, hud⟩, hsq, ⟨hx, hu⟩,
      ⟨hrA, hrB⟩, ⟨hactA, hactB⟩, ⟨hdA, hdB⟩, ⟨hkA, hkB⟩⟩
  have he : c * δ⁻¹ * w⁻¹ * δ * w = c := MonoidHom.ext fun s => Units.ext <| by
    simp; field_simp
  have he' : c * δ * (w⁻¹ * δ⁻¹ * δ⁻¹) = c * δ⁻¹ * w⁻¹ := MonoidHom.ext fun s => Units.ext <| by
    simp; field_simp
  have hswap : Function.Surjective (h.swapPairs (I := I) (c := c) (e := c * δ⁻¹ * w⁻¹)) :=
    fun q => ⟨h.symm.swapPairs q, Subtype.ext (Prod.swap_swap _)⟩
  have hker : LinearMap.ker (h.toHomology (I := I) (c := c) (e := c * δ⁻¹ * w⁻¹)) =
      LinearMap.ker (h.symm.toHomology.comp h.swapPairs) := by
    refine le_antisymm (h.ker_toHomology_le he) fun p hp => ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker] at hp
    have hq := h.symm.ker_toHomology_le he' hp
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at hq
    rw [LinearMap.mem_ker, ← hq]
    exact congrArg h.toHomology (Subtype.ext (Prod.swap_swap _).symm)
  have hB : Function.Surjective (h.symm.toHomology.comp
      (h.swapPairs (I := I) (c := c) (e := c * δ⁻¹ * w⁻¹))) := by
    rw [LinearMap.coe_comp]
    exact (h.symm.toHomology_surjective he').comp hswap
  have eA := LinearMap.quotKerEquivOfSurjective
    (h.toHomology (I := I) (c := c) (e := c * δ⁻¹ * w⁻¹)) (h.toHomology_surjective he)
  have eB := LinearMap.quotKerEquivOfSurjective _ hB
  exact ⟨eA.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans eB)⟩

end WeightedModule

end LocalizedCech

end
