/-
Multiplying the form of the h-adic quantum group by a number is the same as rescaling `ħ`.
-/
import Canon.Lemmas.QuantumGroup.HadicWeightRep
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Rescaling the parameter

Let `c` be a non-zero complex number. The weight representations for the form `c B` are those for
the form `B` with `ħ` replaced by `c ħ`, so with `q = exp ħ` replaced by `q ^ c`. For `c = -1` the
quantum group is the one at `q⁻¹`.

* `QuantumGroup.HadicWeightRep.rescaled`: a representation with `ħ` replaced by `c ħ`.
* `QuantumGroup.HadicWeightRep.rescaleFunctor`: this is an equivalence of categories.
-/

open PowerSeries CategoryTheory

noncomputable section

namespace QuantumGroup.HadicWeightRep

/-- The substitution of `c ħ` for `ħ` sends `q ^ b` to `q ^ (c b)`. -/
theorem rescale_hadicPow (c b : ℂ) : rescale c (hadicPow b : ℂ⟦X⟧) = hadicPow (c * b) := by
  change rescale c (rescale b (exp ℂ)) = rescale (c * b) (exp ℂ)
  rw [rescale_rescale, mul_comm]

/-- The substitution of `c ħ` for `ħ` fixes the constants. -/
theorem rescale_C (c b : ℂ) : rescale c (C b : ℂ⟦X⟧) = C b := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

theorem rescale_rescale_inv (c : ℂˣ) (f : ℂ⟦X⟧) :
    rescale (c : ℂ) (rescale ((c⁻¹ : ℂˣ) : ℂ) f) = f := by
  rw [rescale_rescale, Units.inv_mul, rescale_one, RingHom.id_apply]

theorem rescale_inv_rescale (c : ℂˣ) (f : ℂ⟦X⟧) :
    rescale ((c⁻¹ : ℂˣ) : ℂ) (rescale (c : ℂ) f) = f := by
  rw [rescale_rescale, Units.mul_inv, rescale_one, RingHom.id_apply]

/-- The module `V` over `ℂ⟦X⟧` with the action changed by the substitution of `c⁻¹ ħ` for `ħ`. -/
def Rescaled (_ : ℂˣ) (V : Type) : Type :=
  V

section Module

variable (c : ℂˣ) {V : Type} [AddCommGroup V] [Module ℂ⟦X⟧ V]

instance : AddCommGroup (Rescaled c V) :=
  inferInstanceAs (AddCommGroup V)

instance : Module ℂ⟦X⟧ (Rescaled c V) :=
  Module.compHom V (rescale ((c⁻¹ : ℂˣ) : ℂ))

variable (V) in
/-- The module `V` as the module `Rescaled c V`. -/
def toRescaled : V →ₛₗ[rescale (c : ℂ)] Rescaled c V where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' f v := congrArg (· • v) (rescale_inv_rescale c f).symm

variable (V) in
/-- The module `Rescaled c V` as the module `V`. -/
def ofRescaled : Rescaled c V →ₛₗ[rescale ((c⁻¹ : ℂˣ) : ℂ)] V where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The endomorphisms of `V` as endomorphisms of `Rescaled c V`. -/
def rescaledEnd : Module.End ℂ⟦X⟧ V →+* Module.End ℂ⟦X⟧ (Rescaled c V) where
  toFun T :=
    { toFun := fun v => toRescaled c V (T (ofRescaled c V v))
      map_add' := fun v w => T.map_add v w
      map_smul' := fun f v => T.map_smul (rescale ((c⁻¹ : ℂˣ) : ℂ) f) v }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rescaledEnd_smul (f : ℂ⟦X⟧) (T : Module.End ℂ⟦X⟧ V) :
    rescaledEnd c (f • T) = rescale (c : ℂ) f • rescaledEnd c T :=
  LinearMap.ext fun v => (toRescaled c V).map_smulₛₗ f (T (ofRescaled c V v))

theorem rescaledEnd_qSerre (u : ℂ⟦X⟧ˣ) (n : ℕ) (S T : Module.End ℂ⟦X⟧ V) :
    rescaledEnd c (qSerre ℂ⟦X⟧ u n S T) =
      qSerre ℂ⟦X⟧ (Units.map (rescale (c : ℂ) : ℂ⟦X⟧ →* ℂ⟦X⟧) u) n (rescaledEnd c S)
        (rescaledEnd c T) := by
  simp only [qSerre, map_sum, rescaledEnd_smul, map_mul, map_pow, map_neg, map_one, map_qBinomial]

theorem free_rescaled [Module.Free ℂ⟦X⟧ V] : Module.Free ℂ⟦X⟧ (Rescaled c V) := by
  have h1 : RingHomInvPair (rescale (c : ℂ)) (rescale ((c⁻¹ : ℂˣ) : ℂ)) :=
    ⟨RingHom.ext (rescale_inv_rescale c), RingHom.ext (rescale_rescale_inv c)⟩
  have h2 : RingHomInvPair (rescale ((c⁻¹ : ℂˣ) : ℂ)) (rescale (c : ℂ)) :=
    ⟨RingHom.ext (rescale_rescale_inv c), RingHom.ext (rescale_inv_rescale c)⟩
  exact Module.Free.of_equiv (σ := rescale (c : ℂ)) (σ' := rescale ((c⁻¹ : ℂˣ) : ℂ))
    { toRescaled c V with
      invFun := ofRescaled c V
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Module

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]

/-- An element of `V` has the weight `l` in `V` exactly when it has it in `Rescaled c V`. -/
theorem toRescaled_mem_weightSpace_iff {V : Type} [AddCommGroup V] [Module ℂ⟦X⟧ V] (c : ℂˣ)
    (H : 𝔥 → Module.End ℂ⟦X⟧ V) {l : Module.Dual ℂ 𝔥} {v : V} :
    toRescaled c V v ∈ weightSpace (fun x => rescaledEnd c (H x)) l ↔ v ∈ weightSpace H l := by
  rw [mem_weightSpace, mem_weightSpace]
  refine forall_congr' fun x => ?_
  change H x v = rescale ((c⁻¹ : ℂˣ) : ℂ) (C (l x)) • v ↔ H x v = C (l x) • v
  rw [rescale_C]

variable {ι : Type*} [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
  {B B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥}
  [Fact (∀ i, α i ∈ Λ)]

omit [DecidableEq ι] in
/-- A non-zero multiple of a form with a symmetrized Cartan matrix has the same Cartan matrix. -/
theorem isCartanForm_smul [IsCartanForm B α] {c : ℂ} (hc : c ≠ 0) : IsCartanForm (c • B) α where
  isSymm := ⟨fun x y => by
    simpa only [LinearMap.smul_apply] using
      congrArg (c • ·) ((IsCartanForm.isSymm (B := B) (α := α)).eq x y)⟩
  linearIndependent := IsCartanForm.linearIndependent B
  root_self_ne_zero i := by
    simpa only [LinearMap.smul_apply] using
      smul_ne_zero hc (IsCartanForm.root_self_ne_zero (B := B) (α := α) i)
  exists_coroot i := (IsCartanForm.exists_coroot (B := B) (α := α) i).imp fun h hh γ => by
    simp only [LinearMap.smul_apply, smul_eq_mul, hh γ]
    ring
  cartan_nonpos i j hij := (IsCartanForm.cartan_nonpos (B := B) (α := α) i j hij).imp fun m hm => by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [← hm, mul_left_comm, mul_div_mul_left _ _ hc]

variable [IsCartanForm B α] [IsCartanForm B' α]

/-- The representation `M` for the form `B` with `ħ` replaced by `c ħ`, as a representation for the
form `c B`. -/
def rescaled (c : ℂˣ) (h : ∀ l m, B' l m = c * B l m) (M : HadicWeightRep Λ B α) :
    HadicWeightRep Λ B' α :=
  have hp : ∀ l m, pairing B' l m = c * pairing B l m := fun l m => by
    rw [pairing, pairing, h, h]
    ring
  have hd : ∀ i, B' (α i) (α i) / 2 = c * (B (α i) (α i) / 2) := fun i => by
    rw [h]
    ring
  have hn : ∀ i j, 2 * pairing B' (α i) (α j) / B' (α i) (α i) =
      2 * pairing B (α i) (α j) / B (α i) (α i) := fun i j => by
    rw [hp, h, mul_left_comm, mul_div_mul_left _ _ c.ne_zero]
  have : RingHomSurjective (rescale (c : ℂ) : ℂ⟦X⟧ →+* ℂ⟦X⟧) :=
    ⟨fun f => ⟨_, rescale_rescale_inv c f⟩⟩
  { M := Rescaled c M.M
    free := free_rescaled c
    finite := Module.Finite.of_surjective (toRescaled c M.M) fun v => ⟨v, rfl⟩
    H :=
      { toFun := fun x => rescaledEnd c (M.H x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun r x => by rw [map_smulₛₗ, rescaledEnd_smul, rescale_C] }
    E := fun i => rescaledEnd c (M.E i)
    F := fun i => rescaledEnd c (M.F i)
    K := fun μ => rescaledEnd c (M.K μ)
    iSup_weightSpace := by
      have h1 : (⊤ : Submodule ℂ⟦X⟧ M.M).map (toRescaled c M.M) = ⊤ := by
        rw [Submodule.map_top]
        exact LinearMap.range_eq_top.2 fun v => ⟨v, rfl⟩
      refine top_le_iff.1 ?_
      rw [← h1, ← M.iSup_weightSpace, Submodule.map_iSup]
      refine iSup_mono fun l => ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (toRescaled_mem_weightSpace_iff c M.H).2 hv
    mem_of_weightSpace_ne_bot := fun l hl => M.mem_of_weightSpace_ne_bot l fun h0 => hl <|
      (Submodule.eq_bot_iff _).2 fun v hv => (Submodule.eq_bot_iff _).1 h0 (ofRescaled c M.M v)
        ((toRescaled_mem_weightSpace_iff c M.H).1 hv)
    K_apply := fun μ l v hv => by
      have h1 := M.K_apply μ l (ofRescaled c M.M v) ((toRescaled_mem_weightSpace_iff c M.H).1 hv)
      change toRescaled c M.M (M.K μ (ofRescaled c M.M v)) = _
      rw [h1, map_smulₛₗ, rescale_hadicPow, hp]
      rfl
    lie_H_E := fun x i => by
      have h1 := congrArg (rescaledEnd c) (M.lie_H_E x i)
      rwa [map_sub, map_mul, map_mul, rescaledEnd_smul, rescale_C] at h1
    lie_H_F := fun x i => by
      have h1 := congrArg (rescaledEnd c) (M.lie_H_F x i)
      rwa [map_sub, map_mul, map_mul, map_neg, rescaledEnd_smul, rescale_C] at h1
    lie_E_F := fun i j => by
      have h1 := congrArg (rescaledEnd c) (M.lie_E_F i j)
      rw [rescaledEnd_smul, map_sub, map_sub, map_mul, map_mul, rescale_hadicPow, rescale_hadicPow,
        mul_neg, apply_ite (rescaledEnd c), map_sub, map_zero] at h1
      rw [hd]
      exact h1
    serre_E := fun i j hij n hn' => by
      have h1 := congrArg (rescaledEnd c) (M.serre_E i j hij n (hn'.trans (by rw [hn])))
      rw [rescaledEnd_qSerre, map_zero] at h1
      rw [hd]
      convert h1 using 2
      exact Units.ext (rescale_hadicPow c _).symm
    serre_F := fun i j hij n hn' => by
      have h1 := congrArg (rescaledEnd c) (M.serre_F i j hij n (hn'.trans (by rw [hn])))
      rw [rescaledEnd_qSerre, map_zero] at h1
      rw [hd]
      convert h1 using 2
      exact Units.ext (rescale_hadicPow c _).symm }

/-- The replacement of `ħ` by `c ħ`, as a functor from the weight representations for the form `B`
to those for the form `c B`. -/
def rescaleFunctor (c : ℂˣ) (h : ∀ l m, B' l m = c * B l m) :
    HadicWeightRep Λ B α ⥤ HadicWeightRep Λ B' α where
  obj := rescaled c h
  map {M N} f :=
    { hom :=
        { toFun := fun v => toRescaled c N.M (f.hom (ofRescaled c M.M v))
          map_add' := fun v w => f.hom.map_add v w
          map_smul' := fun s v => f.hom.map_smul (rescale ((c⁻¹ : ℂˣ) : ℂ) s) v }
      comm_H := fun x => LinearMap.ext fun v => LinearMap.congr_fun (f.comm_H x) v
      comm_E := fun i => LinearMap.ext fun v => LinearMap.congr_fun (f.comm_E i) v
      comm_F := fun i => LinearMap.ext fun v => LinearMap.congr_fun (f.comm_F i) v }

/-- Replacing `ħ` by `c⁻¹ ħ` and then by `c ħ` gives the representation back. -/
def rescaledInvIso (c : ℂˣ) (h : ∀ l m, B' l m = c * B l m)
    (h' : ∀ l m, B l m = (c⁻¹ : ℂˣ) * B' l m) (N : HadicWeightRep Λ B' α) :
    rescaled c h (rescaled c⁻¹ h' N) ≅ N where
  hom :=
    { hom :=
        { toFun := fun v => ofRescaled c⁻¹ N.M (ofRescaled c _ v)
          map_add' := fun _ _ => rfl
          map_smul' := fun s v => congrArg (· • ofRescaled c⁻¹ N.M (ofRescaled c _ v))
            (rescale_inv_rescale c⁻¹ s) }
      comm_H := fun _ => rfl
      comm_E := fun _ => rfl
      comm_F := fun _ => rfl }
  inv :=
    { hom :=
        { toFun := fun v => toRescaled c _ (toRescaled c⁻¹ N.M v)
          map_add' := fun _ _ => rfl
          map_smul' := fun s v => congrArg (· • v) (rescale_inv_rescale c⁻¹ s).symm }
      comm_H := fun _ => rfl
      comm_E := fun _ => rfl
      comm_F := fun _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The replacement of `ħ` by `c ħ` is an equivalence of categories. -/
theorem isEquivalence_rescaleFunctor (c : ℂˣ) (h : ∀ l m, B' l m = c * B l m) :
    (rescaleFunctor (Λ := Λ) (α := α) c h).IsEquivalence where
  faithful :=
    ⟨fun hfg => Hom.ext (LinearMap.ext fun v => LinearMap.congr_fun (congrArg Hom.hom hfg) v)⟩
  full := ⟨fun {M N} g =>
    ⟨{ hom :=
        { toFun := fun v => ofRescaled c N.M (g.hom (toRescaled c M.M v))
          map_add' := fun v w => g.hom.map_add v w
          map_smul' := fun s v =>
            (congrArg g.hom ((toRescaled c M.M).map_smulₛₗ s v)).trans
              ((g.hom.map_smul (rescale (c : ℂ) s) (toRescaled c M.M v)).trans
                (congrArg (· • ofRescaled c N.M (g.hom (toRescaled c M.M v)))
                  (rescale_inv_rescale c s))) }
       comm_H := fun x => LinearMap.ext fun v => LinearMap.congr_fun (g.comm_H x) v
       comm_E := fun i => LinearMap.ext fun v => LinearMap.congr_fun (g.comm_E i) v
       comm_F := fun i => LinearMap.ext fun v => LinearMap.congr_fun (g.comm_F i) v }, rfl⟩⟩
  essSurj := ⟨fun N => ⟨rescaled c⁻¹ (fun l m => by rw [h, ← mul_assoc, Units.inv_mul, one_mul]) N,
    ⟨rescaledInvIso c h _ N⟩⟩⟩

end QuantumGroup.HadicWeightRep
