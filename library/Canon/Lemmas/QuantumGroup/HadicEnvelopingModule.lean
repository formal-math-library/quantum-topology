/-
Weight representations as modules over the quantized enveloping algebra.
-/
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Canon.Lemmas.QuantumGroup.HadicEnvelopingAction

/-!
# Weight representations as modules over the quantized enveloping algebra

The weight representations of the h-adic quantum group with weights in `Λ` are the modules over the
quantized enveloping algebra `U_h(𝔤)` that are free of finite rank over `ℂ⟦X⟧` and spanned by
vectors on which `𝔥` acts through weights in `Λ`.

## Main definitions

* `QuantumGroup.HadicWeightRep.IsWeightModule`: these modules over `U_h(𝔤)`.
* `QuantumGroup.HadicWeightRep.weightModuleFunctor`: the functor from the weight representations.

## Main results

* `QuantumGroup.HadicWeightRep.exists_of_action`: every such module is a weight representation.
* `QuantumGroup.HadicWeightRep.isEquivalence_weightModuleFunctor`: an equivalence of categories.
-/

open PowerSeries CategoryTheory QuantumGroup.quantizedEnveloping

noncomputable section

namespace QuantumGroup.HadicWeightRep

attribute [local instance] FurtherNotions.AdicTwist.isAdicComplete_of_free

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {b : LinearMap.BilinForm ℂ 𝔥} {h : ι → 𝔥} {A : Matrix ι ι ℤ}

/-- Operators with prescribed values on the weight spaces. -/
theorem exists_scale {V : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] {H : 𝔥 → Module.End ℂ⟦X⟧ V}
    (hH : ⨆ l, weightSpace H l = ⊤) (s : Module.Dual ℂ 𝔥 → ℂ⟦X⟧) :
    ∃ K : Module.End ℂ⟦X⟧ V, ∀ l, ∀ v ∈ weightSpace H l, K v = s l • v := by
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace H) hH
  refine ⟨DirectSum.toModule ℂ⟦X⟧ _ V (fun l => s l • (weightSpace H l).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace H)) hint).symm.toLinearMap,
    fun l v hv => ?_⟩
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace H)) hint).symm v =
      DirectSum.lof ℂ⟦X⟧ _ (fun l => weightSpace H l) l ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (weightSpace H) l ⟨v, hv⟩).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, DirectSum.toModule_lof]
  rfl

/-- **A module over `U_h(𝔤)` that is free of finite rank and spanned by vectors with weights in `Λ`
is a weight representation.** -/
theorem exists_of_action (hb : IsEnvelopingDatum B α b h A) (V : Type) [AddCommGroup V]
    [Module ℂ⟦X⟧ V] [Module.Free ℂ⟦X⟧ V] [Module.Finite ℂ⟦X⟧ V]
    (ρ : Carrier b h A →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ V)
    (hρ : ⨆ l ∈ Λ, weightSpace (fun x => ρ (cartan b h A x)) l = ⊤) :
    ∃ (M : HadicWeightRep Λ B α) (e : M.M ≃ₗ[ℂ⟦X⟧] V), ∀ u v,
      e (envelopingAction hb M u v) = ρ u (e v) := by
  have hsym (i j : ι) : B (α i) (α j) = B (α j) (α i) := (IsCartanForm.isSymm (α := α)).eq _ _
  have hform (i j : ι) : b (h i) (h j) = 2 * B (α i) (α j) := by
    rw [← hb.root_apply, hsym, hb.two_mul_form_root]
  set s : ι → ℂ⟦X⟧ := fun i => rootScalar (B (α i) (α i) / 2) with hs
  have hs1 (i : ι) : s i * (s i)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    rw [hs, constantCoeff_rootScalar, mul_div_cancel₀ _ two_ne_zero]
    exact IsCartanForm.root_self_ne_zero i)
  let H : 𝔥 →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ V :=
    { toFun := fun x => ρ (cartan b h A x)
      map_add' := fun x y => by rw [cartan_add, map_add]
      map_smul' := fun c x => by rw [cartan_smul, map_smul] }
  have htop : ⨆ l, weightSpace H l = ⊤ :=
    top_le_iff.1 (hρ.symm.le.trans (iSup₂_le fun l _ => le_iSup (weightSpace H) l))
  choose K hK using fun μ => exists_scale htop fun l => hadicPow (pairing B l μ)
  let E : ι → Carrier b h A := fun i => pos b h A i * expCartan b h A (1 / 4) (h i)
  let F : ι → Carrier b h A := fun i => (s i)⁻¹ • (neg b h A i * expCartan b h A (-(1 / 4)) (h i))
  have hKα (t : ℂ) (i : ι) : K (t • α i) = ρ (expCartan b h A (t / 2) (h i)) :=
    ext_of_iSup_weightSpace htop fun l v hv => by
      rw [hK _ _ _ hv, expCartan_eq_expEval, map_expEval]
      refine Eq.trans ?_ (expEval_apply_of_mem (H := H) hv _ _).symm
      have h1 : B l (α i) = B (α i) l := (IsCartanForm.isSymm (α := α)).eq _ _
      rw [pairing, map_smul, map_smul, LinearMap.smul_apply, h1, add_self_div_two, smul_eq_mul,
        div_mul_eq_mul_div, ← hb.two_mul_form_root, mul_left_comm,
        mul_div_cancel_left₀ _ two_ne_zero]
  have hE (x : 𝔥) (i : ι) : cartan b h A x * E i - E i * cartan b h A x =
      (C (α i x) : ℂ⟦X⟧) • E i := by
    rw [← mul_assoc, mul_assoc (pos b h A i), ← cartan_mul_expCartan, ← mul_assoc, ← sub_mul,
      cartan_mul_pos_sub, smul_mul_assoc, hb.root_apply]
  have hF (x : 𝔥) (i : ι) : cartan b h A x * F i - F i * cartan b h A x =
      -((C (α i x) : ℂ⟦X⟧) • F i) := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← mul_assoc, mul_assoc (neg b h A i),
      ← cartan_mul_expCartan, ← mul_assoc, ← sub_mul, cartan_mul_neg_sub, neg_mul, smul_mul_assoc,
      smul_neg, smul_comm, hb.root_apply]
  have hEF (i : ι) : ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
      (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) • (E i * F i - F i * E i) =
      expCartan b h A (1 / 2) (h i) - expCartan b h A (-(1 / 2)) (h i) := by
    have h1 : ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
        (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) *
        ((s i)⁻¹ * ((expUnit (-(B (α i) (α i) / 2)) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) = X := by
      change ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) *
        ((s i)⁻¹ * (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) = X
      rw [mul_left_comm, sub_mul, ← Units.val_mul, ← Units.val_mul, ← hadicPow_add, ← hadicPow_add,
        add_neg_cancel, hadicPow_zero, Units.val_one, ← neg_add, ← two_mul, ← X_mul_rootScalar,
        mul_comm, mul_assoc, hs1, mul_one]
    rw [mul_smul_mul_sub (u := ((expUnit (-(B (α i) (α i) / 2)) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) (s i)⁻¹
        (expCartan_mul_neg _ _ _ (by rw [hform]; ring))
        (expCartan_mul_pos _ _ _ (by rw [hform]; ring))
        (by rw [expCartan_mul_expCartan, add_neg_cancel, expCartan_zero])
        (by rw [expCartan_mul_expCartan, neg_add_cancel, expCartan_zero]),
      pos_mul_neg_sub, smul_smul, h1, X_smul_sinhEval, expCartan_eq_expEval, expCartan_eq_expEval]
  have hne (i j : ι) (hij : i ≠ j) : E i * F j = F j * E i :=
    mul_smul_mul_comm (w := ((expUnit (-(b (h i) (h j) / 4)) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) _
      (expCartan_mul_neg _ _ _ (by rw [hform, hform, hsym]; ring))
      (expCartan_mul_pos _ _ _ (by ring))
      (expCartan_mul_expCartan_comm _ _ _ _) (pos_mul_neg_of_ne _ _ _ hij)
  have hser (i j : ι) (n : ℕ) (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
      (1 - A i j).toNat = n := by
    have h0 := IsCartanForm.root_self_ne_zero (B := B) (α := α) i
    have h1 := hb.cartan_mul i j
    rw [pairing, hsym j i, add_self_div_two, eq_sub_iff_add_eq', div_add' _ _ _ h0,
      div_eq_iff h0] at hn
    rw [hform, hform] at h1
    have h2 : ((1 - A i j : ℤ) : ℂ) = ((n : ℤ) : ℂ) := mul_right_cancel₀ h0 (by
      push_cast
      linear_combination -hn - h1 / 2)
    rw [Int.cast_injective h2, Int.toNat_natCast]
  have hu (i : ι) : expUnit (b (h i) (h i) / 4) = hadicPow (B (α i) (α i) / 2) := by
    rw [hform, show 2 * B (α i) (α i) / 4 = B (α i) (α i) / 2 by ring]
    rfl
  have hSE (i j : ι) (hij : i ≠ j) (n : ℕ)
      (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
      qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (E i) (E j) = 0 := by
    have h0 := qSerre_pos b h A hij
    rw [hser i j n hn, hu] at h0
    exact qSerre_mul_right_eq_zero _ _ (expCartan_mul_pos _ _ _ rfl) (expCartan_mul_pos _ _ _ rfl)
      (expCartan_mul_pos _ _ _ (by rw [hform, hform, hsym]))
      (expCartan_mul_expCartan_comm _ _ _ _) h0
  have hSF (i j : ι) (hij : i ≠ j) (n : ℕ)
      (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
      qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (F i) (F j) = 0 := by
    have h0 := qSerre_neg b h A hij
    rw [hser i j n hn, hu] at h0
    rw [qSerre_smul_smul, qSerre_mul_right_eq_zero _ _ (expCartan_mul_neg _ _ _ rfl)
      (expCartan_mul_neg _ _ _ rfl) (expCartan_mul_neg _ _ _ (by rw [hform, hform, hsym]))
      (expCartan_mul_expCartan_comm _ _ _ _) h0, smul_zero]
  have hp (i : ι) : pos b h A i = E i * expCartan b h A (-(1 / 4)) (h i) := by
    rw [mul_assoc, expCartan_mul_expCartan, add_neg_cancel, expCartan_zero, mul_one]
  have hm (i : ι) : neg b h A i = s i • (F i * expCartan b h A (1 / 4) (h i)) := by
    rw [smul_mul_assoc, mul_assoc, expCartan_mul_expCartan, neg_add_cancel, expCartan_zero, mul_one,
      smul_smul, hs1, one_smul]
  clear_value E F
  let M : HadicWeightRep Λ B α :=
    { M := V
      H := H
      E := fun i => ρ (E i)
      F := fun i => ρ (F i)
      K := K
      iSup_weightSpace := htop
      mem_of_weightSpace_ne_bot := fun l hl => by
        by_contra hl'
        refine hl (disjoint_self.1 (((iSupIndep_weightSpace H) l).mono_right (le_top.trans ?_)))
        exact hρ.symm.le.trans
          (iSup₂_le fun m hm => le_iSup₂_of_le m (fun h => hl' (h ▸ hm)) le_rfl)
      K_apply := hK
      lie_H_E := fun x i => by
        rw [← map_smul, ← hE, map_sub, map_mul, map_mul]
        rfl
      lie_H_F := fun x i => by
        rw [← map_smul, ← map_neg, ← hF, map_sub, map_mul, map_mul]
        rfl
      lie_E_F := fun i j => by
        rw [← map_mul, ← map_mul, ← map_sub, ← map_smul]
        split_ifs with hij
        · have h1 := hKα 1 i
          have h2 := hKα (-1) i
          rw [one_smul] at h1
          rw [neg_one_smul, neg_div] at h2
          rw [← hij, hEF, h1, h2, map_sub]
        · rw [hne i j hij, sub_self, smul_zero, map_zero]
      serre_E := fun i j hij n hn => by rw [← map_qSerre, hSE i j hij n hn, map_zero]
      serre_F := fun i j hij n hn => by rw [← map_qSerre, hSF i j hij n hn, map_zero] }
  refine ⟨M, LinearEquiv.refl _ _, fun u v => ?_⟩
  have key : envelopingAction hb M = ρ := hom_ext (fun x => envelopingAction_cartan hb M x)
    (fun i => ?_) fun i => ?_
  · exact LinearMap.congr_fun (AlgHom.congr_fun key u) v
  · rw [envelopingAction_pos, hp, map_mul, expCartan_eq_expEval, map_expEval]
    rfl
  · rw [envelopingAction_neg, hm, map_smul, map_mul, expCartan_eq_expEval, map_expEval]
    rfl

variable (b h A Λ) in
/-- The **weight modules** over `U_h(𝔤)`: free of finite rank over `ℂ⟦X⟧` and spanned by vectors on
which every `x` in `𝔥` acts as `l x` for a weight `l` in `Λ`. -/
def IsWeightModule : ObjectProperty (ModuleCat.{0} (Carrier b h A)) := fun N =>
  letI := Module.restrictScalars ℂ⟦X⟧ (Carrier b h A) N
  Module.Free ℂ⟦X⟧ N ∧ Module.Finite ℂ⟦X⟧ N ∧
    Submodule.span ℂ⟦X⟧ {v : N | ∃ l ∈ Λ, ∀ x, cartan b h A x • v = (C (l x) : ℂ⟦X⟧) • v} = ⊤

/-- A weight representation as a module over `U_h(𝔤)`. -/
def toModule (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α) :
    ModuleCat.{0} (Carrier b h A) :=
  letI := Module.compHom M.M (envelopingAction hb M).toRingHom
  ModuleCat.of _ M.M

/-- A power series acts through the algebra `U_h(𝔤)` by multiplication. -/
theorem envelopingAction_algebraMap_apply (hb : IsEnvelopingDatum B α b h A)
    (M : HadicWeightRep Λ B α) (r : ℂ⟦X⟧) (v : M.M) :
    envelopingAction hb M (algebraMap ℂ⟦X⟧ (Carrier b h A) r) v = r • v := by
  rw [AlgHom.commutes, Module.algebraMap_end_apply]

/-- **A weight representation as a module over the quantized enveloping algebra**: the generators
`x` in `𝔥`, `E i` and `F i` in terms of those of `U_h(𝔤)`. -/
theorem exists_addEquiv_toModule (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α) :
    ∃ e : M.M ≃+ toModule hb M,
      (∀ (r : ℂ⟦X⟧) v, e (r • v) = algebraMap ℂ⟦X⟧ (Carrier b h A) r • e v) ∧
      (∀ x v, e (M.H x v) = cartan b h A x • e v) ∧
      (∀ i v, e (M.E i v) = (pos b h A i * expCartan b h A (1 / 4) (h i)) • e v) ∧
      ∀ i v, e ((1 - (hadicPow (-(b (h i) (h i) / 2)) : ℂ⟦X⟧)) • M.F i v) =
        (algebraMap ℂ⟦X⟧ (Carrier b h A) X * neg b h A i *
          expCartan b h A (-(1 / 4)) (h i)) • e v := by
  refine ⟨AddEquiv.refl _, fun r v => (envelopingAction_algebraMap_apply hb M r v).symm,
    fun x v => (LinearMap.congr_fun (envelopingAction_cartan hb M x) v).symm,
    fun i v => (LinearMap.congr_fun (envelopingAction_E hb M i) v).symm, fun i v => ?_⟩
  have h1 : b (h i) (h i) / 2 = 2 * (B (α i) (α i) / 2) := by
    rw [← hb.root_apply, ← hb.two_mul_form_root]
    ring
  have h2 : envelopingAction hb M (algebraMap ℂ⟦X⟧ (Carrier b h A) X * neg b h A i *
      expCartan b h A (-(1 / 4)) (h i)) v =
      (1 - (hadicPow (-(b (h i) (h i) / 2)) : ℂ⟦X⟧)) • M.F i v := by
    rw [mul_assoc, map_mul, envelopingAction_F, Module.End.mul_apply,
      envelopingAction_algebraMap_apply, LinearMap.smul_apply, smul_smul, X_mul_rootScalar, h1]
  exact h2.symm

/-- The functor from the weight representations to the modules over `U_h(𝔤)`. -/
def moduleFunctor (hb : IsEnvelopingDatum B α b h A) :
    HadicWeightRep Λ B α ⥤ ModuleCat.{0} (Carrier b h A) where
  obj M := toModule hb M
  map {M N} f :=
    letI := Module.compHom M.M (envelopingAction hb M).toRingHom
    letI := Module.compHom N.M (envelopingAction hb N).toRingHom
    ModuleCat.ofHom
      { toFun := f.hom
        map_add' := map_add f.hom
        map_smul' := fun u v => LinearMap.congr_fun (comp_envelopingAction hb f u) v }

/-- The module of a weight representation is free of finite rank and spanned by weight vectors. -/
theorem isWeightModule_toModule (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α) :
    IsWeightModule Λ b h A (toModule hb M) := by
  let _ := Module.restrictScalars ℂ⟦X⟧ (Carrier b h A) (toModule hb M)
  let e : M.M ≃ₗ[ℂ⟦X⟧] toModule hb M :=
    { toFun := fun v => v
      invFun := fun v => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r v => (envelopingAction_algebraMap_apply hb M r v).symm }
  refine ⟨Module.Free.of_equiv e, Module.Finite.equiv e, ?_⟩
  have h1 : (⨆ l, weightSpace M.H l).map e.toLinearMap = ⊤ := by
    rw [M.iSup_weightSpace, Submodule.map_top, LinearEquiv.range]
  refine top_le_iff.1 (h1.symm.le.trans ?_)
  rw [Submodule.map_iSup]
  refine iSup_le fun l => Submodule.map_le_iff_le_comap.2 fun v hv => ?_
  by_cases hv0 : v = 0
  · rw [hv0]
    exact Submodule.zero_mem _
  refine Submodule.mem_comap.2 (Submodule.subset_span
    ⟨l, M.mem_of_weightSpace_ne_bot l fun h0 => hv0 ?_, fun x => ?_⟩)
  · rwa [h0, Submodule.mem_bot] at hv
  · have h2 : envelopingAction hb M (cartan b h A x) v = (C (l x) : ℂ⟦X⟧) • v := by
      rw [envelopingAction_cartan, mem_weightSpace.1 hv]
    exact h2.trans (envelopingAction_algebraMap_apply hb M _ v).symm

/-- **The functor from the weight representations to the weight modules** over `U_h(𝔤)`. -/
def weightModuleFunctor (hb : IsEnvelopingDatum B α b h A) :
    HadicWeightRep Λ B α ⥤ (IsWeightModule Λ b h A).FullSubcategory :=
  ObjectProperty.lift _ (moduleFunctor hb) (isWeightModule_toModule hb)

/-- The functor to the weight modules is faithful. -/
instance faithful_weightModuleFunctor (hb : IsEnvelopingDatum B α b h A) :
    (weightModuleFunctor (Λ := Λ) hb).Faithful where
  map_injective {M N} _ _ hfg := Hom.ext <| LinearMap.ext fun v =>
    congrArg (fun k : (weightModuleFunctor hb).obj M ⟶ (weightModuleFunctor hb).obj N =>
      k.hom.hom v) hfg

/-- A map of modules over `U_h(𝔤)` as a map of modules over `ℂ⟦X⟧`. -/
def linearOfHom (hb : IsEnvelopingDatum B α b h A) {M N : HadicWeightRep Λ B α}
    (g : toModule hb M ⟶ toModule hb N) : M.M →ₗ[ℂ⟦X⟧] N.M where
  toFun := g.hom
  map_add' := map_add g.hom
  map_smul' r v := by
    have h1 := g.hom.map_smul (algebraMap ℂ⟦X⟧ (Carrier b h A) r) v
    exact ((congrArg g.hom (envelopingAction_algebraMap_apply hb M r v).symm).trans h1).trans
      (envelopingAction_algebraMap_apply hb N r _)

/-- A map of modules over `U_h(𝔤)` commutes with the action. -/
theorem linearOfHom_comp (hb : IsEnvelopingDatum B α b h A) {M N : HadicWeightRep Λ B α}
    (g : toModule hb M ⟶ toModule hb N) (u : Carrier b h A) :
    linearOfHom hb g ∘ₗ envelopingAction hb M u = envelopingAction hb N u ∘ₗ linearOfHom hb g :=
  LinearMap.ext fun v => g.hom.map_smul u v

/-- The functor to the weight modules is full. -/
instance full_weightModuleFunctor (hb : IsEnvelopingDatum B α b h A) :
    (weightModuleFunctor (Λ := Λ) hb).Full where
  map_surjective {M N} g := by
    have hg := linearOfHom_comp hb g.hom
    refine ⟨⟨linearOfHom hb g.hom, fun x => ?_, fun i => ?_, fun i => ?_⟩, rfl⟩
    · simpa using hg (cartan b h A x)
    · simpa only [envelopingAction_E] using hg (pos b h A i * expCartan b h A (1 / 4) (h i))
    · have h1 := hg (neg b h A i * expCartan b h A (-(1 / 4)) (h i))
      rw [envelopingAction_F, envelopingAction_F, LinearMap.comp_smul, LinearMap.smul_comp] at h1
      exact smul_right_injective _ (rootScalar_ne_zero (div_ne_zero
        (IsCartanForm.root_self_ne_zero (B := B) i) two_ne_zero)) h1

/-- Every weight module is isomorphic to a weight representation. -/
instance essSurj_weightModuleFunctor (hb : IsEnvelopingDatum B α b h A) :
    (weightModuleFunctor (Λ := Λ) hb).EssSurj where
  mem_essImage N := by
    obtain ⟨h1, h2, h3⟩ := N.property
    let _ := Module.restrictScalars ℂ⟦X⟧ (Carrier b h A) N.obj
    have := IsScalarTower.restrictScalars ℂ⟦X⟧ (Carrier b h A) N.obj
    obtain ⟨M, e, he⟩ := exists_of_action (Λ := Λ) hb N.obj (Algebra.lsmul ℂ⟦X⟧ ℂ⟦X⟧ N.obj) <|
      top_le_iff.1 <| h3.symm.le.trans <| Submodule.span_le.2 fun v ⟨l, hl, hv⟩ =>
        Submodule.mem_iSup_of_mem l <| Submodule.mem_iSup_of_mem hl <| mem_weightSpace.2 hv
    let e' : toModule hb M ≃ₗ[Carrier b h A] N.obj :=
      { toFun := e
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_add' := map_add e
        map_smul' := he }
    exact ⟨M, ⟨ObjectProperty.isoMk _ e'.toModuleIso⟩⟩

/-- **The weight representations are the modules over `U_h(𝔤)` that are free of finite rank and
spanned by vectors with weights in `Λ`.** -/
instance isEquivalence_weightModuleFunctor (hb : IsEnvelopingDatum B α b h A) :
    (weightModuleFunctor (Λ := Λ) hb).IsEquivalence where

end QuantumGroup.HadicWeightRep

end
