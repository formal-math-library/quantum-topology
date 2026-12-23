/-
The category of weight representations depends only on the lattice, the roots and the coroots.
-/
import Canon.Lemmas.QuantumGroup.HadicRankOne

/-!
# Weight representations for two sets of data with the same root datum

The weights that occur, the simple roots and the values of the form on a simple root and a weight
are the root datum of the weight representations of an h-adic quantum group.  If two sets of data
have the same root datum, then the two categories of weight representations are equivalent, by a
functor that keeps the module, the operators `E i` and `F i`, and the weight spaces.

## Main definitions and results

* `QuantumGroup.HadicWeightRep.HasRootDatum`: the root datum of the weight representations.
* `QuantumGroup.HadicWeightRep.HasRootDatum.functor`: the functor for two sets of data with the
  same root datum.
* `QuantumGroup.HadicWeightRep.HasRootDatum.isEquivalence_functor`: it is an equivalence.
-/

open PowerSeries CategoryTheory

noncomputable section

namespace QuantumGroup.HadicWeightRep

section WeightSpace

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
  {H : 𝔥 → Module.End ℂ⟦X⟧ M} {σ : Type*} {ψ : σ → Module.Dual ℂ 𝔥} {p : σ → Submodule ℂ⟦X⟧ M}

/-- Submodules that span a module and consist of weight vectors for different weights are the
weight spaces. -/
theorem weightSpace_eq_of_iSup_eq_top (hψ : Function.Injective ψ) (hp : ⨆ x, p x = ⊤)
    (hle : ∀ x, p x ≤ weightSpace H (ψ x)) (x : σ) : weightSpace H (ψ x) = p x := by
  refine (eq_of_le_of_inf_le_of_sup_le (z := ⨆ (y) (_ : y ≠ x), p y) (hle x) ?_ ?_).symm
  · refine le_trans (disjoint_iff_inf_le.mp ?_) bot_le
    refine (iSupIndep_weightSpace H (ψ x)).mono_right (iSup₂_le fun y hy => ?_)
    exact le_iSup₂_of_le (ψ y) (fun h => hy (hψ h)) (hle y)
  · rw [← iSup_split_single p x, hp]
    exact le_top

/-- If weight vectors for the weights `ψ x` span a module, then there are no other weights. -/
theorem mem_range_of_iSup_eq_top (hp : ⨆ x, p x = ⊤) (hle : ∀ x, p x ≤ weightSpace H (ψ x))
    {l : Module.Dual ℂ 𝔥} (hl : weightSpace H l ≠ ⊥) : l ∈ Set.range ψ := by
  by_contra hne
  refine hl (disjoint_self.mp ?_)
  refine (iSupIndep_weightSpace H l).mono_right (le_top.trans ?_)
  rw [← hp]
  exact iSup_le fun x => le_iSup₂_of_le (ψ x) (fun h => hne ⟨x, h⟩) (hle x)

end WeightSpace

variable {X : Type*} [AddCommGroup X] {ι : Type*} [DecidableEq ι]
  {𝔥₁ : Type*} [AddCommGroup 𝔥₁] [Module ℂ 𝔥₁] {Λ₁ : AddSubgroup (Module.Dual ℂ 𝔥₁)}
  {B₁ : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥₁)} {α₁ : ι → Module.Dual ℂ 𝔥₁}
  [IsCartanForm B₁ α₁] [Fact (∀ i, α₁ i ∈ Λ₁)]
  {𝔥₂ : Type*} [AddCommGroup 𝔥₂] [Module ℂ 𝔥₂] {Λ₂ : AddSubgroup (Module.Dual ℂ 𝔥₂)}
  {B₂ : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥₂)} {α₂ : ι → Module.Dual ℂ 𝔥₂}
  [IsCartanForm B₂ α₂] [Fact (∀ i, α₂ i ∈ Λ₂)]

/-- The weight representations for the group `Λ₁`, the form `B₁` and the simple roots `α₁` have the
**root datum** `X`, `r`, `c`: their weights lie in the lattice `X`, embedded in the linear forms by
`φ`, the simple roots are the elements `r i` of `X`, and the form of a simple root and a weight `x`
is `c i x`, the value of the simple coroot times half the square length of the root. -/
structure HasRootDatum (Λ₁ : AddSubgroup (Module.Dual ℂ 𝔥₁))
    (B₁ : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥₁)) (α₁ : ι → Module.Dual ℂ 𝔥₁)
    [IsCartanForm B₁ α₁] [Fact (∀ i, α₁ i ∈ Λ₁)] (φ : X →+ Module.Dual ℂ 𝔥₁) (r : ι → X)
    (c : ι → X → ℂ) : Prop where
  injective : Function.Injective φ
  mem : ∀ x, φ x ∈ Λ₁
  apply_root : ∀ i, φ (r i) = α₁ i
  form_root : ∀ i x, B₁ (α₁ i) (φ x) = c i x
  mem_range : ∀ (M : HadicWeightRep Λ₁ B₁ α₁) l, weightSpace M.H l ≠ ⊥ → l ∈ Set.range φ

namespace HasRootDatum

variable {φ : X →+ Module.Dual ℂ 𝔥₁} {ψ : X →+ Module.Dual ℂ 𝔥₂} {r : ι → X} {c : ι → X → ℂ}

/-- The form of a weight and a simple root, symmetrised. -/
theorem pairing_root (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (i : ι) (x : X) :
    pairing B₁ (φ x) (α₁ i) = c i x := by
  rw [pairing, ← h₁.form_root, (IsCartanForm.isSymm (B := B₁) (α := α₁)).eq (φ x) (α₁ i),
    add_self_div_two]

/-- The weight spaces for the weights of the lattice span. -/
theorem iSup_weightSpace_eq_top (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (M : HadicWeightRep Λ₁ B₁ α₁) :
    ⨆ x, weightSpace M.H (φ x) = ⊤ := by
  refine le_antisymm le_top (M.iSup_weightSpace.symm.le.trans (iSup_le fun l => ?_))
  by_cases hl : weightSpace M.H l = ⊥
  · rw [hl]
    exact bot_le
  · obtain ⟨x, rfl⟩ := h₁.mem_range M l hl
    exact le_iSup (fun x => weightSpace M.H (φ x)) x

/-- Linear maps that agree on the weight vectors for the weights of the lattice are equal. -/
theorem linearMap_ext (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (M : HadicWeightRep Λ₁ B₁ α₁) {P : Type*}
    [AddCommGroup P] [Module ℂ⟦X⟧ P] {f g : M.M →ₗ[ℂ⟦X⟧] P}
    (h : ∀ x, ∀ v ∈ weightSpace M.H (φ x), f v = g v) : f = g := by
  have hle : ⨆ x, weightSpace M.H (φ x) ≤ LinearMap.eqLocus f g := iSup_le fun x v hv => h x v hv
  rw [h₁.iSup_weightSpace_eq_top M] at hle
  exact LinearMap.ext fun v => hle (Submodule.mem_top (x := v))

/-- The endomorphism that multiplies the vectors of weight `x` by `s x`. -/
def scale (_ : HasRootDatum Λ₁ B₁ α₁ φ r c) (M : HadicWeightRep Λ₁ B₁ α₁) (s : X → ℂ⟦X⟧) :
    Module.End ℂ⟦X⟧ M.M :=
  weightExtend M fun l => Function.extend φ s 0 l • (weightSpace M.H l).subtype

/-- The value of `scale` at a vector of weight `x`. -/
theorem scale_apply (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) {M : HadicWeightRep Λ₁ B₁ α₁}
    (s : X → ℂ⟦X⟧) {x : X} {v : M.M} (hv : v ∈ weightSpace M.H (φ x)) :
    h₁.scale M s v = s x • v := by
  rw [scale, weightExtend_apply M _ hv, h₁.injective.extend_apply]
  rfl

/-- The form of two simple roots. -/
theorem form_root_root (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (i j : ι) :
    B₁ (α₁ i) (α₁ j) = c i (r j) := by
  rw [← h₁.form_root, h₁.apply_root]

/-- The form of two simple roots, symmetrised. -/
theorem pairing_root_root (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (i j : ι) :
    pairing B₁ (α₁ i) (α₁ j) = c i (r j) := by
  rw [pairing_comm, ← h₁.apply_root j, h₁.pairing_root]

/-- The operator `K (α i)` multiplies the vectors of weight `x` by `q ^ c i x`. -/
theorem K_root (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (M : HadicWeightRep Λ₁ B₁ α₁) (i : ι) :
    M.K (α₁ i) = h₁.scale M fun x => hadicPow (c i x) :=
  h₁.linearMap_ext M fun x v hv => by
    rw [M.K_apply _ _ v hv, h₁.scale_apply _ hv, h₁.pairing_root]

/-- The operator `K (-α i)` multiplies the vectors of weight `x` by `q ^ (-c i x)`. -/
theorem K_neg_root (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (M : HadicWeightRep Λ₁ B₁ α₁) (i : ι) :
    M.K (-α₁ i) = h₁.scale M fun x => hadicPow (-c i x) :=
  h₁.linearMap_ext M fun x v hv => by
    rw [M.K_apply _ _ v hv, h₁.scale_apply _ hv, pairing_neg_right, h₁.pairing_root]

/-- An element `x` of the second vector space acts on the vectors of weight `y` by the value at `x`
of the second linear form of `y`. -/
def changeH (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (ψ : X →+ Module.Dual ℂ 𝔥₂)
    (M : HadicWeightRep Λ₁ B₁ α₁) : 𝔥₂ →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ M.M where
  toFun x := h₁.scale M fun y => C (ψ y x)
  map_add' x x' := h₁.linearMap_ext M fun y v hv => by
    rw [LinearMap.add_apply, h₁.scale_apply _ hv, h₁.scale_apply _ hv, h₁.scale_apply _ hv,
      map_add, map_add, add_smul]
  map_smul' a x := h₁.linearMap_ext M fun y v hv => by
    rw [LinearMap.smul_apply, h₁.scale_apply _ hv, h₁.scale_apply _ hv, smul_smul, ← map_mul,
      map_smul, smul_eq_mul]

/-- The value of `changeH` at a vector of weight `y`. -/
theorem changeH_apply (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) {M : HadicWeightRep Λ₁ B₁ α₁} (x : 𝔥₂)
    {y : X} {v : M.M} (hv : v ∈ weightSpace M.H (φ y)) :
    h₁.changeH ψ M x v = C (ψ y x) • v :=
  h₁.scale_apply _ hv

/-- A weight vector keeps its weight. -/
theorem weightSpace_le_changeH (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (M : HadicWeightRep Λ₁ B₁ α₁)
    (y : X) : weightSpace M.H (φ y) ≤ weightSpace (h₁.changeH ψ M) (ψ y) := fun _ hv =>
  mem_weightSpace.2 fun x => h₁.changeH_apply x hv

/-- **The weight representation for the second set of data**: it has the same module and the same
operators `E i` and `F i`. -/
def change (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (h₂ : HasRootDatum Λ₂ B₂ α₂ ψ r c)
    (M : HadicWeightRep Λ₁ B₁ α₁) : HadicWeightRep Λ₂ B₂ α₂ where
  M := M.M
  H := h₁.changeH ψ M
  E := M.E
  F := M.F
  K μ := h₁.scale M fun y => hadicPow (pairing B₂ (ψ y) μ)
  iSup_weightSpace := by
    refine le_antisymm le_top ((h₁.iSup_weightSpace_eq_top M).symm.le.trans (iSup_le fun y => ?_))
    exact le_iSup_of_le (ψ y) (h₁.weightSpace_le_changeH M y)
  mem_of_weightSpace_ne_bot l hl := by
    obtain ⟨y, rfl⟩ := mem_range_of_iSup_eq_top (h₁.iSup_weightSpace_eq_top M)
      (h₁.weightSpace_le_changeH M) hl
    exact h₂.mem y
  K_apply μ l v hv := by
    by_cases hl : weightSpace (h₁.changeH ψ M) l = ⊥
    · rw [hl, Submodule.mem_bot] at hv
      rw [hv, map_zero, smul_zero]
    · obtain ⟨y, rfl⟩ := mem_range_of_iSup_eq_top (h₁.iSup_weightSpace_eq_top M)
        (h₁.weightSpace_le_changeH M) hl
      rw [weightSpace_eq_of_iSup_eq_top h₂.injective (h₁.iSup_weightSpace_eq_top M)
        (h₁.weightSpace_le_changeH M)] at hv
      exact h₁.scale_apply _ hv
  lie_H_E x i := h₁.linearMap_ext M fun y v hv => by
    have hE := E_mem_weightSpace M i hv
    rw [← h₁.apply_root, ← map_add] at hE
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h₁.changeH_apply x hE,
      h₁.changeH_apply x hv, map_smul, ← sub_smul, map_add, LinearMap.add_apply, map_add,
      add_sub_cancel_left, h₂.apply_root]
    rfl
  lie_H_F x i := h₁.linearMap_ext M fun y v hv => by
    have hF := F_mem_weightSpace M i hv
    rw [← h₁.apply_root, ← map_sub] at hF
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h₁.changeH_apply x hF,
      h₁.changeH_apply x hv, map_smul, ← sub_smul, map_sub, LinearMap.sub_apply, map_sub,
      sub_sub_cancel_left, neg_smul, h₂.apply_root]
    rfl
  lie_E_F i j := by
    have h := M.lie_E_F i j
    rw [h₁.form_root_root, h₁.K_root, h₁.K_neg_root] at h
    simp only [h₂.form_root_root, h₂.pairing_root, pairing_neg_right]
    exact h
  serre_E i j hij n hn := by
    rw [h₂.pairing_root_root, h₂.form_root_root, ← h₁.pairing_root_root, ← h₁.form_root_root] at hn
    rw [h₂.form_root_root, ← h₁.form_root_root]
    exact M.serre_E i j hij n hn
  serre_F i j hij n hn := by
    rw [h₂.pairing_root_root, h₂.form_root_root, ← h₁.pairing_root_root, ← h₁.form_root_root] at hn
    rw [h₂.form_root_root, ← h₁.form_root_root]
    exact M.serre_F i j hij n hn

/-- The weight spaces of the changed representation. -/
theorem weightSpace_change (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (h₂ : HasRootDatum Λ₂ B₂ α₂ ψ r c)
    (M : HadicWeightRep Λ₁ B₁ α₁) (y : X) :
    weightSpace (h₁.change h₂ M).H (ψ y) = weightSpace M.H (φ y) :=
  weightSpace_eq_of_iSup_eq_top h₂.injective (h₁.iSup_weightSpace_eq_top M)
    (h₁.weightSpace_le_changeH M) y

/-- A linear map that keeps the weights of the lattice commutes with the action of the vector
space. -/
theorem comm_H_of_mem (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) {M N : HadicWeightRep Λ₁ B₁ α₁}
    {f : M.M →ₗ[ℂ⟦X⟧] N.M}
    (hf : ∀ y, ∀ v ∈ weightSpace M.H (φ y), f v ∈ weightSpace N.H (φ y)) (x : 𝔥₁) :
    f ∘ₗ M.H x = N.H x ∘ₗ f :=
  h₁.linearMap_ext M fun y v hv => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_weightSpace.1 hv, map_smul,
      mem_weightSpace.1 (hf y v hv)]

/-- **The functor from the weight representations for one set of data to those for another set
with the same root datum.** It keeps the module, the operators `E i` and `F i`, and the maps. -/
def functor (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (h₂ : HasRootDatum Λ₂ B₂ α₂ ψ r c) :
    HadicWeightRep Λ₁ B₁ α₁ ⥤ HadicWeightRep Λ₂ B₂ α₂ where
  obj M := h₁.change h₂ M
  map {M N} f :=
    { hom := f.hom
      comm_H := h₂.comm_H_of_mem (M := h₁.change h₂ M) (N := h₁.change h₂ N) fun y v hv => by
        rw [weightSpace_change] at hv ⊢
        exact f.map_mem_weightSpace hv
      comm_E := f.comm_E
      comm_F := f.comm_F }

instance faithful_functor (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (h₂ : HasRootDatum Λ₂ B₂ α₂ ψ r c) :
    (h₁.functor h₂).Faithful where
  map_injective {M N} _ _ h :=
    Hom.ext (congrArg (fun k : h₁.change h₂ M ⟶ h₁.change h₂ N => k.hom) h)

instance full_functor (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (h₂ : HasRootDatum Λ₂ B₂ α₂ ψ r c) :
    (h₁.functor h₂).Full where
  map_surjective {M N} g := by
    refine ⟨⟨g.hom, h₁.comm_H_of_mem fun y v hv => ?_, g.comm_E, g.comm_F⟩, rfl⟩
    rw [← weightSpace_change h₁ h₂] at hv ⊢
    exact g.map_mem_weightSpace hv

instance essSurj_functor (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c) (h₂ : HasRootDatum Λ₂ B₂ α₂ ψ r c) :
    (h₁.functor h₂).EssSurj where
  mem_essImage N := by
    refine ⟨h₂.change h₁ N, ⟨⟨⟨LinearMap.id, ?_, fun _ => rfl, fun _ => rfl⟩,
      ⟨LinearMap.id, ?_, fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩⟩⟩
    · refine h₂.comm_H_of_mem (M := h₁.change h₂ (h₂.change h₁ N)) (N := N) fun y v hv => ?_
      rw [weightSpace_change, weightSpace_change] at hv
      exact hv
    · refine h₂.comm_H_of_mem (M := N) (N := h₁.change h₂ (h₂.change h₁ N)) fun y v hv => ?_
      rw [weightSpace_change, weightSpace_change]
      exact hv

/-- **Two sets of data with the same root datum have equivalent categories of weight
representations.** -/
instance isEquivalence_functor (h₁ : HasRootDatum Λ₁ B₁ α₁ φ r c)
    (h₂ : HasRootDatum Λ₂ B₂ α₂ ψ r c) : (h₁.functor h₂).IsEquivalence where

end HasRootDatum

end QuantumGroup.HadicWeightRep
