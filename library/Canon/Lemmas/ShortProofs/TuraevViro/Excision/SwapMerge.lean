/-
Trading 2-cells commutes with merging a band of kept 2-cells.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.FaceSwap
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.MergePlan

/-!
# Trading 2-cells and merging a band

Two cell decompositions have the same band of kept 2-cells, described by one plan.  For maps with
the value of the merged band on pure tensors, the trade of the other 2-cells before the merge,
summed over the labels of the erased edges, is the trade after it.  So the maps of relative
complexes attached away from a band do not see how the band is merged.

## Main definitions

* `TuraevViro.Excision.IsKeptBand`: the bands and the merged decompositions correspond.

## Main results

* `TuraevViro.Excision.MergePlan.vertex_congr`: the merged vertex depends only on the band.
* `TuraevViro.Excision.comp_sum_faceSwap_eq`: the square commutes.
-/

universe w v u t s

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

namespace MergePlan

variable {α : Type t} {J : Type s} {word : J → List α} {L : List α}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The merged vertex depends only on the signs, the colours and the vertices of the band. -/
theorem vertex_congr (P : MergePlan word L) {σ σ' : α → Bool} {X X' : α → C} (hσ : σ = σ')
    (hX : X = X') (χ : ∀ j, 𝟙_ C ⟶ listObj (fun x => signed (σ x) (X x)) (word j))
    (χ' : ∀ j, 𝟙_ C ⟶ listObj (fun x => signed (σ' x) (X' x)) (word j))
    (hχ : ∀ j, χ' j = χ j ≫ eqToHom (by rw [hσ, hX])) :
    P.vertex σ' X' χ' = P.vertex σ X χ ≫ eqToHom (by rw [hσ, hX]) := by
  subst hσ hX
  obtain rfl : χ' = χ := funext fun j => (hχ j).trans (by simp)
  simp

end MergePlan

section Data

variable {α : Type t} {J : Type s} {word : J → List α} {L : List α}
  {D V E F D₁ V₁ E₁ F₁ D' V' E' F' D₁' V₁' E₁' F₁' : Type t}
  [Finite D] [Finite D₁] [Finite D'] [Finite D₁'] {G G₁ A A' : Type t}

/-- The bands of two decompositions consist of kept 2-cells of the same index, the merged 2-cells
correspond, and every other 2-cell keeps its index. -/
structure IsKeptBand (cell : J → F) (cell' : J → F') (f₀ : F₁) (f₀' : F₁') (keep : F₁ → F)
    (keep' : F₁' → F') (eG : G → F) (eA : A → F) (eG₁ : G₁ → F₁) (eA₁ : A → F₁)
    (eG' : G → F') (eA' : A' → F') (eG₁' : G₁ → F₁') (eA₁' : A' → F₁') : Prop where
  exists_cell : ∀ j, ∃ g, eG g = cell j ∧ eG' g = cell' j
  merged_or_kept : ∀ g₁, (eG₁ g₁ = f₀ ∧ eG₁' g₁ = f₀') ∨
    (eG₁ g₁ ≠ f₀ ∧ eG₁' g₁ ≠ f₀' ∧ ∃ g, eG g = keep (eG₁ g₁) ∧ eG' g = keep' (eG₁' g₁))
  kept_left : ∀ a, eA₁ a ≠ f₀ ∧ keep (eA₁ a) = eA a
  kept_right : ∀ a, eA₁' a ≠ f₀' ∧ keep' (eA₁' a) = eA' a

end Data

section Transport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : Type*} {W : X → C}
  (ψ : ∀ x, 𝟙_ C ⟶ W x)

/-- A vertex moved along an equality of its 2-cells. -/
theorem eqToHom_comp_congr {x y : X} (hxy : x = y) {Z : C} (h : W x = Z) :
    ∃ h' : W y = Z, ψ x ≫ eqToHom h = ψ y ≫ eqToHom h' := by
  subst hxy
  exact ⟨h, rfl⟩

/-- Corresponding vertices of two families correspond at equal 2-cells. -/
theorem eq_comp_eqToHom_congr {X' : Type*} {W' : X' → C} (ψ' : ∀ x, 𝟙_ C ⟶ W' x) {x y : X}
    {x' y' : X'} (hx : x = y) (hx' : x' = y') (hw : W x = W' x')
    (h : ψ' x' = ψ x ≫ eqToHom hw) : ∃ e, ψ' y' = ψ y ≫ eqToHom e := by
  subst hx hx'
  exact ⟨hw, h⟩

end Transport

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {α : Type t} {J : Type s} {word : J → List α} {L : List α} {P : MergePlan word L}
  {D V E F D₁ V₁ E₁ F₁ D' V' E' F' D₁' V₁' E₁' F₁' : Type t}
  [Finite D] [Finite D₁] [Finite D'] [Finite D₁']
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o : Orientation M}
  {o₁ : Orientation M₁} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}} {emb : α → D} {cell : J → F} {ι : D₁ → D}
  {f₀ : F₁} {keep : F₁ → F} {em : E₁ → E}
  {M' : CombinatorialMapB D' V' E' F'} {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'}
  {o' : Orientation M'} {o₁' : Orientation M₁'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {base₁' : {b : F₁' → D₁' // ∀ f, M₁'.face (b f) = f}} {emb' : α → D'} {cell' : J → F'}
  {ι' : D₁' → D'} {f₀' : F₁'} {keep' : F₁' → F'} {em' : E₁' → E'}
  {G G₁ A A' : Type t} [Fintype A]
  {eG : G → F} {eA : A → F} {eG₁ : G₁ → F₁} {eA₁ : A → F₁}
  {eG' : G → F'} {eA' : A' → F'} {eG₁' : G₁ → F₁'} {eA₁' : A' → F₁'}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  [Finite D₁] [Finite D'] [Finite D₁'] in
/-- Vectors of equal labellings. -/
theorem discLabelIncl_congr (Y : F → Option (Center C))
    (base : {b : F → D // ∀ f, M.face (b f) = f}) {l m : E → SimpleClass C} (h : l = m)
    (ψ : ∀ f, 𝟙_ C ⟶ cellWord M o base Y l f) :
    discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ) =
      discLabelIncl k M o base Y m (PiTensorProduct.tprod k fun f =>
        ψ f ≫ eqToHom (congrArg (fun l => cellWord M o base Y l f) h)) := by
  subst h
  simp

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
open Classical in
/-- **Trading 2-cells commutes with merging a band of kept 2-cells.** -/
theorem comp_sum_faceSwap_eq {Λ : Type*} [Fintype Λ]
    (hP : P.IsBand M base.1 emb cell) (hP' : P.IsBand M' base'.1 emb' cell')
    (h : P.IsMerged M base.1 emb cell M₁ base₁.1 ι f₀ keep em)
    (h' : P.IsMerged M' base'.1 emb' cell' M₁' base₁'.1 ι' f₀' keep' em')
    (ho : ∀ x, o₁.1 x = o.1 (ι x)) (ho' : ∀ x, o₁'.1 x = o'.1 (ι' x))
    (hk : IsKeptBand cell cell' f₀ f₀' keep keep' eG eA eG₁ eA₁ eG' eA' eG₁' eA₁')
    (hg : Function.Bijective (Sum.elim eG eA)) (hg' : Function.Bijective (Sum.elim eG' eA'))
    (hg₁ : Function.Bijective (Sum.elim eG₁ eA₁))
    (hg₁' : Function.Bijective (Sum.elim eG₁' eA₁'))
    {Y : F → Option (Center C)} {Y₁ : F₁ → Option (Center C)} {Y' : F' → Option (Center C)}
    {Y₁' : F₁' → Option (Center C)} (hY₀ : Y₁ f₀ = none) (hY₀' : Y₁' f₀' = none)
    (hYk : ∀ f, f ≠ f₀ → Y₁ f = Y (keep f)) (hYk' : ∀ f, f ≠ f₀' → Y₁' f = Y' (keep' f))
    (hYc : ∀ j, Y (cell j) = none) (hYc' : ∀ j, Y' (cell' j) = none)
    (hσ : ∀ x, o.1 (emb x) = o'.1 (emb' x))
    (T : extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M₁ o₁ base₁ Y₁)
    (T' : extendedStateSpace k C M' o' base' Y' →ₗ[k] extendedStateSpace k C M₁' o₁' base₁' Y₁')
    (c : (E → SimpleClass C) → k) (c' : (E' → SimpleClass C) → k)
    (hT : ∀ m ψ, T (discLabelIncl k M o base Y m (PiTensorProduct.tprod k ψ)) =
      c m • discLabelIncl k M₁ o₁ base₁ Y₁ (fun e => m (em e)) (PiTensorProduct.tprod k
        (MergePlan.mergedVertices ho hP h Y hY₀ hYk (fun e => (m e).out) ψ)))
    (hT' : ∀ m ψ, T' (discLabelIncl k M' o' base' Y' m (PiTensorProduct.tprod k ψ)) =
      c' m • discLabelIncl k M₁' o₁' base₁' Y₁' (fun e => m (em' e)) (PiTensorProduct.tprod k
        (MergePlan.mergedVertices ho' hP' h' Y' hY₀' hYk' (fun e => (m e).out) ψ)))
    (l : Λ → E → SimpleClass C) (l' : Λ → E' → SimpleClass C)
    (l₁ : E₁ → SimpleClass C) (l₁' : E₁' → SimpleClass C)
    (hl : ∀ a e, l a (em e) = l₁ e) (hl' : ∀ a e, l' a (em' e) = l₁' e)
    (hinj : Function.Injective l)
    (hcover : ∀ m : E → SimpleClass C, (∀ e, m (em e) = l₁ e) → m ∈ Set.range l)
    (hcoef : ∀ a, c (l a) = c' (l' a))
    (hband : ∀ a x, l a (M.edge (emb x)) = l' a (M'.edge (emb' x)))
    (hw : ∀ a g, cellWord M o base Y (l a) (eG g) = cellWord M' o' base' Y' (l' a) (eG' g))
    (hw₁ : ∀ g, cellWord M₁ o₁ base₁ Y₁ l₁ (eG₁ g) = cellWord M₁' o₁' base₁' Y₁' l₁' (eG₁' g))
    (pair : ∀ a i, (𝟙_ C ⟶ cellWord M o base Y (l a) (eA i)) →ₗ[k] k)
    (vec : ∀ a i, 𝟙_ C ⟶ cellWord M' o' base' Y' (l' a) (eA' i))
    (pair₁ : ∀ i, (𝟙_ C ⟶ cellWord M₁ o₁ base₁ Y₁ l₁ (eA₁ i)) →ₗ[k] k)
    (vec₁ : ∀ i, 𝟙_ C ⟶ cellWord M₁' o₁' base₁' Y₁' l₁' (eA₁' i))
    (hpair : ∀ a i e χ, pair₁ i (χ ≫ eqToHom e) = pair a i χ)
    (hvec : ∀ a i e, vec a i ≫ eqToHom e = vec₁ i) :
    T' ∘ₗ ∑ a, faceSwap k M o base M' o' base' hg hg' Y Y' (l a) (l' a) (hw a) (pair a) (vec a) =
      faceSwap k M₁ o₁ base₁ M₁' o₁' base₁' hg₁ hg₁' Y₁ Y₁' l₁ l₁' hw₁ pair₁ vec₁ ∘ₗ T := by
  refine discLabelIncl_hom_ext k M o base _ fun m y => ?_
  induction y using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul_tprod s ψ =>
  simp only [map_smul]
  refine congrArg (s • ·) ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  rw [hT, map_smul]
  by_cases hm : ∀ e, m (em e) = l₁ e
  swap
  · rw [Finset.sum_eq_zero fun a _ => faceSwap_tprod_of_ne _ _ _ _ _ _ _ hg hg' _ _ _ _ _ _ _
        (fun he => hm fun e => (congrFun he _).trans (hl a e)) _,
      map_zero, faceSwap_tprod_of_ne _ _ _ _ _ _ _ hg₁ hg₁' _ _ _ _ _ _ _
        (fun he => hm fun e => congrFun he e) _, smul_zero]
  obtain ⟨a, rfl⟩ := hcover m hm
  rw [Finset.sum_eq_single a
    (fun a' _ hne => faceSwap_tprod_of_ne _ _ _ _ _ _ _ hg hg' _ _ _ _ _ _ _
      (fun he => hne (hinj he).symm) _)
    (fun he => absurd (Finset.mem_univ a) he)]
  obtain ⟨ψ', hψG, hψA⟩ := exists_swap_family hg'
    (N := fun f => (𝟙_ C ⟶ cellWord M o base Y (l a) f))
    (N' := fun f => (𝟙_ C ⟶ cellWord M' o' base' Y' (l' a) f))
    (fun g => Linear.rightComp k (𝟙_ C) (eqToHom (hw a g))) (vec a) ψ
  rw [faceSwap_tprod _ _ _ _ _ _ _ hg hg' _ _ _ _ _ _ _ ψ ψ' hψG hψA, map_smul, hT',
    ← hcoef, discLabelIncl_congr k _ _ (funext (hl a)), discLabelIncl_congr k _ _ (funext (hl' a))]
  set χ := MergePlan.mergedVertices ho hP h Y hY₀ hYk (fun e => (l a e).out) ψ with hχ
  set χ' := MergePlan.mergedVertices ho' hP' h' Y' hY₀' hYk' (fun e => (l' a e).out) ψ' with hχ'
  rw [faceSwap_tprod _ _ _ _ _ _ _ hg₁ hg₁' _ _ _ _ _ _ _ _ (fun f' => χ' f' ≫ eqToHom
      (congrArg (fun m => cellWord M₁' o₁' base₁' Y₁' m f') (funext (hl' a))))
    (fun g₁ => ?_) (fun i => ?_), smul_smul, smul_smul, mul_comm (c (l a))]
  · refine congrArg (· • _) (congrArg (· * c (l a)) (Finset.prod_congr rfl fun i _ => ?_))
    obtain ⟨hi, hi'⟩ := hk.kept_left i
    obtain ⟨_, he⟩ : ∃ e, χ (eA₁ i) ≫ eqToHom (congrArg (fun m => cellWord M₁ o₁ base₁ Y₁ m
        (eA₁ i)) (funext (hl a))) = ψ (eA i) ≫ eqToHom e := by
      simp only [hχ, MergePlan.mergedVertices, dif_neg hi, Category.assoc, eqToHom_trans]
      exact eqToHom_comp_congr ψ hi' _
    rw [he, hpair]
  · rcases hk.merged_or_kept g₁ with ⟨hn, hn'⟩ | ⟨hn, hn', g, hgk, hgk'⟩
    · simp only [hχ, hχ', MergePlan.mergedVertices, dif_pos hn, dif_pos hn']
      rw [MergePlan.vertex_congr P (funext hσ)
        (funext fun x => congrArg (fun i : SimpleClass C => i.out) (hband a x))
        (MergePlan.bandVertices hP Y (fun e => (l a e).out) ψ) _ fun j => ?_]
      · simp
      · obtain ⟨g, hj, hj'⟩ := hk.exists_cell j
        obtain ⟨he, he'⟩ := eq_comp_eqToHom_congr ψ ψ' hj hj' (hw a g) (hψG g)
        simp only [MergePlan.bandVertices, discHollow, dif_pos (hYc j), dif_pos (hYc' j), he']
        simp
    · obtain ⟨he, he'⟩ := eq_comp_eqToHom_congr ψ ψ' hgk hgk' (hw a g) (hψG g)
      simp only [hχ, hχ', MergePlan.mergedVertices, dif_neg hn, dif_neg hn', he']
      simp
  · obtain ⟨hi, hi'⟩ := hk.kept_right i
    simp only [hχ', MergePlan.mergedVertices, dif_neg hi, Category.assoc, eqToHom_trans]
    obtain ⟨_, he⟩ := eqToHom_comp_congr ψ' hi' _
    rw [he, hψA, hvec]

end TuraevViro.Excision
