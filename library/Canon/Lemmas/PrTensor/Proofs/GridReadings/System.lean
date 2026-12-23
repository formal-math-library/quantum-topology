/-
The plane without constraints of a Segal diagram of grids.
-/
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Boxes
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Coherent
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.GridSystem

/-!
# The plane of a Segal diagram

The categories of a Segal diagram of the grids in a product of two ordinals at the grids of one box,
with the compositions that the grids of two boxes define, are a plane up to its constraints.  The
categories at the pairs of chains form a system over it, from which the constraints arise.

## Main definitions

* `PrTensor.IsSegalDiagram.prePlane`: the categories and their compositions.
* `PrTensor.IsSegalDiagram.gridSystem`: the categories at the pairs of chains.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.TensModel BraidedDualizability.BrTensModel

namespace PrTensor.IsSegalDiagram

variable {I : Fin 2 → SimplexCategory} {k : Type u} [Field k]
  {X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)} (hX : IsSegalDiagram X)

section Chains

variable {P : Type} [Preorder P] {i j l : P} (h : i ≤ j) (h' : j ≤ l)

/-- The first two elements of a chain of three elements. -/
theorem chain₂_comp₀₁ : (chain₂ h h').comp (chain₁ le₀₁) = chain₁ h :=
  OrderHom.ext _ _ (funext fun s => match s with
    | 0 => rfl
    | 1 => rfl)

/-- The last two elements of a chain of three elements. -/
theorem chain₂_comp₁₂ : (chain₂ h h').comp (chain₁ le₁₂) = chain₁ h' :=
  OrderHom.ext _ _ (funext fun s => match s with
    | 0 => rfl
    | 1 => rfl)

/-- The outer elements of a chain of three elements. -/
theorem chain₂_comp₀₂ : (chain₂ h h').comp (chain₁ le₀₂) = chain₁ (h.trans h') :=
  OrderHom.ext _ _ (funext fun s => match s with
    | 0 => rfl
    | 1 => rfl)

/-- The element of a chain of one element, taken twice. -/
theorem chain₀_comp (i : P) : (chain₀ i).comp (chain₁ (le_refl (0 : Fin 1))) = chain₁ (le_refl i) :=
  OrderHom.ext _ _ (funext fun s => match s with
    | 0 => rfl
    | 1 => rfl)

/-- Two elements of a chain. -/
theorem comp_chain₁ {R : Type} [Preorder R] (x : P →o R) :
    x.comp (chain₁ h) = chain₁ (x.monotone h) :=
  OrderHom.ext _ _ (funext fun s => match s with
    | 0 => rfl
    | 1 => rfl)

end Chains

/-- The code of the category at a pair of chains of two elements. -/
abbrev boxCode (x : Fin 2 →o Fin ((I 0).len + 1)) (y : Fin 2 →o Fin ((I 1).len + 1)) : PrCode k :=
  hX.code (len_pairGrid x y)

section Halvings

variable {i j l : Fin ((I 0).len + 1)} (h : i ≤ j) (h' : j ≤ l) {p q r : Fin ((I 1).len + 1)}
  (g : p ≤ q) (g' : q ≤ r)

/-- A box that is divided by a line in the second direction. -/
theorem isHalving₁ : IsHalving (len_pairGrid (chain₁ h) (chain₁ g))
    (len_pairGrid (chain₁ h') (chain₁ g)) (len_pairGrid (chain₁ (h.trans h')) (chain₁ g))
    (pairMap.{u} (y := chain₁ g) (chain₁ le₀₁) OrderHom.id (chain₂_comp₀₁ h h') rfl)
    (pairMap (y := chain₁ g) (chain₁ le₁₂) OrderHom.id (chain₂_comp₁₂ h h') rfl)
    (pairMap (y := chain₁ g) (chain₁ le₀₂) OrderHom.id (chain₂_comp₀₂ h h') rfl) :=
  isHalving_fst _ _ _

/-- A box that is divided by a line in the first direction. -/
theorem isHalving₂ : IsHalving (len_pairGrid (chain₁ h) (chain₁ g))
    (len_pairGrid (chain₁ h) (chain₁ g')) (len_pairGrid (chain₁ h) (chain₁ (g.trans g')))
    (pairMap.{u} (x := chain₁ h) OrderHom.id (chain₁ le₀₁) rfl (chain₂_comp₀₁ g g'))
    (pairMap (x := chain₁ h) OrderHom.id (chain₁ le₁₂) rfl (chain₂_comp₁₂ g g'))
    (pairMap (x := chain₁ h) OrderHom.id (chain₁ le₀₂) rfl (chain₂_comp₀₂ g g')) :=
  isHalving_snd _ _ _

end Halvings

/-- The categories and the compositions of a Segal diagram. -/
def prePlane : PrePlane k (Fin ((I 0).len + 1)) (Fin ((I 1).len + 1)) where
  row _ _ g :=
    { hom := fun _ _ h => hX.boxCode (chain₁ h) (chain₁ g)
      comp := fun h h' => hX.product _ _ _ (isHalving₁ h h' g)
      cocontinuous_left := fun h h' =>
        hX.isCocontinuousLinear_product_obj _ _ _ (isHalving₁ h h' g)
      cocontinuous_right := fun h h' =>
        hX.isCocontinuousLinear_product_flip_obj _ _ _ (isHalving₁ h h' g)
      unit := fun i =>
        haveI := isEmpty_cell_fst.{u} (chain₀ i) (chain₁ g)
        hX.unit _ (pairMap (y := chain₁ g) (chain₁ (le_refl 0)) OrderHom.id (chain₀_comp i) rfl) }
  vcomp g g' _ _ h := hX.product _ _ _ (isHalving₂ h g g')
  vcocontinuous_left g g' _ _ h := hX.isCocontinuousLinear_product_obj _ _ _ (isHalving₂ h g g')
  vcocontinuous_right g g' _ _ h :=
    hX.isCocontinuousLinear_product_flip_obj _ _ _ (isHalving₂ h g g')
  vunit p _ _ h :=
    haveI := isEmpty_cell_snd.{u} (chain₁ h) (chain₀ p)
    hX.unit _ (pairMap (x := chain₁ h) OrderHom.id (chain₁ (le_refl 0)) rfl (chain₀_comp p))

section System

variable {m n : ℕ}

/-- The cell of an object at a pair of chains of two elements. -/
def boxCell (x : Fin 2 →o Fin ((I 0).len + 1)) (y : Fin 2 →o Fin ((I 1).len + 1)) :
    (totalDiagram X).value (pairGrid x y) ⥤
      hX.prePlane.Cell (x 0) (x 1) (x.monotone le₀₁') (y 0) (y 1) (y.monotone le₀₁') :=
  (totalDiagram X).arrow (pairMap OrderHom.id OrderHom.id (chain₁_eta x _).symm
    (chain₁_eta y _).symm) ⋙ hX.toCode (len_pairGrid _ _)

variable {x : Fin (m + 1) →o Fin ((I 0).len + 1)} {y : Fin (n + 1) →o Fin ((I 1).len + 1)}

/-- The cells of the restriction of an object to a pair of chains of two elements. -/
def boxCellIso (f : Fin 2 →o Fin (m + 1)) (e : Fin 2 →o Fin (n + 1))
    (h : x.comp f = chain₁ (x.monotone (f.monotone le₀₁')))
    (g : y.comp e = chain₁ (y.monotone (e.monotone le₀₁'))) :
    (totalDiagram X).arrow (pairMap f e rfl rfl) ⋙ hX.boxCell (x.comp f) (y.comp e) ≅
      (totalDiagram X).arrow (pairMap f e h g) ⋙ hX.toCode (len_pairGrid _ _) :=
  Functor.isoWhiskerRight ((totalDiagram X).arrowComp (pairMap_comp (x := x) (y := y) (f := f)
    (e := e) (f' := OrderHom.id) (e' := OrderHom.id) rfl rfl
    (chain₁_eta (x.comp f) _).symm (chain₁_eta (y.comp e) _).symm rfl rfl h g))
      (hX.toCode (len_pairGrid _ _))

/-- The cells over two boxes next to each other in the first direction are composed. -/
def compNatIso (x : Fin 3 →o Fin ((I 0).len + 1)) (y : Fin 2 →o Fin ((I 1).len + 1)) :=
  hX.productNatIso (isHalving₁ (x.monotone le₀₁) (x.monotone le₁₂) (y.monotone le₀₁'))
    (p := pairMap (x := x) (y := y) OrderHom.id OrderHom.id (chain₂_eta x _ _).symm
      (chain₁_eta y _).symm)
    (pairMap_id_comp _ _ rfl (chain₁_eta OrderHom.id le₀₁').symm _ _ _ _)
    (pairMap_id_comp _ _ rfl (chain₁_eta OrderHom.id le₀₁').symm _ _ _ _)
    (pairMap_id_comp _ _ rfl (chain₁_eta OrderHom.id le₀₁').symm _ _ _ _)
    (hX.boxCellIso (x := x) (y := y) (chain₁ le₀₁) (chain₁ le₀₁')
      (comp_chain₁ le₀₁ x) (comp_chain₁ le₀₁' y))
    (hX.boxCellIso (x := x) (y := y) (chain₁ le₁₂) (chain₁ le₀₁')
      (comp_chain₁ le₁₂ x) (comp_chain₁ le₀₁' y))
    (hX.boxCellIso (x := x) (y := y) (chain₁ le₀₂) (chain₁ le₀₁')
      (comp_chain₁ le₀₂ x) (comp_chain₁ le₀₁' y))

/-- The cells over two boxes next to each other in the second direction are composed. -/
def vcompNatIso (x : Fin 2 →o Fin ((I 0).len + 1)) (y : Fin 3 →o Fin ((I 1).len + 1)) :=
  hX.productNatIso (isHalving₂ (x.monotone le₀₁') (y.monotone le₀₁) (y.monotone le₁₂))
    (p := pairMap (x := x) (y := y) OrderHom.id OrderHom.id (chain₁_eta x _).symm
      (chain₂_eta y _ _).symm)
    (pairMap_id_comp _ _ (chain₁_eta OrderHom.id le₀₁').symm rfl _ _ _ _)
    (pairMap_id_comp _ _ (chain₁_eta OrderHom.id le₀₁').symm rfl _ _ _ _)
    (pairMap_id_comp _ _ (chain₁_eta OrderHom.id le₀₁').symm rfl _ _ _ _)
    (hX.boxCellIso (x := x) (y := y) (chain₁ le₀₁') (chain₁ le₀₁)
      (comp_chain₁ le₀₁' x) (comp_chain₁ le₀₁ y))
    (hX.boxCellIso (x := x) (y := y) (chain₁ le₀₁') (chain₁ le₁₂)
      (comp_chain₁ le₀₁' x) (comp_chain₁ le₁₂ y))
    (hX.boxCellIso (x := x) (y := y) (chain₁ le₀₁') (chain₁ le₀₂)
      (comp_chain₁ le₀₁' x) (comp_chain₁ le₀₂ y))

/-- The cell over a box that is degenerate in the first direction is the unit. -/
def unitNatIso₁ (x : Fin 1 →o Fin ((I 0).len + 1)) (y : Fin 2 →o Fin ((I 1).len + 1)) :
    (Functor.const _).obj ((hX.prePlane.row (y 0) (y 1) (y.monotone le₀₁')).unit (x 0)) ≅
      (totalDiagram X).arrow (pairMap (chain₁ (le_refl 0)) (chain₁ le₀₁') rfl rfl) ⋙
        hX.boxCell (x.comp (chain₁ (le_refl 0))) (y.comp (chain₁ le₀₁')) :=
  haveI := isEmpty_cell_fst.{u} (chain₀ (x 0)) (chain₁ (y.monotone le₀₁'))
  hX.unitNatIso (o := pairMap (y := chain₁ (y.monotone le₀₁')) (chain₁ (le_refl 0)) OrderHom.id
      (chain₀_comp (x 0)) rfl)
    (p := pairMap (x := x) (y := y) OrderHom.id OrderHom.id (chain₀_eta x).symm
      (chain₁_eta y _).symm)
    (pairMap_id_comp _ _ rfl (chain₁_eta OrderHom.id le₀₁').symm _ _ _ _)
    (hX.boxCellIso (x := x) (y := y) (chain₁ (le_refl 0)) (chain₁ le₀₁')
      (comp_chain₁ (le_refl 0) x) (comp_chain₁ le₀₁' y))

/-- The cell over a box that is degenerate in the second direction is the unit. -/
def unitNatIso₂ (x : Fin 2 →o Fin ((I 0).len + 1)) (y : Fin 1 →o Fin ((I 1).len + 1)) :
    (Functor.const _).obj (hX.prePlane.vunit (y 0) (x 0) (x 1) (x.monotone le₀₁')) ≅
      (totalDiagram X).arrow (pairMap (chain₁ le₀₁') (chain₁ (le_refl 0)) rfl rfl) ⋙
        hX.boxCell (x.comp (chain₁ le₀₁')) (y.comp (chain₁ (le_refl 0))) :=
  haveI := isEmpty_cell_snd.{u} (chain₁ (x.monotone le₀₁')) (chain₀ (y 0))
  hX.unitNatIso (o := pairMap (x := chain₁ (x.monotone le₀₁')) OrderHom.id (chain₁ (le_refl 0))
      rfl (chain₀_comp (y 0)))
    (p := pairMap (x := x) (y := y) OrderHom.id OrderHom.id (chain₁_eta x _).symm
      (chain₀_eta y).symm)
    (pairMap_id_comp _ _ (chain₁_eta OrderHom.id le₀₁').symm rfl _ _ _ _)
    (hX.boxCellIso (x := x) (y := y) (chain₁ le₀₁') (chain₁ (le_refl 0))
      (comp_chain₁ le₀₁' x) (comp_chain₁ (le_refl 0) y))

/-- The cells of the objects at a pair of chains over the pairs of steps. -/
def steps (x : Fin (m + 1) →o Fin ((I 0).len + 1)) (y : Fin (n + 1) →o Fin ((I 1).len + 1)) :
    (totalDiagram X).value (pairGrid x y) ⥤ ∀ c : Fin m × Fin n,
      hX.prePlane.Cell (x c.1.castSucc) (x c.1.succ) (x.monotone Fin.castSucc_lt_succ.le)
        (y c.2.castSucc) (y c.2.succ) (y.monotone Fin.castSucc_lt_succ.le) :=
  Functor.pi' fun c => (totalDiagram X).arrow (pairMap (chain₁ (Fin.castSucc_lt_succ (i := c.1)).le)
    (chain₁ (Fin.castSucc_lt_succ (i := c.2)).le) rfl rfl) ⋙ hX.boxCell _ _

/-- The inclusion of a step is inert. -/
theorem chain₁_step_val {r : ℕ} (s : Fin r) (i : Fin 2) :
    (chain₁ (Fin.castSucc_lt_succ (i := s)).le i : ℕ) =
      chain₁ (Fin.castSucc_lt_succ (i := s)).le 0 + i := match i with
  | 0 => rfl
  | 1 => rfl

/-- The restrictions of a pair of chains to its unit boxes. -/
abbrev stepParts (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)) :=
  hX.parts (s := pairGrid x y) (K := Fin m × Fin n)
    (fun c => pairMap (chain₁ (Fin.castSucc_lt_succ (i := c.1)).le)
      (chain₁ (Fin.castSucc_lt_succ (i := c.2)).le) (comp_chain₁ _ x) (comp_chain₁ _ y))
    fun _ => len_pairGrid _ _

/-- Isomorphic functors to the factors give isomorphic functors to a product. -/
def piIso {K : Type} {C : K → Type (u + 1)} [∀ c, Category.{u} (C c)] {E : Type (u + 1)}
    [Category.{u} E] {F G : ∀ c, E ⥤ C c} (α : ∀ c, F c ≅ G c) : Functor.pi' F ≅ Functor.pi' G :=
  NatIso.pi' α

/-- An object at a pair of chains is determined by its cells, and every family of cells occurs. -/
instance isEquivalence_steps (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)) : (hX.steps x y).IsEquivalence :=
  have h : (hX.stepParts x y).IsSpine := hX.isSpine_parts _ (pairCellEquiv m n)
    (fun c => isInert_pairMap _ _ (chain₁_step_val c.1) (chain₁_step_val c.2))
    fun c => cutCell_pairMap (i := c.1) (j := c.2) _ _ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have := h.isEquivalence
  Functor.isEquivalence_of_iso (F := (hX.stepParts x y).images (hX.stepParts x y).part)
    (piIso fun c => (hX.boxCellIso (x := x) (y := y) (chain₁ (Fin.castSucc_lt_succ (i := c.1)).le)
      (chain₁ (Fin.castSucc_lt_succ (i := c.2)).le) (comp_chain₁ _ x) (comp_chain₁ _ y)).symm)

/-- The categories at the pairs of chains, with the compositions of a Segal diagram. -/
def gridSystem : GridSystem.{u + 1} hX.prePlane where
  obj x y := (totalDiagram X).value (pairGrid x y)
  category x y := inferInstance
  map x y f e := (totalDiagram X).arrow (pairMap f e rfl rfl)
  mapComp x y f e f' e' := (totalDiagram X).arrowComp (pairMap_comp rfl rfl rfl rfl rfl rfl rfl rfl)
  mapComp_assoc x y f e f' e' f'' e'' V := (isCoherent_totalDiagram X).arrowComp_assoc _ _ _ _ V
  cell x y := hX.boxCell x y
  compIso x y V := (hX.compNatIso x y).app V
  compIso_naturality x y V V' φ := hX.bimap_product_comp
    (isHalving₁ (x.monotone le₀₁) (x.monotone le₁₂) (y.monotone le₀₁')) (hX.compNatIso x y) φ
  vcompIso x y V := (hX.vcompNatIso x y).app V
  vcompIso_naturality x y V V' φ := hX.bimap_product_comp
    (isHalving₂ (x.monotone le₀₁') (y.monotone le₀₁) (y.monotone le₁₂)) (hX.vcompNatIso x y) φ
  unitIso x y V := (hX.unitNatIso₁ x y).app V
  unitIso_naturality x y V V' φ :=
    ((hX.unitNatIso₁ x y).hom.naturality φ).symm.trans (Category.id_comp _)
  vunitIso x y V := (hX.unitNatIso₂ x y).app V
  vunitIso_naturality x y V V' φ :=
    ((hX.unitNatIso₂ x y).hom.naturality φ).symm.trans (Category.id_comp _)
  exists_obj x y c :=
    ⟨(hX.steps x y).objPreimage fun p => c p.1 p.2, fun s u => ⟨(Pi.isoApp
      ((hX.steps x y).objObjPreimageIso fun p => c p.1 p.2) (s, u)).symm⟩⟩
  exists_hom x y V V' f := by
    obtain ⟨φ, hφ⟩ := (hX.steps x y).map_surjective (X := V) (Y := V') fun p => f p.1 p.2
    exact ⟨φ, fun s u => congrFun hφ (s, u)⟩
  hom_ext x y V V' φ ψ h := (hX.steps x y).map_injective (funext fun p => h p.1 p.2)

end System

end PrTensor.IsSegalDiagram
