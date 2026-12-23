import Canon.TangleGeneral.Values.Proofs.BaseStep.Attach
import Canon.TangleGeneral.Values.Proofs.Classes
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeElements

/-!
# Configurations of pairs from two cells

A cell with two intervals in the second direction, whose upper half is the long side of a cell with
two intervals in the first, gives a configuration of a pair with an idle lower left box: its long
box is that of the first cell and its upper row is the second cell.

## Main definitions

* `Supplements.pairConfiguration w r h`: the configuration.
-/

open CategoryTheory Simplicial Opposite
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Local (Face pairIndex pairRegion pairOld pairCell pairOld_le pairCell_le)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

/-- The map of indices in two directions with given entries. -/
def planeMap {K : Fin 2 → SimplexCategory} {a b : ℕ} (α : K 0 ⟶ ⦋a⦌) (β : K 1 ⟶ ⦋b⦌) :
    K ⟶ cellIndex a b := fun i => match i with
  | 0 => α
  | 1 => β

/-- The last vertex is kept apart from the others. -/
def splitLast : ⦋3⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨(![0, 0, 0, 1] : Fin 4 → Fin 2), by decide⟩

/-- The first two vertices are one. -/
def joinFirst : ⦋3⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.mkHom ⟨(![0, 0, 1, 2] : Fin 4 → Fin 3), by decide⟩

/-- The configuration over the long cell. -/
def toLongCell : pairIndex ⟶ cellIndex 1 2 :=
  planeMap splitLast (𝟙 ⦋2⦌)

/-- The configuration over the upper row. -/
def toUpperRow : pairIndex ⟶ cellIndex 2 1 :=
  planeMap joinFirst (SimplexCategory.σ (0 : Fin 2))

/-- The configuration over a box. -/
def toBox : pairIndex ⟶ cellIndex 1 1 :=
  planeMap splitLast (SimplexCategory.σ (0 : Fin 2))

/-- The faces outside the upper row which are not upper. -/
def lowerFaces : Faces pairIndex where
  carrier := {G | (2 : Fin 4) ∉ G.1 0 ∨ G.1 1 ⊆ ({0} : Finset (Fin 3))}
  lower' _ _ h h' := h'.imp (fun h₁ h₂ => h₁ (h.1 0 h₂)) fun h₁ => (h.1 1).trans h₁

/-- The upper faces. -/
def upperFaces : Faces pairIndex where
  carrier := {G | (0 : Fin 3) ∉ G.1 1}
  lower' _ _ h h' := fun h₂ => h' (h.1 1 h₂)

/-- The vertices of a face. -/
theorem mem_labelledFace {d : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ d) (i : Fin 2)
    (x : Fin ((d.unop i).len + 1)) : (f.unop i).toOrderHom x ∈ (labelledFace f).1 i :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- Maps out of the configuration which agree on the vertices of a face agree on the face. -/
theorem op_comp_eq {K K' : Fin 2 → SimplexCategory} {θ : pairIndex ⟶ K} {a : K' ⟶ K}
    {q : pairIndex ⟶ K'} {d : (Fin 2 → SimplexCategory)ᵒᵖ} {f : op pairIndex ⟶ d}
    (h₀ : ∀ y ∈ (labelledFace f).1 0,
      (θ 0).toOrderHom y = (a 0).toOrderHom ((q 0).toOrderHom y))
    (h₁ : ∀ y ∈ (labelledFace f).1 1,
      (θ 1).toOrderHom y = (a 1).toOrderHom ((q 1).toOrderHom y)) :
    θ.op ≫ f = a.op ≫ q.op ≫ f :=
  Quiver.Hom.unop_inj (funext fun i => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun x => match i with
      | 0 => h₀ _ (mem_labelledFace f 0 x)
      | 1 => h₁ _ (mem_labelledFace f 1 x))))

/-- The configuration consists of lower and upper faces. -/
theorem shape_pairRegion_le : shape pairRegion ≤ shape (lowerFaces ⊔ upperFaces) := by
  intro d l f hf
  by_cases h : (0 : Fin 3) ∈ (labelledFace f).1 1
  · refine Or.inl (or_iff_not_imp_left.2 fun h₂ => ?_)
    have h₂' := not_not.1 h₂
    have hl : (0 : Fin 1) ∈ (labelledFace f).2 := by
      rw [labelledFace_snd]
      exact Finset.mem_univ _
    exact (by decide : ∀ B : Finset (Fin 3), 0 ∈ B → ¬ ({0, 1} ⊆ B) → ¬ ({0, 2} ⊆ B) → B ⊆ {0})
      _ h (fun e => hf.1.1.1 ⟨hl, Finset.singleton_subset_iff.2 h₂', e⟩)
        fun e => hf.1.1.2 ⟨hl, Finset.singleton_subset_iff.2 h₂', e⟩
  · exact Or.inr h

variable {Z : TangleGeneral.Local.Diagram 2} (w : (Z.obj (op (cellIndex 1 2))) _⦋0⦌)
  (r : (Z.obj (op (cellIndex 2 1))) _⦋0⦌)

/-- The upper half of the first cell is the long side of the second. -/
def IsStacked : Prop :=
  (Z.map (planeMap (K := cellIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3))).op).app
      (op ⦋0⦌) w =
    (Z.map (planeMap (K := cellIndex 1 1) (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op).app
      (op ⦋0⦌) r

variable {w r}

/-- The two cells agree on the faces which are lower and upper. -/
theorem IsStacked.agree (h : IsStacked w r) :
    shapeMap (inf_le_left : lowerFaces ⊓ upperFaces ≤ _) ≫ (shape lowerFaces).ι ≫
        mapSpace.corepMap toLongCell.op ≫ elementHom w =
      shapeMap inf_le_right ≫ (shape upperFaces).ι ≫
        mapSpace.corepMap toUpperRow.op ≫ elementHom r := by
  ext d l ⟨f, hlow, hup⟩
  have e₁ : toLongCell.op ≫ f = (planeMap (K := cellIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.δ (0 : Fin 3))).op ≫ toBox.op ≫ f :=
    op_comp_eq (fun _ _ => rfl) fun y hy =>
      (by decide : ∀ y : Fin 3, y ≠ 0 → y = (SimplexCategory.δ (0 : Fin 3)).toOrderHom
        ((SimplexCategory.σ (0 : Fin 2)).toOrderHom y)) _ fun e => hup (e ▸ hy)
  have e₂ : toUpperRow.op ≫ f = (planeMap (K := cellIndex 1 1) (SimplexCategory.δ (1 : Fin 3))
      (𝟙 ⦋1⦌)).op ≫ toBox.op ≫ f :=
    op_comp_eq (fun y hy => (by decide : ∀ y : Fin 4, y ≠ 2 →
      (![0, 0, 1, 2] : Fin 4 → Fin 3) y = (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ((![0, 0, 0, 1] : Fin 4 → Fin 2) y)) _ fun e => hlow.elim (fun hn => hn (e ▸ hy)) fun hs =>
          hup (Finset.mem_singleton.1 (hs (mem_labelledFace f 1 0)) ▸ mem_labelledFace f 1 0))
      fun _ _ => rfl
  change (Z.obj d).map _ ((Z.map (toLongCell.op ≫ f)).app _ w) =
    (Z.obj d).map _ ((Z.map (toUpperRow.op ≫ f)).app _ r)
  rw [e₁, e₂, Z.map_comp _ (toBox.op ≫ f), NatTrans.comp_app_apply, h, ← NatTrans.comp_app_apply,
    ← Z.map_comp]

/-- The configuration of two cells. -/
def pairConfiguration (h : IsStacked w r) : (shape pairRegion).toDiagram ⟶ Z :=
  TangleGeneral.Local.Sub.homOfLE shape_pairRegion_le ≫
    (isPushout_shape_sup lowerFaces upperFaces).desc
      ((shape lowerFaces).ι ≫ mapSpace.corepMap toLongCell.op ≫ elementHom w)
      ((shape upperFaces).ι ≫ mapSpace.corepMap toUpperRow.op ≫ elementHom r) h.agree

/-- The configuration at a lower face. -/
theorem pairConfiguration_lower (h : IsStacked w r) {d : (Fin 2 → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (f : op pairIndex ⟶ d) (hf : labelledFace f ∈ pairRegion)
    (hl : labelledFace f ∈ lowerFaces) :
    ((pairConfiguration h).app d).app l ⟨f, hf⟩ =
      ((elementHom w).app d).app l (toLongCell.op ≫ f) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((isPushout_shape_sup lowerFaces upperFaces).inl_desc
      ((shape lowerFaces).ι ≫ mapSpace.corepMap toLongCell.op ≫ elementHom w)
      ((shape upperFaces).ι ≫ mapSpace.corepMap toUpperRow.op ≫ elementHom r) h.agree) d) l)
    ⟨f, hl⟩

/-- The configuration at an upper face. -/
theorem pairConfiguration_upper (h : IsStacked w r) {d : (Fin 2 → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (f : op pairIndex ⟶ d) (hf : labelledFace f ∈ pairRegion)
    (hu : labelledFace f ∈ upperFaces) :
    ((pairConfiguration h).app d).app l ⟨f, hf⟩ =
      ((elementHom r).app d).app l (toUpperRow.op ≫ f) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((isPushout_shape_sup lowerFaces upperFaces).inr_desc
      ((shape lowerFaces).ι ≫ mapSpace.corepMap toLongCell.op ≫ elementHom w)
      ((shape upperFaces).ι ≫ mapSpace.corepMap toUpperRow.op ≫ elementHom r) h.agree) d) l)
    ⟨f, hu⟩

section Old

variable {S : TangleGeneral.Local.Diagram 2} (i : S ⟶ Z)

/-- A face of a cell is in a subdiagram when a face over it is. -/
theorem elementHom_mem_range {K K' : Fin 2 → SimplexCategory} (a : K' ⟶ K)
    {z : (Z.obj (op K)) _⦋0⦌}
    (hz : (Z.map a.op).app (op ⦋0⦌) z ∈ Set.range ((i.app (op K')).app (op ⦋0⦌)))
    {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} {f : op K ⟶ d} (g : op K' ⟶ d)
    (e : f = a.op ≫ g) :
    ((elementHom z).app d).app l f ∈ Set.range ((i.app d).app l) := by
  obtain ⟨y, hy⟩ := hz
  refine ⟨((elementHom y).app d).app l g, ?_⟩
  subst e
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (elementHom_comp y i) d) l) g
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (corepMap_elementHom a.op z) d) l) g
  rw [← hy] at h₂
  exact h₁.trans h₂.symm

variable (w r)

/-- The faces of two cells outside the upper left box and the long box lie in a subdiagram: the
lower half and the first and last sides of the long cell, and the sides and the second box of the
upper row. -/
structure IsFilled : Prop where
  /-- The lower half of the long cell. -/
  lower : (Z.map (planeMap (K := cellIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3))).op).app
    (op ⦋0⦌) w ∈ Set.range ((i.app _).app (op ⦋0⦌))
  /-- The first side of the long cell. -/
  first : (Z.map (planeMap (K := cellIndex 0 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋2⦌)).op).app
    (op ⦋0⦌) w ∈ Set.range ((i.app _).app (op ⦋0⦌))
  /-- The last side of the long cell. -/
  last : (Z.map (planeMap (K := cellIndex 0 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋2⦌)).op).app
    (op ⦋0⦌) w ∈ Set.range ((i.app _).app (op ⦋0⦌))
  /-- The bottom of the upper row. -/
  bottom : (Z.map (planeMap (K := cellIndex 2 0) (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app
    (op ⦋0⦌) r ∈ Set.range ((i.app _).app (op ⦋0⦌))
  /-- The top of the upper row. -/
  top : (Z.map (planeMap (K := cellIndex 2 0) (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op).app
    (op ⦋0⦌) r ∈ Set.range ((i.app _).app (op ⦋0⦌))
  /-- The second box of the upper row. -/
  right : (Z.map (planeMap (K := cellIndex 1 1) (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op).app
    (op ⦋0⦌) r ∈ Set.range ((i.app _).app (op ⦋0⦌))

variable {i w r}

/-- The old data of the configuration lie in the subdiagram. -/
theorem IsFilled.mem_range (hf : IsFilled w r i) (h : IsStacked w r)
    {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (f : ((shape pairOld).toDiagram.obj d).obj l) :
    ((shapeMap (pairOld_le.trans pairCell_le) ≫ pairConfiguration h).app d).app l f ∈
      Set.range ((i.app d).app l) := by
  obtain ⟨f, hO⟩ := f
  have hl : (0 : Fin 1) ∈ (labelledFace f).2 := by
    rw [labelledFace_snd]
    exact Finset.mem_univ _
  have hA : ((labelledFace f).1 0).Nonempty := ⟨_, mem_labelledFace f 0 0⟩
  have hB : ((labelledFace f).1 1).Nonempty := ⟨_, mem_labelledFace f 1 0⟩
  have hs {y : Fin 4} : {y} ⊆ (labelledFace f).1 0 ↔ y ∈ (labelledFace f).1 0 :=
    Finset.singleton_subset_iff
  by_cases h0 : (0 : Fin 3) ∈ (labelledFace f).1 1
  · by_cases h2 : (2 : Fin 3) ∈ (labelledFace f).1 1
    · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ (labelledFace f).1 1 :=
        Finset.insert_subset h0 (Finset.singleton_subset_iff.2 h2)
      have n2 : (2 : Fin 4) ∉ (labelledFace f).1 0 := fun e =>
        hO.1.1.1.1.1.2 ⟨hl, hs.2 e, hsub⟩
      refine Set.mem_of_eq_of_mem (pairConfiguration_lower h f _ (Or.inl n2)) ?_
      rcases (by decide : ∀ A : Finset (Fin 4), A.Nonempty → 2 ∉ A → 1 ∉ A → ¬{0, 3} ⊆ A →
        A ⊆ {0} ∨ A ⊆ {3}) _ hA n2 (fun e => hO.1.1.1.2 ⟨hl, hs.2 e, hsub⟩)
          (fun e => hO.1.2 ⟨hl, e, hsub⟩) with h' | h'
      · refine elementHom_mem_range i _ hf.first ((planeMap (K := pairIndex) (a := 0)
          (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0) (𝟙 ⦋2⦌)).op ≫ f)
            (op_comp_eq (fun y hy => ?_) fun _ _ => rfl)
        obtain rfl := Finset.mem_singleton.1 (h' hy)
        rfl
      · refine elementHom_mem_range i _ hf.last ((planeMap (K := pairIndex) (a := 0)
          (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0) (𝟙 ⦋2⦌)).op ≫ f)
            (op_comp_eq (fun y hy => ?_) fun _ _ => rfl)
        obtain rfl := Finset.mem_singleton.1 (h' hy)
        rfl
    · have hlow : labelledFace f ∈ lowerFaces := by
        refine (by decide : ∀ B : Finset (Fin 3), 0 ∈ B → 2 ∉ B → {0, 1} ⊆ B ∨ B ⊆ {0}) _ h0 h2
          |>.imp (fun e e' => hO.1.1.1.1.1.1 ⟨hl, hs.2 e', e⟩) id
      refine Set.mem_of_eq_of_mem (pairConfiguration_lower h f _ hlow) ?_
      refine elementHom_mem_range i _ hf.lower ((planeMap (K := pairIndex) (a := 1)
        (toLongCell 0) (SimplexCategory.σ (1 : Fin 2))).op ≫ f)
          (op_comp_eq (fun _ _ => rfl) fun y hy => ?_)
      exact (by decide : ∀ y : Fin 3, y ≠ 2 → y = (SimplexCategory.δ (2 : Fin 3)).toOrderHom
        ((SimplexCategory.σ (1 : Fin 2)).toOrderHom y)) _ fun e => h2 (e ▸ hy)
  · have hfirst (h' : (labelledFace f).1 0 ⊆ ({0} : Finset (Fin 4))) :
        ((shapeMap (pairOld_le.trans pairCell_le) ≫ pairConfiguration h).app d).app l ⟨f, hO⟩ ∈
          Set.range ((i.app d).app l) := by
      refine Set.mem_of_eq_of_mem (pairConfiguration_lower h f _ (Or.inl fun e =>
        (by decide : (2 : Fin 4) ≠ 0) (Finset.mem_singleton.1 (h' e)))) ?_
      refine elementHom_mem_range i _ hf.first ((planeMap (K := pairIndex) (a := 0)
        (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0) (𝟙 ⦋2⦌)).op ≫ f)
          (op_comp_eq (fun y hy => ?_) fun _ _ => rfl)
      obtain rfl := Finset.mem_singleton.1 (h' hy)
      rfl
    rcases (by decide : ∀ B : Finset (Fin 3), B.Nonempty → 0 ∉ B →
      B ⊆ {1} ∨ B ⊆ {2} ∨ {1, 2} ⊆ B) _ hB h0 with h' | h' | h'
    · refine Set.mem_of_eq_of_mem (pairConfiguration_upper h f _ h0) ?_
      refine elementHom_mem_range i _ hf.bottom ((planeMap (K := pairIndex) (b := 0)
        (toUpperRow 0) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).op ≫ f)
          (op_comp_eq (fun _ _ => rfl) fun y hy => ?_)
      obtain rfl := Finset.mem_singleton.1 (h' hy)
      rfl
    · refine Set.mem_of_eq_of_mem (pairConfiguration_upper h f _ h0) ?_
      refine elementHom_mem_range i _ hf.top ((planeMap (K := pairIndex) (b := 0)
        (toUpperRow 0) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).op ≫ f)
          (op_comp_eq (fun _ _ => rfl) fun y hy => ?_)
      obtain rfl := Finset.mem_singleton.1 (h' hy)
      rfl
    · rcases (by decide : ∀ A : Finset (Fin 4), A.Nonempty → 1 ∉ A → ¬{0, 3} ⊆ A → ¬{0, 2} ⊆ A →
        A ⊆ {0} ∨ A ⊆ {2, 3}) _ hA (fun e => hO.1.1.1.1.2 ⟨hl, hs.2 e, h'⟩)
          (fun e => hO.1.1.2 ⟨hl, e, h'⟩) (fun e => hO.2 ⟨hl, e, h'⟩) with h'' | h''
      · exact hfirst h''
      · refine Set.mem_of_eq_of_mem (pairConfiguration_upper h f _ h0) ?_
        refine elementHom_mem_range i _ hf.right (toBox.op ≫ f)
          (op_comp_eq (fun y hy => ?_) fun _ _ => rfl)
        rcases Finset.mem_insert.1 (h'' hy) with rfl | e
        · rfl
        · obtain rfl := Finset.mem_singleton.1 e
          rfl

end Old

end Supplements
