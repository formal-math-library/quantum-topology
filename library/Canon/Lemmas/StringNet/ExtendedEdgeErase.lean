/-
Erasing an edge under a coloured graph on an extended surface, away from the embedded discs.
-/
import Canon.Lemmas.StringNet.EdgeNetBijective
import Canon.Lemmas.StringNet.ExtendedSpace

/-!
# Erasing an edge under a coloured graph on an extended surface

Let `M'` be the combinatorial map `M` with the edge of the dart `d` erased, and let the 2-cells
of `M'` carry boundary values `Y'`, so that the 2-cell `f` of `M` carries the value of the 2-cell
of `M'` that it becomes. When the new 2-cell is an ordinary one, the vertices in the two 2-cells
at the erased edge are contracted as on a closed surface (`StringNet.eraseVertex`), and the
vertices in the other 2-cells, the embedded discs among them, are kept. This file defines the
new vertices, and the vertices with the edge added again, and proves that they are linear,
natural in the legs and inverse to each other.

## Main definitions

* `StringNet.hollowVertex`: the vertices in the ordinary 2-cells, and zero in the discs.
* `StringNet.extendedEraseVertex`, `StringNet.extendedAddVertex`: the vertices with the edge
  erased, and with the edge added.

## Main results

* `StringNet.extendedEraseVertex_natural`: morphisms on the legs pass to the new vertices.
* `StringNet.extendedEraseVertex_addVertex`, `StringNet.extendedAddVertex_eraseVertex`: adding
  and erasing the edge are inverse to each other for an invertible cap.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Hollow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The source of the vertex of an ordinary 2-cell is the unit object. -/
theorem discSource_eq_unit {y : Option (Center C)} (h : y = none) : discSource y = 𝟙_ C := by
  subst h
  rfl

variable [Preadditive C] {F : Type t} {W : F → C}

/-- The vertices of a coloured graph of an extended surface in the ordinary 2-cells, read as
morphisms from the unit object, and zero in the embedded discs. -/
noncomputable def hollowVertex (Y : F → Option (Center C)) (ψ : ∀ f, discSource (Y f) ⟶ W f)
    (f : F) : 𝟙_ C ⟶ W f :=
  open Classical in
  if h : Y f = none then eqToHom (discSource_eq_unit h).symm ≫ ψ f else 0

/-- The hollow vertex of an ordinary 2-cell is its vertex. -/
theorem hollowVertex_of_eq {Y : F → Option (Center C)} (ψ : ∀ f, discSource (Y f) ⟶ W f) {f : F}
    (h : Y f = none) : hollowVertex Y ψ f = eqToHom (discSource_eq_unit h).symm ≫ ψ f :=
  dif_pos h

/-- Hollow vertices are natural in the legs. -/
theorem hollowVertex_comp {W₂ : F → C} (Y : F → Option (Center C))
    (ψ : ∀ f, discSource (Y f) ⟶ W f) (u : ∀ f, W f ⟶ W₂ f) (f : F) :
    hollowVertex Y (fun g => ψ g ≫ u g) f = hollowVertex Y ψ f ≫ u f := by
  unfold hollowVertex
  split
  · rw [Category.assoc]
  · rw [Limits.zero_comp]

/-- Hollow vertices are additive. -/
theorem hollowVertex_add (Y : F → Option (Center C)) {ψ ψ₁ ψ₂ : ∀ f, discSource (Y f) ⟶ W f}
    {f : F} (hf : ψ f = ψ₁ f + ψ₂ f) :
    hollowVertex Y ψ f = hollowVertex Y ψ₁ f + hollowVertex Y ψ₂ f := by
  unfold hollowVertex
  split
  · rw [hf, Preadditive.comp_add]
  · rw [add_zero]

/-- Hollow vertices are homogeneous. -/
theorem hollowVertex_smul {k : Type w} [Semiring k] [Linear k C] (Y : F → Option (Center C))
    {ψ ψ₁ : ∀ f, discSource (Y f) ⟶ W f} {f : F} {c : k} (hf : ψ f = c • ψ₁ f) :
    hollowVertex Y ψ f = c • hollowVertex Y ψ₁ f := by
  unfold hollowVertex
  split
  · rw [hf, Linear.comp_smul]
  · rw [smul_zero]

/-- Equal vertices have equal hollow vertices. -/
theorem hollowVertex_congr (Y : F → Option (Center C)) {ψ ψ₁ : ∀ f, discSource (Y f) ⟶ W f}
    {f : F} (hf : ψ f = ψ₁ f) : hollowVertex Y ψ f = hollowVertex Y ψ₁ f := by
  unfold hollowVertex
  rw [hf]

end Hollow

section Compatible

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The two faces at the erased edge become the same face. -/
theorem EraseCompatible.faceMap_face_flip (hc : EraseCompatible M M' ι d o o' base base') :
    hc.1.faceMap (M.face (M.flip d)) = hc.1.faceMap (M.face d) :=
  (hc.1.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)

/-- A face other than the two faces at the erased edge does not become the new face. -/
theorem EraseCompatible.faceMap_ne (hc : EraseCompatible M M' ι d o o' base base') {f : F}
    (h1 : f ≠ M.face d) (h2 : f ≠ M.face (M.flip d)) :
    hc.1.faceMap f ≠ hc.1.faceMap (M.face d) := by
  intro h
  rcases (hc.1.faceMap_eq_iff _ _).1 h with h | ⟨h, -⟩
  · exact h1 h
  · exact h.elim h1 h2

end Compatible

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y' : F' → Option (Center C)}

/-- The vertices of the coloured graph on the extended surface of `M'` obtained from a coloured
graph on that of `M` by erasing the edge of `d`, when the new face is an ordinary 2-cell: in the
new face the contraction of the two vertices at the erased edge (`StringNet.eraseVertex`), in
every other face the vertex of the given graph. -/
noncomputable def extendedEraseVertex (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (ψ : ∀ f : F, discSource (Y' (hc.1.faceMap f)) ⟶
      listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f))) (f' : F') :
    discSource (Y' f') ⟶
      listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')) :=
  open Classical in
  if hx : ι (base' f') = (M.rot⁻¹ * M.flip) d then
    eqToHom (discSource_eq_unit (by rw [hc.eq_faceMap_of_new f' hx, hY])) ≫
      eraseVertex hc Q ev (hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ) f'
  else
    eqToHom (by rw [hc.faceMap_face_base' f']) ≫ ψ (M.face (ι (base' f'))) ≫
      eqToHom (hc.listObj_old Q f' hx).symm

/-- The vertices of the coloured graph on the extended surface of `M` obtained from a coloured
graph on that of `M'` by adding the edge of `d`: in the two faces at the edge those of
`StringNet.addVertex`, in every other face the vertex of the given graph. -/
noncomputable def extendedAddVertex (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (Q : Bool → E → C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    (ψ : ∀ f' : F', discSource (Y' f') ⟶
      listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')))
    (f : F) : discSource (Y' (hc.1.faceMap f)) ⟶
      listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f)) :=
  open Classical in
  if hf : f = M.face d ∨ f = M.face (M.flip d) then
    eqToHom (discSource_eq_unit (by
        rcases hf with rfl | rfl
        · exact hY
        · rw [hc.faceMap_face_flip, hY])) ≫
      addVertex hc Q c m (hollowVertex Y' ψ) f
  else
    ψ (hc.1.faceMap f) ≫
      eqToHom (by rw [hc.listObj_old Q _ (hc.not_new_faceMap f (not_or.1 hf).1 (not_or.1 hf).2),
        hc.face_base'_faceMap f (not_or.1 hf).1 (not_or.1 hf).2])

omit [Preadditive C] in
/-- In the new face the vertices with the edge erased only depend on the vertices in the two
faces at the erased edge. -/
theorem eraseVertex_congr_of_new (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    {χ₁ χ₂ : ∀ f : F, 𝟙_ C ⟶ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f))}
    (h1 : χ₁ (M.face d) = χ₂ (M.face d)) (h2 : χ₁ (M.face (M.flip d)) = χ₂ (M.face (M.flip d)))
    {f' : F'} (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d) :
    eraseVertex hc Q ev χ₁ f' = eraseVertex hc Q ev χ₂ f' := by
  simp only [eraseVertex, dif_pos hx, h1, h2]

omit [Preadditive C] in
/-- In the two faces at the added edge the vertices with the edge added only depend on the
vertex in the new face. -/
theorem addVertex_congr_of_new (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    {χ₁ χ₂ : ∀ f' : F',
      𝟙_ C ⟶ listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f'))}
    (h : χ₁ (hc.1.faceMap (M.face d)) = χ₂ (hc.1.faceMap (M.face d)))
    {f : F} (hf : f = M.face d ∨ f = M.face (M.flip d)) :
    addVertex hc Q c m χ₁ f = addVertex hc Q c m χ₂ f := by
  by_cases h1 : f = M.face d
  · simp only [addVertex, dif_pos h1]
  · simp only [addVertex, dif_neg h1, dif_pos (hf.resolve_left h1), h]

omit [Preadditive C] in
/-- Morphisms on the legs of a face that does not meet the erased edge are the same in the two
maps. -/
theorem listMap_comp_eqToHom_old (hc : EraseCompatible M M' ι d o o' base base')
    {Q Q₂ : Bool → E → C} (G : ∀ b e, Q b e ⟶ Q₂ b e) (f' : F')
    (hx : ι (base' f') ≠ (M.rot⁻¹ * M.flip) d) :
    listMap (fun y => G (o.1 y) (M.edge y)) (walk M (base (M.face (ι (base' f'))))) ≫
        eqToHom (hc.listObj_old Q₂ f' hx).symm =
      eqToHom (hc.listObj_old Q f' hx).symm ≫
        listMap (fun x => G (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')) := by
  have hG : ∀ x : D', G (o'.1 x) (hc.1.edgeMap (M'.edge x)) ≫ eqToHom (hc.obj_eq Q₂ x) =
      eqToHom (hc.obj_eq Q x) ≫ G (o.1 (ι x)) (M.edge (ι x)) := by
    intro x
    have key : ∀ (b b' : Bool) (e e' : E) (hb : b = b') (he : e = e'),
        G b e ≫ eqToHom (by rw [hb, he]) = eqToHom (by rw [hb, he]) ≫ G b' e' := by
      intro b b' e e' hb he
      subst hb he
      simp
    exact key _ _ _ _ (hc.2.1 x) (hc.1.edgeMap_edge x)
  have key := listMap_comp_eqToHom (P' := fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x)))
    (Q' := fun x => Q₂ (o'.1 x) (hc.1.edgeMap (M'.edge x)))
    (P := fun y => Q (o.1 y) (M.edge y)) (Q := fun y => Q₂ (o.1 y) (M.edge y))
    (hc.obj_eq Q) (hc.obj_eq Q₂) (fun x => G (o'.1 x) (hc.1.edgeMap (M'.edge x)))
    (fun y => G (o.1 y) (M.edge y)) hG (hc.map_walk_old f' hx)
  rw [← cancel_epi (eqToHom (hc.listObj_old Q f' hx)), ← Category.assoc, ← key,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- Morphisms on the legs of the vertices pass to the legs of the vertices with the edge
erased and into the pairing. -/
theorem extendedEraseVertex_natural (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) {Q Q₂ : Bool → E → C}
    (G : ∀ b e, Q b e ⟶ Q₂ b e)
    (ev : Q₂ (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q₂ (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (ψ : ∀ f : F, discSource (Y' (hc.1.faceMap f)) ⟶
      listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f))) (f' : F') :
    extendedEraseVertex hc hY Q₂ ev
        (fun f => ψ f ≫ listMap (fun y => G (o.1 y) (M.edge y)) (walk M (base f))) f' =
      extendedEraseVertex hc hY Q
          ((G (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ₘ G (o.1 d) (M.edge d)) ≫ ev) ψ f' ≫
        listMap (fun x => G (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')) := by
  by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
  · simp only [extendedEraseVertex, dif_pos hx]
    rw [Category.assoc, ← eraseVertex_natural hc G ev]
    exact congrArg (fun χ => _ ≫ eraseVertex hc Q₂ ev χ f')
      (funext fun f => hollowVertex_comp (fun f => Y' (hc.1.faceMap f)) ψ _ f)
  · simp only [extendedEraseVertex, dif_neg hx, Category.assoc]
    rw [listMap_comp_eqToHom_old hc G f' hx]

section Linear

variable [MonoidalPreadditive C]

/-- When one vertex of a graph is a sum, only the vertex in the face that it becomes changes,
and it is the sum. -/
theorem extendedEraseVertex_add (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    {ψ ψ₁ ψ₂ : ∀ f : F, discSource (Y' (hc.1.faceMap f)) ⟶
      listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f))}
    (f : F) (h : ∀ g, g ≠ f → ψ₁ g = ψ g ∧ ψ₂ g = ψ g) (hf : ψ f = ψ₁ f + ψ₂ f) :
    (∀ f', f' ≠ hc.1.faceMap f →
      extendedEraseVertex hc hY Q ev ψ₁ f' = extendedEraseVertex hc hY Q ev ψ f' ∧
      extendedEraseVertex hc hY Q ev ψ₂ f' = extendedEraseVertex hc hY Q ev ψ f') ∧
    extendedEraseVertex hc hY Q ev ψ (hc.1.faceMap f) =
      extendedEraseVertex hc hY Q ev ψ₁ (hc.1.faceMap f) +
        extendedEraseVertex hc hY Q ev ψ₂ (hc.1.faceMap f) := by
  refine ⟨fun f' hne => ?_, ?_⟩
  · by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
    · have hnew := hc.eq_faceMap_of_new f' hx
      have h1 : M.face d ≠ f := fun e => hne (hnew.trans (congrArg hc.1.faceMap e))
      have h2 : M.face (M.flip d) ≠ f := fun e =>
        hne (hnew.trans (hc.faceMap_face_flip.symm.trans (congrArg hc.1.faceMap e)))
      simp only [extendedEraseVertex, dif_pos hx]
      exact ⟨congrArg (_ ≫ ·) (eraseVertex_congr_of_new hc Q ev
          (hollowVertex_congr _ (h _ h1).1) (hollowVertex_congr _ (h _ h2).1) hx),
        congrArg (_ ≫ ·) (eraseVertex_congr_of_new hc Q ev
          (hollowVertex_congr _ (h _ h1).2) (hollowVertex_congr _ (h _ h2).2) hx)⟩
    · have hu : M.face (ι (base' f')) ≠ f := fun e =>
        hne ((hc.faceMap_face_base' f').symm.trans (congrArg hc.1.faceMap e))
      simp only [extendedEraseVertex, dif_neg hx, (h _ hu).1, (h _ hu).2, and_self]
  · by_cases hx : ι (base' (hc.1.faceMap f)) = (M.rot⁻¹ * M.flip) d
    · simp only [extendedEraseVertex, dif_pos hx]
      rw [← Preadditive.comp_add]
      refine congrArg (_ ≫ ·) ?_
      have hf12 : f = M.face d ∨ f = M.face (M.flip d) := by
        by_contra hno
        exact hc.not_new_faceMap f (not_or.1 hno).1 (not_or.1 hno).2 hx
      simp only [eraseVertex, dif_pos hx]
      rcases hf12 with rfl | rfl
      · rw [hollowVertex_add _ hf, hollowVertex_congr _ (h _ hc.1.face_ne.symm).1,
          hollowVertex_congr _ (h _ hc.1.face_ne.symm).2, Preadditive.add_comp, contractLeg_add,
          MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
      · rw [hollowVertex_add _ hf, hollowVertex_congr _ (h _ hc.1.face_ne).1,
          hollowVertex_congr _ (h _ hc.1.face_ne).2, Preadditive.add_comp, Preadditive.add_comp]
    · have hu : M.face (ι (base' (hc.1.faceMap f))) = f := by
        rcases (hc.1.faceMap_eq_iff _ _).1 (hc.faceMap_face_base' (hc.1.faceMap f)) with e | ⟨e, -⟩
        · exact e
        · exact absurd ((hc.new_iff _).1 e) hx
      simp only [extendedEraseVertex, dif_neg hx]
      have key : ∀ (g : F) (_ : g = f) {W : C}
          (h₁ : discSource (Y' (hc.1.faceMap f)) = discSource (Y' (hc.1.faceMap g)))
          (h₂ : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base g)) = W),
          eqToHom h₁ ≫ ψ g ≫ eqToHom h₂ =
            eqToHom h₁ ≫ ψ₁ g ≫ eqToHom h₂ + eqToHom h₁ ≫ ψ₂ g ≫ eqToHom h₂ := by
        intro g hg W h₁ h₂
        subst hg
        rw [hf, Preadditive.add_comp, Preadditive.comp_add]
      exact key _ hu _ _

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- When one vertex of a graph is multiplied by a scalar, only the vertex in the face that it
becomes changes, and it is multiplied by the scalar. -/
theorem extendedEraseVertex_smul (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    {ψ ψ₁ : ∀ f : F, discSource (Y' (hc.1.faceMap f)) ⟶
      listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f))}
    (f : F) (c : k) (h : ∀ g, g ≠ f → ψ₁ g = ψ g) (hf : ψ f = c • ψ₁ f) :
    (∀ f', f' ≠ hc.1.faceMap f →
      extendedEraseVertex hc hY Q ev ψ₁ f' = extendedEraseVertex hc hY Q ev ψ f') ∧
    extendedEraseVertex hc hY Q ev ψ (hc.1.faceMap f) =
      c • extendedEraseVertex hc hY Q ev ψ₁ (hc.1.faceMap f) := by
  refine ⟨fun f' hne => ?_, ?_⟩
  · by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
    · have hnew := hc.eq_faceMap_of_new f' hx
      have h1 : M.face d ≠ f := fun e => hne (hnew.trans (congrArg hc.1.faceMap e))
      have h2 : M.face (M.flip d) ≠ f := fun e =>
        hne (hnew.trans (hc.faceMap_face_flip.symm.trans (congrArg hc.1.faceMap e)))
      simp only [extendedEraseVertex, dif_pos hx]
      exact congrArg (_ ≫ ·) (eraseVertex_congr_of_new hc Q ev
        (hollowVertex_congr _ (h _ h1)) (hollowVertex_congr _ (h _ h2)) hx)
    · have hu : M.face (ι (base' f')) ≠ f := fun e =>
        hne ((hc.faceMap_face_base' f').symm.trans (congrArg hc.1.faceMap e))
      simp only [extendedEraseVertex, dif_neg hx, h _ hu]
  · by_cases hx : ι (base' (hc.1.faceMap f)) = (M.rot⁻¹ * M.flip) d
    · simp only [extendedEraseVertex, dif_pos hx]
      rw [← Linear.comp_smul]
      refine congrArg (_ ≫ ·) ?_
      have hf12 : f = M.face d ∨ f = M.face (M.flip d) := by
        by_contra hno
        exact hc.not_new_faceMap f (not_or.1 hno).1 (not_or.1 hno).2 hx
      simp only [eraseVertex, dif_pos hx]
      rcases hf12 with rfl | rfl
      · rw [hollowVertex_smul _ hf, hollowVertex_congr _ (h _ hc.1.face_ne.symm), Linear.smul_comp,
          contractLeg_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
      · rw [hollowVertex_smul _ hf, hollowVertex_congr _ (h _ hc.1.face_ne), Linear.smul_comp,
          Linear.smul_comp]
    · have hu : M.face (ι (base' (hc.1.faceMap f))) = f := by
        rcases (hc.1.faceMap_eq_iff _ _).1 (hc.faceMap_face_base' (hc.1.faceMap f)) with e | ⟨e, -⟩
        · exact e
        · exact absurd ((hc.new_iff _).1 e) hx
      simp only [extendedEraseVertex, dif_neg hx]
      have key : ∀ (g : F) (_ : g = f) {W : C}
          (h₁ : discSource (Y' (hc.1.faceMap f)) = discSource (Y' (hc.1.faceMap g)))
          (h₂ : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base g)) = W),
          eqToHom h₁ ≫ ψ g ≫ eqToHom h₂ = c • (eqToHom h₁ ≫ ψ₁ g ≫ eqToHom h₂) := by
        intro g hg W h₁ h₂
        subst hg
        rw [hf, Linear.smul_comp, Linear.comp_smul]
      exact key _ hu _ _

end Linear

/-- Erasing the edge under a graph with the edge added gives the graph back, when the morphism
to the new strand followed by the mate of the cap is the identity. -/
theorem extendedEraseVertex_addVertex (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    (hm : (m ≫ eqToHom (obj_flip_eq M o Q d)) ≫ contractLeg ev c = 𝟙 _)
    (ψ : ∀ f' : F', discSource (Y' f') ⟶
      listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f'))) :
    extendedEraseVertex hc hY Q ev (extendedAddVertex hc hY Q c m ψ) = ψ := by
  funext f'
  by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
  · have hY₁ : Y' (hc.1.faceMap (M.face (M.flip d))) = none := by
      rw [hc.faceMap_face_flip, hY]
    simp only [extendedEraseVertex, dif_pos hx]
    rw [eraseVertex_congr_of_new hc Q ev (χ₂ := addVertex hc Q c m (hollowVertex Y' ψ)) ?_ ?_ hx,
      eraseVertex_addVertex hc Q ev c m hm, hollowVertex_of_eq ψ
        (by rw [hc.eq_faceMap_of_new f' hx, hY]), eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    · rw [hollowVertex_of_eq (Y := fun f => Y' (hc.1.faceMap f)) _ hY]
      simp only [extendedAddVertex, dif_pos (Or.inl rfl), eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · rw [hollowVertex_of_eq (Y := fun f => Y' (hc.1.faceMap f)) _ hY₁]
      simp only [extendedAddVertex, dif_pos (Or.inr rfl), eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
  · have hf := (hc.new_iff f').not.2 hx
    have key : ∀ (g : F') (hg : g = f')
        (h₁ : discSource (Y' f') = discSource (Y' g))
        (h₂ : listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' g)) =
          listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f'))),
        eqToHom h₁ ≫ ψ g ≫ eqToHom h₂ = ψ f' := by
      intro g hg h₁ h₂
      subst hg
      simp
    simp only [extendedEraseVertex, dif_neg hx, extendedAddVertex, dif_neg hf, Category.assoc,
      eqToHom_trans]
    exact key _ (hc.faceMap_face_base' f') _ _

/-- Adding the edge again under a graph with the edge erased gives the graph back, when its
vertex in the face of `d` is the cap. -/
theorem extendedAddVertex_eraseVertex (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    (hm : contractLeg ev c ≫ m ≫ eqToHom (obj_flip_eq M o Q d) = 𝟙 _)
    (χ : ∀ f : F, discSource (Y' (hc.1.faceMap f)) ⟶
      listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f)))
    (hχ : hollowVertex (fun f => Y' (hc.1.faceMap f)) χ (M.face d) ≫
      (castIso _ hc.walk_face).hom = c) :
    extendedAddVertex hc hY Q c m (extendedEraseVertex hc hY Q ev χ) = χ := by
  funext f
  by_cases hf : f = M.face d ∨ f = M.face (M.flip d)
  · have hYf : Y' (hc.1.faceMap f) = none := by
      rcases hf with rfl | rfl
      · exact hY
      · rw [hc.faceMap_face_flip, hY]
    simp only [extendedAddVertex, dif_pos hf]
    rw [addVertex_congr_of_new hc Q c m
        (χ₂ := eraseVertex hc Q ev (hollowVertex (fun f => Y' (hc.1.faceMap f)) χ)) ?_ hf,
      addVertex_eraseVertex hc Q ev c m hm _ hχ,
      hollowVertex_of_eq (Y := fun f => Y' (hc.1.faceMap f)) _ hYf,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hollowVertex_of_eq _ hY]
    simp only [extendedEraseVertex, dif_pos hc.new_faceMap, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  · obtain ⟨h1, h2⟩ := not_or.1 hf
    have key : ∀ (g : F) (hg : g = f)
        (h₁ : discSource (Y' (hc.1.faceMap f)) = discSource (Y' (hc.1.faceMap g)))
        (h₂ : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base g)) =
          listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f))),
        eqToHom h₁ ≫ χ g ≫ eqToHom h₂ = χ f := by
      intro g hg h₁ h₂
      subst hg
      simp
    simp only [extendedAddVertex, dif_neg hf, extendedEraseVertex,
      dif_neg (hc.not_new_faceMap f h1 h2), Category.assoc, eqToHom_trans]
    exact key _ (hc.face_base'_faceMap f h1 h2) _ _

section AddLinear

/-- When one vertex of a graph is a sum, exactly one vertex of the graph with the edge added
changes, and it is the sum. -/
theorem extendedAddVertex_add (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (Q : Bool → E → C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    {ψ ψ₁ ψ₂ : ∀ f' : F', discSource (Y' f') ⟶
      listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f'))}
    (f' : F') (h : ∀ g, g ≠ f' → ψ₁ g = ψ g ∧ ψ₂ g = ψ g) (hf : ψ f' = ψ₁ f' + ψ₂ f') :
    ∃ f₀ : F,
      (∀ f, f ≠ f₀ → extendedAddVertex hc hY Q c m ψ₁ f = extendedAddVertex hc hY Q c m ψ f ∧
        extendedAddVertex hc hY Q c m ψ₂ f = extendedAddVertex hc hY Q c m ψ f) ∧
      extendedAddVertex hc hY Q c m ψ f₀ =
        extendedAddVertex hc hY Q c m ψ₁ f₀ + extendedAddVertex hc hY Q c m ψ₂ f₀ := by
  obtain ⟨f₀, hf₀, hout, hin⟩ := hc.exists_user' f'
  refine ⟨f₀, fun f hne => ?_, ?_⟩
  · by_cases h12 : f = M.face d ∨ f = M.face (M.flip d)
    · simp only [extendedAddVertex, dif_pos h12]
      by_cases h1 : f = M.face d
      · simp only [addVertex, dif_pos h1, and_self]
      · have hu := (hout f hne h1).1 (h12.resolve_left h1)
        exact ⟨congrArg (_ ≫ ·) (addVertex_congr_of_new hc Q c m
            (hollowVertex_congr _ (h _ hu).1) h12),
          congrArg (_ ≫ ·) (addVertex_congr_of_new hc Q c m
            (hollowVertex_congr _ (h _ hu).2) h12)⟩
    · have hu := (hout f hne (not_or.1 h12).1).2 (not_or.1 h12).2
      simp only [extendedAddVertex, dif_neg h12, (h _ hu).1, (h _ hu).2, and_self]
  · rcases hin with ⟨h2, hu⟩ | ⟨h2, hu⟩
    · subst hu
      simp only [extendedAddVertex, dif_pos (Or.inr h2), addVertex, dif_neg hf₀, dif_pos h2]
      rw [hollowVertex_add _ hf, Preadditive.add_comp, Preadditive.comp_add]
    · subst hu
      simp only [extendedAddVertex, dif_neg (not_or.2 ⟨hf₀, h2⟩)]
      rw [hf, Preadditive.add_comp]

variable {k : Type w} [Semiring k] [Linear k C]

/-- When one vertex of a graph is multiplied by a scalar, exactly one vertex of the graph with
the edge added changes, and it is multiplied by the scalar. -/
theorem extendedAddVertex_smul (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (Q : Bool → E → C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    {ψ ψ₁ : ∀ f' : F', discSource (Y' f') ⟶
      listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f'))}
    (f' : F') (a : k) (h : ∀ g, g ≠ f' → ψ₁ g = ψ g) (hf : ψ f' = a • ψ₁ f') :
    ∃ f₀ : F,
      (∀ f, f ≠ f₀ → extendedAddVertex hc hY Q c m ψ₁ f = extendedAddVertex hc hY Q c m ψ f) ∧
      extendedAddVertex hc hY Q c m ψ f₀ = a • extendedAddVertex hc hY Q c m ψ₁ f₀ := by
  obtain ⟨f₀, hf₀, hout, hin⟩ := hc.exists_user' f'
  refine ⟨f₀, fun f hne => ?_, ?_⟩
  · by_cases h12 : f = M.face d ∨ f = M.face (M.flip d)
    · simp only [extendedAddVertex, dif_pos h12]
      by_cases h1 : f = M.face d
      · simp only [addVertex, dif_pos h1]
      · have hu := (hout f hne h1).1 (h12.resolve_left h1)
        exact congrArg (_ ≫ ·)
          (addVertex_congr_of_new hc Q c m (hollowVertex_congr _ (h _ hu)) h12)
    · have hu := (hout f hne (not_or.1 h12).1).2 (not_or.1 h12).2
      simp only [extendedAddVertex, dif_neg h12, h _ hu]
  · rcases hin with ⟨h2, hu⟩ | ⟨h2, hu⟩
    · subst hu
      simp only [extendedAddVertex, dif_pos (Or.inr h2), addVertex, dif_neg hf₀, dif_pos h2]
      rw [hollowVertex_smul _ hf, Linear.smul_comp, Linear.comp_smul]
    · subst hu
      simp only [extendedAddVertex, dif_neg (not_or.2 ⟨hf₀, h2⟩)]
      rw [hf, Linear.smul_comp]

end AddLinear

end Vertex

end StringNet
