import Canon.Lemmas.StringNet.WordPairing
import Canon.Lemmas.TuraevViro.GluedFaces
import Canon.TuraevViro.CellInvariant

/-!
# The evaluation pairing of an interior 2-cell

The colours of the other side of an interior 2-cell are the colours of the cell seen from outside
its 3-cell, so they are the dual space. This gives the evaluation pairing of the two sides, and it
does not depend on the side from which it is formed.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.sidePairing`: the evaluation pairing.

## Main results

* `TuraevViro.CombinatorialThreeManifold.sidePairing_comm`: it is symmetric.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  (X : M.toCellGluing.MEdge → C)

/-- The label seen along a dart of a boundary sphere. -/
def sideLabel (d : Σ p, M.Dart p) : C :=
  signed (o.1 d) (X (M.toCellGluing.edgeOf d))

/-- The label seen along the other dart of the edge of a dart in the same sphere. -/
def backLabel (d : Σ p, M.Dart p) : C :=
  M.sideLabel o X (M.toCellGluing.flip d)

/-- The dart glued to an interior dart runs along the same edge of the manifold. -/
theorem edgeOf_glue {d : Σ p, M.Dart p} (hd : M.toCellGluing.IsInterior d) :
    M.toCellGluing.edgeOf (M.glue d) = M.toCellGluing.edgeOf d :=
  (Quot.sound (r := M.toCellGluing.SameEdge) ⟨d, hd, rfl, rfl⟩).symm

/-- The other dart of an edge has the same edge. -/
theorem edgeOf_flip (d : Σ p, M.Dart p) :
    M.toCellGluing.edgeOf (M.toCellGluing.flip d) = M.toCellGluing.edgeOf d :=
  congrArg (fun e => Quot.mk _ (Sigma.mk d.1 e)) ((M.sphere d.1).edge_flip_eq d.2)

/-- The other dart has the opposite sign. -/
theorem backLabel_eq (d : Σ p, M.Dart p) :
    M.backLabel o X d = signed (!o.1 d) (X (M.toCellGluing.edgeOf d)) := by
  rw [backLabel, sideLabel, o.2.1, M.edgeOf_flip]

/-- The glued dart has the opposite sign. -/
theorem sideLabel_glue {d : Σ p, M.Dart p} (hd : M.toCellGluing.IsInterior d) :
    M.sideLabel o X (M.glue d) = signed (!o.1 d) (X (M.toCellGluing.edgeOf d)) := by
  rw [sideLabel, o.2.2 d hd, M.edgeOf_glue hd]

/-- The word of a 2-cell is the product of the labels of its sides. -/
theorem word_eq (i : Σ p, M.Face p) :
    boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2 =
      listObj (M.sideLabel o X) (M.sides b i) := by
  rw [M.sides_eq_map_walk, listObj_map]
  rfl

/-- The word of a 2-cell seen from outside. -/
theorem mirrorWord_eq [PivotalCategoryB C] (i : Σ p, M.Face p) :
    boundaryWord (M.sphere i.1).mirror (mirrorOrientation (M.sphere i.1) (o.onCell i.1))
        (mirrorBase (M.sphere i.1) (b.1 i.1)).1 (M.cellLabel X i.1) i.2 =
      listObj (M.backLabel o X) (M.sides b i).reverse := by
  rw [boundaryWord_mirror, M.sides_eq_map_walk, ← List.map_reverse, listObj_map]
  rfl

/-- The sides of an interior 2-cell are interior. -/
theorem isInterior_of_mem_sides {i : Σ p, M.Face p} (h : M.partner b i ≠ i)
    {d : Σ p, M.Dart p} (hd : d ∈ M.sides b i) : M.toCellGluing.IsInterior d := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  refine (M.isInterior_congr (d := M.firstSide b i) ?_).1 (M.isInterior_firstSide b h)
  simp [sides, M.faceOf_step_iterate]

/-- The word of the other side of an interior 2-cell is the word of the cell seen from
outside. -/
theorem partnerWord_eq [PivotalCategoryB C] {i : Σ p, M.Face p} (h : M.partner b i ≠ i) :
    boundaryWord (M.sphere (M.partner b i).1) (o.onCell _) (b.1 _).1
        (M.cellLabel X _) (M.partner b i).2 =
      boundaryWord (M.sphere i.1).mirror (mirrorOrientation (M.sphere i.1) (o.onCell i.1))
        (mirrorBase (M.sphere i.1) (b.1 i.1)).1 (M.cellLabel X i.1) i.2 := by
  rw [M.word_eq, M.mirrorWord_eq, M.sides_partner b h]
  have hmem := fun d (hd : d ∈ (M.sides b i).reverse) =>
    M.isInterior_of_mem_sides b h (List.mem_reverse.1 hd)
  generalize (M.sides b i).reverse = l at hmem ⊢
  induction l with
  | nil => rfl
  | cons d l ih =>
    change M.sideLabel o X (M.glue d) ⊗ listObj _ (l.map M.glue) = _ ⊗ listObj _ l
    rw [ih fun e he => hmem e (List.mem_cons_of_mem _ he), M.sideLabel_glue o X (hmem d (by simp)),
      ← M.backLabel_eq]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C] [IsFusion k C]

/-- The evaluation `H(c', l) ⊗ H(c'', l) → k` of an interior 2-cell with the sides `c' = i` and
`c'' = M.partner b i`, where `H(c'', l)` is the dual space of `H(c', l)`. -/
noncomputable def sidePairing (i : Σ p, M.Face p) (h : M.partner b i ≠ i) :
    M.faceColours o b X i →ₗ[k] M.faceColours o b X (M.partner b i) →ₗ[k] k :=
  ((M.coFaceColours k o b X i.1 i.2).toLinearMap ∘ₗ
    Linear.rightComp k (𝟙_ C) (eqToHom (M.partnerWord_eq o b X h))).flip

/-- The evaluation is the scalar of the nested pairing. -/
theorem sidePairing_spec (i : Σ p, M.Face p) (h : M.partner b i ≠ i)
    (ψ : M.faceColours o b X i) (φ : M.faceColours o b X (M.partner b i)) :
    (λ_ (𝟙_ C)).inv ≫ ((φ ≫ eqToHom (M.partnerWord_eq o b X h)) ⊗ₘ ψ) ≫
        (wordDuality (M.sphere i.1) (o.onCell i.1) (M.cellLabel X i.1) (b.1 i.1) i.2).evaluation =
      M.sidePairing o b X k i h ψ φ • 𝟙 (𝟙_ C) :=
  faceDuality_spec (M.sphere i.1) (o.onCell i.1) k (M.cellLabel X i.1) (b.1 i.1) i.2 _ ψ

/-- The nested pairing of the sides, among all darts. -/
@[instance_reducible]
def backDuality (d : Σ p, M.Dart p) : ExactPairing (M.sideLabel o X d) (M.backLabel o X d) :=
  legDuality (M.sphere d.1) (o.onCell d.1) (M.cellLabel X d.1) d.2

omit [Preadditive C] [IsFusion k C] in
/-- The evaluation of a 2-cell is the nested pairing of its sides among all darts. -/
theorem heq_wordDuality_evaluation (i : Σ p, M.Face p) :
    HEq (wordDuality (M.sphere i.1) (o.onCell i.1) (M.cellLabel X i.1) (b.1 i.1) i.2).evaluation
      (wordEval (M.sideLabel o X) (M.backLabel o X) (M.backDuality o X) (M.sides b i)) := by
  have key : ∀ {T T' A : C} (e : T = T') (ε : T' ⊗ A ⟶ 𝟙_ C),
      HEq ((eqToIso e).hom ▷ A ≫ ε) ε := by
    rintro T T' A rfl ε
    simp
  refine (key (boundaryWord_mirror _ _ _ _ _) _).trans ?_
  rw [M.sides_eq_map_walk]
  exact (heq_wordEval_map (Sigma.mk i.1) (h := M.sideLabel o X) (h' := M.backLabel o X)
    (M.backDuality o X) (fun x => M.backDuality o X ⟨i.1, x⟩) (fun _ => rfl) _).symm

/-- **The evaluation of an interior 2-cell does not depend on the side from which it is
formed.** -/
theorem sidePairing_comm [MonoidalPreadditive C] [MonoidalLinear k C] (i : Σ p, M.Face p)
    (h : M.partner b i ≠ i) (h' : M.partner b (M.partner b i) ≠ M.partner b i)
    (ψ : M.faceColours o b X i) (φ : M.faceColours o b X (M.partner b i))
    (ψ' : M.faceColours o b X (M.partner b (M.partner b i))) (hψ : HEq ψ' ψ) :
    M.sidePairing o b X k (M.partner b i) h' φ ψ' = M.sidePairing o b X k i h ψ φ := by
  have hunit := IsFusion.unit_end (k := k) (C := C)
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap hunit) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← M.sidePairing_spec, ← M.sidePairing_spec]
  let L := {d : Σ p, M.Dart p // M.toCellGluing.IsInterior d}
  let l : List L := (M.sides b i).attach.map fun d =>
    ⟨d.1, M.isInterior_of_mem_sides b h d.2⟩
  have hl : l.map Subtype.val = M.sides b i := by simp [l]
  let s : L → Bool := fun d => o.1 d.1
  let Z : L → C := fun d => X (M.toCellGluing.edgeOf d.1)
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  have hsd : ∀ {b₁ : Bool} {Z₁ : C} {T : C} (e : T = signed (!b₁) Z₁),
      HEq ((eqToIso e).hom ▷ signed b₁ Z₁ ≫ (signedDuality b₁ Z₁).evaluation)
        (signedDuality b₁ Z₁).evaluation := by
    rintro b₁ Z₁ T rfl
    simp
  have hsd' : ∀ (b₁ : Bool) (Z₁ : C), HEq (signedDuality (!b₁) Z₁).evaluation
      (signedDualityBack b₁ Z₁).evaluation := by
    rintro (_ | _) Z₁ <;> rfl
  have hp₁ : ∀ d : L, HEq (M.backDuality o X d.1).evaluation
      (signedDuality (s d) (Z d)).evaluation := fun d => hsd _
  have hp₂ : ∀ d : L, HEq (M.backDuality o X (M.glue d.1)).evaluation
      (signedDualityBack (s d) (Z d)).evaluation := fun d => by
    refine (hsd _).trans ?_
    change HEq (signedDuality (o.1 (M.glue d.1)) (X (M.toCellGluing.edgeOf (M.glue d.1)))).evaluation _
    rw [o.2.2 d.1 d.2, M.edgeOf_glue d.2]
    exact hsd' _ _
  have h₁ := (M.heq_wordDuality_evaluation o b X i).trans
    (by
      rw [← hl]
      exact heq_wordEval_congr Subtype.val (M.backDuality o X) (funext fun d => rfl)
        (funext fun d => M.backLabel_eq o X d.1) hp₁ l :
      HEq (wordEval (M.sideLabel o X) (M.backLabel o X) (M.backDuality o X) (M.sides b i))
        (wordEval (fun d => signed (s d) (Z d)) (fun d => signed (!s d) (Z d))
          (fun d => signedDuality (s d) (Z d)) l))
  have hl' : M.sides b (M.partner b i) = l.reverse.map fun d : L => M.glue d.1 := by
    rw [M.sides_partner b h, ← hl, ← List.map_reverse, List.map_map]
    rfl
  have h₂ := (M.heq_wordDuality_evaluation o b X (M.partner b i)).trans
    (by
      rw [hl']
      exact heq_wordEval_congr (fun d : L => M.glue d.1) (M.backDuality o X)
        (funext fun d => M.sideLabel_glue o X d.2)
        (funext fun d => (M.backLabel_eq o X _).trans (by
          rw [o.2.2 d.1 d.2, M.edgeOf_glue d.2, Bool.not_not]))
        hp₂ l.reverse :
      HEq (wordEval (M.sideLabel o X) (M.backLabel o X) (M.backDuality o X)
          (M.sides b (M.partner b i)))
        (wordEval (fun d => signed (!s d) (Z d)) (fun d => signed (s d) (Z d))
          (fun d => signedDualityBack (s d) (Z d)) l.reverse))
  have hA : boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2 =
      listObj (fun d => signed (s d) (Z d)) l := by
    rw [M.word_eq, ← hl, listObj_map]
    rfl
  have hB : boundaryWord (M.sphere (M.partner b i).1) (o.onCell _) (b.1 _).1
      (M.cellLabel X _) (M.partner b i).2 =
      listObj (fun d => signed (!s d) (Z d)) l.reverse := by
    rw [M.word_eq, hl', listObj_map]
    exact congrArg (fun g => listObj g l.reverse)
      (funext fun d => M.sideLabel_glue o X d.2)
  have hBm := (M.partnerWord_eq o b X h).symm.trans hB
  have hAm : boundaryWord (M.sphere (M.partner b i).1).mirror
      (mirrorOrientation (M.sphere (M.partner b i).1) (o.onCell _))
      (mirrorBase (M.sphere (M.partner b i).1) (b.1 _)).1 (M.cellLabel X _) (M.partner b i).2 =
      listObj (fun d => signed (s d) (Z d)) l.reverse.reverse := by
    rw [M.mirrorWord_eq, hl', ← List.map_reverse, listObj_map]
    exact congrArg (fun g => listObj g l.reverse.reverse)
      (funext fun d => (M.backLabel_eq o X _).trans (by
        rw [o.2.2 d.1 d.2, M.edgeOf_glue d.2, Bool.not_not]))
  rw [pairing_congr hB hAm h₂ (φ' := (ψ' ≫ eqToHom (M.partnerWord_eq o b X h')) ≫ eqToHom hAm)
      (key _ _).symm (ψ' := φ ≫ eqToHom hB) (key _ _).symm,
    pairing_congr hA hBm h₁ (φ' := (φ ≫ eqToHom (M.partnerWord_eq o b X h)) ≫ eqToHom hBm)
      (key _ _).symm (ψ' := ψ ≫ eqToHom hA) (key _ _).symm]
  have hφ : (φ ≫ eqToHom (M.partnerWord_eq o b X h)) ≫ eqToHom hBm = φ ≫ eqToHom hB := by
    rw [Category.assoc, eqToHom_trans]
  rw [hφ]
  exact (signed_pairing_symm hunit s Z l (φ ≫ eqToHom hB) (ψ ≫ eqToHom hA) _
    (((key _ _).trans ((key _ _).trans hψ)).trans (key _ _).symm)).symm

end TuraevViro.CombinatorialThreeManifold
