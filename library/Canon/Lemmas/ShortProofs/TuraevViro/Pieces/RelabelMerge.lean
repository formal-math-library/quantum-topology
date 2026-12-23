/-
The merging of a band and a relabelling of the cells.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandErasure
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.SwapMerge
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelVertex

/-!
# Merged bands of relabelled decompositions

A relabelling that keeps the orientations along a band commutes with merging the band by one
plan, whatever it does to the other cells.

## Main results

* `TuraevViro.Excision.CellRelabel.state_merge`: **relabelling commutes with merging.**
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t s

noncomputable section

namespace TuraevViro.Excision

variable {α D V E F D₂ V₂ E₂ F₂ D' V' E' F' D₂' V₂' E₂' F₂' : Type t} {J : Type s}
  [Finite D] [Finite D₂] [Finite D'] [Finite D₂']
  {M : CombinatorialMapB D V E F} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {M' : CombinatorialMapB D' V' E' F'} {M₂' : CombinatorialMapB D₂' V₂' E₂' F₂'}
  {word : J → List α} {L : List α} {P : MergePlan word L} {emb : α → D} {cell : J → F}
  {cell₂ : J → F₂} {ι : D' → D} {ι₂ : D₂' → D₂} {f₀ : F'} {f₂ : F₂'} {keep : F' → F}
  {keep₂ : F₂' → F₂} {em : E' → E} {em₂ : E₂' → E₂}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {base₂' : {b : F₂' → D₂' // ∀ f, M₂'.face (b f) = f}}

/-- The first side is the head of a walk carried to a list. -/
theorem apply_eq_of_map_walk {D₀ V₀ E₀ F₀ : Type t} [Finite D₀]
    {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀} {β : Type t} {φ : D₀ → β} {c : D₀} {l : List β}
    (h : (walk M₀ c).map φ = l) : l.head? = some (φ c) := by
  rw [← h, List.head?_map, head?_walk]
  rfl

namespace CellRelabel

variable {R : CellRelabel M M₂} {R' : CellRelabel M' M₂'}
  (hP : P.IsBand M base.1 emb cell) (hM : P.IsMerged M base.1 emb cell M' base'.1 ι f₀ keep em)
  (hP₂ : P.IsBand M₂ base₂.1 (R.dart ∘ emb) cell₂)
  (hM₂ : P.IsMerged M₂ base₂.1 (R.dart ∘ emb) cell₂ M₂' base₂'.1 ι₂ f₂ keep₂ em₂)
  (hι : ∀ x, ι₂ (R'.dart x) = R.dart (ι x)) (hf₀ : R'.face f₀ = f₂)

include hP hP₂ in
/-- The first sides of the band correspond. -/
theorem dart_base_cell (j : J) : R.dart (base.1 (cell j)) = base₂.1 (cell₂ j) := by
  have h₁ := apply_eq_of_map_walk (φ := R.dart) (l := (word j).map (R.dart ∘ emb))
    (c := base.1 (cell j)) (by rw [← hP.walk_eq, List.map_map])
  have h₂ := apply_eq_of_map_walk (φ := id) (l := (word j).map (R.dart ∘ emb))
    (c := base₂.1 (cell₂ j)) (by rw [List.map_id, ← hP₂.walk_eq])
  exact Option.some.inj (h₁.symm.trans h₂)

include hP hP₂ in
/-- The 2-cells of the band correspond. -/
theorem face_cell (j : J) : R.face (cell j) = cell₂ j := by
  have h := congrArg M₂.face (dart_base_cell hP hP₂ j)
  rwa [← R.map_face, base.2, base₂.2] at h

include hM hM₂ hι hf₀ in
/-- The 2-cells kept correspond. -/
theorem face_keep {f : F'} (hf : f ≠ f₀) : R.face (keep f) = keep₂ (R'.face f) := by
  have hf₂ : R'.face f ≠ f₂ := fun he => hf (R'.face.injective (he.trans hf₀.symm))
  have hmem : R'.dart (base'.1 f) ∈ walk M₂' (base₂'.1 (R'.face f)) := by
    refine (mem_walk_iff M₂' _ _).2 ?_
    rw [base₂'.2, ← R'.map_face, base'.2]
  have h₁ := List.mem_map_of_mem (f := ι₂) hmem
  rw [hM₂.walk_kept _ hf₂, hι] at h₁
  have h₂ := (mem_walk_iff M₂ _ _).1 h₁
  rw [base₂.2, Option.some.inj ((apply_eq_of_map_walk (hM.walk_kept f hf)).symm.trans
    (head?_walk M _)), ← R.map_face, base.2] at h₂
  exact h₂

include hM hM₂ hι in
/-- The edges correspond. -/
theorem edge_em (e : E') : R.edge (em e) = em₂ (R'.edge e) := by
  obtain ⟨x, rfl⟩ := M'.edge_surjective e
  rw [hM.edge_apply, R.map_edge, R'.map_edge, hM₂.edge_apply, hι]

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {o : Orientation M} {o₂ : Orientation M₂} {o' : Orientation M'} {o₂' : Orientation M₂'}
  (ho : ∀ x, o'.1 x = o.1 (ι x)) (ho₂ : ∀ x, o₂'.1 x = o₂.1 (ι₂ x))
  (hor : ∀ x, o.1 (emb x) = o₂.1 (R.dart (emb x)))
  {Y : F → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Y' : F' → Option (Center C)}
  {Y₂' : F₂' → Option (Center C)}
  (hY : ∀ f, Y f = Y₂ (R.face f)) (hb : ∀ f, Y f ≠ none → R.dart (base.1 f) = base₂.1 (R.face f))
  (hY' : ∀ f, Y' f = Y₂' (R'.face f))
  (hb' : ∀ f, Y' f ≠ none → R'.dart (base'.1 f) = base₂'.1 (R'.face f))
  (hY₀ : Y' f₀ = none) (hY₂₀ : Y₂' f₂ = none)
  (hYk : ∀ f, f ≠ f₀ → Y' f = Y (keep f)) (hYk₂ : ∀ f, f ≠ f₂ → Y₂' f = Y₂ (keep₂ f))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

include hι hf₀ hor in
omit [IsSpherical C] in
/-- **Relabelling commutes with merging a band.** -/
theorem state_merge (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (T : extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M' o' base' Y')
    (hT : ∀ (l : E → SimpleClass C)
      (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)),
      T (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
        (P.spokes.map fun p => r.1 (l (M.edge (emb p.1)))).prod •
          discLabelIncl k M' o' base' Y' (fun e => l (em e)) (PiTensorProduct.tprod k
            (MergePlan.mergedVertices ho hP hM Y hY₀ hYk (fun e => (l e).out) ψ)))
    (T₂ : extendedStateSpace k C M₂ o₂ base₂ Y₂ →ₗ[k] extendedStateSpace k C M₂' o₂' base₂' Y₂')
    (hT₂ : ∀ (l : E₂ → SimpleClass C)
      (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y₂ f) (boundaryWord M₂ o₂ base₂.1 (fun e => (l e).out) f)),
      T₂ (discLabelIncl k M₂ o₂ base₂ Y₂ l (PiTensorProduct.tprod k ψ)) =
        (P.spokes.map fun p => r.1 (l (M₂.edge (R.dart (emb p.1))))).prod •
          discLabelIncl k M₂' o₂' base₂' Y₂' (fun e => l (em₂ e)) (PiTensorProduct.tprod k
            (MergePlan.mergedVertices ho₂ hP₂ hM₂ Y₂ hY₂₀ hYk₂ (fun e => (l e).out) ψ))) :
    (R'.state k hY' hb' r).toLinearMap ∘ₗ T = T₂ ∘ₗ (R.state k hY hb r).toLinearMap := by
  refine discLabelIncl_hom_ext k M o base Y fun l y => ?_
  induction y using PiTensorProduct.induction_on with
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | smul_tprod c ψ =>
    simp only [map_smul]
    refine congrArg (c • ·) ?_
    have ho'' : ∀ x, o₂'.1 x = o₂.1 (ι₂ x) := ho₂
    obtain ⟨m, hm⟩ : ∃ m : E₂ → SimpleClass C,
        ∀ e, reverseLabel k M o (R.pullOrientation o₂) l e = m (R.edge e) :=
      ⟨fun e => reverseLabel k M o (R.pullOrientation o₂) l (R.edge.symm e),
        fun e => congrArg _ (R.edge.symm_apply_apply e).symm⟩
    let g := outIso k o (R.pullOrientation o₂) l
    let x := Equiv.piCongrLeft
      (fun f => 𝟙_ C ⟶ discWord (Y₂ f) (boundaryWord M₂ o₂ base₂.1 (fun e => (m e).out) f))
      R.face fun f => R.vertexImage k hY hb hm g f (ψ f)
    have hx : ∀ f, x (R.face f) = R.vertexImage k hY hb hm g f (ψ f) := fun f =>
      Equiv.piCongrLeft_apply_apply _ _ _ f
    have hdart : ∀ z, R.dart (ι z) = ι₂ (R'.dart z) := fun z => (hι z).symm
    obtain ⟨g', hg', hg'e⟩ := exists_iso_map (R := R) (R₁ := R') hdart hM.edge_apply ho ho₂ k
      (l₁ := fun e => l (em e)) (fun _ => rfl) g
    have hm' : ∀ e, reverseLabel k M' o' (R'.pullOrientation o₂') (fun e => l (em e)) e =
        m (em₂ (R'.edge e)) := fun e => by
      rw [reverseLabel_map (R := R) (R₁ := R') hdart hM.edge_apply ho ho₂ k (fun _ => rfl), hm,
        edge_em hM hM₂ hι]
    have hagree : ∀ z, agree M o (R.pullOrientation o₂) (M.edge (emb z)) = true := fun z => by
      rw [← beq_eq_agree]
      exact beq_iff_eq.2 (hor z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hT, map_smul, R.state_tprod k hY hb r hr hm g ψ x hx, hT₂]
    refine congrArg₂ (fun (c : k) z => c • z) ?_ ?_
    · refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
      rw [← R.map_edge, ← hm, reverseLabel_of_agree k M _ _ l (hagree p.1)]
    refine R'.state_tprod k hY' hb' r hr hm' g' _ _ fun f => ?_
    by_cases hf : f = f₀
    · subst hf
      have hσ : (fun z => o.1 (emb z)) = fun z => o₂.1 (R.dart (emb z)) := funext hor
      have hX : (fun z => (l (M.edge (emb z))).out) =
          fun z => (m (M₂.edge (R.dart (emb z)))).out := funext fun z => by
        rw [← R.map_edge, ← hm, reverseLabel_of_agree k M _ _ l (hagree z)]
      have hwalk : ∀ d ∈ walk M' (base'.1 f), ∃ z, ι d = emb z := fun d hd => by
        have := List.mem_map_of_mem (f := ι) hd
        rw [hM.walk_merged] at this
        obtain ⟨z, -, hz⟩ := List.mem_map.1 this
        exact ⟨z, hz.symm⟩
      have hbase : R'.dart (base'.1 f) = base₂'.1 (R'.face f) := by
        refine hM₂.injective ?_
        rw [hf₀, hι]
        have h₁ := apply_eq_of_map_walk hM.walk_merged
        have h₂ := apply_eq_of_map_walk hM₂.walk_merged
        rw [← List.map_map, List.head?_map, h₁] at h₂
        exact Option.some.inj h₂
      have H : discWord (Y' f) (boundaryWord M' o' base'.1 (fun e => (l (em e)).out) f) =
          discWord (Y₂' (R'.face f))
            (boundaryWord M₂' o₂' base₂'.1 (fun e => (m (em₂ e)).out) (R'.face f)) := by
        rw [hY₀, hf₀, hY₂₀]
        refine ((hM.word_merged ho fun e => (l e).out).symm.trans ?_).trans
          (hM₂.word_merged ho₂ fun e => (m e).out)
        exact congrArg (fun A => listObj A L) (funext fun z =>
          congrArg₂ signed (congrFun hσ z) (congrFun hX z))
      rw [R'.vertexImage_of_agree k hY' hb' hm' g' hbase (fun d hd => ?_) (fun d hd H' => ?_) H]
      · simp only [MergePlan.mergedVertices, dite_true, dif_pos hf₀]
        refine (congrArg (fun v => v ≫ eqToHom _) (MergePlan.vertex_congr P
          (σ := fun z => o.1 (emb z)) (σ' := fun z => o₂.1 ((R.dart ∘ emb) z))
          (X' := fun z => (m (M₂.edge ((R.dart ∘ emb) z))).out) hσ hX
          (MergePlan.bandVertices hP Y (fun e => (l e).out) ψ) _ fun j => ?_)).trans ?_
        swap
        · simp only [Category.assoc, eqToHom_trans]
        have hcol : Y (cell j) = Y₂ (cell₂ j) := by rw [hY, face_cell hP hP₂]
        have hagree' : ∀ d ∈ walk M (base.1 (cell j)), ∃ z, d = emb z := fun d hd => by
          rw [← hP.walk_eq] at hd
          obtain ⟨z, -, hz⟩ := List.mem_map.1 hd
          exact ⟨z, hz.symm⟩
        simp only [MergePlan.bandVertices, discHollow]
        by_cases hy : Y (cell j) = none
        · have hxj : x (cell₂ j) ≫ eqToHom (discWord_of_eq_none (hcol ▸ hy) _) =
              ψ (cell j) ≫ eqToHom (((congrArg₂ discWord hy rfl).trans
                (listObj_eq_of_map (P' := fun z => signed (o.1 (emb z)) (l (M.edge (emb z))).out)
                  (P := leg M o fun e => (l e).out) (fun _ => rfl) (hP.walk_eq j)).symm).trans
                ((congrArg (fun A => listObj A (word j)) (funext fun z =>
                  congrArg₂ signed (congrFun hσ z) (congrFun hX z))).trans
                (listObj_eq_of_map (P' := fun z => signed (o₂.1 (R.dart (emb z)))
                    (m (M₂.edge (R.dart (emb z)))).out)
                  (P := leg M₂ o₂ fun e => (m e).out) (fun _ => rfl) (hP₂.walk_eq j)))) := by
            refine (eqToHom_congr_family x (face_cell hP hP₂ j).symm _ ?_).trans ?_
            · rw [face_cell hP hP₂, ← hcol, hy]
              rfl
            refine (congrArg (fun v => v ≫ eqToHom _) ((hx _).trans (R.vertexImage_of_agree k hY hb hm g
              ((dart_base_cell hP hP₂ j).trans (by rw [face_cell hP hP₂]))
              (fun d hd => by obtain ⟨z, rfl⟩ := hagree' d hd; exact hor z)
              (fun d hd H' => by
                obtain ⟨z, rfl⟩ := hagree' d hd
                exact outIso_of_agree k o _ l (hagree z) H')
              (congrArg₂ discWord (hY _) (by
                refine (listObj_eq_of_map (P' := fun z => signed (o.1 (emb z))
                  (l (M.edge (emb z))).out) (fun _ => rfl) (hP.walk_eq j)).symm.trans
                  ((congrArg (fun A => listObj A (word j)) (funext fun z =>
                    congrArg₂ signed (congrFun hσ z) (congrFun hX z))).trans ?_)
                rw [face_cell hP hP₂]
                exact listObj_eq_of_map (P' := fun z => signed (o₂.1 (R.dart (emb z)))
                  (m (M₂.edge (R.dart (emb z)))).out) (P := leg M₂ o₂ fun e => (m e).out)
                  (fun _ => rfl) (hP₂.walk_eq j))) _))).trans ?_
            simp only [Category.assoc, eqToHom_trans]
          rw [dif_pos hy, dif_pos (hcol ▸ hy), hxj]
          simp only [Category.assoc, eqToHom_trans]
        · rw [dif_neg hy, dif_neg (hcol ▸ hy)]
          simp
      · obtain ⟨z, hz⟩ := hwalk d hd
        rw [ho, hz, ho₂, hι, hz]
        exact hor z
      · obtain ⟨z, hz⟩ := hwalk d hd
        refine hg'e _ (fun H => outIso_of_agree k o _ l ?_ H) H'
        rw [hM.edge_apply, hz]
        exact hagree z
    · have hf₂ : R'.face f ≠ f₂ := fun he => hf (R'.face.injective (he.trans hf₀.symm))
      simp only [MergePlan.mergedVertices, dif_neg hf, dif_neg hf₂]
      have hkeep := (face_keep hM hM₂ hι hf₀ hf).symm
      rw [eqToHom_congr_family x hkeep _ (congrArg₂ discWord (by rw [← hkeep, ← hYk₂ _ hf₂])
        (by rw [← hkeep, hM₂.word_kept ho₂ _ hf₂])), hx,
        ← cancel_mono (eqToHom (congrArg₂ discWord ((hYk₂ _ hf₂).trans (by rw [hkeep]))
          ((hM₂.word_kept ho₂ (fun e => (m e).out) hf₂).symm.trans (by rw [hkeep]))))]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← vertexImage_map (R := R) (R₁ := R') hdart hM.edge_apply ho ho₂ k
        (fun _ => rfl) hY hb hY' hb' hm hm' hg' (hYk f hf) (hM.walk_kept f hf)
        ((hM₂.walk_kept _ hf₂).trans (by rw [hkeep]))
        (congrArg₂ discWord (hYk f hf) (hM.word_kept ho (fun e => (l e).out) hf).symm)]
      simp

end CellRelabel

end TuraevViro.Excision
