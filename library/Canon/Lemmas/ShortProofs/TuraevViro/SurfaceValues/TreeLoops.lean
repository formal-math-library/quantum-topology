/-
Loops around the vertices of a tree sphere under the evaluation of its string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeSphere
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeThread
import Canon.Lemmas.StringNet.EdgePairing
import Canon.Lemmas.StringNet.ExtendedLoops
import Canon.Lemmas.StringNet.ExtendedVertexNetLoop
import Canon.Lemmas.StringNet.MergeDress
import Canon.Lemmas.StringNet.NegBlock
import Canon.Lemmas.StringNet.CouponSanity

/-!
# Loops on a tree sphere

Loops coloured `a v` around the vertices of a tree sphere are threaded through the word of the
tree: every leaf lets the strand through as its crossing with the colour of the disc, the loop
around the far end of every edge closes to the dimension of its colour, and the loop around the
root is left around the value.

## Main definitions

* `encircle`: a strand around a morphism into an object of the centre.

## Main results

* `IsTreeSphere.carries`: the legs of a tree sphere carry the strands of the loops.
* `evalTree_extendedLoops`: the evaluation of a graph with loops.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A strand coloured `A` around a morphism into the object `b` of the centre. -/
def encircle (b : Center C) (A : C) (f : 𝟙_ C ⟶ b.1) : 𝟙_ C ⟶ b.1 :=
  close (pivotalCoevaluation A) (ε_ A (Aᘁ : C))
    ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ f ≫ (b.2.β (Aᘁ : C)).inv)

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A strand carried across a block with nothing behind it. -/
theorem crossThen_rightUnitor (b : Center C) {P R : C} (f : P ⟶ R) :
    crossThen b (f ▷ 𝟙_ C ≫ (ρ_ R).hom ≫ (λ_ R).inv) ≫ (ρ_ b.1).hom ▷ R =
      P ◁ (ρ_ b.1).hom ≫ (b.2.β P).inv ≫ b.1 ◁ f := by
  dsimp only [crossThen]
  monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A change of the word of legs before the closing. -/
theorem eqToHom_whiskerRight_comp {P P' Q : C} (h : P = P') (f : P' ⊗ Q ⟶ 𝟙_ C)
    (h' : P' ⊗ Q = P ⊗ Q) : eqToHom h ▷ Q ≫ f = eqToHom (h'.symm) ≫ f := by
  subst h
  simp

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [IsSpherical C]

/-- A strand closed on itself, between equal colours, is its dimension. -/
theorem coevaluation_comp_eqToHom_pivotalEvaluation
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {x y : C} (hxy : x = y) :
    η_ x (xᘁ : C) ≫ x ◁ eqToHom (congrArg (fun z : C => (zᘁ : C)) hxy) ≫
        eqToHom (congrArg (fun z : C => z ⊗ (yᘁ : C)) hxy) ≫ pivotalEvaluation y =
      PivotalCategoryB.scalarDim k y • 𝟙 (𝟙_ C) := by
  subst hxy
  simp [coevaluation_comp_pivotalEvaluation_eq_smul k hunit]

omit [PivotalCategoryB C] [Preadditive C] [IsSpherical C] in
/-- A strand straightens between equal colours. -/
theorem whiskerLeft_coevaluation_comp_eqToHom_evaluation {x y : C} (hxy : x = y) :
    (xᘁ : C) ◁ η_ y (yᘁ : C) ≫ (α_ _ _ _).inv ≫
        (eqToHom (congrArg (fun z : C => (zᘁ : C) ⊗ y) hxy) ≫ ε_ y (yᘁ : C)) ▷ (yᘁ : C) =
      (ρ_ (xᘁ : C)).hom ≫ eqToHom (congrArg (fun z : C => (zᘁ : C)) hxy) ≫ (λ_ _).inv := by
  subst hxy
  simp only [eqToHom_refl, Category.id_comp]
  exact ExactPairing.coevaluation_evaluation x (xᘁ : C)

end General

section Leaf

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

/-- The loop around the marked point of a disc with one side lets the strand pass the leg as
the crossing with the colour of the disc. -/
theorem mateThrough_crossClose_leaf (y : Option (Center C)) {A A' p q r w : C} (hq : q = p)
    (hr : r = p) (hw : w = p) (e : A ⊗ A' ⟶ 𝟙_ C) (ψ : discSource y ⟶ A') :
    ((pᘁ : C) ⊗ A) ◁ η_ r (rᘁ : C) ≫ (α_ ((pᘁ : C) ⊗ A) r (rᘁ : C)).inv ≫
        mateThrough (yd := HasRightDual.rightDual (discSource y))
          (nestPairing (eqToHom (congrArg (fun z : C => z ⊗ (qᘁ : C)) (hr.trans hq.symm)) ≫
              pivotalEvaluation q) e
            (eqToHom (congrArg (fun z : C => (zᘁ : C) ⊗ w) hw.symm) ≫ ε_ w (wᘁ : C)))
          (crossClose (discCross y (qᘁ : C)) (pivotalCoevaluation q)
              (eqToHom (congrArg (fun z : C => (zᘁ : C) ⊗ q) (hw.trans hq.symm)) ≫ ε_ q (qᘁ : C))
              (threadStep (P := (qᘁ : C)) (A := A') (η_ w (wᘁ : C))
                ((ρ_ (wᘁ : C)).hom ≫ (λ_ (wᘁ : C)).inv))
              (ψ ≫ (ρ_ A').inv) ≫ (ρ_ _).hom) ▷ (rᘁ : C) =
      (ρ_ ((pᘁ : C) ⊗ A)).hom ≫ (pᘁ : C) ◁ mateThrough (yd := HasRightDual.rightDual (discSource y))
          e ψ ≫
        ((treeColour y).2.β (pᘁ : C)).inv ≫
          (treeColour y).1 ◁ eqToHom (congrArg (fun z : C => (zᘁ : C)) hr.symm) := by
  subst hq hr hw
  simp only [eqToHom_refl, Category.id_comp, MonoidalCategory.whiskerLeft_id]
  rw [discCross_eq_sourceBraiding, crossClose_one_side ⟨discSource y, sourceBraiding y⟩,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc ψ, Iso.inv_hom_id,
    Category.comp_id]
  refine (whiskerLeft_mateThrough_loopLegVertex (P := (wᘁ : C)) (H := w)
    (yd := HasRightDual.rightDual (discSource y)) ⟨discSource y, sourceBraiding y⟩
    (pivotalCoevaluation w) (pivotalEvaluation w)
    (contractLeg_pivotalEvaluation_pivotalCoevaluation w) ((treeColour y).2.β (wᘁ : C))
    (ExactPairing.coevaluation_rotate _ _ ((sourceBraiding y).β (wᘁ : C)).inv) e ψ).trans ?_
  exact congrArg (fun m => (ρ_ _).hom ≫ (wᘁ : C) ◁ mateThrough (yd := HasRightDual.rightDual
    (discSource y)) e ψ ≫ m) (Category.comp_id _).symm

end Leaf

section Loops

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base : F → D} {Y : F → Option (Center C)} {f₀ : F} {T : TreeShape}

omit [MonoidalPreadditive C] in
/-- The dressed legs, read in the graph with loops. -/
theorem loopConv_tensorHom_comp_pairTo (a : V → C) (X : E → C) {i j : D} (hij : i = M.flip j) :
    (loopConv o a X i ⊗ₘ loopConv o a X j) ≫ pairTo o (loopColour o a X) i j =
      nestPairing
        (eqToHom (congrArg (fun z : C => z ⊗ ((a (M.vert j))ᘁ : C))
          (congrArg a ((congrArg (fun d => M.vert ((M.rot⁻¹ * M.flip) d)) hij).trans
            (vert_next_flip M j)))) ≫ pivotalEvaluation (a (M.vert j)))
        (pairTo o X i j)
        (eqToHom (congrArg (fun z : C => (zᘁ : C) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) j)))
          (congrArg a ((congrArg M.vert hij).trans (vert_flip_eq_vert_next M j)))) ≫
          ε_ (a (M.vert ((M.rot⁻¹ * M.flip) j))) _) := by
  subst hij
  rw [pairTo_flip, pairTo_flip]
  exact loopConv_tensorHom_loopConv_comp_legPairing o a X j

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The vertex of a disc with one side, with the loops, projected onto that side. -/
theorem thread_one_sideTo (a : V → C) (X : E → C) {y : Option (Center C)} {n : ℕ} {b j : D}
    (hn : n = 1) (hb : b = j) (ψ : discSource y ⟶ listObj (leg M o X)
      (List.iterate (⇑(M.rot⁻¹ * M.flip)) b n))
    (hper : (⇑(M.rot⁻¹ * M.flip))^[n] b = b) :
    crossClose (discCross y ((a (M.vert b))ᘁ)) (pivotalCoevaluation (a (M.vert b)))
        (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert b)) hper) ≫
          ε_ (a (M.vert b)) ((a (M.vert b))ᘁ))
        (thread (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
          (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
          (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) n b) ψ ≫
        sideTo _ j (List.iterate (⇑(M.rot⁻¹ * M.flip)) b n) =
      crossClose (discCross y ((a (M.vert j))ᘁ)) (pivotalCoevaluation (a (M.vert j)))
          (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert j))
            (show (M.rot⁻¹ * M.flip) j = j by subst hn hb; exact hper)) ≫
            ε_ (a (M.vert j)) ((a (M.vert j))ᘁ))
          (threadStep (P := (a (M.vert j))ᘁ) (A := leg M o X j)
            (η_ (a (M.vert ((M.rot⁻¹ * M.flip) j))) _)
            ((ρ_ _).hom ≫ (λ_ _).inv))
          ((ψ ≫ sideTo (leg M o X) j (List.iterate (⇑(M.rot⁻¹ * M.flip)) b n)) ≫ (ρ_ _).inv) ≫
        (ρ_ _).hom := by
  subst hn hb
  rw [sideTo, sideTo, dif_pos (show List.iterate (⇑(M.rot⁻¹ * M.flip)) b 1 = [b] from rfl),
    dif_pos (show List.iterate (⇑(M.rot⁻¹ * M.flip)) b 1 = [b] from rfl)]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (congrArg (· ≫ _) (congrArg (crossClose _ _ _ _)
    (Category.comp_id _).symm))

variable [IsSpherical C] (h : IsTreeSphere M base Y f₀ T)
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
include h in
/-- A leaf of a tree sphere starts at the vertex of its loop and ends there. -/
theorem IsTreeSphere.vert_leaf {i : D}
    (hi : i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)) :
    base (M.face (M.flip i)) = M.flip i ∧
      Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base (M.face (M.flip i))) = 1 ∧
      M.vert (M.flip i) = M.vert i ∧ M.vert ((M.rot⁻¹ * M.flip) i) = M.vert i ∧
      M.vert ((M.rot⁻¹ * M.flip) (M.flip i)) = M.vert i := by
  have hw := h.disc i hi
  have hlen : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base (M.face (M.flip i))) = 1 := by
    simpa [walk] using congrArg List.length hw
  have hb : base (M.face (M.flip i)) = M.flip i := by
    have h1 : List.iterate (⇑(M.rot⁻¹ * M.flip)) (base (M.face (M.flip i))) 1 = [M.flip i] := by
      rw [← hlen]
      exact hw
    exact (List.cons.inj h1).1
  have hs : (M.rot⁻¹ * M.flip) (M.flip i) = M.flip i := by
    have := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip))
      (x := base (M.face (M.flip i)))
    rwa [hlen, hb] at this
  have h1 : M.vert (M.flip i) = M.vert i := by
    rw [← vert_next_flip M i, hs]
  exact ⟨hb, hlen, h1, (vert_flip_eq_vert_next M i).symm.trans h1, vert_next_flip M i⟩

omit [MonoidalLinear k C] [MonoidalPreadditive C] in
include h hunit in
/-- **The legs of a tree sphere carry the strands of the loops.** -/
theorem IsTreeSphere.carries (a : V → C) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    ∀ (T' : TreeShape) (i : D), T'.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip i →
      (∀ x ∈ T'.leaves (⇑(M.rot⁻¹ * M.flip)) i, x ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)) →
      T'.Carries (A := leg M o X) (P := fun d => ((a (M.vert d))ᘁ : C))
        (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
        (fun i => treeColour (Y (M.face (M.flip i))))
        (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
        (leafMate M o base Y X ψ) (pairTo o X)
        (fun i => loopConv o a X i ≫ leafMate M o base Y (loopColour o a X)
          (fun f => extendedCornerVertex o base a
            (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f (Y f) (ψ f)) i)
        (fun i j => (loopConv o a X i ⊗ₘ loopConv o a X j) ≫ pairTo o (loopColour o a X) i j)
        (fun i => PivotalCategoryB.scalarDim k (a (M.vert (M.flip i)))) i
  | .nil, _, _, _ => trivial
  | .leaf r, i, hp, hl => by
    obtain ⟨hb, hn, h1, h2, h3⟩ := h.vert_leaf (hl i List.mem_cons_self)
    refine ⟨IsTreeSphere.carries a X ψ r _ hp fun x hx => hl x (List.mem_cons_of_mem _ hx),
      congrArg (fun p => ((a p)ᘁ : C)) h2.symm, ?_⟩
    refine (congrArg (fun m => ((a (M.vert i))ᘁ ⊗ leg M o X i) ◁
      η_ (a (M.vert ((M.rot⁻¹ * M.flip) i))) _ ≫ (α_ _ _ _).inv ≫ m ▷ _) ?_).trans
      (mateThrough_crossClose_leaf (Y (M.face (M.flip i))) (congrArg a h1) (congrArg a h2)
        (congrArg a h3) (pairTo o X i (M.flip i))
        (ψ (M.face (M.flip i)) ≫
          sideTo (leg M o X) (M.flip i) (walk M (base (M.face (M.flip i))))))
    refine (congrArg (fun m => loopConv o a X i ≫
      mateThrough (yd := HasRightDual.rightDual (discSource (Y (M.face (M.flip i)))))
        (pairTo o (loopColour o a X) i (M.flip i)) m)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (listMap_sideTo _ _ _)).trans
        (Category.assoc _ _ _).symm))).trans ((comp_mateThrough _ _ _ _).trans ?_)
    rw [loopConv_tensorHom_comp_pairTo o a X (M.flip_flip i).symm, discCornerDress_eq_crossClose]
    exact congrArg (mateThrough _)
      (thread_one_sideTo o a X hn hb (ψ _) Function.iterate_minimalPeriod)
  | .spike p r, i, hp, hl => by
    obtain ⟨hpa, hpr, hj⟩ := hp
    have h1 : M.vert ((M.rot⁻¹ * M.flip) i) = M.vert (M.flip i) :=
      (vert_flip_eq_vert_next M i).symm
    have h2 : M.vert i = M.vert ((M.rot⁻¹ * M.flip) (p.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) i))) := by
      rw [hj, vert_next_flip]
    have hij : i = M.flip (p.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) i)) := by rw [hj, M.flip_flip]
    have h3 : M.vert ((M.rot⁻¹ * M.flip) i) = M.vert (p.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) i)) := by
      rw [hj, h1]
    refine ⟨IsTreeSphere.carries a X ψ p _ hpa fun x hx => hl x (List.mem_append_left _ hx),
      IsTreeSphere.carries a X ψ r _ hpr fun x hx => hl x (List.mem_append_right _ hx),
      congrArg (fun q => ((a q)ᘁ : C)) h3, congrArg (fun q => ((a q)ᘁ : C)) h2, _, _,
      loopConv_tensorHom_comp_pairTo o a X hij, ?_, ?_⟩
    · refine (coevaluation_comp_eqToHom_pivotalEvaluation hunit (congrArg a h3)).trans ?_
      exact congrArg (fun q => PivotalCategoryB.scalarDim k (a q) • 𝟙 (𝟙_ C)) (h3.symm.trans h1)
    · exact whiskerLeft_coevaluation_comp_eqToHom_evaluation (congrArg a h2)

omit [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] in
/-- Threading through the word, with the strand carried across the value. -/
theorem thread_comp_value {ι : Type t} {s : ι → ι} {z : ι → Center C} {A P S : ι → C}
    {κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)} {v : ∀ i, A i ⟶ (z i).1}
    {e : ∀ i j, A i ⊗ A j ⟶ 𝟙_ C} {v' : ∀ i, (P i ⊗ A i) ⊗ S i ⟶ (z i).1}
    {e' : ∀ i j, ((P i ⊗ A i) ⊗ S i) ⊗ ((P j ⊗ A j) ⊗ S j) ⟶ 𝟙_ C} {d : ι → k}
    {T : TreeShape} {i : ι} (hT : T.Carries s z κ v e v' e' d i) {n : ℕ} (hn : n = T.len 0) :
    thread (A := A) s κ n i ≫
        (eqToHom (congrArg (fun m => listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i m))
          hn) ≫ T.value s z v' e' 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ▷ P (s^[n] i) =
      T.weight s d i • (P i ◁ (eqToHom (congrArg (fun m => listObj A (List.iterate s i m)) hn) ≫
          T.value s z v e 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
        ((T.block s z i).2.β (P i)).inv ≫ (T.block s z i).1 ◁
          eqToHom (hT.strand_eq.trans (congrArg P
            ((congrArg (fun m => s^[m] i) hn).trans (T.iterate_len s 0 i)).symm))) := by
  subst hn
  have key := T.thread_value s z κ v e v' e' d 0 i hT (G := 𝟙_ C) (G' := 𝟙_ C) (𝟙 _) (𝟙 _)
    (eqToHom (congrArg P (T.iterate_len s 0 i).symm))
    ((ρ_ _).hom ≫ (λ_ _).inv ≫ 𝟙_ C ◁ eqToHom (congrArg P (T.iterate_len s 0 i).symm))
    (by
      have hc : ∀ {Q R : C} (f : Q ⟶ R),
          ((ρ_ Q).hom ≫ (λ_ Q).inv) ≫ (𝟙 (𝟙_ C) ⊗ₘ f) =
            Q ◁ 𝟙 (𝟙_ C) ≫ (ρ_ Q).hom ≫ (λ_ Q).inv ≫ 𝟙_ C ◁ f := fun f => by
        simp [id_tensorHom]
      exact hc _)
  rw [eqToHom_trans, eqToHom_refl, tensorHom_id] at key
  simp only [eqToHom_refl, Category.id_comp]
  rw [comp_whiskerRight, reassoc_of% key, Linear.smul_comp, MonoidalCategory.whiskerLeft_comp]
  refine congrArg (_ • ·) ?_
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (crossThen_rightUnitor _ (eqToHom _)))
  congr 2
  rw [← leftUnitor_inv_naturality, ← rightUnitor_naturality_assoc, ← comp_whiskerRight_assoc,
    eqToHom_trans]

include h hunit in
/-- The vertex of the 2-cell with loops, followed by the value along the word. -/
theorem cornerVertex_comp_wordValue (a : V → C) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)
    (φ : 𝟙_ C ⟶ boundaryWord M o base X f₀) :
    cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f₀ φ ≫
        wordValue h (leafMate M o base Y (loopColour o a X) (fun f => extendedCornerVertex o base a
            (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f (Y f) (ψ f)))
          (pairTo o (loopColour o a X)) =
      (T.weight (k := k) (⇑(M.rot⁻¹ * M.flip))
          (fun i => PivotalCategoryB.scalarDim k (a (M.vert (M.flip i)))) (base f₀) : k) •
        encircle (treeBlock M base Y f₀ T) (a (M.vert (base f₀)))
          (φ ≫ wordValue h (leafMate M o base Y X ψ) (pairTo o X)) := by
  have hsm : ∀ {P P' Q W : C} (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (c : k)
      (m : P ⟶ W ⊗ P'), close cl ev (c • m) = c • close cl ev m := fun cl ev c m => by
    simp only [close, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  have hev : ∀ {W : C} (g : (a (M.vert (base f₀)))ᘁ ⟶ W ⊗ (a (M.vert (base f₀)))ᘁ)
      {y : C} (hy : (a (M.vert (base f₀)))ᘁ = y) (e : y ⊗ a (M.vert (base f₀)) =
        (a (M.vert (base f₀)))ᘁ ⊗ a (M.vert (base f₀))),
      close (pivotalCoevaluation (a (M.vert (base f₀)))) (eqToHom e ≫ ε_ _ _) (g ≫ W ◁ eqToHom hy) =
        close (pivotalCoevaluation (a (M.vert (base f₀)))) (ε_ _ _) g := by
    intro W g y hy e
    subst hy
    simp
  dsimp only [cornerVertex, cornerDress]
  refine (Category.assoc _ _ _).trans ((congrArg (dressWord _ _ _ _ _ _ φ ≫ ·)
    (listMap_wordValue h (loopConv o a X) _ _)).trans ?_)
  rw [dressWord_eq_close, ← close_comp_whiskerRight]
  simp only [Category.assoc]
  refine (congrArg (fun m => close _ _ ((ρ_ _).inv ≫ _ ◁ φ ≫ m))
    (thread_comp_value (h.carries o hunit a X ψ T (base f₀) h.paired fun _ hx => hx)
      h.period)).trans ?_
  rw [Linear.comp_smul, Linear.comp_smul, hsm]
  refine congrArg (_ • ·) ?_
  refine Eq.trans (congrArg (close _ _) ?_) (hev _ (congrArg (fun x => ((a (M.vert x))ᘁ : C))
    Function.iterate_minimalPeriod).symm _)
  unfold wordValue
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

include h hunit in
/-- **Loops on a tree sphere.** -/
theorem evalTree_extendedLoops (a : V → C) (x : extendedSpace k C M o base Y) :
    evalTree k o h (extendedLoops k M o base Y a x) =
      (T.weight (k := k) (⇑(M.rot⁻¹ * M.flip))
          (fun i => PivotalCategoryB.scalarDim k (a (M.vert (M.flip i)))) (base f₀) : k) •
        encircle (treeBlock M base Y f₀ T) (a (M.vert (base f₀))) (evalTree k o h x) := by
  refine LinearMap.congr_fun (f := (evalTree k o h).comp (extendedLoops k M o base Y a)) (g :=
    { toFun := fun x => (T.weight (k := k) (⇑(M.rot⁻¹ * M.flip))
          (fun i => PivotalCategoryB.scalarDim k (a (M.vert (M.flip i)))) (base f₀) : k) •
        encircle (treeBlock M base Y f₀ T) (a (M.vert (base f₀))) (evalTree k o h x)
      map_add' := fun x y => by
        simp only [map_add, encircle, close, MonoidalPreadditive.whiskerLeft_add,
          Preadditive.comp_add, Preadditive.add_comp, MonoidalPreadditive.add_whiskerRight,
          smul_add]
      map_smul' := fun c x => by
        simp only [map_smul, encircle, close, MonoidalLinear.whiskerLeft_smul,
          Linear.comp_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight, RingHom.id_apply]
        rw [smul_comm] }) (extendedHom_ext fun X ψ => ?_) x
  show evalTree k o h (extendedLoops k M o base Y a (extendedMk k M o base Y X ψ)) =
    (_ : k) • encircle _ _ (evalTree k o h (extendedMk k M o base Y X ψ))
  rw [extendedLoops_mk, evalTree_mk, evalTree_mk]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ wordValue h _ _)
    (eqToHom_comp_extendedCornerVertex o base a _ X f₀ h.ordinary.symm (ψ f₀))).trans
      ((cornerVertex_comp_wordValue o h hunit a X ψ _).trans
        (congrArg (fun m => (_ : k) • encircle _ _ m) (Category.assoc _ _ _))))

end Loops

end ShortProofs.TuraevViroExtended
