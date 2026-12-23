/-
Spheres with discs cut into one ordinary 2-cell around a plane tree, and the evaluation of their
string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeMate
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeValue
import Canon.Lemmas.StringNet.EdgeErase
import Canon.Lemmas.StringNet.ExtendedSpace
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# Tree spheres

A sphere with discs cut along a plane tree has one ordinary 2-cell; every disc is bounded by one
loop, and the tree joins the vertices of the loops, through further vertices perhaps.  A string
net on it evaluates to a morphism from the unit to the product of the duals of the disc colours:
the vertex of the 2-cell, with every leaf bent by the vertex of its disc and every tree edge
closed across its branch.

## Main definitions

* `treeColour`: the dual of the colour of a disc, in the centre.
* `IsTreeSphere`: the cell decompositions in question.
* `evalTree`: the evaluation of string nets, a linear map.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

section Colour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding on the source of the vertex of a 2-cell. -/
def sourceBraiding : ∀ y : Option (Center C), HalfBraiding (discSource y)
  | none => (𝟙_ (Center C)).2
  | some y => y.2

/-- The crossing at a marked point is this half-braiding. -/
theorem discCross_eq_sourceBraiding (y : Option (Center C)) (P : C) :
    discCross y P = ((sourceBraiding y).β P).hom := by
  cases y <;> rfl

variable [RigidCategory C]

/-- The colour of a leaf: the dual of the colour of its disc, in the Drinfeld centre. -/
def treeColour (y : Option (Center C)) : Center C :=
  (HasRightDual.rightDual (DrinfeldCenter.mk (discSource y) (sourceBraiding y)) : DrinfeldCenter C)

end Colour

section Pieces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [RightRigidCategory C] {ι : Type t}

open Classical in
/-- The projection of a word with the one side `d` onto that side, and zero for other words. -/
def sideTo (A : ι → C) (d : ι) (l : List ι) : listObj A l ⟶ A d :=
  if h : l = [d] then eqToHom (congrArg (listObj A) h) ≫ (ρ_ (A d)).hom else 0

omit [RightRigidCategory C] in
/-- The projection onto the one side is natural. -/
theorem listMap_sideTo {A B : ι → C} (u : ∀ x, A x ⟶ B x) (d : ι) (l : List ι) :
    listMap u l ≫ sideTo B d l = sideTo A d l ≫ u d := by
  unfold sideTo
  split_ifs with h
  · subst h
    simp [listMap_cons]
  · simp

variable [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

open Classical in
/-- The pairing of the leg across the dart `i` with the leg across `j` when the two darts form an
edge, and zero otherwise. -/
def pairTo (o : Orientation M) (X : E → C) (i j : D) : leg M o X i ⊗ leg M o X j ⟶ 𝟙_ C :=
  if h : i = M.flip j then eqToHom (by rw [h]) ≫ legPairing o X j else 0

/-- The pairing at the two darts of an edge. -/
theorem pairTo_flip (o : Orientation M) (X : E → C) (j : D) :
    pairTo o X (M.flip j) j = legPairing o X j := by
  simp [pairTo]

/-- A morphism on a strand may be absorbed in the pairing from either side. -/
theorem toSource_tensor_comp_pairTo (o : Orientation M) {X X' : E → C}
    (g : ∀ e, X e ⟶ X' e) (i j : D) :
    (toSource (o.1 i) (g (M.edge i)) ⊗ₘ toSource (o.1 j) (g (M.edge j))) ≫ pairTo o X i j =
      (toTarget (o.1 i) (g (M.edge i)) ⊗ₘ toTarget (o.1 j) (g (M.edge j))) ≫
        pairTo o X' i j := by
  by_cases h : i = M.flip j
  · subst h
    rw [pairTo_flip, pairTo_flip]
    refine (dartPairing_natural M o (Q := fun b e => mixed b (X e) (X' e))
      (Q₂ := fun b e => signed b (X e)) (fun b e => toSource b (g e))
      (fun b e => signedPairing b (X e)) j).trans (Eq.trans ?_ (dartPairing_natural M o
        (Q := fun b e => mixed b (X e) (X' e)) (Q₂ := fun b e => signed b (X' e))
        (fun b e => toTarget b (g e)) (fun b e => signedPairing b (X' e)) j).symm)
    exact congrArg (fun p => dartPairing M o (fun b e => mixed b (X e) (X' e)) p j)
      (funext fun b => funext fun e => toSource_tensor_comp_signedPairing b (g e))
  · simp [pairTo, h]

end Pieces

/-- A cell decomposition of a sphere with discs into one ordinary 2-cell around a plane tree of
shape `T`: the 2-cell `f₀` runs once around the tree, every disc is bounded by the loop at one
leaf, the branches close up, and the far ends of the tree edges are the vertices other than the
root, each once. -/
structure IsTreeSphere {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (base : F → D) {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (Y : F → Option (Center C)) (f₀ : F) (T : TreeShape) : Prop where
  face_base : ∀ f, M.face (base f) = f
  ordinary : Y f₀ = none
  period : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f₀) = T.len 0
  paired : T.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip (base f₀)
  disc : ∀ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀),
    walk M (base (M.face (M.flip i))) = [M.flip i]
  covered : ∀ f, f ≠ f₀ → ∃ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀), M.face (M.flip i) = f
  nodup_far : ((T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀)).map fun i => M.vert (M.flip i)).Nodup
  far_iff : ∀ p, p ∈ (T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀)).map (fun i => M.vert (M.flip i)) ↔
    p ≠ M.vert (base f₀)

section Sphere

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}
  {Y : F → Option (Center C)} {f₀ : F} {T : TreeShape}

namespace IsTreeSphere

/-- The word of the tree is the walk around the 2-cell. -/
theorem word_eq (h : IsTreeSphere M base Y f₀ T) :
    walk M (base f₀) = List.iterate (⇑(M.rot⁻¹ * M.flip)) (base f₀) (T.len 0) :=
  congrArg (List.iterate (⇑(M.rot⁻¹ * M.flip)) (base f₀)) h.period

/-- The leaves are distinct. -/
theorem nodup_leaves (h : IsTreeSphere M base Y f₀ T) :
    (T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)).Nodup :=
  T.nodup_leaves _ _ (h.word_eq ▸ nodup_walk M (base f₀))

/-- The disc of a leaf is not the 2-cell. -/
theorem face_flip_ne (h : IsTreeSphere M base Y f₀ T) {i : D}
    (hi : i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)) : M.face (M.flip i) ≠ f₀ := by
  intro he
  have h1 := h.disc i hi
  rw [he] at h1
  have h2 := T.mem_word_of_mem_leaves _ _ hi
  rw [← h.word_eq, h1, List.mem_singleton] at h2
  exact M.flip_ne i h2.symm

/-- Different leaves have different discs. -/
theorem face_flip_injective (h : IsTreeSphere M base Y f₀ T) {i j : D}
    (hi : i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀))
    (hj : j ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀))
    (he : M.face (M.flip i) = M.face (M.flip j)) : i = j := by
  have h1 := h.disc i hi
  rw [he, h.disc j hj] at h1
  exact M.flip.injective (List.singleton_injective h1).symm

end IsTreeSphere

end Sphere

section Eval

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- The leg of a leaf bent by the vertex of its disc. -/
def leafMate (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) (i : D) :
    leg M o X i ⟶ (treeColour (Y (M.face (M.flip i)))).1 :=
  mateThrough (yd := (discSource (Y (M.face (M.flip i))))ᘁ) (pairTo o X i (M.flip i))
    (ψ (M.face (M.flip i)) ≫ sideTo (leg M o X) (M.flip i) (walk M (base (M.face (M.flip i)))))

variable {M base Y} {f₀ : F} {T : TreeShape} (h : IsTreeSphere M base Y f₀ T)

/-- The product of the colours of the leaves. -/
abbrev treeBlock (M : CombinatorialMapB D V E F) (base : F → D) (Y : F → Option (Center C))
    (f₀ : F) (T : TreeShape) : Center C :=
  T.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i)))) (base f₀)

/-- The value along the word, as a morphism out of the word of the 2-cell. -/
def wordValue {B : D → C} (v : ∀ i, B i ⟶ (treeColour (Y (M.face (M.flip i)))).1)
    (e : ∀ i j, B i ⊗ B j ⟶ 𝟙_ C) :
    listObj B (walk M (base f₀)) ⟶ (treeBlock M base Y f₀ T).1 :=
  eqToHom (congrArg (listObj B) h.word_eq) ≫
    T.value (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i)))) v e 0 (base f₀)
      (G := 𝟙_ C) (𝟙 _) ≫
    (ρ_ _).hom

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- The value along the word is natural in the legs. -/
theorem listMap_wordValue {B B' : D → C} (u : ∀ i, B i ⟶ B' i)
    (v : ∀ i, B' i ⟶ (treeColour (Y (M.face (M.flip i)))).1)
    (e : ∀ i j, B' i ⊗ B' j ⟶ 𝟙_ C) :
    listMap u (walk M (base f₀)) ≫ wordValue h v e =
      wordValue h (fun i => u i ≫ v i) (fun i j => (u i ⊗ₘ u j) ≫ e i j) := by
  have key : ∀ (l l' : List D) (hl : l = l'), listMap u l ≫ eqToHom (congrArg (listObj B') hl) =
      eqToHom (congrArg (listObj B) hl) ≫ listMap u l' := by
    rintro l _ rfl
    simp
  unfold wordValue
  rw [reassoc_of% key _ _ h.word_eq]
  refine congrArg (eqToHom _ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
  exact (T.listMap_value (⇑(M.rot⁻¹ * M.flip)) _ u v e 0 (base f₀) (𝟙 _)).trans
    (congrArg (T.value _ _ _ _ 0 (base f₀)) (Category.comp_id (𝟙 (𝟙_ C))))

/-- The evaluation of a coloured graph. -/
def evalGraph (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    𝟙_ C ⟶ (treeBlock M base Y f₀ T).1 :=
  eqToHom (congrArg discSource h.ordinary).symm ≫ ψ f₀ ≫
    wordValue h (leafMate M o base Y X ψ) (pairTo o X)

include h in
/-- The evaluation is linear in each vertex. -/
theorem evalGraph_linear (X : E → C)
    (ψ ψ₁ ψ₂ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) (f : F) (a b : k)
    (hoff : ∀ f', f' ≠ f → ψ₁ f' = ψ f' ∧ ψ₂ f' = ψ f') (hf : ψ f = a • ψ₁ f + b • ψ₂ f) :
    evalGraph o h X ψ = a • evalGraph o h X ψ₁ + b • evalGraph o h X ψ₂ := by
  classical
  by_cases hf₀ : f = f₀
  · subst hf₀
    have hv : ∀ (ψ' : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f),
        (∀ f', f' ≠ f → ψ' f' = ψ f') →
        wordValue h (leafMate M o base Y X ψ') (pairTo o X) =
          wordValue h (leafMate M o base Y X ψ) (pairTo o X) := fun ψ' hψ' =>
      congrArg (fun m => eqToHom (congrArg (listObj (leg M o X)) h.word_eq) ≫ m ≫ (ρ_ _).hom)
        (T.value_congr _ _ _ 0 (base f) (fun i hi =>
          congrArg (fun m => mateThrough (yd := (discSource (Y (M.face (M.flip i))))ᘁ)
            (pairTo o X i (M.flip i)) (m ≫ sideTo (leg M o X) (M.flip i) _))
            (hψ' _ (h.face_flip_ne hi))) _)
    unfold evalGraph
    rw [hf, hv ψ₁ fun f' hf' => (hoff f' hf').1, hv ψ₂ fun f' hf' => (hoff f' hf').2]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]
  · obtain ⟨x, hx, rfl⟩ := h.covered f hf₀
    let L := leafMate M o base Y X ψ
    let L₁ := Function.update L x (leafMate M o base Y X ψ₁ x)
    let L₂ := Function.update L x (leafMate M o base Y X ψ₂ x)
    have hL : ∀ (ψ' : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f),
        (∀ f', f' ≠ M.face (M.flip x) → ψ' f' = ψ f') →
        ∀ y ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀),
          leafMate M o base Y X ψ' y = Function.update L x (leafMate M o base Y X ψ' x) y := by
      intro ψ' hψ' y hy
      by_cases hyx : y = x
      · subst hyx
        rw [Function.update_self]
      · rw [Function.update_of_ne hyx]
        exact congrArg (fun m => mateThrough (yd := (discSource (Y (M.face (M.flip y))))ᘁ)
          (pairTo o X y (M.flip y)) (m ≫ sideTo (leg M o X) (M.flip y) _))
          (hψ' _ fun he => hyx (h.face_flip_injective hy hx he))
    have hxx : L x = a • L₁ x + b • L₂ x := by
      simp only [L₁, L₂, Function.update_self]
      show leafMate M o base Y X ψ x = _
      unfold leafMate
      rw [hf]
      simp only [mateThrough, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
        Linear.comp_smul, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
        MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight]
      rfl
    have hval := (T.value_linear _ _ (pairTo o X) (v := L) (v₁ := L₁) (v₂ := L₂) a b x
        (fun y hy => Function.update_of_ne hy _ _) (fun y hy => Function.update_of_ne hy _ _) hxx
        0 (base f₀) h.nodup_leaves hx (G := 𝟙_ C) (𝟙 _)).trans (congrArg₂ (fun p q => a • p + b • q)
      (T.value_congr _ _ _ 0 (base f₀) (v := L₁) (v' := leafMate M o base Y X ψ₁)
        (fun y hy => (hL ψ₁ (fun f' hf' => (hoff f' hf').1) y hy).symm) _)
      (T.value_congr _ _ _ 0 (base f₀) (v := L₂) (v' := leafMate M o base Y X ψ₂)
        (fun y hy => (hL ψ₂ (fun f' hf' => (hoff f' hf').2) y hy).symm) _))
    unfold evalGraph
    rw [(hoff f₀ (Ne.symm hf₀)).1, (hoff f₀ (Ne.symm hf₀)).2]
    refine (congrArg (fun m => eqToHom (congrArg discSource h.ordinary).symm ≫ ψ f₀ ≫
      eqToHom (congrArg (listObj (leg M o X)) h.word_eq) ≫ m ≫ (ρ_ _).hom) hval).trans ?_
    unfold wordValue
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]
    rfl

include h in
omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The evaluation respects the moves of vertices through edges. -/
theorem evalGraph_slide (X X' : E → C) (g : ∀ e, X e ⟶ X' e)
    (ψ : ∀ f : F, discSource (Y f) ⟶
      listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d))) (walk M (base f))) :
    evalGraph o h X (fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) =
      evalGraph o h X' (fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _) := by
  unfold evalGraph
  rw [Category.assoc, Category.assoc, listMap_wordValue, listMap_wordValue]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg₂ (fun v e => wordValue h v e) ?_ ?_))
  · funext i
    have key : ∀ {X₀ : E → C}
        (u : ∀ d, mixed (o.1 d) (X (M.edge d)) (X' (M.edge d)) ⟶ leg M o X₀ d),
        u i ≫ mateThrough (yd := HasRightDual.rightDual (discSource (Y (M.face (M.flip i)))))
            (pairTo o X₀ i (M.flip i)) ((ψ (M.face (M.flip i)) ≫ listMap u _) ≫ sideTo (leg M o X₀) (M.flip i) _) =
          mateThrough (yd := HasRightDual.rightDual (discSource (Y (M.face (M.flip i)))))
            ((u i ⊗ₘ u (M.flip i)) ≫ pairTo o X₀ i (M.flip i))
            (ψ (M.face (M.flip i)) ≫ sideTo _ _ _) := fun u => by
      rw [Category.assoc, listMap_sideTo, ← Category.assoc, comp_mateThrough]
    exact (key fun d => toSource (o.1 d) (g (M.edge d))).trans
      ((congrArg (fun p => mateThrough (yd := HasRightDual.rightDual
          (discSource (Y (M.face (M.flip i))))) p (ψ (M.face (M.flip i)) ≫ sideTo _ _ _))
        (toSource_tensor_comp_pairTo o g i (M.flip i))).trans
      (key fun d => toTarget (o.1 d) (g (M.edge d))).symm)
  · funext i j
    exact toSource_tensor_comp_pairTo o g i j

/-- The evaluation of string nets on a tree sphere. -/
def evalTree : extendedSpace k C M o base Y →ₗ[k] (𝟙_ C ⟶ (treeBlock M base Y f₀ T).1) :=
  extendedLift (evalGraph o h)
    (fun X ψ ψ₁ ψ₂ f hoff hf => by
      simpa using evalGraph_linear k o h X ψ ψ₁ ψ₂ f 1 1 hoff (by simpa using hf))
    (fun X ψ ψ₁ f c hoff hf => by
      simpa using evalGraph_linear k o h X ψ ψ₁ ψ₁ f c 0
        (fun f' hf' => ⟨hoff f' hf', hoff f' hf'⟩) (by simpa using hf))
    (evalGraph_slide o h)

/-- The evaluation of the class of a coloured graph. -/
@[simp]
theorem evalTree_mk (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    evalTree k o h (extendedMk k M o base Y X ψ) = evalGraph o h X ψ :=
  extendedLift_mk _ _ _ _ X ψ

end Eval

end ShortProofs.TuraevViroExtended
