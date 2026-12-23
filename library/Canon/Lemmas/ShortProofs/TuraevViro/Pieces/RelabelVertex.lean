/-
The vertices of relabelled 2-cells inside other decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelState
import Canon.Lemmas.StringNet.EdgeMoveChoices

/-!
# Relabelled vertices and maps of darts

A 2-cell of one decomposition whose sides, with orientations, are those of a 2-cell of another
one, relabelled alike in both, has the same relabelled vertex.

## Main results

* `TuraevViro.Excision.CellRelabel.reverseLabel_map`: the labellings correspond.
* `TuraevViro.Excision.CellRelabel.exists_iso_map`: so do choices of isomorphisms.
* `TuraevViro.Excision.CellRelabel.vertexImage_map`: **the relabelled vertices correspond.**
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open ShortProofs.TuraevViro (CellEmbedding)

/-- An isomorphism read between equal objects. -/
theorem exists_iso_heq {C : Type u} [Category.{v} C] {X X' W W' : C} (hX : X = X') (hW : W = W')
    (g : X ≅ W) : ∃ g' : X' ≅ W', HEq g g' := by
  subst hX hW
  exact ⟨g, HEq.rfl⟩

/-- An equality read between equal objects is an equality. -/
theorem eq_eqToIso_of_heq {C : Type u} [Category.{v} C] {X X' W W' : C} (hX : X = X') (hW : W = W')
    {g : X ≅ W} {g' : X' ≅ W'} (h : HEq g g') {H : X = W} (hg : g = eqToIso H) (H' : X' = W') :
    g' = eqToIso H' := by
  subst hX hW
  exact (eq_of_heq h).symm.trans hg

variable {D V E F D' V' E' F' D₁ V₁ E₁ F₁ D₁' V₁' E₁' F₁' : Type t} [Finite D] [Finite D']
  [Finite D₁] [Finite D₁']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'}

namespace CellRelabel

variable {R : CellRelabel M M'} {R₁ : CellRelabel M₁ M₁'}
  {o : Orientation M} {o' : Orientation M'} {o₁ : Orientation M₁} {o₁' : Orientation M₁'}
  {ι : D₁ → D} {κ : D₁' → D'} {em : E₁ → E}
  (hdart : ∀ x, R.dart (ι x) = κ (R₁.dart x)) (hem : ∀ x, em (M₁.edge x) = M.edge (ι x))
  (ho : ∀ x, o₁.1 x = o.1 (ι x)) (ho' : ∀ z, o₁'.1 z = o'.1 (κ z))

include hdart ho' in
/-- The pulled-back orientations correspond. -/
theorem pullOrientation_map (x : D₁) :
    (R₁.pullOrientation o₁').1 x = (R.pullOrientation o').1 (ι x) := by
  show o₁'.1 (R₁.dart x) = o'.1 (R.dart (ι x))
  rw [hdart, ho']

include hdart hem ho ho' in
/-- The orientations agree on corresponding edges alike. -/
theorem agree_map (e : E₁) :
    agree M₁ o₁ (R₁.pullOrientation o₁') e = agree M o (R.pullOrientation o') (em e) := by
  obtain ⟨x, rfl⟩ := M₁.edge_surjective e
  rw [← beq_eq_agree, hem, ← beq_eq_agree, pullOrientation_map hdart ho', ho]

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]
  {l : E → SimpleClass C} {l₁ : E₁ → SimpleClass C} (hl : ∀ e, l₁ e = l (em e))

include hdart hem ho ho' hl in
omit [RigidCategory C] [PivotalCategoryB C] in
/-- **The labellings correspond.** -/
theorem reverseLabel_map (e : E₁) :
    reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') l₁ e =
      reverseLabel k M o (R.pullOrientation o') l (em e) := by
  have h := agree_map hdart hem ho ho' e
  cases hA : agree M o (R.pullOrientation o') (em e)
  · rw [reverseLabel_of_agree_eq_false k M₁ _ _ l₁ (h.trans hA),
      reverseLabel_of_agree_eq_false k M _ _ l hA, hl]
  · rw [reverseLabel_of_agree k M₁ _ _ l₁ (h.trans hA), reverseLabel_of_agree k M _ _ l hA, hl]

include hdart hem ho ho' hl in
omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] [Linear k C]
  [PivotalCategoryB C] in
/-- The colours of corresponding strands agree. -/
theorem reverseColour_map (e : E₁) :
    reverseColour M o (R.pullOrientation o') (fun e => (l e).out) (em e) =
      reverseColour M₁ o₁ (R₁.pullOrientation o₁') (fun e => (l₁ e).out) e := by
  rw [reverseColour, reverseColour, agree_map hdart hem ho ho' e]
  exact (congrArg (fun i : SimpleClass C => cond (agree M o (R.pullOrientation o') (em e))
    i.out (i.outᘁ)) (hl e)).symm

include hdart hem ho ho' hl in
omit [PivotalCategoryB C] in
/-- **A choice of isomorphisms gives one on the other decomposition.** -/
theorem exists_iso_map
    (g : ∀ e, reverseColour M o (R.pullOrientation o') (fun e => (l e).out) e ≅
      (reverseLabel k M o (R.pullOrientation o') l e).out) :
    ∃ g₁ : ∀ e, reverseColour M₁ o₁ (R₁.pullOrientation o₁') (fun e => (l₁ e).out) e ≅
        (reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') l₁ e).out,
      (∀ e, HEq (g (em e)) (g₁ e)) ∧
        ∀ e, (∀ H, g (em e) = eqToIso H) → ∀ H, g₁ e = eqToIso H := by
  choose g₁ hg₁ using fun e => exists_iso_heq (reverseColour_map hdart hem ho ho' hl e)
    (congrArg (fun i : SimpleClass C => i.out) (reverseLabel_map hdart hem ho ho' k hl e).symm)
    (g (em e))
  refine ⟨g₁, hg₁, fun e he H => eq_eqToIso_of_heq (reverseColour_map hdart hem ho ho' hl e)
    (congrArg (fun i : SimpleClass C => i.out) (reverseLabel_map hdart hem ho ho' k hl e).symm)
    (hg₁ e) (he ?_) H⟩
  exact (reverseColour_map hdart hem ho ho' hl e).trans (H.trans
    (congrArg (fun i : SimpleClass C => i.out) (reverseLabel_map hdart hem ho ho' k hl e)))

variable {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₁' : {b : F₁' → D₁' // ∀ f, M₁'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {Y₁ : F₁ → Option (Center C)}
  {Y₁' : F₁' → Option (Center C)}
  (hY : ∀ f, Y f = Y' (R.face f)) (hb : ∀ f, Y f ≠ none → R.dart (base.1 f) = base'.1 (R.face f))
  (hY₁ : ∀ f, Y₁ f = Y₁' (R₁.face f))
  (hb₁ : ∀ f, Y₁ f ≠ none → R₁.dart (base₁.1 f) = base₁'.1 (R₁.face f))
  {L : E' → SimpleClass C} {L₁ : E₁' → SimpleClass C}
  (hL : ∀ e, reverseLabel k M o (R.pullOrientation o') l e = L (R.edge e))
  (hL₁ : ∀ e, reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') l₁ e = L₁ (R₁.edge e))
  {g : ∀ e, reverseColour M o (R.pullOrientation o') (fun e => (l e).out) e ≅
    (reverseLabel k M o (R.pullOrientation o') l e).out}
  {g₁ : ∀ e, reverseColour M₁ o₁ (R₁.pullOrientation o₁') (fun e => (l₁ e).out) e ≅
    (reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') l₁ e).out}
  (hg : ∀ e, HEq (g (em e)) (g₁ e))
  {f₁ : F₁} {f : F} (hYf : Y₁ f₁ = Y f)
  (hwalk : (walk M₁ (base₁.1 f₁)).map ι = walk M (base.1 f))
  (hwalk' : (walk M₁' (base₁'.1 (R₁.face f₁))).map κ = walk M' (base'.1 (R.face f)))

include hdart hem ho ho' hl hg hYf hwalk hwalk' in
/-- **The relabelled vertices of corresponding 2-cells correspond.** -/
theorem vertexImage_map
    (p : discWord (Y₁ f₁) (boundaryWord M₁ o₁ base₁.1 (fun e => (l₁ e).out) f₁) =
      discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))
    (q : discWord (Y₁' (R₁.face f₁))
        (boundaryWord M₁' o₁' base₁'.1 (fun e => (L₁ e).out) (R₁.face f₁)) =
      discWord (Y' (R.face f)) (boundaryWord M' o' base'.1 (fun e => (L e).out) (R.face f)))
    (ψ : 𝟙_ C ⟶ discWord (Y₁ f₁) (boundaryWord M₁ o₁ base₁.1 (fun e => (l₁ e).out) f₁)) :
    R.vertexImage k hY hb hL g f (ψ ≫ eqToHom p) =
      R₁.vertexImage k hY₁ hb₁ hL₁ g₁ f₁ ψ ≫ eqToHom q := by
  have hA : ∀ x, leg M₁ o₁ (fun e => (l₁ e).out) x = leg M o (fun e => (l e).out) (ι x) :=
    fun x => by simp only [leg, ho x, hl, hem x]
  have hB : ∀ x, leg M₁ (R₁.pullOrientation o₁')
      (fun e => (reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') l₁ e).out) x =
      leg M (R.pullOrientation o')
        (fun e => (reverseLabel k M o (R.pullOrientation o') l e).out) (ι x) := fun x => by
    simp only [leg, pullOrientation_map hdart ho' x, reverseLabel_map hdart hem ho ho' k hl, hem x]
  let G : ∀ x, leg M o (fun e => (l e).out) x ⟶ leg M (R.pullOrientation o')
      (fun e => (reverseLabel k M o (R.pullOrientation o') l e).out) x := fun x =>
    (reverseLegIso M o (R.pullOrientation o') (fun e => (l e).out) x).hom ≫
      signedHom ((R.pullOrientation o').1 x) (g (M.edge x))
  let G₁ : ∀ x, leg M₁ o₁ (fun e => (l₁ e).out) x ⟶ leg M₁ (R₁.pullOrientation o₁')
      (fun e => (reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') l₁ e).out) x := fun x =>
    (reverseLegIso M₁ o₁ (R₁.pullOrientation o₁') (fun e => (l₁ e).out) x).hom ≫
      signedHom ((R₁.pullOrientation o₁').1 x) (g₁ (M₁.edge x))
  have hG : ∀ x, G₁ x ≫ eqToHom (hB x) = eqToHom (hA x) ≫ G (ι x) := fun x => by
    have key : ∀ (b₁ b b₁' b' t₁ t : Bool) (_ : b₁ = b) (_ : b₁' = b') (_ : t₁ = t)
        {Z₁ Z W₁ W : C} (_ : Z₁ = Z) (_ : W₁ = W) (h₁ : (b₁ == b₁') = t₁) (h : (b == b') = t)
        (u₁ : cond t₁ Z₁ (Z₁ᘁ : C) ≅ W₁) (u : cond t Z (Zᘁ : C) ≅ W) (_ : HEq u u₁)
        (H₁ : signed b₁' W₁ = signed b' W) (H : signed b₁ Z₁ = signed b Z),
        ((reverseLeg b₁ b₁' t₁ h₁ Z₁).hom ≫ signedHom b₁' u₁) ≫ eqToHom H₁ =
          eqToHom H ≫ (reverseLeg b b' t h Z).hom ≫ signedHom b' u := by
      rintro b₁ b b₁' b' t₁ t rfl rfl rfl Z₁ Z W₁ W rfl rfl h₁ h u₁ u hu H₁ H
      obtain rfl := eq_of_heq hu
      simp
    have hgx : HEq (g (M.edge (ι x))) (g₁ (M₁.edge x)) :=
      (congr_arg_heq g (hem x).symm).trans (hg (M₁.edge x))
    exact key _ _ _ _ _ _ (ho x) (pullOrientation_map hdart ho' x)
      ((agree_map hdart hem ho ho' (M₁.edge x)).trans (congrArg _ (hem x)))
      ((congrArg (fun i : SimpleClass C => i.out) (hl (M₁.edge x))).trans
        (congrArg (fun e => (l e).out) (hem x)))
      ((congrArg (fun i : SimpleClass C => i.out)
        (reverseLabel_map hdart hem ho ho' k hl (M₁.edge x))).trans
        (congrArg (fun e => (reverseLabel k M o (R.pullOrientation o') l e).out) (hem x)))
      _ _ _ _ hgx (hB x) (hA x)
  have hwalkP : (walk M₁ ((R₁.pullBase base₁').1 f₁)).map ι =
      walk M ((R.pullBase base').1 f) := by
    apply List.map_injective_iff.2 R.dart.injective
    refine Eq.trans ?_ ((R.embedding o' base').walk_map f).symm
    refine Eq.trans ?_ hwalk'
    have hw₁ : (walk M₁ ((R₁.pullBase base₁').1 f₁)).map R₁.dart =
        walk M₁' (base₁'.1 (R₁.face f₁)) := (R₁.embedding o₁' base₁').walk_map f₁
    rw [← hw₁, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => hdart x
  have hhead : ∀ {c₁ : D₁} {c : D}, (walk M₁ c₁).map ι = walk M c → ι c₁ = c := fun {c₁ c} hw => by
    have := congrArg List.head? hw
    rw [List.head?_map, head?_walk, head?_walk] at this
    exact Option.some.inj this
  have hf₁ := (base₁.2 f₁).trans ((R₁.pullBase base₁').2 f₁).symm
  have hf := (base.2 f).trans ((R.pullBase base').2 f).symm
  have hs : Y f ≠ none → ι (base₁.1 f₁) = ι ((R₁.pullBase base₁').1 f₁) := fun hne => by
    rw [R₁.base_eq_pullBase hb₁ f₁ (by rwa [hYf])]
  simp only [vertexImage, CellEmbedding.factorMap, Linear.rightComp_apply]
  have key : ∀ (y₁ y : Option (Center C)) (hy : y₁ = y)
      (h₁' : y₁ ≠ none → base₁.1 f₁ = (R₁.pullBase base₁').1 f₁)
      (h' : y ≠ none → base.1 f = (R.pullBase base').1 f)
      (p' : discWord y₁ (listObj (leg M₁ o₁ fun e => (l₁ e).out) (walk M₁ (base₁.1 f₁))) =
        discWord y (listObj (leg M o fun e => (l e).out) (walk M (base.1 f))))
      (φ : 𝟙_ C ⟶ discWord y₁ (listObj (leg M₁ o₁ fun e => (l₁ e).out)
        (walk M₁ (base₁.1 f₁)))),
      discWordTurn _ hf y h' ((φ ≫ eqToHom p') ≫ discMap y (listMap G (walk M (base.1 f)))) =
        discWordTurn _ hf₁ y₁ h₁' (φ ≫ discMap y₁ (listMap G₁ (walk M₁ (base₁.1 f₁)))) ≫
          eqToHom (congrArg₂ discWord hy (listObj_eq_of_map hB hwalkP)) := by
    rintro y₁ y rfl h₁' h' p' φ
    have e₁ := listMap_comp_eqToHom hA hB G₁ G hG hwalk
    have e₂ := CellEmbedding.discMap_congr y₁ (listObj_eq_of_map hA hwalk)
      (listObj_eq_of_map hB hwalk) _ _ e₁
    rw [Category.assoc, show eqToHom p' = eqToHom (congrArg (discWord y₁)
      (listObj_eq_of_map hA hwalk)) from rfl, ← e₂, ← Category.assoc]
    rcases y₁ with _ | y
    · have w₁ : (walk M₁ (base₁.1 f₁)).map ι = walk M (ι (base₁.1 f₁)) :=
        hwalk.trans (congrArg (walk M) (hhead hwalk).symm)
      have w₂ : (walk M₁ ((R₁.pullBase base₁').1 f₁)).map ι =
          walk M (ι ((R₁.pullBase base₁').1 f₁)) :=
        hwalkP.trans (congrArg (walk M) (hhead hwalkP).symm)
      have aux : ∀ {d d' : D} (hd : ι (base₁.1 f₁) = d) (hd' : ι ((R₁.pullBase base₁').1 f₁) = d')
          (hdd : M.face d = M.face d') (φ : 𝟙_ C ⟶ listObj (leg M₁ (R₁.pullOrientation o₁')
            fun e => (reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') l₁ e).out)
            (walk M₁ (base₁.1 f₁)))
          (p : listObj _ (walk M₁ (base₁.1 f₁)) = listObj _ (walk M d))
          (q : listObj _ (walk M₁ ((R₁.pullBase base₁').1 f₁)) = listObj _ (walk M d')),
          turnWalk M (leg M (R.pullOrientation o')
              fun e => (reverseLabel k M o (R.pullOrientation o') l e).out) hdd (φ ≫ eqToHom p) =
            turnWalk M₁ (leg M₁ (R₁.pullOrientation o₁')
              fun e => (reverseLabel k M₁ o₁ (R₁.pullOrientation o₁') l₁ e).out) hf₁ φ ≫
              eqToHom q := by
        rintro d d' rfl rfl hdd φ p q
        exact turnWalk_map hB hf₁ hdd w₁ w₂ φ
      exact aux (hhead hwalk) (hhead hwalkP) hf _ _ _
    · have hne := Option.some_ne_none y
      rw [discWordTurn_of_side_eq _ (h' hne), discWordTurn_of_side_eq _ (h₁' hne)]
      simp only [Category.assoc, eqToHom_trans]
  refine (congrArg (fun z => z ≫ _) (key _ _ hYf (R₁.base_eq_pullBase hb₁ f₁)
    (R.base_eq_pullBase hb f) p ψ)).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _) (eqToHom_trans _ _))).trans
    ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _) (eqToHom_trans _ _))).symm

end CellRelabel

end TuraevViro.Excision
