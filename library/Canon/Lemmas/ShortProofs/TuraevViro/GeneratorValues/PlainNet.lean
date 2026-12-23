/-
The empty graph of an extended surface without discs, under the erasure of an edge.
-/
import Canon.Lemmas.StringNet.ExtendedEdgeLoops
import Canon.Lemmas.StringNet.UnitPairing

/-!
# The empty graph under the erasure of an edge

On a cell decomposition of a surface without discs the empty graph has unit strands and trivial
vertices.  Erasing an edge contracts two trivial vertices along a trivial strand, so it carries
the empty graph to the empty graph.

## Main definitions

* `plainNet`: the class of the empty graph.

## Main results

* `unitWordIso_append`: trivial vertices side by side.
* `extendedEraseEdgeNet_plainNet`: the erasure of an edge.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace ShortProofs.TuraevViroExtended

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {D : Type t}
  (s : D → Bool)

/-- The trivial vertex of two words side by side. -/
theorem unitWordIso_append : ∀ L R : List D,
    (unitWordIso (C := C) s (L ++ R)).inv = (λ_ (𝟙_ C)).inv ≫
      ((unitWordIso s L).inv ⊗ₘ (unitWordIso s R).inv) ≫
        (appIso (fun d => signed (s d) (𝟙_ C)) L R).inv
  | [], R => by
    change (unitWordIso (C := C) s R).inv = (λ_ (𝟙_ C)).inv ≫
      (𝟙 (𝟙_ C) ⊗ₘ (unitWordIso s R).inv) ≫ (λ_ _).hom
    simp
  | x :: L, R => by
    rw [appIso_cons_inv]
    change (λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s x)).inv ⊗ₘ (unitWordIso s (L ++ R)).inv) =
      (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s x)).inv ⊗ₘ
        (unitWordIso s L).inv)) ⊗ₘ (unitWordIso s R).inv) ≫
        (α_ _ _ _).hom ≫ signed (s x) (𝟙_ C) ◁
          (appIso (fun d => signed (s d) (𝟙_ C)) L R).inv
    rw [unitWordIso_append L R]
    monoidal

/-- Two trivial vertices contracted along a trivial strand are the trivial vertex. -/
theorem unitWordIso_comp_contractLeg {a b : D} {L R : List D}
    (ev : signed (s b) (𝟙_ C) ⊗ signed (s a) (𝟙_ C) ⟶ 𝟙_ C)
    (hev : ((signedUnitIso (s b)).inv ⊗ₘ (signedUnitIso (s a)).inv) ≫ ev = (ρ_ (𝟙_ C)).hom) :
    (unitWordIso (C := C) s (b :: R)).inv ≫
        contractLeg ev (unitWordIso s (a :: L)).inv ▷
          listObj (fun d => signed (s d) (𝟙_ C)) R ≫
        (appIso (fun d => signed (s d) (𝟙_ C)) L R).inv =
      (unitWordIso s (L ++ R)).inv := by
  have h : (signedUnitIso (s b)).inv ≫ contractLeg ev (unitWordIso (C := C) s (a :: L)).inv =
      (unitWordIso s L).inv := by
    change _ ≫ contractLeg ev ((λ_ (𝟙_ C)).inv ≫
      ((signedUnitIso (s a)).inv ⊗ₘ (unitWordIso s L).inv)) = _
    calc
      _ = 𝟙 _ ⊗≫ ((signedUnitIso (s b)).inv ▷ 𝟙_ C ≫
              signed (s b) (𝟙_ C) ◁ (unitWordIso (C := C) s L).inv) ⊗≫
            signed (s b) (𝟙_ C) ◁ (signedUnitIso (s a)).inv ▷
              listObj (fun d => signed (s d) (𝟙_ C)) L ⊗≫
            ev ▷ listObj (fun d => signed (s d) (𝟙_ C)) L ⊗≫ 𝟙 _ := by
        dsimp only [contractLeg]
        rw [tensorHom_def' (signedUnitIso (C := C) (s a)).inv]
        monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C) ◁ (unitWordIso (C := C) s L).inv ⊗≫
            (((signedUnitIso (s b)).inv ⊗ₘ (signedUnitIso (s a)).inv) ≫ ev) ▷
              listObj (fun d => signed (s d) (𝟙_ C)) L ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, tensorHom_def]
        monoidal
      _ = _ := by
        rw [hev]
        monoidal
  rw [unitWordIso_append]
  change ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s b)).inv ⊗ₘ (unitWordIso s R).inv)) ≫ _ ≫ _ = _
  rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h, Category.comp_id]

/-- A change of the name of a word. -/
theorem unitWordIso_inv_comp_castIso {K K' : List D} (h : K = K') :
    (unitWordIso (C := C) s K).inv ≫ (castIso (fun d => signed (s d) (𝟙_ C)) h).hom =
      (unitWordIso s K').inv := by
  subst h
  simp

end Word

section Net

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The class of the empty graph on a surface without discs. -/
noncomputable def plainNet : extendedSpace k C M o base (fun _ => none) :=
  extendedMk k M o base (fun _ => none) (fun _ => 𝟙_ C)
    fun f => (unitWordIso o.1 (walk M (base f))).inv

variable {k M o base} {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
  {o' : Orientation M'} {base' : F' → D'} {ι : D' → D} {d : D}

/-- **Erasing an edge carries the empty graph to the empty graph.** -/
theorem extendedEraseEdgeNet_plainNet (hc : EraseCompatible M M' ι d o o' base base') :
    extendedEraseEdgeNet k (Y' := fun _ => none) hc rfl (plainNet k (C := C) M o base) =
      plainNet k M' o' base' := by
  refine (extendedEraseEdgeNet_mk k hc rfl _ _).trans (congrArg _ (funext fun f' => ?_))
  have hmap : ∀ {K : List D} {K' : List D'} (hK : K'.map ι = K)
      (e : listObj (fun y => signed (o.1 y) (𝟙_ C)) K =
        listObj (fun x => signed (o'.1 x) (𝟙_ C)) K'),
      (unitWordIso (C := C) o.1 K).inv ≫ eqToHom e = (unitWordIso o'.1 K').inv := by
    intro K K' hK e
    subst hK
    have key : ∀ s' : D' → Bool, (fun x => o.1 (ι x)) = s' →
        HEq (unitWordIso (C := C) o.1 (K'.map ι)).inv (unitWordIso (C := C) s' K').inv := by
      rintro _ rfl
      exact heq_unitWordIso_map ι o.1 K'
    exact eq_of_heq ((comp_eqToHom_heq _ e).trans
      (key o'.1 (funext fun x => (hc.2.1 x).symm)))
  unfold extendedEraseVertex
  split
  next hx =>
    refine (Category.id_comp _).trans ((dif_pos hx).trans ?_)
    let u : ∀ l : List D, 𝟙_ C ⟶ listObj (fun y => signed (o.1 y) (𝟙_ C)) l :=
      fun l => (unitWordIso o.1 l).inv
    have hh : ∀ f, hollowVertex (fun _ : F => (none : Option (Center C)))
        (W := fun f => listObj (fun y => signed (o.1 y) (𝟙_ C)) (walk M (base f)))
        (fun f => u (walk M (base f))) f = u (walk M (base f)) := fun f =>
      (hollowVertex_of_eq _ rfl).trans (Category.id_comp _)
    refine Eq.trans (b := (u _ ≫ (castIso _ hc.walk_face_flip).hom) ≫
      contractLeg (legPairing o (fun _ => 𝟙_ C) d) (u _ ≫ (castIso _ hc.walk_face).hom) ▷ _ ≫
      (appIso _ (walk M d).tail (walk M (M.flip d)).tail).inv ≫
      eqToHom (hc.listObj_new (fun b _ => signed b (𝟙_ C)) f' hx).symm) ?_ ?_
    · exact congrArg₂ (fun p q => (p ≫ (castIso _ hc.walk_face_flip).hom) ≫
        contractLeg _ (q ≫ (castIso _ hc.walk_face).hom) ▷ _ ≫ _) (hh _) (hh _)
    simp only [u, unitWordIso_inv_comp_castIso]
    have hev : ((signedUnitIso (o.1 (M.flip d))).inv ⊗ₘ (signedUnitIso (o.1 d)).inv) ≫
        legPairing o (fun _ => 𝟙_ C) d = (ρ_ (𝟙_ C)).hom := by
      have key : ∀ (c b : Bool) (hcb : c = !b),
          ((signedUnitIso (C := C) c).inv ⊗ₘ (signedUnitIso b).inv) ≫
            eqToHom (by rw [hcb]) ≫ signedPairing b (𝟙_ C) = (ρ_ (𝟙_ C)).hom := by
        rintro _ b rfl
        rw [eqToHom_refl, Category.id_comp]
        cases b <;> exact signedDuality_unit _
      exact key _ _ (o.2 d)
    refine Eq.trans ?_ (hmap (hc.map_walk_new f' hx) (hc.listObj_new (fun b _ => signed b (𝟙_ C)) f' hx).symm)
    rw [← unitWordIso_comp_contractLeg o.1 (L := (walk M d).tail) (R := (walk M (M.flip d)).tail)
      _ hev, Category.assoc, Category.assoc]
  next hx =>
    refine (Category.id_comp _).trans ?_
    exact hmap (hc.map_walk_old f' hx) _

end Net

end ShortProofs.TuraevViroExtended
