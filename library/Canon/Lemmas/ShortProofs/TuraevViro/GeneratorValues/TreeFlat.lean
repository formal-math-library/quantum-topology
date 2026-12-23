/-
The product of the colours of the leaves of a tree shape, without brackets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorSpheres
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeAppend
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeVertexSphere

/-!
# The leaves of a tree shape in a row

The block of a tree shape is, up to brackets and unit objects, the product of the colours of its
leaves in their order.  Subdividing, joining and regrouping branches keep that product, so values
of different shapes with the same leaves can be compared there.

## Main definitions

* `TreeShape.flatIso`: the block as the product in a row.

## Main results

* `TreeShape.flatIso_congr`, `TreeShape.flatIso_map`: it does not depend on the names.
* `TreeShape.flatIso_leaves_congr`: it sees only the colours at the leaves.
* `TreeShape.flatIso_subdivide`, `TreeShape.flatIso_append`, `TreeShape.flatIso_assoc`: it is kept
  by cutting edges, joining and regrouping.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

section Lists

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {L : Type t} (o : L → D)

/-- Splitting a list in two ways. -/
theorem appIso_assoc : ∀ X Y Z : List L,
    (appIso o X (Y ++ Z)).hom ≫ listObj o X ◁ (appIso o Y Z).hom ≫ (α_ _ _ _).inv =
      eqToHom (by rw [List.append_assoc]) ≫ (appIso o (X ++ Y) Z).hom ≫
        (appIso o X Y).hom ▷ listObj o Z
  | [], Y, Z => by simp [appIso]
  | x :: X, Y, Z => by
    have key : ∀ {A B : D} (h : A = B),
        o x ◁ eqToHom h = eqToHom (congrArg (o x ⊗ ·) h) := by
      rintro A _ rfl
      simp
    have ih := congrArg (fun f => o x ◁ f ≫ (α_ _ _ _).inv) (appIso_assoc X Y Z)
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, key] at ih
    simp only [List.cons_append, appIso_cons_hom, Category.assoc,
      MonoidalCategory.comp_whiskerRight]
    dsimp only [listObj]
    rw [← associator_inv_naturality_middle_assoc, ← associator_inv_naturality_right_assoc,
      ← pentagon_inv, ← reassoc_of% ih]

/-- Nothing put behind a list. -/
theorem appIso_nil_right : ∀ X : List L,
    (appIso o X []).hom ≫ (ρ_ (listObj o X)).hom = eqToHom (by rw [List.append_nil])
  | [] => by
    change (λ_ (𝟙_ D)).inv ≫ (ρ_ (𝟙_ D)).hom = eqToHom _
    rw [← unitors_equal, Iso.inv_hom_id]
    rfl
  | x :: X => by
    have key : ∀ {A B : D} (h : A = B) (h' : o x ⊗ A = o x ⊗ B),
        o x ◁ eqToHom h = eqToHom h' := by
      rintro A _ rfl h'
      simp
    rw [← key (congrArg (listObj o) (List.append_nil X)) _, ← appIso_nil_right X, appIso_cons_hom]
    simp [MonoidalCategory.whiskerLeft_comp]

end Lists

namespace TreeShape

variable {ι : Type t} (s : ι → ι) {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (z : ι → Center C)

/-- The block is the product of the colours of the leaves in a row. -/
def flatIso : ∀ (T : TreeShape) (i : ι),
    T.block s z i ≅ listObj id ((T.leaves s i).map z)
  | nil, _ => Iso.refl _
  | leaf r, i => whiskerLeftIso (z i) (flatIso r (s i))
  | spike a r, i => (flatIso a (s i) ⊗ᵢ flatIso r (s (a.last s (s i)))) ≪≫
      (appIso id _ _).symm ≪≫ eqToIso (congrArg (listObj id) List.map_append.symm)

variable {s z}

/-- The product in a row does not depend on how the shape and the first dart are written. -/
theorem flatIso_congr {T T' : TreeShape} {i i' : ι} (hT : T = T') (hi : i = i')
    {z' : ι → Center C} (hz : z = z') (e : T.block s z i = T'.block s z' i') :
    eqToHom e ≫ (flatIso s z' T' i').hom =
      (flatIso s z T i).hom ≫ eqToHom (by rw [hT, hi, hz]) := by
  subst hT hi hz
  simp

/-- A first factor before compatible squares. -/
private theorem whiskerLeft_eqToHom {w X X' P P' : Center C} {f : X ⟶ P} {f' : X' ⟶ P'}
    {hX : X = X'} {hP : P = P'} (hf : eqToHom hX ≫ f' = f ≫ eqToHom hP) (e : w ⊗ X = w ⊗ X')
    (e' : w ⊗ P = w ⊗ P') : eqToHom e ≫ w ◁ f' = w ◁ f ≫ eqToHom e' := by
  subst hX hP
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf ⊢
  rw [hf]

/-- Two lists put in a row. -/
private theorem row_comp {X X' Y Y' : Center C} {L L' K K' N N' : List (Center C)}
    {f : X ⟶ listObj id L} {f' : X' ⟶ listObj id L'} {g : Y ⟶ listObj id K}
    {g' : Y' ⟶ listObj id K'} {u : X ⟶ X'} {v : Y ⟶ Y'} (hL : L = L') (hK : K = K')
    (hf : u ≫ f' = f ≫ eqToHom (congrArg (listObj id) hL))
    (hg : v ≫ g' = g ≫ eqToHom (congrArg (listObj id) hK))
    (hN : L ++ K = N) (hN' : L' ++ K' = N') {w : X ⊗ Y ⟶ X' ⊗ Y'} (hw : w = u ⊗ₘ v)
    (e' : listObj id N = listObj id N') :
    w ≫ (f' ⊗ₘ g') ≫ (appIso id L' K').inv ≫ eqToHom (congrArg (listObj id) hN') =
      ((f ⊗ₘ g) ≫ (appIso id L K).inv ≫ eqToHom (congrArg (listObj id) hN)) ≫ eqToHom e' := by
  subst hL hK hN hN' hw
  simp only [eqToHom_refl, Category.comp_id] at hf hg ⊢
  rw [tensorHom_comp_tensorHom_assoc, hf, hg]

/-- Compatible changes of names, side by side. -/
private theorem eqToHom_tensor {X X' Y Y' : Center C} (hX : X = X') (hY : Y = Y')
    (e : X ⊗ Y = X' ⊗ Y') : eqToHom e = eqToHom hX ⊗ₘ eqToHom hY := by
  subst hX hY
  simp

/-- The product in a row is carried along a map of darts. -/
theorem flatIso_map {ι' : Type t} (s' : ι' → ι') (j : ι → ι') (z' : ι' → Center C) :
    ∀ (T : TreeShape) (n : ℕ) {i : ι} {i' : ι'}
      (_ : ∀ m < T.len n, j (s^[m] i) = s'^[m] i')
      (e₁ : T.block s (z' ∘ j) i = T.block s' z' i')
      (e₂ : listObj id ((T.leaves s i).map (z' ∘ j)) = listObj id ((T.leaves s' i').map z')),
      eqToHom e₁ ≫ (flatIso s' z' T i').hom = (flatIso s (z' ∘ j) T i).hom ≫ eqToHom e₂
  | nil, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | leaf r, n, i, i', hj, e₁, e₂ => by
    obtain rfl : j i = i' := hj 0 (Nat.succ_pos _)
    have hj' : ∀ m < r.len n, j (s^[m] (s i)) = s'^[m] (s' (j i)) := fun m hm => by
      have h := hj (m + 1) (Nat.succ_lt_succ hm)
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact whiskerLeft_eqToHom (flatIso_map s' j z' r n hj' (block_map s s' j z' r n hj')
      (by rw [← map_leaves s s' j r n hj', List.map_map])) e₁ e₂
  | spike a r, n, i, i', hj, e₁, e₂ => by
    have ha := map_branch s s' j hj
    have hr := map_rest s s' j hj
    have hla : ((a.leaves s (s i)).map (z' ∘ j)) = (a.leaves s' (s' i')).map z' := by
      rw [← map_leaves s s' j a _ ha, List.map_map]
    have hlr : ((r.leaves s (s (a.last s (s i)))).map (z' ∘ j)) =
        (r.leaves s' (s' (a.last s' (s' i')))).map z' := by
      rw [← map_leaves s s' j r n hr, List.map_map]
    exact row_comp hla hlr (flatIso_map s' j z' a _ ha (block_map s s' j z' a _ ha)
        (congrArg (listObj id) hla))
      (flatIso_map s' j z' r n hr (block_map s s' j z' r n hr) (congrArg (listObj id) hlr))
      List.map_append.symm List.map_append.symm (eqToHom_tensor _ _ e₁) e₂

/-- The product in a row sees only the colours at the leaves. -/
theorem flatIso_leaves_congr {z' : ι → Center C} : ∀ (T : TreeShape) (i : ι)
    (_ : ∀ x ∈ T.leaves s i, z x = z' x) (e₁ : T.block s z i = T.block s z' i)
    (e₂ : listObj id ((T.leaves s i).map z) = listObj id ((T.leaves s i).map z')),
    eqToHom e₁ ≫ (flatIso s z' T i).hom = (flatIso s z T i).hom ≫ eqToHom e₂
  | nil, _, _, _, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | leaf r, i, h, e₁, e₂ => by
    have hb : ∀ (U : TreeShape) (j : ι), (∀ x ∈ U.leaves s j, z x = z' x) →
        (U.leaves s j).map z = (U.leaves s j).map z' := fun U j h => List.map_congr_left h
    have key : ∀ {w w' X X' P P' : Center C} {f : X ⟶ P} {f' : X' ⟶ P'} (hw : w = w')
        {hX : X = X'} {hP : P = P'} (e : w ⊗ X = w' ⊗ X') (e' : w ⊗ P = w' ⊗ P'),
        eqToHom hX ≫ f' = f ≫ eqToHom hP → eqToHom e ≫ w' ◁ f' = w ◁ f ≫ eqToHom e' := by
      intro w w' X X' P P' f f' hw hX hP e e' hf
      subst hw
      exact whiskerLeft_eqToHom hf e e'
    have hr : ∀ x ∈ r.leaves s (s i), z x = z' x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hl := congrArg (listObj id) (hb r _ hr)
    exact key (h i List.mem_cons_self) e₁ e₂
      (flatIso_leaves_congr r _ hr (block_congr s r _ hr) hl)
  | spike a r, i, h, e₁, e₂ => by
    have ha : ∀ x ∈ a.leaves s (s i), z x = z' x := fun x hx => h x (List.mem_append_left _ hx)
    have hr : ∀ x ∈ r.leaves s (s (a.last s (s i))), z x = z' x := fun x hx =>
      h x (List.mem_append_right _ hx)
    have hla := List.map_congr_left ha
    have hlr := List.map_congr_left hr
    exact row_comp hla hlr
      (flatIso_leaves_congr a _ ha (block_congr s a _ ha) (congrArg (listObj id) hla))
      (flatIso_leaves_congr r _ hr (block_congr s r _ hr) (congrArg (listObj id) hlr))
      List.map_append.symm List.map_append.symm (eqToHom_tensor _ _ e₁) e₂

/-- The product in a row over an edge. -/
private theorem flatIso_spike_eq (a r : TreeShape) {p p' q q' : ι} (hp : s p = p')
    (hq : a.last s p' = q) (hq' : s q = q') :
    (flatIso s z (spike a r) p).hom = eqToHom (block_spike_eq z a r hp hq hq') ≫
      ((flatIso s z a p').hom ⊗ₘ (flatIso s z r q').hom) ≫ (appIso id _ _).inv ≫
        eqToHom (by subst hp hq hq'; simp [leaves]) := by
  subst hp hq hq'
  exact (Category.id_comp _).symm

/-- The product in a row over an edge that is cut in two. -/
private theorem flatIso_spike_spike_eq (a r : TreeShape) {p p' q q' : ι} (hp : s (s p) = p')
    (hq : a.last s p' = q) (hq' : s (s q) = q') :
    (flatIso s z (spike (spike a nil) r) p).hom = eqToHom (block_spike_spike_eq z a r hp hq hq') ≫
      (((ρ_ _).hom ≫ (flatIso s z a p').hom) ⊗ₘ (flatIso s z r q').hom) ≫ (appIso id _ _).inv ≫
        eqToHom (by subst hp hq hq'; simp [leaves, last]) := by
  subst hp hq hq'
  have key : ∀ {A R : Center C} {L L' N M M' : List (Center C)} (f : A ⟶ listObj id L)
      (g : R ⟶ listObj id N) (hL : L ++ [] = L') (h : L' ++ N = M) (h' : L ++ N = M')
      (e : listObj id M' = listObj id M),
      ((((f ⊗ₘ 𝟙 (𝟙_ (Center C))) ≫ (appIso id L []).inv ≫
          eqToHom (congrArg (listObj id) hL)) ⊗ₘ g) ≫ (appIso id L' N).inv ≫
          eqToHom (congrArg (listObj id) h)) =
        (((ρ_ A).hom ≫ f) ⊗ₘ g) ≫ (appIso id L N).inv ≫ eqToHom (congrArg (listObj id) h') ≫
          eqToHom e := by
    intro A R L L' N M M' f g hL h h' e
    rw [List.append_nil] at hL
    subst hL h h'
    have hinv : (appIso id L []).inv = (ρ_ _).hom ≫ eqToHom (by rw [List.append_nil]) := by
      rw [← cancel_epi (appIso id L []).hom, Iso.hom_inv_id,
        reassoc_of% appIso_nil_right id L, eqToHom_trans, eqToHom_refl]
    simp only [hinv, tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      rightUnitor_naturality]
  have h := key (flatIso s z a (s (s p))).hom (flatIso s z r (s (s (a.last s (s (s p)))))).hom
    (L' := List.map z (leaves s (spike a nil) (s p))) (by simp [leaves]) List.map_append.symm rfl
    (by simp [leaves])
  simp only [eqToHom_refl, Category.id_comp] at h
  refine Eq.trans ?_ (h.trans (Category.id_comp _).symm)
  rfl

variable {ι' : Type t} {s' : ι' → ι'} {b : ι' → Bool} {j : ι' → ι}

/-- **Cutting edges keeps the product in a row.** -/
theorem flatIso_subdivide (h₀ : ∀ y, b y = false → s (j y) = j (s' y))
    (h₁ : ∀ y, b y = true → s (s (j y)) = j (s' y)) : ∀ (T : TreeShape) (i : ι')
    (hm : Marked (s' := s') (b := b) T i),
    (subdivideBlockIso h₀ h₁ T i hm).hom ≫ (flatIso s' (z ∘ j) T i).hom =
      (flatIso s z (T.subdivide s' b i) (j i)).hom ≫ eqToHom (by
        rw [leaves_subdivide h₀ h₁ T i hm, List.map_map])
  | nil, _, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | leaf r, i, hm => by
    have ih := flatIso_subdivide h₀ h₁ r (s' i) hm.2
    have key : ∀ {X X' Y P L : Center C} {f' : Y ⟶ P} {g : X' ⟶ Y} {e : X = X'}
        {u : X' ⟶ L} {v : X ⟶ L} {h : L = P},
        g ≫ f' = u ≫ eqToHom h → eqToHom e ≫ u = v → ∀ (h' : z (j i) ⊗ L = z (j i) ⊗ P),
        z (j i) ◁ (eqToHom e ≫ g) ≫ z (j i) ◁ f' = z (j i) ◁ v ≫ eqToHom h' := by
      intro X X' Y P L f' g e u v h hg hu h'
      subst e h
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg hu ⊢
      rw [← MonoidalCategory.whiskerLeft_comp, hg, hu]
    have hc : ∀ {x y : ι} (e : x = y)
        (h : listObj id ((leaves s (r.subdivide s' b (s' i)) y).map z) =
          listObj id ((leaves s (r.subdivide s' b (s' i)) x).map z)),
        eqToHom (congrArg ((r.subdivide s' b (s' i)).block s z) e) ≫
          (flatIso s z (r.subdivide s' b (s' i)) y).hom ≫ eqToHom h =
          (flatIso s z (r.subdivide s' b (s' i)) x).hom := by
      rintro x _ rfl h
      simp
    have hl : listObj id ((leaves s (r.subdivide s' b (s' i)) (s (j i))).map z) =
        listObj id ((leaves s' r (s' i)).map (z ∘ j)) := by
      rw [h₀ i hm.1, leaves_subdivide h₀ h₁ r _ hm.2, List.map_map]
    refine key (h := hl) (ih.trans ?_) (hc (h₀ i hm.1) (by rw [h₀ i hm.1])) _
    rw [Category.assoc, eqToHom_trans]
  | spike a r, i, hm => by
    have iha := flatIso_subdivide h₀ h₁ a (s' i) hm.1
    have ihr := flatIso_subdivide h₀ h₁ r _ hm.2.1
    have hla : (leaves s (a.subdivide s' b (s' i)) (j (s' i))).map z =
        (leaves s' a (s' i)).map (z ∘ j) := by
      rw [leaves_subdivide h₀ h₁ a (s' i) hm.1, List.map_map]
    have hlr : (leaves s (r.subdivide s' b (s' (a.last s' (s' i))))
        (j (s' (a.last s' (s' i))))).map z =
        (leaves s' r (s' (a.last s' (s' i)))).map (z ∘ j) := by
      rw [leaves_subdivide h₀ h₁ r _ hm.2.1, List.map_map]
    by_cases hb : b i = true
    · have hT : (spike a r).subdivide s' b i = spike (spike (a.subdivide s' b (s' i)) nil)
          (r.subdivide s' b (s' (a.last s' (s' i)))) := by
        simp only [subdivide, hb, cond_true]
      rw [subdivideBlockIso, dif_pos hb, ← (eqToHom_comp_iff (congrArg
        (fun U => TreeShape.block s z U (j i)) hT) _ _).2
        (flatIso_congr (s := s) (z := z) hT.symm rfl rfl (congrArg
          (fun U => TreeShape.block s z U (j i)) hT.symm)).symm]
      rw [flatIso_spike_spike_eq _ _ (h₁ i hb) (last_subdivide h₀ h₁ a _ hm.1)
          (h₁ _ (hm.2.2.trans hb))]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((row_comp hla hlr
        (f := (ρ_ _).hom ≫ (flatIso s z _ _).hom)
        (u := (ρ_ _).hom ≫ (subdivideBlockIso h₀ h₁ a (s' i) hm.1).hom)
        (by rw [Category.assoc, Category.assoc, iha]) ihr rfl List.map_append.symm rfl
        (by rw [hla, hlr, ← List.map_append])).trans ?_))
      simp only [eqToHom_refl, Category.comp_id, Category.assoc]
      rfl
    · have hT : (spike a r).subdivide s' b i = spike (a.subdivide s' b (s' i))
          (r.subdivide s' b (s' (a.last s' (s' i)))) := by
        simp only [subdivide, Bool.not_eq_true] at hb ⊢; simp only [hb, cond_false]
      rw [subdivideBlockIso, dif_neg hb, ← (eqToHom_comp_iff (congrArg
        (fun U => TreeShape.block s z U (j i)) hT) _ _).2
        (flatIso_congr (s := s) (z := z) hT.symm rfl rfl (congrArg
          (fun U => TreeShape.block s z U (j i)) hT.symm)).symm]
      rw [flatIso_spike_eq _ _ (h₀ i (by simpa using hb)) (last_subdivide h₀ h₁ a _ hm.1)
          (h₀ _ (hm.2.2.trans (by simpa using hb)))]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((row_comp hla hlr iha ihr rfl
        List.map_append.symm rfl
        (by rw [hla, hlr, ← List.map_append])).trans ?_))
      simp only [eqToHom_refl, Category.comp_id, Category.assoc]
      rfl

/-- **Regrouping three rows keeps their product.** -/
theorem flatIso_assoc {A B E : Center C} {X Y Z : List (Center C)} (a : A ⟶ listObj id X)
    (b : B ⟶ listObj id Y) (e : E ⟶ listObj id Z) :
    (α_ A B E).hom ≫ (a ⊗ₘ ((b ⊗ₘ e) ≫ (appIso id Y Z).inv)) ≫ (appIso id X (Y ++ Z)).inv =
      (((a ⊗ₘ b) ≫ (appIso id X Y).inv) ⊗ₘ e) ≫ (appIso id (X ++ Y) Z).inv ≫
        eqToHom (by rw [List.append_assoc]) := by
  have h : appIso id X (Y ++ Z) ≪≫ whiskerLeftIso _ (appIso id Y Z) ≪≫ (α_ _ _ _).symm =
      eqToIso (by rw [List.append_assoc]) ≪≫ appIso id (X ++ Y) Z ≪≫
        whiskerRightIso (appIso id X Y) (listObj id Z) :=
    Iso.ext (appIso_assoc id X Y Z)
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.inv,
    Category.assoc] at h'
  rw [show (a ⊗ₘ ((b ⊗ₘ e) ≫ (appIso id Y Z).inv)) = (a ⊗ₘ (b ⊗ₘ e)) ≫ _ ◁ (appIso id Y Z).inv by
      simp [← id_tensorHom],
    Category.assoc, ← associator_naturality_assoc, h', ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- **Joining keeps the product in a row.** -/
theorem flatIso_append : ∀ (T T' : TreeShape) (i : ι),
    (appendIso s z T T' i).hom ≫
        ((flatIso s z T i).hom ⊗ₘ (flatIso s z T' (T.last s i)).hom) ≫ (appIso id _ _).inv =
      (flatIso s z (T.append T') i).hom ≫ eqToHom (by rw [leaves_append, List.map_append])
  | nil, T', i => by
    change (λ_ _).inv ≫ (𝟙 _ ⊗ₘ (flatIso s z T' i).hom) ≫ (λ_ _).hom = _ ≫ 𝟙 _
    rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm
  | leaf r, T', i => by
    have key : ∀ {w X B E : Center C} {L K M : List (Center C)} (κ : X ⟶ B ⊗ E)
        (f : B ⟶ listObj id L) (g : E ⟶ listObj id K) (F : X ⟶ listObj id M) (hM : M = L ++ K)
        (e : w ⊗ listObj id M = w ⊗ listObj id (L ++ K)),
        κ ≫ (f ⊗ₘ g) ≫ (appIso id L K).inv = F ≫ eqToHom (congrArg (listObj id) hM) →
        (w ◁ κ ≫ (α_ _ _ _).inv) ≫ ((w ◁ f) ⊗ₘ g) ≫
          ((α_ _ _ _).hom ≫ w ◁ (appIso id L K).inv) = w ◁ F ≫ eqToHom e := by
      intro w X B E L K M κ f g F hM e h
      subst hM
      simp only [eqToHom_refl, Category.comp_id] at h ⊢
      rw [← h, ← id_tensorHom w f, Category.assoc, associator_naturality_assoc,
        Iso.inv_hom_id_assoc, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp]
    exact key _ _ _ _ (by rw [leaves_append, List.map_append]; rfl) _
      (flatIso_append r T' (s i))
  | spike a r, T', i => by
    have key : ∀ {A B E F : Center C} {X Y Z XY W N : List (Center C)} (κ : F ⟶ B ⊗ E)
        (fa : A ⟶ listObj id X) (fb : B ⟶ listObj id Y) (fe : E ⟶ listObj id Z)
        (f : F ⟶ listObj id W) (hW : W = Y ++ Z) (hXY : X ++ Y = XY) (hN : X ++ W = N)
        (e : listObj id N = listObj id (XY ++ Z)),
        κ ≫ (fb ⊗ₘ fe) ≫ (appIso id Y Z).inv = f ≫ eqToHom (congrArg (listObj id) hW) →
        (A ◁ κ ≫ (α_ A B E).inv) ≫ (((fa ⊗ₘ fb) ≫ (appIso id X Y).inv ≫
            eqToHom (congrArg (listObj id) hXY)) ⊗ₘ fe) ≫ (appIso id XY Z).inv =
          ((fa ⊗ₘ f) ≫ (appIso id X W).inv ≫ eqToHom (congrArg (listObj id) hN)) ≫
            eqToHom e := by
      intro A B E F X Y Z XY W N κ fa fb fe f hW hXY hN e h
      subst hW hXY hN
      simp only [eqToHom_refl, Category.comp_id, Category.assoc] at h ⊢
      rw [← h, ← cancel_mono (eqToHom e.symm)]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← flatIso_assoc, Iso.inv_hom_id_assoc, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.id_comp]
    exact key _ _ _ _ _ (by rw [leaves_append, List.map_append]; rfl) List.map_append.symm
      List.map_append.symm _ (flatIso_append r T' (s (a.last s (s i))))

end TreeShape

end ShortProofs.TuraevViroExtended
