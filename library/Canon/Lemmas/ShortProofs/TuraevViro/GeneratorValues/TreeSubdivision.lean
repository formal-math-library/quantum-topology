/-
The value of the word of a plane tree with some of its edges cut in two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorValue
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeCarry
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeNatural
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeValue
import Canon.Lemmas.StringNet.BlockMap
import Canon.Lemmas.StringNet.ThreadCompose

/-!
# Subdivided plane trees

An edge of a plane tree cut in two by a further vertex is two edges, one after another.  When the
two strands across the halves are bundled into the strand across the edge, the value of the word
of the tree is the value of the word of the subdivided tree, up to the unit objects at the new
vertices.

## Main definitions

* `TreeShape.subdivide`: the shape with the edges marked by `b` cut in two.
* `TreeShape.subdivideBlockIso`: the products of the colours of the leaves.

## Main results

* `TreeShape.iterate_subdivide`: the word of the subdivided tree.
* `TreeShape.value_subdivide`: the values.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace TreeShape

private theorem tensorHom_comp_whiskerLeft_aux {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {P Q R S X : C} (f : P ⟶ Q) (h : R ⟶ S) (φ : S ⟶ X) :
    (f ⊗ₘ h) ≫ Q ◁ φ = f ⊗ₘ (h ≫ φ) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

private theorem eqToHom_comp_eqToIso_trans {D : Type*} [Category D] {X Y Z : D} (p : X = Y)
    (q : Y = X) (I : X ≅ Z) : eqToHom p ≫ (eqToIso q ≪≫ I).hom = I.hom := by
  subst p
  simp

variable {ι' : Type t} (s' : ι' → ι') (b : ι' → Bool)

/-- The shape with the edges marked by `b` cut in two. -/
def subdivide : TreeShape → ι' → TreeShape
  | nil, _ => nil
  | leaf r, i => leaf (r.subdivide (s' i))
  | spike a r, i => cond (b i)
      (spike (spike (a.subdivide (s' i)) nil) (r.subdivide (s' (a.last s' (s' i)))))
      (spike (a.subdivide (s' i)) (r.subdivide (s' (a.last s' (s' i)))))

variable {ι : Type t} (s : ι → ι) (j : ι' → ι)

/-- The darts over a dart: two over a marked one, and one over the others. -/
def darts (y : ι') : List ι :=
  List.iterate s (j y) (cond (b y) 1 0 + 1)

variable {s' b s j}

/-- A dart of an edge that is not cut lies under one dart. -/
theorem darts_of_false {y : ι'} (hy : b y = false) : darts b s j y = [j y] := by
  simp [darts, hy]

/-- A dart of an edge that is cut lies under two darts. -/
theorem darts_of_true {y : ι'} (hy : b y = true) : darts b s j y = [j y, s (j y)] := by
  simp [darts, hy]

/-- Marked edges are marked at both sides, and leaves are not marked. -/
def Marked (T : TreeShape) (i : ι') : Prop :=
  match T with
  | nil => True
  | leaf r => b i = false ∧ Marked r (s' i)
  | spike a r => Marked a (s' i) ∧ Marked r (s' (a.last s' (s' i))) ∧
      b (a.last s' (s' i)) = b i

variable (h₀ : ∀ y, b y = false → s (j y) = j (s' y))
  (h₁ : ∀ y, b y = true → s (s (j y)) = j (s' y))

include h₀ h₁

/-- The dart after the subdivided word lies over the dart after the word. -/
theorem last_subdivide : ∀ (T : TreeShape) (i : ι'), Marked (s' := s') (b := b) T i →
    (T.subdivide s' b i).last s (j i) = j (T.last s' i)
  | nil, _, _ => rfl
  | leaf r, i, hm => by
    show (r.subdivide s' b (s' i)).last s (s (j i)) = _
    rw [h₀ i hm.1, last_subdivide r _ hm.2]
    rfl
  | spike a r, i, hm => by
    cases hb : b i with
    | false =>
      simp only [subdivide, hb, cond_false, last]
      rw [h₀ i hb, last_subdivide a _ hm.1, h₀ _ (hm.2.2.trans hb), last_subdivide r _ hm.2.1]
    | true =>
      simp only [subdivide, hb, cond_true, last]
      rw [h₁ i hb, last_subdivide a _ hm.1, h₁ _ (hm.2.2.trans hb), last_subdivide r _ hm.2.1]

/-- **The word of the subdivided tree** is the word with every dart replaced by those over it. -/
theorem iterate_subdivide : ∀ (T : TreeShape) (n N : ℕ) (i : ι'), Marked (s' := s') (b := b) T i →
    List.iterate s (j (T.last s' i)) N =
      (List.iterate s' (T.last s' i) n).flatMap (darts b s j) →
    List.iterate s (j i) ((T.subdivide s' b i).len N) =
      (List.iterate s' i (T.len n)).flatMap (darts b s j)
  | nil, _, _, _, _, h => h
  | leaf r, n, N, i, hm, h => by
    show j i :: List.iterate s (s (j i)) ((r.subdivide s' b (s' i)).len N) =
      darts b s j i ++ (List.iterate s' (s' i) (r.len n)).flatMap (darts b s j)
    rw [h₀ i hm.1, iterate_subdivide r n N _ hm.2 h, darts_of_false hm.1]
    rfl
  | spike a r, n, N, i, hm, h => by
    have hr := iterate_subdivide r n N _ hm.2.1 h
    show _ = darts b s j i ++ (List.iterate s' (s' i) (a.len (r.len n + 1))).flatMap (darts b s j)
    cases hb : b i with
    | false =>
      have hq : b (a.last s' (s' i)) = false := hm.2.2.trans hb
      simp only [subdivide, hb, cond_false, len]
      show j i :: List.iterate s (s (j i)) _ = _
      rw [h₀ i hb, darts_of_false hb, iterate_subdivide a (r.len n + 1) _ _ hm.1 ?_]
      · rfl
      · show j (a.last s' (s' i)) :: List.iterate s (s (j (a.last s' (s' i)))) _ =
          darts b s j _ ++ _
        rw [h₀ _ hq, darts_of_false hq, hr]
        rfl
    | true =>
      have hq : b (a.last s' (s' i)) = true := hm.2.2.trans hb
      simp only [subdivide, hb, cond_true, len]
      show j i :: s (j i) :: List.iterate s (s (s (j i))) _ = _
      rw [h₁ i hb, darts_of_true hb, iterate_subdivide a (r.len n + 1) _ _ hm.1 ?_]
      · rfl
      · show j (a.last s' (s' i)) :: s (j (a.last s' (s' i))) ::
          List.iterate s (s (s (j (a.last s' (s' i))))) _ = darts b s j _ ++ _
        rw [h₁ _ hq, darts_of_true hq, hr]
        rfl

omit h₀ h₁

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (z : ι → Center C)

/-- The colours over an edge that is not cut. -/
theorem block_spike_eq (a r : TreeShape) {p p' q q' : ι} (hp : s p = p')
    (hq : a.last s p' = q) (hq' : s q = q') :
    (spike a r).block s z p = a.block s z p' ⊗ r.block s z q' := by
  subst hp hq hq'
  rfl

/-- The colours over an edge that is cut in two. -/
theorem block_spike_spike_eq (a r : TreeShape) {p p' q q' : ι} (hp : s (s p) = p')
    (hq : a.last s p' = q) (hq' : s (s q) = q') :
    (spike (spike a nil) r).block s z p = (a.block s z p' ⊗ 𝟙_ (Center C)) ⊗ r.block s z q' := by
  subst hp hq hq'
  rfl

variable {z}

/-- The subdivided tree has the products of the colours of the tree, up to unit objects. -/
def subdivideBlockIso : ∀ (T : TreeShape) (i : ι'), Marked (s' := s') (b := b) T i →
    ((T.subdivide s' b i).block s z (j i) ≅ T.block s' (z ∘ j) i)
  | nil, _, _ => Iso.refl _
  | leaf r, i, hm =>
    whiskerLeftIso (z (j i))
      (eqToIso (congrArg ((r.subdivide s' b (s' i)).block s z) (h₀ i hm.1)) ≪≫
      subdivideBlockIso r (s' i) hm.2)
  | spike a r, i, hm =>
    if hb : b i = true then
      eqToIso ((congrArg (fun U => TreeShape.block s z U (j i))
          (show (spike a r).subdivide s' b i = _ by simp only [subdivide, hb, cond_true])).trans
        (block_spike_spike_eq z _ _ (h₁ i hb) (last_subdivide h₀ h₁ a _ hm.1)
          (h₁ _ (hm.2.2.trans hb)))) ≪≫
        ((ρ_ _ ≪≫ subdivideBlockIso a (s' i) hm.1) ⊗ᵢ subdivideBlockIso r _ hm.2.1)
    else
      eqToIso ((congrArg (fun U => TreeShape.block s z U (j i))
          (show (spike a r).subdivide s' b i = _ by
            simp only [subdivide, Bool.not_eq_true] at hb ⊢; simp only [hb, cond_false])).trans
        (block_spike_eq z _ _ (h₀ i (by simpa using hb)) (last_subdivide h₀ h₁ a _ hm.1)
          (h₀ _ (hm.2.2.trans (by simpa using hb))))) ≪≫
        (subdivideBlockIso a (s' i) hm.1 ⊗ᵢ subdivideBlockIso r _ hm.2.1)

variable {A : ι → C} {B : ι' → C} (g : ∀ y, listObj A (darts b s j y) ⟶ B y)

/-- The morphism out of the strand over a side that is not cut. -/
def oneMap (y : ι') (hy : b y = false) : A (j y) ⟶ B y :=
  (ρ_ (A (j y))).inv ≫ (castIso A (darts_of_false hy).symm).hom ≫ g y

/-- The morphism out of the two strands over a side that is cut. -/
def twoMap (y : ι') (hy : b y = true) : A (j y) ⊗ A (s (j y)) ⟶ B y :=
  A (j y) ◁ (ρ_ (A (s (j y)))).inv ≫ (castIso A (darts_of_true hy).symm).hom ≫ g y

/-- The first strand of a word, over an edge that is not cut, is split off. -/
theorem castIso_comp_blockMap_cons_one (y : ι') (hy : b y = false) (L : List ι') (R : List ι)
    (hR : R = L.flatMap (darts b s j))
    (hl : j y :: R = (y :: L).flatMap (darts b s j)) {X : C}
    (f : listObj B L ⟶ X) :
    (castIso A hl).hom ≫ Autonomous.blockMap (darts b s j) g (y :: L) ≫ B y ◁ f =
      oneMap g y hy ⊗ₘ ((castIso A hR).hom ≫ Autonomous.blockMap (darts b s j) g L ≫ f) := by
  rw [blockMap_cons, Category.assoc]
  have key : ∀ (D : List ι) (hD : D = [j y]) (γ : listObj A D ⟶ B y)
      (φ : listObj A (L.flatMap (darts b s j)) ⟶ X)
      (hl : j y :: R = D ++ L.flatMap (darts b s j)),
      (castIso A hl).hom ≫ (appIso A D _).hom ≫ (γ ⊗ₘ φ) =
        ((ρ_ (A (j y))).inv ≫ (castIso A hD.symm).hom ≫ γ) ⊗ₘ ((castIso A hR).hom ≫ φ) := by
    intro D hD γ φ hl
    subst hD hR
    rw [castIso_refl, castIso_refl, castIso_refl, appIso_cons_hom]
    simp only [Iso.refl_hom, Category.id_comp, tensorHom_def, MonoidalCategory.comp_whiskerRight,
      appIso]
    dsimp only [listObj, List.flatMap, Iso.symm_hom, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    monoidal
  rw [tensorHom_comp_whiskerLeft_aux]
  exact key _ (darts_of_false hy) (g y) _ hl

/-- The first two strands of a word, over an edge that is cut, are split off. -/
theorem castIso_comp_blockMap_cons_two (y : ι') (hy : b y = true) (L : List ι') (R : List ι)
    (hR : R = L.flatMap (darts b s j))
    (hl : j y :: s (j y) :: R = (y :: L).flatMap (darts b s j)) {X : C}
    (f : listObj B L ⟶ X) :
    (castIso A hl).hom ≫ Autonomous.blockMap (darts b s j) g (y :: L) ≫ B y ◁ f =
      (α_ _ _ _).inv ≫
        (twoMap g y hy ⊗ₘ ((castIso A hR).hom ≫ Autonomous.blockMap (darts b s j) g L ≫ f)) := by
  rw [blockMap_cons, Category.assoc]
  have key : ∀ (D : List ι) (hD : D = [j y, s (j y)]) (γ : listObj A D ⟶ B y)
      (φ : listObj A (L.flatMap (darts b s j)) ⟶ X)
      (hl : j y :: s (j y) :: R = D ++ L.flatMap (darts b s j)),
      (castIso A hl).hom ≫ (appIso A D _).hom ≫ (γ ⊗ₘ φ) =
        (α_ _ _ _).inv ≫ ((A (j y) ◁ (ρ_ (A (s (j y)))).inv ≫ (castIso A hD.symm).hom ≫ γ) ⊗ₘ
          ((castIso A hR).hom ≫ φ)) := by
    intro D hD γ φ hl
    subst hD hR
    rw [castIso_refl, castIso_refl, castIso_refl, appIso_cons_hom, appIso_cons_hom]
    simp only [Iso.refl_hom, Category.id_comp, tensorHom_def, MonoidalCategory.comp_whiskerRight,
      appIso]
    dsimp only [listObj, List.flatMap, Iso.symm_hom, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    monoidal
  rw [tensorHom_comp_whiskerLeft_aux]
  exact key _ (darts_of_true hy) (g y) _ hl

/-- Morphisms on the two strands of a crossing enter the pairing. -/
theorem tensorHom_whiskerRight_comp_crossPair (c : Center C) {P P' Q Q' W : C}
    (gP : P ⟶ P') (gQ : Q ⟶ Q') (e : P' ⊗ Q' ⟶ 𝟙_ C) :
    (gP ⊗ₘ c.1 ◁ gQ ▷ W) ≫ crossPair c e W = crossPair c ((gP ⊗ₘ gQ) ≫ e) W := by
  have h : gP ▷ c.1 ≫ (c.2.β P').inv = (c.2.β P).inv ≫ c.1 ◁ gP := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, c.2.naturality]
  dsimp only [crossPair]
  simp only [tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ gP ▷ c.1 ▷ (Q ⊗ W) ⊗≫
          ((P' ⊗ c.1) ◁ (gQ ▷ W) ≫ (c.2.β P').inv ▷ (Q' ⊗ W)) ⊗≫ c.1 ◁ e ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (gP ▷ c.1 ≫ (c.2.β P').inv) ▷ (Q ⊗ W) ⊗≫ c.1 ◁ (P' ◁ (gQ ▷ W)) ⊗≫
          c.1 ◁ e ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [h]
      monoidal

/-- A morphism of the centre and morphisms on the two strands enter a crossing. -/
theorem tensorHom_comp_crossPair {ca cb : Center C} (φ : ca ⟶ cb) {P P' Q Q' W W' : C}
    (gP : P ⟶ P') (gQ : Q ⟶ Q') (h : W ⟶ W') (e : P' ⊗ Q' ⟶ 𝟙_ C) :
    (gP ⊗ₘ (φ.f ⊗ₘ (gQ ⊗ₘ h))) ≫ crossPair cb e W' =
      crossPair ca ((gP ⊗ₘ gQ) ≫ e) W ≫ (φ.f ⊗ₘ h) := by
  calc
    _ = (gP ⊗ₘ ca.1 ◁ gQ ▷ W) ≫ P' ◁ ca.1 ◁ Q' ◁ h ≫
          P' ◁ φ.f ▷ (Q' ⊗ W') ≫ crossPair cb e W' := by
      have h' : φ.f ⊗ₘ (gQ ⊗ₘ h) = ca.1 ◁ (gQ ▷ W) ≫ ca.1 ◁ Q' ◁ h ≫ φ.f ▷ (Q' ⊗ W') := by
        rw [tensorHom_def', tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [h', tensorHom_def, tensorHom_def]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (gP ⊗ₘ ca.1 ◁ gQ ▷ W) ≫ crossPair ca e W ≫ ca.1 ◁ h ≫ φ.f ▷ W' := by
      rw [whiskerLeft_hom_crossPair φ e, reassoc_of% crossPair_naturality ca e h]
    _ = _ := by
      rw [reassoc_of% tensorHom_whiskerRight_comp_crossPair ca gP gQ e, tensorHom_def' φ.f h]

/-- **Two nested crossings of one branch** are one crossing of the bundled strands. -/
theorem crossPair_nested_unit (c : Center C) {P₁ P₂ Q₂ Q₁ R : C} (e₁ : P₁ ⊗ Q₁ ⟶ 𝟙_ C)
    (e₂ : P₂ ⊗ Q₂ ⟶ 𝟙_ C) :
    P₁ ◁ (P₂ ◁ (c.1 ◁ Q₂ ◁ (λ_ (Q₁ ⊗ R)).inv) ≫ crossPair c e₂ (𝟙_ C ⊗ (Q₁ ⊗ R)) ≫
        (α_ c.1 (𝟙_ C) (Q₁ ⊗ R)).inv) ≫
        crossPair (c ⊗ 𝟙_ (Center C)) e₁ R ≫ (ρ_ c).hom.f ▷ R =
      (α_ _ _ _).inv ≫ (P₁ ⊗ P₂) ◁ c.1 ◁ (α_ Q₂ Q₁ R).inv ≫
        crossPair c (nestEval e₁ e₂) R := by
  have ht : ((c ⊗ 𝟙_ (Center C)).2.β P₁).inv = (α_ P₁ c.1 (𝟙_ C)).inv ≫
      (c.2.β P₁).inv ▷ 𝟙_ C ≫ (α_ c.1 P₁ (𝟙_ C)).hom ≫ c.1 ◁ (ρ_ P₁).hom ≫
        c.1 ◁ (λ_ P₁).inv ≫ (α_ c.1 (𝟙_ C) P₁).inv := by
    apply Iso.inv_ext
    show ((α_ c.1 (𝟙_ C) P₁).hom ≫ c.1 ◁ ((λ_ P₁).hom ≫ (ρ_ P₁).inv) ≫ (α_ c.1 P₁ (𝟙_ C)).inv ≫
      (c.2.β P₁).hom ▷ 𝟙_ C ≫ (α_ P₁ c.1 (𝟙_ C)).hom) ≫ _ = 𝟙 _
    simp
  have hr : (ρ_ c).hom.f = (ρ_ c.1).hom := Center.rightUnitor_hom_f c
  dsimp only [crossPair, Center.tensor_fst, nestEval] at *
  rw [ht, hr, halfBraiding_tensor_inv']
  calc
    _ = 𝟙 _ ⊗≫ P₁ ◁ ((c.2.β P₂).inv ▷ (Q₂ ⊗ (Q₁ ⊗ R))) ⊗≫
          (((P₁ ⊗ c.1) ◁ (e₂ ▷ (Q₁ ⊗ R))) ≫ (c.2.β P₁).inv ▷ (𝟙_ C ⊗ (Q₁ ⊗ R))) ⊗≫
          c.1 ◁ e₁ ▷ R ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

variable {v : ∀ i, A i ⟶ (z i).1} {e : ∀ i k, A i ⊗ A k ⟶ 𝟙_ C}

omit g in
/-- The value of a word that starts with a leaf, for names of its darts. -/
theorem value_leaf_of_eq {T₂ r : TreeShape} (hT : T₂ = leaf r) (N : ℕ) {p p' : ι} (hp : s p = p')
    {G : C} (f : listObj A (List.iterate s (T₂.last s p) N) ⟶ G)
    (h₁ : List.iterate s p (T₂.len N) = p :: List.iterate s p' (r.len N))
    (h₂ : List.iterate s (r.last s p') N = List.iterate s (T₂.last s p) N)
    (h₃ : z p ⊗ r.block s z p' = T₂.block s z p) :
    T₂.value s z v e N p f = (castIso A h₁).hom ≫
      ((v p ⊗ₘ r.value s z v e N p' ((castIso A h₂).hom ≫ f)) ≫ (α_ _ _ G).inv) ≫
        (eqToHom h₃).f ▷ G := by
  subst hT hp
  change _ = 𝟙 _ ≫ ((v p ⊗ₘ r.value s z v e N (s p) (𝟙 _ ≫ f)) ≫ (α_ _ _ G).inv) ≫
    (𝟙 (z p ⊗ r.block s z (s p)) : _ ⟶ _).f ▷ G
  rw [Center.id_f, id_whiskerRight]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

omit g in
/-- The value of a word that starts with an edge, for names of its darts. -/
theorem value_spike_of_eq {T₂ a r : TreeShape} (hT : T₂ = spike a r) (N : ℕ) {p p' q q' : ι}
    (hp : s p = p') (hq : a.last s p' = q) (hq' : s q = q')
    {G : C} (f : listObj A (List.iterate s (T₂.last s p) N) ⟶ G)
    (h₁ : List.iterate s p (T₂.len N) = p :: List.iterate s p' (a.len (r.len N + 1)))
    (h₂ : List.iterate s (r.last s q') N = List.iterate s (T₂.last s p) N)
    (h₄ : List.iterate s (a.last s p') (r.len N + 1) = q :: List.iterate s q' (r.len N))
    (h₃ : a.block s z p' ⊗ r.block s z q' = T₂.block s z p) :
    T₂.value s z v e N p f = (castIso A h₁).hom ≫
      (A p ◁ a.value s z v e (r.len N + 1) p' ((castIso A h₄).hom ≫
          A q ◁ r.value s z v e N q' ((castIso A h₂).hom ≫ f)) ≫
        crossPair (a.block s z p') (e p q) _ ≫ (α_ _ _ G).inv) ≫ (eqToHom h₃).f ▷ G := by
  subst hT hp hq hq'
  change _ = 𝟙 _ ≫ (A p ◁ a.value s z v e (r.len N + 1) (s p) (𝟙 _ ≫
      A (a.last s (s p)) ◁ r.value s z v e N (s (a.last s (s p))) (𝟙 _ ≫ f)) ≫
      crossPair (a.block s z (s p)) (e p (a.last s (s p))) _ ≫ (α_ _ _ G).inv) ≫
    (𝟙 (a.block s z (s p) ⊗ r.block s z (s (a.last s (s p)))) : _ ⟶ _).f ▷ G
  rw [Center.id_f, id_whiskerRight]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

omit g in
/-- The value of a word that starts with an edge cut in two, for names of its darts. -/
theorem value_spike_spike_of_eq {T₂ a r : TreeShape} (hT : T₂ = spike (spike a nil) r) (N : ℕ)
    {p₁ p₂ p' q₂ q₁ q' : ι}
    (hp₁ : s p₁ = p₂) (hp : s p₂ = p') (hq : a.last s p' = q₂) (hq₁ : s q₂ = q₁) (hq' : s q₁ = q')
    {G : C} (f : listObj A (List.iterate s (T₂.last s p₁) N) ⟶ G)
    (h₁ : List.iterate s p₁ (T₂.len N) =
      p₁ :: p₂ :: List.iterate s p' (a.len (r.len N + 1 + 1)))
    (h₂ : List.iterate s (r.last s q') N = List.iterate s (T₂.last s p₁) N)
    (h₄ : List.iterate s (a.last s p') (r.len N + 1 + 1) =
      q₂ :: q₁ :: List.iterate s q' (r.len N))
    (h₃ : (a.block s z p' ⊗ 𝟙_ (Center C)) ⊗ r.block s z q' = T₂.block s z p₁) :
    T₂.value s z v e N p₁ f = (castIso A h₁).hom ≫
      (A p₁ ◁ (A p₂ ◁ a.value s z v e (r.len N + 1 + 1) p' ((castIso A h₄).hom ≫
          A q₂ ◁ ((A q₁ ◁ r.value s z v e N q' ((castIso A h₂).hom ≫ f)) ≫ (λ_ _).inv)) ≫
        crossPair (a.block s z p') (e p₂ q₂) _ ≫ (α_ _ _ _).inv) ≫
        crossPair (a.block s z p' ⊗ 𝟙_ (Center C)) (e p₁ q₁) _ ≫ (α_ _ _ G).inv) ≫
          (eqToHom h₃).f ▷ G := by
  subst hT hp₁ hp hq hq₁ hq'
  change _ = 𝟙 _ ≫ (A p₁ ◁ (A (s p₁) ◁ a.value s z v e (r.len N + 1 + 1) (s (s p₁)) (𝟙 _ ≫
      A (a.last s (s (s p₁))) ◁ ((A (s (a.last s (s (s p₁)))) ◁
        r.value s z v e N (s (s (a.last s (s (s p₁))))) (𝟙 _ ≫ f)) ≫ (λ_ _).inv)) ≫
      crossPair (a.block s z (s (s p₁))) (e (s p₁) (a.last s (s (s p₁)))) _ ≫ (α_ _ _ _).inv) ≫
      crossPair (a.block s z (s (s p₁)) ⊗ 𝟙_ (Center C)) (e p₁ (s (a.last s (s (s p₁))))) _ ≫
        (α_ _ _ G).inv) ≫
    (𝟙 ((a.block s z (s (s p₁)) ⊗ 𝟙_ (Center C)) ⊗ r.block s z (s (s (a.last s (s (s p₁))))))
      : _ ⟶ _).f ▷ G
  rw [Center.id_f, id_whiskerRight]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

omit g in
/-- A leaf on bundled and on single strands. -/
theorem leaf_step {W₀ W Wy P P' L' R G : C} {zc br br' T₂ : Center C} (c₁ : W₀ ⟶ W) (X : W ⟶ Wy)
    (Y : Wy ⟶ P' ⊗ L') (X₀ : W₀ ⟶ Wy) (hX : X₀ = c₁ ≫ X) (γ : P ⟶ P') (c : R ⟶ L')
    (e₀ : W = P ⊗ R)
    (H : ∀ {Q : C} (m : L' ⟶ Q), X ≫ Y ≫ P' ◁ m = eqToHom e₀ ≫ (γ ⊗ₘ (c ≫ m)))
    (v : P ⟶ zc.1) (v' : P' ⟶ zc.1) (hv : γ ≫ v' = v) (ψ : br ⟶ br') (V : R ⟶ br.1 ⊗ G)
    (V' : L' ⟶ br'.1 ⊗ G) (ih : c ≫ V' = V ≫ ψ.f ▷ G) (η : zc ⊗ br ⟶ T₂)
    (θ : T₂ ⟶ zc ⊗ br') (hη : η ≫ θ = zc ◁ ψ) :
    X₀ ≫ Y ≫ ((v' ⊗ₘ V') ≫ (α_ zc.1 br'.1 G).inv) =
      (c₁ ≫ (eqToHom e₀ ≫ (v ⊗ₘ V) ≫ (α_ zc.1 br.1 G).inv) ≫ η.f ▷ G) ≫ θ.f ▷ G := by
  subst hX e₀
  have hf : η.f ▷ G ≫ θ.f ▷ G = (zc.1 ◁ ψ.f) ▷ G := by
    rw [← comp_whiskerRight, ← Center.comp_f, hη]
    rfl
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    ((congrArg (c₁ ≫ ·) (Category.assoc _ _ _)).trans (congrArg (fun q => c₁ ≫ _ ≫ q) hf))).symm
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  rw [show (v' ⊗ₘ V') ≫ (α_ zc.1 br'.1 G).inv =
      P' ◁ V' ≫ v' ▷ (br'.1 ⊗ G) ≫ (α_ zc.1 br'.1 G).inv by
    rw [tensorHom_def', Category.assoc]]
  rw [reassoc_of% H V', ih, ← hv]
  refine congrArg (c₁ ≫ ·) ?_
  have key : ∀ {Z b b' : C} (u : P' ⟶ Z) (x : R ⟶ b ⊗ G) (w : b ⟶ b'),
      (γ ⊗ₘ x ≫ w ▷ G) ≫ u ▷ (b' ⊗ G) ≫ (α_ Z b' G).inv =
        ((γ ≫ u ⊗ₘ x) ≫ (α_ Z b G).inv) ≫ (Z ◁ w) ▷ G := by
    intro Z b b' u x w
    rw [Category.assoc, ← associator_inv_naturality_middle, ← tensorHom_id u,
      ← id_tensorHom Z (w ▷ G), tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.comp_id]
  simp only [eqToHom_refl, Category.id_comp]
  exact key v' V ψ.f

omit g in
/-- An edge that is not cut, on bundled and on single strands. -/
theorem spike_step {W₀ W Wy P P' Q Q' L' R G : C} {ca ca' cr cr' T₂ : Center C} (c₁ : W₀ ⟶ W)
    (X : W ⟶ Wy) (Y : Wy ⟶ P' ⊗ L') (X₀ : W₀ ⟶ Wy) (hX : X₀ = c₁ ≫ X) (γ : P ⟶ P') (γQ : Q ⟶ Q')
    (c : R ⟶ L') (e₀ : W = P ⊗ R)
    (H : ∀ {U : C} (m : L' ⟶ U), X ≫ Y ≫ P' ◁ m = eqToHom e₀ ≫ (γ ⊗ₘ (c ≫ m)))
    (e : P ⊗ Q ⟶ 𝟙_ C) (e' : P' ⊗ Q' ⟶ 𝟙_ C) (he : (γ ⊗ₘ γQ) ≫ e' = e)
    (φ : ca ⟶ ca') (ψ : cr ⟶ cr') (m : R ⟶ ca.1 ⊗ (Q ⊗ (cr.1 ⊗ G)))
    (Va' : L' ⟶ ca'.1 ⊗ (Q' ⊗ (cr'.1 ⊗ G)))
    (ih : c ≫ Va' = m ≫ (φ.f ⊗ₘ (γQ ⊗ₘ ψ.f ▷ G))) (η : ca ⊗ cr ⟶ T₂)
    (θ : T₂ ⟶ ca' ⊗ cr') (hη : η ≫ θ = φ ⊗ₘ ψ) :
    X₀ ≫ Y ≫ (P' ◁ Va' ≫ crossPair ca' e' (cr'.1 ⊗ G) ≫ (α_ ca'.1 cr'.1 G).inv) =
      (c₁ ≫ (eqToHom e₀ ≫ P ◁ m ≫ crossPair ca e (cr.1 ⊗ G) ≫ (α_ ca.1 cr.1 G).inv) ≫
        η.f ▷ G) ≫ θ.f ▷ G := by
  subst hX e₀
  have hf : η.f ▷ G ≫ θ.f ▷ G = (φ.f ⊗ₘ ψ.f) ▷ G := by
    rw [← comp_whiskerRight, ← Center.comp_f, hη]
    rfl
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    ((congrArg (c₁ ≫ ·) (Category.assoc _ _ _)).trans (congrArg (fun q => c₁ ≫ _ ≫ q) hf))).symm
  have key : ∀ {a a' b b' : C} (m : R ⟶ a ⊗ (Q ⊗ (b ⊗ G))) (f : a ⟶ a') (w : b ⟶ b')
      (κ : P ⊗ (a ⊗ (Q ⊗ (b ⊗ G))) ⟶ a ⊗ (b ⊗ G))
      (κ' : P' ⊗ (a' ⊗ (Q' ⊗ (b' ⊗ G))) ⟶ a' ⊗ (b' ⊗ G))
      (_ : (γ ⊗ₘ (f ⊗ₘ (γQ ⊗ₘ w ▷ G))) ≫ κ' = κ ≫ (f ⊗ₘ w ▷ G)),
      (γ ⊗ₘ (m ≫ (f ⊗ₘ (γQ ⊗ₘ w ▷ G)))) ≫ κ' ≫ (α_ a' b' G).inv =
        (P ◁ m ≫ κ ≫ (α_ a b G).inv) ≫ (f ⊗ₘ w) ▷ G := by
    intro a a' b b' m f w κ κ' hκ
    rw [← tensorHom_id (f ⊗ₘ w), Category.assoc, Category.assoc, ← associator_inv_naturality,
      tensorHom_id, ← reassoc_of% hκ, ← id_tensorHom P m, tensorHom_comp_tensorHom_assoc,
      Category.id_comp]
  simp only [Category.assoc]
  rw [reassoc_of% H Va', ih]
  simp only [eqToHom_refl, Category.id_comp]
  refine congrArg (c₁ ≫ ·) ((key m φ.f ψ.f (crossPair ca e (cr.1 ⊗ G))
    (crossPair ca' e' (cr'.1 ⊗ G)) ?_).trans ?_)
  · exact (tensorHom_comp_crossPair φ γ γQ (ψ.f ▷ G) e').trans (by rw [he])
  · simp only [Category.assoc]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

omit g in
/-- An edge that is cut in two, on bundled and on single strands. -/
theorem spike_spike_step {W₀ W Wy P₁ P₂ P' Q₂ Q₁ Q' L' R G : C} {ca ca' cr cr' T₂ : Center C}
    (c₁ : W₀ ⟶ W) (X : W ⟶ Wy) (Y : Wy ⟶ P' ⊗ L') (X₀ : W₀ ⟶ Wy) (hX : X₀ = c₁ ≫ X)
    (γ : P₁ ⊗ P₂ ⟶ P') (γQ : Q₂ ⊗ Q₁ ⟶ Q') (c : R ⟶ L') (e₀ : W = P₁ ⊗ (P₂ ⊗ R))
    (H : ∀ {U : C} (m : L' ⟶ U),
      X ≫ Y ≫ P' ◁ m = eqToHom e₀ ≫ (α_ P₁ P₂ R).inv ≫ (γ ⊗ₘ (c ≫ m)))
    (e₁ : P₁ ⊗ Q₁ ⟶ 𝟙_ C) (e₂ : P₂ ⊗ Q₂ ⟶ 𝟙_ C) (e' : P' ⊗ Q' ⟶ 𝟙_ C)
    (he : (γ ⊗ₘ γQ) ≫ e' = nestEval e₁ e₂)
    (φ : ca ⟶ ca') (ψ : cr ⟶ cr') (m : R ⟶ ca.1 ⊗ (Q₂ ⊗ (Q₁ ⊗ (cr.1 ⊗ G))))
    (Va' : L' ⟶ ca'.1 ⊗ (Q' ⊗ (cr'.1 ⊗ G)))
    (ih : c ≫ Va' = m ≫ ca.1 ◁ (α_ Q₂ Q₁ _).inv ≫ (φ.f ⊗ₘ (γQ ⊗ₘ ψ.f ▷ G)))
    (η : (ca ⊗ 𝟙_ (Center C)) ⊗ cr ⟶ T₂) (θ : T₂ ⟶ ca' ⊗ cr')
    (hη : η ≫ θ = ((ρ_ ca).hom ≫ φ) ⊗ₘ ψ) :
    X₀ ≫ Y ≫ (P' ◁ Va' ≫ crossPair ca' e' (cr'.1 ⊗ G) ≫ (α_ ca'.1 cr'.1 G).inv) =
      (c₁ ≫ (eqToHom e₀ ≫ P₁ ◁ (P₂ ◁ (m ≫ ca.1 ◁ Q₂ ◁ (λ_ _).inv) ≫
          crossPair ca e₂ _ ≫ (α_ _ _ _).inv) ≫
        crossPair (ca ⊗ 𝟙_ (Center C)) e₁ (cr.1 ⊗ G) ≫
          (α_ (ca ⊗ 𝟙_ (Center C)).1 cr.1 G).inv) ≫ η.f ▷ G) ≫ θ.f ▷ G := by
  subst hX e₀
  have hf : η.f ▷ G ≫ θ.f ▷ G = (((ρ_ ca).hom.f ≫ φ.f) ⊗ₘ ψ.f) ▷ G := by
    rw [← comp_whiskerRight, ← Center.comp_f, hη]
    rfl
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    ((congrArg (c₁ ≫ ·) (Category.assoc _ _ _)).trans (congrArg (fun q => c₁ ≫ _ ≫ q) hf))).symm
  have key : ∀ {a a₁ a' b b' : C} (m : R ⟶ a ⊗ (Q₂ ⊗ (Q₁ ⊗ (b ⊗ G)))) (f : a ⟶ a') (ρ : a₁ ⟶ a)
      (w : b ⟶ b') (t : a ⊗ (Q₂ ⊗ (Q₁ ⊗ (b ⊗ G))) ⟶ a ⊗ (Q₂ ⊗ (𝟙_ C ⊗ (Q₁ ⊗ (b ⊗ G)))))
      (κ₂ : P₂ ⊗ (a ⊗ (Q₂ ⊗ (𝟙_ C ⊗ (Q₁ ⊗ (b ⊗ G))))) ⟶ a₁ ⊗ (Q₁ ⊗ (b ⊗ G)))
      (κ₁ : P₁ ⊗ (a₁ ⊗ (Q₁ ⊗ (b ⊗ G))) ⟶ a₁ ⊗ (b ⊗ G))
      (κn : (P₁ ⊗ P₂) ⊗ (a ⊗ ((Q₂ ⊗ Q₁) ⊗ (b ⊗ G))) ⟶ a ⊗ (b ⊗ G))
      (κ' : P' ⊗ (a' ⊗ (Q' ⊗ (b' ⊗ G))) ⟶ a' ⊗ (b' ⊗ G))
      (_ : (γ ⊗ₘ (f ⊗ₘ (γQ ⊗ₘ w ▷ G))) ≫ κ' = κn ≫ (f ⊗ₘ w ▷ G))
      (_ : P₁ ◁ (P₂ ◁ t ≫ κ₂) ≫ κ₁ ≫ ρ ▷ (b ⊗ G) =
        (α_ P₁ P₂ _).inv ≫ (P₁ ⊗ P₂) ◁ a ◁ (α_ Q₂ Q₁ (b ⊗ G)).inv ≫ κn),
      (α_ P₁ P₂ R).inv ≫
          (γ ⊗ₘ (m ≫ a ◁ (α_ Q₂ Q₁ _).inv ≫ (f ⊗ₘ (γQ ⊗ₘ w ▷ G)))) ≫ κ' ≫ (α_ a' b' G).inv =
        (P₁ ◁ (P₂ ◁ (m ≫ t) ≫ κ₂) ≫ κ₁ ≫ (α_ a₁ b G).inv) ≫ ((ρ ≫ f) ⊗ₘ w) ▷ G := by
    intro a a₁ a' b b' m f ρ w t κ₂ κ₁ κn κ' hκ hn
    calc
      _ = (α_ P₁ P₂ R).inv ≫ (P₁ ⊗ P₂) ◁ m ≫ (P₁ ⊗ P₂) ◁ a ◁ (α_ Q₂ Q₁ _).inv ≫
            ((γ ⊗ₘ (f ⊗ₘ (γQ ⊗ₘ w ▷ G))) ≫ κ') ≫ (α_ a' b' G).inv := by
        simp only [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = P₁ ◁ P₂ ◁ m ≫ ((α_ P₁ P₂ _).inv ≫ (P₁ ⊗ P₂) ◁ a ◁ (α_ Q₂ Q₁ _).inv ≫ κn) ≫
            (f ⊗ₘ w ▷ G) ≫ (α_ a' b' G).inv := by
        rw [hκ]
        simp
      _ = _ := by
        rw [← hn, MonoidalCategory.whiskerLeft_comp P₂ m, Category.assoc,
          MonoidalCategory.whiskerLeft_comp P₁]
        simp only [Category.assoc, ← tensorHom_id, ← associator_inv_naturality]
        simp only [tensorHom_id]
        simp
        simp only [associator_naturality_left_assoc, Iso.inv_hom_id_assoc]
        rw [← tensorHom_id ρ (b ⊗ G), tensorHom_comp_tensorHom_assoc, Category.id_comp]
  simp only [Category.assoc]
  rw [reassoc_of% H Va', ih]
  simp only [eqToHom_refl, Category.id_comp]
  refine congrArg (c₁ ≫ ·) ((key m φ.f (ρ_ ca).hom.f ψ.f (ca.1 ◁ Q₂ ◁ (λ_ _).inv) _ _ _ _
    ?_ (crossPair_nested_unit ca e₁ e₂)).trans ?_)
  · exact (tensorHom_comp_crossPair φ γ γQ (ψ.f ▷ G) e').trans (by rw [he])
  · simp only [Category.assoc]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

variable {v' : ∀ y, B y ⟶ (z (j y)).1} {e' : ∀ y l, B y ⊗ B l ⟶ 𝟙_ C} {fl : ι' → ι'}

include h₀ h₁ in
/-- **The value of the subdivided tree.** With the strands over each dart bundled by `g`, the
value of the word is the value of the subdivided word. -/
theorem value_subdivide
    (he₀ : ∀ y (hy : b y = false) (hl : b (fl y) = false),
      (oneMap g y hy ⊗ₘ oneMap g (fl y) hl) ≫ e' y (fl y) = e (j y) (j (fl y)))
    (he₁ : ∀ y (hy : b y = true) (hl : b (fl y) = true),
      (twoMap g y hy ⊗ₘ twoMap g (fl y) hl) ≫ e' y (fl y) =
        nestEval (e (j y) (s (j (fl y)))) (e (s (j y)) (j (fl y)))) :
    ∀ (T : TreeShape) (n N : ℕ) (i : ι') (hm : Marked (s' := s') (b := b) T i)
      (_ : T.Paired s' fl i)
      (_ : ∀ y ∈ T.leaves s' i, ∀ hy : b y = false, oneMap g y hy ≫ v' y = v (j y))
      (hl : List.iterate s (j i) ((T.subdivide s' b i).len N) =
        (List.iterate s' i (T.len n)).flatMap (darts b s j))
      (hL : List.iterate s ((T.subdivide s' b i).last s (j i)) N =
        (List.iterate s' (T.last s' i) n).flatMap (darts b s j)) {G : C}
      (f : listObj B (List.iterate s' (T.last s' i) n) ⟶ G),
      (castIso A hl).hom ≫ Autonomous.blockMap (darts b s j) g (List.iterate s' i (T.len n)) ≫
          T.value s' (z ∘ j) v' e' n i f =
        (T.subdivide s' b i).value s z v e N (j i)
            ((castIso A hL).hom ≫
              Autonomous.blockMap (darts b s j) g (List.iterate s' (T.last s' i) n) ≫ f) ≫
          (subdivideBlockIso h₀ h₁ T i hm).hom.f ▷ G
  | nil, n, N, i, hm, hp, hv, hl, hL, G, f => by
    show _ ≫ _ ≫ f ≫ (λ_ G).inv = (((castIso A hL).hom ≫ _) ≫ (λ_ G).inv) ≫ 𝟙 (𝟙_ C) ▷ G
    simp only [id_whiskerRight, Category.comp_id, Category.assoc]
    rfl
  | leaf r, n, N, i, hm, hp, hv, hl, hL, G, f => by
    have hr := last_subdivide h₀ h₁ r (s' i) hm.2
    have hLr : List.iterate s ((r.subdivide s' b (s' i)).last s (j (s' i))) N =
        (List.iterate s' (r.last s' (s' i)) n).flatMap (darts b s j) := by
      rw [← h₀ i hm.1]
      exact hL
    have hlr := iterate_subdivide h₀ h₁ r n N (s' i) hm.2
      ((congrArg (List.iterate s · N) hr).symm.trans hLr)
    have hcons : j i :: List.iterate s (j (s' i)) ((r.subdivide s' b (s' i)).len N) =
        (List.iterate s' i ((leaf r).len n)).flatMap (darts b s j) :=
      (congrArg (fun x => j i :: List.iterate s x _) (h₀ i hm.1)).symm.trans hl
    have ih := value_subdivide he₀ he₁ r n N (s' i) hm.2 hp
      (fun y hy => hv y (List.mem_cons_of_mem _ hy)) hlr hLr f
    have h₂ := hLr.trans hL.symm
    refine Eq.trans ?_ (congrArg (· ≫ (subdivideBlockIso h₀ h₁ (leaf r) i hm).hom.f ▷ G)
      (value_leaf_of_eq (T₂ := (leaf r).subdivide s' b i) rfl N (h₀ i hm.1) _
        (hl.trans hcons.symm) h₂ (congrArg (z (j i) ⊗ ·)
          (congrArg ((r.subdivide s' b (s' i)).block s z) (h₀ i hm.1).symm)))).symm
    have hη : eqToHom (congrArg (z (j i) ⊗ ·)
        (congrArg ((r.subdivide s' b (s' i)).block s z) (h₀ i hm.1).symm)) ≫
          (subdivideBlockIso h₀ h₁ (leaf r) i hm).hom =
        z (j i) ◁ (subdivideBlockIso h₀ h₁ r (s' i) hm.2).hom := by
      have key : ∀ {X Y Z : Center C} (p : X = Y) (I : X ⟶ Z),
          eqToHom (congrArg (z (j i) ⊗ ·) p) ≫ z (j i) ◁ (eqToHom p.symm ≫ I) = z (j i) ◁ I := by
        rintro X _ Z rfl I
        simp
      simp only [subdivideBlockIso, whiskerLeftIso_hom, Iso.trans_hom, eqToIso.hom]
      exact key (congrArg ((r.subdivide s' b (s' i)).block s z) (h₀ i hm.1).symm) _
    have key := leaf_step (G := G) (zc := z (j i)) (castIso A (hl.trans hcons.symm)).hom
      (castIso A hcons).hom (Autonomous.blockMap (darts b s j) g _) (castIso A hl).hom
      (castIso_hom_trans A _ _).symm (oneMap g i hm.1) ((castIso A hlr).hom ≫
        Autonomous.blockMap (darts b s j) g _) rfl
      (fun m => (castIso_comp_blockMap_cons_one g i hm.1 _ _ hlr hcons m).trans
        (by rw [eqToHom_refl, Category.id_comp, Category.assoc]))
      (v (j i)) (v' i) (hv i List.mem_cons_self hm.1) (subdivideBlockIso h₀ h₁ r (s' i) hm.2).hom
      ((r.subdivide s' b (s' i)).value s z v e N (j (s' i)) ((castIso A h₂).hom ≫
        (castIso A hL).hom ≫ Autonomous.blockMap (darts b s j) g _ ≫ f))
      (r.value s' (z ∘ j) v' e' n (s' i) f)
      ((Category.assoc _ _ _).trans (ih.trans (congrArg (fun q => TreeShape.value s z v e _ N _ q ≫
        (subdivideBlockIso h₀ h₁ r (s' i) hm.2).hom.f ▷ G)
        (by rw [← Category.assoc (castIso A h₂).hom, castIso_hom_trans]; rfl))))
      _ _ hη
    refine key.trans ?_
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  | spike a r, n, N, i, hm, hp, hv, hl, hL, G, f => by
    have hpq : a.last s' (s' i) = fl i := hp.2.2
    have hra := last_subdivide h₀ h₁ a (s' i) hm.1
    have hrr := last_subdivide h₀ h₁ r (s' (a.last s' (s' i))) hm.2.1
    have hrT := last_subdivide h₀ h₁ (spike a r) i hm
    have h₂ : List.iterate s ((r.subdivide s' b (s' (a.last s' (s' i)))).last s
        (j (s' (a.last s' (s' i))))) N =
        List.iterate s (((spike a r).subdivide s' b i).last s (j i)) N :=
      congrArg (List.iterate s · N) (hrr.trans hrT.symm)
    have hLr := h₂.trans hL
    have hlr := iterate_subdivide h₀ h₁ r n N _ hm.2.1
      ((congrArg (List.iterate s · N) hrr).symm.trans hLr)
    have ihr := value_subdivide he₀ he₁ r n N _ hm.2.1 hp.2.1
      (fun y hy => hv y (List.mem_append_right _ hy)) hlr hLr f
    cases hb : b i with
    | false =>
      have hq : b (a.last s' (s' i)) = false := hm.2.2.trans hb
      have hT : (spike a r).subdivide s' b i = spike (a.subdivide s' b (s' i))
          (r.subdivide s' b (s' (a.last s' (s' i)))) := by
        simp only [subdivide, hb, cond_false]
      set N' := (r.subdivide s' b (s' (a.last s' (s' i)))).len N
      have h₄ : List.iterate s ((a.subdivide s' b (s' i)).last s (j (s' i))) (N' + 1) =
          j (a.last s' (s' i)) :: List.iterate s (j (s' (a.last s' (s' i)))) N' := by
        rw [hra]
        exact congrArg (fun x => j (a.last s' (s' i)) :: List.iterate s x _) (h₀ _ hq)
      have hconsl : j (a.last s' (s' i)) :: List.iterate s (j (s' (a.last s' (s' i)))) N' =
          (a.last s' (s' i) :: List.iterate s' (s' (a.last s' (s' i))) (r.len n)).flatMap
            (darts b s j) := by
        rw [List.flatMap_cons, darts_of_false hq, ← hlr]
        rfl
      have hLa := h₄.trans hconsl
      have hla := iterate_subdivide h₀ h₁ a (r.len n + 1) (N' + 1) _ hm.1
        ((congrArg (List.iterate s · _) hra).symm.trans hLa)
      have hcons : j i :: List.iterate s (j (s' i)) ((a.subdivide s' b (s' i)).len (N' + 1)) =
          (List.iterate s' i ((spike a r).len n)).flatMap (darts b s j) := by
        show _ = (i :: List.iterate s' (s' i) (a.len (r.len n + 1))).flatMap (darts b s j)
        rw [List.flatMap_cons, darts_of_false hb, hla]
        rfl
      have he : ∀ l, l = fl i → ∀ hl : b l = false,
          (oneMap g i hb ⊗ₘ oneMap g l hl) ≫ e' i l = e (j i) (j l) := by
        rintro _ rfl hl
        exact he₀ i hb hl
      have h₃ : (a.subdivide s' b (s' i)).block s z (j (s' i)) ⊗
          (r.subdivide s' b (s' (a.last s' (s' i)))).block s z (j (s' (a.last s' (s' i)))) =
            ((spike a r).subdivide s' b i).block s z (j i) := by
        rw [hT]
        exact (block_spike_eq z _ _ (h₀ i hb) hra (h₀ _ hq)).symm
      set F := (castIso A hL).hom ≫ Autonomous.blockMap (darts b s j) g
        (List.iterate s' ((spike a r).last s' i) n) ≫ f with hF
      refine Eq.trans ?_ (congrArg (· ≫ (subdivideBlockIso h₀ h₁ (spike a r) i hm).hom.f ▷ G)
        (value_spike_of_eq hT N (h₀ i hb) hra (h₀ _ hq) _ (hl.trans hcons.symm) h₂ h₄ h₃)).symm
      refine (spike_step (G := G) (castIso A (hl.trans hcons.symm)).hom (castIso A hcons).hom
        (Autonomous.blockMap (darts b s j) g _) (castIso A hl).hom
        (castIso_hom_trans A _ _).symm (oneMap g i hb) (oneMap g _ hq)
        ((castIso A hla).hom ≫ Autonomous.blockMap (darts b s j) g _) rfl
        (fun m => (castIso_comp_blockMap_cons_one g i hb _ _ hla hcons m).trans
          (by rw [eqToHom_refl, Category.id_comp, Category.assoc]))
        (e (j i) (j (a.last s' (s' i)))) (e' i (a.last s' (s' i))) (he _ hpq hq)
        (subdivideBlockIso h₀ h₁ a (s' i) hm.1).hom (subdivideBlockIso h₀ h₁ r _ hm.2.1).hom
        ((a.subdivide s' b (s' i)).value s z v e (N' + 1) (j (s' i)) ((castIso A h₄).hom ≫
          A (j (a.last s' (s' i))) ◁ (r.subdivide s' b _).value s z v e N _
            ((castIso A h₂).hom ≫ F)))
        _ ?_ (eqToHom h₃) (subdivideBlockIso h₀ h₁ (spike a r) i hm).hom ?_).trans ?_
      · have hin : (castIso A hLa).hom ≫ Autonomous.blockMap (darts b s j) g
            (a.last s' (s' i) :: List.iterate s' (s' (a.last s' (s' i))) (r.len n)) ≫
            B _ ◁ r.value s' (z ∘ j) v' e' n _ f =
          ((castIso A h₄).hom ≫ A (j (a.last s' (s' i))) ◁
            (r.subdivide s' b _).value s z v e N _ ((castIso A h₂).hom ≫ F)) ≫
            (oneMap g _ hq ⊗ₘ (subdivideBlockIso h₀ h₁ r _ hm.2.1).hom.f ▷ G) := by
          rw [← castIso_hom_trans A h₄ hconsl, Category.assoc,
            castIso_comp_blockMap_cons_one g _ hq _ _ hlr hconsl, ihr, hF,
            ← Category.assoc (castIso A h₂).hom, castIso_hom_trans, Category.assoc,
            ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
          rfl
        refine (Category.assoc _ _ _).trans ((value_subdivide he₀ he₁ a (r.len n + 1) (N' + 1)
          _ hm.1 hp.1 (fun y hy => hv y (List.mem_append_left _ hy)) hla hLa _).trans ?_)
        refine (congrArg
          (fun q => (a.subdivide s' b (s' i)).value s z v e (N' + 1) (j (s' i)) q ≫ _)
          hin).trans ?_
        rw [TreeShape.value_comp_rest]
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        exact (tensorHom_def' _ _).symm
      · simp only [subdivideBlockIso, hb, Bool.false_eq_true, dite_false]
        exact eqToHom_comp_eqToIso_trans _ _ _
      · simp only [eqToHom_refl, Category.id_comp]
        rfl
    | true =>
      have hq : b (a.last s' (s' i)) = true := hm.2.2.trans hb
      have hT : (spike a r).subdivide s' b i = spike (spike (a.subdivide s' b (s' i)) nil)
          (r.subdivide s' b (s' (a.last s' (s' i)))) := by
        simp only [subdivide, hb, cond_true]
      set N' := (r.subdivide s' b (s' (a.last s' (s' i)))).len N
      have h₄ : List.iterate s ((a.subdivide s' b (s' i)).last s (j (s' i))) (N' + 1 + 1) =
          j (a.last s' (s' i)) :: s (j (a.last s' (s' i))) ::
            List.iterate s (j (s' (a.last s' (s' i)))) N' := by
        rw [hra]
        exact congrArg (fun x => j (a.last s' (s' i)) :: s (j (a.last s' (s' i))) ::
          List.iterate s x _) (h₁ _ hq)
      have hconsl : j (a.last s' (s' i)) :: s (j (a.last s' (s' i))) ::
            List.iterate s (j (s' (a.last s' (s' i)))) N' =
          (a.last s' (s' i) :: List.iterate s' (s' (a.last s' (s' i))) (r.len n)).flatMap
            (darts b s j) := by
        rw [List.flatMap_cons, darts_of_true hq, ← hlr]
        rfl
      have hLa := h₄.trans hconsl
      have hla := iterate_subdivide h₀ h₁ a (r.len n + 1) (N' + 1 + 1) _ hm.1
        ((congrArg (List.iterate s · _) hra).symm.trans hLa)
      have hcons : j i :: s (j i) ::
            List.iterate s (j (s' i)) ((a.subdivide s' b (s' i)).len (N' + 1 + 1)) =
          (List.iterate s' i ((spike a r).len n)).flatMap (darts b s j) := by
        show _ = (i :: List.iterate s' (s' i) (a.len (r.len n + 1))).flatMap (darts b s j)
        rw [List.flatMap_cons, darts_of_true hb, hla]
        rfl
      have he : ∀ l, l = fl i → ∀ hl : b l = true,
          (twoMap g i hb ⊗ₘ twoMap g l hl) ≫ e' i l =
            nestEval (e (j i) (s (j l))) (e (s (j i)) (j l)) := by
        rintro _ rfl hl
        exact he₁ i hb hl
      have h₃ : ((a.subdivide s' b (s' i)).block s z (j (s' i)) ⊗ 𝟙_ (Center C)) ⊗
          (r.subdivide s' b (s' (a.last s' (s' i)))).block s z (j (s' (a.last s' (s' i)))) =
            ((spike a r).subdivide s' b i).block s z (j i) := by
        rw [hT]
        exact (block_spike_spike_eq z _ _ (h₁ i hb) hra (h₁ _ hq)).symm
      set F := (castIso A hL).hom ≫ Autonomous.blockMap (darts b s j) g
        (List.iterate s' ((spike a r).last s' i) n) ≫ f with hF
      refine Eq.trans ?_ (congrArg (· ≫ (subdivideBlockIso h₀ h₁ (spike a r) i hm).hom.f ▷ G)
        (value_spike_spike_of_eq hT N rfl (h₁ i hb) hra rfl (h₁ _ hq) _ (hl.trans hcons.symm)
          h₂ h₄ h₃)).symm
      refine (spike_spike_step (G := G) (castIso A (hl.trans hcons.symm)).hom (castIso A hcons).hom
        (Autonomous.blockMap (darts b s j) g _) (castIso A hl).hom
        (castIso_hom_trans A _ _).symm (twoMap g i hb) (twoMap g _ hq)
        ((castIso A hla).hom ≫ Autonomous.blockMap (darts b s j) g _) rfl
        (fun m => (castIso_comp_blockMap_cons_two g i hb _ _ hla hcons m).trans
          (by rw [eqToHom_refl, Category.id_comp, Category.assoc]))
        (e (j i) (s (j (a.last s' (s' i))))) (e (s (j i)) (j (a.last s' (s' i))))
        (e' i (a.last s' (s' i))) (he _ hpq hq)
        (subdivideBlockIso h₀ h₁ a (s' i) hm.1).hom (subdivideBlockIso h₀ h₁ r _ hm.2.1).hom
        ((a.subdivide s' b (s' i)).value s z v e (N' + 1 + 1) (j (s' i)) ((castIso A h₄).hom ≫
          A (j (a.last s' (s' i))) ◁ A (s (j (a.last s' (s' i)))) ◁
            (r.subdivide s' b _).value s z v e N _ ((castIso A h₂).hom ≫ F)))
        _ ?_ (eqToHom h₃) (subdivideBlockIso h₀ h₁ (spike a r) i hm).hom ?_).trans ?_
      · have hin : (castIso A hLa).hom ≫ Autonomous.blockMap (darts b s j) g
            (a.last s' (s' i) :: List.iterate s' (s' (a.last s' (s' i))) (r.len n)) ≫
            B _ ◁ r.value s' (z ∘ j) v' e' n _ f =
          ((castIso A h₄).hom ≫ A (j (a.last s' (s' i))) ◁ A (s (j (a.last s' (s' i)))) ◁
            (r.subdivide s' b _).value s z v e N _ ((castIso A h₂).hom ≫ F)) ≫
            (α_ _ _ _).inv ≫
            (twoMap g _ hq ⊗ₘ (subdivideBlockIso h₀ h₁ r _ hm.2.1).hom.f ▷ G) := by
          rw [← castIso_hom_trans A h₄ hconsl, Category.assoc,
            castIso_comp_blockMap_cons_two g _ hq _ _ hlr hconsl, ihr, hF,
            ← Category.assoc (castIso A h₂).hom, castIso_hom_trans, Category.assoc,
            associator_inv_naturality_right_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
            Category.id_comp]
          rfl
        refine (Category.assoc _ _ _).trans ((value_subdivide he₀ he₁ a (r.len n + 1)
          (N' + 1 + 1) _ hm.1 hp.1 (fun y hy => hv y (List.mem_append_left _ hy)) hla hLa _).trans
            ?_)
        refine (congrArg
          (fun q => (a.subdivide s' b (s' i)).value s z v e (N' + 1 + 1) (j (s' i)) q ≫ _)
          hin).trans ?_
        rw [TreeShape.value_comp_rest]
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        exact congrArg (_ ≫ ·) (tensorHom_def' _ _).symm
      · simp only [subdivideBlockIso, hb, dite_true]
        exact eqToHom_comp_eqToIso_trans _ _ _
      · simp only [eqToHom_refl, Category.id_comp]
        rw [← TreeShape.value_comp_rest, Category.assoc (castIso A h₄).hom,
          ← MonoidalCategory.whiskerLeft_comp]
        rfl

end Value


end TreeShape

end ShortProofs.TuraevViroExtended
