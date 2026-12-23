/-
The value of the word of a plane tree with a branch grafted onto one of its leaves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidWords
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeSubdivision

/-!
# Grafted plane trees

A leaf of a plane tree is replaced by an edge with a branch at its far end.  When the strands of
the branch and of the two sides of this edge are bundled into the strand of the leaf, with the
value of the branch carried across the edge as the morphism at the leaf, the value of the word of
the tree is the value of the grafted word.

## Main definitions

* `TreeShape.graft`: the shape with a branch at the leaf `i₀`.
* `TreeShape.graftDarts`: the darts over a dart.
* `TreeShape.branchValue`: the value of the branch carried across its edge.

## Main results

* `TreeShape.value_spike_eq_branchValue`: a word that begins with an edge, from its branch.
* `TreeShape.iterate_graft`, `TreeShape.block_graft`: the word and the product of the colours.
* `TreeShape.value_graft`: **the values.**
* `TreeShape.value_comp_leaves`: morphisms of the centre at the leaves leave the value.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace TreeShape

variable {ι' : Type t} [DecidableEq ι'] (s' : ι' → ι') (i₀ : ι') (P : TreeShape)

/-- The shape with the branch `P` on an edge at the leaf `i₀`. -/
def graft : TreeShape → TreeShape → ι' → TreeShape
  | nil, _, _ => nil
  | leaf r, P, i => if i = i₀ then spike P (r.graft P (s' i)) else leaf (r.graft P (s' i))
  | spike a r, P, i => spike (a.graft P (s' i)) (r.graft P (s' (a.last s' (s' i))))

/-- No side of an edge of the word that starts at `i` is `i₀`. -/
def OffEdges : TreeShape → ι' → Prop
  | nil, _ => True
  | leaf r, i => r.OffEdges (s' i)
  | spike a r, i => i ≠ i₀ ∧ a.last s' (s' i) ≠ i₀ ∧ a.OffEdges (s' i) ∧
      r.OffEdges (s' (a.last s' (s' i)))

variable {ι : Type t} (s : ι → ι) (j : ι' → ι)

/-- The darts over a dart: over `i₀` the two sides of the new edge with the word of the branch
between them, over the others one. -/
def graftDarts (y : ι') : List ι :=
  if y = i₀ then List.iterate s (j i₀) ((spike P nil).len 0) else [j y]

variable {s' i₀ P s j}

/-- One dart lies over a dart other than the leaf. -/
theorem graftDarts_of_ne {y : ι'} (hy : y ≠ i₀) : graftDarts i₀ P s j y = [j y] := if_neg hy

/-- The darts over the leaf. -/
theorem graftDarts_self :
    graftDarts i₀ P s j i₀ = List.iterate s (j i₀) ((spike P nil).len 0) := if_pos rfl

/-- A word that begins with an edge is the edge with its branch, then the rest. -/
theorem iterate_spike (P : TreeShape) (m : ℕ) (K : ι) :
    List.iterate s K ((spike P nil).len m) =
      List.iterate s K ((spike P nil).len 0) ++ List.iterate s ((spike P nil).last s K) m := by
  rw [(spike P nil).len_eq_add m, List.iterate_add, (spike P nil).iterate_len s 0]
  rfl

variable (h₀ : ∀ y, y ≠ i₀ → s (j y) = j (s' y))
  (h₁ : s (P.last s (s (j i₀))) = j (s' i₀))

include h₀ h₁

/-- The dart after the grafted word lies over the dart after the word. -/
theorem last_graft : ∀ (T : TreeShape) (i : ι'), T.OffEdges s' i₀ i →
    (T.graft s' i₀ P i).last s (j i) = j (T.last s' i)
  | nil, _, _ => rfl
  | leaf r, i, hm => by
    by_cases hi : i = i₀
    · simp only [graft, if_pos hi, last]
      rw [hi, h₁, last_graft r _ (hi ▸ hm)]
    · simp only [graft, if_neg hi, last]
      rw [h₀ i hi, last_graft r _ hm]
  | spike a r, i, hm => by
    simp only [graft, last]
    rw [h₀ i hm.1, last_graft a _ hm.2.2.1, h₀ _ hm.2.1, last_graft r _ hm.2.2.2]

/-- **The word of the grafted tree** is the word with every dart replaced by those over it. -/
theorem iterate_graft : ∀ (T : TreeShape) (n N : ℕ) (i : ι'), T.OffEdges s' i₀ i →
    List.iterate s (j (T.last s' i)) N =
      (List.iterate s' (T.last s' i) n).flatMap (graftDarts i₀ P s j) →
    List.iterate s (j i) ((T.graft s' i₀ P i).len N) =
      (List.iterate s' i (T.len n)).flatMap (graftDarts i₀ P s j)
  | nil, _, _, _, _, h => h
  | leaf r, n, N, i, hm, h => by
    show _ = graftDarts i₀ P s j i ++
      (List.iterate s' (s' i) (r.len n)).flatMap (graftDarts i₀ P s j)
    by_cases hi : i = i₀
    · simp only [graft, if_pos hi]
      rw [← iterate_graft r n N _ hm h, hi, graftDarts_self]
      exact (iterate_spike P _ (j i₀)).trans
        (congrArg (fun x => _ ++ List.iterate s x _) h₁)
    · simp only [graft, if_neg hi]
      rw [← iterate_graft r n N _ hm h, graftDarts_of_ne hi]
      exact congrArg (fun x => j i :: List.iterate s x _) (h₀ i hi)
  | spike a r, n, N, i, hm, h => by
    have hr := iterate_graft r n N _ hm.2.2.2 h
    show j i :: List.iterate s (s (j i)) ((a.graft s' i₀ P (s' i)).len _) =
      graftDarts i₀ P s j i ++
        (List.iterate s' (s' i) (a.len (r.len n + 1))).flatMap (graftDarts i₀ P s j)
    rw [h₀ i hm.1, graftDarts_of_ne hm.1, iterate_graft a (r.len n + 1) _ _ hm.2.2.1 ?_]
    · rfl
    · show j (a.last s' (s' i)) :: List.iterate s (s (j (a.last s' (s' i)))) _ =
        graftDarts i₀ P s j _ ++ _
      rw [h₀ _ hm.2.1, graftDarts_of_ne hm.2.1, hr]
      rfl

/-- The leaves of the grafted tree. -/
theorem leaves_graft : ∀ (T : TreeShape) (i : ι'), T.OffEdges s' i₀ i →
    (T.graft s' i₀ P i).leaves s (j i) = (T.leaves s' i).flatMap
      fun y => if y = i₀ then P.leaves s (s (j i₀)) else [j y]
  | nil, _, _ => rfl
  | leaf r, i, hm => by
    by_cases hi : i = i₀
    · simp only [graft, if_pos hi, leaves, List.flatMap_cons]
      rw [show s (P.last s (s (j i))) = j (s' i) by rw [hi]; exact h₁, leaves_graft r _ hm, hi]
    · simp only [graft, if_neg hi, leaves, List.flatMap_cons, List.singleton_append]
      rw [h₀ i hi, leaves_graft r _ hm]
  | spike a r, i, hm => by
    simp only [graft, leaves, List.flatMap_append]
    rw [h₀ i hm.1, last_graft h₀ h₁ a _ hm.2.2.1, h₀ _ hm.2.1, leaves_graft a _ hm.2.2.1,
      leaves_graft r _ hm.2.2.2]

/-- The first darts of the edges of the grafted tree: those over the edges, and the edges of the
branch. -/
theorem spikes_graft : ∀ (T : TreeShape) (i : ι'), T.OffEdges s' i₀ i →
    ((T.graft s' i₀ P i).spikes s (j i)).Perm ((T.spikes s' i).map j ++
      (T.leaves s' i).flatMap fun y => if y = i₀ then j i₀ :: P.spikes s (s (j i₀)) else [])
  | nil, _, _ => List.Perm.refl _
  | leaf r, i, hm => by
    have h := spikes_graft r (s' i) hm
    by_cases hi : i = i₀
    · simp only [graft, if_pos hi, spikes, leaves, List.flatMap_cons]
      rw [show s (P.last s (s (j i))) = j (s' i) by rw [hi]; exact h₁, hi]
      rw [hi] at h
      exact ((h.append_left (j i₀ :: P.spikes s (s (j i₀)))).trans
        (List.perm_append_comm_assoc _ _ _))
    · simp only [graft, if_neg hi, spikes, leaves, List.flatMap_cons, List.nil_append]
      rw [h₀ i hi]
      exact h
  | spike a r, i, hm => by
    have ha := spikes_graft a _ hm.2.2.1
    have hr := spikes_graft r _ hm.2.2.2
    simp only [graft, spikes, leaves, List.map_cons, List.cons_append, List.map_append,
      List.flatMap_append]
    rw [h₀ i hm.1, last_graft h₀ h₁ a _ hm.2.2.1, h₀ _ hm.2.1]
    exact (((ha.append hr).trans ((List.Perm.of_eq (List.append_assoc _ _ _)).trans
      (((List.perm_append_comm_assoc _ _ _).append_left _).trans
        (List.Perm.of_eq (List.append_assoc _ _ _).symm))))).cons _

/-- The branches of the grafted tree end at the partners of the darts before them. -/
theorem paired_graft {fl : ι → ι} {fl' : ι' → ι'} (hf : ∀ y, y ≠ i₀ → fl (j y) = j (fl' y))
    (hP : P.Paired s fl (s (j i₀))) (hK : P.last s (s (j i₀)) = fl (j i₀)) :
    ∀ (T : TreeShape) (i : ι'), T.OffEdges s' i₀ i → T.Paired s' fl' i →
      (T.graft s' i₀ P i).Paired s fl (j i)
  | nil, _, _, _ => trivial
  | leaf r, i, hm, hp => by
    have hr := paired_graft hf hP hK r (s' i) hm hp
    by_cases hi : i = i₀
    · simp only [graft, if_pos hi, Paired]
      rw [hi, h₁]
      exact ⟨hP, hi ▸ hr, hK⟩
    · simp only [graft, if_neg hi, Paired]
      rw [h₀ i hi]
      exact hr
  | spike a r, i, hm, hp => by
    have ha := paired_graft hf hP hK a _ hm.2.2.1 hp.1
    have hr := paired_graft hf hP hK r _ hm.2.2.2 hp.2.1
    simp only [graft, Paired]
    rw [h₀ i hm.1, last_graft h₀ h₁ a _ hm.2.2.1, h₀ _ hm.2.1, hf i hm.1]
    exact ⟨ha, hr, congrArg j hp.2.2⟩

omit h₀ h₁

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {z : ι → Center C}
  {z' : ι' → Center C}

variable (hz₀ : z' i₀ = P.block s z (s (j i₀))) (hz : ∀ y, y ≠ i₀ → z' y = z (j y))

include h₀ h₁ hz₀ hz in
/-- The grafted tree has the product of the colours of the tree. -/
theorem block_graft : ∀ (T : TreeShape) (i : ι'), T.OffEdges s' i₀ i →
    (T.graft s' i₀ P i).block s z (j i) = T.block s' z' i
  | nil, _, _ => rfl
  | leaf r, i, hm => by
    by_cases hi : i = i₀
    · simp only [graft, if_pos hi]
      rw [block_spike_eq z P _ rfl rfl
          (show s (P.last s (s (j i))) = j (s' i) by rw [hi]; exact h₁),
        block_graft r _ hm, hi, ← hz₀, ← hi]
      rfl
    · simp only [graft, if_neg hi]
      show z (j i) ⊗ _ = z' i ⊗ _
      rw [h₀ i hi, block_graft r _ hm, hz i hi]
  | spike a r, i, hm => by
    simp only [graft]
    rw [block_spike_eq z _ _ (h₀ i hm.1) (last_graft h₀ h₁ a _ hm.2.2.1) (h₀ _ hm.2.1),
      block_graft a _ hm.2.2.1, block_graft r _ hm.2.2.2]
    rfl

section Branch

variable {A : ι → C} (v : ∀ i, A i ⟶ (z i).1) (e : ∀ i k, A i ⊗ A k ⟶ 𝟙_ C)

variable (s z) in
/-- The value of a branch carried across its edge: the morphism on the strands over the leaf. -/
def branchValue (P : TreeShape) (K : ι) :
    listObj A (List.iterate s K ((spike P nil).len 0)) ⟶ (P.block s z (s K)).1 :=
  A K ◁ P.value s z v e 1 (s K) (G := A (P.last s (s K)) ⊗ 𝟙_ C) (𝟙 _) ≫
    crossPair (P.block s z (s K)) (e K (P.last s (s K))) (𝟙_ C) ≫ (ρ_ _).hom

/-- A crossing closed by a pair, beside the rest. -/
theorem crossPair_append (b c : Center C) {X Y M R G : C} (Q : C) (ε : X ⊗ Q ⟶ 𝟙_ C)
    (f : Y ⟶ b.1) (g : M ⟶ c.1 ⊗ G) (τ : R ⟶ Y ⊗ (Q ⊗ 𝟙_ C)) :
    (((X ◁ (τ ≫ (f ⊗ₘ 𝟙 (Q ⊗ 𝟙_ C)))) ≫ crossPair b ε (𝟙_ C) ≫ (ρ_ b.1).hom) ⊗ₘ g) ≫
        (α_ b.1 c.1 G).inv =
      ((X ◁ (τ ≫ Y ◁ (ρ_ Q).hom)) ▷ M ≫ (α_ _ _ _).hom ≫ X ◁ (α_ _ _ _).hom) ≫
        X ◁ (f ⊗ₘ Q ◁ g) ≫ crossPair b ε (c.1 ⊗ G) ≫ (α_ b.1 c.1 G).inv := by
  rw [tensorHom_def _ g, tensorHom_def f (Q ◁ g), MonoidalCategory.whiskerLeft_comp X (f ▷ _)]
  simp only [Category.assoc]
  rw [reassoc_of% crossPair_naturality b ε g, tensorHom_id]
  dsimp only [crossPair]
  monoidal

/-- **A word that begins with an edge** is the value of its branch across the edge beside the
value of the rest. -/
theorem value_spike_eq_branchValue (P r : TreeShape) (n : ℕ) (K : ι) {G : C}
    (g : listObj A (List.iterate s ((spike P r).last s K) n) ⟶ G)
    (hl : List.iterate s K ((spike P r).len n) = List.iterate s K ((spike P nil).len 0) ++
      List.iterate s (s (P.last s (s K))) (r.len n)) :
    (spike P r).value s z v e n K g = (castIso A hl).hom ≫ (appIso A _ _).hom ≫
      (branchValue s z v e P K ⊗ₘ r.value s z v e n (s (P.last s (s K))) g) ≫
        (α_ _ _ G).inv := by
  set q := P.last s (s K) with hq
  set La := List.iterate s (s K) (P.len 0)
  have hP : List.iterate s (s K) (P.len (r.len n + 1)) =
      La ++ q :: List.iterate s (s q) (r.len n) := by
    rw [P.len_eq_add (r.len n + 1), List.iterate_add, P.iterate_len s 0]
    rfl
  have hP₁ : List.iterate s (s K) (P.len 1) = La ++ [q] := by
    rw [P.len_eq_add 1, List.iterate_add, P.iterate_len s 0]
    rfl
  unfold branchValue
  change A K ◁ P.value s z v e (r.len n + 1) (s K) (A q ◁ r.value s z v e n (s q) g) ≫
    crossPair _ _ _ ≫ _ = _
  refine (congrArg (fun m => A K ◁ m ≫ _)
    (value_append s z v e P (r.len n + 1) (s K) _ hP)).trans (Eq.trans ?_
      (congrArg (fun m => _ ≫ _ ≫ ((A K ◁ m ≫ _) ⊗ₘ _) ≫ _)
        (value_append s z v e P 1 (s K) (𝟙 _) hP₁)).symm)
  have key : ∀ (M : List ι) (R R₁ : List ι) (hR : R = La ++ q :: M) (hR₁ : R₁ = La ++ [q])
      (hh : K :: R = (K :: R₁) ++ M) {b c : Center C} (fa : listObj A La ⟶ b.1)
      (V : listObj A M ⟶ c.1 ⊗ G) (ε : A K ⊗ A q ⟶ 𝟙_ C),
      A K ◁ ((castIso A hR).hom ≫ (appIso A La (q :: M)).hom ≫ (fa ⊗ₘ A q ◁ V)) ≫
          crossPair b ε (c.1 ⊗ G) ≫ (α_ b.1 c.1 G).inv =
        (castIso A hh).hom ≫ (appIso A (K :: R₁) M).hom ≫
          ((A K ◁ ((castIso A hR₁).hom ≫ (appIso A La [q]).hom ≫ (fa ⊗ₘ 𝟙 _)) ≫
            crossPair b ε (𝟙_ C) ≫ (ρ_ b.1).hom) ⊗ₘ V) ≫ (α_ b.1 c.1 G).inv := by
    intro M R R₁ hR hR₁ hh b c fa V ε
    subst hR hR₁
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp]
    have hs := appIso_cons_snoc A K La q M hh.symm
    rw [Iso.inv_comp_eq] at hs
    rw [crossPair_append b c (A q) ε fa V (appIso A La [q]).hom]
    simp only [Category.assoc]
    rw [← reassoc_of% hs,
      castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom, Category.id_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
  exact key _ _ _ hP hP₁ hl _ _ _

/-- The value of a word that begins with the edge of a branch, for names of its darts. -/
theorem value_branch_of_eq {T₂ P r : TreeShape} (hT : T₂ = spike P r) (n : ℕ) {K p' : ι}
    (hp : s (P.last s (s K)) = p') {G : C}
    (g : listObj A (List.iterate s (T₂.last s K) n) ⟶ G)
    (h₁ : List.iterate s K (T₂.len n) = List.iterate s K ((spike P nil).len 0) ++
      List.iterate s p' (r.len n))
    (h₂ : List.iterate s (r.last s p') n = List.iterate s (T₂.last s K) n)
    (h₃ : P.block s z (s K) ⊗ r.block s z p' = T₂.block s z K) :
    T₂.value s z v e n K g = (castIso A h₁).hom ≫ (appIso A _ _).hom ≫
      ((branchValue s z v e P K ⊗ₘ r.value s z v e n p' ((castIso A h₂).hom ≫ g)) ≫
        (α_ _ _ G).inv) ≫ (eqToHom h₃).f ▷ G := by
  subst hT hp
  change _ = _ ≫ _ ≫ ((_ ⊗ₘ r.value s z v e n _ (𝟙 _ ≫ g)) ≫ _) ≫
    (𝟙 (P.block s z (s K) ⊗ r.block s z (s (P.last s (s K)))) : _ ⟶ _).f ▷ G
  rw [value_spike_eq_branchValue v e P r n K g h₁, Center.id_f, id_whiskerRight]
  erw [Category.id_comp, Category.comp_id]
  rfl

end Branch

variable {A : ι → C} {B : ι' → C} (g : ∀ y, listObj A (graftDarts i₀ P s j y) ⟶ B y)

/-- The morphism out of the strand over a dart other than the leaf. -/
def graftOne (y : ι') (hy : y ≠ i₀) : A (j y) ⟶ B y :=
  (ρ_ (A (j y))).inv ≫ (castIso A (graftDarts_of_ne hy).symm).hom ≫ g y

/-- The first block of a word is split off. -/
theorem castIso_comp_blockMap_cons (y : ι') (D : List ι) (hD : D = graftDarts i₀ P s j y)
    (L : List ι') (R : List ι) (hR : R = L.flatMap (graftDarts i₀ P s j))
    (hl : D ++ R = (y :: L).flatMap (graftDarts i₀ P s j)) {X Z : C} (u : B y ⟶ Z)
    (f : listObj B L ⟶ X) :
    (castIso A hl).hom ≫ Autonomous.blockMap (graftDarts i₀ P s j) g (y :: L) ≫ (u ⊗ₘ f) =
      (appIso A D R).hom ≫ (((castIso A hD).hom ≫ g y ≫ u) ⊗ₘ
        ((castIso A hR).hom ≫ Autonomous.blockMap (graftDarts i₀ P s j) g L ≫ f)) := by
  subst hD hR
  rw [blockMap_cons, Category.assoc, tensorHom_comp_tensorHom]
  simp only [castIso_refl, Iso.refl_hom, Category.id_comp]

/-- A word of one strand is split off. -/
theorem appIso_singleton_tensor (p : ι) (R : List ι) {Y X : C} (γ : listObj A [p] ⟶ Y)
    (φ : listObj A R ⟶ X) :
    (appIso A [p] R).hom ≫ (γ ⊗ₘ φ) = ((ρ_ (A p)).inv ≫ γ) ⊗ₘ φ := by
  simp only [appIso_cons_hom, appIso_nil_hom, tensorHom_def, MonoidalCategory.comp_whiskerRight,
    Category.assoc]
  dsimp only [listObj, List.nil_append, List.cons_append]
  monoidal

/-- The first strand of a word, over a dart other than the leaf, is split off. -/
theorem castIso_comp_blockMap_cons_ne (y : ι') (hy : y ≠ i₀) (L : List ι') (R : List ι)
    (hR : R = L.flatMap (graftDarts i₀ P s j))
    (hl : j y :: R = (y :: L).flatMap (graftDarts i₀ P s j)) {X : C} (f : listObj B L ⟶ X) :
    (castIso A hl).hom ≫ Autonomous.blockMap (graftDarts i₀ P s j) g (y :: L) ≫ B y ◁ f =
      graftOne g y hy ⊗ₘ
        ((castIso A hR).hom ≫ Autonomous.blockMap (graftDarts i₀ P s j) g L ≫ f) := by
  rw [← id_tensorHom]
  refine (castIso_comp_blockMap_cons g y [j y] (graftDarts_of_ne hy).symm L R hR hl
    (𝟙 _) f).trans ?_
  rw [appIso_singleton_tensor, Category.comp_id]
  rfl

variable {v : ∀ i, A i ⟶ (z i).1} {e : ∀ i k, A i ⊗ A k ⟶ 𝟙_ C} {v' : ∀ y, B y ⟶ (z' y).1}
  {e' : ∀ y l, B y ⊗ B l ⟶ 𝟙_ C} {fl' : ι' → ι'}

include h₀ h₁ in
/-- **The value of the grafted tree.**  With the strands over each dart bundled by `g` and the
value of the branch at the leaf `i₀`, the value of the word is the value of the grafted word. -/
theorem value_graft
    (he : ∀ y (hy : y ≠ i₀) (hl : fl' y ≠ i₀),
      (graftOne g y hy ⊗ₘ graftOne g (fl' y) hl) ≫ e' y (fl' y) = e (j y) (j (fl' y)))
    (hb : g i₀ ≫ v' i₀ = (castIso A graftDarts_self).hom ≫ branchValue s z v e P (j i₀) ≫
      eqToHom (congrArg (·.1) hz₀.symm)) :
    ∀ (T : TreeShape) (n N : ℕ) (i : ι') (hm : T.OffEdges s' i₀ i)
      (_ : T.Paired s' fl' i)
      (_ : ∀ y ∈ T.leaves s' i, ∀ hy : y ≠ i₀,
        graftOne g y hy ≫ v' y = v (j y) ≫ eqToHom (congrArg (·.1) (hz y hy).symm))
      (hl : List.iterate s (j i) ((T.graft s' i₀ P i).len N) =
        (List.iterate s' i (T.len n)).flatMap (graftDarts i₀ P s j))
      (hL : List.iterate s ((T.graft s' i₀ P i).last s (j i)) N =
        (List.iterate s' (T.last s' i) n).flatMap (graftDarts i₀ P s j)) {G : C}
      (f : listObj B (List.iterate s' (T.last s' i) n) ⟶ G),
      (castIso A hl).hom ≫
          Autonomous.blockMap (graftDarts i₀ P s j) g (List.iterate s' i (T.len n)) ≫
          T.value s' z' v' e' n i f =
        (T.graft s' i₀ P i).value s z v e N (j i)
            ((castIso A hL).hom ≫
              Autonomous.blockMap (graftDarts i₀ P s j) g (List.iterate s' (T.last s' i) n) ≫ f) ≫
          (eqToHom (block_graft h₀ h₁ hz₀ hz T i hm)).f ▷ G
  | nil, n, N, i, hm, hp, hv, hl, hL, G, f => by
    show _ ≫ _ ≫ f ≫ (λ_ G).inv = (((castIso A hL).hom ≫ _) ≫ (λ_ G).inv) ≫ 𝟙 (𝟙_ C) ▷ G
    simp only [id_whiskerRight, Category.comp_id, Category.assoc]
    rfl
  | leaf r, n, N, i, hm, hp, hv, hl, hL, G, f => by
    have hr := last_graft h₀ h₁ r (s' i) hm
    have hrT := last_graft h₀ h₁ (leaf r) i hm
    have h₂ : List.iterate s ((r.graft s' i₀ P (s' i)).last s (j (s' i))) N =
        List.iterate s (((leaf r).graft s' i₀ P i).last s (j i)) N :=
      congrArg (List.iterate s · N) (hr.trans hrT.symm)
    have hLr := h₂.trans hL
    have hlr := iterate_graft h₀ h₁ r n N (s' i) hm
      ((congrArg (List.iterate s · N) hr).symm.trans hLr)
    have ih := value_graft he hb r n N (s' i) hm hp
      (fun y hy => hv y (List.mem_cons_of_mem _ hy)) hlr hLr f
    have hB := block_graft h₀ h₁ hz₀ hz r (s' i) hm
    have key : ∀ {D R : C} {b₀ b₁ r₀ r₁ T₂ : Center C} (hx : b₀ = b₁) (hrr : r₀ = r₁)
        (h₃ : b₀ ⊗ r₀ = T₂) (h' : T₂ = b₁ ⊗ r₁) (φ : D ⟶ b₀.1) (V : R ⟶ r₀.1 ⊗ G),
        ((φ ≫ eqToHom (congrArg (·.1) hx)) ⊗ₘ (V ≫ (eqToHom hrr).f ▷ G)) ≫
            (α_ b₁.1 r₁.1 G).inv =
          (((φ ⊗ₘ V) ≫ (α_ b₀.1 r₀.1 G).inv) ≫ (eqToHom h₃).f ▷ G) ≫
            (eqToHom h').f ▷ G := by
      intro D R b₀ b₁ r₀ r₁ T₂ hx hrr h₃ h' φ V
      subst hx hrr h₃
      simp
    by_cases hi : i = i₀
    · have hT : (leaf r).graft s' i₀ P i = spike P (r.graft s' i₀ P (s' i)) := if_pos hi
      have hK : s (P.last s (s (j i))) = j (s' i) := by rw [hi]; exact h₁
      have hD : List.iterate s (j i) ((spike P nil).len 0) = graftDarts i₀ P s j i := by
        rw [hi, graftDarts_self]
      have hcons : List.iterate s (j i) ((spike P nil).len 0) ++
            List.iterate s (j (s' i)) ((r.graft s' i₀ P (s' i)).len N) =
          (List.iterate s' i ((leaf r).len n)).flatMap (graftDarts i₀ P s j) :=
        congrArg₂ (· ++ ·) hD hlr
      have hzi : P.block s z (s (j i)) = z' i := by rw [hi, hz₀]
      have hbi : (castIso A hD).hom ≫ g i ≫ v' i =
          branchValue s z v e P (j i) ≫ eqToHom (congrArg (·.1) hzi) := by
        subst hi
        rw [hb, castIso_hom_trans_assoc, castIso_refl]
        exact Category.id_comp _
      refine Eq.trans ?_ (congrArg
        (· ≫ (eqToHom (block_graft h₀ h₁ hz₀ hz (leaf r) i hm)).f ▷ G)
        (value_branch_of_eq v e hT N hK _ (hl.trans hcons.symm) h₂
          ((block_spike_eq z P _ rfl rfl hK).symm.trans
            (congrArg (fun U => TreeShape.block s z U (j i)) hT).symm))).symm
      rw [← castIso_hom_trans A (hl.trans hcons.symm) hcons, Category.assoc]
      refine Eq.trans (congrArg ((castIso A (hl.trans hcons.symm)).hom ≫ ·) ?_)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      refine (congrArg (fun m => (castIso A hcons).hom ≫
        Autonomous.blockMap (graftDarts i₀ P s j) g (i :: List.iterate s' (s' i) (r.len n)) ≫ m)
        rfl : _ = (castIso A hcons).hom ≫ _ ≫
          ((v' i ⊗ₘ r.value s' z' v' e' n (s' i) f) ≫ (α_ _ _ G).inv)).trans ?_
      refine ((reassoc_of% (castIso_comp_blockMap_cons g i _ hD _ _ hlr hcons (v' i)
        (r.value s' z' v' e' n (s' i) f))) _).trans ?_
      rw [hbi, ih]
      refine congrArg (_ ≫ ·) ?_
      refine Eq.trans ?_ (key hzi hB _ (block_graft h₀ h₁ hz₀ hz (leaf r) i hm) _ _)
      erw [castIso_hom_trans_assoc]
      rfl
    · have hT : (leaf r).graft s' i₀ P i = leaf (r.graft s' i₀ P (s' i)) := if_neg hi
      have hcons : [j i] ++ List.iterate s (j (s' i)) ((r.graft s' i₀ P (s' i)).len N) =
          (List.iterate s' i ((leaf r).len n)).flatMap (graftDarts i₀ P s j) :=
        congrArg₂ (· ++ ·) (graftDarts_of_ne hi).symm hlr
      have hblock : z (j i) ⊗ (r.graft s' i₀ P (s' i)).block s z (j (s' i)) =
          ((leaf r).graft s' i₀ P i).block s z (j i) := by
        rw [hT]
        show _ = z (j i) ⊗ (r.graft s' i₀ P (s' i)).block s z (s (j i))
        rw [h₀ i hi]
      refine Eq.trans ?_ (congrArg
        (· ≫ (eqToHom (block_graft h₀ h₁ hz₀ hz (leaf r) i hm)).f ▷ G)
        (value_leaf_of_eq (v := v) (e := e) hT N (h₀ i hi) _ (hl.trans hcons.symm) h₂ hblock)).symm
      rw [← castIso_hom_trans A (hl.trans hcons.symm) hcons, Category.assoc]
      refine Eq.trans (congrArg ((castIso A (hl.trans hcons.symm)).hom ≫ ·) ?_)
        (Category.assoc _ _ _).symm
      show (castIso A hcons).hom ≫
        Autonomous.blockMap (graftDarts i₀ P s j) g (i :: List.iterate s' (s' i) (r.len n)) ≫
          ((v' i ⊗ₘ r.value s' z' v' e' n (s' i) f) ≫ (α_ _ _ G).inv) = _
      refine ((reassoc_of% (castIso_comp_blockMap_cons g i _ (graftDarts_of_ne hi).symm _ _ hlr
        hcons
        (v' i) (r.value s' z' v' e' n (s' i) f))) _).trans ?_
      rw [← Category.assoc (appIso A [j i] _).hom, appIso_singleton_tensor, ih]
      rw [show (ρ_ (A (j i))).inv ≫ (castIso A (graftDarts_of_ne hi).symm).hom ≫ g i ≫ v' i =
          v (j i) ≫ eqToHom (congrArg (·.1) (hz i hi).symm) by
        rw [← hv i List.mem_cons_self hi, graftOne, Category.assoc, Category.assoc]]
      refine Eq.trans ?_ (key (hz i hi).symm hB hblock
        (block_graft h₀ h₁ hz₀ hz (leaf r) i hm) _ _)
      erw [castIso_hom_trans_assoc]
      rfl
  | spike a r, n, N, i, hm, hp, hv, hl, hL, G, f => by
    have hra := last_graft h₀ h₁ a (s' i) hm.2.2.1
    have hrr := last_graft h₀ h₁ r (s' (a.last s' (s' i))) hm.2.2.2
    have hrT := last_graft h₀ h₁ (spike a r) i hm
    have h₂ : List.iterate s ((r.graft s' i₀ P (s' (a.last s' (s' i)))).last s
        (j (s' (a.last s' (s' i))))) N =
        List.iterate s (((spike a r).graft s' i₀ P i).last s (j i)) N :=
      congrArg (List.iterate s · N) (hrr.trans hrT.symm)
    have hLr := h₂.trans hL
    have hlr := iterate_graft h₀ h₁ r n N _ hm.2.2.2
      ((congrArg (List.iterate s · N) hrr).symm.trans hLr)
    have ihr := value_graft he hb r n N _ hm.2.2.2 hp.2.1
      (fun y hy => hv y (List.mem_append_right _ hy)) hlr hLr f
    set N' := (r.graft s' i₀ P (s' (a.last s' (s' i)))).len N
    have h₄ : List.iterate s ((a.graft s' i₀ P (s' i)).last s (j (s' i))) (N' + 1) =
        j (a.last s' (s' i)) :: List.iterate s (j (s' (a.last s' (s' i)))) N' := by
      rw [hra]
      exact congrArg (fun x => j (a.last s' (s' i)) :: List.iterate s x _) (h₀ _ hm.2.1)
    have hconsl : j (a.last s' (s' i)) :: List.iterate s (j (s' (a.last s' (s' i)))) N' =
        (a.last s' (s' i) :: List.iterate s' (s' (a.last s' (s' i))) (r.len n)).flatMap
          (graftDarts i₀ P s j) := by
      rw [List.flatMap_cons, graftDarts_of_ne hm.2.1, ← hlr]
      rfl
    have hLa := h₄.trans hconsl
    have hla := iterate_graft h₀ h₁ a (r.len n + 1) (N' + 1) _ hm.2.2.1
      ((congrArg (List.iterate s · _) hra).symm.trans hLa)
    have hcons : j i :: List.iterate s (j (s' i)) ((a.graft s' i₀ P (s' i)).len (N' + 1)) =
        (List.iterate s' i ((spike a r).len n)).flatMap (graftDarts i₀ P s j) := by
      show _ = (i :: List.iterate s' (s' i) (a.len (r.len n + 1))).flatMap (graftDarts i₀ P s j)
      rw [List.flatMap_cons, graftDarts_of_ne hm.1, hla]
      rfl
    have he' : ∀ l, l = fl' i → ∀ hl : l ≠ i₀,
        (graftOne g i hm.1 ⊗ₘ graftOne g l hl) ≫ e' i l = e (j i) (j l) := by
      rintro _ rfl hl
      exact he i hm.1 hl
    have hη : ∀ {b b' c c' U : Center C} (x : b = b') (y : c = c') (h : b ⊗ c = U)
        (h' : U = b' ⊗ c'), eqToHom h ≫ eqToHom h' = eqToHom x ⊗ₘ eqToHom y := by
      intro b b' c c' U x y h h'
      subst x y h
      simp
    set F := (castIso A hL).hom ≫ Autonomous.blockMap (graftDarts i₀ P s j) g
      (List.iterate s' ((spike a r).last s' i) n) ≫ f with hF
    refine Eq.trans ?_ (congrArg
      (· ≫ (eqToHom (block_graft h₀ h₁ hz₀ hz (spike a r) i hm)).f ▷ G)
      (value_spike_of_eq (v := v) (e := e) rfl N (h₀ i hm.1) hra (h₀ _ hm.2.1) _
        (hl.trans hcons.symm) h₂ h₄
        (block_spike_eq z _ _ (h₀ i hm.1) hra (h₀ _ hm.2.1)).symm)).symm
    refine (spike_step (G := G) (castIso A (hl.trans hcons.symm)).hom (castIso A hcons).hom
      (Autonomous.blockMap (graftDarts i₀ P s j) g _) (castIso A hl).hom
      (castIso_hom_trans A _ _).symm (graftOne g i hm.1) (graftOne g _ hm.2.1)
      ((castIso A hla).hom ≫ Autonomous.blockMap (graftDarts i₀ P s j) g _) rfl
      (fun m => (castIso_comp_blockMap_cons_ne g i hm.1 _ _ hla hcons m).trans
        (by rw [eqToHom_refl, Category.id_comp, Category.assoc]))
      (e (j i) (j (a.last s' (s' i)))) (e' i (a.last s' (s' i))) (he' _ hp.2.2 hm.2.1)
      (eqToHom (block_graft h₀ h₁ hz₀ hz a (s' i) hm.2.2.1))
      (eqToHom (block_graft h₀ h₁ hz₀ hz r _ hm.2.2.2))
      ((a.graft s' i₀ P (s' i)).value s z v e (N' + 1) (j (s' i)) ((castIso A h₄).hom ≫
        A (j (a.last s' (s' i))) ◁ (r.graft s' i₀ P _).value s z v e N _
          ((castIso A h₂).hom ≫ F)))
      _ ?_ (eqToHom (block_spike_eq z _ _ (h₀ i hm.1) hra (h₀ _ hm.2.1)).symm)
      (eqToHom (block_graft h₀ h₁ hz₀ hz (spike a r) i hm))
      (hη _ _ _ _)).trans ?_
    · have hin : (castIso A hLa).hom ≫ Autonomous.blockMap (graftDarts i₀ P s j) g
          (a.last s' (s' i) :: List.iterate s' (s' (a.last s' (s' i))) (r.len n)) ≫
          B _ ◁ r.value s' z' v' e' n _ f =
        ((castIso A h₄).hom ≫ A (j (a.last s' (s' i))) ◁
          (r.graft s' i₀ P _).value s z v e N _ ((castIso A h₂).hom ≫ F)) ≫
          (graftOne g _ hm.2.1 ⊗ₘ
            (eqToHom (block_graft h₀ h₁ hz₀ hz r _ hm.2.2.2)).f ▷ G) := by
        rw [← castIso_hom_trans A h₄ hconsl, Category.assoc,
          castIso_comp_blockMap_cons_ne g _ hm.2.1 _ _ hlr hconsl, ihr, hF,
          ← Category.assoc (castIso A h₂).hom, castIso_hom_trans, Category.assoc,
          ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
        rfl
      refine (Category.assoc _ _ _).trans ((value_graft he hb a (r.len n + 1) (N' + 1) _
        hm.2.2.1 hp.1 (fun y hy => hv y (List.mem_append_left _ hy)) hla hLa _).trans ?_)
      refine (congrArg
        (fun q => (a.graft s' i₀ P (s' i)).value s z v e (N' + 1) (j (s' i)) q ≫ _)
        hin).trans ?_
      rw [TreeShape.value_comp_rest]
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact (tensorHom_def' _ _).symm
    · simp only [eqToHom_refl, Category.id_comp]
      rfl

omit h₀ h₁ hz₀ hz g

omit [DecidableEq ι'] in
/-- **Morphisms of the centre at the leaves** leave the value as their product. -/
theorem value_comp_leaves {w : ι' → Center C} (u : ∀ y, B y ⟶ (w y).1) (η : ∀ y, w y ⟶ z' y)
    (T : TreeShape) (n : ℕ) (i : ι') (hv : ∀ x ∈ T.leaves s' i, v' x = u x ≫ (η x).f) {G : C}
    (f : listObj B (List.iterate s' (T.last s' i) n) ⟶ G) :
    T.value s' z' v' e' n i f = T.value s' w u e' n i f ≫ (T.blockMap s' η i).f ▷ G :=
  (value_congr s' z' e' T n i hv f).trans (value_blockMap s' u e' η T n i f).symm

end Value

end TreeShape

end ShortProofs.TuraevViroExtended

end
