/-
The value of a grafted word after a morphism of the strand at the leaf into the word of the branch.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeGraft

/-!
# A branch inserted at a leaf

A morphism of the strand at a leaf into the word of a branch on an edge, applied inside the word of
a tree and followed by the value of the grafted word, is the value of the word of the tree whose
morphism at this leaf is followed by the value of the branch carried across its edge.

## Main results

* `blockMap_insert`: such a morphism inside a word, block by block.
* `TreeShape.value_congr_offEdges`: the value needs the pairings at the edges only.
* `TreeShape.value_graft_insert`: the values.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t} {A : ι → C}
  (D : ι → List ι) (u : ∀ y, A y ⟶ listObj A (D y))

/-- Words without the replaced letter. -/
theorem castIso_comp_blockMap_id : ∀ (l : List ι) (hD : ∀ y ∈ l, [y] = D y)
    (_ : ∀ y (hy : y ∈ l), u y = (ρ_ (A y)).inv ≫ (castIso A (hD y hy)).hom)
    (hl : l = l.flatMap D),
    (castIso A hl).hom ≫ Autonomous.blockMap (A := A) (B := fun y => listObj A (D y)) D
      (fun _ => 𝟙 _) l = listMap u l
  | [], _, _, _ => by simp
  | x :: l, hD, hu, hl => by
    have hl' : l = l.flatMap D := by
      have h := hl
      rw [List.flatMap_cons, ← hD x List.mem_cons_self] at h
      exact List.cons_injective h
    rw [listMap_cons, hu x List.mem_cons_self,
      ← castIso_comp_blockMap_id l (fun y hy => hD y (List.mem_cons_of_mem _ hy))
        (fun y hy => hu y (List.mem_cons_of_mem _ hy)) hl', blockMap_cons]
    have key : ∀ (W R : List ι) (hW : [x] = W) (hR : l = R) (h : x :: l = W ++ R) {X : C}
        (f : listObj A R ⟶ X),
        (castIso A h).hom ≫ (appIso A W R).hom ≫ (𝟙 _ ⊗ₘ f) =
          ((ρ_ (A x)).inv ≫ (castIso A hW).hom) ⊗ₘ ((castIso A hR).hom ≫ f) := by
      intro W R hW hR h X f
      subst hW hR
      simp only [List.singleton_append, castIso_refl, Iso.refl_hom, Category.id_comp,
        Category.comp_id]
      rw [TreeShape.appIso_singleton_tensor, Category.comp_id]
    exact key _ _ _ hl' hl _

/-- **A morphism of one letter into a word, inside a word.** -/
theorem blockMap_insert {a : ι} {W : List ι} (hW : W = D a) (θ : A a ⟶ listObj A W)
    (hu₀ : u a = θ ≫ (castIso A hW).hom) (P₂ : List ι) :
    ∀ (P₁ : List ι) (hD : ∀ y ∈ P₁ ++ P₂, [y] = D y)
    (_ : ∀ y (hy : y ∈ P₁ ++ P₂), u y = (ρ_ (A y)).inv ≫ (castIso A (hD y hy)).hom)
    (hl : P₁ ++ (W ++ P₂) = (P₁ ++ a :: P₂).flatMap D),
    (appIso A P₁ (a :: P₂)).hom ≫
        listObj A P₁ ◁ (θ ▷ listObj A P₂ ≫ (appIso A W P₂).inv) ≫
        (appIso A P₁ (W ++ P₂)).inv ≫ (castIso A hl).hom ≫
          Autonomous.blockMap (A := A) (B := fun y => listObj A (D y)) D (fun _ => 𝟙 _)
            (P₁ ++ a :: P₂) = listMap u (P₁ ++ a :: P₂)
  | [], hD, hu, hl => by
    subst hW
    have h₂ : P₂ = P₂.flatMap D := List.append_cancel_left hl
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id] at hu₀
    simp only [List.nil_append]
    rw [listMap_cons, ← castIso_comp_blockMap_id D u P₂ hD hu h₂, hu₀, blockMap_cons]
    have key : ∀ (R : List ι) (hR : P₂ = R) (h : D a ++ P₂ = D a ++ R) {X : C}
        (f : listObj A R ⟶ X),
        (appIso A [] (a :: P₂)).hom ≫ (𝟙_ C) ◁ (θ ▷ listObj A P₂ ≫ (appIso A (D a) P₂).inv) ≫
            (appIso A [] (D a ++ P₂)).inv ≫ (castIso A h).hom ≫ (appIso A (D a) R).hom ≫
              (𝟙 _ ⊗ₘ f) = θ ⊗ₘ ((castIso A hR).hom ≫ f) := by
      intro R hR h X f
      subst hR
      simp only [castIso_refl, Iso.refl_hom, Category.id_comp, appIso_nil_hom, appIso_nil_inv]
      rw [MonoidalCategory.id_whiskerLeft, tensorHom_def θ f, id_tensorHom]
      simp
    exact key _ h₂ hl _
  | x :: P₁, hD, hu, hl => by
    have hx : [x] = D x := hD x List.mem_cons_self
    have hl' : P₁ ++ (W ++ P₂) = (P₁ ++ a :: P₂).flatMap D := by
      have h := hl
      rw [List.cons_append, List.cons_append, List.flatMap_cons, ← hx] at h
      exact List.cons_injective h
    simp only [List.cons_append]
    rw [listMap_cons, hu x List.mem_cons_self,
      ← blockMap_insert hW θ hu₀ P₂ P₁ (fun y hy => hD y (List.mem_cons_of_mem _ hy))
        (fun y hy => hu y (List.mem_cons_of_mem _ hy)) hl', blockMap_cons]
    have key : ∀ (V R : List ι) (hV : [x] = V) (hR : P₁ ++ (W ++ P₂) = R)
        (h : x :: (P₁ ++ (W ++ P₂)) = V ++ R) {X : C} (f : listObj A R ⟶ X),
        (appIso A (x :: P₁) (a :: P₂)).hom ≫
            listObj A (x :: P₁) ◁ (θ ▷ listObj A P₂ ≫ (appIso A W P₂).inv) ≫
            (appIso A (x :: P₁) (W ++ P₂)).inv ≫ (castIso A h).hom ≫ (appIso A V R).hom ≫
              (𝟙 _ ⊗ₘ f) =
          ((ρ_ (A x)).inv ≫ (castIso A hV).hom) ⊗ₘ ((appIso A P₁ (a :: P₂)).hom ≫
            listObj A P₁ ◁ (θ ▷ listObj A P₂ ≫ (appIso A W P₂).inv) ≫
            (appIso A P₁ (W ++ P₂)).inv ≫ (castIso A hR).hom ≫ f) := by
      intro V R hV hR h X f
      subst hV hR
      simp only [List.singleton_append, castIso_refl, Iso.refl_hom, Category.id_comp,
        Category.comp_id]
      rw [TreeShape.appIso_singleton_tensor, Category.comp_id, appIso_cons_hom, appIso_cons_inv,
        tensorHom_def]
      monoidal
    exact key _ _ hx hl' hl _

namespace TreeShape

omit D u

/-- The value depends on the pairings of the sides of the edges only. -/
theorem value_congr_offEdges {s : ι → ι} {z : ι → Center C} {v : ∀ y, A y ⟶ (z y).1}
    {e e' : ∀ y l, A y ⊗ A l ⟶ 𝟙_ C} {a : ι}
    (he : ∀ y l, y ≠ a → l ≠ a → e y l = e' y l) :
    ∀ (T : TreeShape) (n : ℕ) (i : ι) (_ : T.OffEdges s a i) {G : C}
      (g : listObj A (List.iterate s (T.last s i) n) ⟶ G),
      T.value s z v e n i g = T.value s z v e' n i g
  | nil, _, _, _, _, _ => rfl
  | leaf r, n, i, h, G, g => by
    change listObj A (List.iterate s (r.last s (s i)) n) ⟶ G at g
    show (_ ⊗ₘ r.value s z v e n (s i) g) ≫ _ = (_ ⊗ₘ r.value s z v e' n (s i) g) ≫ _
    rw [value_congr_offEdges he r n (s i) h g]
  | spike b r, n, i, h, G, g => by
    change listObj A (List.iterate s (r.last s (s (b.last s (s i)))) n) ⟶ G at g
    show A i ◁ b.value s z v e (r.len n + 1) (s i) (A (b.last s (s i)) ◁ r.value s z v e n _ g) ≫ _ =
      A i ◁ b.value s z v e' (r.len n + 1) (s i) (A (b.last s (s i)) ◁ r.value s z v e' n _ g) ≫ _
    rw [value_congr_offEdges he r n _ h.2.2.2 g]
    erw [value_congr_offEdges he b (r.len n + 1) (s i) h.2.2.1]
    rw [he i _ h.1 h.2.1]

variable [Preadditive C] [DecidableEq ι] {s s' : ι → ι} {a K : ι} {P : TreeShape}
  {z z' : ι → Center C} (v : ∀ y, A y ⟶ (z y).1) (v' : ∀ y, A y ⟶ (z' y).1)
  (e : ∀ y l, A y ⊗ A l ⟶ 𝟙_ C) (fl : ι → ι)
  (h₀ : ∀ y, y ≠ a → s y = if s' y = a then K else s' y)
  (h₁ : s (P.last s (s K)) = if s' a = a then K else s' a)
  (hz₀ : z' a = P.block s z (s K)) (hz : ∀ y, y ≠ a → z' y = z y)

include h₀ h₁ hz₀ hz in
/-- **A branch inserted at a leaf.** -/
theorem value_graft_insert (T : TreeShape) {i i' : ι} (hi : i' = if i = a then K else i)
    (hm : T.OffEdges s' a i) (hp : T.Paired s' fl i)
    (hv : ∀ y ∈ T.leaves s' i, ∀ hy : y ≠ a,
      v' y = v y ≫ eqToHom (congrArg (·.1) (hz y hy).symm))
    (θ : A a ⟶ listObj A (List.iterate s K ((spike P nil).len 0)))
    (hb : θ ≫ branchValue s z v e P K ≫ eqToHom (congrArg (·.1) hz₀.symm) = v' a)
    {P₁ P₂ : List ι} (hw : List.iterate s' i (T.len 0) = P₁ ++ a :: P₂)
    (ha₁ : a ∉ P₁) (ha₂ : a ∉ P₂)
    (hl : P₁ ++ (List.iterate s K ((spike P nil).len 0) ++ P₂) =
      List.iterate s i' ((T.graft s' a P i).len 0)) :
    ∃ hB : (T.graft s' a P i).block s z i' = T.block s' z' i,
      ((appIso A P₁ (a :: P₂)).hom ≫
          listObj A P₁ ◁ (θ ▷ listObj A P₂ ≫ (appIso A _ P₂).inv) ≫
          (appIso A P₁ (_ ++ P₂)).inv ≫ (castIso A hl).hom) ≫
        (T.graft s' a P i).value s z v e 0 i' (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom ≫
          eqToHom (congrArg (·.1) hB) =
        (castIso A hw.symm).hom ≫ T.value s' z' v' e 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom := by
  let j : ι → ι := fun y => if y = a then K else y
  have hja : j a = K := if_pos rfl
  have hj : ∀ y, y ≠ a → j y = y := fun y hy => if_neg hy
  obtain rfl : i' = j i := hi
  have H₀ : ∀ y, y ≠ a → s (j y) = j (s' y) := fun y hy => by rw [hj y hy]; exact h₀ y hy
  have H₁ : s (P.last s (s (j a))) = j (s' a) := by rw [hja]; exact h₁
  have Hz₀ : z' a = P.block s z (s (j a)) := by rw [hja]; exact hz₀
  have Hz : ∀ y, y ≠ a → z' y = z (j y) := fun y hy => by rw [hj y hy]; exact hz y hy
  let D := graftDarts a P s j
  have hs : ∀ y, y ≠ a → [y] = D y := fun y hy => by
    rw [show D y = [j y] from graftDarts_of_ne hy, hj y hy]
  have hW : List.iterate s K ((spike P nil).len 0) = D a := by
    rw [show D a = _ from graftDarts_self, hja]
  -- the strands over a dart as one strand
  let u : ∀ y, A y ⟶ listObj A (D y) := fun y =>
    if hy : y = a then eqToHom (congrArg A hy) ≫ θ ≫ (castIso A (hW.trans (congrArg D hy.symm))).hom
    else (ρ_ (A y)).inv ≫ (castIso A (hs y hy)).hom
  let pr : ∀ y, y ≠ a → (listObj A (D y) ⟶ A y) := fun y hy =>
    (castIso A (hs y hy).symm).hom ≫ (ρ_ (A y)).hom
  let vg : ∀ y, listObj A (D y) ⟶ (z' y).1 := fun y =>
    if hy : y = a then
      (castIso A ((congrArg D hy).trans hW.symm)).hom ≫ branchValue s z v e P K ≫
        eqToHom (congrArg (·.1) (hz₀.symm.trans (congrArg z' hy.symm)))
    else pr y hy ≫ v y ≫ eqToHom (congrArg (·.1) (hz y hy).symm)
  let eg : ∀ y l, listObj A (D y) ⊗ listObj A (D l) ⟶ 𝟙_ C := fun y l =>
    if h : y ≠ a ∧ l ≠ a then (pr y h.1 ⊗ₘ pr l h.2) ≫ e y l else 0
  let g : ∀ y, listObj A (D y) ⟶ listObj A (D y) := fun y => 𝟙 _
  have hone : ∀ y (hy : y ≠ a), graftOne (A := A) (B := fun y => listObj A (D y)) g y hy =
      eqToHom (congrArg A (hj y hy)) ≫ (ρ_ (A y)).inv ≫ (castIso A (hs y hy)).hom := fun y hy => by
    have key : ∀ (q : ι) (hq : q = y) (L : List ι) (h : [q] = L) (h' : [y] = L),
        (ρ_ (A q)).inv ≫ (castIso A h).hom ≫ 𝟙 _ =
          eqToHom (congrArg A hq) ≫ (ρ_ (A y)).inv ≫ (castIso A h').hom := by
      rintro q rfl L h h'
      subst h
      simp
    exact key _ (hj y hy) _ _ (hs y hy)
  have hpr : ∀ y (hy : y ≠ a), (ρ_ (A y)).inv ≫ (castIso A (hs y hy)).hom ≫ pr y hy = 𝟙 _ :=
    fun y hy => by simp [pr]
  have hL : List.iterate s ((T.graft s' a P i).last s (j i)) 0 =
      (List.iterate s' (T.last s' i) 0).flatMap D := rfl
  have hlD : List.iterate s (j i) ((T.graft s' a P i).len 0) =
      (List.iterate s' i (T.len 0)).flatMap D := iterate_graft H₀ H₁ T 0 0 i hm rfl
  have hval := value_graft (A := A) (B := fun y => listObj A (D y)) H₀ H₁ Hz₀ Hz g (v := v)
    (e := e) (v' := vg) (e' := eg) (fl' := fl)
    (fun y hy hl' => by
      rw [hone y hy, hone _ hl']
      simp only [eg, dif_pos (And.intro hy hl')]
      rw [tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, hpr y hy, hpr _ hl', Category.comp_id, Category.comp_id]
      have key : ∀ (y₁ y₂ : ι) (p : y₁ = y) (q : y₂ = fl y),
          (eqToHom (congrArg A p) ⊗ₘ eqToHom (congrArg A q)) ≫ e y (fl y) = e y₁ y₂ := by
        rintro _ _ rfl rfl
        simp
      exact key _ _ (hj y hy) (hj _ hl'))
    (by
      simp only [g, vg, dif_pos]
      have key : ∀ (K' : ι) (q : K = K')
          (p : D a = List.iterate s K' ((spike P nil).len 0))
          (p₀ : D a = List.iterate s K ((spike P nil).len 0))
          (h : (P.block s z (s K)).1 = (z' a).1) (h' : (P.block s z (s K')).1 = (z' a).1),
          (castIso A p₀).hom ≫ branchValue s z v e P K ≫ eqToHom h =
            (castIso A p).hom ≫ branchValue s z v e P K' ≫ eqToHom h' := by
        rintro _ rfl p p₀ h h'
        rfl
      exact (Category.id_comp _).trans (key _ hja.symm _ _ _ _))
    T 0 0 i hm hp
    (fun y hy hne => by
      rw [hone y hne]
      simp only [vg, dif_neg hne, Category.assoc, reassoc_of% (hpr y hne)]
      have key : ∀ (y₁ : ι) (p : y₁ = y) (h : (z y).1 = (z' y).1) (h' : (z y₁).1 = (z' y).1),
          eqToHom (congrArg A p) ≫ v y ≫ eqToHom h = v y₁ ≫ eqToHom h' := by
        rintro _ rfl h h'
        simp
      exact key _ (hj y hne) _ _)
    hlD hL (G := 𝟙_ C) (𝟙 _)
  refine ⟨block_graft H₀ H₁ Hz₀ Hz T i hm, ?_⟩
  have hu₀ : u a = θ ≫ (castIso A hW).hom := by simp [u]
  have hins := blockMap_insert D u hW θ hu₀ P₂ P₁
    (fun y hy => hs y fun e => (List.mem_append.1 hy).elim (e ▸ ha₁) (e ▸ ha₂))
    (fun y hy => by
      have hne : y ≠ a := fun e => (List.mem_append.1 hy).elim (e ▸ ha₁) (e ▸ ha₂)
      simp only [u, dif_neg hne])
    (hl.trans (hlD.trans (congrArg (List.flatMap D) hw)))
  have hB := block_graft H₀ H₁ Hz₀ Hz T i hm
  erw [Category.comp_id, blockMap_nil] at hval
  have hlm := T.listMap_value (B := A) (B' := fun y => listObj A (D y)) s' z' u vg eg 0 i
    (G := 𝟙_ C) (𝟙 _)
  erw [listMap_nil, Category.comp_id] at hlm
  have hcongr : T.value s' z' (fun y => u y ≫ vg y) (fun y l => (u y ⊗ₘ u l) ≫ eg y l) 0 i
      (G := 𝟙_ C) (𝟙 _) = T.value s' z' v' e 0 i (G := 𝟙_ C) (𝟙 _) := by
    refine (value_congr_offEdges (e' := e) (fun y l hy hl' => ?_) T 0 i hm (G := 𝟙_ C) (𝟙 _)).trans ?_
    swap
    · refine T.value_congr _ _ _ 0 i (fun y hy => ?_) _
      by_cases hy' : y = a
      · subst hy'
        simp only [u, vg, dif_pos, eqToHom_refl, Category.id_comp, Category.assoc,
          castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom]
        exact hb
      · simp only [u, vg, dif_neg hy', Category.assoc, reassoc_of% (hpr y hy'), hv y hy hy']
    · simp only [eg, u, dif_neg hy, dif_neg hl', dif_pos (And.intro hy hl')]
      rw [tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, hpr y hy, hpr l hl',
        id_tensorHom_id, Category.id_comp]
  have hρ : ∀ {U U' : Center C} (h : U = U'),
      (ρ_ U.1).hom ≫ eqToHom (congrArg (·.1) h) = (eqToHom h).f ▷ 𝟙_ C ≫ (ρ_ U'.1).hom := by
    rintro U _ rfl
    simp
  have h₃ := hval
  rw [show (castIso A hL).hom ≫ 𝟙 (𝟙_ C) = 𝟙 _ from Category.comp_id _] at h₃
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (hρ hB)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃.symm)))).trans ?_
  refine Eq.trans ?_ (congrArg (fun m => (castIso A hw.symm).hom ≫ m ≫ _) (hlm.trans hcongr))
  simp only [Category.assoc]
  rw [castIso_hom_trans_assoc]
  have key : ∀ (L : List ι) (hL' : P₁ ++ a :: P₂ = L)
      (h : P₁ ++ (List.iterate s K ((spike P nil).len 0) ++ P₂) = L.flatMap D) {X : C}
      (f : listObj (fun y => listObj A (D y)) L ⟶ X),
      (appIso A P₁ (a :: P₂)).hom ≫
          listObj A P₁ ◁ (θ ▷ listObj A P₂ ≫ (appIso A _ P₂).inv) ≫
          (appIso A P₁ (_ ++ P₂)).inv ≫ (castIso A h).hom ≫
            Autonomous.blockMap (graftDarts a P s j) g L ≫ f =
        (castIso A hL').hom ≫ listMap u L ≫ f := by
    rintro _ rfl h X f
    rw [castIso_refl, Iso.refl_hom, Category.id_comp, ← hins]
    simp only [Category.assoc]
    rfl
  exact key _ hw.symm _ _

end TreeShape

end ShortProofs.TuraevViroExtended
