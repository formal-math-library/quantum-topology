/-
Morphisms between the labels of a surface that is to be glued.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Basic
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.GluingLaws

/-!
# Morphisms between the labels of a surface that is to be glued

The labels of a surface to be glued are two objects at the two glued circles and the labels of the
glued surface at the others; a morphism between such labels is a triple of morphisms.

## Main definitions

* `TensorCat.BakalovKirillov.pairMap G f g η`: the morphism of such a triple.
* `TensorCat.BakalovKirillov.sndEquiv G F X d l`: the action of an isomorphism `d` of the objects at
  the second glued circle.

## Main results

* `TensorCat.BakalovKirillov.labels_hom_ext`: morphisms agree if they do at the circles that stay
  and at the two glued ones.
* `TensorCat.BakalovKirillov.pairMap_comp`: morphisms compose circle by circle.
* `TensorCat.BakalovKirillov.pairMap_perm`, `TensorCat.BakalovKirillov.pairMap_union`,
  `TensorCat.BakalovKirillov.pairMap_comm`, `TensorCat.BakalovKirillov.pairMap_swap`: the morphisms
  along a morphism of surfaces, in a disjoint union, for two gluings and for the glued circles
  exchanged.
* `TensorCat.BakalovKirillov.space_pairMap_smul_fst`,
  `TensorCat.BakalovKirillov.space_pairMap_smul_snd`,
  `TensorCat.BakalovKirillov.space_pairMap_add_snd`: the spaces of surfaces are linear in them.
-/

universe v u

open CategoryTheory TensorCat
open BordismB BordismB.ParametrizedSurface
open BordismPresentation.ModularFunctor.Labels

noncomputable section

namespace TensorCat.BakalovKirillov

variable {C : Type u} [Category.{v} C] {S T : ParametrizedSurface} {a b : S.index}
  (G : Gluing S a b T) {X X' X'' Y Y' Y'' : C} {l l' l'' : T.index → C}

open Classical in
/-- The morphism of labels of the surface to be glued that is `f` and `g` at the two glued circles
and `η` at the others. -/
def pairMap (f : X ⟶ X') (g : Y ⟶ Y') (η : l ⟶ l') : G.labels X Y l ⟶ G.labels X' Y' l' :=
  fun j =>
    if h : ∃ k, G.keep k = j then
      eqToHom ((congrArg _ h.choose_spec.symm).trans (labels_keep G _ _ l h.choose)) ≫ η h.choose ≫
        eqToHom ((congrArg _ h.choose_spec.symm).trans (labels_keep G _ _ l' h.choose)).symm
    else if ha : j = a then
      eqToHom ((congrArg _ ha).trans (labels_fst G _ _ l)) ≫ f ≫
        eqToHom ((congrArg _ ha).trans (labels_fst G _ _ l')).symm
    else
      have hb : j = b := (((keep_cases G j).resolve_left h).resolve_left (Ne.symm ha)).symm
      eqToHom ((congrArg _ hb).trans (labels_snd G _ _ l)) ≫ g ≫
        eqToHom ((congrArg _ hb).trans (labels_snd G _ _ l')).symm

/-- It is `η` at the circles that stay. -/
theorem pairMap_keep (f : X ⟶ X') (g : Y ⟶ Y') (η : l ⟶ l') (k : T.index) :
    pairMap G f g η (G.keep k) =
      eqToHom (labels_keep G _ _ l k) ≫ η k ≫ eqToHom (labels_keep G _ _ l' k).symm := by
  have h : ∃ k', G.keep k' = G.keep k := ⟨k, rfl⟩
  have hc : h.choose = k := G.injective_keep h.choose_spec
  rw [pairMap, dif_pos h]
  generalize_proofs p1 p2
  revert p1 p2
  rw [hc]
  intros
  rfl

/-- It is `f` at the first glued circle. -/
theorem pairMap_fst (f : X ⟶ X') (g : Y ⟶ Y') (η : l ⟶ l') :
    pairMap G f g η a = eqToHom (labels_fst G _ _ l) ≫ f ≫ eqToHom (labels_fst G _ _ l').symm := by
  rw [pairMap, dif_neg fun ⟨k, h⟩ => keep_ne_fst G k h, dif_pos rfl]

/-- It is `g` at the second glued circle. -/
theorem pairMap_snd (f : X ⟶ X') (g : Y ⟶ Y') (η : l ⟶ l') :
    pairMap G f g η b = eqToHom (labels_snd G _ _ l) ≫ g ≫ eqToHom (labels_snd G _ _ l').symm := by
  rw [pairMap, dif_neg fun ⟨k, h⟩ => keep_ne_snd G k h, dif_neg G.ne.symm]

variable {G} in
/-- Morphisms of the labels of a surface to be glued agree if they do at the circles that stay and
at the two glued ones. -/
theorem labels_hom_ext {L M : S.index → C} {φ ψ : L ⟶ M}
    (h : ∀ k, φ (G.keep k) = ψ (G.keep k)) (ha : φ a = ψ a) (hb : φ b = ψ b) : φ = ψ :=
  funext fun j => by
    rcases keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
    exacts [h k, ha, hb]

/-- The value at a circle that stays, under any name of this circle. -/
theorem pairMap_of_keep (f : X ⟶ X') (g : Y ⟶ Y') (η : l ⟶ l') {k : T.index} {j : S.index}
    (h : G.keep k = j) :
    pairMap G f g η j = eqToHom (h ▸ labels_keep G _ _ l k) ≫ η k ≫
      eqToHom (h ▸ (labels_keep G _ _ l' k).symm) := by
  subst h
  exact pairMap_keep G f g η k

/-- The value at the first glued circle, under any name of this circle. -/
theorem pairMap_of_fst (f : X ⟶ X') (g : Y ⟶ Y') (η : l ⟶ l') {j : S.index} (h : a = j) :
    pairMap G f g η j = eqToHom (h ▸ labels_fst G _ _ l) ≫ f ≫
      eqToHom (h ▸ (labels_fst G _ _ l').symm) := by
  subst h
  exact pairMap_fst G f g η

/-- The value at the second glued circle, under any name of this circle. -/
theorem pairMap_of_snd (f : X ⟶ X') (g : Y ⟶ Y') (η : l ⟶ l') {j : S.index} (h : b = j) :
    pairMap G f g η j = eqToHom (h ▸ labels_snd G _ _ l) ≫ g ≫
      eqToHom (h ▸ (labels_snd G _ _ l').symm) := by
  subst h
  exact pairMap_snd G f g η

/-- Morphisms compose circle by circle. -/
theorem pairMap_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (η : l ⟶ l')
    (η' : l' ⟶ l'') :
    pairMap G f g η ≫ pairMap G f' g' η' = pairMap G (f ≫ f') (g ≫ g') (η ≫ η') :=
  labels_hom_ext (G := G) (fun k => by simp [pairMap_keep]) (by simp [pairMap_fst])
    (by simp [pairMap_snd])

/-- Identities give the identity. -/
theorem pairMap_id : pairMap G (𝟙 X) (𝟙 Y) (𝟙 l) = 𝟙 _ :=
  labels_hom_ext (G := G) (fun k => by simp [pairMap_keep]) (by simp [pairMap_fst])
    (by simp [pairMap_snd])

/-- A morphism of the labels of the glued surface, with the identity at the glued circles. -/
theorem labelsMap_eq_pairMap (η : l ⟶ l') : G.labelsMap X Y η = pairMap G (𝟙 X) (𝟙 Y) η :=
  labels_hom_ext (G := G)
    (fun k => by
      have h := labelsMap_keep G X Y η k
      rw [pairMap_keep, ← h]
      simp)
    (by
      have h := labelsMap_fst G X Y η
      rw [pairMap_fst, Category.id_comp, ← h]
      simp)
    (by
      have h := labelsMap_snd G X Y η
      rw [pairMap_snd, Category.id_comp, ← h]
      simp)

section Union

variable {A B X : ParametrizedSurface} (P : Union A B X) {s s' : A.index → C} {t t' : B.index → C}
  {k : X.index}

omit [Category.{v} C] in
/-- The label of a disjoint union at a circle of the first part. -/
theorem union_labels_of_inl (s : A.index → C) (t : B.index → C) {i : A.index}
    (h : P.indexEquiv k = .inl i) : P.labels s t k = s i := by
  rw [Union.labels, h, Sum.elim_inl]

omit [Category.{v} C] in
/-- The label of a disjoint union at a circle of the second part. -/
theorem union_labels_of_inr (s : A.index → C) (t : B.index → C) {i : B.index}
    (h : P.indexEquiv k = .inr i) : P.labels s t k = t i := by
  rw [Union.labels, h, Sum.elim_inr]

/-- A morphism of the labels of a disjoint union at a circle of the first part. -/
theorem unionMap_of_inl (η : s ⟶ s') (ξ : t ⟶ t') {i : A.index} (h : P.indexEquiv k = .inl i) :
    P.labelsMap η ξ k = eqToHom (union_labels_of_inl P s t h) ≫ η i ≫
      eqToHom (union_labels_of_inl P s' t' h).symm := by
  have key (r : A.index ⊕ B.index) (hr : r = .inl i) (p : Sum.elim s t r = s i)
      (q : s' i = Sum.elim s' t' r) :
      (r.rec η ξ : Sum.elim s t r ⟶ Sum.elim s' t' r) = eqToHom p ≫ η i ≫ eqToHom q := by
    subst hr
    exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
  exact key _ h _ _

/-- A morphism of the labels of a disjoint union at a circle of the second part. -/
theorem unionMap_of_inr (η : s ⟶ s') (ξ : t ⟶ t') {i : B.index} (h : P.indexEquiv k = .inr i) :
    P.labelsMap η ξ k = eqToHom (union_labels_of_inr P s t h) ≫ ξ i ≫
      eqToHom (union_labels_of_inr P s' t' h).symm := by
  have key (r : A.index ⊕ B.index) (hr : r = .inr i) (p : Sum.elim s t r = t i)
      (q : t' i = Sum.elim s' t' r) :
      (r.rec η ξ : Sum.elim s t r ⟶ Sum.elim s' t' r) = eqToHom p ≫ ξ i ≫ eqToHom q := by
    subst hr
    exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
  exact key _ h _ _

/-- Identities of the labels of the two parts give the identity. -/
theorem unionMap_id (s : A.index → C) (t : B.index → C) :
    P.labelsMap (𝟙 s) (𝟙 t) = 𝟙 (P.labels s t) := funext fun k => by
  rcases h : P.indexEquiv k with i | i
  · simp [unionMap_of_inl P _ _ h]
  · simp [unionMap_of_inr P _ _ h]

end Union

section Laws

/-- The labels of a disjoint union to be glued in its first part. -/
theorem labels_union {S' T X X' : ParametrizedSurface} (G : Gluing S a b S')
    (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (h : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k)) (Y Z : C)
    (l : S'.index → C) (m : T.index → C) :
    G'.labels Y Z (P'.labels l m) = P.labels (G.labels Y Z l) m := funext fun j => by
  rcases keep_cases G' j with ⟨k, rfl⟩ | rfl | rfl
  · have h := h k
    rw [labels_keep]
    rcases hk : P'.indexEquiv k with s | t
    · rw [hk] at h
      rw [union_labels_of_inl P' _ _ hk, union_labels_of_inl P _ _ h, labels_keep]
    · rw [hk] at h
      rw [union_labels_of_inr P' _ _ hk, union_labels_of_inr P _ _ h, id]
  · rw [labels_fst, union_labels_of_inl P _ _ (P.indexEquiv.apply_symm_apply _), labels_fst]
  · rw [labels_snd, union_labels_of_inl P _ _ (P.indexEquiv.apply_symm_apply _), labels_snd]

/-- The labels of a surface to be glued, with the two glued circles exchanged. -/
theorem labels_swap (G' : Gluing S b a T) (h : G'.keep = G.keep) (X Y : C) (l : T.index → C) :
    G.labels X Y l = G'.labels Y X l := funext fun j => by
  rcases keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
  · rw [labels_keep, ← h, labels_keep]
  · rw [labels_fst, labels_snd]
  · rw [labels_snd, labels_fst]

/-- Morphisms of labels, with the two glued circles exchanged. -/
theorem pairMap_swap (G' : Gluing S b a T) (h : G'.keep = G.keep) (f : X ⟶ X') (g : Y ⟶ Y')
    (η : l ⟶ l') (hl : G.labels X Y l = G'.labels Y X l)
    (hl' : G.labels X' Y' l' = G'.labels Y' X' l') :
    eqToHom hl ≫ pairMap G' g f η = pairMap G f g η ≫ eqToHom hl' :=
  labels_hom_ext (G := G)
    (fun k => by simp [pairMap_keep, pairMap_of_keep G' _ _ _ (congrFun h k)])
    (by simp [pairMap_fst, pairMap_snd]) (by simp [pairMap_fst, pairMap_snd])

/-- Morphisms of labels along a morphism of surfaces which comes from another one. -/
theorem pairMap_perm {S' T' : ParametrizedSurface} {a' b' : S'.index} (G' : Gluing S' a' b' T')
    {σ : S.index ≃ S'.index} {τ : T.index ≃ T'.index} (ha : σ a = a') (hb : σ b = b')
    (hk : ∀ j, σ (G.keep j) = G'.keep (τ j)) (f : X ⟶ X') (g : Y ⟶ Y') {l l' : T'.index → C}
    (η : l ⟶ l') (hl : G.labels X Y (fun j => l (τ j)) = fun j => G'.labels X Y l (σ j))
    (hl' : G.labels X' Y' (fun j => l' (τ j)) = fun j => G'.labels X' Y' l' (σ j)) :
    pairMap G f g (fun j => η (τ j)) ≫ eqToHom hl' =
      eqToHom hl ≫ fun j => pairMap G' f g η (σ j) :=
  labels_hom_ext (G := G)
    (fun k => by simp [Functor.eqToHom_proj, pairMap_keep, pairMap_of_keep G' _ _ _ (hk k).symm])
    (by simp [Functor.eqToHom_proj, pairMap_fst, pairMap_of_fst G' _ _ _ ha.symm])
    (by simp [Functor.eqToHom_proj, pairMap_snd, pairMap_of_snd G' _ _ _ hb.symm])

/-- Morphisms of labels for two gluings at disjoint pairs of circles. -/
theorem pairMap_comm {S₁ S₂ : ParametrizedSurface} {c d : S.index} {c₁ d₁ : S₁.index}
    {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T) (G₂ : Gluing S c d S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (hc : G₁.keep c₁ = c) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a)
    (hb : G₂.keep b₂ = b) (hk : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k)) {Z Z' W W' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : Z ⟶ Z') (g' : W ⟶ W') (η : l ⟶ l')
    (hl : G₁.labels X Y (G₁₂.labels Z W l) = G₂.labels Z W (G₂₁.labels X Y l))
    (hl' : G₁.labels X' Y' (G₁₂.labels Z' W' l') = G₂.labels Z' W' (G₂₁.labels X' Y' l')) :
    pairMap G₁ f g (pairMap G₁₂ f' g' η) ≫ eqToHom hl' =
      eqToHom hl ≫ pairMap G₂ f' g' (pairMap G₂₁ f g η) :=
  labels_hom_ext (G := G₁)
    (fun k => by
      rcases keep_cases G₁₂ k with ⟨k, rfl⟩ | rfl | rfl
      · simp [pairMap_keep, pairMap_of_keep G₂ _ _ _ (hk k).symm]
      · simp [pairMap_keep, pairMap_fst, pairMap_of_fst G₂ _ _ _ hc.symm]
      · simp [pairMap_keep, pairMap_snd, pairMap_of_snd G₂ _ _ _ hd.symm])
    (by simp [pairMap_fst, pairMap_of_keep G₂ _ _ _ ha])
    (by simp [pairMap_snd, pairMap_of_keep G₂ _ _ _ hb])

/-- Morphisms of labels for a gluing in the first part of a disjoint union. -/
theorem pairMap_union {S' T U U' : ParametrizedSurface} (G : Gluing S a b S') (P : Union S T U)
    (P' : Union S' T U')
    (G' : Gluing U (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) U')
    (h : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k)) (f : X ⟶ X')
    (g : Y ⟶ Y') {l l' : S'.index → C} {m m' : T.index → C} (η : l ⟶ l') (ξ : m ⟶ m')
    (hl : G'.labels X Y (P'.labels l m) = P.labels (G.labels X Y l) m)
    (hl' : G'.labels X' Y' (P'.labels l' m') = P.labels (G.labels X' Y' l') m') :
    pairMap G' f g (P'.labelsMap η ξ) ≫ eqToHom hl' =
      eqToHom hl ≫ P.labelsMap (pairMap G f g η) ξ :=
  labels_hom_ext (G := G')
    (fun k => by
      have h := h k
      rcases hk : P'.indexEquiv k with i | i
      · rw [hk] at h
        simp [pairMap_keep, unionMap_of_inl P _ _ h, unionMap_of_inl P' _ _ hk]
      · rw [hk] at h
        simp [pairMap_keep, unionMap_of_inr P _ _ h, unionMap_of_inr P' _ _ hk])
    (by simp [pairMap_fst, unionMap_of_inl P _ _ (P.indexEquiv.apply_symm_apply _)])
    (by simp [pairMap_snd, unionMap_of_inl P _ _ (P.indexEquiv.apply_symm_apply _)])

end Laws

section Action

open Classical in
/-- Only the component at the second glued circle depends on the morphism there. -/
theorem pairMap_eq_update (f : X ⟶ X') (g g' : Y ⟶ Y') (η : l ⟶ l') :
    pairMap G f g η = Function.update (pairMap G f g' η) b (pairMap G f g η b) :=
  labels_hom_ext (G := G)
    (fun k => by rw [Function.update_of_ne (keep_ne_snd G k), pairMap_keep, pairMap_keep])
    (by rw [Function.update_of_ne G.ne, pairMap_fst, pairMap_fst]) (by rw [Function.update_self])

variable [Preadditive C] [Linear ℂ C] (F : SurfaceFunctor C)

/-- The space of a surface to be glued is homogeneous in the label of the first glued circle. -/
theorem space_pairMap_smul_fst (z : ℂ) (f : X ⟶ X') (g : Y ⟶ Y') (η : l ⟶ l')
    (x : (F.space S).obj (G.labels X Y l)) :
    (F.space S).map (pairMap G (z • f) g η) x = z • (F.space S).map (pairMap G f g η) x := by
  classical
  have h : pairMap G (z • f) g η =
      Function.update (pairMap G f g η) a (z • pairMap G f g η a) :=
    labels_hom_ext (G := G)
      (fun k => by rw [Function.update_of_ne (keep_ne_fst G k), pairMap_keep, pairMap_keep])
      (by simp [pairMap_fst]) (by rw [Function.update_of_ne G.ne.symm, pairMap_snd, pairMap_snd])
  rw [h, F.space_update_smul, Function.update_eq_self]

/-- The space of a surface to be glued is homogeneous in the label of the second glued circle. -/
theorem space_pairMap_smul_snd (z : ℂ) (f : X ⟶ X') (g : Y ⟶ Y') (η : l ⟶ l')
    (x : (F.space S).obj (G.labels X Y l)) :
    (F.space S).map (pairMap G f (z • g) η) x = z • (F.space S).map (pairMap G f g η) x := by
  classical
  have h : pairMap G f (z • g) η b = z • pairMap G f g η b := by simp [pairMap_snd]
  rw [pairMap_eq_update G f (z • g) g, h, F.space_update_smul, Function.update_eq_self]

/-- The space of a surface to be glued is additive in the label of the second glued circle. -/
theorem space_pairMap_add_snd (f : X ⟶ X') (g g' : Y ⟶ Y') (η : l ⟶ l')
    (x : (F.space S).obj (G.labels X Y l)) :
    (F.space S).map (pairMap G f (g + g') η) x =
      (F.space S).map (pairMap G f g η) x + (F.space S).map (pairMap G f g' η) x := by
  classical
  have h : pairMap G f (g + g') η b = pairMap G f g η b + pairMap G f g' η b := by
    simp [pairMap_snd]
  rw [pairMap_eq_update G f (g + g') g, h, F.space_update_add, Function.update_eq_self,
    ← pairMap_eq_update]

/-- The space with `Y` on the second glued circle is that with an isomorphic object. -/
def sndEquiv (X : C) (d : Y ≅ Y') (l : T.index → C) :
    (F.space S).obj (G.labels X Y l) ≃ₗ[ℂ] (F.space S).obj (G.labels X Y' l) :=
  FGModuleCat.isoToLinearEquiv ((F.space S).mapIso
    { hom := pairMap G (𝟙 X) d.hom (𝟙 l)
      inv := pairMap G (𝟙 X) d.inv (𝟙 l)
      hom_inv_id := by
        rw [pairMap_comp, d.hom_inv_id, Category.comp_id, Category.comp_id, pairMap_id]
      inv_hom_id := by
        rw [pairMap_comp, d.inv_hom_id, Category.comp_id, Category.comp_id, pairMap_id] })

end Action

end TensorCat.BakalovKirillov
