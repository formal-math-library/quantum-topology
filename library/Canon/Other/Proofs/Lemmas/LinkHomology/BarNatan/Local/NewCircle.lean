import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.BigonPiece

/-!
# Surfaces with one new circle

Between a smoothing and one with a further circle: births, tubes on spanned surfaces, and the
difference of the punctured torus and the split, which capping the further circle takes to the
identity.

## Main results

* `Canon.BarNatan.Cobordism.spanned_addTube_self`, `Canon.BarNatan.Cobordism.spanned_addTube`;
* `Canon.BarNatan.UndottedCob.torus_sub_split_capOff`.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

open ComponentData Sum
open scoped Classical

variable {n : ℕ} {S T U : Smoothing n}

/-- A born circle, renamed: the renamed product and a disc on the new circle. -/
theorem cupOn_comp_relabel_components (ψ : (S.addCircles Unit).Circle ≃ T.Circle)
    (hm : T.matching = (S.addCircles Unit).matching) :
    ((cupOn S Unit).comp (relabel ψ hm)).components =
      (idComponents S).map (ComponentData.map
          (atomMap (S := S) (T := T) id (ψ ∘ inl) id)) +
        {⟨{inr (inl (ψ (inr ())))}, 1, 0⟩} := by
  rw [ArcCode.comp_relabel_components, ← withDiscs_id, withDiscs_components, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, ComponentData.map_map]
  congr 1
  funext x
  rcases x with x | x | x <;> rfl

/-- Joining a piece into a family listed by a set takes the members it meets. -/
theorem insertComponent_map_val {A ι : Type*} [DecidableEq A] [DecidableEq ι]
    (p : ComponentData A) (Ks Z : Finset ι) (F : ι → ComponentData A) (hZ : Z ⊆ Ks)
    (h : ∀ K ∈ Ks, Meets p (F K) ↔ K ∈ Z) :
    insertComponent p (Ks.val.map F) = (p + (Z.val.map F).sum) ::ₘ (Ks \ Z).val.map F := by
  have h₁ : Ks.val.filter (fun K => Meets p (F K)) = Z.val := by
    rw [Multiset.filter_congr (q := fun K => K ∈ Z) h, ← Finset.filter_val,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hZ]
  have h₂ : Ks.val.filter (fun K => ¬Meets p (F K)) = (Ks \ Z).val := by
    rw [Multiset.filter_congr (q := fun K => K ∉ Z) (fun K hK => not_congr (h K hK)),
      ← Finset.filter_val, ← Finset.sdiff_eq_filter]
  rw [insertComponent, Multiset.filter_map, Multiset.filter_map]
  show (p + (Multiset.map F (Ks.val.filter fun K => Meets p (F K))).sum) ::ₘ
    Multiset.map F (Ks.val.filter fun K => ¬Meets p (F K)) = _
  rw [h₁, h₂]

/-- A tube below a renaming is one above it. -/
theorem addTube_comp_relabel (f : Cobordism S T) (a b : Atom S T) (ε : T.Circle ≃ U.Circle)
    (hm : U.matching = T.matching) :
    (f.addTube a b).comp (relabel ε hm) =
      (f.comp (relabel ε hm)).addTube (atomMap id ε id a) (atomMap id ε id b) := by
  refine Cobordism.ext ?_
  have hi : Function.Injective (atomMap (S := S) (T := U) id ε id : Atom S T → Atom S U) :=
    Function.injective_id.sumMap (ε.injective.sumMap Function.injective_id)
  show ((f.addTube a b).comp (relabel ε hm)).components =
    insertComponent (bridge _ _) (f.comp (relabel ε hm)).components
  rw [← (f.comp (relabel ε hm)).isSeparated.amalgamate_cons, ArcCode.comp_relabel_components,
    ArcCode.comp_relabel_components, ← map_bridge, ← Multiset.map_cons, amalgamate_map hi,
    f.isSeparated.amalgamate_cons]
  rfl

section Spanned

variable {S T : Smoothing 0} (L : S.Circle → T.Circle → Prop) (h : Atom S T → ℕ)

/-- A tube from a spanned surface to itself is a handle more. -/
theorem spanned_addTube_self (a : Atom S T) :
    (spanned L h).addTube a a = spanned L (Function.update h a (h a + 1)) := by
  refine Cobordism.ext ?_
  set Ks := Finset.univ.image (linkClass L)
  set K₀ := linkClass L a
  have hK₀ : K₀ ∈ Ks := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hmem : ∀ K ∈ Ks, a ∈ K ↔ K = K₀ := by
    intro K hK
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hK
    exact linkClass_eq_iff L |>.symm
  show insertComponent (bridge a a) (Ks.val.map _) = Ks.val.map _
  rw [insertComponent_map_val _ Ks {K₀} _ (Finset.singleton_subset_iff.2 hK₀) (fun K hK => by
    simp [meets_iff, bridge, hmem K hK]), Finset.singleton_val, Multiset.map_singleton,
    Multiset.sum_singleton, Finset.sdiff_singleton_eq_erase]
  conv_rhs => rw [← Finset.insert_erase hK₀, Finset.insert_val_of_notMem
    (Finset.notMem_erase _ _), Multiset.map_cons]
  congr 1
  · have ha : a ∈ K₀ := (mem_linkClass L).2 (.refl a)
    refine ComponentData.ext ?_ ?_ rfl
    · simp [bridge, ha]
    · simp only [add_degree, show (bridge a a).degree = -2 from rfl]
      rw [Finset.sum_update_of_mem ha, ← Finset.sum_erase_add _ _ ha,
          Finset.sdiff_singleton_eq_erase]
      push_cast
      ring
  · refine Multiset.map_congr rfl fun K hK => ?_
    obtain ⟨hne, hK⟩ := Finset.mem_erase.1 hK
    have ha : a ∉ K := fun e => hne ((hmem K hK).1 e)
    simp only [Finset.sum_update_of_notMem ha]

/-- A tube between two classes of a spanned surface is a further link. -/
theorem spanned_addTube {C : S.Circle} {X : T.Circle}
    (hne : linkClass L (inl C) ≠ linkClass L (inr (inl X))) :
    (spanned L h).addTube (inl C) (inr (inl X)) =
      spanned (fun C' X' => L C' X' ∨ (C' = C ∧ X' = X)) h := by
  refine Cobordism.ext ?_
  set L' := fun C' X' => L C' X' ∨ (C' = C ∧ X' = X)
  set Ks := Finset.univ.image (linkClass L)
  set Ka := linkClass L (inl C : Atom S T)
  set Kb := linkClass L (inr (inl X) : Atom S T)
  have hKa : Ka ∈ Ks := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hKb : Kb ∈ Ks := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hself : ∀ a : Atom S T, a ∈ linkClass L a := fun a => (mem_linkClass L).2 (.refl a)
  have hmem : ∀ K ∈ Ks, ∀ a, a ∈ K ↔ K = linkClass L a := by
    intro K hK a
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hK
    exact (linkClass_eq_iff L).symm
  have hmono : ∀ a b, b ∈ linkClass L a → linkClass L' a = linkClass L' b := fun a b hb =>
    label_eq_of_mem_linkClass L (G := linkClass L')
      (fun C' X' e => linkClass_eq_of_link L' (.inl e)) hb
  have hdis : Disjoint Ka Kb := Finset.disjoint_left.2 fun c hc hc' =>
    hne (((hmem Ka hKa c).1 hc).trans ((hmem Kb hKb c).1 hc').symm)
  have hnotmem : Ka ∪ Kb ∉ (Ks.erase Ka).erase Kb := fun e => by
    obtain ⟨hb, e⟩ := Finset.mem_erase.1 e
    obtain ⟨ha, e⟩ := Finset.mem_erase.1 e
    exact ha ((hmem _ e (inl C)).1 (Finset.mem_union_left _ (hself _)))
  rw [spanned_components_of_classes L' h (insert (Ka ∪ Kb) ((Ks.erase Ka).erase Kb))]
  · show insertComponent (bridge (inl C) (inr (inl X))) (Ks.val.map _) = _
    rw [insertComponent_map_val _ Ks {Ka, Kb} _
        (Finset.insert_subset hKa (Finset.singleton_subset_iff.2 hKb))
        (fun K hK => by simp [meets_iff, bridge, hmem K hK, Ka, Kb]),
      show Ks \ {Ka, Kb} = (Ks.erase Ka).erase Kb by ext K; simp; tauto,
      Finset.insert_val_of_notMem hnotmem, Multiset.map_cons,
      Finset.insert_val_of_notMem (by simpa using hne), Finset.singleton_val, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
    congr 1
    refine ComponentData.ext ?_ ?_ rfl
    · simp [bridge, Ka, Kb, hself]
    · simp only [add_degree, show (bridge (inl C : Atom S T) (inr (inl X))).degree = -2 from rfl,
        Finset.sum_union hdis, Finset.card_union_of_disjoint hdis]
      push_cast
      ring
  · intro C' X' e K hK
    rcases Finset.mem_insert.1 hK with rfl | hK
    · rcases e with e | ⟨rfl, rfl⟩
      · simp only [Finset.mem_union, hmem Ka hKa, hmem Kb hKb, linkClass_eq_of_link L e]
      · exact iff_of_true (Finset.mem_union_left _ (hself _))
          (Finset.mem_union_right _ (hself _))
    · obtain ⟨hb, hK⟩ := Finset.mem_erase.1 hK
      obtain ⟨ha, hK⟩ := Finset.mem_erase.1 hK
      rw [hmem K hK, hmem K hK]
      rcases e with e | ⟨rfl, rfl⟩
      · rw [linkClass_eq_of_link L e]
      · exact iff_of_false ha hb
  · intro K hK
    rcases Finset.mem_insert.1 hK with rfl | hK
    · refine ⟨inl C, Finset.mem_union_left _ (hself _), fun b hb => ?_⟩
      rcases Finset.mem_union.1 hb with hb | hb
      · exact hmono _ _ hb
      · exact (linkClass_eq_of_link L' (.inr ⟨rfl, rfl⟩)).trans (hmono _ _ hb)
    · obtain ⟨-, hK⟩ := Finset.mem_erase.1 hK
      obtain ⟨-, hK⟩ := Finset.mem_erase.1 hK
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hK
      exact ⟨c, hself c, fun b hb => hmono c b hb⟩
  · intro a
    by_cases ha : a ∈ Ka ∪ Kb
    · exact ⟨_, Finset.mem_insert_self _ _, ha⟩
    · refine ⟨linkClass L a, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e => ha ?_,
        Finset.mem_erase.2 ⟨fun e => ha ?_, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩⟩),
        hself a⟩
      · exact Finset.mem_union_right _ (e ▸ hself a)
      · exact Finset.mem_union_left _ (e ▸ hself a)

end Spanned

end Canon.BarNatan.Cobordism

namespace Canon.BarNatan.UndottedCob

open CategoryTheory Cobordism Sum

variable {n : ℕ} {k : Type*} [CommRing k] (S : Smoothing n) (x : S.Circle ⊕ Fin n)

/-- The punctured torus on a further circle less the split, followed by the cap, is the identity:
by the four tube relation it is the split less a birth beside a handle. -/
theorem torus_sub_split_capOff :
    (ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨S.addCircles Unit⟩)
          ((cupOn S Unit).addTube (inr (inl (inr ()))) (inr (inl (inr ()))))
          (isUndotted_addTube (isUndotted_cupOn S Unit) _ _) -
        ofCobordism (splitAt S x) (isUndotted_splitAt S x)) ≫
      ofCobordism (Y := (⟨S⟩ : UndottedCob k n)) (capOff S Unit) (isUndotted_capOff S Unit) =
        𝟙 _ := by
  let W := cupOn S Unit
  let top : Atom S (S.addCircles Unit) := inr (inl (inr ()))
  let lo : Atom S (S.addCircles Unit) := Sum.map id inr x
  have h4 := localClass_four_tube (k := k) W top top lo lo
  have hsphere : ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨S.addCircles Unit⟩)
      (W.addTube lo lo) (isUndotted_addTube (isUndotted_cupOn S Unit) _ _) ≫
        ofCobordism (Y := (⟨S⟩ : UndottedCob k n)) (capOff S Unit) (isUndotted_capOff S Unit) =
          0 := by
    refine (ofCobordism_comp _ _ _ _).trans (Subtype.ext (localClass_eq_zero_of_sphere
      ((Cobordism.id S).addTube (Sum.map id inr x) (Sum.map id inr x)) _ ?_))
    rw [addTube_comp (capOff S Unit) (a' := Sum.map id inr x) (b' := Sum.map id inr x)]
    · show insertComponent _ (((cupOn S Unit).comp (capOff S Unit)).components) = _
      rw [cupOn_comp_capOff, insertComponent, Multiset.filter_cons_of_neg,
        Multiset.filter_cons_of_pos, Multiset.cons_swap]
      · rfl
      all_goals simp [ComponentData.meets_iff]
    all_goals
      rcases x with c | i <;> exact joined_lower _ (sameComponent_self _ _)
  have hsplit := splitAt_capOff (k := k) S x
  have hW : ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨S.addCircles Unit⟩)
        (W.addTube top top) (isUndotted_addTube (isUndotted_cupOn S Unit) _ _) +
      ofCobordism (W.addTube lo lo) (isUndotted_addTube (isUndotted_cupOn S Unit) _ _) =
        ofCobordism (splitAt S x) (isUndotted_splitAt S x) +
          ofCobordism (splitAt S x) (isUndotted_splitAt S x) := by
    refine Subtype.ext ?_
    show localClass _ _ + localClass _ _ = localClass _ _ + localClass _ _
    rw [h4, Cobordism.addTube_comm top lo]
  rw [eq_sub_of_add_eq hW]
  simp only [Preadditive.sub_comp, Preadditive.add_comp]
  rw [hsplit, hsphere]
  abel

end Canon.BarNatan.UndottedCob

end
