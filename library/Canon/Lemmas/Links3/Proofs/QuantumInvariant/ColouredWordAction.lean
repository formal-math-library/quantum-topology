import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredWordMap

/-!
# The action of coloured braid words

The proofs on the invariants of unrolled quantum groups let a braid word with strands coloured by
weight modules act on the tensor product of the modules, letter by letter, each letter by the
evaluation of a sliced diagram with one crossing. This is the official action of the braid group on
the products of objects of a braided category, at the braid of the word read from its last letter:
the first letter is the lowest one, and a product of braids acts by its right factor first.
-/

namespace Published3.Links.ColouredWordAction

open CategoryTheory MonoidalCategory Anyon Canon Canon.ADO Canon.BraidWord

universe v u w w'

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} (F : κ → C)

/-- A line of ends stands for the product of the objects of its ends. -/
theorem endsObject_eq_chargeTensor : ∀ s : List (TangleEnd κ),
    endsObject F s = chargeTensor (s.map (endObject F))
  | [] => rfl
  | a :: s => congrArg (endObject F a ⊗ ·) (endsObject_eq_chargeTensor s)

omit [RightRigidCategory C] in
/-- An exchange of the first two factors is natural in equalities of the others. -/
private theorem exchange_eqToHom [BraidedCategory C] (A B : C) {R R' : C} (e : R = R') :
    eqToHom (congrArg (A ⊗ B ⊗ ·) e.symm) ≫
        ((α_ A B R).inv ≫ (β_ A B).hom ▷ R ≫ (α_ B A R).hom) ≫
        eqToHom (congrArg (B ⊗ A ⊗ ·) e) =
      (α_ A B R').inv ≫ (β_ A B).hom ▷ R' ≫ (α_ B A R').hom := by
  subst e
  simp

omit [RightRigidCategory C] in
/-- A further factor in front of a morphism between equal objects. -/
private theorem whiskerLeft_conj (A : C) {P P' Q Q' : C} (p : P = P') (q : Q = Q') (f : P ⟶ Q) :
    eqToHom (congrArg (A ⊗ ·) p.symm) ≫ A ◁ f ≫ eqToHom (congrArg (A ⊗ ·) q) =
      A ◁ (eqToHom p.symm ≫ f ≫ eqToHom q) := by
  subst p
  subst q
  simp

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- A positive crossing in a line of ends is the exchange of the two neighbouring factors. -/
theorem sliceMap_crossing (a b : TangleEnd κ) (k : List (TangleEnd κ)) :
    ∀ l : List (TangleEnd κ), ∃ h : swapAt l.length ((l ++ a :: b :: k).map (endObject F)) =
        (l ++ b :: a :: k).map (endObject F),
      eqToHom (endsObject_eq_chargeTensor F (l ++ a :: b :: k)).symm ≫
        sliceMap F G (⟨l, .crossing a b true, k⟩ : SlicedTangle.Slice κ Coupon)
          (s := l ++ a :: b :: k) (t := l ++ b :: a :: k) rfl rfl ≫
        eqToHom (endsObject_eq_chargeTensor F (l ++ b :: a :: k)) =
      (crossAt l.length ((l ++ a :: b :: k).map (endObject F))).hom ≫
        eqToHom (congrArg chargeTensor h)
  | [] => by
    refine ⟨rfl, ?_⟩
    have h : sliceMap F G (⟨[], .crossing a b true, k⟩ : SlicedTangle.Slice κ Coupon)
        (s := a :: b :: k) (t := b :: a :: k) rfl rfl =
        (α_ (endObject F a) (endObject F b) (endsObject F k)).inv ≫
          (β_ (endObject F a) (endObject F b)).hom ▷ endsObject F k ≫
            (α_ (endObject F b) (endObject F a) (endsObject F k)).hom := by
      refine Eq.trans ?_ (padEnds_crossing F G a b true k)
      exact (Category.id_comp _).trans (Category.comp_id _)
    exact (congrArg (fun f => eqToHom _ ≫ f ≫ eqToHom _) h).trans
      ((exchange_eqToHom _ _ (endsObject_eq_chargeTensor F k)).trans (Category.comp_id _).symm)
  | e :: l => by
    obtain ⟨h, ih⟩ := sliceMap_crossing a b k l
    refine ⟨congrArg (endObject F e :: ·) h, ?_⟩
    refine (congrArg (fun f => eqToHom _ ≫ f ≫ eqToHom _)
      (sliceMap_cons F G e l (.crossing a b true) k rfl rfl)).trans ?_
    refine (whiskerLeft_conj _ (endsObject_eq_chargeTensor F (l ++ a :: b :: k))
      (endsObject_eq_chargeTensor F (l ++ b :: a :: k)) _).trans
        ((congrArg (endObject F e ◁ ·) ih).trans ?_)
    refine (MonoidalCategory.whiskerLeft_comp _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact whiskerLeft_eqToHom _ _

/-- A positive crossing acts as a generator. -/
private theorem acts_crossing (a b : TangleEnd κ) (k l : List (TangleEnd κ)) {N : ℕ}
    (p : Fin (N - 1)) (hl : l.length = p) {L M : {l : List C // l.length = N}}
    (hL : L.1 = (l ++ a :: b :: k).map (endObject F))
    (hM : (l ++ b :: a :: k).map (endObject F) = M.1) :
    Acts (Braid.BraidGroup.σ p) L M
      (eqToHom ((congrArg chargeTensor hL).trans (endsObject_eq_chargeTensor F _).symm) ≫
        sliceMap F G (⟨l, .crossing a b true, k⟩ : SlicedTangle.Slice κ Coupon)
          (s := l ++ a :: b :: k) (t := l ++ b :: a :: k) rfl rfl ≫
        eqToHom ((endsObject_eq_chargeTensor F _).trans (congrArg chargeTensor hM))) := by
  obtain ⟨L, hLN⟩ := L
  obtain ⟨M, hMN⟩ := M
  obtain ⟨p, hp⟩ := p
  dsimp only at hL hM hl
  subst hL hM hl
  obtain ⟨h, e⟩ := sliceMap_crossing F G a b k l
  refine (congrArg (Acts _ _ _) e).mpr ?_
  exact (acts_σ ⟨l.length, hp⟩ ⟨_, hLN⟩).congr h

omit [BraidedCategory C] [RibbonCategory C] in
/-- The objects of upward ends. -/
private theorem map_upEnds {m : ℕ} (c : Fin m → κ) :
    (upEnds c).map (endObject F) = List.ofFn (F ∘ c) := by
  rw [upEnds_eq_ofFn, List.map_ofFn]
  rfl

omit [BraidedCategory C] [RibbonCategory C] in
/-- A line of upward ends stands for the product of the objects that colour them. -/
theorem endsObject_upEnds {m : ℕ} (c : Fin m → κ) :
    endsObject F (upEnds c) = chargeObj (F ∘ c) :=
  (endsObject_eq_chargeTensor F _).trans (congrArg chargeTensor (map_upEnds F c))

/-- A positive crossing of upward strands acts as a generator. -/
private theorem acts_positive {n : ℕ} (c d : Fin (n + 1) → κ) (p : Fin n) (a b : TangleEnd κ)
    (l k : List (TangleEnd κ)) (hl : l.length = p) (hs : l ++ a :: b :: k = upEnds c)
    (ht : l ++ b :: a :: k = upEnds d) :
    Acts (Braid.BraidGroup.σ (n := n + 1) p) ⟨List.ofFn (F ∘ c), List.length_ofFn⟩
      ⟨List.ofFn (F ∘ d), List.length_ofFn⟩
      (eqToHom (endsObject_upEnds F c).symm ≫
        sliceMap F G (⟨l, .crossing a b true, k⟩ : SlicedTangle.Slice κ Coupon) hs ht ≫
          eqToHom (endsObject_upEnds F d)) := by
  have key := acts_crossing F G a b k l (N := n + 1) p hl
    (L := ⟨List.ofFn (F ∘ c), List.length_ofFn⟩) (M := ⟨List.ofFn (F ∘ d), List.length_ofFn⟩)
    (by rw [hs, map_upEnds]) (by rw [ht, map_upEnds])
  simpa [sliceMap] using key

/-- Morphisms read between equal objects compose as before. -/
private theorem conj_comp_conj {C : Type u} [Category.{v} C] {P P' Q Q' R R' : C} (p : P = P')
    (q : Q = Q') (r : R = R') (f : P ⟶ Q) (g : Q ⟶ R) :
    (eqToHom p.symm ≫ f ≫ eqToHom q) ≫ eqToHom q.symm ≫ g ≫ eqToHom r =
      eqToHom p.symm ≫ (f ≫ g) ≫ eqToHom r := by
  subst p
  subst q
  subst r
  simp

/-- Morphisms that are inverse to each other stay so between equal objects. -/
private theorem conj_comp_conj_eq_id {C : Type u} [Category.{v} C] {P P' Q Q' : C} (p : P = P')
    (q : Q = Q') {f : P ⟶ Q} {g : Q ⟶ P} (h : f ≫ g = 𝟙 P) :
    (eqToHom p.symm ≫ f ≫ eqToHom q) ≫ eqToHom q.symm ≫ g ≫ eqToHom p = 𝟙 P' := by
  rw [conj_comp_conj p q p, h]
  simp

/-- A letter acts as its braid. -/
theorem acts_letter {n : ℕ} (c : Fin (n + 1) → κ) (l : Fin n × Bool) :
    Acts (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk [l])) ⟨List.ofFn (F ∘ c), List.length_ofFn⟩
      ⟨List.ofFn (F ∘ coloursAbove c l.1), List.length_ofFn⟩
      (eqToHom (endsObject_upEnds F c).symm ≫
        sliceMap F G (letterSlice (Coupon := Coupon) c l) (src_letterSlice c l)
          (tgt_letterSlice c l) ≫ eqToHom (endsObject_upEnds F _)) := by
  have hlen : ∀ (c : Fin (n + 1) → κ) (p : Fin n), ((upEnds c).take p).length = p := fun c p => by
    rw [upEnds_eq_ofFn, List.length_take, List.length_ofFn]
    omega
  obtain ⟨p, _ | _⟩ := l
  · set d := coloursAbove c p with hd
    have hc : coloursAbove d p = c := coloursAbove_coloursAbove c p
    have key := acts_positive F G (Coupon := Coupon) d c p (d p.castSucc, true) (d p.succ, true)
      ((upEnds d).take p) ((upEnds d).drop (p + 2)) (hlen d p)
      (src_letterSlice (Coupon := Coupon) d (p, true))
      ((tgt_letterSlice (Coupon := Coupon) d (p, true)).trans (congrArg upEnds hc))
    have e := letterSlice_false (Coupon := Coupon) c d p hd.symm
    have hs := e ▸ src_letterSlice (Coupon := Coupon) c (p, false)
    have ht := e ▸ tgt_letterSlice (Coupon := Coupon) c (p, false)
    have h := key.inv (e := ⟨_, eqToHom (endsObject_upEnds F c).symm ≫ sliceMap F G _ hs ht ≫
        eqToHom (endsObject_upEnds F d),
      conj_comp_conj_eq_id (endsObject_upEnds F d) (endsObject_upEnds F c)
        (sliceMap_cancel F G _ _ _ _ _ _ hs ht),
      conj_comp_conj_eq_id (endsObject_upEnds F c) (endsObject_upEnds F d)
        (SlicedTangle.sliceMap_cancel' F G _ _ _ _ hs ht _ _)⟩)
    rw [sliceMap_of_eq F G e]
    exact h
  · exact acts_positive F G c _ p _ _ _ _ (hlen c p) _ _

end Ribbon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {κ : Type} (V : κ → UnrolledWeightModule r) {n : ℕ}

/-- A word acts as the braid of the word read from its last letter. -/
private theorem exists_acts_word : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    ∃ f : endsObject id (upEnds (V ∘ c)) ⟶ endsObject id (upEnds (V ∘ topColours c w)),
      linearMap f = wordMap V w c ∧
        Acts (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w.reverse))
          ⟨List.ofFn (V ∘ c), List.length_ofFn⟩ ⟨List.ofFn (V ∘ topColours c w), List.length_ofFn⟩
          (eqToHom (endsObject_upEnds id (V ∘ c)).symm ≫ f ≫
            eqToHom (endsObject_upEnds id (V ∘ topColours c w)))
  | [], c => by
    refine ⟨𝟙 _, rfl, ?_⟩
    have h := Acts.one (⟨List.ofFn (V ∘ c), List.length_ofFn⟩ : {l : List _ // l.length = n + 1})
    refine (congrArg (Acts _ _ _) ?_).mp h
    exact (((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).trans
      (eqToHom_refl _ rfl)).symm
  | l :: w, c => by
    obtain ⟨f, hf, ih⟩ := exists_acts_word w (coloursAbove c l.1)
    refine ⟨sliceMap id couponMap _ (src_letterSlice _ l) (tgt_letterSlice _ l) ≫ f, ?_, ?_⟩
    · exact congrArg (· ∘ₗ letterMap V c l) hf
    · have h := (acts_letter id couponMap (V ∘ c) l).mul ih
      rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul]
      exact (congrArg (Acts _ _ _)
        (conj_comp_conj (endsObject_upEnds id (V ∘ c)) _ _ _ _)).mp h

/-- **The action of a coloured braid word.** The linear map of a word is the official action of the
braid of the word read from its last letter, on the product of the modules that colour its bottom
ends. -/
theorem wordMap_eq_braidMor (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ) :
    ∃ h, wordMap V w c = linearMap (eqToHom (endsObject_upEnds id (V ∘ c)) ≫
      braidMor (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w.reverse)) (V ∘ c)
        (V ∘ topColours c w) h ≫ eqToHom (endsObject_upEnds id (V ∘ topColours c w)).symm) := by
  obtain ⟨f, hf, hw⟩ := exists_acts_word V w c
  obtain ⟨h, e⟩ := hw.braidMor
  refine ⟨h, hf.symm.trans (congrArg linearMap ?_)⟩
  rw [e]
  simp

/-- **The action of a letter.** The linear map of a letter is the official action of the generator
or of its inverse. -/
theorem letterMap_eq_braidMor (l : Fin n × Bool) (c : Fin (n + 1) → κ) :
    ∃ h, letterMap V c l = linearMap (eqToHom (endsObject_upEnds id (V ∘ c)) ≫
      braidMor (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk [l])) (V ∘ c) (V ∘ coloursAbove c l.1) h ≫
        eqToHom (endsObject_upEnds id (V ∘ coloursAbove c l.1)).symm) :=
  wordMap_eq_braidMor V [l] c

end Published3.Links.ColouredWordAction
