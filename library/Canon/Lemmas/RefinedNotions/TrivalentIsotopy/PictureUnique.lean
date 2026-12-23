/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Sphere

/-!
# The value of a planar picture with closed components

In a category whose closed values pass through every object a planar picture has one value, also
when it is not connected: its closed components are taken out as factors.

## Main definitions and results

* `IsCentral`: closed values pass through every letter; they do in a braided category.
* `isPicture_strand`, `isPicture_node`: pictures built from their first leg.
* `splits`: closed components of a picture are taken out.
* `picture_unique`: a picture has one value.
-/

namespace RefinedNotions.TrivalentIsotopy

open CategoryTheory MonoidalCategory Autonomous BordismPresentation.StringNets
open BordismPresentation.StringNets.LetterPairing

universe w v u z t

variable {ι : Type w} {κ : Type z} {ν : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {o : ι → C} {flip : ι → ι} {P : LetterPairing o flip}

/-- Closed values pass through every letter. -/
def IsCentral (o : ι → C) : Prop :=
  ∀ (x : listObj o [] ⟶ listObj o []) (a : ι),
    inWord (L := [a]) (L' := [a]) [a] [] rfl rfl x = inWord [] [a] rfl rfl x

/-- In a braided category closed values pass through every letter. -/
theorem isCentral [BraidedCategory C] (o : ι → C) : IsCentral o := by
  intro x a
  have h1 : inWord (o := o) (L := [a]) (L' := [a]) [a] [] rfl rfl x = onRight [a] x := by
    simp [inWord, onLeft_nil]
  have h2 : inWord (o := o) (L := [a]) (L' := [a]) [] [a] rfl rfl x = onLeft x [a] := by
    simp [inWord, onRight_nil]
  have h3 : (appIso o [a] []).hom = (ρ_ (listObj o [a])).inv := by
    rw [appIso_nil_right]
    exact Category.id_comp _
  have h4 : (appIso o [a] []).inv = (ρ_ (listObj o [a])).hom := by
    rw [← appIso_nil_right_inv]
    exact (Category.comp_id _).symm
  have h5 : (ρ_ (listObj o [a])).inv ≫ (β_ (listObj o [a]) (𝟙_ C)).hom =
      (λ_ (listObj o [a])).inv := by
    rw [Iso.inv_comp_eq, ← braiding_leftUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h6 := BraidedCategory.braiding_naturality_right (listObj o [a]) x
  have h7 : listObj o [a] ◁ x ≫ (ρ_ (listObj o [a])).hom =
      (β_ (listObj o [a]) (𝟙_ C)).hom ≫ x ▷ listObj o [a] ≫ (λ_ (listObj o [a])).hom := by
    rw [← braiding_leftUnitor]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h6).trans (Category.assoc _ _ _))
  rw [h1, h2]
  refine (congrArg₂ (fun p q => p ≫ listObj o [a] ◁ x ≫ q) h3 h4).trans ?_
  refine (congrArg (_ ≫ ·) h7).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h5)

/-- A closed value passes through a word. -/
theorem IsCentral.inWord_eq (hC : IsCentral o) (x : listObj o [] ⟶ listObj o []) :
    ∀ (U : List ι) {W L : List ι} (h : L = U ++ ([] ++ W)) (h' : L = [] ++ ([] ++ L)),
      inWord U W h h x = inWord [] L h' h' x
  | [], W, L, h, h' => by
    obtain rfl : L = W := h
    rfl
  | a :: U, W, L, h, h' => by
    subst h
    have h1 := hC.inWord_eq x U (W := W) (L := U ++ ([] ++ W)) rfl rfl
    have h2 := inWord_nest (o := o) [a] [] (L := (a :: U) ++ ([] ++ W))
      (L' := (a :: U) ++ ([] ++ W)) U W (by simp) (by simp) rfl rfl x
    have h3 := inWord_nest (o := o) [a] [] (L := (a :: U) ++ ([] ++ W))
      (L' := (a :: U) ++ ([] ++ W)) [] (U ++ ([] ++ W)) (by simp) (by simp) rfl rfl x
    have h4 := inWord_nest (o := o) [] (U ++ ([] ++ W)) (L := (a :: U) ++ ([] ++ W))
      (L' := (a :: U) ++ ([] ++ W)) [a] [] (by simp) (by simp) rfl rfl x
    have h5 := inWord_nest (o := o) [] (U ++ ([] ++ W)) (L := (a :: U) ++ ([] ++ W))
      (L' := (a :: U) ++ ([] ++ W)) [] [a] (by simp) (by simp) rfl rfl x
    rw [h1, h3] at h2
    rw [hC, h5] at h4
    have e1 : inWord (a :: U) W (L := (a :: U) ++ ([] ++ W)) (L' := (a :: U) ++ ([] ++ W)) rfl rfl
        x = inWord [a] (U ++ ([] ++ W)) rfl rfl x := by
      refine eq_of_heq (((inWord_heq _ _ rfl rfl ?_ ?_ _ _ _ _ _).trans (heq_of_eq h2.symm)).trans
        (inWord_heq _ _ rfl rfl ?_ ?_ _ _ _ _ _)) <;> simp
    rw [e1]
    refine eq_of_heq (((inWord_heq _ _ rfl rfl ?_ ?_ _ _ _ _ _).trans (heq_of_eq h4.symm)).trans
        (inWord_heq _ _ rfl rfl ?_ ?_ _ _ _ _ _)) <;> simp

/-- A closed value put between the legs of a value. -/
theorem IsCentral.comp_inWord (hC : IsCentral o) (x : listObj o [] ⟶ listObj o [])
    (U : List ι) {W L : List ι} (h : L = U ++ ([] ++ W)) (c : listObj o [] ⟶ listObj o L) :
    c ≫ inWord U W h h x = x ≫ c := by
  rw [hC.inWord_eq x U h rfl, ← hC.inWord_eq x L (W := []) (by simp) rfl]
  refine (inWord_exchange_values (B := []) (L := L) (by simp) (by simp) rfl (by simp) c x).trans ?_
  rw [inWord_whole]
  simp

variable {N : ν → List (ι × κ)} {f : ∀ v, listObj o [] ⟶ listObj o ((N v).map Prod.fst)}
  {s t : Multiset ν} {L : List ι}

/-- A strand over a picture, beside another picture. -/
theorem isPicture_strand (hP : P.IsCyclic) {B D : List (ι × κ)} {a : ι} {k : κ}
    {c : listObj o [] ⟶ listObj o (B.map Prod.fst)} {d : listObj o [] ⟶ listObj o (D.map Prod.fst)}
    (h : L = [flip a] ++ (B.map Prod.fst ++ (a :: D.map Prod.fst)))
    (hF : P.IsPicture N f s B (B.map Prod.fst) c) (hG : P.IsPicture N f t D (D.map Prod.fst) d)
    (hB : k ∉ pictureKeys N s B) (hD : k ∉ pictureKeys N t D)
    (hdis : Disjoint (pictureKeys N s B) (pictureKeys N t D)) :
    P.IsPicture N f (s + t) ((flip a, k) :: (B ++ (a, k) :: D)) L (P.overArc a h c d) := by
  have h1 := hG.insertAt (A := []) (B := D) (L' := [flip a] ++ ([] ++ (a :: D.map Prod.fst))) hP
    (.arc (P := P) (N := N) (f := f) a k) (Multiset.disjoint_right.2 (by
      simpa [pictureKeys] using hD)) rfl rfl
  have h2 := (h1.congr (t := t) (l' := [(flip a, k)] ++ ((a, k) :: D)) (by simp) (by simp) rfl
    rfl).insertAt (L' := L) hP hF (by
      refine Multiset.disjoint_left.2 fun {j} hj hj' => ?_
      have h3 : j ∈ pictureKeys N t D ∨ j = k := by
        rw [mem_pictureKeys] at hj ⊢
        simpa [or_assoc, or_comm] using hj
      rcases h3 with h3 | rfl
      · exact Multiset.disjoint_left.1 hdis hj' h3
      · exact hB hj') rfl (by simpa using h)
  refine h2.congr (add_comm _ _) (by simp) rfl ?_
  simp [overArc]

/-- A value joined to the last legs of another one and turned. -/
theorem turn_comp_bend (hP : P.IsCyclic) {X B V L₀ L₁ L₂ L G G' : List ι}
    (h₀ : L₀ = revFlip flip X ++ B) (h₁ : L₁ = B ++ revFlip flip X)
    (k : L₁ = B ++ (revFlip flip X ++ [])) (k' : L₂ = B ++ (V ++ []))
    (m : G = revFlip flip (revFlip flip X) ++ V) (h₂ : L₂ = B ++ V) (h₃ : L = V ++ B)
    (g₁ : G = X ++ V) (g₂ : G' = V ++ X) (l : G' = V ++ (X ++ [])) (l' : L = V ++ (B ++ []))
    (c : listObj o [] ⟶ listObj o L₀) (g : listObj o [] ⟶ listObj o G) :
    P.turn B V h₂ h₃ (P.turn (revFlip flip X) B h₀ h₁ c ≫
        inWord B [] k k' (P.bend (revFlip flip X) m g)) =
      P.turn X V g₁ g₂ g ≫ inWord V [] l l' (P.bend X h₀ c) := by
  subst h₁ h₂ h₃ m
  have key := glue_comm (P := P) B (revFlip flip X) V (A := L₀) (A' := G') (M := V ++ B)
    (P.turn (revFlip flip X) B h₀ rfl c) g (by rw [P.revFlip_revFlip', h₀]) (by rw [h₀]) k k'
    (by simp [l, P.revFlip_revFlip']) (by rw [g₂, P.revFlip_revFlip']) l' rfl
  rw [key, hP]
  have e := P.revFlip_revFlip' X
  rw [P.turn_congr e rfl _ _ g₁ g₂, P.bend_congr e _ h₀, inWord_of_comp, inWord_castIso]
  rw [castIso_comp_inWord]

/-- A node joined to a picture with all its ends but one, which becomes the first leg. -/
theorem isPicture_node (hP : P.IsCyclic) {v : ν} {Y Z B : List (ι × κ)} {x : ι × κ} {L₀ : List ι}
    {c : listObj o [] ⟶ listObj o L₀} (e : N v = Y ++ x :: Z)
    (h₀ : L₀ = revFlip flip ((Z ++ Y).map Prod.fst) ++ B.map Prod.fst)
    (h : ((x :: Z) ++ Y).map Prod.fst = [x.1] ++ ((Z ++ Y).map Prod.fst ++ []))
    (h' : L = [x.1] ++ (B.map Prod.fst ++ []))
    (hF : P.IsPicture N f s (revKeyed flip (Z ++ Y) ++ B) L₀ c)
    (hx : x.2 ∉ pictureKeys N s (revKeyed flip (Z ++ Y) ++ B)) :
    P.IsPicture N f (v ::ₘ s) (x :: B) L
      (P.turnNode N f e ≫ inWord [x.1] [] h h' (P.bend ((Z ++ Y).map Prod.fst) h₀ c)) := by
  have ev : N v = (Y ++ [x]) ++ Z := by simp [e]
  have h1 := (hF.turn (U := revKeyed flip (Z ++ Y)) (V := B)
    (L' := (B ++ revKeyed flip (Z ++ Y)).map Prod.fst) (by simp [h₀]) (by simp)).joinEnds hP
      (L' := (B ++ [x]).map Prod.fst) ev (X := Z ++ Y) (x := x) (by simp)
      (by rwa [pictureKeys_perm N s List.perm_append_comm]) (by simp) (by simp)
      (by simp [P.revFlip_revFlip'])
  have h2 := h1.turn (U := B) (V := [x]) (L' := L) (by simp) (by simpa using h')
  refine h2.congr rfl (by simp) rfl ?_
  rw [castIso_refl, Iso.refl_hom, Category.comp_id]
  have h3 := P.turn_append (U := Y.map Prod.fst) (V := [x.1]) (W := Z.map Prod.fst)
    (L := (N v).map Prod.fst) (L' := ((x :: Z) ++ Y).map Prod.fst)
    (L'' := (Z ++ (Y ++ [x])).map Prod.fst) (by simp [e]) (by simp) (by simp) (by simp)
    (by simp [e]) (by simp) (f v)
  have h4 : P.turn ((Z ++ Y).map Prod.fst) [x.1] (by simp) (by simp) (P.turnNode N f ev) =
      P.turnNode N f e := by
    rw [← hP [x.1] (Z.map Prod.fst ++ Y.map Prod.fst) (L' := (Z ++ (Y ++ [x])).map Prod.fst)
      (by simp) (by simp) (P.turnNode N f e)]
    rw [P.turn_congr (List.map_append) rfl _ _ (by simp) (by simp)]
    congr 1
    rw [turnNode, turnNode]
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact h3.symm
  rw [P.turn_congr (map_fst_revKeyed _ _) rfl _ _ h₀ (by simp), ← h4]
  exact turn_comp_bend hP h₀ _ _ _ _ _ _ _ _ _ _ c _

/-- Two decompositions of a multiset have a common refinement. -/
theorem exists_refinement {s₁ s₂ u r : Multiset ν} (h : s₁ + s₂ = u + r) :
    ∃ u₁ u₂ r₁ r₂ : Multiset ν, s₁ = u₁ + r₁ ∧ s₂ = u₂ + r₂ ∧ u = u₁ + u₂ ∧ r = r₁ + r₂ := by
  classical
  have hc := fun a => congrArg (Multiset.count a) h
  simp only [Multiset.count_add] at hc
  refine ⟨s₁ ∩ u, u - s₁, s₁ - u, r - (s₁ - u), ?_, ?_, ?_, ?_⟩ <;> ext a <;>
    simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub] <;> have := hc a <;>
      omega

/-- The keys of a part of a picture. -/
theorem mem_keys {s' : Multiset ν} {l l' : List (ι × κ)} {k : κ} (hk : k ∈ pictureKeys N s' l')
    (hs : s' ≤ s) (hl : l' ⊆ l) : k ∈ pictureKeys N s l := by
  rw [mem_pictureKeys] at hk ⊢
  exact hk.imp (fun ⟨v, hv, hk⟩ => ⟨v, Multiset.mem_of_le hs hv, hk⟩)
    fun hk => List.map_subset _ hl hk

/-- Parts of pictures with different keys have different keys. -/
theorem disjoint_keys {s' t' : Multiset ν} {l l' m m' : List (ι × κ)}
    (h : Disjoint (pictureKeys N s l) (pictureKeys N t m)) (hs : s' ≤ s) (ht : t' ≤ t)
    (hl : l' ⊆ l) (hm : m' ⊆ m) : Disjoint (pictureKeys N s' l') (pictureKeys N t' m') :=
  Multiset.disjoint_left.2 fun hk hk' =>
    Multiset.disjoint_left.1 h (mem_keys hk hs hl) (mem_keys hk' ht hm)

/-- Closed values commute. -/
theorem comp_comm (x y : listObj o [] ⟶ listObj o []) : x ≫ y = y ≫ x := by
  have h := inWord_exchange_values (L := []) rfl rfl rfl rfl x y
  rwa [inWord_whole, inWord_whole, castIso_refl, Iso.refl_hom, Category.id_comp, Category.id_comp,
    Category.comp_id, Category.comp_id] at h

/-- Closed values under and behind a strand. -/
theorem overArc_comp (hC : IsCentral o) {a : ι} {B D : List ι}
    (h : L = [flip a] ++ (B ++ (a :: D))) (x y : listObj o [] ⟶ listObj o [])
    (c : listObj o [] ⟶ listObj o B) (d : listObj o [] ⟶ listObj o D) :
    P.overArc a h (x ≫ c) (y ≫ d) = (x ≫ y) ≫ P.overArc a h c d := by
  have key := hC.comp_inWord x [flip a] (W := a :: D) rfl (d ≫ inWord [] D rfl rfl (P.unit a))
  simp only [overArc, inWord_of_comp, Category.assoc] at key ⊢
  rw [reassoc_of% key, ← Category.assoc, comp_comm y x, Category.assoc]

/-- A closed value beside a value that is bent and joined to another one. -/
theorem comp_bend (hC : IsCentral o) {X V K G M : List ι} {a : ι} (h : K = revFlip flip X ++ V)
    (k : G = [a] ++ (X ++ [])) (k' : M = [a] ++ (V ++ [])) (x : listObj o [] ⟶ listObj o [])
    (g : listObj o [] ⟶ listObj o G) (c : listObj o [] ⟶ listObj o K) :
    g ≫ inWord [a] [] k k' (P.bend X h (x ≫ c)) = x ≫ g ≫ inWord [a] [] k k' (P.bend X h c) := by
  have key := hC.comp_inWord x G (W := []) (by simp) g
  simp only [bend, inWord_of_comp, inWord_nest, Category.assoc]
  rw [← reassoc_of% key]
  refine congrArg (g ≫ ·) (eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ HEq.rfl))) <;> simp [k]

/-- Two closed pictures beside each other. -/
theorem isPicture_comp {x y : listObj o [] ⟶ listObj o []} (hF : P.IsPicture N f s [] [] x)
    (hG : P.IsPicture N f t [] [] y) (h : Disjoint (pictureKeys N s []) (pictureKeys N t [])) :
    P.IsPicture N f (s + t) [] [] (x ≫ y) := by
  refine (hF.append (K := []) rfl rfl hG h).congr rfl rfl rfl ?_
  rw [inWord_whole]
  simp

variable (P N f) in
/-- All pictures with at most `n` nodes can be split. -/
def Splits (n : ℕ) : Prop :=
  ∀ {u r : Multiset ν} {l : List (ι × κ)} {L : List ι} {c : listObj o [] ⟶ listObj o L},
    (u + r).card ≤ n → P.IsPicture N f (u + r) l L c →
    Disjoint (pictureKeys N u []) (pictureKeys N r l) →
    ∃ (x : listObj o [] ⟶ listObj o []) (d : listObj o [] ⟶ listObj o L),
      P.IsPicture N f u [] [] x ∧ P.IsPicture N f r l L d ∧ c = x ≫ d

/-- A closed picture is split when those with fewer nodes are. -/
theorem exists_split_closed {n : ℕ} (H : Splits P N f n) {l : List (ι × κ)}
    {c : listObj o [] ⟶ listObj o L} (hF : P.IsPicture N f s l L c) (hl : l = [])
    (hn : s.card ≤ n + 1) (e : L = []) : ∀ (u r : Multiset ν), s = u + r →
    Disjoint (pictureKeys N u []) (pictureKeys N r []) →
    ∃ x y : listObj o [] ⟶ listObj o [], P.IsPicture N f u [] [] x ∧ P.IsPicture N f r [] [] y ∧
      c ≫ (castIso o e).hom = x ≫ y := by
  induction hF with
  | nil =>
    intro u r h _
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ r = 0 := by
      simpa [← Multiset.card_eq_zero, eq_comm] using congrArg Multiset.card h
    exact ⟨𝟙 _, 𝟙 _, .nil, .nil, by simp⟩
  | arc => simp at hl
  | @append s t l m L M K c d h h' hF hG hdis ih₁ ih₂ =>
    intro u r hs hd
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hl
    obtain rfl := hF.letters_eq
    obtain rfl := hG.letters_eq
    subst e
    rw [Multiset.card_add] at hn
    obtain ⟨u₁, u₂, r₁, r₂, rfl, rfl, rfl, rfl⟩ := exists_refinement hs
    obtain ⟨x₁, y₁, hx₁, hy₁, e₁⟩ := ih₁ rfl (by omega) rfl u₁ r₁ rfl (disjoint_keys hd
      (Multiset.le_add_right _ _) (Multiset.le_add_right _ _) (by simp) (by simp))
    obtain ⟨x₂, y₂, hx₂, hy₂, e₂⟩ := ih₂ rfl (by omega) rfl u₂ r₂ rfl (disjoint_keys hd
      (Multiset.le_add_left _ _) (Multiset.le_add_left _ _) (by simp) (by simp))
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id] at e₁ e₂
    refine ⟨x₁ ≫ x₂, y₁ ≫ y₂, isPicture_comp hx₁ hx₂ (disjoint_keys hdis
      (Multiset.le_add_right _ _) (Multiset.le_add_right _ _) (by simp) (by simp)),
      isPicture_comp hy₁ hy₂ (disjoint_keys hdis (Multiset.le_add_left _ _)
        (Multiset.le_add_left _ _) (by simp) (by simp)), ?_⟩
    have h3 : ∀ z w : listObj o [] ⟶ listObj o [], z ≫ inWord [] [] h h' w = z ≫ w := fun z w => by
      rw [inWord_whole]
      simp
    subst e₁ e₂
    rw [castIso_refl, Iso.refl_hom, Category.comp_id]
    refine (h3 _ _).trans ?_
    rw [Category.assoc, Category.assoc, ← Category.assoc y₁, comp_comm y₁ x₂, Category.assoc]
  | @turn s U V L L' c h h' _ ih =>
    intro u r hs hd
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hl
    obtain rfl : L = [] := by simpa using h
    obtain ⟨x, y, hx, hy, e'⟩ := ih rfl hn rfl u r hs hd
    exact ⟨x, y, hx, hy, by simpa [turn_nil] using e'⟩
  | @join s v U V M L L' c e₀ h h' hF _ =>
    intro u r hs hd
    subst hl e
    rw [Multiset.card_cons, add_le_add_iff_right] at hn
    -- the node that is joined last belongs to the second part
    have key : ∀ u r : Multiset ν, s = u + r →
        Disjoint (pictureKeys N u []) (pictureKeys N (v ::ₘ r) []) →
        ∃ x y : listObj o [] ⟶ listObj o [], P.IsPicture N f u [] [] x ∧
          P.IsPicture N f (v ::ₘ r) [] [] y ∧
          (c ≫ inWord [] [] h h' (P.close ((V ++ U).map Prod.fst) rfl (P.turnNode N f e₀))) =
            x ≫ y := by
      rintro u r rfl hd
      rw [pictureKeys_join e₀] at hd
      obtain ⟨x, d, hx, hd, rfl⟩ := H hn hF hd
      exact ⟨x, _, hx, hd.join e₀ h h', Category.assoc _ _ _⟩
    rw [castIso_refl, Iso.refl_hom, Category.comp_id]
    have hv : v ∈ u + r := hs ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.1 hv with hv | hv
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hv
      obtain ⟨x, y, hx, hy, e⟩ := key r u (by simpa [add_comm] using hs) hd.symm
      exact ⟨y, x, hy, hx, e.trans (comp_comm _ _)⟩
    · obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hv
      exact key u r (by simpa using hs) hd

/-- The value of a picture with legs is split when those of smaller pictures are. -/
theorem exists_split_open (hP : P.IsCyclic) (hC : IsCentral o) {n : ℕ} (H : Splits P N f n) :
    ∀ (m : ℕ) {u r : Multiset ν} {l : List (ι × κ)} {L : List ι} {c : listObj o [] ⟶ listObj o L},
      l.length ≤ m → (u + r).card ≤ n + 1 → P.IsPicture N f (u + r) l L c →
      Disjoint (pictureKeys N u []) (pictureKeys N r l) →
      ∃ (x : listObj o [] ⟶ listObj o []) (d : listObj o [] ⟶ listObj o L),
        P.IsPicture N f u [] [] x ∧ P.IsPicture N f r l L d ∧ c = x ≫ d := by
  classical
  intro m
  induction m with
  | zero =>
    intro u r l L c hl hn hF hd
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain rfl := hF.letters_eq
    obtain ⟨x, y, hx, hy, e⟩ := exists_split_closed H hF rfl hn rfl u r rfl hd
    exact ⟨x, y, hx, hy, by simpa using e⟩
  | succ m ih =>
    intro u r l L c hl hn hF hd
    by_cases h0 : l = []
    · exact ih (by simp [h0]) hn hF hd
    have hR := hF.isRead hP h0
    have hk := hF.count_keys
    generalize hs : u + r = s at hF hR hn hk
    cases hR with
    | @strand s₁ s₂ B D a k L c₁ c₂ hL h₁ h₂ =>
      obtain ⟨u₁, u₂, r₁, r₂, rfl, rfl, rfl, rfl⟩ := exists_refinement hs.symm
      have hdis := hF.disjoint_of_strand h₁ h₂
      simp only [List.length_cons, List.length_append] at hl
      rw [Multiset.card_add] at hn
      obtain ⟨x₁, d₁, hx₁, hd₁, rfl⟩ := ih (by omega) (by omega) h₁ (disjoint_keys hd
        (Multiset.le_add_right _ _) (Multiset.le_add_right _ _) (by simp) (by simp))
      obtain ⟨x₂, d₂, hx₂, hd₂, rfl⟩ := ih (by omega) (by omega) h₂ (disjoint_keys hd
        (Multiset.le_add_left _ _) (Multiset.le_add_left _ _) (by simp) fun j hj => by simp [hj])
      have hk := hk k
      rw [pictureKeys_arc, Multiset.count_add, Multiset.count_add, Multiset.insert_eq_cons,
        Multiset.count_cons_self, Multiset.count_singleton_self] at hk
      refine ⟨x₁ ≫ x₂, P.overArc a hL d₁ d₂, isPicture_comp hx₁ hx₂ (disjoint_keys hdis
        (Multiset.le_add_right _ _) (Multiset.le_add_right _ _) (by simp) (by simp)),
        isPicture_strand hP hL hd₁ hd₂ (fun h => ?_) (fun h => ?_) (disjoint_keys hdis
          (Multiset.le_add_left _ _) (Multiset.le_add_left _ _) (by simp) (by simp)),
        overArc_comp hC hL x₁ x₂ d₁ d₂⟩
      · have := Multiset.count_pos.2 (mem_keys h (Multiset.le_add_left _ u₁) (List.Subset.refl _))
        omega
      · have := Multiset.count_pos.2 (mem_keys h (Multiset.le_add_left _ u₂) (List.Subset.refl _))
        omega
    | @node s v Y Z B x L L₀ c₀ e h₀ g g' hc₀ =>
      have hv : v ∈ r := by
        have hv : v ∈ u + r := hs ▸ Multiset.mem_cons_self _ _
        have h1 : x.2 ∈ pictureKeys N r (x :: B) := mem_pictureKeys.2 (.inr (by simp))
        exact (Multiset.mem_add.1 hv).resolve_left fun hv =>
          Multiset.disjoint_right.1 hd h1 (mem_pictureKeys.2 (.inl ⟨v, hv, by simp [e]⟩))
      obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hv
      obtain rfl : u + r = s := by simpa using hs
      have hk := hk x.2
      rw [pictureKeys_node (flip := flip) _ B e] at hd hk
      rw [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons_self,
        Multiset.count_singleton_self] at hk
      rw [Multiset.card_cons, add_le_add_iff_right] at hn
      obtain ⟨y, d, hy, hd, rfl⟩ := H hn hc₀ (hd.mono_right (Multiset.le_add_right _ _))
      refine ⟨y, _, hy, isPicture_node hP e h₀ g g' hd fun h => ?_, comp_bend hC h₀ g g' y _ d⟩
      have := Multiset.count_pos.2 (mem_keys h (Multiset.le_add_left _ u) (List.Subset.refl _))
      omega

/-- **Closed components of a planar picture are taken out.** -/
theorem splits (hP : P.IsCyclic) (hC : IsCentral o) (n : ℕ) : Splits P N f n := by
  induction n with
  | zero =>
    intro u r l L c hn hF _
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ r = 0 := by
      simpa [← Multiset.card_eq_zero] using hn
    exact ⟨𝟙 _, c, .nil, by simpa using hF, by simp⟩
  | succ n ih => exact fun hn hF hd => exists_split_open hP hC ih _ le_rfl hn hF hd

/-- Nodes of a picture that no edge leaves have other keys than the rest of the picture. -/
theorem disjoint_of_closed {l : List (ι × κ)} {c : listObj o [] ⟶ listObj o L}
    (hF : P.IsPicture N f (s + t) l L c)
    (hs : ¬∃ (v : ν) (s' : Multiset ν) (Y Z : List (ι × κ)) (x : ι × κ),
      s = v ::ₘ s' ∧ N v = Y ++ x :: Z ∧ x.2 ∉ pictureKeys N s' (Y ++ Z)) :
    Disjoint (pictureKeys N s []) (pictureKeys N t l) := by
  classical
  refine Multiset.disjoint_left.2 fun {k} hk hk' => ?_
  have h1 := hF.count_keys k
  rw [← List.nil_append l, pictureKeys_append, Multiset.count_add] at h1
  have h2 := Multiset.count_pos.2 hk'
  obtain ⟨v, hv, hkv⟩ := (mem_pictureKeys.1 hk).resolve_right (by simp)
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hkv
  obtain ⟨Y, Z, e⟩ := List.append_of_mem hx
  have h3 := Multiset.count_pos.2 (not_not.1 fun h => hs ⟨v, s', Y, Z, x, rfl, e, h⟩)
  simp only [pictureKeys, Multiset.cons_bind, e, Multiset.count_add, Multiset.coe_count,
    List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons_self,
    List.count_nil] at h1 h2 h3
  omega

/-- A planar picture without legs has one value. -/
theorem picture_unique_closed (hP : P.IsCyclic) (hS : P.IsSpherical id) (hC : IsCentral o)
    {c c' : listObj o [] ⟶ listObj o []} (hF : P.IsPicture N f s [] [] c)
    (hF' : P.IsPicture N f s [] [] c') : c = c' := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s c c' with
  | h n ih =>
    by_cases hs : NodesConnected N s
    · exact hF.sphere_unique hP hS hs hF'
    simp only [NodesConnected, not_forall] at hs
    obtain ⟨t, ht, h0, h1, hs⟩ := hs
    obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.1 ht
    have hd := disjoint_of_closed hF hs
    obtain ⟨x, d, hx, hd₁, rfl⟩ := splits hP hC _ le_rfl hF hd
    obtain ⟨x', d', hx', hd', rfl⟩ := splits hP hC _ le_rfl hF' hd
    have h2 : r ≠ 0 := by simpa using h1
    rw [← Multiset.card_pos] at h0 h2
    rw [Multiset.card_add] at hn
    rw [ih _ (by omega) hx hx' rfl, ih _ (by omega) hd₁ hd' rfl]

/-- **A planar picture has one value**, whether it is connected or not, when closed values pass
through the strands and do not depend on the side on which a strand is closed. -/
theorem picture_unique (hP : P.IsCyclic) (hS : P.IsSpherical id) (hC : IsCentral o)
    {l : List (ι × κ)} {c c' : listObj o [] ⟶ listObj o L} (hF : P.IsPicture N f s l L c)
    (hF' : P.IsPicture N f s l L c') : c = c' := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s c c' with
  | h n ih =>
    by_cases hs : IsAnchored N s
    · exact hF.unique hP hs hF'
    simp only [IsAnchored, not_forall] at hs
    obtain ⟨t, ht, h0, hs⟩ := hs
    obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.1 ht
    have hd := disjoint_of_closed hF hs
    obtain ⟨x, d, hx, hd₁, rfl⟩ := splits hP hC _ le_rfl hF hd
    obtain ⟨x', d', hx', hd', rfl⟩ := splits hP hC _ le_rfl hF' hd
    rw [← Multiset.card_pos] at h0
    rw [Multiset.card_add] at hn
    rw [picture_unique_closed hP hS hC hx hx', ih _ (by omega) hd₁ hd' rfl]

end RefinedNotions.TrivalentIsotopy
