/-
The values of the words of two plane trees that differ by the slide of a branch, branch by branch.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTransport
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorValue

/-!
# The slide in terms of the values of the branches

The value of a word with two spikes is put together from the values of its branches, so the two
words that differ by a slide are compared with the values of the three branches as data.

## Main results

* `TreeShape.value_nested`, `TreeShape.value_beside`: the two words from their branches.
* `branches_slide`: the slide.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem tensorHom_whiskerLeft_comp {X X' Q Y Y' Z : C} (f : X ⟶ X') (τ : Y ⟶ Y')
    (g : Q ⊗ Y' ⟶ Z) : (f ⊗ₘ (Q ◁ τ ≫ g)) = X ◁ Q ◁ τ ≫ (f ⊗ₘ g) := by
  rw [← id_tensorHom X, tensorHom_comp_tensorHom, Category.id_comp]

variable {ι : Type t} (A : ι → C)

/-- A word of three words separated by two letters, taken apart. -/
def branchesIso (La : List ι) (q : ι) (Lr : List ι) (p : ι) (Lc : List ι) :
    listObj A (La ++ q :: (Lr ++ p :: Lc)) ≅
      listObj A La ⊗ (A q ⊗ (listObj A Lr ⊗ (A p ⊗ listObj A Lc))) :=
  appIso A La (q :: (Lr ++ p :: Lc)) ≪≫
    whiskerLeftIso (listObj A La) (whiskerLeftIso (A q) (appIso A Lr (p :: Lc)))

namespace TreeShape

variable (σ s : ι → ι) (z : ι → Center C) (v : ∀ i, A i ⟶ (z i).1)
  (e : ∀ i j, A i ⊗ A j ⟶ 𝟙_ C)

/-- The words of two successors that agree along it have the same products and values. -/
theorem value_eq_of_iterate_eq (T : TreeShape) {i i' : ι}
    (hj : ∀ m < T.len 0, σ^[m] i = s^[m] i') :
    List.iterate σ i (T.len 0) = List.iterate s i' (T.len 0) ∧ T.block σ z i = T.block s z i' ∧
      HEq (T.value σ z v e 0 i (G := 𝟙_ C) (𝟙 _)) (T.value s z v e 0 i' (G := 𝟙_ C) (𝟙 _)) := by
  have hl : List.iterate σ i (T.len 0) = List.iterate s i' (T.len 0) :=
    List.ext_getElem (by simp) fun m hm _ => by
      simp only [List.getElem_iterate]
      exact hj m (by simpa using hm)
  have hb : T.block σ z i = T.block s z i' := block_map σ s id z T 0 hj
  refine ⟨hl, hb, ?_⟩
  have h := value_map σ s id z v e T 0 hj (G := 𝟙_ C) (𝟙 _)
    (congrArg (listObj A) hl).symm rfl (congrArg (fun b : Center C => b.1 ⊗ 𝟙_ C) hb)
  rw [h]
  have key : ∀ {X X' Y Y' : C} (p : X' = X) (q : Y = Y') (f g : X ⟶ Y) (_ : f = g),
      HEq f (eqToHom p ≫ g ≫ eqToHom q) := by
    intro X X' Y Y' p q f g hfg
    subst p q hfg
    simp
  exact key _ _ _ _ (congrArg (T.value σ z v e 0 i) (Category.comp_id _).symm)

/-- The value of a word from the values of its three branches, with the first nested in the edge
of the first dart. -/
noncomputable def nestedValue (a r c : TreeShape) (P Q x q y p w : ι) :
    A P ⊗ (A Q ⊗ (listObj A (List.iterate s x (a.len 0)) ⊗ (A q ⊗
      (listObj A (List.iterate s y (r.len 0)) ⊗ (A p ⊗ listObj A (List.iterate s w (c.len 0))))))) ⟶
      ((a.block s z x ⊗ r.block s z y) ⊗ c.block s z w).1 :=
  A P ◁ (A Q ◁ ((a.value s z v e 0 x (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ
      A q ◁ ((r.value s z v e 0 y (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ
        A p ◁ c.value s z v e 0 w (G := 𝟙_ C) (𝟙 _))) ≫
      crossPair (a.block s z x) (e Q q) _ ≫ (α_ _ _ _).inv) ≫
    crossPair (a.block s z x ⊗ r.block s z y) (e P p) _ ≫ (α_ _ _ _).inv ≫ (ρ_ _).hom

/-- The value of a word from the values of its three branches, with the first beside the others. -/
noncomputable def besideValue (a r c : TreeShape) (L x l P y p w : ι) :
    A L ⊗ (listObj A (List.iterate s x (a.len 0)) ⊗ (A l ⊗ (A P ⊗
      (listObj A (List.iterate s y (r.len 0)) ⊗ (A p ⊗ listObj A (List.iterate s w (c.len 0))))))) ⟶
      (a.block s z x ⊗ (r.block s z y ⊗ c.block s z w)).1 :=
  A L ◁ ((a.value s z v e 0 x (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ
      A l ◁ (A P ◁ ((r.value s z v e 0 y (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ
        A p ◁ c.value s z v e 0 w (G := 𝟙_ C) (𝟙 _)) ≫
        crossPair (r.block s z y) (e P p) _ ≫ (α_ _ _ _).inv)) ≫
    crossPair (a.block s z x) (e L l) _ ≫ (α_ _ _ _).inv ≫ (ρ_ _).hom

private theorem iterate_split (T : TreeShape) (n : ℕ) (i : ι) :
    List.iterate σ i (T.len n) =
      List.iterate σ i (T.len 0) ++ List.iterate σ (T.last σ i) n := by
  rw [T.len_eq_add n, List.iterate_add, T.iterate_len σ 0]
  rfl

/-- **The word with nested branches**, in the values of the branches along another successor. -/
theorem value_nested (a r c : TreeShape) {P Q x q y p w : ι} (hP : σ P = Q) (hQ : σ Q = x)
    (hq : a.last σ x = q) (hy : σ q = y) (hp : r.last σ y = p)
    (ha : ∀ m < a.len 0, σ^[m] x = s^[m] x) (hr : ∀ m < r.len 0, σ^[m] y = s^[m] y)
    (hc : ∀ m < c.len 0, σ^[m] (σ p) = s^[m] w) :
    ∃ (hl : List.iterate σ P ((spike (spike a r) c).len 0) =
        P :: Q :: (List.iterate s x (a.len 0) ++ q :: (List.iterate s y (r.len 0) ++
          p :: List.iterate s w (c.len 0))))
      (hb : (a.block s z x ⊗ r.block s z y) ⊗ c.block s z w = (spike (spike a r) c).block σ z P),
      (spike (spike a r) c).value σ z v e 0 P (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom =
        (castIso A hl).hom ≫ A P ◁ A Q ◁ (branchesIso A _ _ _ _ _).hom ≫
          nestedValue A s z v e a r c P Q x q y p w ≫ eqToHom (congrArg (·.1) hb) := by
  subst hP hQ hq hy hp
  obtain ⟨la, ba, va⟩ := value_eq_of_iterate_eq A σ s z v e a ha
  obtain ⟨lr, br, vr⟩ := value_eq_of_iterate_eq A σ s z v e r hr
  obtain ⟨lc, bc, vc⟩ := value_eq_of_iterate_eq A σ s z v e c hc
  set x := σ (σ P)
  set q := a.last σ x
  set y := σ q
  set p := r.last σ y
  have key : ∀ (La La' Lr Lr' Lc Lc' : List ι) (Ab Ab' Rb Rb' Cb Cb' : Center C)
      (fa : listObj A La ⟶ Ab.1 ⊗ 𝟙_ C) (fa' : listObj A La' ⟶ Ab'.1 ⊗ 𝟙_ C)
      (fr : listObj A Lr ⟶ Rb.1 ⊗ 𝟙_ C) (fr' : listObj A Lr' ⟶ Rb'.1 ⊗ 𝟙_ C)
      (fc : listObj A Lc ⟶ Cb.1 ⊗ 𝟙_ C) (fc' : listObj A Lc' ⟶ Cb'.1 ⊗ 𝟙_ C)
      (_ : La = La') (_ : Ab = Ab') (_ : HEq fa fa') (_ : Lr = Lr') (_ : Rb = Rb')
      (_ : HEq fr fr') (_ : Lc = Lc') (_ : Cb = Cb') (_ : HEq fc fc')
      (Wr Wa : List ι) (hr : Wr = Lr ++ p :: Lc) (ha : Wa = La ++ q :: Wr),
      ∃ (hl : P :: σ P :: Wa = P :: σ P :: (La' ++ q :: (Lr' ++ p :: Lc')))
        (hb : (Ab' ⊗ Rb') ⊗ Cb' = (Ab ⊗ Rb) ⊗ Cb),
        (A P ◁ (A (σ P) ◁ ((castIso A ha).hom ≫ (appIso A La (q :: Wr)).hom ≫
              ((fa ≫ (ρ_ _).hom) ⊗ₘ (A q ◁ ((castIso A hr).hom ≫ (appIso A Lr (p :: Lc)).hom ≫
                ((fr ≫ (ρ_ _).hom) ⊗ₘ A p ◁ fc))))) ≫
              crossPair Ab (e (σ P) q) _ ≫ (α_ _ _ _).inv) ≫
            crossPair (Ab ⊗ Rb) (e P p) _ ≫ (α_ _ _ _).inv) ≫ (ρ_ ((Ab.1 ⊗ Rb.1) ⊗ Cb.1)).hom =
          (castIso A hl).hom ≫ A P ◁ A (σ P) ◁ (branchesIso A La' q Lr' p Lc').hom ≫
            (A P ◁ (A (σ P) ◁ ((fa' ≫ (ρ_ _).hom) ⊗ₘ A q ◁ ((fr' ≫ (ρ_ _).hom) ⊗ₘ A p ◁ fc')) ≫
                crossPair Ab' (e (σ P) q) _ ≫ (α_ _ _ _).inv) ≫
              crossPair (Ab' ⊗ Rb') (e P p) _ ≫ (α_ _ _ _).inv ≫
                (ρ_ ((Ab'.1 ⊗ Rb'.1) ⊗ Cb'.1)).hom) ≫
            eqToHom (congrArg (·.1) hb) := by
    intro La La' Lr Lr' Lc Lc' Ab Ab' Rb Rb' Cb Cb' fa fa' fr fr' fc fc' h1 h2 h3 h4 h5 h6 h7 h8
      h9 Wr Wa hr ha
    subst h1 h2 h4 h5 h7 h8 hr ha
    cases h3
    cases h6
    cases h9
    refine ⟨rfl, rfl, ?_⟩
    rw [MonoidalCategory.whiskerLeft_comp (A q), tensorHom_whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp (A q), tensorHom_whiskerLeft_comp]
    simp [branchesIso]
    erw [Category.assoc]
  obtain ⟨hl, hb, h⟩ := key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ la ba va lr br vr lc bc vc
    _ _ (iterate_split σ r (c.len 0 + 1) y) (iterate_split σ a (r.len (c.len 0 + 1) + 1) x)
  refine ⟨hl, hb, Eq.trans ?_ h⟩
  exact congrArg (fun m => (A P ◁ (A (σ P) ◁ m ≫ _) ≫ _) ≫ _)
    ((a.value_append σ z v e _ x _ (iterate_split σ a _ x)).trans
      (congrArg (fun m => _ ≫ _ ≫ (_ ⊗ₘ A q ◁ m))
        (r.value_append σ z v e _ y _ (iterate_split σ r _ y))))

/-- **The word with branches side by side**, in the values of the branches along another
successor. -/
theorem value_beside (a r c : TreeShape) {L x l P y p w : ι}
    (hl : a.last σ (σ L) = l) (hP : σ l = P) (hy : σ P = y) (hp : r.last σ y = p)
    (ha : ∀ m < a.len 0, σ^[m] (σ L) = s^[m] x) (hr : ∀ m < r.len 0, σ^[m] y = s^[m] y)
    (hc : ∀ m < c.len 0, σ^[m] (σ p) = s^[m] w) :
    ∃ (hl : List.iterate σ L ((spike a (spike r c)).len 0) =
        L :: (List.iterate s x (a.len 0) ++ l :: P :: (List.iterate s y (r.len 0) ++
          p :: List.iterate s w (c.len 0))))
      (hb : a.block s z x ⊗ (r.block s z y ⊗ c.block s z w) = (spike a (spike r c)).block σ z L),
      (spike a (spike r c)).value σ z v e 0 L (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom =
        (castIso A hl).hom ≫ A L ◁ ((appIso A _ _).hom ≫
            listObj A (List.iterate s x (a.len 0)) ◁ A l ◁ A P ◁ (appIso A _ _).hom) ≫
          besideValue A s z v e a r c L x l P y p w ≫ eqToHom (congrArg (·.1) hb) := by
  subst hl hP hy hp
  obtain ⟨la, ba, va⟩ := value_eq_of_iterate_eq A σ s z v e a ha
  obtain ⟨lr, br, vr⟩ := value_eq_of_iterate_eq A σ s z v e r hr
  obtain ⟨lc, bc, vc⟩ := value_eq_of_iterate_eq A σ s z v e c hc
  set l := a.last σ (σ L)
  set P := σ l
  set y := σ P
  set p := r.last σ y
  have key : ∀ (La La' Lr Lr' Lc Lc' : List ι) (Ab Ab' Rb Rb' Cb Cb' : Center C)
      (fa : listObj A La ⟶ Ab.1 ⊗ 𝟙_ C) (fa' : listObj A La' ⟶ Ab'.1 ⊗ 𝟙_ C)
      (fr : listObj A Lr ⟶ Rb.1 ⊗ 𝟙_ C) (fr' : listObj A Lr' ⟶ Rb'.1 ⊗ 𝟙_ C)
      (fc : listObj A Lc ⟶ Cb.1 ⊗ 𝟙_ C) (fc' : listObj A Lc' ⟶ Cb'.1 ⊗ 𝟙_ C)
      (_ : La = La') (_ : Ab = Ab') (_ : HEq fa fa') (_ : Lr = Lr') (_ : Rb = Rb')
      (_ : HEq fr fr') (_ : Lc = Lc') (_ : Cb = Cb') (_ : HEq fc fc')
      (Wr Wa : List ι) (hr : Wr = Lr ++ p :: Lc) (ha : Wa = La ++ l :: P :: Wr),
      ∃ (hl : L :: Wa = L :: (La' ++ l :: P :: (Lr' ++ p :: Lc')))
        (hb : Ab' ⊗ (Rb' ⊗ Cb') = Ab ⊗ (Rb ⊗ Cb)),
        (A L ◁ ((castIso A ha).hom ≫ (appIso A La (l :: P :: Wr)).hom ≫
              ((fa ≫ (ρ_ _).hom) ⊗ₘ (A l ◁ (A P ◁ ((castIso A hr).hom ≫
                (appIso A Lr (p :: Lc)).hom ≫ ((fr ≫ (ρ_ _).hom) ⊗ₘ A p ◁ fc)) ≫
                  crossPair Rb (e P p) _ ≫ (α_ _ _ _).inv)))) ≫
            crossPair Ab (e L l) _ ≫ (α_ _ _ _).inv) ≫ (ρ_ (Ab.1 ⊗ Rb.1 ⊗ Cb.1)).hom =
          (castIso A hl).hom ≫ A L ◁ ((appIso A La' (l :: P :: (Lr' ++ p :: Lc'))).hom ≫
              listObj A La' ◁ A l ◁ A P ◁ (appIso A Lr' (p :: Lc')).hom) ≫
            (A L ◁ ((fa' ≫ (ρ_ _).hom) ⊗ₘ A l ◁ (A P ◁ ((fr' ≫ (ρ_ _).hom) ⊗ₘ A p ◁ fc') ≫
                crossPair Rb' (e P p) _ ≫ (α_ _ _ _).inv)) ≫
              crossPair Ab' (e L l) _ ≫ (α_ _ _ _).inv ≫ (ρ_ (Ab'.1 ⊗ Rb'.1 ⊗ Cb'.1)).hom) ≫
            eqToHom (congrArg (·.1) hb) := by
    intro La La' Lr Lr' Lc Lc' Ab Ab' Rb Rb' Cb Cb' fa fa' fr fr' fc fc' h1 h2 h3 h4 h5 h6 h7 h8
      h9 Wr Wa hr ha
    subst h1 h2 h4 h5 h7 h8 hr ha
    cases h3
    cases h6
    cases h9
    refine ⟨rfl, rfl, ?_⟩
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp, MonoidalCategory.whiskerLeft_comp (A P),
      Category.assoc]
    rw [MonoidalCategory.whiskerLeft_comp (A l) (A P ◁ _), tensorHom_whiskerLeft_comp]
    simp
  obtain ⟨hl, hb, h⟩ := key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ la ba va lr br vr lc bc vc
    _ _ (iterate_split σ r (c.len 0 + 1) y)
    (iterate_split σ a ((r.len (c.len 0 + 1) + 1) + 1) (σ L))
  refine ⟨hl, hb, Eq.trans ?_ h⟩
  exact congrArg (fun m => (A L ◁ m ≫ _) ≫ _)
    ((a.value_append σ z v e _ (σ L) _ (iterate_split σ a _ (σ L))).trans
      (congrArg (fun m => _ ≫ _ ≫ (_ ⊗ₘ A l ◁ (A P ◁ m ≫ _)))
        (r.value_append σ z v e _ y _ (iterate_split σ r _ y))))

end TreeShape

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **The slide, branch by branch.** A triangle with the sides `L'`, `P`, `Q` merged along `L`
nests the branch with value `fa` inside the edge `P`; merged along `Q` it puts it beside.  The
values differ by the associator. -/
theorem branches_slide (a r : Center C) {P P' Q Q' L L' Xa Xr Xc W : C} (eP : P ⊗ P' ⟶ 𝟙_ C)
    (eQ : Q ⊗ Q' ⟶ 𝟙_ C) (eL : L ⊗ L' ⟶ 𝟙_ C) (δ : 𝟙_ C ⟶ Q ⊗ (L' ⊗ P)) (fa : Xa ⟶ a.1)
    (fr : Xr ⟶ r.1) (fc : Xc ⟶ W) :
    (contractLeg eL (turnEquiv Q (L' ⊗ P) δ ≫ (α_ L' P Q).hom) ▷ _ ≫ (α_ P Q _).hom) ≫
        P ◁ (Q ◁ (fa ⊗ₘ Q' ◁ (fr ⊗ₘ P' ◁ fc)) ≫ crossPair a eQ _ ≫
            (α_ a.1 r.1 (P' ⊗ W)).inv) ≫
        crossPair (a ⊗ r) eP W ≫ (α_ a.1 r.1 W).hom =
      L ◁ Xa ◁ (contractLeg (bentPairing eQ) δ ▷ (Xr ⊗ (P' ⊗ Xc)) ≫ (α_ L' P _).hom) ≫
        L ◁ (fa ⊗ₘ L' ◁ (P ◁ (fr ⊗ₘ P' ◁ fc) ≫ crossPair r eP W)) ≫
        crossPair a eL (r.1 ⊗ W) := by
  have key := value_slide a r eP eQ eL δ (fa ▷ (Q' ⊗ (Xr ⊗ (P' ⊗ Xc)))) (fr ⊗ₘ P' ◁ fc)
  rw [tensorHom_def fa (Q' ◁ _)]
  refine key.trans ?_
  rw [← crossPair_naturality]
  set θ := contractLeg (bentPairing eQ) δ
  set k := P ◁ (fr ⊗ₘ P' ◁ fc) ≫ crossPair r eP W
  calc
    _ = L ◁ (fa ▷ (Q' ⊗ (Xr ⊗ (P' ⊗ Xc))) ≫ a.1 ◁ (θ ▷ (Xr ⊗ (P' ⊗ Xc)) ≫ (α_ L' P _).hom)) ≫
          L ◁ a.1 ◁ L' ◁ k ≫ crossPair a eL (r.1 ⊗ W) := rfl
    _ = _ := by
      rw [← whisker_exchange, tensorHom_def]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

namespace TreeShape

variable {ι : Type t} (A : ι → C) (s : ι → ι) (z : ι → Center C) (v : ∀ i, A i ⟶ (z i).1)
  (e : ∀ i j, A i ⊗ A j ⟶ 𝟙_ C)

/-- **The nested and the adjacent values of one decomposition differ by the associator.** -/
theorem nestedValue_comp_associator (a r c : TreeShape) (P Q x q L l y p w : ι)
    (δ : 𝟙_ C ⟶ A Q ⊗ (A l ⊗ A P)) :
    (contractLeg (e L l) (turnEquiv (A Q) (A l ⊗ A P) δ ≫ (α_ (A l) (A P) (A Q)).hom) ▷ _ ≫
        (α_ (A P) (A Q) _).hom) ≫ nestedValue A s z v e a r c P Q x q y p w ≫
        (α_ (a.block s z x) (r.block s z y) (c.block s z w)).hom.f =
      A L ◁ listObj A (List.iterate s x (a.len 0)) ◁
          (contractLeg (bentPairing (e Q q)) δ ▷ _ ≫ (α_ (A l) (A P) _).hom) ≫
        besideValue A s z v e a r c L x l P y p w := by
  have key := branches_slide (a.block s z x) (r.block s z y) (e P p) (e Q q) (e L l) δ
    (a.value s z v e 0 x (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom)
    (r.value s z v e 0 y (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom)
    (c.value s z v e 0 w (G := 𝟙_ C) (𝟙 _))
  unfold nestedValue besideValue
  set Ab := a.block s z x
  set Rb := r.block s z y
  set Cb := c.block s z w
  set fa := a.value s z v e 0 x (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom
  set fr := r.value s z v e 0 y (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom
  set fc := c.value s z v e 0 w (G := 𝟙_ C) (𝟙 _)
  have hc : (α_ (Ab.1 ⊗ Rb.1) Cb.1 (𝟙_ C)).inv ≫ (ρ_ _).hom ≫ (α_ Ab.1 Rb.1 Cb.1).hom =
      (α_ Ab.1 Rb.1 (Cb.1 ⊗ 𝟙_ C)).hom ≫
        Ab.1 ◁ ((α_ Rb.1 Cb.1 (𝟙_ C)).inv ≫ (ρ_ (Rb.1 ⊗ Cb.1)).hom) := by monoidal
  have hg : ∀ {X : C} (h : X ⟶ Rb.1 ⊗ (Cb.1 ⊗ 𝟙_ C)),
      A L ◁ (fa ⊗ₘ A l ◁ h) ≫ crossPair Ab (e L l) _ ≫
          Ab.1 ◁ ((α_ Rb.1 Cb.1 (𝟙_ C)).inv ≫ (ρ_ (Rb.1 ⊗ Cb.1)).hom) =
        A L ◁ (fa ⊗ₘ A l ◁ (h ≫ (α_ Rb.1 Cb.1 (𝟙_ C)).inv)) ≫ crossPair Ab (e L l) _ ≫
          (α_ Ab.1 (Rb.1 ⊗ Cb.1) (𝟙_ C)).inv ≫ (ρ_ (Ab.1 ⊗ (Rb.1 ⊗ Cb.1))).hom := by
    intro X h
    rw [show (α_ Ab.1 (Rb.1 ⊗ Cb.1) (𝟙_ C)).inv ≫ (ρ_ _).hom = Ab.1 ◁ (ρ_ (Rb.1 ⊗ Cb.1)).hom by
      simp, ← crossPair_naturality, ← crossPair_naturality]
    simp [tensorHom_def]
    rfl
  refine Eq.trans ?_ ((reassoc_of% key) (Ab.1 ◁
    ((α_ Rb.1 Cb.1 (𝟙_ C)).inv ≫ (ρ_ (Rb.1 ⊗ Cb.1)).hom)) |>.trans ?_)
  · simp only [Category.assoc]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans hc)).trans (Category.assoc _ _ _).symm))))
  · rw [hg]
    simp only [Category.assoc]
    rfl

end TreeShape

end ShortProofs.TuraevViroExtended
