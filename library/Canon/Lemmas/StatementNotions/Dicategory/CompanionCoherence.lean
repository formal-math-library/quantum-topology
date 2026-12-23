/-
Coherence of the 1-morphisms that isomorphisms of 0-cells give.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionLifts

/-!
# Coherence of companions

The isomorphisms of 0-cells of a dicategory object give 1-morphisms of its homotopy 2-category,
their companions, which compose as the isomorphisms do. So two 2-morphisms between the companions of
equal isomorphisms are equal as soon as both are made of these comparisons.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.IsCoherent u u' x`: the 2-morphism `x` is the comparison of
  two 1-morphisms that are isomorphic, by `u` and `u'`, to companions of one isomorphism.

## Main results

* `StatementNotions.HomotopyTwoCategory.IsCoherent.eq`: there is only one such 2-morphism.
* `StatementNotions.HomotopyTwoCategory.companionComp_assoc`,
  `StatementNotions.HomotopyTwoCategory.companionComp_id_left`,
  `StatementNotions.HomotopyTwoCategory.companionComp_id_right`: composites of companions are
  associative and unital.
* `StatementNotions.HomotopyTwoCategory.isCoherent_companionSquare`: the squares that isomorphisms of
  1-cells fill are such comparisons.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HomotopyOneCategory CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
  {a b c d a' b' c' a'' b'' : HomotopyTwoCategory C}

/-- Squares of equal isomorphisms. -/
theorem companionSquare_congr {D : a ⟶ b} {E : a' ⟶ b'} {φ φ' : a.cell ⟶ a'.cell}
    {ψ ψ' : b.cell ⟶ b'.cell} {i i' : D.as.1 ⟶ E.as.1} (h : IsOver φ ψ i) (h' : IsOver φ' ψ' i')
    (hφ : φ = φ') (hψ : ψ = ψ') (hi : i = i') : (companionSquare h).hom =
      D ◁ eqToHom (congrArg companionHom hψ) ≫ (companionSquare h').hom ≫
        eqToHom (congrArg companionHom hφ.symm) ▷ E := by
  subst hφ hψ hi
  simp

/-- The comparison for composites is the square of an identity. -/
theorem companionSquare_shift (φ : a.cell ⟶ a'.cell) (ψ : a'.cell ⟶ a''.cell) :
    (companionSquare (isOver_shift φ ψ)).hom =
      (λ_ (companionHom (φ ≫ ψ))).hom ≫ (companionComp φ ψ).hom := by
  have h := isOver_companionArrow (φ ≫ ψ)
  have w := (isOver_idMap (𝟙 a.cell)).composable h
  have k := (corresponds_leftUnitor (companionArrow (φ ≫ ψ)) h.1 w).comp
    (corresponds_companionComp φ ψ)
  have e : C.id₁.toFunctor.map (𝟙 a.cell) = 𝟙 _ := C.id₁.toFunctor.map_id _
  exact (isSquare_companionSquare (isOver_shift φ ψ)).unique
    (k.congr (mapH_congr e rfl _ _) rfl (by rw [unitors_equal]))

/-- The comparison for composites is associative. -/
theorem companionComp_assoc (φ : a.cell ⟶ a'.cell) (ψ : a'.cell ⟶ a''.cell)
    (χ : a''.cell ⟶ d.cell) :
    (companionComp (φ ≫ ψ) χ).hom ≫ (companionComp φ ψ).hom ▷ companionHom χ ≫ (α_ _ _ _).hom =
      eqToHom (congrArg companionHom (Category.assoc φ ψ χ)) ≫ (companionComp φ (ψ ≫ χ)).hom ≫
        companionHom φ ◁ (companionComp ψ χ).hom := by
  have k := companionSquare_paste (isOver_idMap φ) (isOver_shift ψ χ)
  have e := companionSquare_congr ((isOver_idMap φ).comp (isOver_shift ψ χ))
    (isOver_shift (φ ≫ ψ) χ) rfl (Category.assoc φ ψ χ).symm
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (C.id₁.toFunctor.map_comp φ ψ).symm))
  rw [e, pasteNat] at k
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    companionSquare_id, companionSquare_shift, eqToHom_refl, id_whiskerRight, Category.comp_id] at k
  have l : (λ_ _).hom ≫ (companionComp φ (ψ ≫ χ)).hom ≫ companionHom φ ◁ (companionComp ψ χ).hom =
      𝟙 a ◁ eqToHom (congrArg companionHom (Category.assoc φ ψ χ).symm) ≫ (λ_ _).hom ≫
        (companionComp (φ ≫ ψ) χ).hom ≫ (companionComp φ ψ).hom ▷ companionHom χ ≫
          (α_ _ _ _).hom := by
    rw [← cancel_mono (α_ _ _ _).inv]
    refine Eq.trans ?_ (k.trans ?_)
    · bicategory
    · simp
  rw [← cancel_epi (λ_ _).hom, ← leftUnitor_naturality_assoc (eqToHom _), l,
    ← whiskerLeft_comp_assoc]
  simp

/-- The comparison for an identity corresponds to an identity. -/
theorem corresponds_companionId (a : HomotopyTwoCategory C) :
    Corresponds (companionArrow (𝟙 a.cell)) (𝟙 (𝟙 a : a ⟶ a).as.1) (𝟙 (𝟙 a)) (companionId a).hom :=
  corresponds_transport _ _ (Iso.refl (𝟙 a))

/-- The comparison of 1-morphisms that equal isomorphisms give corresponds to an identity. -/
theorem corresponds_eqToHom {φ φ' : a.cell ⟶ a'.cell} (h : φ = φ') :
    Corresponds (companionArrow φ) (companionArrow φ') (𝟙 (𝟙 a))
      (eqToHom (congrArg companionHom h)) := by
  subst h
  exact corresponds_id _

/-- The comparison for a composite with an identity on the left. -/
theorem companionComp_id_left (φ : a.cell ⟶ a'.cell) :
    (companionComp (𝟙 a.cell) φ).hom ≫ (companionId a).hom ▷ companionHom φ ≫ (λ_ _).hom =
      eqToHom (congrArg companionHom (Category.id_comp φ)) := by
  have h := isOver_companionArrow (𝟙 a.cell)
  have s := isOver_shift (𝟙 a.cell) φ
  have e : C.id₁.toFunctor.map (𝟙 a.cell) = 𝟙 _ := C.id₁.toFunctor.map_id _
  have k := (corresponds_companionComp (𝟙 a.cell) φ).comp
    (((corresponds_companionId a).whiskerRight (h.composable s) ((isOver_id _).composable s)).comp
      ((corresponds_leftUnitor _ s.1 ((isOver_idMap _).composable s)).congr
        (mapH_congr e rfl _ _) rfl rfl))
  refine (k.congr rfl (q' := companionArrow φ) ?_ ?_).unique
    (corresponds_eqToHom (Category.id_comp φ))
  · rw [e]
    exact Category.id_comp _
  · simp

/-- The comparison for a composite with an identity on the right. -/
theorem companionComp_id_right (φ : a.cell ⟶ a'.cell) :
    (companionComp φ (𝟙 a'.cell)).hom ≫ companionHom φ ◁ (companionId a').hom ≫ (ρ_ _).hom =
      eqToHom (congrArg companionHom (Category.comp_id φ)) := by
  have h := isOver_companionArrow φ
  have s := isOver_shift φ (𝟙 a'.cell)
  have t := ((corresponds_id (D := 𝟙 a) (D' := 𝟙 a') (C.id₁.toFunctor.map φ)).trans
    (corresponds_companionId a')).congr rfl (Category.comp_id _) rfl
  have k := (corresponds_companionComp φ (𝟙 a'.cell)).comp ((t.whiskerLeft (h.composable s)
    (h.composable (isOver_idMap φ))).comp (corresponds_rightUnitor _ h.2 (h.composable
      (isOver_idMap φ))))
  refine (k.congr rfl rfl ?_).unique (corresponds_eqToHom (Category.comp_id φ))
  simp

/-- Correspondence along inverse isomorphisms. -/
theorem Corresponds.flip {D E : a ⟶ b} {D' E' : a' ⟶ b'} {p : D.as.1 ≅ D'.as.1}
    {q : E.as.1 ≅ E'.as.1} {x : D ⟶ E} {y : D' ⟶ E'} (h : Corresponds p.hom q.hom x y) :
    Corresponds p.inv q.inv y x := by
  obtain ⟨h, k, rfl, rfl, j⟩ := h
  exact ⟨k, h, rfl, rfl, Joins.symm j⟩

/-- The square of an isomorphism between the 1-morphisms that isomorphisms of 0-cells give. -/
theorem companionSquare_companion {θ : a.cell ⟶ b.cell} {θ' : a'.cell ⟶ b'.cell}
    {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell}
    {i : (companionHom θ).as.1 ⟶ (companionHom θ').as.1} (h : IsOver φ ψ i) (w : θ ≫ ψ = φ ≫ θ')
    (hi : companionArrow θ ≫ i = C.id₁.toFunctor.map φ ≫ companionArrow θ') :
    (companionComp θ ψ).hom ≫ (companionSquare h).hom =
      eqToHom (congrArg companionHom w) ≫ (companionComp φ θ').hom := by
  have cθ := isOver_companionArrow θ
  have cφ := isOver_companionArrow φ
  have sψ := isOver_shift θ ψ
  have l := corresponds_leftUnitor (companionArrow θ) cθ.1 ((isOver_idMap _).composable cθ)
  have t := ((corresponds_rightUnitor (companionArrow θ) cθ.2 (cθ.composable (isOver_idMap θ))).comp
    (l.symm l.source l.target)).trans (isSquare_companionSquare h)
  have k := (corresponds_companionComp θ ψ).comp (t.congr
    (mapH_comp_mapH (Category.comp_id _) rfl _ _ (cθ.composable sψ))
    (mapH_comp_mapH ((congrArg (· ≫ _) (C.id₁.toFunctor.map_id _)).trans (Category.id_comp _)) hi
      _ _ (cφ.composable (isOver_shift φ θ'))) rfl)
  refine (k.congr rfl rfl ?_).unique ((corresponds_eqToHom w).comp (corresponds_companionComp φ θ'))
  simp

/-- The 2-morphism `x` compares two 1-morphisms through the ones that equal isomorphisms of 0-cells
give. -/
def IsCoherent {φ φ' : a.cell ⟶ b.cell} {H H' : a ⟶ b} (u : companionHom φ ≅ H)
    (u' : companionHom φ' ≅ H') (x : H ⟶ H') : Prop :=
  ∃ h : φ = φ', u.hom ≫ x = eqToHom (congrArg companionHom h) ≫ u'.hom

section

variable {φ φ' φ'' : a.cell ⟶ b.cell} {H H' H'' : a ⟶ b} {u : companionHom φ ≅ H}
  {u' : companionHom φ' ≅ H'} {u'' : companionHom φ'' ≅ H''}

/-- Coherent 2-morphisms with equal ends are equal. -/
theorem IsCoherent.eq {x y : H ⟶ H'} (h : IsCoherent u u' x) (h' : IsCoherent u u' y) : x = y := by
  obtain ⟨h, e⟩ := h
  obtain ⟨h', e'⟩ := h'
  exact (cancel_epi u.hom).1 (e.trans e'.symm)

/-- Identities are coherent. -/
theorem isCoherent_id : IsCoherent u u (𝟙 H) := ⟨rfl, by simp⟩

variable (u) in
/-- The isomorphism with a companion is coherent. -/
theorem isCoherent_self : IsCoherent (Iso.refl _) u u.hom := ⟨rfl, by simp⟩

/-- Composites of coherent 2-morphisms are coherent. -/
theorem IsCoherent.comp {x : H ⟶ H'} {y : H' ⟶ H''} (h : IsCoherent u u' x)
    (h' : IsCoherent u' u'' y) : IsCoherent u u'' (x ≫ y) := by
  obtain ⟨rfl, e⟩ := h
  obtain ⟨rfl, e'⟩ := h'
  exact ⟨rfl, by simp_all [reassoc_of% e]⟩

/-- A 2-morphism after a coherent one is coherent when the composite is. -/
theorem IsCoherent.of_comp {x : H ⟶ H'} {y : H' ⟶ H''} (h : IsCoherent u u' x)
    (h' : IsCoherent u u'' (x ≫ y)) : IsCoherent u' u'' y := by
  obtain ⟨rfl, e⟩ := h
  obtain ⟨rfl, e'⟩ := h'
  refine ⟨rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp] at e e' ⊢
  rw [← e, Category.assoc, e']

/-- Inverses of coherent 2-morphisms are coherent. -/
theorem IsCoherent.inv {x : H ≅ H'} (h : IsCoherent u u' x.hom) : IsCoherent u' u x.inv := by
  obtain ⟨rfl, e⟩ := h
  refine ⟨rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp] at e ⊢
  simp [← e]

/-- Coherent 2-morphisms with a 1-morphism on their left. -/
theorem IsCoherent.whiskerLeft {x : H ⟶ H'} (h : IsCoherent u u' x) {ψ : c.cell ⟶ a.cell}
    {L : c ⟶ a} (v : companionHom ψ ≅ L) : IsCoherent (liftComp v u) (liftComp v u') (L ◁ x) := by
  obtain ⟨rfl, e⟩ := h
  refine ⟨rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp] at e ⊢
  simp [liftComp, ← e]

/-- Coherent 2-morphisms with a 1-morphism on their right. -/
theorem IsCoherent.whiskerRight {x : H ⟶ H'} (h : IsCoherent u u' x) {ψ : b.cell ⟶ c.cell}
    {L : b ⟶ c} (v : companionHom ψ ≅ L) : IsCoherent (liftComp u v) (liftComp u' v) (x ▷ L) := by
  obtain ⟨rfl, e⟩ := h
  refine ⟨rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp] at e ⊢
  simp [liftComp, ← e, whisker_exchange]

variable (u) in
/-- The left unitor is coherent. -/
theorem isCoherent_leftUnitor : IsCoherent (liftComp (companionId a) u) u (λ_ H).hom := by
  refine ⟨Category.id_comp φ, ?_⟩
  rw [← companionComp_id_left]
  simp [liftComp]

variable (u) in
/-- The right unitor is coherent. -/
theorem isCoherent_rightUnitor : IsCoherent (liftComp u (companionId b)) u (ρ_ H).hom := by
  refine ⟨Category.comp_id φ, ?_⟩
  rw [← companionComp_id_right]
  simp only [liftComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc]
  simp

variable (u) in
/-- The associator is coherent. -/
theorem isCoherent_associator {ψ : b.cell ⟶ c.cell} {L : b ⟶ c} (v : companionHom ψ ≅ L)
    {χ : c.cell ⟶ d.cell} {M : c ⟶ d} (w : companionHom χ ≅ M) :
    IsCoherent (liftComp (liftComp u v) w) (liftComp u (liftComp v w)) (α_ H L M).hom := by
  refine ⟨Category.assoc φ ψ χ, ?_⟩
  have l : u.hom ▷ companionHom ψ ▷ companionHom χ ≫ (H ◁ v.hom) ▷ companionHom χ ≫
      (H ≫ L) ◁ w.hom ≫ (α_ H L M).hom = (α_ _ _ _).hom ≫
        companionHom φ ◁ (v.hom ▷ companionHom χ ≫ L ◁ w.hom) ≫ u.hom ▷ (L ≫ M) := by
    rw [whisker_exchange]
    bicategory
  simp only [liftComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    comp_whiskerRight, l, reassoc_of% companionComp_assoc φ ψ χ]
  conv_rhs => rw [← whisker_exchange]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]

end

/-- Squares of isomorphisms are coherent. -/
theorem isCoherent_companionSquare {θ : a.cell ⟶ b.cell} {θ' : a'.cell ⟶ b'.cell}
    {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell} {D : a ⟶ b} {E : a' ⟶ b'} {u : companionHom θ ≅ D}
    {u' : companionHom θ' ≅ E} {i : D.as.1 ⟶ E.as.1} (h : IsOver φ ψ i) (w : θ ≫ ψ = φ ≫ θ')
    {I : a ⟶ a} {I' : a' ⟶ a'} {p : I.as.1 ⟶ D.as.1} {p' : I'.as.1 ⟶ E.as.1} {j : I.as.1 ⟶ I'.as.1}
    {s : 𝟙 a ⟶ I} {s' : 𝟙 a' ⟶ I'} (hp : Corresponds (companionArrow θ) p s u.hom)
    (hp' : Corresponds (companionArrow θ') p' s' u'.hom)
    (hj : Corresponds (C.id₁.toFunctor.map φ) j s s') (e : p ≫ i = j ≫ p') :
    IsCoherent (liftComp u (Iso.refl (companionHom ψ))) (liftComp (Iso.refl (companionHom φ)) u')
      (companionSquare h).hom := by
  have := C.isIso₁ (companionArrow θ)
  have := C.isIso₁ p
  have k : Corresponds ((inv (companionArrow θ) ≫ C.id₁.toFunctor.map φ) ≫ companionArrow θ') i
      u.hom u'.hom :=
    (((Corresponds.flip (p := asIso (companionArrow θ)) (q := asIso p) hp).trans hj).trans
      hp').congr rfl (by simp [← e]) rfl
  have h₀ : IsOver φ ψ ((inv (companionArrow θ) ≫ C.id₁.toFunctor.map φ) ≫ companionArrow θ') :=
    ⟨k.source.trans h.1, k.target.trans h.2⟩
  have key {A : Type u} [Category.{v} A] {x y z t : A} (f : x ⟶ y) [IsIso f] (g : x ⟶ z)
      (g' : z ⟶ t) : f ≫ (inv f ≫ g) ≫ g' = g ≫ g' := by simp
  refine ⟨w, ?_⟩
  simp [liftComp, companionSquare_naturality h₀ h k,
    reassoc_of% companionSquare_companion h₀ w (key _ _ _)]

/-- The comparison of two 1-morphisms that one isomorphism gives is coherent. -/
theorem isCoherent_eqToIso {φ φ' : a.cell ⟶ b.cell} (h : φ = φ') {H H' : a ⟶ b}
    (u : companionHom φ ≅ H) (u' : companionHom φ' ≅ H') :
    IsCoherent u u' (u.symm ≪≫ eqToIso (congrArg companionHom h) ≪≫ u').hom := by
  subst h
  exact ⟨rfl, by simp⟩

/-- The comparison of a companion with a 1-morphism that the same isomorphism gives is coherent. -/
theorem isCoherent_eqToIso_trans {φ φ' : a.cell ⟶ b.cell} (h : φ = φ') {H : a ⟶ b}
    (u : companionHom φ' ≅ H) :
    IsCoherent (Iso.refl _) u (eqToIso (congrArg companionHom h) ≪≫ u).hom :=
  ⟨h, Category.id_comp _⟩

end StatementNotions.HomotopyTwoCategory
