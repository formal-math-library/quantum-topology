import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorsePieceEntries

/-!
# Entries in one piece of a cut

A morphism between states of one piece, with renamings at the pieces that do not change, gives a
morphism between the states of two cut diagrams. This is linear and respects composition, and the
entries of a map in one piece are given by its entries in the piece, with the signs of the cuts.
These signs see a state at the hole only through the order of its crossings there, if these come
last in the diagram.

## Main definitions

* `Canon.BarNatan.Cut.slotEntry`: the morphism of the cut diagrams;
* `Canon.BarNatan.Cut.exponent`: the sign of the cut at a state.

## Main results

* `Canon.BarNatan.Cut.map_slot_entry`, `Canon.BarNatan.Cut.slotEntry_comp`,
  `Canon.BarNatan.Cut.exponent_add_holePairs`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram Sum

theorem stateSmoothing_castState {n : ℕ} {P Q : VirtualTangleDiagram n} (h : P = Q)
    (hP : P.IsPlanar) (hQ : Q.IsPlanar) (B : Finset (Fin P.numCrossings)) :
    stateSmoothing hP B = stateSmoothing hQ (castState h B) := by
  subst h
  rw [castState_self]

section Same

variable {d : ℕ} {k : Fin d → ℕ} {T T' T'' : ∀ i, VirtualTangleDiagram (k i)} {i₀ : Fin d}
  (hsame : ∀ i, i ≠ i₀ → T i = T' i) {R : Type} [CommRing R] (hT : ∀ i, (T i).IsPlanar)
  (hT' : ∀ i, (T' i).IsPlanar)

variable (R) in
/-- A piece that does not change, between equal states. -/
def sameEntry (B : ∀ i, Finset (Fin (T i).numCrossings))
    (B' : ∀ i, Finset (Fin (T' i).numCrossings)) (i : Fin d) :
    (⟨stateSmoothing (hT i) (B i)⟩ : UndottedCob R (k i)) ⟶ ⟨stateSmoothing (hT' i) (B' i)⟩ :=
  haveI := Classical.propDecidable (∃ h : T i = T' i, B' i = castState h (B i))
  if h : ∃ h : T i = T' i, B' i = castState h (B i) then
    eqToHom (congrArg UndottedCob.mk
      ((stateSmoothing_castState h.1 (hT i) (hT' i) (B i)).trans (by rw [← h.2])))
  else 0

theorem sameEntry_comp {hT'' : ∀ i, (T'' i).IsPlanar} {B : ∀ i, Finset (Fin (T i).numCrossings)}
    {B' : ∀ i, Finset (Fin (T' i).numCrossings)} {B'' : ∀ i, Finset (Fin (T'' i).numCrossings)}
    {i : Fin d} (h : T i = T' i) (hB : B' i = castState h (B i)) (h' : T' i = T'' i)
    (hB' : B'' i = castState h' (B' i)) :
    sameEntry R hT hT' B B' i ≫ sameEntry R hT' hT'' B' B'' i = sameEntry R hT hT'' B B'' i := by
  rw [sameEntry, dif_pos ⟨h, hB⟩, sameEntry, dif_pos ⟨h', hB'⟩, sameEntry, dif_pos ⟨h.trans h',
      by rw [hB', hB, castState, castState, castState, Finset.map_map]; rfl⟩, eqToHom_trans]

/-- The entry of the identity of an unchanged piece. -/
theorem homEntry_sameMap {i : Fin d} (h : T i = T' i)
    (B : ∀ i, Finset (Fin (T i).numCrossings)) (B' : ∀ i, Finset (Fin (T' i).numCrossings))
    (a : Σ s, (((T i).bracket R (hT i)).X s).ι) (b : Σ s, (((T' i).bracket R (hT' i)).X s).ι)
    (ha : summandState a = B i) (hb : summandState b = B' i) :
    HomologicalComplex.homEntry (sameMap T T' hT hT' i : (T i).bracket R (hT i) ⟶ _) a b =
      eqToHom (congrArg (fun X => (⟨stateSmoothing (hT i) X⟩ : UndottedCob R (k i))) ha) ≫
        sameEntry R hT hT' B B' i ≫
          eqToHom (congrArg (fun X => (⟨stateSmoothing (hT' i) X⟩ : UndottedCob R (k i))) hb).symm
      := by
  rw [sameMap, dif_pos h]
  revert ha hb a b
  revert B B'
  have key : ∀ {P Q : VirtualTangleDiagram (k i)} (h : P = Q) (hP : P.IsPlanar) (hQ : Q.IsPlanar)
      (hb : P.bracket R hP = Q.bracket R hQ) (a : Σ s, ((P.bracket R hP).X s).ι)
      (b : Σ s, ((Q.bracket R hQ).X s).ι),
      (summandState b ≠ castState h (summandState a) →
        HomologicalComplex.homEntry (eqToHom hb) a b = 0) ∧
      ∀ e : (⟨stateSmoothing hP (summandState a)⟩ : UndottedCob R (k i)) =
          ⟨stateSmoothing hQ (summandState b)⟩, summandState b = castState h (summandState a) →
        HomologicalComplex.homEntry (eqToHom hb) a b = eqToHom e := by
    intro P Q h hP hQ hb a b
    refine ⟨(homEntry_eqToHom h hP hQ hb a b).1, ?_⟩
    subst h
    intro e heq
    rw [castState_self] at heq
    obtain rfl : b = a := summandState_injective heq
    rw [show eqToHom hb = 𝟙 (P.bracket R hP) from eqToHom_refl _ _]
    exact (Functor.homEntry_id (K := fun _ : Fin 1 => P.bracket R hP) 0 b b).trans
      (Functor.identityEntry_self (K := fun _ : Fin 1 => P.bracket R hP) 0 b)
  intro B B' a b ha hb
  obtain ⟨h₁, h₂⟩ := key h (hT i) (hT' i) (by simp only [h]) a b
  by_cases hab : B' i = castState h (B i)
  · rw [sameEntry, dif_pos ⟨h, hab⟩, eqToHom_trans, eqToHom_trans]
    exact h₂ _ (by rw [ha, hb, hab])
  · rw [sameEntry, dif_neg (fun ⟨_, e⟩ => hab e), Limits.zero_comp, Limits.comp_zero]
    exact h₁ (by rwa [ha, hb])

end Same

namespace Cut

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0}
  {T T' T'' : ∀ i, VirtualTangleDiagram (k i)} {D D' D'' : VirtualTangleDiagram 0}
  {R : Type} [CommRing R] {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  {hT'' : ∀ i, (T'' i).IsPlanar}
  (c : Cut A T D) (c' : Cut A T' D') (c'' : Cut A T'' D'') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
  (hD'' : D''.IsPlanar) {i₀ : Fin d}

/-- A morphism between states of one piece as one between the states of the cut diagrams. -/
def slotEntry (B : ∀ i, Finset (Fin (T i).numCrossings))
    (B' : ∀ i, Finset (Fin (T' i).numCrossings))
    (u : (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT' i₀) (B' i₀)⟩) :
    (⟨stateSmoothing hD (c.state B)⟩ : UndottedCob R 0) ⟶ ⟨stateSmoothing hD' (c'.state B')⟩ :=
  (UndottedCob.relabelIso (c.circleEquiv hT hD B) (c.matching_eq hT hD B)).inv ≫
    (A.cobFunctor R).map (Function.update (sameEntry R hT hT' B B') i₀ u :
      (fun i => (⟨ArcCode.stateFamily c.pieces hT B i⟩ : UndottedCob R (k i))) ⟶
        fun i => ⟨ArcCode.stateFamily c'.pieces hT' B' i⟩) ≫
    (UndottedCob.relabelIso (c'.circleEquiv hT' hD' B') (c'.matching_eq hT' hD' B')).hom

theorem slotEntry_add (B : ∀ i, Finset (Fin (T i).numCrossings))
    (B' : ∀ i, Finset (Fin (T' i).numCrossings))
    (u u' : (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT' i₀) (B' i₀)⟩) :
    c.slotEntry c' hD hD' B B' (u + u') =
      c.slotEntry c' hD hD' B B' u + c.slotEntry c' hD hD' B B' u' := by
  unfold slotEntry
  refine (congrArg (fun v => _ ≫ v ≫ _) (A.cobFunctor_map_update_add _ _ _ _)).trans ?_
  exact (congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
      (Preadditive.comp_add _ _ _ _ _ _)

/-- Entries in one piece depend additively on the morphism there. -/
def slotEntryHom (B : ∀ i, Finset (Fin (T i).numCrossings))
    (B' : ∀ i, Finset (Fin (T' i).numCrossings)) :
    ((⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT' i₀) (B' i₀)⟩) →+
    ((⟨stateSmoothing hD (c.state B)⟩ : UndottedCob R 0) ⟶ ⟨stateSmoothing hD' (c'.state B')⟩) :=
  AddMonoidHom.mk' (c.slotEntry c' hD hD' B B') (c.slotEntry_add c' hD hD' B B')

theorem slotEntry_zero (B : ∀ i, Finset (Fin (T i).numCrossings))
    (B' : ∀ i, Finset (Fin (T' i).numCrossings)) :
    c.slotEntry c' hD hD' (i₀ := i₀) B B'
      (0 : (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
        ⟨stateSmoothing (hT' i₀) (B' i₀)⟩) = 0 :=
  map_zero (c.slotEntryHom c' hD hD' B B')

/-- Entries in one piece compose there. -/
theorem slotEntry_comp (h : ∀ i, i ≠ i₀ → T i = T' i) (h' : ∀ i, i ≠ i₀ → T' i = T'' i)
    {B : ∀ i, Finset (Fin (T i).numCrossings)} {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
    {B'' : ∀ i, Finset (Fin (T'' i).numCrossings)}
    (hB : ∀ i (hi : i ≠ i₀), B' i = castState (h i hi) (B i))
    (hB' : ∀ i (hi : i ≠ i₀), B'' i = castState (h' i hi) (B' i))
    (u : (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT' i₀) (B' i₀)⟩)
    (v : (⟨stateSmoothing (hT' i₀) (B' i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT'' i₀) (B'' i₀)⟩) :
    c.slotEntry c' hD hD' B B' u ≫ c'.slotEntry c'' hD' hD'' B' B'' v =
      c.slotEntry c'' hD hD'' B B'' (u ≫ v) := by
  unfold slotEntry
  have gen : ∀ {W₀ W₁ W₂ W₃ W₄ W₅ : UndottedCob R 0} (a : W₀ ⟶ W₁) (f : W₁ ⟶ W₂) (e : W₃ ≅ W₂)
      (g : W₂ ⟶ W₄) (b : W₄ ⟶ W₅),
      (a ≫ f ≫ e.inv) ≫ e.hom ≫ g ≫ b = a ≫ (f ≫ g) ≫ b := fun a f e g b => by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine (gen _ _ (UndottedCob.relabelIso (c'.circleEquiv hT' hD' B')
    (c'.matching_eq hT' hD' B')).symm _ _).trans ?_
  refine congrArg (fun w => _ ≫ w ≫ _) (((A.cobFunctor R).map_comp _ _).symm.trans
    (congrArg (A.cobFunctor R).map (funext fun i => ?_)))
  show Function.update (sameEntry R hT hT' B B') i₀ u i ≫
    Function.update (sameEntry R hT' hT'' B' B'') i₀ v i =
      Function.update (sameEntry R hT hT'' B B'') i₀ (u ≫ v) i
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [Function.update_self, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi]
    exact sameEntry_comp hT hT' (h i hi) (hB i hi) (h' i hi) (hB' i hi)

/-- The exponent of the sign of a cut at a state. -/
abbrev exponent (B : ∀ i, Finset (Fin (T i).numCrossings)) : ℕ :=
  ArcCode.stateWeight c.pieces (fun i => (T i).numNegative) B +
    invertedPairs c.renumber (A.joinedState c.pieces B)

/-- An entry of the map of two cuts, with its sign. -/
theorem map_entry_eq (f : ∀ i, (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i)) {r : ℤ}
    (x : TensorLayer R T hT r) (y : TensorLayer R T' hT' r) :
    (c.map c' hD hD' f).f r (c.layerEquiv hT r x) (c'.layerEquiv hT' r y) =
      ((-1) ^ (c.exponent (fun i => summandState (x.1 i)) +
          c'.exponent fun i => summandState (y.1 i)) : R) •
        ((UndottedCob.relabelIso (c.circleEquiv hT hD fun i => summandState (x.1 i))
          (c.matching_eq hT hD fun i => summandState (x.1 i))).inv ≫
        Functor.mapEntry (A.cobFunctor R) (fun i => (T i).bracket R (hT i))
          (fun i => (T' i).bracket R (hT' i)) f x.1 y.1 ≫
        (UndottedCob.relabelIso (c'.circleEquiv hT' hD' fun i => summandState (y.1 i))
          (c'.matching_eq hT' hD' fun i => summandState (y.1 i))).hom) := by
  obtain ⟨-, hm0⟩ := c.exists_iso_inv_entry (R := R) hT hD r x
  refine (entry_comp_comp ((c.iso hT hD R).inv.f r) (((A.cobFunctor R).tensorMap f).f r)
    ((c'.iso hT' hD' R).hom.f r) (c.layerEquiv hT r x) x y (c'.layerEquiv hT' r y) hm0 fun z hz =>
      c'.iso_entry_eq_zero hT' hD' fun e => hz ((c'.layerEquiv hT' r).injective e).symm).trans ?_
  have hm : (c.iso hT hD R).inv.f r (c.layerEquiv hT r x) x =
      ((-1) ^ c.exponent (fun i => summandState (x.1 i)) : R) •
        (UndottedCob.relabelIso (c.circleEquiv hT hD fun i => summandState (x.1 i))
          (c.matching_eq hT hD fun i => summandState (x.1 i))).inv :=
    (c.iso_inv_entry hT hD r x).trans (c.summandIso_inv hT hD _)
  have hm' : (c'.iso hT' hD' R).hom.f r y (c'.layerEquiv hT' r y) =
      ((-1) ^ c'.exponent (fun i => summandState (y.1 i)) : R) •
        (UndottedCob.relabelIso (c'.circleEquiv hT' hD' fun i => summandState (y.1 i))
          (c'.matching_eq hT' hD' fun i => summandState (y.1 i))).hom :=
    (c'.iso_entry_eq hT' hD' r y).trans (c'.summandIso_hom hT' hD' _)
  refine (congrArg₂ (fun u w => u ≫ _ ≫ w) hm hm').trans ?_
  refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
  refine (congrArg (_ • ·) ((congrArg (_ ≫ ·) (Linear.comp_smul _ _ _ _ _ _)).trans
    (Linear.comp_smul _ _ _ _ _ _))).trans ?_
  rw [smul_smul, ← pow_add]
  rfl

/-- An entry of a map in one piece is the entry there, with the signs of the two cuts. -/
theorem map_slot_entry (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (E : (T i₀).bracket R (hT i₀) ⟶ (T' i₀).bracket R (hT' i₀)) {r : ℤ}
    (x : TensorLayer R T hT r) (y : TensorLayer R T' hT' r) :
    (c.map c' hD hD' (slotFamily i₀ E)).f r (c.layerEquiv hT r x) (c'.layerEquiv hT' r y) =
      ((-1) ^ (c.exponent (fun i => summandState (x.1 i)) +
          c'.exponent fun i => summandState (y.1 i)) : R) •
        c.slotEntry c' hD hD' (fun i => summandState (x.1 i)) (fun i => summandState (y.1 i))
          (HomologicalComplex.homEntry E (x.1 i₀) (y.1 i₀)) := by
  refine (c.map_entry_eq c' hD hD' (slotFamily i₀ E) x y).trans
    (congrArg (_ • ·) (congrArg (fun w => _ ≫ w ≫ _)
      (congrArg (A.cobFunctor R).map (funext fun i => ?_))))
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [slotFamily_self]
    exact (Function.update_self (β := fun j => (⟨stateSmoothing (hT j) (summandState (x.1 j))⟩ :
      UndottedCob R (k j)) ⟶ ⟨stateSmoothing (hT' j) (summandState (y.1 j))⟩) _ _ _).symm
  · rw [slotFamily_of_ne hi]
    refine ((homEntry_sameMap hT hT' (hsame i hi) (fun i => summandState (x.1 i))
        (fun i => summandState (y.1 i)) _ _ rfl rfl).trans
      ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
    exact (Function.update_of_ne (β := fun j => (⟨stateSmoothing (hT j) (summandState (x.1 j))⟩ :
      UndottedCob R (k j)) ⟶ ⟨stateSmoothing (hT' j) (summandState (y.1 j))⟩) hi _ _).symm

/-- Where the pieces are given by cobordisms, an entry in one piece is the filled cobordism. -/
theorem exists_slotEntry_fill (B : ∀ i, Finset (Fin (T i).numCrossings))
    (B' : ∀ i, Finset (Fin (T' i).numCrossings))
    (F : ∀ i, Cobordism (ArcCode.stateFamily c.pieces hT B i)
      (ArcCode.stateFamily c'.pieces hT' B' i))
    (hF : ∀ i, (F i).IsUndotted)
    (h : ∀ i, i ≠ i₀ → sameEntry R hT hT' B B' i = UndottedCob.ofCobordism (F i) (hF i)) :
    ∃ (G : Cobordism (stateSmoothing hD (c.state B)) (stateSmoothing hD' (c'.state B')))
      (hG : G.IsUndotted),
      G.components = (A.fillCobordism F).components.map (ComponentData.map
          (atomMap (S := stateSmoothing hD (c.state B)) (T := stateSmoothing hD' (c'.state B'))
            (c.circleEquiv hT hD B) (c'.circleEquiv hT' hD' B') id)) ∧
      c.slotEntry c' hD hD' (i₀ := i₀) B B'
          (UndottedCob.ofCobordism (k := R) (F i₀) (hF i₀) :
            (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
              ⟨stateSmoothing (hT' i₀) (B' i₀)⟩) =
        UndottedCob.ofCobordism G hG := by
  refine ⟨((Cobordism.relabel (c.circleEquiv hT hD B).symm (c.matching_eq hT hD B).symm).comp
      (A.fillCobordism F)).comp (Cobordism.relabel (c'.circleEquiv hT' hD' B')
        (c'.matching_eq hT' hD' B')),
    ((UndottedCob.isUndotted_relabel _ _).comp (A.isUndotted_fillCobordism hF)).comp
      (UndottedCob.isUndotted_relabel _ _), ?_, ?_⟩
  · rw [ArcCode.comp_relabel_components, Cobordism.relabel_comp_components, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with a | a | a <;> rfl
  · unfold slotEntry
    have hfam : Function.update (sameEntry R hT hT' B B') i₀
        (UndottedCob.ofCobordism (F i₀) (hF i₀)) =
          fun i => UndottedCob.ofCobordism (F i) (hF i) := funext fun i => by
      rcases eq_or_ne i i₀ with rfl | hi
      · exact Function.update_self ..
      · rw [Function.update_of_ne hi]
        exact h i hi
    refine (congrArg (fun u => _ ≫ u ≫ _) ((congrArg (A.cobFunctor R).map hfam).trans
      (A.cobFunctor_map_ofCobordism F hF))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (UndottedCob.ofCobordism_comp _ _
      (UndottedCob.isUndotted_relabel _ _) (A.isUndotted_fillCobordism hF))).trans ?_
    exact UndottedCob.ofCobordism_comp _ _ _ (UndottedCob.isUndotted_relabel _ _)

section Parity

/-- The pairs of crossings of a state at the hole that the cut puts in the other order. -/
def holePairs (i₀ : Fin d) (S : Finset (Fin (T i₀).numCrossings)) : ℕ :=
  ∑ z ∈ S, ∑ u ∈ S, if z < u ∧ c.crossing ⟨i₀, u⟩ < c.crossing ⟨i₀, z⟩ then 1 else 0

/-- The inverted pairs of a state of the pieces, counted piece by piece. -/
theorem invertedPairs_eq_sum (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    invertedPairs c.renumber (A.joinedState c.pieces B) =
      ∑ i, ∑ z ∈ B i, ∑ j, ∑ u ∈ B j,
        if A.fillCrossing c.pieces ⟨i, z⟩ < A.fillCrossing c.pieces ⟨j, u⟩ ∧
          c.crossing ⟨j, u⟩ < c.crossing ⟨i, z⟩ then 1 else 0 := by
  rw [invertedPairs, Finset.card_filter, Finset.sum_product, ArcCode.joinedState, Finset.sum_map,
    Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_map, Finset.sum_sigma]
  simp [renumber]

/-- If the crossings at the hole come last and the others keep their order, corresponding states
of equal numbers of crossings have signs that differ by the order of the crossings at the hole. -/
theorem exponent_add_holePairs (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (hneg : (T' i₀).numNegative = (T i₀).numNegative)
    {old : Fin D.numCrossings → Fin D'.numCrossings} (hmono : StrictMono old)
    (hold : ∀ i (h : i ≠ i₀) x, old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
      finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
    (hlast : ∀ i, i ≠ i₀ → ∀ x z, c.crossing ⟨i, x⟩ < c.crossing ⟨i₀, z⟩)
    (hlast' : ∀ i, i ≠ i₀ → ∀ x z, c'.crossing ⟨i, x⟩ < c'.crossing ⟨i₀, z⟩)
    {B : ∀ i, Finset (Fin (T i).numCrossings)} {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
    (hB : ∀ i (h : i ≠ i₀), B' i = castState (hsame i h) (B i))
    (hcard : (B' i₀).card = (B i₀).card) :
    c'.exponent B' + c.holePairs i₀ (B i₀) = c.exponent B + c'.holePairs i₀ (B' i₀) := by
  have hcards : ∀ i, (B' i).card = (B i).card := fun i => by
    rcases eq_or_ne i i₀ with rfl | h
    · exact hcard
    · rw [hB i h, castState, Finset.card_map]
  have hnegs : ∀ i, (T' i).numNegative = (T i).numNegative := fun i => by
    rcases eq_or_ne i i₀ with rfl | h
    · exact hneg
    · exact congrArg (fun P : VirtualTangleDiagram (k i) => P.numNegative) (hsame i h).symm
  have hw : ArcCode.stateWeight c'.pieces (fun i => (T' i).numNegative) B' =
      ArcCode.stateWeight c.pieces (fun i => (T i).numNegative) B :=
    Finset.sum_congr rfl fun i _ => by simp only [hcards, hnegs]
  suffices invertedPairs c'.renumber (A.joinedState c'.pieces B') + c.holePairs i₀ (B i₀) =
      invertedPairs c.renumber (A.joinedState c.pieces B) + c'.holePairs i₀ (B' i₀) by
    unfold exponent
    omega
  let F : Fin d × Fin d → ℕ := fun p => ∑ z ∈ B p.1, ∑ u ∈ B p.2,
    if A.fillCrossing c.pieces ⟨p.1, z⟩ < A.fillCrossing c.pieces ⟨p.2, u⟩ ∧
      c.crossing ⟨p.2, u⟩ < c.crossing ⟨p.1, z⟩ then 1 else 0
  let F' : Fin d × Fin d → ℕ := fun p => ∑ z ∈ B' p.1, ∑ u ∈ B' p.2,
    if A.fillCrossing c'.pieces ⟨p.1, z⟩ < A.fillCrossing c'.pieces ⟨p.2, u⟩ ∧
      c'.crossing ⟨p.2, u⟩ < c'.crossing ⟨p.1, z⟩ then 1 else 0
  have hsum : invertedPairs c.renumber (A.joinedState c.pieces B) = ∑ p, F p := by
    rw [c.invertedPairs_eq_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hsum' : invertedPairs c'.renumber (A.joinedState c'.pieces B') = ∑ p, F' p := by
    rw [c'.invertedPairs_eq_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hin : F (i₀, i₀) = c.holePairs i₀ (B i₀) ∧ F' (i₀, i₀) = c'.holePairs i₀ (B' i₀) := by
    constructor <;>
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by
        simp [A.fillCrossing_lt_iff]
  have hout : ∀ p, p ≠ (i₀, i₀) → F' p = F p := by
    rintro ⟨i, j⟩ hp
    simp only [F, F']
    rcases eq_or_ne i i₀ with rfl | hi
    · have hj : j ≠ i := fun e => hp (by rw [e])
      rw [Finset.sum_comm, Finset.sum_comm (s := B i), hB j hj, castState, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [A.fillCrossing_lt_iff, hj.symm, IsEmpty.exists_iff, or_false,
        hlast j hj u, hlast' j hj _, and_true, Finset.sum_const, hcard]
    rcases eq_or_ne j i₀ with rfl | hj
    · rw [hB i hi, castState, Finset.sum_map]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [A.fillCrossing_lt_iff, hi, IsEmpty.exists_iff, or_false,
        (hlast i hi z _).not_gt, (hlast' i hi _ _).not_gt, and_false, if_false,
            Finset.sum_const_zero]
    rw [hB i hi, hB j hj, castState, castState, Finset.sum_map]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => if_congr (and_congr ?_ ?_) rfl rfl
    · rw [A.fillCrossing_lt_iff, A.fillCrossing_lt_iff]
      refine or_congr Iff.rfl ⟨?_, ?_⟩ <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
    · exact (by rw [← hold j hj, ← hold i hi]; exact hmono.lt_iff_lt :
        c'.crossing ⟨j, _⟩ < c'.crossing ⟨i, _⟩ ↔ c.crossing ⟨j, u⟩ < c.crossing ⟨i, z⟩)
  rw [hsum, hsum', ← hin.1, ← hin.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀, i₀)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀, i₀)),
    Finset.sum_congr rfl fun p hp => hout p (Finset.ne_of_mem_erase hp)]
  ring

end Parity

end Cut

end Canon.BarNatan

end
