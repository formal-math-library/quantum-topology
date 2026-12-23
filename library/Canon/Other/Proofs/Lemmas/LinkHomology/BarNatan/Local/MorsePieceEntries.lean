import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveStates
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorsePieceSurface

/-!
# A surface in every state through cuts

Two diagrams with the same crossings in the same order are cut along one arc diagram into pieces
that agree outside one hole, where neither has a crossing. A chain map that in every state is the
surface of some linked points is then the map of the cuts given by one surface in that hole and
identities outside, with no sign, as soon as linked points are read by common points outside the
hole and not more circles are left unlinked than the degree of that surface allows.

## Main results

* `Canon.BarNatan.Cut.exponent_moveState`: the two cuts sign corresponding states alike;
* `Canon.BarNatan.Cut.eq_map_slot_of_pointSurface`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram Sum

/-- Unchanged points of equal pieces are read back. -/
theorem castSpot_castSpot_symm {n : ℕ} {P Q : VirtualTangleDiagram n} (h : P = Q) (w : P.Spot) :
    castSpot h (castSpot h.symm w) = w := by
  subst h
  rfl

/-- A renaming cylinder joins each component to its image and has no closed component. -/
theorem exists_component_relabel {n : ℕ} {S T : Smoothing n} (θ : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) :
    (∀ κ, ∃ p ∈ (Cobordism.relabel θ hm).components, ∃ u v, Quot.mk _ u = κ ∧
      Quot.mk _ v = Smoothing.Component.map θ hm κ ∧
        Sum.map id inr u ∈ p.boundary ∧ inr v ∈ p.boundary) ∧
      ∀ p ∈ (Cobordism.relabel θ hm).components, p.boundary.Nonempty := by
  constructor
  · intro κ
    induction κ using Quot.ind with
    | mk u =>
      rcases u with C | o
      · refine ⟨(Cobordism.cylinder C).map (atomMap (S := S) (T := T) id θ id), ?_, inl C,
          inl (θ C), rfl, rfl, Finset.mem_image.2 ⟨inl C, by simp [Cobordism.cylinder], rfl⟩,
          Finset.mem_image.2 ⟨inr (inl C), by simp [Cobordism.cylinder], rfl⟩⟩
        rw [Cobordism.relabel_components]
        exact Multiset.mem_map_of_mem _ (Multiset.mem_add.2
          (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ_val C))))
      · obtain ⟨p, hp, ho⟩ :=
          (Cobordism.relabel θ hm).exists_mem_component (inr (inr o))
        exact ⟨p, hp, inr o, inr o, rfl, rfl, ho, ho⟩
  · intro p hp
    rw [Cobordism.relabel_components] at hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    refine (Finset.Nonempty.image ?_ _)
    rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
    · exact ⟨inl a, by simp [Cobordism.cylinder]⟩
    · exact ⟨inr (inr a), by simp [Cobordism.curtain]⟩

namespace Cut

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {i₀ : Fin d} (hsame : ∀ i, i ≠ i₀ → T i = T' i) [IsEmpty (Fin (T i₀).numCrossings)]
  [IsEmpty (Fin (T' i₀).numCrossings)]

section

variable {D D' : VirtualTangleDiagram 0} (c : Cut A T D) (c' : Cut A T' D')
  {old : Fin D.numCrossings → Fin D'.numCrossings} (hmono : StrictMono old)
  (hold : ∀ i (h : i ≠ i₀) x, old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
    finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)

omit [IsEmpty (Fin (T' i₀).numCrossings)] in
include hsame hold in
theorem state_moveState_empty (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    c'.state (moveState hsame B ∅) = (c.state B).image old := by
  rw [c.state_moveState hsame c' hold B ∅, Finset.image_empty, Finset.union_empty]

include hsame hmono hold in
/-- Corresponding states of the two cuts have the same sign. -/
theorem exponent_moveState (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    ArcCode.stateWeight c'.pieces (fun i => (T' i).numNegative) (moveState hsame B ∅) +
        invertedPairs c'.renumber (A.joinedState c'.pieces (moveState hsame B ∅)) =
      ArcCode.stateWeight c.pieces (fun i => (T i).numNegative) B +
        invertedPairs c.renumber (A.joinedState c.pieces B) := by
  have hneg : ∀ i, (T' i).numNegative = (T i).numNegative := fun i => by
    rcases eq_or_ne i i₀ with rfl | h
    · simp only [VirtualTangleDiagram.numNegative]
      rw [Finset.eq_empty_of_isEmpty (Finset.filter _ _),
        Finset.eq_empty_of_isEmpty (Finset.filter _ _)]
      rfl
    · exact congrArg (fun P : VirtualTangleDiagram (k i) => P.numNegative) (hsame i h).symm
  congr 1
  · refine Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) ?_
      (Finset.sum_congr rfl fun j _ => hneg j)
    rcases eq_or_ne i i₀ with rfl | h
    · rw [Finset.eq_empty_of_isEmpty (B i), moveState_self]
      rfl
    · rw [moveState_of_ne hsame B _ h, castState, Finset.card_map]
  -- the crossings of the two fillings correspond in their order
  let g : Fin (A.fill c.pieces).numCrossings → Fin (A.fill c'.pieces).numCrossings :=
    fun z => c'.renumber.symm (old (c.renumber z))
  have hg : ∀ i (h : i ≠ i₀) x, g (A.fillCrossing c.pieces ⟨i, x⟩) =
      A.fillCrossing c'.pieces ⟨i, finCongr
        (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩ :=
    fun i h x => by
      refine c'.renumber.symm_apply_eq.2 ?_
      simp only [renumber, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hold i h x
  have hlt : ∀ z w, (g z < g w ↔ z < w) ∧ (c'.renumber (g z) < c'.renumber (g w) ↔
      c.renumber z < c.renumber w) := by
    intro z w
    refine ⟨?_, by simp only [g, Equiv.apply_symm_apply]; exact hmono.lt_iff_lt⟩
    obtain ⟨⟨i, x⟩, rfl⟩ := (A.fillCrossing c.pieces).surjective z
    obtain ⟨⟨j, y⟩, rfl⟩ := (A.fillCrossing c.pieces).surjective w
    have hi : i ≠ i₀ := fun h => by subst h; exact isEmptyElim x
    have hj : j ≠ i₀ := fun h => by subst h; exact isEmptyElim y
    rw [hg i hi, hg j hj, A.fillCrossing_lt_iff, A.fillCrossing_lt_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩ <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  have hginj : Function.Injective g :=
    c'.renumber.symm.injective.comp (hmono.injective.comp c.renumber.injective)
  have hjoin : A.joinedState c'.pieces (moveState hsame B ∅) =
      (A.joinedState c.pieces B).map ⟨g, hginj⟩ := by
    refine Finset.map_injective c'.renumber.toEmbedding ?_
    show c'.state (moveState hsame B ∅) = _
    rw [state_moveState_empty hsame c c' hold, Finset.map_map, state, Finset.map_eq_image,
      Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun z _ => (c'.renumber.apply_symm_apply _).symm
  unfold invertedPairs
  rw [hjoin]
  refine (Finset.card_bij (fun z _ => (g z.1, g z.2)) (fun z hz => ?_)
    (fun z _ w _ e => Prod.ext (hginj (Prod.mk.inj e).1) (hginj (Prod.mk.inj e).2))
    fun z hz => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_product] at hz ⊢
    exact ⟨⟨Finset.mem_map_of_mem _ hz.1.1, Finset.mem_map_of_mem _ hz.1.2⟩,
      (hlt _ _).1.2 hz.2.1, (hlt _ _).2.2 hz.2.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hz
    obtain ⟨⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩, h₁, h₂⟩ := hz
    obtain ⟨z₁, z₂⟩ := z
    simp only at eu ev h₁ h₂
    subst eu ev
    exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩,
      (hlt u v).1.1 h₁, (hlt v u).2.1 h₂⟩, rfl⟩

variable (hT : ∀ i, (T i).IsPlanar) (hD : D.IsPlanar) {R : Type} [CommRing R]

/-- The entries of the inverse of a cut are the inverse signed cylinders. -/
theorem iso_inv_entry (r : ℤ) (x : TensorLayer R T hT r) :
    (c.iso hT hD R).inv.f r (c.layerEquiv hT r x) x =
      (c.summandIso hT hD R fun i => summandState (x.1 i)).inv := by
  have h := congrFun (congrFun (HomologicalComplex.congr_hom (c.iso hT hD R).hom_inv_id r) x) x
  rw [HomologicalComplex.id_f] at h
  have key : (c.summandIso hT hD R fun i => summandState (x.1 i)).hom ≫
      (c.iso hT hD R).inv.f r (c.layerEquiv hT r x) x =
        (𝟙 (((A.cobFunctor R).tensorComplex fun i => (T i).bracket R (hT i)).X r) : _ ⟶ _) x x :=
    (congrArg (· ≫ _) (c.iso_entry_eq hT hD r x).symm).trans ((entry_comp
      ((c.iso hT hD R).hom.f r) ((c.iso hT hD R).inv.f r) x (c.layerEquiv hT r x) x fun z hz =>
        c.iso_entry_eq_zero hT hD hz).symm.trans h)
  exact ((Iso.eq_inv_comp _).2 (key.trans (Mat_.id_apply_self _ _))).trans (Category.comp_id _)

/-- The inverse signed cylinder. -/
theorem summandIso_inv (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    (c.summandIso hT hD R B).inv = ((-1) ^ (ArcCode.stateWeight c.pieces
        (fun i => (T i).numNegative) B + invertedPairs c.renumber (A.joinedState c.pieces B)) : R) •
      (UndottedCob.relabelIso (c.circleEquiv hT hD B) (c.matching_eq hT hD B)).inv :=
  congrArg Iso.inv (Iso.ext (c.summandIso_hom hT hD B) :
    c.summandIso hT hD R B = UndottedCob.signedIso _ _)

end

section Surface

variable {D D' : LinkDiagram} (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))

/-- The points outside the hole of the move, as points of the first filling. -/
abbrev outsideSpot :
    (A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀}) → A.FillSpot fun i => (c.pieces i).Spot :=
  Sum.map (Sum.map (fun p => ⟨p.1, p.2.1⟩) id) id

/-- The points outside the hole of the move, as points of the second filling. -/
abbrev outsideSpot' :
    (A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀}) → A.FillSpot fun i => (c'.pieces i).Spot :=
  Sum.map (Sum.map (fun p => ⟨p.1, castSpot (hsame p.1 p.2.2).symm p.2.1⟩) id) id

variable {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  {old : Fin D.numCrossings → Fin D'.numCrossings} (hmono : StrictMono old)
  (hold : ∀ i (h : i ≠ i₀) x, old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
    finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)

/-- Linked points are read by common points outside the hole. -/
abbrev ReadOutside (B : ∀ i, Finset (Fin (T i).numCrossings))
    (p : LinkHomology.MarkedPoint D.toUnorientedDiagram)
    (q : LinkHomology.MarkedPoint D'.toUnorientedDiagram) : Prop :=
  ∃ s : A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀},
    ArcCode.fillCircle c.pieces hT A B (c.outsideSpot s) =
        ArcCode.fillCircle c.pieces hT A B (c.closedPoint p) ∧
      ArcCode.fillCircle c'.pieces hT' A (moveState hsame B ∅) (outsideSpot' hsame c' s) =
        ArcCode.fillCircle c'.pieces hT' A (moveState hsame B ∅) (c'.closedPoint q)

variable {e : ℤ} (g : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀))
  (hg : ∀ (a : Σ s, (((T i₀).bracket ℤ (hT i₀)).X s).ι)
      (b : Σ s, (((T' i₀).bracket ℤ (hT' i₀)).X s).ι), a.1 = b.1 →
    ∃ (F : Cobordism (stateSmoothing (hT i₀) (summandState a))
        (stateSmoothing (hT' i₀) (summandState b))) (hF : F.IsUndotted),
      F.degree = e ∧ (∀ p ∈ F.components, p.boundary.Nonempty) ∧
        HomologicalComplex.homEntry g a b = UndottedCob.ofCobordism F hF)
  {link : LinkHomology.MarkedPoint D.toUnorientedDiagram →
    LinkHomology.MarkedPoint D'.toUnorientedDiagram → Prop}
  (hlink : ∀ B p q, link p q → ReadOutside hsame c c' (hT := hT) (hT' := hT') B p q)
  (hU : ∀ S S', S' = S.image old →
    ∃ U : Finset (Atom (stateSmoothing hD S) (stateSmoothing hD' S')), (U.card : ℤ) ≤ e + 1 ∧
      ∀ a, a ∉ U → ∃ p q, link p q ∧ (a = inl (closedCircleOf hD S p) ∨
        a = inr (inl (closedCircleOf hD' S' q))))

include hmono hold hg hlink hU in
/-- **A surface in every state through cuts.** The chain map is the map of the cuts given by the
surface in the hole and identities outside. -/
theorem eq_map_slot_of_pointSurface {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hφ : ∀ r B B', LinkHomology.chainEntry ℤ hD hD' φ r B B' =
      if LinkHomology.layerState B' = (LinkHomology.layerState B).image old then
        LinkHomology.pointSurface ℤ hD hD' (LinkHomology.layerState B) (LinkHomology.layerState B')
          link
      else 0) : φ = c.map c' hD hD' (slotFamily i₀ g) := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun X Y => ?_
  obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective X
  obtain ⟨y, rfl⟩ := (c'.layerEquiv (R := ℤ) hT' r).surjective Y
  set B := fun i => summandState (x.1 i)
  refine (hφ r _ _).trans ?_
  -- the map of the cuts, entry by entry
  have hmap : (c.map c' hD hD' (slotFamily i₀ g)).f r (c.layerEquiv hT r x)
      (c'.layerEquiv hT' r y) = (c.summandIso hT hD ℤ B).inv ≫
        Functor.mapEntry (A.cobFunctor ℤ) (fun i => (T i).bracket ℤ (hT i))
          (fun i => (T' i).bracket ℤ (hT' i)) (slotFamily i₀ g) x.1 y.1 ≫
        (c'.summandIso hT' hD' ℤ fun i => summandState (y.1 i)).hom := by
    refine (entry_comp_comp ((c.iso hT hD ℤ).inv.f r)
      (((A.cobFunctor ℤ).tensorMap (slotFamily i₀ g)).f r) ((c'.iso hT' hD' ℤ).hom.f r)
      (c.layerEquiv hT r x) x y (c'.layerEquiv hT' r y) (c.exists_iso_inv_entry hT hD r x).2
      fun z hz => c'.iso_entry_eq_zero hT' hD' fun e =>
        hz ((c'.layerEquiv hT' r).injective e).symm).trans ?_
    exact congrArg₂ (fun u w => u ≫ _ ≫ w) (c.iso_inv_entry hT hD r x)
      (c'.iso_entry_eq hT' hD' r y)
  refine Eq.trans ?_ hmap.symm
  have hcast : ∀ i (h : i ≠ i₀), slotFamily i₀ g i =
      eqToHom (show (T i).bracket ℤ (hT i) = (T' i).bracket ℤ (hT' i) by simp only [hsame i h]) :=
    fun i h => (slotFamily_of_ne h g).trans (dif_pos (hsame i h))
  by_cases hy : (fun i => summandState (y.1 i)) = moveState hsame B ∅
  swap
  · rw [if_neg]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      have hi₀ : i ≠ i₀ := fun h => by
        subst h
        exact hi ((Finset.eq_empty_of_isEmpty (summandState (y.1 i))).trans
          (moveState_self hsame B ∅).symm)
      rw [moveState_of_ne hsame B ∅ hi₀] at hi
      have h0 : Functor.mapEntry (A.cobFunctor ℤ) (fun i => (T i).bracket ℤ (hT i))
          (fun i => (T' i).bracket ℤ (hT' i)) (slotFamily i₀ g) x.1 y.1 = 0 := by
        refine Functor.map_eq_zero_of_coord _ i ?_
        rw [hcast i hi₀]
        exact (homEntry_eqToHom (hsame i hi₀) (hT i) (hT' i) _ (x.1 i) (y.1 i)).1 hi
      exact (((congrArg (fun u => _ ≫ u ≫ _) h0).trans
        ((congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero))).symm
    · intro h
      refine hy (A.joinedState_injective c'.pieces (Finset.map_injective _ (?_ :
        c'.state _ = c'.state _)))
      exact h.trans (state_moveState_empty hsame c c' hold B).symm
  -- the family of surfaces in the holes
  have hyi : ∀ i (h : i ≠ i₀), summandState (y.1 i) = castState (hsame i h) (B i) := fun i h =>
    (congrFun hy i).trans (moveState_of_ne hsame B ∅ h)
  have hdeg₀ : (x.1 i₀).1 = (y.1 i₀).1 := by
    rw [← summandState_degree (x.1 i₀), ← summandState_degree (y.1 i₀)]
    simp [Finset.eq_empty_of_isEmpty (summandState (x.1 i₀)),
      Finset.eq_empty_of_isEmpty (summandState (y.1 i₀)), VirtualTangleDiagram.numNegative]
  have hF : ∀ i, ∃ (F : Cobordism (ArcCode.stateFamily c.pieces hT B i)
      (ArcCode.stateFamily c'.pieces hT' (fun j => summandState (y.1 j)) i)) (hF : F.IsUndotted),
      F.degree = (if i = i₀ then e else 0) ∧ (∀ p ∈ F.components, p.boundary.Nonempty) ∧
      (∀ h : i ≠ i₀, ∀ w : (T i).Spot, ∃ p ∈ F.components, ∃ u v,
        Quot.mk _ u = stateComponent (hT i) (B i) w ∧
        Quot.mk _ v = stateComponent (hT' i) (summandState (y.1 i)) (castSpot (hsame i h).symm w) ∧
        Sum.map id inr u ∈ p.boundary ∧ inr v ∈ p.boundary) ∧
      HomologicalComplex.homEntry (slotFamily i₀ g i) (x.1 i) (y.1 i) =
        UndottedCob.ofCobordism F hF := by
    intro i
    rcases eq_or_ne i i₀ with rfl | h
    · obtain ⟨F, hF, hd, hne, he⟩ := hg (x.1 i) (y.1 i) hdeg₀
      refine ⟨F, hF, by rw [if_pos rfl, hd], hne, fun h => absurd rfl h, ?_⟩
      rw [slotFamily_self]
      exact he
    · obtain ⟨θ, hm, hπ, he⟩ := (homEntry_eqToHom (hsame i h) (hT i) (hT' i)
        (show (T i).bracket ℤ (hT i) = (T' i).bracket ℤ (hT' i) by simp only [hsame i h])
        (x.1 i) (y.1 i)).2 (hyi i h)
      refine ⟨Cobordism.relabel θ hm, UndottedCob.isUndotted_relabel θ hm,
        by rw [if_neg h, Cobordism.degree_relabel], (exists_component_relabel θ hm).2,
        fun h' w => ?_, by rw [hcast i h]; exact he.1⟩
      obtain ⟨p, hp, u, v, hu, hv, hup, hvp⟩ :=
        (exists_component_relabel θ hm).1 (stateComponent (hT i) (B i) w)
      refine ⟨p, hp, u, v, hu, hv.trans ?_, hup, hvp⟩
      have := hπ (castSpot (hsame i h').symm w)
      rwa [castSpot_castSpot_symm] at this
  choose F hFu hFd hFne hFkeep hFe using hF
  rw [if_pos (by
    show c'.state _ = (c.state B).image old
    rw [hy]
    exact state_moveState_empty hsame c c' hold B)]
  -- the signs cancel
  have hfill := ((congrArg (A.cobFunctor ℤ).map (funext hFe)).trans
    (A.cobFunctor_map_ofCobordism F hFu))
  refine Eq.trans ?_ (congrArg (fun u => _ ≫ u ≫ _) hfill).symm
  rw [c.summandIso_inv hT hD, c'.summandIso_hom hT' hD']
  have hexp : ArcCode.stateWeight c'.pieces (fun i => (T' i).numNegative)
        (fun i => summandState (y.1 i)) +
      invertedPairs c'.renumber (A.joinedState c'.pieces fun i => summandState (y.1 i)) =
      ArcCode.stateWeight c.pieces (fun i => (T i).numNegative) B +
        invertedPairs c.renumber (A.joinedState c.pieces B) := by
    rw [hy]
    exact exponent_moveState hsame c c' hmono hold B
  rw [hexp]
  have hsign : ∀ {W X Y Z : UndottedCob ℤ 0} (u : W ⟶ X) (v : X ⟶ Y) (w : Y ⟶ Z) (n : ℕ),
      (((-1) ^ n : ℤ) • u) ≫ v ≫ (((-1) ^ n : ℤ) • w) = (u ≫ v) ≫ w := fun u v w n => by
    rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨n, rfl⟩, one_smul, Category.assoc]
  refine Eq.trans ?_ (hsign _ _ _ _).symm
  refine Eq.trans ?_ ((congrArg (· ≫ _) (UndottedCob.ofCobordism_comp _ _
    (UndottedCob.isUndotted_relabel _ _) (A.isUndotted_fillCobordism hFu))).trans
      (UndottedCob.ofCobordism_comp _ _ _ (UndottedCob.isUndotted_relabel _ _))).symm
  refine LinkHomology.pointSurface_eq_ofCobordism ℤ hD hD' _ _ ?_
  -- the surface is known from its links and its degree
  set G := ((Cobordism.relabel (c.circleEquiv hT hD B).symm (c.matching_eq hT hD B).symm).comp
      (A.fillCobordism F)).comp
    (Cobordism.relabel (c'.circleEquiv hT' hD' fun i => summandState (y.1 i))
      (c'.matching_eq hT' hD' fun i => summandState (y.1 i)))
  have hG : G.components = (A.fillCobordism F).components.map (ComponentData.map
      (atomMap (S := stateSmoothing hD (c.state B))
        (T := stateSmoothing hD' (c'.state fun i => summandState (y.1 i)))
        (c.circleEquiv hT hD B) (c'.circleEquiv hT' hD' fun i => summandState (y.1 i)) id)) := by
    rw [ArcCode.comp_relabel_components, Cobordism.relabel_comp_components, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with a | a | a <;> rfl
  obtain ⟨U, hUc, hUl⟩ := hU (c.state B) (c'.state fun i => summandState (y.1 i)) (by
    rw [hy]; exact state_moveState_empty hsame c c' hold B)
  refine Cobordism.spanned_components_eq_of_degree G (((UndottedCob.isUndotted_relabel _ _).comp
    (A.isUndotted_fillCobordism hFu)).comp (UndottedCob.isUndotted_relabel _ _)) (fun p hp => ?_)
    _ _ (fun a => ?_) ?_ U (fun a ha => ?_) ?_
  · rw [hG] at hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact (A.nonempty_of_mem_fillCobordism F hFne hq).image _
  · rcases a with a | a | a
    · rfl
    · rfl
    · exact a.elim0
  · rintro _ _ ⟨p, q, hpq, rfl, rfl⟩
    obtain ⟨s, hs, hs'⟩ := hlink B p q hpq
    obtain ⟨K, hK, h₁, h₂⟩ := A.sameComponent_fillCircle F
      (fun i (w : {_w : (T i).Spot // i ≠ i₀}) => stateComponent (hT i) (B i) w.1)
      (fun i w => stateComponent (hT' i) (summandState (y.1 i)) (castSpot (hsame i w.2).symm w.1))
      (fun i w => hFkeep i w.2 w.1) s
    refine ⟨K.map _, hG ▸ Multiset.mem_map_of_mem _ hK, ?_, ?_⟩
    · refine Finset.mem_image.2 ⟨_, h₁, ?_⟩
      show inl (c.circleEquiv hT hD B _) = inl (closedCircleOf hD (c.state B) p)
      refine congrArg inl (Eq.trans ?_ (c.circleEquiv_markedPoint hT hD B p))
      rw [← hs]
      congr 1
      rcases s with (⟨i, w⟩ | a) | f <;> rfl
    · refine Finset.mem_image.2 ⟨_, h₂, ?_⟩
      show inr (inl (c'.circleEquiv hT' hD' _ _)) =
        inr (inl (closedCircleOf hD' (c'.state fun i => summandState (y.1 i)) q))
      refine congrArg (inr ∘ inl) (Eq.trans ?_
        (c'.circleEquiv_markedPoint hT' hD' (fun i => summandState (y.1 i)) q))
      congr 1
      have key : ∀ B', B' = moveState hsame B ∅ →
          ArcCode.fillCircle c'.pieces hT' A B' (outsideSpot' hsame c' s) =
            ArcCode.fillCircle c'.pieces hT' A B' (c'.closedPoint q) := by
        rintro _ rfl; exact hs'
      rw [← key _ hy]
      rcases s with (⟨i, w⟩ | a) | f <;> rfl
  · obtain ⟨p, q, hpq, h⟩ := hUl a ha
    exact ⟨_, _, ⟨p, q, hpq, rfl, rfl⟩, h⟩
  · refine hUc.trans_eq (congrArg (· + 1) ?_)
    rw [Cobordism.degree_comp, Cobordism.degree_comp, Cobordism.degree_relabel,
      Cobordism.degree_relabel, A.degree_fillCobordism, zero_add, add_zero,
      Finset.sum_congr rfl fun i _ => hFd i, Finset.sum_ite_eq' Finset.univ i₀, if_pos
      (Finset.mem_univ _)]

end Surface

end Cut

end Canon.BarNatan

end
