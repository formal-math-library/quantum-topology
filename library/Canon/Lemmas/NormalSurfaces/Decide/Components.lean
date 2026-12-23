/-
The components of a gluing, computed from its list.
-/
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Lemmas.NormalSurfaces.Decide.CrushList
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.TopManifold.Closed

/-!
# The components of a gluing

Two tetrahedra are in one component when every labelling that is unchanged across the faces gives
them the same label.  A component is the gluing that crushing leaves when all other tetrahedra are
marked, so its list of numbers is computed by crushing on lists.  Its space is an open and closed
connected piece of the space of the gluing.

## Main definitions and results

* `NormalSurfaces.componentGluing` and `NormalSurfaces.componentLists`, with
  `NormalSurfaces.componentLists_eq` and `NormalSurfaces.primrec_componentLists`.
* `NormalSurfaces.isClosedManifold_componentGluing`, `NormalSurfaces.hasSigns_componentGluing`,
  `NormalSurfaces.connectedSpace_componentGluing`.
* `NormalSurfaces.isSphereUnion_iff_componentGluing`: all components of a space are spheres exactly
  when the spaces of all component gluings are.

This file contains lemmas and auxiliary definitions only.
-/

open Metric NormalSurface TetrahedralGluing Topology

namespace NormalSurfaces

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- Every labelling unchanged across the faces gives the two tetrahedra the same label. -/
def InComponent (r t : Fin n) : Prop :=
  ∀ s : Fin n → Fin 2, (∀ f, s (g.partner f).1 = s f.1) → s t = s r

/-- Being in one component is decided by trying every labelling. -/
instance (r t : Fin n) : Decidable (InComponent g r t) := by
  unfold InComponent; infer_instance

/-- Glued faces lie in the same component. -/
theorem inComponent_partner_iff (r : Fin n) (f : Fin n × Fin 4) :
    InComponent g r (g.partner f).1 ↔ InComponent g r f.1 :=
  forall₂_congr fun _ hs => by rw [hs f]

/-- Coordinates with a square outside the component of a tetrahedron and nothing else. -/
def componentIndicator (r : Fin n) (p : Fin n × Fin 10) : ℕ :=
  if p.2 = 4 ∧ ¬ InComponent g r p.1 then 1 else 0

/-- The component is where its indicator has no square type. -/
theorem squareTypes_componentIndicator_eq_none {r t : Fin n} :
    squareTypes (componentIndicator g r) t = none ↔ InComponent g r t := by
  rw [squareTypes_eq_none_iff]
  refine ⟨fun h => ?_, fun h k => by simp [componentIndicator, h]⟩
  have h0 := h 0
  simpa [componentIndicator] using h0

/-- The number of tetrahedra in the component of a tetrahedron. -/
abbrev componentCard (r : Fin n) : ℕ := (survivors (componentIndicator g r)).card

/-- A component has at most all the tetrahedra. -/
theorem componentCard_le (r : Fin n) : componentCard g r ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The gluing of the component of a tetrahedron. -/
def componentGluing (r : Fin n) : TetrahedralGluing (Fin (componentCard g r)) :=
  crushed g (componentIndicator g r)

/-- The old number of a tetrahedron of a component. -/
def componentEmb (r : Fin n) (i : Fin (componentCard g r)) : Fin n :=
  ((survivorEquiv (componentIndicator g r)).symm i).1

/-- The numbering of a component is injective. -/
theorem componentEmb_injective (r : Fin n) : Function.Injective (componentEmb g r) :=
  Subtype.val_injective.comp (Equiv.injective _)

/-- The numbered tetrahedra lie in the component. -/
theorem inComponent_componentEmb (r : Fin n) (i : Fin (componentCard g r)) :
    InComponent g r (componentEmb g r i) :=
  (squareTypes_componentIndicator_eq_none g).1
    ((survivorEquiv (componentIndicator g r)).symm i).2

/-- Every tetrahedron of the component has a number. -/
theorem exists_componentEmb_eq {r t : Fin n} (h : InComponent g r t) :
    ∃ i, componentEmb g r i = t :=
  ⟨survivorEquiv _ ⟨t, (squareTypes_componentIndicator_eq_none g).2 h⟩, by simp [componentEmb]⟩

/-- The gluing of a component is the restriction of the gluing. -/
theorem componentGluing_partner (r : Fin n) (i : Fin (componentCard g r)) (a : Fin 4) :
    (componentEmb g r ((componentGluing g r).partner (i, a)).1,
        ((componentGluing g r).partner (i, a)).2) = g.partner (componentEmb g r i, a) ∧
      (componentGluing g r).vertexMap (i, a) = g.vertexMap (componentEmb g r i, a) := by
  set f : Survivor (squareTypes (componentIndicator g r)) × Fin 4 :=
    ((survivorEquiv (componentIndicator g r)).symm i, a)
  have hlen : chainLength g f = 0 := (Nat.find_eq_zero _).2
    ((squareTypes_componentIndicator_eq_none g).2
      ((inComponent_partner_iff g r (f.1.1, f.2)).2 (inComponent_componentEmb g r i)))
  constructor
  · simp [componentGluing, crushed, TetrahedralGluing.reindex, componentEmb, crush, crushPartner,
      f, hlen]
  · simp [componentGluing, crushed, TetrahedralGluing.reindex, componentEmb, crush, crushMap,
      iterMap, f, hlen]

/-- The inclusion of a component on the tetrahedra. -/
def componentIncl (r : Fin n) :
    (Σ _ : Fin (componentCard g r), stdSimplex ℝ (Fin 4)) → Σ _ : Fin n, stdSimplex ℝ (Fin 4) :=
  Sigma.map (componentEmb g r) fun _ => id

/-- Points glued in a component are glued in the whole gluing. -/
theorem glued_componentIncl {r : Fin n}
    {p q : Σ _ : Fin (componentCard g r), stdSimplex ℝ (Fin 4)}
    (h : (componentGluing g r).Glued p q) : g.Glued (componentIncl g r p) (componentIncl g r q) :=
        by
  obtain ⟨a, ha, hq, hc⟩ := h
  obtain ⟨h1, h2⟩ := componentGluing_partner g r p.1 a
  refine ⟨a, ha, ?_, fun c => ?_⟩
  · show (g.partner (componentEmb g r p.1, a)).1 = componentEmb g r q.1
    rw [← h1, hq]
  · show (q.2 : Fin 4 → ℝ) (g.vertexMap (componentEmb g r p.1, a) c) = _
    rw [← h2]
    exact hc c

/-- The map of the space of a component into the whole space. -/
def componentMap (r : Fin n) : (componentGluing g r).space → g.space :=
  Quot.map (componentIncl g r) fun _ _ => glued_componentIncl g

/-- Points with one image lie in one component and are identified there. -/
theorem eqvGen_componentIncl {r : Fin n} {p q : Σ _ : Fin n, stdSimplex ℝ (Fin 4)}
    (h : Relation.EqvGen g.Glued p q) :
    (InComponent g r p.1 ↔ InComponent g r q.1) ∧ ∀ p' q',
      componentIncl g r p' = p → componentIncl g r q' = q →
        Relation.EqvGen (componentGluing g r).Glued p' q' := by
  have hinj : Function.Injective (componentIncl g r) :=
    (componentEmb_injective g r).sigma_map fun _ => Function.injective_id
  induction h with
  | rel p q h =>
    obtain ⟨a, ha, hq, hc⟩ := h
    refine ⟨by rw [← hq]; exact (inComponent_partner_iff g r (p.1, a)).symm, ?_⟩
    rintro ⟨i, y⟩ ⟨j, z⟩ rfl rfl
    obtain ⟨h1, h2⟩ := componentGluing_partner g r i a
    refine .rel _ _ ⟨a, ha, componentEmb_injective g r ?_, fun c => ?_⟩
    · exact (congrArg Prod.fst h1).trans hq
    · rw [h2]
      exact hc c
  | refl p =>
    refine ⟨Iff.rfl, fun p' q' hp hq => ?_⟩
    rw [hinj (hp.trans hq.symm)]
    exact .refl _
  | symm p q _ ih => exact ⟨ih.1.symm, fun p' q' hp hq => .symm _ _ (ih.2 q' p' hq hp)⟩
  | trans p q s _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun p' q' hp hq => ?_⟩
    obtain ⟨i, hi⟩ := exists_componentEmb_eq g (ih₁.1.1 (hp ▸ inComponent_componentEmb g r p'.1))
    have hm : componentIncl g r ⟨i, q.2⟩ = q := Sigma.ext hi HEq.rfl
    exact .trans _ _ _ (ih₁.2 p' _ hp hm) (ih₂.2 _ q' hm hq)

/-- The space of a component is open and closed in the space of the gluing. -/
theorem isOpenEmbedding_componentMap (r : Fin n) : IsOpenEmbedding (componentMap g r) := by
  have hcont : Continuous (componentIncl g r) :=
    Continuous.sigma_map fun _ => continuous_id
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quot_lift _ (continuous_quot_mk.comp hcont)) ?_ ?_
  · rintro ⟨p⟩ ⟨q⟩ h
    exact Quot.eqvGen_sound ((eqvGen_componentIncl g (Quot.eqvGen_exact h)).2 p q rfl rfl)
  · intro U hU
    have hpre : Quot.mk g.Glued ⁻¹' (componentMap g r '' U) =
        componentIncl g r '' (Quot.mk _ ⁻¹' U) := by
      ext ⟨t, y⟩
      constructor
      · rintro ⟨⟨p⟩, hp, hpe⟩
        have h := eqvGen_componentIncl g (r := r) (Quot.eqvGen_exact hpe)
        obtain ⟨i, hi⟩ := exists_componentEmb_eq g (h.1.1 (inComponent_componentEmb g r p.1))
        have hiy : componentIncl g r ⟨i, y⟩ = ⟨t, y⟩ := Sigma.ext hi HEq.rfl
        refine ⟨⟨i, y⟩, ?_, hiy⟩
        rw [Set.mem_preimage, ← Quot.eqvGen_sound (h.2 p ⟨i, y⟩ rfl hiy)]
        exact hp
      · rintro ⟨p, hp, hpe⟩
        exact ⟨Quot.mk _ p, hp, congrArg (Quot.mk g.Glued) hpe⟩
    rw [← isQuotientMap_quot_mk.isOpen_preimage, hpre]
    exact (isOpenMap_sigma_map (f₁ := componentEmb g r) (f₂ := fun _ => id)).2
      (fun _ => IsOpenMap.id) _ (hU.preimage continuous_quot_mk)

/-- A component of a closed manifold is a closed manifold. -/
theorem isClosedManifold_componentGluing (hM : TopManifold.IsClosedManifold 3 g.space)
    (r : Fin n) : TopManifold.IsClosedManifold 3 (componentGluing g r).space := by
  obtain ⟨-, hT, hS, hΦ⟩ := hM
  have he := isOpenEmbedding_componentMap g r
  refine ⟨(componentGluing g r).compactSpace_space, he.isEmbedding.t2Space,
    he.isEmbedding.isInducing.secondCountableTopology, fun x => ?_⟩
  have : Nonempty (componentGluing g r).space := ⟨x⟩
  obtain ⟨Φ, hx, hpos⟩ := hΦ (componentMap g r x)
  exact ⟨(he.toOpenPartialHomeomorph _).trans Φ, by simpa using hx, by simpa using hpos⟩

/-- Signs restrict to components. -/
theorem hasSigns_componentGluing (hs : HasSigns g) (r : Fin n) :
    HasSigns (componentGluing g r) := by
  obtain ⟨μ, hμ⟩ := hs
  refine ⟨μ ∘ componentEmb g r, fun ⟨i, a⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := componentGluing_partner g r i a
  simp only [Function.comp_apply, h2]
  rw [show componentEmb g r _ = _ from congrArg Prod.fst h1]
  exact hμ _

/-- A component is connected. -/
theorem connectedSpace_componentGluing (r : Fin n) :
    ConnectedSpace (componentGluing g r).space := by
  obtain ⟨i₀, hi₀⟩ := exists_componentEmb_eq g (r := r) (t := r) fun _ _ => rfl
  rw [← isConnectedList_iff]
  simp only [isConnectedList, TetrahedralGluing.headI_numberList, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    isInvariantLabelling, allBelow_iff_forall_fin, beq_iff_eq]
  refine ⟨decide_eq_true i₀.pos, fun l hl => or_iff_not_imp_left.2 fun hinv i => ?_⟩
  rw [not_not] at hinv
  obtain ⟨hlen, hle⟩ := mem_boxList.1 hl
  have hlt : ∀ j : ℕ, l.getD j 0 < 2 := fun j => by
    by_cases hj : j < l.length
    · rw [List.getD_eq_getElem _ _ hj]
      have := hle _ (List.getElem_mem hj)
      omega
    · rw [List.getD_eq_default _ _ (by omega)]
      norm_num
  classical
  let s : Fin n → Fin 2 := fun t =>
    if h : InComponent g r t then ⟨l.getD (exists_componentEmb_eq g h).choose.val 0, hlt _⟩ else 0
  have hs : ∀ j, s (componentEmb g r j) = ⟨l.getD j.val 0, hlt _⟩ := fun j => by
    have h := inComponent_componentEmb g r j
    simp only [s, dif_pos h]
    congr
    exact componentEmb_injective g r (exists_componentEmb_eq g h).choose_spec
  have hsinv : ∀ f, s (g.partner f).1 = s f.1 := by
    rintro ⟨t, a⟩
    by_cases ht : InComponent g r t
    · obtain ⟨j, rfl⟩ := exists_componentEmb_eq g ht
      rw [← (componentGluing_partner g r j a).1, hs, hs]
      have := hinv j a
      rw [TetrahedralGluing.partnerAt_numberList] at this
      exact Fin.ext this.symm
    · simp only [s, dif_neg ht, dif_neg (mt (inComponent_partner_iff g r (t, a)).1 ht)]
  have hval : ∀ j : Fin (componentCard g r), l.getD j.val 0 = (s r).val := fun j => by
    rw [← inComponent_componentEmb g r j s hsinv, hs]
  exact (hval i).trans (hval ⟨0, i.pos⟩).symm

/-- The image of a component is the component of each of its points. -/
theorem range_componentMap (r : Fin n) (y : (componentGluing g r).space) :
    Set.range (componentMap g r) = connectedComponent (componentMap g r y) := by
  have := connectedSpace_componentGluing g r
  have he := isOpenEmbedding_componentMap g r
  refine subset_antisymm ((isPreconnected_range he.continuous).subset_connectedComponent ⟨y, rfl⟩)
    (IsClopen.connectedComponent_subset ⟨⟨?_⟩, he.isOpen_range⟩ ⟨y, rfl⟩)
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  have h : Quot.mk g.Glued ⁻¹' (Set.range (componentMap g r))ᶜ =
      {p | ¬ InComponent g r p.1} := by
    ext ⟨t, z⟩
    refine not_congr ⟨?_, fun ht => ?_⟩
    · rintro ⟨⟨p⟩, hp⟩
      exact ((eqvGen_componentIncl g (Quot.eqvGen_exact hp)).1).1 (inComponent_componentEmb g r p.1)
    · obtain ⟨i, rfl⟩ := exists_componentEmb_eq g ht
      exact ⟨Quot.mk _ ⟨i, z⟩, rfl⟩
  rw [h, isOpen_sigma_iff]
  intro t
  by_cases ht : InComponent g r t <;> simp [ht]

/-- **All components of a space are 3-spheres exactly when all component gluings give one.** -/
theorem isSphereUnion_iff_componentGluing :
    IsSphereUnion g.space ↔ ∀ r, Nonempty ((componentGluing g r).space ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have e : ∀ (r : Fin n) (y : (componentGluing g r).space), Nonempty ((componentGluing g r).space ≃ₜ
      connectedComponent (componentMap g r y)) := fun r y =>
    ⟨(isOpenEmbedding_componentMap g r).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_componentMap g r y))⟩
  constructor
  · intro h r
    obtain ⟨y⟩ := (connectedSpace_componentGluing g r).toNonempty
    exact ⟨(e r y).some.trans (h _).some⟩
  · intro h p
    obtain ⟨⟨t, z⟩, rfl⟩ := Quot.exists_rep p
    obtain ⟨i, hi⟩ := exists_componentEmb_eq g (r := t) (t := t) fun _ _ => rfl
    have hy : componentMap g t (Quot.mk _ ⟨i, z⟩) = Quot.mk _ ⟨t, z⟩ :=
      congrArg (Quot.mk g.Glued) (Sigma.ext hi HEq.rfl)
    rw [← hy]
    exact ⟨(e t _).some.symm.trans (h t).some⟩

/-! ### On lists -/

/-- Every labelling by zeros and ones unchanged across the faces agrees at the two tetrahedra. -/
def inComponentList (c : List ℕ) (r t : ℕ) : Bool :=
  (boxList c.headI 1).all fun s => !isInvariantLabelling c s || s.getD t 0 == s.getD r 0

/-- The coordinates with a square outside the component of a tetrahedron. -/
def componentCoordinates (c : List ℕ) (r : ℕ) : List ℕ :=
  (List.range c.headI).flatMap fun t =>
    (List.range 10).map fun k => bif (k == 4) && !inComponentList c r t then 1 else 0

/-- The lists of the component gluings of all tetrahedra. -/
def componentLists (c : List ℕ) : List (List ℕ) :=
  (List.range c.headI).map fun r => crushList c (componentCoordinates c r)

/-- The list test for the components is right. -/
theorem inComponentList_iff (r t : Fin n) :
    inComponentList g.numberList r t = true ↔ InComponent g r t := by
  simp only [inComponentList, TetrahedralGluing.headI_numberList, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, isInvariantLabelling,
    allBelow_iff_forall_fin, beq_iff_eq, TetrahedralGluing.partnerAt_numberList]
  constructor
  · intro h s hs
    have hget : ∀ i : Fin n, (List.ofFn fun j => (s j).val).getD i 0 = (s i).val := fun i => by simp
    rcases h (List.ofFn fun j => (s j).val) (mem_boxList.2 ⟨by simp, fun v hv => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
      omega⟩) with h' | h'
    · exact absurd (fun i a => by rw [hget, hget, hs (i, a)]) h'
    · exact Fin.ext (by simpa [hget] using h')
  · intro h l hl
    refine or_iff_not_imp_left.2 fun hinv => ?_
    rw [not_not] at hinv
    obtain ⟨hlen, hle⟩ := mem_boxList.1 hl
    have hlt : ∀ j : Fin n, l.getD j 0 < 2 := fun j => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      have := hle _ (List.getElem_mem (show j.val < l.length by omega))
      omega
    exact congrArg Fin.val (h (fun j => ⟨l.getD j 0, hlt j⟩) fun f => Fin.ext (hinv f.1 f.2).symm)

/-- **The lists of the component gluings are computed from the list of the gluing.** -/
theorem componentLists_eq :
    componentLists g.numberList = (List.finRange n).map fun r => (componentGluing g r).numberList :=
        by
  rw [componentLists, TetrahedralGluing.headI_numberList,
    show List.range n = (List.finRange n).map Fin.val by simp, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  rw [Function.comp_apply, componentGluing, ← crushList_eq]
  congr 1
  rw [componentCoordinates, TetrahedralGluing.headI_numberList, coordinateList,
    show List.range n = (List.finRange n).map Fin.val by simp, List.flatMap_map]
  refine List.flatMap_congr fun t _ => ?_
  rw [List.ofFn_eq_map, show List.range 10 = (List.finRange 10).map Fin.val from rfl, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  have ht : inComponentList g.numberList r t = decide (InComponent g r t) :=
    Bool.eq_iff_iff.2 (by simp [inComponentList_iff])
  simp [componentIndicator, ht, Bool.cond_eq_ite, Fin.ext_iff]

/-- The component lists are computed by a primitive recursive function. -/
theorem primrec_componentLists : Primrec componentLists := by
  have hget : ∀ {β : Type} [Primcodable β] {s : β → List ℕ} {i : β → ℕ}, Primrec s → Primrec i →
      Primrec fun x => (s x).getD (i x) 0 := fun hs hi => (Primrec.list_getD 0).comp hs hi
  have hmem : Primrec fun q : (List ℕ × ℕ) × ℕ => inComponentList q.1.1 q.1.2 q.2 :=
    primrec_list_all (primrec_boxList.comp
        (Primrec.list_headI.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 1))
      (Primrec.or.comp
        (Primrec.not.comp
            (primrec_isInvariantLabelling.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            Primrec.snd))
        (Primrec.beq.comp (hget Primrec.snd (Primrec.snd.comp Primrec.fst))
          (hget Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))).to₂
  have hentry : Primrec fun q : ((List ℕ × ℕ) × ℕ) × ℕ =>
      bif (q.2 == 4) && !inComponentList q.1.1.1 q.1.1.2 q.1.2 then 1 else 0 :=
    Primrec.cond (Primrec.and.comp (Primrec.beq.comp Primrec.snd (Primrec.const 4))
      (Primrec.not.comp (hmem.comp Primrec.fst))) (Primrec.const 1) (Primrec.const 0)
  have hcoord : Primrec₂ componentCoordinates :=
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_headI.comp Primrec.fst))
      (Primrec.list_map (Primrec.const (List.range 10)) hentry.to₂).to₂).to₂
  exact Primrec.list_map (Primrec.list_range.comp Primrec.list_headI)
    (primrec_crushList.comp Primrec.fst (hcoord.comp Primrec.fst Primrec.snd)).to₂

end NormalSurfaces
