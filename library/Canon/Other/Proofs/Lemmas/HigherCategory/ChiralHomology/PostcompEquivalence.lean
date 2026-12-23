import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscTransport
import Canon.Other.Proofs.Category.GammaCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsAndFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscSpaceMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OverPoints

/-!
# Postcomposition with maps of tuples of disjoint members

A family of discs in the union of disjoint open parts lies in one of them, since the disc times a
simplex is connected. So the discs in a tuple of disjoint members are the discs in their union,
for each set of discs which are not forgotten, and a map of such tuples with an invertible map of
indices is a weak equivalence on spaces of discs when it is one on the unions.

## Main definitions

* `Canon.DiscsAndFamilies.postcompMap`: postcomposition on spaces of discs.
* `Canon.FamilyTuple.IsUnion`: a member is the disjoint union of those of a tuple.

## Main results

* `Canon.FamilyTuple.IsUnion.isWeakEquivalence_postcompMap`
-/

open CategoryTheory Opposite Set Simplicial

namespace Canon

variable {n l : ℕ} {X : SegalGamma} {T T' : FamilyTuple n}

namespace DiscsAndFamilies

/-- Postcomposition with a map of tuples on spaces of discs. -/
noncomputable def postcompMap (φ : T ⟶ T') (X : SegalGamma) :
    homSpace n (.inl X) (.inr T) ⟶ homSpace n (.inl X) (.inr T') where
  app _ := ↾fun f ↦ f.comp (.families φ)
  naturality _ _ u := ConcreteCategory.hom_ext _ _ fun f ↦
    (DiscsAndFamiliesHom.comap_comp (TopologicalSimplex.map u.unop) f (.families φ)).symm

end DiscsAndFamilies

namespace FamilyTuple

/-- A member is the union of the members of a tuple, these being disjoint open parts of it. -/
structure IsUnion (T : FamilyTuple n) (U : FramedMember n T.simplex) : Prop where
  isOpenPart : ∀ i, (T.member i).IsOpenPart (𝟙 T.simplex) U
  disjoint : Pairwise fun i j ↦ Disjoint (T.member i).carrier (T.member j).carrier
  exists_mem : ∀ p ∈ U.carrier, ∃ i, p ∈ (T.member i).carrier

namespace IsUnion

variable {U : FramedMember n T.simplex} (hU : T.IsUnion U) {d : DiscMap n l}
  {base : C(TopologicalSimplex l, TopologicalSimplex T.simplex.len)}

include hU

theorem liesIn_of_member {i : Fin T.index.card} (h : d.LiesIn (T.member i) base) :
    d.LiesIn U base := by
  have := h.postcomp (hU.isOpenPart i)
  rwa [TopologicalSimplex.map_id, ContinuousMap.id_comp] at this

theorem eq_of_liesIn {i j : Fin T.index.card} (hi : d.LiesIn (T.member i) base)
    (hj : d.LiesIn (T.member j) base) : i = j :=
  by_contra fun h ↦ Set.disjoint_left.1 (hU.disjoint h)
    (hi.mem ⟨0, Metric.mem_ball_self one_pos⟩ (stdSimplex.vertex 0)) (hj.mem _ _)

theorem isOpen_mem (i : Fin T.index.card) :
    IsOpen ((↑) ⁻¹' (T.member i).carrier : Set U.carrier) := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  obtain ⟨hev, -⟩ := hU.isOpenPart i
  filter_upwards [continuous_subtype_val.continuousAt.eventually (hev p.1 hp).2] with q hq
  have : (q.1.1, TopologicalSimplex.map (𝟙 T.simplex) q.1.2) ∈ U.carrier := by
    rw [TopologicalSimplex.map_id]
    exact q.2
  exact hq.2 this

/-- Discs in a disjoint union lie in one of the parts. -/
theorem exists_liesIn (h : d.LiesIn U base) : ∃ i, d.LiesIn (T.member i) base := by
  obtain ⟨N, hN, -⟩ := U.exists_chart
  let g : Disc n × TopologicalSimplex l → U.carrier := fun q ↦
    ⟨(d.toFun q.1 q.2, base q.2), h.mem q.1 q.2⟩
  have hg : Continuous g := Bordism.FibreTransport.continuous_discPoint hN h
  obtain ⟨i, hi⟩ := hU.exists_mem _ (g (⟨0, Metric.mem_ball_self one_pos⟩, stdSimplex.vertex 0)).2
  let A : Set (Disc n × TopologicalSimplex l) := g ⁻¹' ((↑) ⁻¹' (T.member i).carrier)
  have hA : IsOpen A := (hU.isOpen_mem i).preimage hg
  have hAc : IsOpen Aᶜ := by
    have : Aᶜ = ⋃ j ∈ {j | j ≠ i}, g ⁻¹' ((↑) ⁻¹' (T.member j).carrier) := by
      ext q
      simp only [mem_compl_iff, mem_iUnion, mem_preimage, mem_ofPred_eq, exists_prop, A]
      refine ⟨fun hq ↦ ?_, fun ⟨j, hji, hj⟩ hq ↦ Set.disjoint_left.1 (hU.disjoint hji) hj hq⟩
      obtain ⟨j, hj⟩ := hU.exists_mem _ (g q).2
      exact ⟨j, fun e ↦ hq (e ▸ hj), hj⟩
    rw [this]
    exact isOpen_biUnion fun j _ ↦ (hU.isOpen_mem j).preimage hg
  have : PreconnectedSpace (Disc n) :=
    Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  have : PreconnectedSpace (TopologicalSimplex l) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have hall : A = univ := IsClopen.eq_univ ⟨⟨hAc⟩, hA⟩ ⟨_, hi⟩
  have hmem : ∀ x s, (d.toFun x s, base s) ∈ (T.member i).carrier := fun x s ↦
    hall.ge (mem_univ (x, s))
  refine ⟨i, hmem, fun N x s e ↦ ?_⟩
  rw [h.2 N x s e, (hU.isOpenPart i).vec_eq (hmem x s)]
  simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply]

/-- The part in which discs of the union lie. -/
noncomputable def target (h : d.LiesIn U base) : Fin T.index.card :=
  (hU.exists_liesIn h).choose

theorem liesIn_target (h : d.LiesIn U base) : d.LiesIn (T.member (hU.target h)) base :=
  (hU.exists_liesIn h).choose_spec

variable {S : Finset (Fin X.card)}
  (c : DiscsInMembers (Y := SegalGamma.mk 1) (fun _ ↦ U) (SegalGamma.mk S.card) l)
  (hc : ∀ i, c.map.toFun i ≠ none)

omit hU in
theorem liesIn_union (i : Fin S.card) : (c.disc i (hc i)).LiesIn U c.base :=
  c.inside i (hc i) _ (Option.some_get (Option.isSome_iff_ne_none.2 (hc i))).symm

/-- Discs in the union as discs in the tuple, indexed by a set of discs. -/
noncomputable def spread : DiscsInMembers T.member X l where
  map := ⟨fun i ↦ if h : i ∈ S then
    some (hU.target (liesIn_union c hc ((S.orderIsoOfFin rfl).symm ⟨i, h⟩))) else none⟩
  base := c.base
  disc i h := c.disc ((S.orderIsoOfFin rfl).symm ⟨i, by
    by_contra hi
    simp [hi] at h⟩) (hc _)
  inside i h j hj := by
    by_cases hi : i ∈ S
    · obtain rfl : hU.target (liesIn_union c hc ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)) = j := by
        simpa [hi] using hj
      exact hU.liesIn_target _
    · simp [hi] at hj
  disjoint i i' h h' hne _ x y s := c.disjoint _ _ _ _
    (fun e ↦ hne (congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective e) :))
    (Option.ext_iff.2 fun a ↦ by
      obtain ⟨a₁, e₁⟩ := Option.ne_none_iff_exists'.1 (hc ((S.orderIsoOfFin rfl).symm ⟨i, by
        by_contra hi
        simp [hi] at h⟩))
      obtain ⟨a₂, e₂⟩ := Option.ne_none_iff_exists'.1 (hc ((S.orderIsoOfFin rfl).symm ⟨i', by
        by_contra hi
        simp [hi] at h'⟩))
      rw [e₁, e₂, Subsingleton.elim (α := Fin 1) a₁ a₂]) x y s

theorem support_spread (i : Fin X.card) : (hU.spread c hc).map.toFun i ≠ none ↔ i ∈ S := by
  by_cases hi : i ∈ S <;> simp [spread, hi]

variable (X)

/-- The spaces of discs in the union, spread over the discs in the tuple with one support. -/
noncomputable def spreadMap (S : Finset (Fin X.card)) :
    U.discSpace (SegalGamma.mk S.card) ⟶ DiscsAndFamilies.homSpace n (.inl X) (.inr T) where
  app _ := ↾fun c ↦ DiscsAndFamiliesHom.embedding (hU.spread c.1 c.2)
  naturality L L' u := ConcreteCategory.hom_ext _ _ fun c ↦ by
    refine congrArg DiscsAndFamiliesHom.embedding (DiscsInMembers.ext ?_ rfl fun _ _ _ ↦ rfl)
    refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
    show (if h : i ∈ S then some _ else none) = (if h : i ∈ S then some _ else none)
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      exact congrArg some (hU.eq_of_liesIn (hU.liesIn_target _) ((hU.liesIn_target _).comap _))
    · simp only [hi, ↓reduceDIte]

end IsUnion

/-- The discs which are not forgotten. -/
noncomputable def supportLabel (T : FamilyTuple n) (X : SegalGamma) :
    DiscsAndFamilies.homSpace n (.inl X) (.inr T) ⟶ discreteSSet (Finset (Fin X.card)) where
  app _ := ↾fun f ↦ match f with
    | .embedding d => Finset.univ.filter fun i ↦ d.map.toFun i ≠ none
  naturality _ _ u := ConcreteCategory.hom_ext _ _ fun f ↦ by cases f; rfl

namespace IsUnion

variable {U : FramedMember n T.simplex} (hU : T.IsUnion U)

include hU

theorem supportLabel_spreadMap (S : Finset (Fin X.card)) {L : SimplexCategoryᵒᵖ}
    (c : (U.discSpace (SegalGamma.mk S.card)).obj L) :
    ((T.supportLabel X).app L ((hU.spreadMap X S).app L c) : Finset (Fin X.card)) = S :=
  Finset.ext fun i ↦ by
    show i ∈ Finset.univ.filter (fun i ↦ (hU.spread c.1 c.2).map.toFun i ≠ none) ↔ i ∈ S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hU.support_spread]

theorem injective_and_range_spreadMap (S : Finset (Fin X.card)) (L : SimplexCategoryᵒᵖ) :
    Function.Injective ((hU.spreadMap X S).app L) ∧ Set.range ((hU.spreadMap X S).app L) =
      {f | ((T.supportLabel X).app L f : Finset (Fin X.card)) = S} := by
  refine ⟨fun c c' h ↦ ?_, Set.ext fun f ↦ ⟨?_, ?_⟩⟩
  · have h' : hU.spread c.1 c.2 = hU.spread c'.1 c'.2 := DiscsAndFamiliesHom.embedding.inj h
    refine Subtype.ext (DiscsInMembers.ext ?_ (congrArg DiscsInMembers.base h' :) fun j h₁ h₂ ↦ ?_)
    · refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (c.2 j)
      obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 (c'.2 j)
      rw [ha, ha', Subsingleton.elim (α := Fin 1) a a']
    · let i := S.orderIsoOfFin rfl j
      have hd : ∀ {D D' : DiscsInMembers T.member X L.unop.len}, D = D' →
          ∀ i h h', D.disc i h = D'.disc i h' := by
        rintro D _ rfl i h h'
        rfl
      have := hd h' i.1 ((hU.support_spread c.1 c.2 i.1).2 i.2)
        ((hU.support_spread c'.1 c'.2 i.1).2 i.2)
      have key : ∀ {D : DiscsInMembers (Y := SegalGamma.mk 1) (fun _ ↦ U) (SegalGamma.mk S.card)
          L.unop.len} {a b} (e : a = b) (h h'), D.disc a h = D.disc b h' := by
        rintro D a _ rfl h h'
        rfl
      have e : (S.orderIsoOfFin rfl).symm i = j := OrderIso.symm_apply_apply _ j
      exact (key e _ h₁).symm.trans (this.trans (key e _ h₂))
  · rintro ⟨c, rfl⟩
    exact hU.supportLabel_spreadMap S c
  · intro hf
    cases f with | embedding d =>
    have hS : ∀ i, i ∈ S ↔ d.map.toFun i ≠ none := fun i ↦ by
      rw [← show Finset.univ.filter (fun i ↦ d.map.toFun i ≠ none) = S from hf]
      simp
    have hne : ∀ j, d.map.toFun (S.orderIsoOfFin rfl j).1 ≠ none := fun j ↦
      (hS _).1 (S.orderIsoOfFin rfl j).2
    refine ⟨⟨{
      map := SegalGamma.sumMap S.card
      base := d.base
      disc := fun j _ ↦ d.disc _ (hne j)
      inside := fun j _ _ _ ↦ hU.liesIn_of_member
        (d.inside _ (hne j) _ (Option.some_get (Option.isSome_iff_ne_none.2 (hne j))).symm)
      disjoint := fun j j' _ _ hjj _ x y s ↦ ?_ }, fun _ ↦ Option.some_ne_none _⟩, ?_⟩
    · have hii : (S.orderIsoOfFin rfl j).1 ≠ (S.orderIsoOfFin rfl j').1 := fun e ↦
        hjj ((S.orderIsoOfFin rfl).injective (Subtype.ext e))
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hne j)
      obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 (hne j')
      by_cases haa : a = a'
      · exact d.disjoint _ _ _ _ hii (ha.trans ((congrArg some haa).trans ha'.symm)) x y s
      · intro e
        exact Set.disjoint_left.1 (hU.disjoint haa) ((d.inside _ _ a ha).mem x s)
          (e ▸ (d.inside _ _ a' ha').mem y s)
    · refine congrArg DiscsAndFamiliesHom.embedding
        (DiscsInMembers.ext ?_ rfl fun i h₁ h₂ ↦ ?_)
      · refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
        by_cases hi : i ∈ S
        · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ((hS i).1 hi)
          simp only [spread, hi, ↓reduceDIte, ha]
          refine congrArg some (hU.eq_of_liesIn (hU.liesIn_target _) ?_)
          have := d.inside i ((hS i).1 hi) a ha
          simpa using this
        · have : d.map.toFun i = none := by_contra fun h ↦ hi ((hS i).2 h)
          simp [spread, hi, this]
      · simp [spread]

variable {U' : FramedMember n T'.simplex} (hU' : T'.IsUnion U')

include hU'

/-- A map of tuples of disjoint members with an invertible map of indices is a weak equivalence
on spaces of discs when it is one on the spaces of discs in the unions. -/
theorem isWeakEquivalence_postcompMap (φ : T ⟶ T') [IsIso φ.map]
    (h : U.IsOpenPart φ.simplexMap U')
    (hw : ∀ k, IsWeakEquivalence (FramedMember.discSpaceMap h (SegalGamma.mk k)))
    (X : SegalGamma) : IsWeakEquivalence (DiscsAndFamilies.postcompMap φ X) := by
  have hiso : ∀ a, φ.map.toFun a ≠ none := fun a ha ↦ by
    have := congrArg (fun g ↦ g.toFun a) (IsIso.hom_inv_id φ.map)
    change (φ.map.toFun a).bind _ = some a at this
    rw [ha] at this
    cases this
  have hlabel : ∀ L f, ((T'.supportLabel X).app L ((DiscsAndFamilies.postcompMap φ X).app L f) :
      Finset (Fin X.card)) = (T.supportLabel X).app L f := by
    intro L f
    cases f with | embedding d =>
    refine Finset.ext fun i ↦ ?_
    show i ∈ Finset.univ.filter (fun i ↦ (d.map.toFun i).bind φ.map.toFun ≠ none) ↔
      i ∈ Finset.univ.filter (fun i ↦ d.map.toFun i ≠ none)
    cases hd : d.map.toFun i <;> simp [hd, hiso]
  refine IsWeakEquivalence.of_overPoints (T'.supportLabel X) (fun S ↦ hU.spreadMap X S)
    (fun S ↦ hU'.spreadMap X S) (fun S ↦ FramedMember.discSpaceMap h (SegalGamma.mk S.card))
    (fun S ↦ ?_) (fun S L ↦ ⟨(hU.injective_and_range_spreadMap S L).1, ?_⟩)
    (fun S L ↦ hU'.injective_and_range_spreadMap S L) fun S ↦ hw _
  · refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
    refine congrArg DiscsAndFamiliesHom.embedding (DiscsInMembers.ext ?_ rfl fun _ _ _ ↦ rfl)
    refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
    by_cases hi : i ∈ S
    · obtain ⟨a, ha⟩ : ∃ a, φ.map.toFun (hU.target
          (liesIn_union c.1 c.2 ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩))) = some a :=
        Option.ne_none_iff_exists'.1 (hiso _)
      refine Eq.trans (b := some a) ?_ ?_
      · show Option.bind _ φ.map.toFun = _
        simp [spread, hi, ha]
      · show some a = _
        simp only [spread, hi, ↓reduceDIte]
        exact congrArg some (hU'.eq_of_liesIn
          ((hU.liesIn_target _).postcomp (φ.isOpenPart _ a ha)) (hU'.liesIn_target _))
    · show Option.bind _ φ.map.toFun = _
      simp [spread, hi]
  · rw [(hU.injective_and_range_spreadMap S L).2]
    simp only [hlabel]

end IsUnion

end FamilyTuple

end Canon
