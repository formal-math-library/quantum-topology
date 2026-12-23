import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples
import Canon.Lemmas.SatakeTheory.Existence.FiniteFiberSums

/-!
# Maps of joins that come from one member

An object over a tuple of colours is joined to an object over other colours.  A map of the member
at one position, with identities at the others, gives a map of the joins.  If joins keep finite
coproducts of the members at this position, this is additive.

## Main definitions and results

* `SatakeTheory.MainEquivalence.MemberJoin`: joins, with one member set apart.
* `SatakeTheory.MainEquivalence.MemberJoin.IsMap`: the maps of joins, with
  `SatakeTheory.MainEquivalence.MemberJoin.existsUnique_isMap`.
* `SatakeTheory.MainEquivalence.MemberJoin.IsMap.sub`: they are additive.
* `SatakeTheory.MainEquivalence.MemberJoin.isMap_of_comp`: joins in two steps.
-/

universe w v u

open CategoryTheory Limits InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {𝒳 : Type u} [Category.{v} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})
  {Y Z : FactorisationOperad.{w}}

/-- The object `O` is the join along `r` of the object `J` at the position `b` and of the objects
`M` at the other positions. -/
structure MemberJoin (r : Y ⟶ Z) (b : Fin Y.index.card) (M : ∀ b', b' ≠ b → 𝒳)
    (J : P.Fiber (single (Y.colour b))) (O : P.Fiber Z) where
  /-- The tuple of these objects. -/
  tuple : 𝒳
  /-- Its member at `b`. -/
  member : tuple ⟶ J.1
  isStronglyCocartesian_member : P.IsStronglyCocartesian (positionMap Y b) member
  /-- Its other members. -/
  others (b' : Fin Y.index.card) (h : b' ≠ b) : tuple ⟶ M b' h
  isStronglyCocartesian_others (b' : Fin Y.index.card) (h : b' ≠ b) :
    P.IsStronglyCocartesian (positionMap Y b') (others b' h)
  /-- The universal arrow to the join. -/
  arrow : tuple ⟶ O.1
  isStronglyCocartesian_arrow : P.IsStronglyCocartesian r arrow

namespace MemberJoin

variable {P} {r : Y ⟶ Z} {b : Fin Y.index.card} {M : ∀ b', b' ≠ b → 𝒳}
  {J J' J'' : P.Fiber (single (Y.colour b))} {O O' O'' : P.Fiber Z}

/-- A map of tuples with the component `g` at `b` and identities elsewhere. -/
def IsTupleMap (E : MemberJoin P r b M J O) (E' : MemberJoin P r b M J' O') (g : J ⟶ J')
    (u : E.tuple ⟶ E'.tuple) : Prop :=
  P.IsHomLift (𝟙 Y) u ∧ u ≫ E'.member = E.member ≫ g.1 ∧
    ∀ b' h, u ≫ E'.others b' h = E.others b' h

/-- The map `f` of joins is that of the map `g` of the members at one position, the other members
being fixed. -/
def IsMap (E : MemberJoin P r b M J O) (E' : MemberJoin P r b M J' O') (g : J ⟶ J')
    (f : O ⟶ O') : Prop :=
  ∃ u : E.tuple ⟶ E'.tuple, E.IsTupleMap E' g u ∧ E.arrow ≫ f.1 = u ≫ E'.arrow

/-- The colours of the tuple. -/
theorem obj_tuple (E : MemberJoin P r b M J O) : P.obj E.tuple = Y :=
  have := E.isStronglyCocartesian_member
  IsHomLift.domain_eq P (positionMap Y b) E.member

/-- There is one such map of tuples. -/
theorem existsUnique_isTupleMap (hP : HasTuples P) (E : MemberJoin P r b M J O)
    (E' : MemberJoin P r b M J' O') (g : J ⟶ J') : ∃! u, E.IsTupleMap E' g u := by
  have hid {X : FactorisationOperad.{w}} (f : Y ⟶ X) : 𝟙 Y ≫ f = f := Category.id_comp f
  have key (b' : Fin Y.index.card) : ∃ (z : 𝒳) (π : E'.tuple ⟶ z) (φ : E.tuple ⟶ z),
      P.IsStronglyCocartesian (positionMap Y b') π ∧ P.IsHomLift (𝟙 Y ≫ positionMap Y b') φ ∧
        ∀ u : E.tuple ⟶ E'.tuple, u ≫ π = φ ↔ (b' = b → u ≫ E'.member = E.member ≫ g.1) ∧
          ∀ h, u ≫ E'.others b' h = E.others b' h := by
    by_cases h : b' = b
    · subst h
      exact ⟨_, E'.member, E.member ≫ g.1, E'.isStronglyCocartesian_member,
        isHomLift_comp E.isStronglyCocartesian_member.toIsHomLift g.2 (by simp), fun u =>
          ⟨fun h => ⟨fun _ => h, fun h => absurd rfl h⟩, fun h => h.1 rfl⟩⟩
    · exact ⟨_, E'.others b' h, E.others b' h, E'.isStronglyCocartesian_others b' h,
        isHomLift_congr (E.isStronglyCocartesian_others b' h).toIsHomLift (hid _).symm, fun u =>
          ⟨fun h' => ⟨fun e => absurd e h, fun _ => h'⟩, fun h' => h'.2 h⟩⟩
  choose z π φ hπ hφ h using key
  refine (existsUnique_congr fun u => ?_).1 (hP.hasMembers (𝟙 Y) E.obj_tuple E'.obj_tuple π hπ φ hφ)
  refine and_congr_right' ((forall_congr' fun b' => h b' u).trans ?_)
  exact ⟨fun h => ⟨(h b).1 rfl, fun b' h' => (h b').2 h'⟩, fun h b' => ⟨fun _ => h.1, h.2 b'⟩⟩

/-- **There is one such map of joins.** -/
theorem existsUnique_isMap (hP : HasTuples P) (E : MemberJoin P r b M J O)
    (E' : MemberJoin P r b M J' O') (g : J ⟶ J') : ∃! f, E.IsMap E' g f := by
  obtain ⟨u, hu, hu'⟩ := existsUnique_isTupleMap hP E E' g
  obtain ⟨f, hf, e⟩ := exists_fac E.isStronglyCocartesian_arrow
    (isHomLift_comp hu.1 E'.isStronglyCocartesian_arrow.toIsHomLift rfl)
    ((Category.id_comp r).trans (Category.comp_id r).symm)
  refine ⟨⟨f, hf⟩, ⟨u, hu, e⟩, fun f' ⟨v, hv, e'⟩ => Subtype.ext ?_⟩
  obtain rfl := hu' v hv
  exact eq_of_fac E.isStronglyCocartesian_arrow f'.2 hf (e'.trans e.symm)

/-- Maps of joins compose. -/
theorem IsMap.comp {E : MemberJoin P r b M J O} {E' : MemberJoin P r b M J' O'}
    {E'' : MemberJoin P r b M J'' O''} {g : J ⟶ J'} {g' : J' ⟶ J''} {f : O ⟶ O'} {f' : O' ⟶ O''}
    (h : E.IsMap E' g f) (h' : E'.IsMap E'' g' f') : E.IsMap E'' (g ≫ g') (f ≫ f') := by
  obtain ⟨u, ⟨hu, h₁, h₂⟩, e⟩ := h
  obtain ⟨u', ⟨hu', h₁', h₂'⟩, e'⟩ := h'
  refine ⟨u ≫ u', ⟨isHomLift_comp hu hu' (Category.comp_id _).symm, ?_, fun b' h => ?_⟩, ?_⟩
  · rw [Category.assoc, h₁', reassoc_of% h₁]
    rfl
  · rw [Category.assoc, h₂', h₂]
  · change E.arrow ≫ f.1 ≫ f'.1 = _
    rw [reassoc_of% e, e', Category.assoc]

/-- Maps of joins on other tuples. -/
theorem IsMap.of_id {E E₀ : MemberJoin P r b M J O} {E' E₀' : MemberJoin P r b M J' O'} {g : J ⟶ J'}
    {f : O ⟶ O'} (h : E₀.IsMap E₀' g f) (h₁ : E.IsMap E₀ (𝟙 J) (𝟙 O))
    (h₂ : E₀'.IsMap E' (𝟙 J') (𝟙 O')) : E.IsMap E' g f := by
  simpa using h₁.comp (h.comp h₂)

/-- The identity comes from the identity. -/
theorem isMap_id (E : MemberJoin P r b M J O) : E.IsMap E (𝟙 J) (𝟙 O) :=
  ⟨𝟙 _, ⟨IsHomLift.id E.obj_tuple, by
    change 𝟙 _ ≫ E.member = E.member ≫ 𝟙 J.1
    simp, fun _ _ => Category.id_comp _⟩, by
    change E.arrow ≫ 𝟙 O.1 = _
    simp⟩

/-- Joins exist. -/
theorem exists_memberJoin (hP : HasTuples P) (r : Y ⟶ Z)
    (hM : ∀ b' h, P.obj (M b' h) = single (Y.colour b')) (J : P.Fiber (single (Y.colour b))) :
    ∃ O, Nonempty (MemberJoin P r b M J O) := by
  classical
  obtain ⟨T, π, hT, hπ⟩ := hP.exists_tuple Y (fun b' => if h : b' = b then J.1 else M b' h)
    fun b' => by
      by_cases h : b' = b
      · subst h
        rw [dif_pos rfl]
        exact J.2
      · rw [dif_neg h]
        exact hM b' h
  obtain ⟨O, q, hq⟩ := hP.hasImages r T hT
  have key {b' : Fin Y.index.card} {z : 𝒳} (e : (if h : b' = b then J.1 else M b' h) = z) :
      ∃ m : T ⟶ z, P.IsStronglyCocartesian (positionMap Y b') m := e ▸ ⟨π b', hπ b'⟩
  obtain ⟨m₀, h₀⟩ := key (dif_pos (rfl : b = b))
  choose m hm using fun b' h => key (dif_neg (c := b' = b) h)
  exact ⟨⟨O, IsHomLift.codomain_eq P r q⟩, ⟨⟨T, m₀, h₀, m, hm, q, hq⟩⟩⟩

variable (P) in
/-- Joins along `r` keep finite coproducts of the members at the position `b`. -/
def KeepsMemberSums (r : Y ⟶ Z) (b : Fin Y.index.card) : Prop :=
  ∀ ⦃M : ∀ b', b' ≠ b → 𝒳⦄ ⦃Λ : Type⦄ [Finite Λ] ⦃J : Λ → P.Fiber (single (Y.colour b))⦄
    ⦃J' : P.Fiber (single (Y.colour b))⦄ ⦃O : Λ → P.Fiber Z⦄ ⦃O' : P.Fiber Z⦄
    (E : ∀ l, MemberJoin P r b M (J l) (O l)) (E' : MemberJoin P r b M J' O')
    (g : ∀ l, J l ⟶ J') (f : ∀ l, O l ⟶ O'), (∀ l, (E l).IsMap E' (g l) (f l)) →
      IsFiberSum P (single (Y.colour b)) (fun l => (g l).1) → IsFiberSum P Z fun l => (f l).1

/-- **Joins are additive** in each member when they keep finite coproducts. -/
theorem IsMap.sub (hP : HasTuples P) (hs : KeepsMemberSums P r b)
    [Preadditive (P.Fiber (single (Y.colour b)))]
    [HasFiniteCoproducts (P.Fiber (single (Y.colour b)))] [Preadditive (P.Fiber Z)]
    {E : MemberJoin P r b M J O} {E' : MemberJoin P r b M J' O'} {g g' : J ⟶ J'} {f f' : O ⟶ O'}
    (h : E.IsMap E' g f) (h' : E.IsMap E' g' f') : E.IsMap E' (g - g') (f - f') := by
  have hM (b' h) : P.obj (M b' h) = single (Y.colour b') :=
    have := E.isStronglyCocartesian_others b' h
    IsHomLift.codomain_eq P (positionMap Y b') (E.others b' h)
  choose V F using exists_memberJoin hP r hM
  let F (J) := (F J).some
  choose m hm hm' using fun J J' => existsUnique_isMap hP (F J) (F J')
  let G : P.Fiber (single (Y.colour b)) ⥤ P.Fiber Z :=
    { obj := V
      map g := m _ _ g
      map_id J := (hm' _ _ _ _ (F J).isMap_id).symm
      map_comp g g' := (hm' _ _ _ _ ((hm _ _ g).comp (hm _ _ g'))).symm }
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := P.Fiber (single (Y.colour b)))
  have : G.Additive := additive_of_preservesFiniteCoproducts G
    (preservesFiniteCoproducts_of_isFiberSum fun {Λ : Type} _ {_ _} i hi =>
      hs (fun l => F _) (F _) i (fun l => G.map (i l)) (fun l => hm _ _ (i l))
        ((isFiberSum_iff i).2 hi))
  obtain ⟨o, ho, -⟩ := existsUnique_isMap hP E (F J) (𝟙 J)
  obtain ⟨o', ho', -⟩ := existsUnique_isMap hP (F J') E' (𝟙 J')
  have key (g : J ⟶ J') : E.IsMap E' g (o ≫ G.map g ≫ o') := by
    have := ho.comp ((hm _ _ g).comp ho')
    rwa [Category.id_comp, Category.comp_id] at this
  obtain ⟨_, -, hu⟩ := existsUnique_isMap hP E E' g
  obtain ⟨_, -, hu'⟩ := existsUnique_isMap hP E E' g'
  have e := key (g - g')
  rwa [G.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, (hu _ (key g)).trans (hu _ h).symm,
    (hu' _ (key g')).trans (hu' _ h').symm] at e

section

variable (hP : HasTuples P) {E : MemberJoin P r b M J O} {E' : MemberJoin P r b M J' O'}
  {X : FactorisationOperad.{w}} {s : X ⟶ Y} {T T' : 𝒳} {σ : T ⟶ E.tuple}
  {σ' : T' ⟶ E'.tuple} (hσ' : P.IsHomLift s σ') {τ : T ⟶ T'} (hτ : P.IsHomLift (𝟙 X) τ)
  {g : J ⟶ J'} (hg : σ ≫ E.member ≫ g.1 = τ ≫ σ' ≫ E'.member)
  (ho : ∀ b' h, σ ≫ E.others b' h = τ ≫ σ' ≫ E'.others b' h)

include hP hσ' hτ hg ho

/-- Maps of tuples are seen on their members. -/
theorem IsTupleMap.comp_eq (hσ : P.IsHomLift s σ) {u : E.tuple ⟶ E'.tuple}
    (hu : E.IsTupleMap E' g u) : σ ≫ u = τ ≫ σ' := by
  have hl : P.IsHomLift s (τ ≫ σ') := isHomLift_comp hτ hσ' (Category.id_comp s).symm
  have hl' : P.IsHomLift s (σ ≫ u) := isHomLift_comp hσ hu.1 (Category.comp_id s).symm
  have (b' : Fin Y.index.card) : ∃ (z : 𝒳) (π : E'.tuple ⟶ z),
      P.IsStronglyCocartesian (positionMap Y b') π ∧ (σ ≫ u) ≫ π = (τ ≫ σ') ≫ π := by
    by_cases h : b' = b
    · subst h
      exact ⟨_, E'.member, E'.isStronglyCocartesian_member, by
        rw [Category.assoc, hu.2.1, hg, Category.assoc]⟩
    · exact ⟨_, E'.others b' h, E'.isStronglyCocartesian_others b' h, by
        rw [Category.assoc, hu.2.2, ho, Category.assoc]⟩
  choose z π hπ e using this
  exact (hP.hasMembers s (IsHomLift.domain_eq P s (σ ≫ u)) E'.obj_tuple π hπ _ fun b' =>
    isHomLift_comp hl (hπ b').toIsHomLift rfl).unique ⟨hl', e⟩ ⟨hl, fun _ => rfl⟩

/-- Maps of joins, on tuples that map to those of their members. -/
theorem IsMap.comp_arrow (hσ : P.IsHomLift s σ) {f : O ⟶ O'} (hf : E.IsMap E' g f) :
    σ ≫ E.arrow ≫ f.1 = τ ≫ σ' ≫ E'.arrow := by
  obtain ⟨u, hu, e⟩ := hf
  rw [e, ← Category.assoc, hu.comp_eq hP hσ' hτ hg ho hσ, Category.assoc]

/-- Maps of joins are seen on tuples that join to them in two steps. -/
theorem isMap_of_comp (hσ : P.IsStronglyCocartesian s σ) {f : O ⟶ O'}
    (hf : σ ≫ E.arrow ≫ f.1 = τ ≫ σ' ≫ E'.arrow) : E.IsMap E' g f := by
  obtain ⟨u, hu, -⟩ := existsUnique_isTupleMap hP E E' g
  refine ⟨u, hu, eq_of_fac (g := r) hσ (isHomLift_comp E.isStronglyCocartesian_arrow.toIsHomLift f.2
    (Category.comp_id r).symm) (isHomLift_comp hu.1 E'.isStronglyCocartesian_arrow.toIsHomLift
      (Category.id_comp r).symm) ?_⟩
  rw [hf, ← Category.assoc, ← Category.assoc, hu.comp_eq hP hσ' hτ hg ho hσ.toIsHomLift]

end

end MemberJoin

end SatakeTheory.MainEquivalence
