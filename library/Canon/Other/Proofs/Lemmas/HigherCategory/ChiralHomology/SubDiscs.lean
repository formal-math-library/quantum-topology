import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsAndFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Retraction

/-!
# Parts of families of discs and of tuples

An injective map of points cuts out a part of a family of discs or of a tuple of members, included
by the identity discs and projected onto by forgetting the other points. A map which forgets the
other points does not change when it is preceded by the projection and the inclusion.

## Main definitions

* `Canon.RectilinearFamily.ofMap`
* `Canon.FamilyTuple.part`
* `Canon.DiscsAndFamilies.part`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

namespace SegalGamma

variable {X Y Z : SegalGamma}

/-- A map of pointed sets sends no two points to one point other than the base point. -/
def IsInjOff (f : X ⟶ Y) : Prop :=
  ∀ i i', f.toFun i ≠ none → f.toFun i = f.toFun i' → i = i'

theorem isInjOff_id (X : SegalGamma) : IsInjOff (𝟙 X) :=
  fun _ _ _ h ↦ Option.some.inj h

theorem IsInjOff.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsInjOff f) (hg : IsInjOff g) :
    IsInjOff (f ≫ g) := fun i i' hi he ↦ by
  change (f.toFun i).bind g.toFun ≠ none at hi
  change (f.toFun i).bind g.toFun = (f.toFun i').bind g.toFun at he
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨j, hj, hj'⟩ := Option.bind_eq_some_iff.1 ha
  obtain ⟨j', hj₁, hj₂⟩ := Option.bind_eq_some_iff.1 (he.symm.trans ha)
  obtain rfl := hg j j' (hj'.symm ▸ Option.some_ne_none a) (hj'.trans hj₂.symm)
  exact hf i i' (hj.symm ▸ Option.some_ne_none j) (hj.trans hj₁.symm)

variable {k : ℕ} (e : Fin k → Fin X.card)

/-- The inclusion of the points in the image of a map. -/
def partIncl : SegalGamma.mk k ⟶ X := ⟨fun a ↦ some (e a)⟩

/-- The projection forgetting the points outside the image of a map. -/
noncomputable def partProj : X ⟶ SegalGamma.mk k := ⟨Function.partialInv e⟩

variable {e}

theorem isInjOff_partIncl (he : Function.Injective e) : IsInjOff (partIncl e) :=
  fun _ _ _ h ↦ he (Option.some.inj h)

theorem isInjOff_partProj (he : Function.Injective e) : IsInjOff (partProj e) := fun i i' hi h ↦ by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hi
  exact ((he.isPartialInv a i).1 ha).symm.trans ((he.isPartialInv a i').1 (h.symm.trans ha))

theorem partProj_eq_none (he : Function.Injective e) {i : Fin X.card} (h : ∀ a, e a ≠ i) :
    (partProj e).toFun i = none := by
  by_contra hne
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
  exact h a ((he.isPartialInv a i).1 ha)

theorem partIncl_comp_partProj (he : Function.Injective e) :
    partIncl e ≫ partProj e = 𝟙 (SegalGamma.mk k) :=
  SegalGamma.Hom.ext (funext fun a ↦ Function.partialInv_left he a)

theorem partProj_comp_partIncl_cases (he : Function.Injective e) (i : Fin X.card) :
    (partProj e ≫ partIncl e).toFun i = some i ∨
      (partProj e ≫ partIncl e).toFun i = none ∧ ∀ a, e a ≠ i := by
  by_cases h : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := h
    refine Or.inl ?_
    show (Function.partialInv e (e a)).bind (fun a ↦ some (e a)) = _
    rw [Function.partialInv_left he]
    rfl
  · refine Or.inr ⟨?_, not_exists.1 h⟩
    show ((partProj e).toFun i).bind _ = none
    rw [partProj_eq_none he (not_exists.1 h)]
    rfl

end SegalGamma

namespace RectilinearFamily

variable {n l l' : ℕ} {X Y Z : SegalGamma}

/-- The discs moved by a map of pointed sets, none of them shrunk. -/
def ofMap (n : ℕ) (f : X ⟶ Y) (hf : SegalGamma.IsInjOff f) (l : ℕ) :
    RectilinearFamily n X Y l where
  map := f
  centre _ := ContinuousMap.const _ 0
  radius _ := ContinuousMap.const _ 1
  radius_pos _ _ := one_pos
  inside _ _ _ := by simp
  separated i i' _ hne hi he := absurd (hf i i' hi he) hne
  centre_of_none _ _ := rfl
  radius_of_none _ _ := rfl
  radius_of_dim_zero _ _ := rfl

theorem ofMap_id : ofMap n (𝟙 X) (SegalGamma.isInjOff_id X) l = RectilinearFamily.id n X l :=
  rfl

theorem ofMap_congr {f g : X ⟶ Y} (e : f = g) (hf : SegalGamma.IsInjOff f)
    (hg : SegalGamma.IsInjOff g) : ofMap n f hf l = ofMap n g hg l := by
  subst e
  rfl

theorem ofMap_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : SegalGamma.IsInjOff f)
    (hg : SegalGamma.IsInjOff g) :
    (ofMap n f hf l).comp (ofMap n g hg l) = ofMap n (f ≫ g) (hf.comp hg) l := by
  refine RectilinearFamily.ext rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> ext1 s <;>
    rcases hi : f.toFun i with - | j <;> simp [comp, compCentre, compRadius, ofMap, hi]
  all_goals rcases g.toFun j with - | c <;> simp

/-- A family which forgets the points forgotten by an idempotent is unchanged by it. -/
theorem ofMap_comp_eq_self {π : X ⟶ X} (hπ : SegalGamma.IsInjOff π)
    (h : RectilinearFamily n X Y l)
    (hh : ∀ i, π.toFun i = some i ∨ π.toFun i = none ∧ h.map.toFun i = none) :
    (ofMap n π hπ l).comp h = h := by
  refine RectilinearFamily.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)) (funext fun i ↦ ?_)
    (funext fun i ↦ ?_)
  · show (π.toFun i).bind h.map.toFun = _
    rcases hh i with hi | ⟨hi, hi'⟩ <;> rw [hi]
    exacts [rfl, hi'.symm]
  · show compCentre _ _ i = _
    rcases hh i with hi | ⟨hi, hi'⟩
    · rcases hc : h.map.toFun i with - | c
      · simp [compCentre, ofMap, hi, hc, h.centre_of_none i hc]
      · ext1 s
        simp [compCentre, ofMap, hi, hc]
    · simp [compCentre, ofMap, hi, h.centre_of_none i hi']
  · show compRadius _ _ i = _
    rcases hh i with hi | ⟨hi, hi'⟩
    · rcases hc : h.map.toFun i with - | c
      · simp [compRadius, ofMap, hi, hc, h.radius_of_none i hc]
      · ext1 s
        simp [compRadius, ofMap, hi, hc]
    · simp [compRadius, ofMap, hi, h.radius_of_none i hi']

/-- A family into the points kept by an idempotent is unchanged when followed by it. -/
theorem comp_ofMap_eq_self {π : Y ⟶ Y} (hπ : SegalGamma.IsInjOff π)
    (f : RectilinearFamily n X Y l) (hf : ∀ i j, f.map.toFun i = some j → π.toFun j = some j) :
    f.comp (ofMap n π hπ l) = f := by
  refine RectilinearFamily.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)) (funext fun i ↦ ?_)
    (funext fun i ↦ ?_)
  · show (f.map.toFun i).bind π.toFun = _
    rcases hi : f.map.toFun i with - | j
    exacts [rfl, hf i j hi]
  · show compCentre _ _ i = _
    rcases hi : f.map.toFun i with - | j
    · simp [compCentre, hi, f.centre_of_none i hi]
    · ext1 s
      simp [compCentre, ofMap, hi, hf i j hi]
  · show compRadius _ _ i = _
    rcases hi : f.map.toFun i with - | j
    · simp [compRadius, hi, f.radius_of_none i hi]
    · ext1 s
      simp [compRadius, ofMap, hi, hf i j hi]

end RectilinearFamily

namespace DiscsInMembers

variable {n l : ℕ} {a : SimplexCategory} {X Y : SegalGamma} {T : Fin Y.card → FramedMember n a}

/-- Discs which forget the points forgotten by an idempotent are unchanged by it. -/
theorem precomp_ofMap_eq_self {π : X ⟶ X} (hπ : SegalGamma.IsInjOff π)
    (d : DiscsInMembers T X l)
    (hh : ∀ i, π.toFun i = some i ∨ π.toFun i = none ∧ d.map.toFun i = none) :
    d.precomp (RectilinearFamily.ofMap n π hπ l) = d := by
  refine DiscsInMembers.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)) rfl fun i h₁ h₂ ↦ ?_
  · show (π.toFun i).bind d.map.toFun = _
    rcases hh i with hi | ⟨hi, hi'⟩ <;> rw [hi]
    exacts [rfl, hi'.symm]
  · have hi : π.toFun i = some i := (hh i).resolve_right fun h ↦ h₂ h.2
    simp only [precomp, RectilinearFamily.ofMap, hi, Option.get_some]
    exact DiscMap.precomp_id _

end DiscsInMembers

namespace FamilyTuple

variable {n k : ℕ} (T : FamilyTuple n) {e : Fin k → Fin T.index.card}

/-- The tuple of the members at the points in the image of a map. -/
def part (e : Fin k → Fin T.index.card) : FamilyTuple n where
  simplex := T.simplex
  index := SegalGamma.mk k
  member a := T.member (e a)
  transports a := T.transports (e a)

/-- The inclusion of a part of a tuple. -/
def ofPart (he : Function.Injective e) : T.part e ⟶ T where
  simplexMap := 𝟙 _
  map := SegalGamma.partIncl e
  isOpenPart i j h := by
    obtain rfl : e i = j := Option.some.inj h
    exact FramedMember.IsOpenPart.refl _
  disjoint i i' j hne h h' :=
    absurd (he ((Option.some.inj h).trans (Option.some.inj h').symm)) hne

/-- The projection onto a part of a tuple. -/
noncomputable def toPart (he : Function.Injective e) : T ⟶ T.part e where
  simplexMap := 𝟙 _
  map := SegalGamma.partProj e
  isOpenPart i j h := by
    obtain rfl : e j = i := (he.isPartialInv j i).1 h
    exact FramedMember.IsOpenPart.refl _
  disjoint i i' j hne h h' :=
    absurd (((he.isPartialInv j i).1 h).symm.trans ((he.isPartialInv j i').1 h')) hne

end FamilyTuple

namespace DiscsAndFamilies

open coherentNerve in
/-- The part of an object at the points in the image of a map. -/
noncomputable def part {n k : ℕ} (B : DiscsAndFamilies n)
    {e : Fin k → Fin (index B.obj).card} (he : Function.Injective e) : Retract B :=
  match B, e, he with
  | .inl _, e, he =>
    { obj := DiscsAndFamilies.of (.inl (SegalGamma.mk k))
      incl := DiscsAndFamiliesHom.discs
        (RectilinearFamily.ofMap n (SegalGamma.partIncl e) (SegalGamma.isInjOff_partIncl he) _)
      proj := DiscsAndFamiliesHom.discs
        (RectilinearFamily.ofMap n (SegalGamma.partProj e) (SegalGamma.isInjOff_partProj he) _)
      incl_proj := congrArg DiscsAndFamiliesHom.discs
        (RectilinearFamily.ofMap_comp _ _ |>.trans
          ((RectilinearFamily.ofMap_congr (SegalGamma.partIncl_comp_partProj he) _
            (SegalGamma.isInjOff_id _)).trans RectilinearFamily.ofMap_id)) }
  | .inr T, e, he =>
    { obj := DiscsAndFamilies.of (.inr (T.part e))
      incl := DiscsAndFamiliesHom.families (T.ofPart he)
      proj := DiscsAndFamiliesHom.families (T.toPart he)
      incl_proj := congrArg DiscsAndFamiliesHom.families
        (FamilyTuple.hom_ext (Category.id_comp _) (SegalGamma.partIncl_comp_partProj he)) }

variable {n k : ℕ} {A B : DiscsAndFamilies n} {e : Fin k → Fin (index A.obj).card}
  (he : Function.Injective e)

/-- After the inclusion of a part a map keeps the points which it keeps in the part. -/
theorem indexMap_part_incl_ne_none {Z : SegalGamma} (φ : index A.obj ⟶ Z)
    (hφ : ∀ a, φ.toFun (e a) ≠ none) :
    ∀ i, (indexMap (part A he).incl ≫ φ).toFun i ≠ none := by
  rcases A with X | T <;> exact hφ

/-- The projection onto a part forgets the points outside it. -/
theorem indexMap_part_proj_eq_none {j : Fin (index A.obj).card} (hj : ∀ a, e a ≠ j) :
    (indexMap (part A he).proj).toFun j = none := by
  rcases A with X | T <;> exact SegalGamma.partProj_eq_none he hj

/-- On discs the idempotent of a part forgets the points outside it. -/
theorem idem_part_discs {X : SegalGamma} {e : Fin k → Fin X.card} (he : Function.Injective e)
    (L : SimplexCategoryᵒᵖ) :
    (part (DiscsAndFamilies.of (.inl X) : DiscsAndFamilies n) he).idem L =
      DiscsAndFamiliesHom.discs (RectilinearFamily.ofMap n
        (SegalGamma.partProj e ≫ SegalGamma.partIncl e)
        ((SegalGamma.isInjOff_partProj he).comp (SegalGamma.isInjOff_partIncl he)) _) :=
  congrArg DiscsAndFamiliesHom.discs (RectilinearFamily.ofMap_comp
    (SegalGamma.isInjOff_partProj he) (SegalGamma.isInjOff_partIncl he))

/-- A map which forgets the points outside a part does not change under the idempotent of it. -/
theorem idem_part_comp {L : SimplexCategoryᵒᵖ} (h : (A ⟶[SSet.{0}] B).obj L)
    (hh : ∀ i, (∀ a, e a ≠ i) → (indexMap h).toFun i = none) :
    coherentNerve.compAt ((part A he).idem L) h = h := by
  have hcases : ∀ i, (SegalGamma.partProj e ≫ SegalGamma.partIncl e).toFun i = some i ∨
      (SegalGamma.partProj e ≫ SegalGamma.partIncl e).toFun i = none ∧
        (indexMap h).toFun i = none := fun i ↦
    (SegalGamma.partProj_comp_partIncl_cases he i).imp_right fun h' ↦ ⟨h'.1, hh i h'.2⟩
  rcases A with X | T
  · refine (congrArg (coherentNerve.compAt · h) (idem_part_discs he L)).trans ?_
    change DiscsAndFamiliesHom.comp _ h = h
    cases h with
    | discs f => exact congrArg DiscsAndFamiliesHom.discs (f.ofMap_comp_eq_self _ hcases)
    | embedding d => exact congrArg DiscsAndFamiliesHom.embedding (d.precomp_ofMap_eq_self _ hcases)
  · change DiscsAndFamiliesHom.comp _ h = h
    cases h with
    | families φ =>
      refine congrArg DiscsAndFamiliesHom.families (FamilyTuple.hom_ext
        ((congrArg (· ≫ φ.simplexMap) (Category.id_comp _)).trans (Category.id_comp _))
        (SegalGamma.Hom.ext (funext fun i ↦ ?_)))
      show ((SegalGamma.partProj e ≫ SegalGamma.partIncl e).toFun i).bind φ.map.toFun = _
      rcases hcases i with hi | ⟨hi, hi'⟩ <;> rw [hi]
      exacts [rfl, hi'.symm]

/-- A map between families of discs into a part is unchanged when followed by the idempotent of
it. -/
theorem comp_idem_part {X Y : SegalGamma} {e : Fin k → Fin Y.card} (he : Function.Injective e)
    {L : SimplexCategoryᵒᵖ} (f : ((DiscsAndFamilies.of (.inl X) : DiscsAndFamilies n) ⟶[SSet.{0}]
      DiscsAndFamilies.of (.inl Y)).obj L)
    (hf : ∀ i j, (indexMap f).toFun i = some j → ∃ a, e a = j) :
    coherentNerve.compAt f ((part (DiscsAndFamilies.of (.inl Y) : DiscsAndFamilies n) he).idem L) =
      f := by
  refine (congrArg (coherentNerve.compAt f) (idem_part_discs he L)).trans ?_
  change DiscsAndFamiliesHom.comp f _ = f
  cases f with
  | discs g =>
    refine congrArg DiscsAndFamiliesHom.discs (g.comp_ofMap_eq_self _ fun i j hij ↦ ?_)
    obtain ⟨a, rfl⟩ := hf i j hij
    exact (SegalGamma.partProj_comp_partIncl_cases he (e a)).resolve_right fun h ↦ h.2 a rfl

end DiscsAndFamilies

end Canon
