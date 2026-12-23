import Canon.Lemmas.SatakeTheory.Existence.Duals.SummedJoins
import Canon.Lemmas.SatakeTheory.Existence.TupleSums

/-!
# Joins of a sum of values

Let an object over one label be a sum of values of a functor of one label, and let tuples keep this
sum in their members.  Then a join of copies of the object to one colour is the sum of the joins of
values, and maps out of any join of copies are determined on joins of values.

## Main results

* `SatakeTheory.OneLabelFunctor.isCoveredByJoins_of_keepsSums`
* `SatakeTheory.OneLabelFunctor.madeFrom_valueJoins_of_keepsSums`
-/

universe t w v₁ u₁ v₂ u₂ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- A map of universal images and a transport of them. -/
theorem Stratification.Realisation.map_push {O : Type*} [Category* O] {𝒯 : O → Type*}
    [∀ X, Category* (𝒯 X)] [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ]
    [∀ X, Preadditive (𝒯 X)] [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive]
    [∀ X, Pretriangulated (𝒯 X)] {𝒳 : Type*} [Category* 𝒳] {S : Stratification 𝒯} {P : 𝒳 ⥤ O}
    (M : S.Realisation P) {X Y : O} {J J' : 𝒯 X} {k : J' ⟶ J} {T T' : 𝒳} {t : T' ⟶ T}
    {a : T ⟶ (M.incl X).obj J} {a' : T' ⟶ (M.incl X).obj J'} (hk : a' ≫ (M.incl X).map k = t ≫ a)
    (g : X ⟶ Y) {N : 𝒯 Y} (χ : (S.transport g).obj J ⟶ N) :
    t ≫ (a ≫ (M.push g).app J) ≫ (M.incl Y).map χ =
      a' ≫ (M.push g).app J' ≫ (M.incl Y).map ((S.transport g).map k ≫ χ) := by
  rw [Functor.map_comp, Category.assoc, ← reassoc_of% hk]
  exact congrArg (a' ≫ ·) ((M.push g).naturality_assoc k _)

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} (hP : HasTuples P) {K T : 𝒳} {p : ℕ}

include hP in
/-- The tuple of values with given maps of its members to those of a tuple. -/
theorem exists_valueTuple {m : Fin p → (T ⟶ K)} (hT : P.obj T = steps p)
    (hm : ∀ b, P.IsStronglyCocartesian (singleStep b) (m b)) {V : Fin p → C}
    (k : ∀ b, F.toFunctor.obj (V b) ⟶ K) (hk : ∀ b, P.IsHomLift (𝟙 (steps 1)) (k b)) :
    ∃ (T' : 𝒳) (e : ∀ b, T' ⟶ F.toFunctor.obj (V b)) (t : T' ⟶ T), P.obj T' = steps p ∧
      (∀ b, P.IsStronglyCocartesian (singleStep b) (e b)) ∧ P.IsHomLift (𝟙 (steps p)) t ∧
        ∀ b, t ≫ m b = e b ≫ k b := by
  obtain ⟨T', e, hT', he⟩ := hP.hasStepTuples.exists_tuple (fun b => F.toFunctor.obj (V b))
    fun b => F.obj_toFunctor (V b)
  obtain ⟨t, ⟨ht, htm⟩, -⟩ := hP.hasStepTuples.existsUnique_lift m hT hm (𝟙 (steps p)) hT'
    (fun b => e b ≫ k b) fun b => isHomLift_comp (he b).toIsHomLift (hk b)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact ⟨T', e, t, hT', he, ht, htm⟩

/-- Objects over several steps with values as members are tuples of values. -/
theorem isValueTuple_of_members {V : Fin p → C} (hT : P.obj T = steps p)
    {e : ∀ b, T ⟶ F.toFunctor.obj (V b)}
    (he : ∀ b, P.IsStronglyCocartesian (singleStep b) (e b)) : F.IsValueTuple V T :=
  ⟨hT, fun b => ⟨e b, (selectSteps_eq_positionMap _ : singleStep b = positionMap (steps p) b) ▸
    he b⟩⟩

/-- All inputs of a word are used. -/
theorem index_word_ne_none {X : FactorisationOperad.{w}} {φ : Fin p → HeckeLabel X}
    (hφ : Function.Surjective φ) (o : Equiv.Perm (Fin p)) (a : Fin p) :
    (word φ hφ o).index a ≠ none :=
  Option.some_ne_none _

variable {Λ : Type t} {V : Λ → C} {κ : ∀ l, F.toFunctor.obj (V l) ⟶ K}
  (hκ : ∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) (hs : KeepsSums P κ)

include hP hκ hs

/-- **Maps out of a tuple of copies of a sum of values** are determined on tuples of values. -/
theorem hom_eq_of_keepsSums {V₀ : C} {k₀ : F.toFunctor.obj V₀ ⟶ K}
    (hk₀ : P.IsHomLift (𝟙 (steps 1)) k₀) {m : Fin p → (T ⟶ K)} (hT : P.obj T = steps p)
    (hm : ∀ b, P.IsStronglyCocartesian (singleStep b) (m b)) {d : FactorisationColour.{w}}
    {f : steps p ⟶ single d} {D : 𝒳} {ψ ψ' : T ⟶ D} (hψ : P.IsHomLift f ψ)
    (hψ' : P.IsHomLift f ψ') (h : ∀ ⦃V' : Fin p → C⦄ ⦃T' : 𝒳⦄ (t : T' ⟶ T), F.IsValueTuple V' T' →
      P.IsHomLift (𝟙 (steps p)) t → t ≫ ψ = t ≫ ψ') : ψ = ψ' := by
  obtain ⟨q, g, φ, hφ, o, rfl⟩ := exists_select_word f
  obtain ⟨T₁, s, hs₁⟩ := hP.hasImages (selectSteps g) T hT
  obtain ⟨ψ₁, hψ₁, rfl⟩ := exists_fac hs₁ hψ rfl
  obtain ⟨ψ₂, hψ₂, rfl⟩ := exists_fac hs₁ hψ' rfl
  refine congrArg (s ≫ ·) ?_
  choose m₁ hm₁ e₁ using fun i => exists_fac hs₁ (hm (g i)).toIsHomLift
    (selectSteps_singleStep g i).symm
  -- the values at the inputs that are used, and a value elsewhere
  let S := Σ W : C, {k : F.toFunctor.obj W ⟶ K // P.IsHomLift (𝟙 (steps 1)) k}
  let y (x : Fin q → Λ) : Fin p → S :=
    Function.extend g (fun i => ⟨V (x i), κ (x i), hκ _⟩) fun _ => ⟨V₀, k₀, hk₀⟩
  have hy (x : Fin q → Λ) (i : Fin q) : y x (g i) = ⟨V (x i), κ (x i), hκ _⟩ :=
    g.injective.extend_apply _ _ _
  choose T' e t hT' he ht hte using fun x => exists_valueTuple hP hT hm (fun b => (y x b).2.1)
    fun b => (y x b).2.2
  choose F' s' hs' using fun x => hP.hasImages (selectSteps g) (T' x) (hT' x)
  have key (x : Fin q → Λ) (i : Fin q) : ∃ e' : F' x ⟶ F.toFunctor.obj (V (x i)),
      P.IsStronglyCocartesian (singleStep i) e' ∧ t x ≫ s ≫ m₁ i = s' x ≫ e' ≫ κ (x i) := by
    have h₀ : ∀ {z : S} (_ : z = ⟨V (x i), κ (x i), hκ _⟩) (e₀ : T' x ⟶ F.toFunctor.obj z.1),
        P.IsStronglyCocartesian (singleStep (g i)) e₀ → ∃ e' : F' x ⟶ F.toFunctor.obj (V (x i)),
          P.IsStronglyCocartesian (singleStep i) e' ∧ e₀ ≫ z.2.1 = s' x ≫ e' ≫ κ (x i) := by
      rintro _ rfl e₀ h₀
      obtain ⟨e', he', rfl⟩ := exists_fac (hs' x) h₀.toIsHomLift (selectSteps_singleStep g i).symm
      exact ⟨e', isStronglyCocartesian_of_fac (hs' x) he' h₀ (selectSteps_singleStep g i).symm,
        Category.assoc _ _ _⟩
    obtain ⟨e', he', h'⟩ := h₀ (hy x i) (e x (g i)) (he x (g i))
    exact ⟨e', he', by rw [e₁, hte, h']⟩
  choose e' he' hte' using key
  choose t₁ ht₁ h₁ using fun x => exists_fac (hs' x) (isHomLift_comp (ht x) hs₁.toIsHomLift
    (Category.id_comp _).symm) (Category.comp_id _).symm
  have hsum : IsSumOver P (steps q) t₁ := by
    refine hs.isSumOver_tuple hP.hasStepTuples (IsHomLift.codomain_eq P (𝟙 (steps 1)) k₀) hκ
      (IsHomLift.codomain_eq P (selectSteps g) s) m₁ (fun i => isStronglyCocartesian_of_fac hs₁
        (hm₁ i) ((e₁ i).symm ▸ hm (g i)) (selectSteps_singleStep g i).symm) e' he' t₁ ht₁
      fun x i => eq_of_fac (hs' x) (g := singleStep i) ?_ ?_ ?_
    · exact isHomLift_comp (ht₁ x) (hm₁ i) (Category.id_comp _).symm
    · exact isHomLift_comp (he' x i).toIsHomLift (hκ _) (Category.comp_id _).symm
    · rw [reassoc_of% h₁, hte']
  have hl (x) {ψ : T₁ ⟶ D} (hψ : P.IsHomLift (word φ hφ o) ψ) :
      P.IsHomLift (word φ hφ o) (t₁ x ≫ ψ) :=
    isHomLift_comp (ht₁ x) hψ (Category.id_comp _).symm
  refine (hsum (word φ hφ o) (index_word_ne_none hφ o)
    (IsHomLift.codomain_eq P (word φ hφ o) ψ₁) (fun x => t₁ x ≫ ψ₁) fun x => hl x hψ₁).unique
      ⟨hψ₁, fun _ => rfl⟩ ⟨hψ₂, fun x => eq_of_fac (hs' x) (hl x hψ₂) (hl x hψ₁) ?_⟩
  rw [reassoc_of% h₁, reassoc_of% h₁]
  exact (h (t x) (isValueTuple_of_members (hT' x) (he x)) (ht x)).symm

omit hκ hs

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {R : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata R}
  {M : h.stratification.Realisation P} {X : FactorisationOperad.{w}}

/-- The universal image of an object that maps to `T` maps to that of `T`. -/
theorem exists_map_image {f : steps p ⟶ X} {J : 𝒯 X} {a : T ⟶ (M.incl X).obj J}
    (ha : P.IsStronglyCocartesian f a) {T' : 𝒳} {t : T' ⟶ T} (ht : P.IsHomLift (𝟙 (steps p)) t) :
    ∃ (J' : 𝒯 X) (a' : T' ⟶ (M.incl X).obj J') (k : J' ⟶ J), P.IsStronglyCocartesian f a' ∧
      a' ≫ (M.incl X).map k = t ≫ a := by
  obtain ⟨J₀, a₀, ha₀⟩ := hP.hasImages f T' (IsHomLift.domain_eq P (𝟙 (steps p)) t)
  obtain ⟨J', i, hi⟩ := M.exists_iso J₀ (IsHomLift.codomain_eq P f a₀)
  have ha' : P.IsStronglyCocartesian f (a₀ ≫ i.hom) :=
    isStronglyCocartesian_comp ha₀ (.of_isIso P (𝟙 X) i.hom) (Category.comp_id _).symm
  obtain ⟨k, hk, -⟩ := M.existsUnique_desc _ ha' _ (isHomLift_comp ht ha.toIsHomLift
    (Category.id_comp _).symm)
  exact ⟨J', _, k, ha', hk⟩

variable {m : Fin p → (T ⟶ K)} (hK : P.obj K = steps 1) (hT : P.obj T = steps p)
  (hm : ∀ b, P.IsStronglyCocartesian (singleStep b) (m b))

include hκ hs hK hT hm

/-- **Joins of copies of a sum of values are covered by joins of values.** -/
theorem isCoveredByJoins_of_keepsSums {f : steps p ⟶ X} {J : 𝒯 X} {a : T ⟶ (M.incl X).obj J}
    (ha : P.IsStronglyCocartesian f a) : F.IsCoveredByJoins M J := by
  intro d g hg N φ hφ
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : F.toFunctor.obj (𝟙_ C) ⟶ K, P.IsHomLift (𝟙 (steps 1)) k₀ := by
    obtain ⟨A, i, hi⟩ := M.exists_iso (F.toFunctor.obj (𝟙_ C)) (F.obj_toFunctor _)
    obtain ⟨B, j, hj⟩ := M.exists_iso K hK
    have := M.isHomLift (0 : A ⟶ B)
    exact ⟨i.hom ≫ (M.incl _).map 0 ≫ j.inv, by simpa using (inferInstance :
      P.IsHomLift (𝟙 (steps 1) ≫ 𝟙 _ ≫ 𝟙 _) (i.hom ≫ (M.incl (steps 1)).map 0 ≫ j.inv))⟩
  have hα : P.IsStronglyCocartesian (f ≫ g) (a ≫ (M.push g).app J) :=
    isStronglyCocartesian_comp ha (M.isStronglyCocartesian g J) rfl
  have hl (χ : (R g).obj J ⟶ N) :
      P.IsHomLift (f ≫ g) ((a ≫ (M.push g).app J) ≫ (M.incl _).map χ) :=
    isHomLift_comp hα.toIsHomLift (M.isHomLift χ) (Category.comp_id _).symm
  refine (M.existsUnique_desc _ hα _ (hl 0)).unique ?_ rfl
  refine hom_eq_of_keepsSums hP hκ hs hk₀ hT hm (hl φ) (hl 0) fun V' T' t hT' ht => ?_
  obtain ⟨J', a', k, ha', hk⟩ := exists_map_image hP ha ht
  have e : (R g).map k ≫ φ = (R g).map k ≫ 0 := by rw [hφ k ⟨T', a', hT', ha'⟩, comp_zero]
  exact (M.map_push hk g φ).trans ((congrArg (a' ≫ (M.push g).app J' ≫ (M.incl _).map ·) e).trans
    (M.map_push hk g 0).symm)

/-- **Joins of copies of a sum of values to one colour are sums of joins of values.** -/
theorem madeFrom_valueJoins_of_keepsSums {d : FactorisationColour.{w}} {f : steps p ⟶ single d}
    {J : 𝒯 (single d)} {a : T ⟶ (M.incl _).obj J} (ha : P.IsStronglyCocartesian f a) :
    MadeFrom.{t} (F.valueJoins M (single d)) J := by
  obtain ⟨q, g, φ, hφ, o, rfl⟩ := exists_select_word f
  obtain ⟨T₁, s, hs₁⟩ := hP.hasImages (selectSteps g) T hT
  have hT₁ : P.obj T₁ = steps q := IsHomLift.codomain_eq P (selectSteps g) s
  choose m₁ hm₁ e₁ using fun i => exists_fac hs₁ (hm (g i)).toIsHomLift
    (selectSteps_singleStep g i).symm
  have hm₁' (i) : P.IsStronglyCocartesian (singleStep i) (m₁ i) :=
    isStronglyCocartesian_of_fac hs₁ (hm₁ i) ((e₁ i).symm ▸ hm (g i))
      (selectSteps_singleStep g i).symm
  obtain ⟨a₁, ha₁, rfl⟩ := exists_fac hs₁ ha.toIsHomLift rfl
  have ha₁' := isStronglyCocartesian_of_fac hs₁ ha₁ ha rfl
  choose T' e t hT' he ht hte using fun x : Fin q → Λ =>
    exists_valueTuple hP hT₁ hm₁' (fun i => κ (x i)) fun i => hκ (x i)
  choose J' a' k ha' hk using fun x => exists_map_image hP ha₁' (ht x)
  have hsum := hs.isSumOver_tuple hP.hasStepTuples hK hκ hT₁ m₁ hm₁' e he t ht hte
  have key (c : Cofan J') : ∃! χ : J ⟶ c.pt, ∀ x, k x ≫ χ = c.inj x := by
    have hl (x) : P.IsHomLift (word φ hφ o) (a' x ≫ (M.incl _).map (c.inj x)) :=
      isHomLift_comp (ha' x).toIsHomLift (M.isHomLift _) (Category.comp_id _).symm
    obtain ⟨ψ, ⟨hψ, hψt⟩, hu⟩ := hsum (word φ hφ o) (index_word_ne_none hφ o) (M.obj_incl c.pt)
      (fun x => a' x ≫ (M.incl _).map (c.inj x)) hl
    obtain ⟨χ, hχ, hu'⟩ := M.existsUnique_desc a₁ ha₁' ψ hψ
    refine ⟨χ, fun x => (M.existsUnique_desc (a' x) (ha' x) _ (hl x)).unique ?_ rfl, fun χ' h' =>
      hu' χ' (hu _ ⟨isHomLift_comp ha₁ (M.isHomLift χ') (Category.comp_id _).symm, fun x => ?_⟩)⟩
    · rw [Functor.map_comp, reassoc_of% hk, hχ, hψt]
    · rw [← reassoc_of% hk, ← Functor.map_comp, h']
  choose χ hχ hu using key
  exact .sum (Cofan.IsColimit.mk (Cofan.mk J k) χ hχ hu) fun x => .of
    ⟨q, V ∘ x.as, word φ hφ o, T' x.as, a' x.as, isValueTuple_of_members (hT' _) (he _), ha' _⟩

end OneLabelFunctor

end SatakeTheory
