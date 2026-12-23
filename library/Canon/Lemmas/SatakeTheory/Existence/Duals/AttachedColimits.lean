import Canon.Lemmas.SatakeTheory.Existence.Duals.StrataClasses

/-!
# Joins of values after colimits of objects

Joining a value after an object is an exact functor of the object and preserves sums, as soon as
transport of tuples to one colour is so in each member of the tuple.

## Main results

* `SatakeTheory.restrictsTo_positionMap`: the members of a tuple are restrictions.
* `SatakeTheory.OneLabelFunctor.keepsColimits_of_transport`
-/

universe t w v₁ u₁ v₂ u₂ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated ZeroObject InfinityCat
  LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

/-- The map to a member of a tuple is a restriction of its colour to itself. -/
theorem restrictsTo_positionMap (X : FactorisationOperad.{w}) (b : Fin X.index.card) :
    RestrictsTo (positionMap X b) b ⊥ (X.colour b).cluster where
  existsUnique c := ⟨b, positionIndex_self b c, fun _ h => eq_of_positionIndex h⟩
  surjective a c h j := by
    obtain rfl := eq_of_positionIndex h
    exact ⟨j, rfl⟩
  isHecke_eq a c h := by
    obtain rfl := eq_of_positionIndex h
    rfl
  exists_label := ⟨(0 : Fin 1), positionIndex_self b 0, fun _ => Subsingleton.elim (α := Fin 1) _ _,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- The only member of a tuple with one colour. -/
theorem positionMap_single (d : FactorisationColour.{w}) :
    positionMap (single d) (0 : Fin 1) = 𝟙 (single d) :=
  hom_ext_of_sends (fun a i => by
      obtain rfl := Subsingleton.elim (α := Fin 1) 0 a
      exact ⟨(0 : Fin 1), i, sends_positionMap (Y := single d) (0 : Fin 1) i 0, rfl, rfl⟩)
    (fun _ => 0) (followsRank_of_injective (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) _)
    (followsRank_of_injective (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) _)

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {hP : HasTuples P}
  {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}

/-- **Joining a value is exact and preserves sums** when transport does so in each member. -/
theorem keepsColimits_of_transport (M : h.stratification.Realisation P)
    (H : ∀ {X Y : FactorisationOperad.{w}} {f : X ⟶ Y} {b : Fin X.index.card}
      {c : Fin Y.index.card}, (∀ c', c' = c) → f.index b = some c → ∀ A : 𝒯 X,
        ∃ G : 𝒯 (single (X.colour b)) ⥤ 𝒯 Y, IsExactFunctor G ∧
          (∀ J : Type t, PreservesColimitsOfShape (Discrete J) G) ∧ ∀ B : 𝒯 X,
            (∀ b' ≠ b, Nonempty ((T (positionMap X b')).obj B ≅ (T (positionMap X b')).obj A)) →
              Nonempty ((T f).obj B ≅ G.obj ((T (positionMap X b)).obj B))) :
    F.KeepsColimits.{t} hP M := fun d hd V l => by
  have hd₀ : forgetStep (single d) =
      positionMap (addStep (single d)) (keptStep (single d) (0 : Fin 1)) :=
    (Category.comp_id _).symm.trans ((congrArg (forgetStep (single d) ≫ ·)
      (positionMap_single d)).symm.trans (forgetStep_positionMap (single d) (0 : Fin 1)))
  obtain ⟨E, ε, hε⟩ := M.exists_iso (F.toFunctor.obj V) (F.obj_toFunctor V)
  have key (N : 𝒯 (single d)) : ∃ (A : 𝒯 (addStep (single d)))
      (i : F.add hP ((M.incl _).obj N) V ≅ (M.incl _).obj A),
        P.IsHomLift (𝟙 (addStep (single d))) i.hom ∧
          Nonempty ((T (positionMap _ (keptStep (single d) (0 : Fin 1)))).obj A ≅ N) ∧
            Nonempty ((T (addedStep _)).obj A ≅ E) := by
    obtain ⟨A, i, hi⟩ := M.exists_iso _ (F.obj_add hP (M.obj_incl N) V)
    obtain ⟨e, -⟩ := M.exists_iso_of_isStronglyCocartesian _
      (M.isStronglyCocartesian_comp_push hi _) _
      (hd₀ ▸ F.isStronglyCocartesian_base hP (M.obj_incl N))
    obtain ⟨e', -⟩ := M.exists_iso_of_isStronglyCocartesian _
      (M.isStronglyCocartesian_comp_push hi _) _
      (isStronglyCocartesian_comp (F.isStronglyCocartesian_added hP (M.obj_incl N) (V := V))
        (.of_isIso P (𝟙 _) ε.hom) (Category.comp_id _).symm)
    exact ⟨A, i, hi, ⟨e⟩, ⟨e'⟩⟩
  obtain ⟨A, -, -, -, ⟨a⟩⟩ := key 0
  obtain ⟨G, hG, hG', hT⟩ := H (f := attachStep hd l (Equiv.swap 0 1))
    (b := keptStep (single d) (0 : Fin 1)) (c := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) rfl A
  refine ⟨G, hG, hG', fun N => ?_⟩
  obtain ⟨B, i, hi, ⟨e⟩, ⟨b⟩⟩ := key N
  obtain ⟨g⟩ := hT B (Fin.cases (fun _ => ⟨b ≪≫ a.symm⟩) fun x hx => absurd (by
    rw [Subsingleton.elim (α := Fin 1) x 0]) hx)
  let j := (M.incl _).mapIso (g ≪≫ G.mapIso e)
  have : P.IsHomLift (𝟙 (single d)) j.hom := M.isHomLift _
  exact ⟨_, isStronglyCocartesian_comp (M.isStronglyCocartesian_comp_push hi _)
    (.of_isIso P (𝟙 (single d)) j.hom) (Category.comp_id _).symm⟩

end OneLabelFunctor

end SatakeTheory

end
