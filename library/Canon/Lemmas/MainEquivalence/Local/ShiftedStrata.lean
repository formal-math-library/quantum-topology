import Canon.Lemmas.SatakeTheory.Existence.Strata.Coaisles

/-!
# Shifts of objects whose strata are bounded

Over a colour an object is glued from its strata.  If the strata belong to the negative classes, and
the stratum over labels apart belongs to them even after a shift, then so does the shifted object:
the other strata are supported on diagonals, where the classes gain one shift.

## Main results

* `SatakeTheory.IsCoaisle.shift_of_strata`: the first shift of an object.
-/

universe v' u' w

open CategoryTheory Limits Pretriangulated LanglandsStatement

namespace SatakeTheory.IsCoaisle

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {X U : FactorisationOperad.{w}}
  {𝒞 : ∀ X, ObjectProperty (𝒯 X)} (h𝒞 : IsCoaisle T 𝒞)

include h𝒞

/-- **The first shift of an object belongs to the class** if its strata do, and the first shift of
the one over labels apart. -/
theorem shift_of_strata (h : HasColourStrata T) {a : Fin X.index.card} (ha : ∀ a', a' = a)
    {o : X ⟶ U} (ho : RestrictsTo o a ⊥ ⊥) {N : 𝒯 X}
    (hN : ∀ {U : FactorisationOperad.{w}} {r : X ⟶ U}, IsUnaryMap r → (∃ c, IsSeparateAt U c) →
      𝒞 U ((T r).obj N)) (hU : 𝒞 U (((T o).obj N)⟦(1 : ℤ)⟧)) : 𝒞 X (N⟦(1 : ℤ)⟧) := by
  refine h.induction ha (N := N) (P := fun G => 𝒞 X (G⟦(1 : ℤ)⟧)) (fun {G} hG hG' => ?_)
    fun {i j} hij hne {G A A' g n δ} hT hG hG' _ hA' => ?_
  · refine h𝒞.of_open ha ho (fun hij hne hf => ?_) ?_
    · obtain ⟨i⟩ := (h.isExact hf.toIsUnaryMap).nonempty_shiftIso G
      exact ((shiftFunctor _ (1 : ℤ)).map_isZero (hG' hij hne hf)).of_iso i
    · obtain ⟨i⟩ := (h.isExact ho.toIsUnaryMap).nonempty_shiftIso G
      refine h𝒞.of_iso i.symm ?_
      rcases hG o ho.toIsUnaryMap ho.exists_isSeparateAt with ⟨⟨j⟩⟩ | hz
      exacts [h𝒞.of_iso ((shiftFunctor _ (1 : ℤ)).mapIso j.symm) hU,
        h𝒞.of_isZero ((shiftFunctor _ (1 : ℤ)).map_isZero hz)]
  · obtain ⟨Y, e, he⟩ := exists_restrictsTo X a (pairSetoid_le.2 hij) le_rfl
    obtain ⟨s, hs, hsu, -, -⟩ := he.exists_label
    refine h𝒞.of_triangle (Triangle.shift_distinguished _ hT 1)
      (h𝒞.of_diagonal ha hij hne he hG' (h𝒞.of_strata h hsu fun {U r} hr hU => ?_)) hA'
    obtain ⟨ι⟩ := h.nonempty_comp e r
    have her := he.toIsUnaryMap.comp hr
    exact h𝒞.of_iso (ι.app G).symm (h𝒞.of_isPartOf hG her hU (hN her hU))

end SatakeTheory.IsCoaisle
