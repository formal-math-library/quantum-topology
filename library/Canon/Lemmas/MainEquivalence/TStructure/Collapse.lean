import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees

/-!
# Functors that see each cohomology object in one degree only

Let a homological functor be zero on objects in degrees far from zero, and let it see only one
translate of each cohomology object of `X`. Then its values on the translates of `X` are those on
cohomology objects.

## Main result

* `SatakeTheory.MainEquivalence.nonempty_iso_obj_truncGELE`
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] (t : TStructure C)
  {E : Type*} [Category* E] [Abelian E] (A : C ⥤ E) [A.IsHomological]

omit [IsTriangulated C] in
/-- The middle of a triangle whose ends are killed. -/
theorem isZero_obj_shift_obj₂ {T : Triangle C} (hT : T ∈ distTriang C) {s : ℤ}
    (h₁ : IsZero (A.obj (T.obj₁⟦s⟧))) (h₃ : IsZero (A.obj (T.obj₃⟦s⟧))) :
    IsZero (A.obj (T.obj₂⟦s⟧)) :=
  (A.map_distinguished_exact _ (Triangle.shift_distinguished T hT s)).isZero_of_both_zeros
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

variable {A} {X : C} {s : ℤ}

/-- Truncations from above, from their cohomology objects. -/
theorem isZero_obj_shift_truncLE {p q : ℤ} (hpq : p ≤ q)
    (hp : IsZero (A.obj (((t.truncLE p).obj X)⟦s⟧)))
    (h : ∀ j, p < j → j ≤ q → IsZero (A.obj (((t.truncGELE j j).obj X)⟦s⟧))) :
    IsZero (A.obj (((t.truncLE q).obj X)⟦s⟧)) := by
  induction q, hpq using Int.leInduction with
  | base => exact hp
  | succ q hpq ih =>
    have := t.isIso_truncLE_map_truncLEι_app q (q + 1) (by lia) X
    let e := asIso ((t.truncLE q).map ((t.truncLEι (q + 1)).app X))
    exact isZero_obj_shift_obj₂ A (t.triangleLEGE_distinguished q (q + 1) rfl _)
      ((ih fun j hj hj' => h j hj (by lia)).of_iso (A.mapIso ((shiftFunctor C s).mapIso e)))
      (h (q + 1) (by lia) le_rfl)

/-- Truncations from below, from their cohomology objects. -/
theorem isZero_obj_shift_truncGE {p q : ℤ} (hpq : p ≤ q)
    (hq : IsZero (A.obj (((t.truncGE q).obj X)⟦s⟧)))
    (h : ∀ j, p ≤ j → j < q → IsZero (A.obj (((t.truncGELE j j).obj X)⟦s⟧))) :
    IsZero (A.obj (((t.truncGE p).obj X)⟦s⟧)) := by
  induction p, hpq using Int.leInductionDown with
  | base => exact hq
  | pred p hpq ih =>
    have := t.isIso_truncGE_map_truncGEπ_app p (p - 1) (by lia) X
    let e := asIso ((t.truncGE p).map ((t.truncGEπ (p - 1)).app X))
    exact isZero_obj_shift_obj₂ A (t.triangleLEGE_distinguished (p - 1) p (by lia) _)
      ((h (p - 1) le_rfl (by lia)).of_iso (A.mapIso ((shiftFunctor C s).mapIso
        ((t.truncGELEIsoLEGE (p - 1) (p - 1)).app X).symm)))
      ((ih fun j hj hj' => h j (by lia) hj').of_iso (A.mapIso ((shiftFunctor C s).mapIso e.symm)))

/-- **Functors that see each cohomology object in one degree only**: let `A` be homological and
zero on objects in degrees far from zero. If `A` of the translates of each cohomology object of `X`
is zero but for one translate, then `A` of a translate of `X` is that of a cohomology object. -/
theorem nonempty_iso_obj_truncGELE {N : ℤ} (hle : ∀ X, t.IsLE X (-N) → IsZero (A.obj X))
    (hge : ∀ X, t.IsGE X N → IsZero (A.obj X)) {e : ℤ}
    (h : ∀ j i : ℤ, i ≠ e → IsZero (A.obj (((t.truncGELE j j).obj X)⟦j + i⟧))) (j : ℤ) :
    Nonempty (A.obj (X⟦j + e⟧) ≅ A.obj (((t.truncGELE j j).obj X)⟦j + e⟧)) := by
  have h' (l s : ℤ) (hs : s ≠ l + e) : IsZero (A.obj (((t.truncGELE l l).obj X)⟦s⟧)) := by
    have := h l (s - l) (by lia)
    rwa [add_sub_cancel] at this
  have hLE (l s : ℤ) (hs : l + e < s) : IsZero (A.obj (((t.truncLE l).obj X)⟦s⟧)) := by
    refine isZero_obj_shift_truncLE t (p := min l (s - N)) (min_le_left _ _) (hle _ ?_)
      fun j _ hj => h' j s (by lia)
    have := t.isLE_shift ((t.truncLE (min l (s - N))).obj X) (min l (s - N)) s (min l (s - N) - s)
    exact t.isLE_of_le _ (min l (s - N) - s) _ (by lia)
  have hGE (l s : ℤ) (hs : s < l + e) : IsZero (A.obj (((t.truncGE l).obj X)⟦s⟧)) := by
    refine isZero_obj_shift_truncGE t (q := max l (s + N)) (le_max_left _ _) (hge _ ?_)
      fun j hj _ => h' j s (by lia)
    have := t.isGE_shift ((t.truncGE (max l (s + N))).obj X) (max l (s + N)) s (max l (s + N) - s)
    exact t.isGE_of_ge _ _ (max l (s + N) - s) (by lia)
  have h₁ := isIso_map_mor₁ A (t.triangleLEGE_distinguished j (j + 1) rfl X) (m := j + e)
    (hGE _ _ (by lia)) (hGE _ _ (by lia))
  have := t.isIso_truncLE_map_truncLEι_app (j - 1) j (by lia) X
  let i := asIso ((t.truncLE (j - 1)).map ((t.truncLEι j).app X))
  have h₀ (s : ℤ) (hs : j - 1 + e < s) :
      IsZero (A.obj (((t.truncLE (j - 1)).obj ((t.truncLE j).obj X))⟦s⟧)) :=
    (hLE _ s hs).of_iso (A.mapIso ((shiftFunctor C s).mapIso i))
  have h₂ := isIso_map_mor₂ A (t.triangleLEGE_distinguished (j - 1) j (by lia)
    ((t.truncLE j).obj X)) (m := j + e) (h₀ _ (by lia)) (h₀ _ (by lia))
  exact ⟨(@asIso _ _ _ _ _ h₁).symm ≪≫ @asIso _ _ _ _ _ h₂⟩

end SatakeTheory.MainEquivalence
