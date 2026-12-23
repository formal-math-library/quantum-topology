import Canon.Lemmas.CategoryTheory.MonoidalWordFull
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.DegreeOne
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Functors that are full on functions

Let `P : C₀ ⥤ C` and `F : C ⥤ D` be functors such that the maps from the shifts of `F (P u)` to
`F (P u)` are generated in degree one.  If `F` is full on the maps of degree one from `P u` to
itself, then it is full on the maps of all degrees, and on the maps from `P V` to `P u`, where `V`
is a coproduct of shifts of `u`.

## Main results

* `CategoryTheory.GeneratedInDegreeOne.surjective_map`: fullness in all degrees.
* `CategoryTheory.surjective_map_of_isColimit`: fullness at coproducts.
* `CategoryTheory.exists_ne_zero_of_splitting`: the new map of a split unit of an adjunction.
-/

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory

/-- **Fullness at coproducts.** -/
theorem surjective_map_of_isColimit {C₀ C D J : Type*} [Category* C₀] [Category* C] [Category* D]
    (P : C₀ ⥤ C) (F : C ⥤ D) {B : C} {V : C₀} {Y : J → C₀} {i : ∀ j, Y j ⟶ V}
    (hi : IsColimit (Cofan.mk V i)) [PreservesColimitsOfShape (Discrete J) P]
    [PreservesColimitsOfShape (Discrete J) (P ⋙ F)]
    (h : ∀ j, Function.Surjective (F.map : (P.obj (Y j) ⟶ B) → _)) :
    Function.Surjective (F.map : (P.obj V ⟶ B) → _) := fun y => by
  choose x hx using fun j => h j (F.map (P.map (i j)) ≫ y)
  have hP := isColimitCofanMkObjOfIsColimit P _ i hi
  refine ⟨Cofan.IsColimit.desc hP x, Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (P ⋙ F) _ i hi) _ _ fun j => ?_⟩
  refine Eq.trans ?_ (hx j)
  exact (F.map_comp _ _).symm.trans (congrArg F.map (Cofan.IsColimit.fac hP x j))

section Shifts

variable {C₀ C D : Type*} [Category* C₀] [Category* C] [Category* D] [HasShift C ℤ]

/-- Maps of degree one, as maps from an object to the image of a shift. -/
theorem exists_shiftEquiv [Preadditive C] [HasShift C₀ ℤ] [(shiftFunctor C (1 : ℤ)).Additive]
    (P : C₀ ⥤ C) [P.CommShift ℤ] (u : C₀) {O : C} (c : P.obj u = O) :
    ∃ θ : (O ⟶ P.obj (u⟦(-1 : ℤ)⟧)) →+ ((P.obj u)⟦(1 : ℤ)⟧ ⟶ P.obj u), Function.Bijective θ ∧
      ∀ (a : u ⟶ u) x, θ ((eqToHom c.symm ≫ P.map a ≫ eqToHom c) ≫ x) =
        (P.map a)⟦(1 : ℤ)⟧' ≫ θ x := by
  let i : (P.obj (u⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ≅ P.obj u :=
    (shiftFunctor C (1 : ℤ)).mapIso ((P.commShiftIso (-1 : ℤ)).app u) ≪≫
      (shiftFunctorCompIsoId C (-1 : ℤ) 1 (neg_add_cancel 1)).app _
  refine ⟨.mk' (fun x => (eqToHom c ≫ x)⟦(1 : ℤ)⟧' ≫ i.hom) fun x y => ?_,
    ⟨fun x y h => ?_, fun y => ?_⟩, fun a x => ?_⟩
  · rw [Preadditive.comp_add, Functor.map_add, Preadditive.add_comp]
  · exact (cancel_epi _).1 ((shiftFunctor C (1 : ℤ)).map_injective ((cancel_mono i.hom).1 h))
  · obtain ⟨z, hz⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (y ≫ i.inv)
    exact ⟨eqToHom c.symm ≫ z, by simp [hz]⟩
  · subst c
    simp

variable [HasShift D ℤ] {F : C ⥤ D} [F.CommShift ℤ] {A B : C}

/-- A functor that is full on the maps between two objects is so on the maps between their
shifts. -/
theorem surjective_map_shift (h : Function.Surjective (F.map : (A ⟶ B) → _)) (n : ℤ) :
    Function.Surjective (F.map : (A⟦n⟧ ⟶ B⟦n⟧) → _) := fun y => by
  obtain ⟨z, hz⟩ := (shiftFunctor D n).map_surjective
    ((F.commShiftIso n).inv.app A ≫ y ≫ (F.commShiftIso n).hom.app B)
  obtain ⟨x, rfl⟩ := h z
  refine ⟨x⟦n⟧' , ?_⟩
  rw [← cancel_mono ((F.commShiftIso n).hom.app B), F.commShiftIso_hom_naturality, hz]
  simp

variable [Preadditive C] [Preadditive D] {P : C₀ ⥤ C} {u : C₀} {d : ℕ}

/-- **Fullness on functions of all degrees** follows from fullness in degree one. -/
theorem GeneratedInDegreeOne.surjective_map [F.Additive] (h : GeneratedInDegreeOne (P ⋙ F) u d)
    (h₁ : Function.Surjective (F.map : ((P.obj u)⟦(1 : ℤ)⟧ ⟶ P.obj u) → _)) (n : ℤ) :
    Function.Surjective (F.map : ((P.obj u)⟦n⟧ ⟶ P.obj u) → _) := by
  obtain hn | ⟨m, rfl⟩ : n < 0 ∨ ∃ m : ℕ, n = m := by
    obtain hn | hn := lt_or_ge n 0
    · exact .inl hn
    · exact .inr (Int.eq_ofNat_of_zero_le hn)
  · refine fun x => ⟨0, ?_⟩
    rw [F.map_zero, ← cancel_epi ((F.commShiftIso n).inv.app (P.obj u)), comp_zero]
    exact (h.eq_zero n hn _).symm
  induction m with
  | zero =>
    refine F.surjective_map_of_iso ((shiftFunctorZero C ℤ).app _).symm (Iso.refl _) fun y => ?_
    obtain ⟨a, ha⟩ := h.map_surjective y
    exact ⟨P.map a, ha⟩
  | succ m ih =>
    obtain ⟨v, hv⟩ := h.exists_generators
    choose w hw using fun j => h₁ ((F.commShiftIso (1 : ℤ)).hom.app _ ≫ v j)
    refine F.surjective_map_of_iso ((shiftFunctorAdd' C (m : ℤ) 1 (m + 1) rfl).app _).symm
      (Iso.refl _) fun y => ?_
    obtain ⟨g, hg⟩ := hv m (((F.commShiftIso (m : ℤ)).inv.app (P.obj u))⟦(1 : ℤ)⟧' ≫
      (F.commShiftIso (1 : ℤ)).inv.app _ ≫ y)
    choose b hb using fun j => ih ((F.commShiftIso (m : ℤ)).hom.app _ ≫ g j)
    refine ⟨∑ j, (b j)⟦(1 : ℤ)⟧' ≫ w j, ?_⟩
    rw [F.map_sum, ← cancel_epi ((F.commShiftIso (1 : ℤ)).inv.app _),
      ← cancel_epi (((F.commShiftIso (m : ℤ)).inv.app (P.obj u))⟦(1 : ℤ)⟧' ), hg,
      Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := (F.commShiftIso (1 : ℤ)).inv.naturality (b j)
    dsimp only [Functor.comp_map] at e
    rw [F.map_comp, hw, ← reassoc_of% e, hb, ← Functor.map_comp_assoc]
    simp

end Shifts

section New

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D]

/-- A split unit of an adjunction gives a map that is not zero. -/
theorem exists_ne_zero_of_splitting [Preadditive C] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {u w : C}
    {q : G.obj (F.obj u) ⟶ w} {h : adj.unit.app u ≫ q = 0} (S : (ShortComplex.mk _ _ h).Splitting)
    [F.Additive] (hw : 𝟙 w ≠ 0) : ∃ v : F.obj w ⟶ F.obj u, v ≠ 0 := by
  have := adj.right_adjoint_additive
  refine ⟨(adj.homEquiv _ _).symm S.s, fun h => hw ?_⟩
  have hs : S.s = 0 := by
    rw [← (adj.homEquiv _ _).apply_symm_apply S.s, h, adj.homEquiv_unit, G.map_zero, comp_zero]
  rw [← S.s_g, hs]
  exact zero_comp

/-- Transfer of a map that is not zero along functors. -/
theorem exists_ne_zero_of_comp_iso {A B : Type*} [Category* A] [Category* B] [Preadditive B]
    {F : A ⥤ B} {F' : C ⥤ D} (L : A ⥤ C) (L' : B ⥤ D) [L'.Full] [L'.Additive]
    (i : F ⋙ L' ≅ L ⋙ F') {u w : A} {u' w' : C} (e : L.obj u ≅ u') (j : L.obj w ≅ w')
    (h : ∃ v : F'.obj w' ⟶ F'.obj u', v ≠ 0) : ∃ v : F.obj w ⟶ F.obj u, v ≠ 0 := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨v', hv'⟩ := L'.map_surjective
    (i.hom.app w ≫ F'.map j.hom ≫ v ≫ F'.map e.inv ≫ i.inv.app u)
  refine ⟨v', fun h => hv ?_⟩
  rw [h, L'.map_zero] at hv'
  rw [← cancel_epi (F'.map j.hom), ← cancel_epi (i.hom.app w), ← cancel_mono (F'.map e.inv),
    ← cancel_mono (i.inv.app u)]
  simpa using hv'.symm

end New

end CategoryTheory
