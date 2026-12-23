/-
The total complex applies a functor to complexes of colours term by term.
-/
import Canon.FoamCategories.Kirby.BandSum.ComplexColour
import Canon.Lemmas.StatementNotions.KirbyComplexColours.TotalHomotopy

/-!
# Functors applied term by term exist and are unique

For a functor of tuples of shifted tensor powers that is additive in each variable, the total
complex applies it to tuples of complexes term by term, and every functor that does is isomorphic
to the total complex.

## Main results

* `FoamCat.KirbyComplexes.isTermwiseExtension_totalFunctor`: existence.
* `FoamCat.KirbyComplexes.nonempty_iso_totalFunctor`: uniqueness.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace FoamCat

variable {r : ℕ}

/-- A functor additive in each entry takes integral multiples out of all entries. -/
theorem AdditiveInEach.map_zsmul_univ {C : Type*} [Category C] [Preadditive C] {E : Type*}
    [Category E] [Preadditive E] {F : (Fin r → C) ⥤ E} (hF : AdditiveInEach F)
    {A B : Fin r → C} (c : Fin r → ℤ) (f : A ⟶ B) :
    F.map (fun i => c i • f i : A ⟶ B) = (∏ i, c i) • F.map f := by
  let M : MultilinearMap ℤ (fun i => A i ⟶ B i) (F.obj A ⟶ F.obj B) :=
    { toFun := fun g => F.map g
      map_update_add' := fun {_} g i a b => by convert hF g i a b
      map_update_smul' := fun {inst} g i a b => by
        obtain rfl : inst = instDecidableEqFin r := Subsingleton.elim _ _
        exact hF.map_update_zsmul g i a b }
  exact M.map_smul_univ c f

namespace KirbyComplexes

variable {k : Type} [CommRing k] {E : Type u} [Category.{v} E] [Preadditive E]
  {Φ : (Fin r → ShiftedDottedTL k) ⥤ E} (hΦ : AdditiveInEach Φ)

/-- The summands of the differential at a pair of tuples of places. -/
theorem koszul_map_apply (X : Fin r → Strict (ShiftedDottedTL k)) (i : Fin r)
    (s t : ∀ j, Place (X j)) :
    (gradedTuple hΦ).map (koszul X i) s t =
      ((∑ j with j < i, ((s j).1 : ℤ)).negOnePow : ℤ) • Φ.map (fun j =>
        if j = i then ((cx (X j)).d (s j).1 (t j).1) (s j).2 (t j).2
        else (𝟙 (flatObj (X j)).mat : (flatObj (X j)).mat ⟶ _) (s j) (t j)) := by
  classical
  have hsign : ∀ S : Finset (Fin r),
      ((∑ j ∈ S, ((s j).1 : ℤ)).negOnePow : ℤ) = ∏ j ∈ S, (((s j).1 : ℤ).negOnePow : ℤ) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Int.negOnePow_add, Units.val_mul, ih]
  rw [hsign, Finset.prod_filter, ← hΦ.map_zsmul_univ]
  refine congrArg Φ.map (funext fun j => ?_)
  show (koszulAt (X j) j i).hom (s j) (t j) = _
  rcases lt_trichotomy j i with h | h | h
  · rw [koszulAt_of_lt h, if_pos h, if_neg h.ne]
    rfl
  · subst h
    rw [koszulAt_self, if_neg (lt_irrefl _), if_pos rfl, one_zsmul]
    rfl
  · rw [koszulAt_of_gt h, if_neg (lt_asymm h), if_neg h.ne', one_zsmul]
    rfl

/-- The differential of the total complex is that of the application term by term. -/
theorem totalComplex_d (X : Fin r → ComplexColour k) (n : ℤ) :
    (totalComplex hΦ (strictOf X)).d n (n + 1) = termDiff Φ X n := by
  refine Mat_.hom_ext _ _ fun z w => ?_
  refine (levelIncl_comp_levelProj_apply (totalDiff hΦ (strictOf X)) z w).trans ?_
  let entry : ((bigTotal hΦ).obj (strictOf X) ⟶ (bigTotal hΦ).obj (strictOf X)) →+
      (((bigTotal hΦ).obj (strictOf X)).X z.1 ⟶ ((bigTotal hΦ).obj (strictOf X)).X w.1) :=
    AddMonoidHom.mk' (fun M => M z.1 w.1) fun _ _ => rfl
  show entry (totalDiff hΦ (strictOf X)) = _
  rw [totalDiff, map_sum]
  refine Finset.sum_congr rfl fun i _ => (koszul_map_apply hΦ _ i z.1 w.1).trans ?_
  refine congrArg (_ • ·) (congrArg Φ.map (funext fun j => ?_))
  rcases eq_or_ne j i with rfl | hji
  · exact (if_pos rfl).trans (if_pos rfl).symm
  · refine (if_neg hji).trans (Eq.trans ?_ (if_neg hji).symm)
    unfold termUnit
    by_cases e : z.1 j = w.1 j
    · refine (dif_pos e).trans (Eq.symm ?_)
      split
      · rfl
      · exact absurd e ‹_›
    · refine (dif_neg e).trans (Eq.symm ?_)
      split
      · exact absurd ‹_› e
      · rfl

/-- **Existence**: the total complex applies `Φ` term by term. -/
theorem isTermwiseExtension_totalFunctor : IsTermwiseExtension Φ (totalFunctor hΦ) := by
  refine ⟨fun X => totalComplex hΦ (strictOf X), fun _ _ => rfl, fun _ => Iso.refl _,
    fun X n => ?_, fun X Y f => ?_⟩
  · exact (Category.id_comp _).trans ((Category.comp_id _).trans (totalComplex_d hΦ X n))
  · let f' : strictOf X ⟶ strictOf Y := fun j => InducedCategory.homMk (f j)
    refine ⟨totalMap hΦ f', fun n => ?_, ?_⟩
    · refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
      refine Mat_.hom_ext _ _ fun z w => ?_
      refine (levelIncl_comp_levelProj_apply ((bigTotal hΦ).map f') z w).trans ?_
      exact congrArg Φ.map (funext fun j => flatMap_apply (f' j) (z.1 j) (w.1 j))
    · exact (quotient_totalMap_eq hΦ _ f' fun j => quotient_representatives _ j).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Conjugation by an equality is absorbed on the left. -/
theorem eqToHom_comp_conj {a a' b b' : Mat_ E} (h : a = a') (h' : b = b') (f : a ⟶ b) :
    eqToHom h ≫ eqToHom h.symm ≫ f ≫ eqToHom h' = f ≫ eqToHom h' := by
  subst h h'
  simp

/-- **Uniqueness**: a functor that applies `Φ` term by term is the total complex. -/
theorem nonempty_iso_totalFunctor
    {Θ : (Fin r → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ E)}
    (hΘ : IsTermwiseExtension Φ Θ) : Nonempty (Θ ≅ totalFunctor hΦ) := by
  obtain ⟨C, hC, e, hd, hmap⟩ := hΘ
  let ι (X : Fin r → ComplexColour k) : C X ≅ totalComplex hΦ (strictOf X) :=
    HomologicalComplex.Hom.isoOfComponents (fun n => eqToIso (hC X n)) fun n m h => by
      obtain rfl : n + 1 = m := h
      rw [totalComplex_d, ← hd X n]
      exact eqToHom_comp_conj (hC X n) (hC X (n + 1)) _
  refine ⟨NatIso.ofComponents (fun X => ObjectProperty.isoMk _
    (e X ≪≫ (HomotopyCategory.quotient (Mat_ E) (ComplexShape.up ℤ)).mapIso (ι X)))
      fun {X Y} φ => ObjectProperty.hom_ext _ ?_⟩
  obtain ⟨g, hg, hΘg⟩ := hmap X Y fun j => (φ j).hom.out
  have hφ : (fun j => ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map (φ j).hom.out) :
      X ⟶ Y) = φ := funext fun j => ObjectProperty.hom_ext _
    (HomotopyCategory.quotient_map_out (φ j).hom)
  rw [hφ] at hΘg
  have hgt : g ≫ (ι Y).hom = (ι X).hom ≫ totalMap hΦ (representatives φ) := by
    ext n : 1
    have hterm : (totalMap hΦ (representatives φ)).f n = termMap Φ (fun j => (φ j).hom.out) n := by
      refine Mat_.hom_ext _ _ fun z w => ?_
      refine (levelIncl_comp_levelProj_apply ((bigTotal hΦ).map (representatives φ)) z w).trans ?_
      exact congrArg Φ.map (funext fun j => flatMap_apply (representatives φ j) (z.1 j) (w.1 j))
    show g.f n ≫ eqToHom (hC Y n) = eqToHom (hC X n) ≫ (totalMap hΦ (representatives φ)).f n
    rw [hterm, ← hg n]
    exact (eqToHom_comp_conj (hC X n) (hC Y n) _).symm
  show (Θ.map φ).hom ≫ (e Y).hom ≫ (HomotopyCategory.quotient _ _).map (ι Y).hom =
    ((e X).hom ≫ (HomotopyCategory.quotient _ _).map (ι X).hom) ≫
      (HomotopyCategory.quotient _ _).map (totalMap hΦ (representatives φ))
  rw [hΘg]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, hgt]

end KirbyComplexes

end FoamCat

end
