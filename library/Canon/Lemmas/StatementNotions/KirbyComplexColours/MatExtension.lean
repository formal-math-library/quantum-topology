/-
The extension to colours on tuples of formal sums.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.IndEvaluation
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Extension
import Canon.Lemmas.StatementNotions.KirbyComplexColours.TupleMatrices

/-!
# Colour extensions as matrices

Read among ind-objects of formal sums, the extension of a functor to colours takes a tuple of
formal sums to the formal sum of the values at the tuples of summands, naturally.

## Main results

* `FoamCat.KirbyComplexes.nonempty_iso_tupleMatrix`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

attribute [local instance] FoamCat.Indization.preadditive

namespace FoamCat

variable {r : ℕ} {C : Type*} [Category C] [Preadditive C] {E : Type*} [Category E] [Preadditive E]

/-- Following by an additive functor keeps additivity in each entry. -/
theorem AdditiveInEach.comp {F : (Fin r → C) ⥤ E} (hF : AdditiveInEach F) {E' : Type*}
    [Category E'] [Preadditive E'] (J : E ⥤ E') [J.Additive] : AdditiveInEach (F ⋙ J) := by
  intro A B f i g h
  simp only [Functor.comp_map, hF f i g h, Functor.map_add]

/-- Applying an additive functor to all entries first keeps additivity in each entry. -/
theorem AdditiveInEach.pi_comp {G : (Fin r → C) ⥤ E} (hG : AdditiveInEach G) {A : Type*}
    [Category A] [Preadditive A] (K : A ⥤ C) [K.Additive] :
    AdditiveInEach (Functor.pi (fun _ : Fin r => K) ⋙ G) := by
  intro X Y f i g h
  have key : ∀ x : X i ⟶ Y i, (Functor.pi fun _ : Fin r => K).map (Function.update f i x) =
      Function.update ((Functor.pi fun _ : Fin r => K).map f) i (K.map x) :=
    fun x => funext fun j => Function.apply_update (fun _ => fun y => K.map y) f i x j
  simp only [Functor.comp_map, key, Functor.map_add]
  exact hG _ i _ _

namespace KirbyComplexes

/-- Functors additive in each entry on tuples of formal sums are isomorphic as soon as their
restrictions to tuples of objects are. -/
theorem nonempty_iso_of_mat {G G' : (Fin r → Mat_ C) ⥤ E} (hG : AdditiveInEach G)
    (hG' : AdditiveInEach G')
    (t : Functor.pi (fun _ : Fin r => Mat_.embedding C) ⋙ G ≅
      Functor.pi (fun _ : Fin r => Mat_.embedding C) ⋙ G') : Nonempty (G ≅ G') := by
  obtain ⟨β, hβ⟩ := (hG.whiskerLeft_mat_bijective hG').2 t.hom
  obtain ⟨γ, hγ⟩ := (hG'.whiskerLeft_mat_bijective hG).2 t.inv
  refine ⟨⟨β, γ, (hG.whiskerLeft_mat_bijective hG).1 ?_,
    (hG'.whiskerLeft_mat_bijective hG').1 ?_⟩⟩
  · exact (Functor.whiskerLeft_comp _ _ _).trans ((congrArg₂ (· ≫ ·) hβ hγ).trans t.hom_inv_id)
  · exact (Functor.whiskerLeft_comp _ _ _).trans ((congrArg₂ (· ≫ ·) hγ hβ).trans t.inv_hom_id)

/-- On tuples of objects the functor of formal sums is the given one. -/
def tupleMatrixEmbeddingIso {Φ : (Fin r → C) ⥤ E} (hΦ : AdditiveInEach Φ) :
    Functor.pi (fun _ : Fin r => Mat_.embedding C) ⋙ tupleMatrix hΦ ≅ Φ ⋙ Mat_.embedding E :=
  NatIso.ofComponents
    (fun x =>
      { hom := fun _ _ => 𝟙 (Φ.obj x)
        inv := fun _ _ => 𝟙 (Φ.obj x)
        hom_inv_id := Mat_.hom_ext _ _ fun s t => by
          obtain rfl : s = t := funext fun _ => rfl
          refine ((Mat_.comp_apply (M := (tupleMatrix hΦ).obj fun j => (Mat_.embedding C).obj (x j))
            (N := (Mat_.embedding E).obj (Φ.obj x))
            (K := (tupleMatrix hΦ).obj fun j => (Mat_.embedding C).obj (x j))
            (fun _ _ => 𝟙 (Φ.obj x)) (fun _ _ => 𝟙 (Φ.obj x)) s s).trans
              (Finset.sum_eq_single PUnit.unit (fun _ _ h => absurd rfl h)
                fun h => absurd (Finset.mem_univ _) h)).trans ?_
          exact (Category.id_comp _).trans (Mat_.id_apply_self
            ((tupleMatrix hΦ).obj fun j => (Mat_.embedding C).obj (x j)) s).symm
        inv_hom_id := Mat_.hom_ext _ _ fun u v => by
          refine (Finset.sum_eq_single (fun _ => PUnit.unit)
            (fun _ _ h => absurd (funext fun _ => rfl) h)
            fun h => absurd (Finset.mem_univ _) h).trans ?_
          exact (Category.id_comp _).trans (Mat_.id_apply_self ((Mat_.embedding E).obj (Φ.obj x))
            u).symm })
    fun {x y} f => Mat_.hom_ext _ _ fun s v => by
      refine (Finset.sum_eq_single (fun _ => PUnit.unit)
        (fun _ _ h => absurd (funext fun _ => rfl) h)
        fun h => absurd (Finset.mem_univ _) h).trans ((Category.comp_id _).trans (Eq.symm ?_))
      refine (Mat_.comp_apply (M := (tupleMatrix hΦ).obj fun j => (Mat_.embedding C).obj (x j))
        (N := (Mat_.embedding E).obj (Φ.obj x)) (K := (Mat_.embedding E).obj (Φ.obj y))
        (fun _ _ => 𝟙 (Φ.obj x)) ((Mat_.embedding E).map (Φ.map f)) s v).trans ?_
      exact (Finset.sum_eq_single PUnit.unit (fun _ _ h => absurd rfl h)
        fun h => absurd (Finset.mem_univ _) h).trans (Category.id_comp _)

variable {k : Type} [CommRing k] {D : Type 1} [Category.{0} D] [Preadditive D]
  [HasFiniteBiproducts D] {Φ : (Fin r → ShiftedDottedTL k) ⥤ D}
  {Ψ : (Fin r → AnnularColour k) ⥤ Ind D}

variable (D) in
/-- An ind-object as an ind-object of formal sums. -/
abbrev indToMat : Ind D ⥤ Ind (Mat_ D) :=
  Indization.indExtend (Mat_.embedding D ⋙ Ind.yoneda)

/-- **The extension to colours on tuples of formal sums is the formal sum of the values.** -/
theorem nonempty_iso_tupleMatrix (hΦ : AdditiveInEach Φ)
    (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) :
    Nonempty (Functor.pi (fun _ : Fin r => toKaroubi (AnnularBarNatan k) ⋙ Ind.yoneda) ⋙ Ψ ⋙
      indToMat D ≅ tupleMatrix hΦ ⋙ Ind.yoneda) := by
  have := Indization.yoneda_additive (A := Mat_ D)
  have := Indization.yoneda_additive (A := D)
  obtain ⟨a⟩ := hΨ.restriction
  refine nonempty_iso_of_mat
    (((additiveInEach_restrict hΨ.preservesFiniteCoproducts).pi_comp
      (toKaroubi (AnnularBarNatan k))).comp (indToMat D))
    ((additiveInEach_tupleMatrix hΦ).comp Ind.yoneda) ?_
  exact Functor.isoWhiskerRight a (indToMat D) ≪≫
    Functor.isoWhiskerLeft Φ (Indization.indExtendYonedaIso (Mat_.embedding D ⋙ Ind.yoneda)) ≪≫
      Functor.isoWhiskerRight (tupleMatrixEmbeddingIso hΦ).symm Ind.yoneda

end KirbyComplexes

end FoamCat

end
