import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantFunctions
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.DescendedIso

/-!
# Descent of trivial crystals

Let elements of a functor of sets on the points of a prestack in groupoids exist smooth locally, and
let the prestacks of families of elements have constant functions.  Crystals that are trivial on the
elements are isomorphic if they are so on the elements: every isomorphism there descends.

## Main results

* `SatakeTheory.nonempty_iso_of_constantFunctions`.
* `SatakeTheory.eq_one_of_constantFunctions`: classes that are trivial on the elements.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRham deRhamMap elementsPrestack elementsProj dmodPullback)

noncomputable section

namespace SatakeTheory

/-- The two images of an arrow under functors that agree before and after it are one arrow. -/
theorem arrowMk_map_eq_of_injective {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {G : A ⥤ B} {T₀ T₁ : B ⥤ C} {K : C ⥤ D} (h : G ⋙ T₀ = G ⋙ T₁)
    (h' : T₀ ⋙ K = T₁ ⋙ K) {M N : A}
    (hK : Function.Injective (K.map : (T₀.obj (G.obj M) ⟶ T₀.obj (G.obj N)) → _))
    (φ : G.obj M ⟶ G.obj N) : Arrow.mk (T₀.map φ) = Arrow.mk (T₁.map φ) := by
  obtain ⟨ψ, hψ⟩ := exists_arrowMk_map_eq (𝟭 C) Function.surjective_id
    (CategoryTheory.Functor.congr_obj h M).symm (CategoryTheory.Functor.congr_obj h N).symm
    (T₁.map φ)
  refine (congrArg Arrow.mk (hK (Arrow.mk_injective _ _ ?_))).trans hψ
  exact (arrowMk_map_of_eq h' φ).trans (arrowMk_map_congr K hψ).symm

variable {k : Type u} [Field k] {P : ClassicalPrestack k} (F : P.obj ⥤ Type u)

/-- The constant pairs of elements. -/
def constantPair : (elementsPrestack P (families F (Fin 1))).toBasedCategory ⥤ᵇ
    (elementsPrestack P (families F (Fin 2))).toBasedCategory where
  toFunctor := CategoryOfElements.map
    { app := fun _ => TypeCat.ofHom fun s _ => s 0
      naturality := fun _ _ _ => rfl }
  w := rfl

theorem member_comp_elementsProj {ι : Type} (i : ι) :
    (member F i).comp (elementsProj P F) = elementsProj P (families F ι) := rfl

theorem constantPair_comp_member (i : Fin 2) :
    (constantPair F).comp (member F i) = member F (0 : Fin 1) := rfl

variable [CharZero k]

theorem hoPullback_comp {A B C : ClassicalPrestack k} (a : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (b : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    hoPullback b ⋙ hoPullback a = hoPullback (a.comp b) :=
  (sheafPullback_comp _ _).symm

/-- A sheaf that is trivial on the elements is trivial on their families. -/
theorem nonempty_iso_unitSheaf_families (m : ℕ) {M : (QCoh (deRham P) : SSet.{u + 1}) _⦋0⦌}
    (hM : pullbackClass (deRhamMap (elementsProj P F)) (sheafClass M) = 1) : Nonempty (hoObj
      ((dmodPullback (elementsProj P (families F (Fin (m + 1))))).app _ M) ≅ unitSheaf _) := by
  have h := congrArg (pullbackClass (deRhamMap (member F (0 : Fin (m + 1))))) hM
  rw [pullbackClass_pullbackClass, map_one] at h
  exact sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
    (Eq.trans h (sheafClass_structureSheaf _).symm))

/-- **The two pullbacks to pairs of a map of sheaves that are trivial on the elements agree.** -/
theorem arrowMk_hoPullback_member
    (h₁ : HasConstantFunctions (deRham (elementsPrestack P (families F (Fin 1)))))
    (h₂ : HasConstantFunctions (deRham (elementsPrestack P (families F (Fin 2)))))
    {M N : (QCoh (deRham P) : SSet.{u + 1}) _⦋0⦌}
    (hM : Nonempty ((hoPullback (elementsProj P (families F (Fin 2)))).obj (hoObj M) ≅ unitSheaf _))
    (hN : Nonempty ((hoPullback (elementsProj P (families F (Fin 2)))).obj (hoObj N) ≅ unitSheaf _))
    (φ : (hoPullback (elementsProj P F)).obj (hoObj M) ⟶
      (hoPullback (elementsProj P F)).obj (hoObj N)) :
    Arrow.mk ((hoPullback (member F (0 : Fin 2))).map φ) =
      Arrow.mk ((hoPullback (member F (1 : Fin 2))).map φ) := by
  obtain ⟨a⟩ := hM
  obtain ⟨b⟩ := hN
  have hm (i : Fin 2) : hoPullback (elementsProj P F) ⋙ hoPullback (member F i) =
      hoPullback (elementsProj P (families F (Fin 2))) :=
    (hoPullback_comp (member F i) (elementsProj P F)).trans
      (congrArg hoPullback (member_comp_elementsProj F i))
  have hc (i : Fin 2) : hoPullback (member F i) ⋙ hoPullback (constantPair F) =
      hoPullback (member F (0 : Fin 1)) :=
    (hoPullback_comp (constantPair F) (member F i)).trans
      (congrArg hoPullback (constantPair_comp_member F i))
  refine arrowMk_map_eq_of_injective (K := hoPullback (constantPair F)) ((hm 0).trans (hm 1).symm)
    ((hc 0).trans (hc 1).symm) ?_ φ
  let f := deRhamMap (constantPair F)
  let a' := eqToIso (CategoryTheory.Functor.congr_obj (hm 0) (hoObj M)) ≪≫ a
  let b' := eqToIso (CategoryTheory.Functor.congr_obj (hm 0) (hoObj N)) ≪≫ b
  exact h₂.injective_map h₁ f a' b'

/-- **Isomorphisms between crystals that are trivial on elements descend**, when elements exist
smooth locally and their families have constant functions. -/
theorem nonempty_iso_of_constantFunctions
    (hF : ∀ x : P.obj, IsReduced (P.p.obj x) → ∀ p : PrimeSpectrum (P.p.obj x),
      ∃ (y : P.obj) (m : x ⟶ y), Nonempty (F.obj y) ∧ (P.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom))
    (hfun : ∀ m : ℕ, HasConstantFunctions
      (deRham (elementsPrestack P (families F (Fin (m + 1))))))
    {M N : (QCoh (deRham P) : SSet.{u + 1}) _⦋0⦌}
    (hM : pullbackClass (deRhamMap (elementsProj P F)) (sheafClass M) = 1)
    (hN : pullbackClass (deRhamMap (elementsProj P F)) (sheafClass N) = 1) :
    Nonempty (hoObj M ≅ hoObj N) := by
  have hMN : ∀ A ∈ ({M, N} : Set _),
      pullbackClass (deRhamMap (elementsProj P F)) (sheafClass A) = 1 := by
    rintro A (rfl | rfl)
    exacts [hM, hN]
  obtain ⟨φ⟩ := sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ M).symm.trans
    (hM.trans (hN.symm.trans (pullbackClass_sheafClass _ N))))
  exact nonempty_iso_of_elements F hF (fun A hA B hB m => (hfun m).exists_filler_mapSpace
      (nonempty_iso_unitSheaf_families F m (hMN A hA))
      (nonempty_iso_unitSheaf_families F m (hMN B hB))) φ
    (arrowMk_hoPullback_member F (hfun 0) (hfun 1) (nonempty_iso_unitSheaf_families F 1 hM)
      (nonempty_iso_unitSheaf_families F 1 hN) φ.hom)

/-- **Classes that are trivial on elements are trivial**, when elements exist smooth locally and
their families have constant functions. -/
theorem eq_one_of_constantFunctions
    (hF : ∀ x : P.obj, IsReduced (P.p.obj x) → ∀ p : PrimeSpectrum (P.p.obj x),
      ∃ (y : P.obj) (m : x ⟶ y), Nonempty (F.obj y) ∧ (P.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom))
    (hfun : ∀ m : ℕ, HasConstantFunctions
      (deRham (elementsPrestack P (families F (Fin (m + 1))))))
    {c : SheafClasses (deRham P)} (hc : pullbackClass (deRhamMap (elementsProj P F)) c = 1) :
    c = 1 := by
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  have h1 := sheafClass_structureSheaf (deRham P)
  rw [← h1]
  exact sheafClass_eq_iff.2 (nonempty_iso_of_constantFunctions F hF hfun hc
    ((congrArg _ h1).trans (map_one _)))

end SatakeTheory

end
