import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalFunctors
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LanglandsPairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto

/-!
# Functors that keep the colours of crystals

A functor of modules with colours that keeps the colours keeps those of crystals on tuples of points
of a curve.  So does a functor that changes the colours along a map of families, if the map is the
identity on crystals.

## Main definitions

* `SatakeTheory.MainEquivalence.ColouredFunctor.crystals`: functors that keep the colours.
* `SatakeTheory.MainEquivalence.CrystalFunctor.ofMap`: functors that change the colours.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement
  AlgebraicGeometry InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory.MainEquivalence

private theorem map_eq_of_full {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
    {J : 𝒜 ⥤ ℬ} [J.Full] {U V : ℬ ⥤ 𝒞} (h : J ⋙ U = J ⋙ V) {b b' : ℬ} (hb : ∃ a, J.obj a = b)
    (hb' : ∃ a, J.obj a = b') (e : V.obj b = U.obj b) (e' : U.obj b' = V.obj b') (ψ : b ⟶ b') :
    eqToHom e ≫ U.map ψ ≫ eqToHom e' = V.map ψ := by
  obtain ⟨a, rfl⟩ := hb
  obtain ⟨a', rfl⟩ := hb'
  obtain ⟨ψ, rfl⟩ := J.map_surjective ψ
  exact (Functor.congr_hom h.symm ψ).symm

private theorem isStronglyCocartesian_comp {𝒮 𝒳 : Type*} [Category* 𝒮] [Category* 𝒳]
    {p : 𝒳 ⥤ 𝒮} {S T : 𝒮} {a b d : 𝒳} (i : a ≅ b) (hi : p.IsHomLift (𝟙 T) i.hom)
    {f : b ⟶ d} (hf : p.IsStronglyCocartesian (𝟙 S) f) :
    p.IsStronglyCocartesian (𝟙 S) (i.hom ≫ f) := by
  obtain rfl : T = S :=
    (@IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hi).symm.trans
      (@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ hf.toIsHomLift)
  exact (Category.comp_id (𝟙 T)) ▸ (inferInstance : p.IsStronglyCocartesian (𝟙 T ≫ 𝟙 T) (i.hom ≫ f))

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {𝒴 𝒴₁ : Type*} [Category* 𝒴] [Category* 𝒴₁] {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}}
  {P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {F : 𝒴 ⥤ 𝒴₁}

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- Sheaves on tuples over a base colour are among those over tuples of base colours. -/
theorem exists_obj_tupleSheaves_ι {n : ℕ} {a : hoFunctor.obj (tupleFamily X)}
    (h : (indexFunctor (tupleFamily.proj X)).obj a = baseColour.{u + 1} n) :
    ∃ b, (mapHo (tupleSheaves X).ι).obj b = a := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  have hx : ∀ a, ((x.1.obj 0).colour a).isHecke = false := by
    have h' : x.1.obj 0 = baseColour.{u + 1} n := h
    rw [h']
    exact fun _ => rfl
  exact ⟨hoObj ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hx⟩, rfl⟩

private theorem isStronglyCocartesian_map {𝒮 𝒳 𝒳' : Type*} [Category* 𝒮] [Category* 𝒳]
    [Category* 𝒳'] {p₀ : 𝒳 ⥤ 𝒮} {p : 𝒳' ⥤ 𝒮} {s : 𝒳 ⥤ 𝒳'} (hs : s ⋙ p = p₀) {S : 𝒮} {a b : 𝒳}
    {f : a ⟶ b} (hf : p₀.IsStronglyCocartesian (𝟙 S) f) {a' b' : 𝒳'} (e : a' = s.obj a)
    (e' : s.obj b = b') : p.IsStronglyCocartesian (𝟙 S) (eqToHom e ≫ s.map f ≫ eqToHom e') := by
  subst hs e e'
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (s ⋙ p) (𝟙 S) f
  have := isHomLift_map_of_comp s p (𝟙 S) f
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  infer_instance

private theorem conj_comp {𝒴 𝒴₁ 𝒳 𝒳' : Type*} [Category* 𝒴] [Category* 𝒴₁] [Category* 𝒳]
    [Category* 𝒳'] {F : 𝒴 ⥤ 𝒴₁} {c₀ : 𝒴 ⥤ 𝒳} {c : 𝒴₁ ⥤ 𝒳'} {s : 𝒳 ⥤ 𝒳'} (hc : F ⋙ c = c₀ ⋙ s)
    {y z : 𝒴} (h : z ⟶ y) {a : 𝒳} (f : c₀.obj y ⟶ a) {a' : 𝒳'} (e : s.obj a = a') :
    eqToHom (Functor.congr_obj hc z) ≫ s.map (c₀.map h ≫ f) ≫ eqToHom e =
      c.map (F.map h) ≫ eqToHom (Functor.congr_obj hc y) ≫ s.map f ≫ eqToHom e := by
  subst e
  have h' := Functor.congr_hom hc h
  simp only [Functor.comp_map] at h'
  simp [h']

private theorem conj_map {𝒳 𝒳' : Type*} [Category* 𝒳] [Category* 𝒳'] {s : 𝒳 ⥤ 𝒳'} {a b d : 𝒳}
    {ψ : b ⟶ d} {b' d' : 𝒳'} {e : b' = s.obj b} {e' : s.obj d = d'} {ψ' : b' ⟶ d'}
    (h : eqToHom e ≫ s.map ψ ≫ eqToHom e' = ψ') {a' : 𝒳'} (f : a ⟶ b) (g : a' = s.obj a) :
    eqToHom g ≫ s.map (f ≫ ψ) ≫ eqToHom e' = (eqToHom g ≫ s.map f ≫ eqToHom e.symm) ≫ ψ' := by
  subst h
  simp

/-- **Functors that keep the colours** keep those of crystals. -/
def ColouredFunctor.crystals {E : SSet.{u + 1}} {p : E ⟶ nerve FactorisationOperad.{u + 1}}
    {g : tupleFamily X ⟶ E} (hg : g ≫ p = tupleFamily.proj X) {c₀ : 𝒴 ⥤ hoFunctor.obj E}
    {c : 𝒴₁ ⥤ hoFunctor.obj E} (hF : ColouredFunctor (indexFunctor p) P₀ c₀ P c F) :
    CrystalFunctor P₀ hg c₀ P hg c F hm where
  keepsLifts := hF.keepsLifts
  colour γ := hF.colours.hom.app _ ≫ γ
  isStronglyCocartesian_colour h :=
    isStronglyCocartesian_comp (hF.colours.app _) (hF.isHomLift_colours _) h
  colour_comp h γ := (hF.colours.hom.naturality_assoc h γ).symm
  colour_map _ _ := (Category.assoc _ _ _).symm

variable {E₀ E : SSet.{u + 1}} {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀} {g : tupleFamily X ⟶ E}
  {s : E₀ ⟶ E}

/-- A map that is the identity on sheaves on tuples of base colours keeps crystals. -/
theorem obj_crystal_eq (hs' : (tupleSheaves X).ι ≫ g₀ ≫ s = (tupleSheaves X).ι ≫ g) {n : ℕ}
    (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))) :
    (mapHo s).obj ((mapHo g₀).obj ((tupleCrystal X n hm).obj A).1) =
      (mapHo g).obj ((tupleCrystal X n hm).obj A).1 := by
  obtain ⟨b, hb⟩ := exists_obj_tupleSheaves_ι ((tupleCrystal X n hm).obj A).2
  rw [← hb]
  exact Functor.congr_obj (show mapHo (tupleSheaves X).ι ⋙ mapHo g₀ ⋙ mapHo s =
    mapHo (tupleSheaves X).ι ⋙ mapHo g by
      rw [← mapHo_comp, ← mapHo_comp, ← mapHo_comp, hs']) b

/-- **Functors that change the colours** along a map `s` that is the identity on crystals. -/
def CrystalFunctor.ofMap (hg₀ : g₀ ≫ p₀ = tupleFamily.proj X) (hg : g ≫ p = tupleFamily.proj X)
    (hs : s ≫ p = p₀) (hs' : (tupleSheaves X).ι ≫ g₀ ≫ s = (tupleSheaves X).ι ≫ g)
    {c₀ : 𝒴 ⥤ hoFunctor.obj E₀} {c : 𝒴₁ ⥤ hoFunctor.obj E}
    (hF : KeepsLifts P₀ P PlainOperator.toHecke F) (hc : F ⋙ c = c₀ ⋙ mapHo s) :
    CrystalFunctor P₀ hg₀ c₀ P hg c F hm where
  keepsLifts := hF
  colour {y _ A} γ := eqToHom (Functor.congr_obj hc y) ≫ (mapHo s).map γ ≫
    eqToHom (obj_crystal_eq hs' A)
  isStronglyCocartesian_colour h := isStronglyCocartesian_map
    (s := mapHo s) ((mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor hs)) h _ _
  colour_comp h γ := conj_comp hc h γ _
  colour_map {y m n A B} γ ψ := by
    have := (isCoCartesianFibration_tupleFamily X).1
    have := quasicategory_of_innerFibration (tupleFamily.proj X)
    have : (mapHo (tupleSheaves X).ι).Full := (OneLabel.full_faithful_fullSubcomplex_ι _).1
    have e := map_eq_of_full (J := mapHo (tupleSheaves X).ι) (U := mapHo g₀ ⋙ mapHo s)
      (V := mapHo g) (by rw [← mapHo_comp, ← mapHo_comp, ← mapHo_comp, hs'])
      (exists_obj_tupleSheaves_ι ((tupleCrystal X m hm).obj A).2)
      (exists_obj_tupleSheaves_ι ((tupleCrystal X n hm).obj B).2) (obj_crystal_eq hs' A).symm
      (obj_crystal_eq hs' B) ψ
    exact conj_map e _ _

end SatakeTheory.MainEquivalence
