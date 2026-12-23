/-
The odd part of the cochains of a two sheeted space as the cochains of one sheet.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.CochainFunctor
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.OddCochains

/-!
# The odd part of cochains and a sheet

Let `τ` exchange the sheets of `E` and `s : B → E` choose one.  Any complex that includes in the
cochains of `E` as those negated by `τ` is carried isomorphically to the cochains of `B` by pull
back along `s`; so its homology is the singular cohomology of `B`, naturally, and the other choice
of sheet gives the opposite identification.

## Main results

* `FarTopology.SkeinFloer.IsOddPartInclusion`, `FarTopology.SkeinFloer.sheetEquiv`.
* `FarTopology.SkeinFloer.homologyMap_sheetEquiv`: naturality.
* `FarTopology.SkeinFloer.sheetEquiv_otherSheet`: the other sheet gives the opposite.
-/

open CategoryTheory Limits Opposite AlgebraicTopology Simplicial

noncomputable section

namespace FarTopology.SkeinFloer

variable {k : Type} [Field k] {E B : TopCat.{0}}

/-- A map to the cochains of `E` that includes the cochains negated by `τ`. -/
def IsOddPartInclusion (τ : E ⟶ E) {K : CochainComplex (ModuleCat.{0} k) ℤ}
    (ι : K ⟶ (cochainFunctor k).obj (op E)) : Prop :=
  ∀ i, Function.Injective (ι.f i) ∧
    ∀ x, x ∈ Set.range (ι.f i) ↔ ((cochainFunctor k).map τ.op).f i x = -x

/-- The projection, the change of sheet and the section of a trivialised double cover. -/
structure IsSheet (p : E ⟶ B) (τ : E ⟶ E) (s : B ⟶ E) : Prop where
  t2 : T2Space E
  section_proj : s ≫ p = 𝟙 B
  deck_proj : τ ≫ p = p
  deck_deck : τ ≫ τ = 𝟙 E
  cover : ∀ e, e = s (p e) ∨ e = τ (s (p e))
  free : ∀ b, τ (s b) ≠ s b

/-- The other section is a sheet, too. -/
theorem IsSheet.other {p : E ⟶ B} {τ : E ⟶ E} {s : B ⟶ E} (h : IsSheet p τ s) :
    IsSheet p τ (s ≫ τ) where
  t2 := h.t2
  section_proj := by rw [Category.assoc, h.deck_proj, h.section_proj]
  deck_proj := h.deck_proj
  deck_deck := h.deck_deck
  cover e := by
    have hτ : τ (τ (s (p e))) = s (p e) := ConcreteCategory.congr_hom h.deck_deck _
    rcases h.cover e with he | he
    · exact Or.inr (he.trans hτ.symm)
    · exact Or.inl he
  free b := fun hb => h.free b ((ConcreteCategory.congr_hom h.deck_deck (s b)).symm.trans hb).symm

variable {p : E ⟶ B} {τ : E ⟶ E} {s : B ⟶ E} {K : CochainComplex (ModuleCat.{0} k) ℤ}
  {ι : K ⟶ (cochainFunctor k).obj (op E)}

/-- Pull-back of odd cochains along the sheet. -/
abbrev sheetHom (ι : K ⟶ (cochainFunctor k).obj (op E)) (s : B ⟶ E) :
    K ⟶ (cochainFunctor k).obj (op B) :=
  ι ≫ (cochainFunctor k).map s.op

/-- Pull-back along a sheet is an isomorphism from the odd part to the cochains of the base. -/
theorem isIso_sheetHom (h : IsSheet p τ s) (hι : IsOddPartInclusion τ ι) :
    IsIso (sheetHom ι s) := by
  have := h.t2
  suffices ∀ i, IsIso ((sheetHom ι s).f i) from HomologicalComplex.Hom.isIso_of_components _
  intro i
  rw [ConcreteCategory.isIso_iff_bijective]
  obtain ⟨hinj, hrange⟩ := hι i
  rcases lt_or_ge i 0 with hi | hi
  · have hz := isZero_cochainFunctor_X k E hi
    have hzB := isZero_cochainFunctor_X k B hi
    have := ModuleCat.subsingleton_of_isZero hz
    have := ModuleCat.subsingleton_of_isZero hzB
    exact ⟨fun x y _ => hinj (Subsingleton.elim _ _), fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    let eE := cochainFunctorXEquiv k E n
    let eB := cochainFunctorXEquiv k B n
    obtain ⟨hi1, hs1⟩ := bijective_restrict_oddCochains (R := k) (A := k) (n := n)
      (τ := τ.hom) (p := p.hom) (s := s.hom) (congrArg TopCat.Hom.hom h.section_proj)
      (congrArg TopCat.Hom.hom h.deck_proj) (congrArg TopCat.Hom.hom h.deck_deck) h.cover h.free
    have hf : ∀ x, eB ((sheetHom ι s).f (n : ℤ) x) =
        singularCochainMap k k n s.hom (eE (ι.f (n : ℤ) x)) :=
      fun x => cochainFunctorXEquiv_map k s.hom n _
    have hodd : ∀ y, y ∈ Set.range (ι.f (n : ℤ)) ↔ eE y ∈ oddCochains k k τ.hom n :=
      fun y => by
        rw [hrange, mem_oddCochains_iff, ← cochainFunctorXEquiv_map, ← map_neg]
        exact eE.injective.eq_iff.symm
    refine ⟨fun x y hxy => hinj (eE.injective ?_), fun y => ?_⟩
    · exact congrArg Subtype.val (@hi1 ⟨_, (hodd _).1 ⟨x, rfl⟩⟩
        ⟨_, (hodd _).1 ⟨y, rfl⟩⟩
        ((hf x).symm.trans ((congrArg eB hxy).trans (hf y))))
    · obtain ⟨⟨φ, hφ⟩, hφy⟩ := hs1 (eB y)
      obtain ⟨x, hx⟩ := (hodd (eE.symm φ)).2 (by rw [LinearEquiv.apply_symm_apply]; exact hφ)
      refine ⟨x, eB.injective ((hf x).trans ?_)⟩
      rw [hx, LinearEquiv.apply_symm_apply]
      exact hφy

/-- **The homology of the odd part is the cohomology of a sheet.** -/
def sheetEquiv (h : IsSheet p τ s) (hι : IsOddPartInclusion τ ι) (n : ℕ) :
    singularCohomologyB k B k n ≃ₗ[k] ↥(K.homology (n : ℤ)) :=
  (cochainHomologyEquiv k B n).trans
    ((HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
      (@asIso _ _ _ _ (sheetHom ι s) (isIso_sheetHom h hι))).symm.toLinearEquiv

/-- The class in the odd part is the one whose pull-back to the sheet is the given class. -/
theorem homologyMap_sheetHom_sheetEquiv (h : IsSheet p τ s) (hι : IsOddPartInclusion τ ι)
    (n : ℕ)
    (c : singularCohomologyB k B k n) :
    HomologicalComplex.homologyMap (sheetHom ι s) (n : ℤ) (sheetEquiv h hι n c) =
      cochainHomologyEquiv k B n c :=
  Iso.inv_hom_id_apply ((HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
    (@asIso _ _ _ _ (sheetHom ι s) (isIso_sheetHom h hι))) _

/-- The odd part has no homology in negative degrees. -/
theorem IsSheet.isZero_homology_of_neg (h : IsSheet p τ s) (hι : IsOddPartInclusion τ ι) {j : ℤ}
    (hj : j < 0) : IsZero (K.homology j) := by
  have := isIso_sheetHom h hι
  exact (ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_cochainFunctor_X k B hj)).of_iso
    ((HomologicalComplex.homologyFunctor _ _ j).mapIso (asIso (sheetHom ι s)))

/-- Classes of the odd part agree when their pull-backs to the sheet do. -/
theorem injective_homologyMap_sheetHom (h : IsSheet p τ s) (hι : IsOddPartInclusion τ ι)
    (n : ℤ) :
    Function.Injective (HomologicalComplex.homologyMap (sheetHom ι s) n) := by
  have := isIso_sheetHom h hι
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

variable {E' B' : TopCat.{0}} {p' : E' ⟶ B'} {τ' : E' ⟶ E'} {s' : B' ⟶ E'}
  {K' : CochainComplex (ModuleCat.{0} k) ℤ} {ι' : K' ⟶ (cochainFunctor k).obj (op E')}

/-- **Naturality**: a map of odd parts induced by a map of covers that respects the sheets is
pull-back along the map of the bases. -/
theorem homologyMap_sheetEquiv (h : IsSheet p τ s) (hι : IsOddPartInclusion τ ι)
    (h' : IsSheet p' τ' s') (hι' : IsOddPartInclusion τ' ι') (g : E' ⟶ E) (g₀ : B' ⟶ B)
    (hg : s' ≫ g = g₀ ≫ s) (m : K ⟶ K')
    (hm : m ≫ ι' = ι ≫ (cochainFunctor k).map g.op)
    (n : ℕ)
    (c : singularCohomologyB k B k n) :
    HomologicalComplex.homologyMap m (n : ℤ) (sheetEquiv h hι n c) =
      sheetEquiv h' hι' n (singularCohomologyB.map k k n g₀.hom c) := by
  apply injective_homologyMap_sheetHom h' hι' (n : ℤ)
  have e : m ≫ sheetHom ι' s' = sheetHom ι s ≫ (cochainFunctor k).map g₀.op := by
    rw [sheetHom, sheetHom, ← Category.assoc, hm, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hg]
  rw [homologyMap_sheetHom_sheetEquiv, ← ModuleCat.comp_apply,
    ← HomologicalComplex.homologyMap_comp, e, HomologicalComplex.homologyMap_comp,
    ModuleCat.comp_apply, homologyMap_sheetHom_sheetEquiv]
  exact cochainHomologyEquiv_map k g₀.hom n c

/-- **The other sheet gives the opposite classes.** -/
theorem sheetEquiv_otherSheet (h : IsSheet p τ s) (hι : IsOddPartInclusion τ ι) (n : ℕ)
    (c : singularCohomologyB k B k n) :
    sheetEquiv h.other hι n c = -sheetEquiv h hι n c := by
  apply injective_homologyMap_sheetHom h.other hι (n : ℤ)
  have hneg : ι ≫ (cochainFunctor k).map τ.op = -ι :=
    HomologicalComplex.Hom.ext <| funext fun i => ModuleCat.hom_ext <|
      LinearMap.ext fun x => ((hι i).2 _).1 ⟨x, rfl⟩
  have e : sheetHom ι (s ≫ τ) = -sheetHom ι s := by
    rw [sheetHom, op_comp, Functor.map_comp, ← Category.assoc, hneg, Preadditive.neg_comp]
  rw [homologyMap_sheetHom_sheetEquiv, e, HomologicalComplex.homologyMap_neg, map_neg]
  refine Eq.symm ?_
  show - -(HomologicalComplex.homologyMap (sheetHom ι s) (n : ℤ) (sheetEquiv h hι n c)) = _
  rw [neg_neg, homologyMap_sheetHom_sheetEquiv]

end FarTopology.SkeinFloer
