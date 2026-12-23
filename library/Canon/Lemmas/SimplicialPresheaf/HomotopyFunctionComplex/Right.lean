/-
Simplicial resolutions of diagrams of simplicial sets.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.MinimalProd
import Canon.Lemmas.ComplementaryLemmas.TwoCategory.EnrichedEvaluation
import Canon.Lemmas.ComparisonTheorems.InjectiveReplacement
import Canon.Lemmas.ComparisonTheorems.LocalObject.LocalFibrant
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Matching

/-!
# Simplicial resolutions of diagrams

Maps to a Reedy fibrant simplicial diagram turn trivial cofibrations into trivial fibrations.  The
powers of a fibrant replacement by the simplices are a simplicial resolution.

## Main definitions

* `simplexPowers R`: the simplicial diagram of the powers of `R` by the simplices.

## Main results

* `rlp_mapsPrecomp`: maps to a Reedy fibrant simplicial diagram.
* `injectiveFibrations_obj`: a Reedy fibrant simplicial diagram is fibrant in every degree.
* `exists_isSimplicialResolution`: every diagram has a simplicial resolution.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial
open SSet.MappingSpace (cotensor cotensorMap curryEquiv curryEquiv_comp curryEquiv_precomp)
open HigherCat HomotopicalAlgebra SimplicialPresheaf
open scoped SSet.modelCategoryQuillen

noncomputable section

universe u

namespace FurtherNotions.HomotopyFunctionComplex

variable {J : Type u} [SmallCategory J] {A B : J ⥤ SSet.{u}} {Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}}

/-- Maps to a Reedy fibrant simplicial diagram turn a trivial cofibration into a trivial
fibration. -/
theorem rlp_mapsPrecomp
    (hY : ∀ n : ℕ, injectiveFibrations J (SimplicialObject.matchingMap n Y)) (i : A ⟶ B)
    (hi : injectiveCofibrations J i) (hi' : injectiveWeakEquivalences J i) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (mapsPrecomp ((Functor.const SimplexCategory).map i) Y) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (hasLiftingProperty_matchingMap_iff i).1 (hY n i ⟨hi, hi'⟩)

/-- A Reedy fibrant simplicial diagram is fibrant in every degree. -/
theorem injectiveFibrations_obj
    (hY : ∀ n : ℕ, injectiveFibrations J (SimplicialObject.matchingMap n Y)) (n : ℕ) :
    injectiveFibrations J (terminal.from (Y.obj (op ⦋n⦌))) := by
  intro A B i hi
  refine ⟨fun {a _} _ ↦ ?_⟩
  have := rlp_mapsPrecomp hY i hi.1 hi.2 (⊥ : (Δ[n] : SSet.{u}).Subcomplex).ι
    (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[n] : SSet.{u}).Subcomplex).ι
      (mapsPrecomp ((Functor.const SimplexCategory).map i) Y) ((mapsSimplexEquiv n Y).symm a) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  refine CommSq.HasLift.mk' ⟨mapsSimplexEquiv n Y sq.lift, ?_, terminal.hom_ext _ _⟩
  rw [← mapsSimplexEquiv_precomp, sq.fac_right, Equiv.apply_symm_apply]

/-- The simplicial diagram of the **powers of a diagram by the simplices**. -/
def simplexPowers (R : J ⥤ SSet.{u}) : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u} where
  obj n := cotensor (SSet.stdSimplex.obj n.unop) R
  map f := cotensorMap (SSet.stdSimplex.map f.unop) R
  map_id n := by
    ext j : 2
    exact (congrArg (eHomWhiskerRight SSet.{u} · (R.obj j)) (SSet.stdSimplex.map_id n.unop)).trans
      (eHomWhiskerRight_id _ _ _)
  map_comp f g := by
    ext j : 2
    exact (congrArg (eHomWhiskerRight SSet.{u} · (R.obj j))
      (SSet.stdSimplex.map_comp g.unop f.unop)).trans (eHomWhiskerRight_comp _ _ _ _)

/-- The maps from `B` to a power of `R` by a simplex are the simplices of the mapping space. -/
def simplexPowersEquiv (B R : J ⥤ SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (B ⟶ (simplexPowers R).obj n) ≃ (mappingSpace B R).obj n :=
  (curryEquiv (SSet.stdSimplex.obj n.unop) B R).symm.trans SSet.yonedaEquiv

theorem simplexPowersEquiv_curryEquiv (R : J ⥤ SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (μ : SSet.stdSimplex.obj n.unop ⟶ mappingSpace B R) :
    simplexPowersEquiv B R n (curryEquiv _ B R μ) = SSet.yonedaEquiv μ :=
  congrArg SSet.yonedaEquiv ((curryEquiv _ B R).symm_apply_apply μ)

/-- The identification is natural in the simplex. -/
theorem simplexPowersEquiv_map (R : J ⥤ SSet.{u}) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (φ : B ⟶ (simplexPowers R).obj m) :
    simplexPowersEquiv B R n (φ ≫ (simplexPowers R).map f) =
      (mappingSpace B R).map f (simplexPowersEquiv B R m φ) := by
  obtain ⟨μ, rfl⟩ := (curryEquiv (SSet.stdSimplex.obj m.unop) B R).surjective φ
  rw [simplexPowersEquiv_curryEquiv]
  refine (congrArg (simplexPowersEquiv B R n) (curryEquiv_comp _ μ).symm).trans ?_
  rw [simplexPowersEquiv_curryEquiv]
  exact (SSet.yonedaEquiv_naturality f.unop μ).symm

/-- The identification is natural in `B`. -/
theorem simplexPowersEquiv_precomp (i : A ⟶ B) (R : J ⥤ SSet.{u}) {n : SimplexCategoryᵒᵖ}
    (φ : B ⟶ (simplexPowers R).obj n) :
    simplexPowersEquiv A R n (i ≫ φ) =
      (mappingSpacePrecomp i R).app n (simplexPowersEquiv B R n φ) := by
  obtain ⟨μ, rfl⟩ := (curryEquiv (SSet.stdSimplex.obj n.unop) B R).surjective φ
  rw [simplexPowersEquiv_curryEquiv]
  refine (congrArg (simplexPowersEquiv A R n) (curryEquiv_precomp i R μ).symm).trans ?_
  rw [simplexPowersEquiv_curryEquiv]
  exact SSet.yonedaEquiv_comp _ _

/-- The maps from `B` to the powers of `R` by the simplices are the mapping space from `B` to
`R`. -/
def mapsSimplexPowersIso (B R : J ⥤ SSet.{u}) :
    maps ((Functor.const _).obj B) (simplexPowers R) ≅ mappingSpace B R :=
  NatIso.ofComponents (fun n ↦ (simplexPowersEquiv B R n).toIso) fun {m n} f ↦ by
    ext φ
    exact (congrArg (simplexPowersEquiv B R n) (Category.id_comp _)).trans
      (simplexPowersEquiv_map R f φ)

/-- The identification is natural in `B`. -/
theorem mapsSimplexPowersIso_precomp (i : A ⟶ B) (R : J ⥤ SSet.{u}) :
    mapsPrecomp ((Functor.const _).map i) (simplexPowers R) ≫ (mapsSimplexPowersIso A R).hom =
      (mapsSimplexPowersIso B R).hom ≫ mappingSpacePrecomp i R := by
  ext n φ
  exact simplexPowersEquiv_precomp i R φ

/-- The powers of a fibrant diagram by the simplices are Reedy fibrant. -/
theorem injectiveFibrations_matchingMap_simplexPowers {R : J ⥤ SSet.{u}}
    (hR : injectiveFibrations J (terminal.from R)) (n : ℕ) :
    injectiveFibrations J (SimplicialObject.matchingMap n (simplexPowers R)) := by
  intro A B i hi
  have hm : ∀ j, Mono (i.app j) := hi.1
  have : Mono i := NatTrans.mono_of_mono_app i
  have e : Arrow.mk (mapsPrecomp ((Functor.const SimplexCategory).map i) (simplexPowers R)) ≅
      Arrow.mk (mappingSpacePrecomp i R) :=
    Arrow.isoMk (mapsSimplexPowersIso B R) (mapsSimplexPowersIso A R)
      (mapsSimplexPowersIso_precomp i R).symm
  have := rlp_precomp i (fun j ↦ (weakEquivalences_iff_isWeakEquivalence _).1 (hi.2 j)) hR
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (inferInstanceAs (Mono _))
  exact (hasLiftingProperty_matchingMap_iff i).2 (HasLiftingProperty.of_arrow_iso_right _ e.symm)

/-- The values of a fibrant diagram are Kan complexes. -/
theorem kanComplex_obj {R : J ⥤ SSet.{u}} (hR : injectiveFibrations J (terminal.from R)) (j : J) :
    SSet.KanComplex (R.obj j) := by
  let o := initial.to (SSet.MappingSpace.discreteCoyoneda j)
  have : ∀ i, Mono (o.app i) := ComparisonTheorems.LocalObject.injectiveCofibrations_initial_to _
  have : Mono o := NatTrans.mono_of_mono_app o
  have := ComparisonTheorems.LocalObject.fibration_precomp o hR
  exact (isFibrant_iff_of_isTerminal (inv (SSet.MappingSpace.evalRepr j R) ≫
    mappingSpacePrecomp o R) (SSet.MappingSpace.isTerminalMappingSpaceInitial R)).2 inferInstance

/-- The constant families `X ⟶ Hom(K, X)`. -/
def constantFamily (K X : SSet.{u}) : X ⟶ K.functorHom X :=
  (homObjEquiv K X X).symm (snd K X)

/-- Constant families restrict to constant families. -/
theorem constantFamily_whiskerRight {K L : SSet.{u}} (f : K ⟶ L) (X : SSet.{u}) :
    constantFamily L X ≫ eHomWhiskerRight SSet.{u} f X = constantFamily K X := by
  apply (homObjEquiv K X X).injective
  rw [homObjEquiv_whiskerRight, constantFamily, constantFamily, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, whiskerRight_snd]

/-- Constant families are natural in their values. -/
theorem constantFamily_naturality (K : SSet.{u}) {X X' : SSet.{u}} (g : X ⟶ X') :
    g ≫ constantFamily K X' = constantFamily K X ≫ eHomWhiskerLeft SSet.{u} K g := by
  apply (homObjEquiv K X' X).injective
  rw [homObjEquiv_whiskerLeft, homObjEquiv_comp, constantFamily, constantFamily,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, whiskerLeft_snd]

/-- A Kan complex is weakly equivalent to its power by a simplex. -/
theorem isWeakEquivalence_constantFamily (n : ℕ) (X : SSet.{u}) [SSet.KanComplex X] :
    IsWeakEquivalence (constantFamily (Δ[n] : SSet.{u}) X) := by
  let c : Δ[0] ⟶ (Δ[n] : SSet.{u}) := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have h : HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.from Δ[n] ≫ c) =
      HomotopyClass.mk (𝟙 (Δ[n] : SSet.{u})) :=
    HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds (SSet.simplexContraction n)
      (SSet.ι₀_simplexContraction.trans (SSet.comp_const _ _).symm) SSet.ι₁_simplexContraction)
  have hc : IsWeakEquivalence c := isWeakEquivalence_of_homotopyInverse _
    (SSet.stdSimplex.isTerminalObj₀.from _)
    (congrArg HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) h
  have hi : IsIso (constantFamily (Δ[0] : SSet.{u}) X) := by
    rw [isIso_iff_yoneda_map_bijective]
    intro K
    have : IsIso (snd (Δ[0] : SSet.{u}) K) :=
      ⟨lift (SSet.stdSimplex.isTerminalObj₀.from K) (𝟙 K), CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp), lift_snd _ _⟩
    have e : (fun φ : K ⟶ X ↦ φ ≫ constantFamily (Δ[0] : SSet.{u}) X) =
        (homObjEquiv _ _ K).symm ∘ fun φ ↦ snd _ K ≫ φ := by
      funext φ
      apply (homObjEquiv _ _ K).injective
      rw [homObjEquiv_comp, constantFamily, Equiv.apply_symm_apply, whiskerLeft_snd]
      exact (Equiv.apply_symm_apply _ _).symm
    rw [e]
    exact (Equiv.bijective _).comp ⟨fun _ _ h ↦ (cancel_epi _).1 h,
      fun ψ ↦ ⟨inv (snd _ K) ≫ ψ, IsIso.hom_inv_id_assoc _ _⟩⟩
  refine IsWeakEquivalence.of_comp_right (g := eHomWhiskerRight SSet.{u} c X) ?_ ?_
  · rw [← ComplementaryLemmas.TwoCategory.pre_app_eq_eHomWhiskerRight]
    exact hc.pre_app X
  · rw [constantFamily_whiskerRight]
    exact isWeakEquivalence_of_isIso _

/-- **Every diagram has a simplicial resolution**. -/
theorem exists_isSimplicialResolution (Z : J ⥤ SSet.{u}) :
    ∃ (Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}) (ι : (Functor.const _).obj Z ⟶ Y),
      IsSimplicialResolution ι := by
  obtain ⟨R, q, -, hq, hR⟩ := ComparisonTheorems.InjectiveReplacement.exists_injectiveFibrations Z
  let ι : (Functor.const _).obj Z ⟶ simplexPowers R :=
    { app n :=
        { app j := q.app j ≫ constantFamily (SSet.stdSimplex.obj n.unop) (R.obj j)
          naturality j j' g := by
            refine (q.naturality_assoc g _).trans ((congrArg (q.app j ≫ ·)
              (constantFamily_naturality _ (R.map g))).trans (Category.assoc _ _ _).symm) }
      naturality m n f := by
        ext j : 2
        refine (Category.id_comp _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact congrArg (q.app j ≫ ·)
          (constantFamily_whiskerRight (SSet.stdSimplex.map f.unop) (R.obj j)).symm }
  refine ⟨simplexPowers R, ι, fun n j ↦ ?_, injectiveFibrations_matchingMap_simplexPowers hR⟩
  have := kanComplex_obj hR j
  obtain ⟨⟨n⟩⟩ := n
  exact (weakEquivalences_iff_isWeakEquivalence _).2
    (((weakEquivalences_iff_isWeakEquivalence _).1 (hq j)).comp
      (isWeakEquivalence_constantFamily n (R.obj j)))

end FurtherNotions.HomotopyFunctionComplex
