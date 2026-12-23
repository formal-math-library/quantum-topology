import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.ConstructibleTowers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Sites
import Canon.Lemmas.WebsterWilliamson.AdicComplexes
import Canon.Lemmas.WebsterWilliamson.FlatSystems
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.ConstructibleComplexes

/-!
# A criterion for constructible complexes over a finite field

Let `k` be a finite field. The constructible complexes on a quotient stack over `k` are the adic
complexes of constructible sheaves: the bounded complexes of modules over the rings `O / ℓ ^ m` with
constructible cohomology sheaves, where each member is the derived tensor product of the next one
with `O / ℓ ^ m`.

## Main definition

* `WebsterWilliamson.Adic.constructibleBaseSheaf S R`: the constructible sheaves over `k`.

## Main result

* `WebsterWilliamson.Adic.constructibleBaseComplex_eq_adicComplex`
-/

open CategoryTheory DerivedCategory Limits Opposite FurtherNotions.WebsterWilliamson
open Supplements (Towers.leftOrthogonal_nullComplex ModuleSystem.triangEnvelope_iff)
open Supplements.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack LisseEtale Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k}

variable (S) in
/-- The constructible sheaves on a quotient stack over `k`. -/
abbrev constructibleBaseSheaf (R : Type) [CommRing R] :
    ObjectProperty (Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)) :=
  SchemeSite.IsConstructibleSheaf (toTop S k) (etale S k)

section

variable [S.IsAlgebraic] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type}
  [CommRing R] {ℓ : ℕ} {V : WeilModule S F R ℓ} (hV : HasZeroTransitions V.obj.obj.a)

include hV

omit [S.IsAlgebraic] in
theorem hasZeroTransitions_levelSystem :
    HasZeroTransitions (levelSystem ((toSystem S F R).inv.obj V.obj)) :=
  hV.of_iso ((forgetSystem S F R).mapIso
    ((toSystem S F R).asEquivalence.counitIso.app V.obj)).symm

theorem hasZeroTransitions_fixedModule :
    HasZeroTransitions ((fixedModule S F R ℓ).obj V).obj := fun m ↦ by
  let W := (toSystem S F R).inv.obj V.obj
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext
    (LinearMap.ext fun (s : invariants W.obj (m + 1) q.unop) ↦ Subtype.ext ?_)))
  let g := chartMap (𝟙 (q.unop.isSmooth.scheme F)) m.le_succ
  have h : (Chart.toAffine S F).map g ≫ extendProj (m + 1) q.unop =
      extendProj m q.unop ≫ (toAffine S k).map (𝟙 q.unop) :=
    AffineScheme.hom_ext rfl
      (congrArg (· * (1 : S.Group _)) ((map_one _).trans (map_one _).symm))
  refine (congrArg (fun a ↦ invariants.pull a m.le_succ s) h).symm.trans
    ((invariants.pull_eq g m.le_succ s).trans ?_)
  exact congr(($(hasZeroTransitions_levelSystem hV m)).hom.app
    (op (q.unop.isSmooth.scheme F)) s.1)

omit [S.IsAlgebraic] in
theorem hasZeroTransitions_coinducedModule :
    HasZeroTransitions (coinducedModule V).obj.obj.a := fun m ↦ by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ funext fun i ↦ ?_)))
  exact congr(($(hasZeroTransitions_levelSystem hV m)).hom.app q _)

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [S.IsAlgebraic]

section

variable {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]

variable (S E F) in
/-- The direct image to `k` of the systems of modules over the rings `O / ℓ ^ m`. -/
abbrev fixedModuleSystem : ModuleSystem S F E ⥤ BaseModule S (IntegerRing E) ℓ :=
  fixedModule S F (IntegerRing E) ℓ

variable (S E F) in
/-- The direct image is right adjoint to the inverse image. -/
def extendModuleSystemAdjunction : extendModuleSystem S E F ⊣ fixedModuleSystem S E F :=
  extendModuleAdjunction S F (IntegerRing E) ℓ

theorem epi_fixedModuleSystem_map (T : ShortComplex (ModuleSystem S F E)) (h : T.ShortExact)
    (h' : IsAcyclicModule T.X₁) : Epi ((fixedModuleSystem S E F).map T.g) :=
  epi_fixedModule_map h h'

theorem exists_mono_hasZeroTransitions {V : ModuleSystem S F E}
    (hV : HasZeroTransitions V.obj.obj.a) : ∃ (I : ModuleSystem S F E) (j : V ⟶ I), Mono j ∧
      IsAcyclicModule I ∧ HasZeroTransitions I.obj.obj.a :=
  (exists_mono_coinducedModule V).elim fun j hj ↦ ⟨coinducedModule V, j, hj,
    isAcyclicModule_coinducedModule V, hasZeroTransitions_coinducedModule hV⟩

omit [S.IsAlgebraic] in
theorem HasZeroTransitions.of_epi_moduleSystem {V W : ModuleSystem S F E} (p : V ⟶ W) [Epi p]
    (h : HasZeroTransitions V.obj.obj.a) : HasZeroTransitions W.obj.obj.a :=
  h.of_epi ((forgetSystem S F _).map p.hom) fun m ↦ inferInstanceAs
    (Epi ((ObjectProperty.ι _ ⋙ forgetSystem S F _ ⋙ (evaluation _ _).obj m).map p))

/-- If the transition maps of a complex over `k` are universal, then its inverse image has no maps
to the systems whose transition maps are zero. -/
theorem eq_zero_of_hasUniversalTransitions {K : Plus (BaseModule S (IntegerRing E) ℓ)}
    (hK : HasUniversalTransitions K.obj) {V : ModuleSystem S F E}
    (hV : HasZeroTransitions V.obj.obj.a) {i : ℤ}
    (f : (extendModuleSystem S E F).mapDerivedPlus.obj K ⟶ (Plus.singleFunctor _ i).obj V) :
    f = 0 := by
  obtain ⟨I, j, _, hI, hI'⟩ := exists_mono_hasZeroTransitions hV
  exact eq_zero_of_mono j (fun W p _ i f ↦ hK.eq_zero_of_acyclic (B := ModuleSystem S F E)
    (G := extendModuleSystem S E F) (extendModuleSystemAdjunction S E F)
      (fun I _ ↦ isAcyclicModule_of_injective I) epi_fixedModuleSystem_map
        (IsAcyclicModule.prop_of_epi p hI)
          (hasZeroTransitions_fixedModule (hI'.of_epi_moduleSystem p)) f) f

theorem leftOrthogonal_extendModuleSystem {K : Plus (BaseModule S (IntegerRing E) ℓ)} {b : ℤ}
    (hb : K.IsLE b) (hK : HasUniversalTransitions K.obj) :
    (nullComplex S F E).leftOrthogonal ((extendModuleSystem S E F).mapDerivedPlus.obj K) :=
  Towers.leftOrthogonal_nullComplex ((isLE_mapDerivedPlus_iff (extendModuleSystem S E F)).2 hb)
    fun V i hV f ↦ congr(($(eq_zero_of_hasUniversalTransitions hK (V := V) (i := i)
      (fun m ↦ congr(($hV).hom.hom.f.app (op (m + 1)))) ⟨f⟩)).hom)

theorem constructibleModule_extendModuleSystem_iff {V : BaseModule S (IntegerRing E) ℓ} :
    constructibleModule S F E ((extendModuleSystem S E F).obj V) ↔
      ∀ m, constructibleBaseSheaf S _ (V.obj.obj m) :=
  ⟨fun h m ↦
    have h' := constructibleSheaf_iff.1 (h m)
    ⟨exists_isLocallyConstantOn_of_levelImage h'.1,
      fun _ ↦ isInverseImage_of_extendFunctor (h'.2 _)⟩,
  fun h m ↦ constructibleSheaf_iff.2 ⟨fun p Z _ hZ ↦ exists_isLocallyConstantOn_levelImage
    (h m).1 p Z hZ, fun f ↦ isInverseImage_levelImage (h m).2 f⟩⟩

end

omit [S.IsAlgebraic] in
/-- The transition maps of a constructible sheaf without torsion are universal. -/
theorem hasUniversalTransitions_of_torsionFreeBaseSheaf {V : BaseModule S (IntegerRing E) ℓ}
    (hV : torsionFreeBaseSheaf S E V) : HasUniversalTransitions ((singleFunctor _ 0).obj V) :=
  hasUniversalTransitions_of_isTorsionFree
    (fun _ hx ↦ (smul_eq_zero.1 hx).resolve_left (Fact.out : ℓ.Prime).ne_zero)
      (fun m ↦ (hV.1 m).2.2) hV.2 0

variable (S E) [FiniteDimensional ℚ_[ℓ] E] [NeZero (ℓ : k)]

/-- The constructible complexes over `k` are the adic complexes of constructible sheaves. -/
theorem constructibleBaseComplex_eq_adicComplex :
    constructibleBaseComplex S E = adicComplex ℓ (constructibleBaseSheaf S (IntegerRing E)) := by
  let G := extendModuleSystem S E (AlgebraicClosure k)
  let P := constructibleModule S (AlgebraicClosure k) E
  refine funext fun K ↦ propext ⟨fun hK ↦ ?_, fun ⟨⟨b, hb⟩, hc, hu⟩ ↦ ?_⟩
  · obtain ⟨hb, hu⟩ := hasUniversalTransitions_of_generatedComplex
      (fun _ ↦ hasUniversalTransitions_of_torsionFreeBaseSheaf) hK
    have h : constructibleComplex S (AlgebraicClosure k) E (G.mapDerivedPlus.obj K) :=
      (map_constructibleBaseComplex S E _).le _ (ObjectProperty.prop_map_obj _ _ hK)
    exact ⟨hb, fun j ↦ constructibleModule_extendModuleSystem_iff.1 (P.prop_of_iso
      ((G.mapDerivedPlusHomologyIso j).app K) ((ModuleSystem.triangEnvelope_iff.1 h).1 j)), hu⟩
  · have h : constructibleComplex S (AlgebraicClosure k) E (G.mapDerivedPlus.obj K) :=
      triangEnvelope_of_leftOrthogonal (leftOrthogonal_extendModuleSystem hb hu)
        (fun j ↦ P.prop_of_iso ((G.mapDerivedPlusHomologyIso j).app K).symm
          (constructibleModule_extendModuleSystem_iff.2 (hc j))) ((isLE_mapDerivedPlus_iff G).2 hb)
    obtain ⟨K', hK', ⟨e⟩⟩ := (map_constructibleBaseComplex S E (AlgebraicClosure k)).ge _ h
    obtain ⟨_, _⟩ : G.mapDerivedPlus.Full ∧ G.mapDerivedPlus.Faithful :=
      full_and_faithful_extendModule (Fact.out : ℓ.Prime).pos
    exact (generatedComplex (torsionFreeBaseSheaf S E)).prop_of_iso
      (G.mapDerivedPlus.preimageIso e) hK'

end WebsterWilliamson.Adic
