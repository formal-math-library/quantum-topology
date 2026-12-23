import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Maps.Proofs.ChartedLevel
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SystemMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OrbitModules
import Canon.Lemmas.SatakeTheory.OpenWindow.AmbientModules

/-!
# Maps of half-twisted crystals over an open of the curve

Over a non-empty affine open of the curve with a coordinate the maps of the half-twisted crystals of
D-modules on the lattice ambients are those of the D-modules, of one level and of stable systems.

## Main definitions

* `SatakeTheory.TransfersMaps`: bijectivity of inverse images on maps.
* `SatakeTheory.systemCrystals`: the half-twisted crystals of systems.

## Main results

* `SatakeTheory.bijective_map_chartedLevel`, `SatakeTheory.bijective_map_chartedSystems`: maps.
* `SatakeTheory.hasChartBound_chartedSystems`: bounds at smooth charts.
-/

noncomputable section

universe u w x y

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.LocalHecke (chartChains localFibre)
open SatakeTheory.OneLabel SatakeTheory.OpenWindow

namespace SatakeTheory

/-- The inverse image along a map is bijective on the maps of two D-modules. -/
def TransfersMaps {k : Type u} [Field k] [CharZero k] {Y Z : Over (Spec (CommRingCat.of k))}
    [Smooth Y.hom] (f : Z ⟶ Y) (M N : DModule Y) : Prop :=
  Function.Bijective ((transferDModule f).map : (M ⟶ N) → _)

section

variable {R : Type w} [CommRing R] {C : ℕ → Type x} [∀ n, Category.{y} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {P : ∀ n, ObjectProperty (C n)} {D D' D'' : Type*}
  [Category* D] [Category* D'] [Category* D''] {E : LevelFunctors F P D} {G : D ⥤ D'}
  {G' : D' ⥤ D''} {T : (eventually R F P).FullSubcategory ⥤ D''}
  {T' : ∀ n, (P n).FullSubcategory ⥤ D''}
  (hT : T = (E.onSystems ⋙ G) ⋙ G') (hT' : ∀ n, T' n = E.functor n ⋙ G ⋙ G')

include hT hT'

/-- Maps of values of systems under two functors. -/
theorem bijective_map_of_onSystems (h : ∀ n, ∀ M M' : (P n).FullSubcategory,
    Function.Bijective ((T' n).map : (M ⟶ M') → _)) (A B : (eventually R F P).FullSubcategory) :
    Function.Bijective (T.map : (A ⟶ B) → _) := by
  obtain rfl := funext hT'
  subst hT
  exact E.bijective_onSystems_map (G ⋙ G') h

/-- Properties of values of systems under two functors. -/
theorem prop_obj_of_onSystems {Q : ObjectProperty D''} (hQ : ∀ {a b}, (a ≅ b) → Q b → Q a)
    (h : ∀ n M, Q ((T' n).obj M)) (A : (eventually R F P).FullSubcategory) : Q (T.obj A) := by
  obtain rfl := funext hT'
  subst hT
  exact hQ ((G ⋙ G').mapIso (E.compare A (LevelFunctors.start A) le_rfl))
    (h _ ⟨_, LevelFunctors.mem (le_refl (LevelFunctors.start A))⟩)

end

/-- Bounds of crystals at smooth charts, along isomorphisms. -/
theorem hasChartBound_of_iso {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {T : ClassicalPrestack k} {n : ℤ} {A B : Crystals T} (e : A ≅ B)
    (h : HasChartBound T n B.as.as ∧
      B.as.as ∈ InfinityCat.leftOrthogonal _ {M | HasChartBound T n M}) :
    HasChartBound T n A.as.as ∧
      A.as.as ∈ InfinityCat.leftOrthogonal _ {M | HasChartBound T n M} :=
  ⟨h.1.of_retract (Retract.ofIso e), fun y hy y' hyy => ⟨fun _ _ => (cancel_epi e.inv).1
    ((h.2 y hy y' hyy).elim _ _)⟩⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ) (N : ℕ)

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- The projection from the ambient over an open to the lattice ambient is smooth. -/
theorem smooth_openLabel : Smooth (openLabel hH P 𝒜 F hV hs hσ N).hom.left := by
  have := (smoothSeparatedFiniteType_openCurve V hV).1
  have h : Smooth (prod.snd : openAmbient V σ N ⟶ σ.latticeAmbient N k).left := by
    rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance
  exact h

theorem dModulesOff_openLabel {M : DModule (ambientSmooth σ N).obj}
    (hM : σ.IsSatakeModule P N M.obj) :
    dModulesOff (openSchemeWindow hV hs hH 𝒜 F P hσ N).scheme
      (openSchemeWindow hV hs hH 𝒜 F P hσ N).compl
      ((transferDModule (openLabel hH P 𝒜 F hV hs hσ N).hom).obj M) := by
  have := smooth_openLabel hH P 𝒜 F hV hs hσ N
  obtain ⟨-, ⟨S, hS⟩, -⟩ := hM
  refine dModulesOff_iff_isZeroOn.2 (isZeroOn_transferPullback _ M.property
    (hS _ (Set.disjoint_compl_left_iff_subset.2 ?_)))
  exact Set.iUnion₂_subset fun l _ => closure_mono (Set.image_mono fun _ h => ⟨h.1, trivial⟩)

variable
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (CrystalPoint.schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  {hP : ∀ N M, σ.IsSatakeModule P N M →
    σ.IsSatakeModule P (N + 1) ((pushforwardDModule (σ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals σ hP) (hLE : L.crystal = levelCrystal σ P E)

include hE hloc hpull hLE hV hs hσ

/-- **Maps of half-twisted crystals of one level** on the charted points over a non-empty open are
maps of the D-modules on the lattice ambient. -/
theorem bijective_map_chartedLevel [Nonempty V] (M M' : (σ.IsSatakeModule P N).FullSubcategory) :
    Function.Bijective ((chartedLevel hH 𝒜 F hL V L N).map : (M ⟶ M') → _) := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  have := smooth_openLabel hH P 𝒜 F hV hs hσ N
  obtain ⟨e⟩ := nonempty_chartedLevel_iso hH P 𝒜 F hL hV hs hσ L N
  rw [hLE, levelCrystal_eq] at e
  have hM := negatedCrystalsOff_chartedLevel hH P 𝒜 F hL hV hs hσ L N
  let I := ObjectProperty.ιOfLE (isSatakeModule_le σ P N)
  have h : TransfersMaps (prod.snd : openAmbient V σ N ⟶ _) (I.obj M) (I.obj M') :=
    bijective_map_transferDModule_snd hV σ N _ _
  have h' : TransfersMaps (openLabel hH P 𝒜 F hV hs hσ N).hom (I.obj M) (I.obj M') := h
  exact SchemeWindow.bijective_map_of_modules hE hloc hpull
    (by rw [← map_mul, openSign, ← map_mul, grassmannianSign_mul_self, map_one, map_one])
    (openSchemeWindow hV hs hH 𝒜 F P hσ N) (openLabel hH P 𝒜 F hV hs hσ N) e (hM M) (hM M').1
    (dModulesOff_openLabel hH P 𝒜 F hV hs hσ N M.property) h'

omit hV hs hσ hE hloc hpull hLE in
/-- The half-twisted crystals of systems, on the chains of one step. -/
@[reducible]
def systemCrystals : (eventually k (fun N => pushforwardDModule (σ.ambientInclusion N k))
    (σ.IsSatakeModule P)).FullSubcategory ⥤ Crystals (localFibre hL (identity (heckeColour 0))) :=
  L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙
    rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd

omit hV hs hσ hE hloc hpull hLE in
variable (V) in
/-- Their pullbacks to the charted points over an open. -/
@[reducible]
def chartedSystems : (eventually k (fun N => pushforwardDModule (σ.ambientInclusion N k))
    (σ.IsSatakeModule P)).FullSubcategory ⥤ Crystals (chartedOpen V 𝒜 F hH) :=
  systemCrystals hH P 𝒜 F hL L ⋙ crystalPullback (chartChains hL V hH 𝒜 F)

/-- **Maps of the half-twisted crystals of systems** on the charted points over a non-empty open are
the maps of the systems. -/
theorem bijective_map_chartedSystems [Nonempty V]
    (A B : (eventually k (fun N => pushforwardDModule (σ.ambientInclusion N k))
      (σ.IsSatakeModule P)).FullSubcategory) :
    Function.Bijective ((chartedSystems hH P 𝒜 F hL V L).map : (A ⟶ B) → _) :=
  bijective_map_of_onSystems (T := chartedSystems hH P 𝒜 F hL V L)
    (T' := chartedLevel hH 𝒜 F hL V L)
    (E := L.levelFunctors (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1) rfl
    (fun _ => rfl) (fun N M M' =>
      bijective_map_chartedLevel hH P 𝒜 F hL hV hs hσ N hE hloc hpull L hLE M M') A B

/-- **Bounds of half-twisted crystals of one level** on the charted points over an open. -/
theorem hasChartBound_chartedLevel (M : (σ.IsSatakeModule P N).FullSubcategory) :
    HasChartBound _ 1 ((chartedLevel hH 𝒜 F hL V L N).obj M).as.as ∧
      ((chartedLevel hH 𝒜 F hL V L N).obj M).as.as ∈
        InfinityCat.leftOrthogonal _ {M | HasChartBound _ 1 M} := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  have := smooth_openLabel hH P 𝒜 F hV hs hσ N
  obtain ⟨e⟩ := nonempty_chartedLevel_iso hH P 𝒜 F hL hV hs hσ L N
  rw [hLE, levelCrystal_eq] at e
  exact SchemeWindow.hasChartBound_of_modules hE hloc hpull
    (by rw [← map_mul, openSign, ← map_mul, grassmannianSign_mul_self, map_one, map_one])
    (openSchemeWindow hV hs hH 𝒜 F P hσ N) (openLabel hH P 𝒜 F hV hs hσ N) e
    (negatedCrystalsOff_chartedLevel hH P 𝒜 F hL hV hs hσ L N M)
    (dModulesOff_openLabel hH P 𝒜 F hV hs hσ N M.property)
    (show (levelDegree σ N : ℤ) = openDim σ N - 1 by
      simp [levelDegree, openDim, mul_pow, Finset.mul_sum])

/-- **Bounds of the half-twisted crystals of systems** on the charted points over an open. -/
theorem hasChartBound_chartedSystems
    (A : (eventually k (fun N => pushforwardDModule (σ.ambientInclusion N k))
      (σ.IsSatakeModule P)).FullSubcategory) :
    HasChartBound _ 1 ((chartedSystems hH P 𝒜 F hL V L).obj A).as.as ∧
      ((chartedSystems hH P 𝒜 F hL V L).obj A).as.as ∈
        InfinityCat.leftOrthogonal _ {M | HasChartBound _ 1 M} :=
  prop_obj_of_onSystems (Q := fun M : Crystals (chartedOpen V 𝒜 F hH) => HasChartBound _ 1 M.as.as ∧
      M.as.as ∈ InfinityCat.leftOrthogonal _ {M | HasChartBound _ 1 M})
    (T := chartedSystems hH P 𝒜 F hL V L) (T' := chartedLevel hH 𝒜 F hL V L)
    (E := L.levelFunctors (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1) rfl
    (fun _ => rfl) hasChartBound_of_iso (fun _ =>
      hasChartBound_chartedLevel hH P 𝒜 F hL hV hs hσ _ hE hloc hpull L hLE) A

end SatakeTheory

end
