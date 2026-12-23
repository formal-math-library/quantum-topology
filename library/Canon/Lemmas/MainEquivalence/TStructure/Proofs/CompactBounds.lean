import Canon.Lemmas.MainEquivalence.TStructure.OrthogonalFamilies
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.Charts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CompactMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Generators

/-!
# Maps out of compact half-twisted crystals

From a compact half-twisted crystal on the stack of bundles there are only zero maps to the
half-twisted crystals whose cohomology lies in very low degrees or in very high degrees.  It is
enough that this holds on finitely many smooth charts, which depend on the compact crystal.

## Main results

* `DerivedCategory.exists_forall_isLE_hom_eq_zero`: compact complexes of modules.
* `SatakeTheory.MainEquivalence.exists_farOnCharts_leftOrthogonal`: finitely many charts.
* `SatakeTheory.MainEquivalence.exists_forall_hom_eq_zero`: the degrees of a t-structure.
* `SatakeTheory.MainEquivalence.exists_forall_hom_shift_eq_zero`: maps between compact crystals.
-/

noncomputable section

universe w' u

open AlgebraicGeometry CategoryTheory Limits Simplicial SSet InfinityCat
open ClassicalLanglands DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack (pointSpec)
open CategoryTheory.Triangulated (TStructure)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- **Maps out of a compact complex of modules** to complexes in very low degrees are zero. -/
theorem exists_forall_isLE_hom_eq_zero {K : DerivedCategory (ModuleCat.{u} R)}
    (hK : factorsFiniteSums.{u} _ K) :
    ∃ a : ℤ, ∀ N : DerivedCategory (ModuleCat.{u} R), N.IsLE a → ∀ f : K ⟶ N, f = 0 := by
  let t : Triangulated.TStructure (DerivedCategory (ModuleCat.{u} R)) := TStructure.t
  have h₀ : (t.le (-1)).leftOrthogonal ((singleFunctor _ 0).obj (ModuleCat.of R R)) :=
    fun N f hN => by
      have : IsZero ((homologyFunctor (ModuleCat.{u} R) 0).obj N) :=
        (isLE_iff N (-1)).1 ⟨hN⟩ 0 (by lia)
      exact (existsUnique_map_homologyFunctor (P := ModuleCat.of R R) (Y := N) 0).unique
        (this.eq_of_tgt _ _) (this.eq_of_tgt _ _)
  obtain ⟨a, ha⟩ := SatakeTheory.MainEquivalence.exists_leftOrthogonal_of_factorsFiniteSums.{u}
    (V := t.le) (fun i j => ⟨min i j, fun X hX => ⟨t.le_monotone (min_le_left i j) X hX,
      t.le_monotone (min_le_right i j) X hX⟩⟩)
    (fun j n => ⟨n + j, (t.shift_le n j (n + j) rfl).ge⟩)
    (G := fun _ : PUnit.{u + 1} => (singleFunctor _ 0).obj (ModuleCat.of R R))
    (fun _ => factorsFiniteSums_free) (fun X hX => isZero_of_free_shift (hX .unit))
    (fun _ => ⟨-1, h₀⟩) hK
  exact ⟨a, fun N hN f => ha f hN.le⟩

end DerivedCategory

namespace SatakeTheory.MainEquivalence

open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (isStableCategory_qcoh)

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Chart

variable {X : ClassicalPrestack k} (w : Chart X)

/-- The crystals that vanish on a chart in the degrees above `-a`, or in the degrees below `a`. -/
def farOnChart (a : ℤ) : ObjectProperty (StableHomotopy (isStableCategory_qcoh X.deRham)) :=
  fun N => (∀ m : ℤ, -a < m → IsZero ((chartHomology w).obj (N⟦m⟧))) ∨
    ∀ m < a, IsZero ((chartHomology w).obj (N⟦m⟧))

/-- **Maps out of a compact crystal on a chart** to crystals in high or low degrees are zero. -/
theorem exists_forall_farOnChart_hom_eq_zero
    {M : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec w.1)))}
    (hM : factorsFiniteSums.{u} _ M) : ∃ a : ℤ, ∀ N, farOnChart w a N →
      ∀ f : M ⟶ (StableHomotopy.map _ _ (pointRestriction X w.1)).obj N, f = 0 := by
  have := w.2.1
  let E := toComplex w.1
  have : HasCoproducts.{u}
      (StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec w.1)))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (Prestack.isCocomplete_qcoh _)
  have : E.asEquivalence.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have hK : factorsFiniteSums.{u} _ (E.obj M) :=
    Triangulated.factorsFiniteSums_obj E.asEquivalence.toAdjunction hM
  obtain ⟨a, ha⟩ := DerivedCategory.exists_forall_isLE_hom_eq_zero hK
  obtain ⟨b, hb⟩ := exists_forall_isGE_hom_eq_zero_derivedCategory hK
  have key (N : StableHomotopy (isStableCategory_qcoh X.deRham)) (m : ℤ)
      (h : IsZero ((chartHomology w).obj (N⟦m⟧))) :
      IsZero ((DerivedCategory.homologyFunctor _ m).obj ((chartComplex w.1).obj N)) := by
    obtain ⟨e⟩ := nonempty_chartModule_shift_iso w.1 N m
    exact ((isZero_chartHomology_iff w.1 w.2.2 _).1 h).of_iso e.symm
  refine ⟨max (-a) b, fun N hN f => E.map_injective ?_⟩
  rw [E.map_zero]
  rcases hN with hN | hN
  · exact ha _ ((DerivedCategory.isLE_iff _ a).2 fun m hm => key N m (hN m (by lia))) _
  · exact hb _ ((DerivedCategory.isGE_iff _ b).2 fun m hm => key N m (hN m (by lia))) _

end Chart

variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} (hL : IsDetLine L)

/-- The half-twisted crystals that are far on finitely many charts. -/
def farOnCharts (s : {s : Set (Chart (squareRootGerbe L)) // s.Finite} × ℤ) :
    ObjectProperty (StableHomotopy (isStableCategory_halfTwisted L)) :=
  fun N => (∀ w ∈ s.1.1, ∀ m : ℤ, -s.2 < m →
      IsZero ((chartHomology w).obj ((ofHalfTwisted L).obj (N⟦m⟧)))) ∨
    ∀ w ∈ s.1.1, ∀ m < s.2, IsZero ((chartHomology w).obj ((ofHalfTwisted L).obj (N⟦m⟧)))

include hG hL in
/-- **Maps out of a compact half-twisted crystal** to those that are in high or low degrees on
finitely many charts are zero. -/
theorem exists_farOnCharts_leftOrthogonal {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (hF : factorsFiniteSums.{u} _ F) : ∃ s, (farOnCharts (L := L) s).leftOrthogonal F := by
  have := quasicategory_dgAlgebra k
  obtain ⟨_, hp⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    locallySmall_hoFunctor hp.2.1
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  obtain ⟨ι, w, M, E, hw, hlift, hM, hE, hcomp, hdet⟩ := exists_halfTwisted_generators hG L hL
  have : Nonempty {s : Set (Chart (squareRootGerbe L)) // s.Finite} := ⟨⟨∅, Set.finite_empty⟩⟩
  have h₁ (s s' : {s : Set (Chart (squareRootGerbe L)) // s.Finite} × ℤ) :
      ∃ l, farOnCharts (L := L) l ≤ farOnCharts s ⊓ farOnCharts s' :=
    ⟨⟨⟨s.1.1 ∪ s'.1.1, s.1.2.union s'.1.2⟩, max s.2 s'.2⟩, fun N hN =>
      ⟨hN.imp (fun h w hw m hm => h w (.inl hw) m (by lia))
        fun h w hw m hm => h w (.inl hw) m (by lia),
      hN.imp (fun h w hw m hm => h w (.inr hw) m (by lia))
        fun h w hw m hm => h w (.inr hw) m (by lia)⟩⟩
  have h₂ (s : {s : Set (Chart (squareRootGerbe L)) // s.Finite} × ℤ) (n : ℤ) :
      ∃ l, farOnCharts (L := L) l ≤ (farOnCharts s).shift n := by
    refine ⟨⟨s.1, s.2 + |n|⟩, fun N hN => ?_⟩
    have e (w : Chart (squareRootGerbe L)) (m : ℤ) :=
      ((ofHalfTwisted L ⋙ chartHomology w).mapIso ((shiftFunctorAdd _ n m).app N)).isZero_iff
    exact hN.imp (fun h w hw m hm => (e w m).1 (h w hw _ (by grind)))
      fun h w hw m hm => (e w m).1 (h w hw _ (by grind))
  refine exists_leftOrthogonal_of_factorsFiniteSums.{u} h₁ h₂ hcomp hdet (fun i => ?_) hF
  obtain ⟨B, e, he, ⟨r⟩⟩ := hE i
  have hQ := isStableCategory_qcoh (squareRootGerbe L).deRham
  have hC := isStableCategory_qcoh (schemeDeRham (pointSpec (w i)))
  have := hQ.quasicategory
  have := hC.quasicategory
  let R : StableHomotopy hQ ⥤ StableHomotopy hC :=
    StableHomotopy.map _ _ (pointRestriction (squareRootGerbe L) (w i))
  let B' : StableHomotopy hQ := hoObj B
  let M' : StableHomotopy hC := hoObj (M i)
  let η : M' ⟶ R.obj B' := SSet.Truncated.HomotopyCategory.homMk e.toTruncated
  have hη : R.IsUniversalArrowTo η := fun N => he.bijective_homMk N.as.as
  obtain ⟨a, ha⟩ := exists_forall_farOnChart_hom_eq_zero ⟨w i, hw i, hlift i⟩ (M := M')
    ((StableHomotopy.isCardinalCompact_iff (Prestack.isCocomplete_qcoh _) (M i)).1 (hM i))
  refine ⟨⟨⟨{⟨w i, hw i, hlift i⟩}, Set.finite_singleton _⟩, a⟩, fun N f hN => ?_⟩
  let J := ofHalfTwisted L
  have e (m : ℤ) :=
    ((chartHomology ⟨w i, hw i, hlift i⟩).mapIso ((J.commShiftIso m).app N)).isZero_iff
  have hN' : farOnChart ⟨w i, hw i, hlift i⟩ a (J.obj N) :=
    hN.imp (fun h m hm => (e m).1 (h _ rfl m hm)) fun h m hm => (e m).1 (h _ rfl m hm)
  let r' : Retract (J.obj (E i)) B' := r
  exact J.map_injective ((cancel_epi r'.r).1
    ((hη (J.obj N)).1 ((ha _ hN' _).trans (ha _ hN' _).symm)))

variable {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
  (ht : IsReadOn t fun w => ofHalfTwisted L ⋙ chartHomology w)

include hG hL ht

/-- **Maps out of a compact half-twisted crystal** to those in very low or very high degrees are
zero. -/
theorem exists_forall_hom_eq_zero {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (hF : factorsFiniteSums.{u} _ F) :
    ∃ a : ℤ, ∀ N, t.IsLE N (-a) ∨ t.IsGE N a → ∀ f : F ⟶ N, f = 0 := by
  obtain ⟨s, hs⟩ := exists_farOnCharts_leftOrthogonal hG hL hF
  exact ⟨s.2, fun N hN f => hs f (hN.imp (fun h w _ => (ht.le_iff _ _).1 h.le w)
    fun h w _ => (ht.ge_iff _ _).1 h.ge w)⟩

/-- **Maps between compact half-twisted crystals** vanish in high degrees. -/
theorem exists_forall_hom_shift_eq_zero {F F' : StableHomotopy (isStableCategory_halfTwisted L)}
    (hF : factorsFiniteSums.{u} _ F) (hF' : factorsFiniteSums.{u} _ F') :
    ∃ b : ℤ, ∀ i, b < i → ∀ f : F ⟶ F'⟦i⟧, f = 0 := by
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  obtain ⟨a, ha⟩ := exists_forall_hom_eq_zero hG hL ht hF
  obtain ⟨c, hc⟩ := ht.exists_isLE_of_factorsFiniteSums hF'
  refine ⟨a + c, fun i hi f => ha _ (.inl ?_) f⟩
  have := t.isLE_shift F' c i (c - i)
  exact t.isLE_of_le _ (c - i) (-a)

end SatakeTheory.MainEquivalence
