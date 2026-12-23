import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ChartCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClassCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.FramedValues
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts

/-!
# The class of a product of values on the loops of a chart

Let a crystal on the pairs of lattices come from the product of the values of two stable systems on
framed chains.  At the loops of a chart it is the product of the crystals of two members.

## Main results

* `SatakeTheory.PairChart.pullbackClass_loops_eq`
-/

noncomputable section

universe u w x y

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open DerivedGeometry.Prestack (pullbackClass sheafClass)

namespace SatakeTheory.PairChart

open OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {a N : ℕ} (c : PairChart ρ a N)

/-- Composites with maps of functors. -/
private theorem comp_ofFunctorMap {X : ClassicalPrestack k} {A B D : CommAlgCat.{u} k ⥤ Type u}
    {F : X.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor A).toBasedCategory} {α : A ⟶ B}
    {β : B ⟶ D} {γ : A ⟶ D} (e : α ≫ β = γ) : (F.comp (ClassicalPrestack.ofFunctorMap α)).comp
      (ClassicalPrestack.ofFunctorMap β) = F.comp (ClassicalPrestack.ofFunctorMap γ) := by
  subst e
  rfl

/-- The pairs of lattices of the loops of a chart. -/
theorem loops_comp_pairs : c.loops.comp (ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (.of k)).map c.pairs)) =
    (loopPointsToFramed (prod.fst ≫ c.graph) prod.snd).comp (framedPairPoint ρ a N).functor := by
  have e : prod.map (𝟙 _) c.fibre ≫ c.pairs =
      prod.lift (prod.fst ≫ c.graph) prod.snd ≫ graphPair ρ a (a + N) := by
    rw [c.map_fibre_pairs, ← prod.lift_fst_comp_snd_comp, Category.comp_id]
  rw [loopPointsToFramed_comp, loops]
  exact comp_ofFunctorMap ((Functor.map_comp _ _ _).symm.trans (congrArg _ e))

variable [CharZero k] {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {E : ∀ n, C n ⥤ C (n + 1)}
  {P : ∀ n, ObjectProperty (C n)} {hP : ∀ n M, P n M → P (n + 1) ((E n).obj M)}
  (L : LatticeCrystals ρ hP) {R : Type y} [CommRing R] [∀ n, Preadditive (C n)]
  [∀ n, Linear R (C n)] [∀ n, (E n).Additive] [∀ n, (E n).Linear R]
  {A B : (eventually R E P).FullSubcategory} (hA : LevelFunctors.start A ≤ a + N)
  (hB : LevelFunctors.start B ≤ a)

/-- **The class of a product of values** on the loops of a chart. -/
theorem pullbackClass_loops_eq {K : Crystals (framedChains k H 2)} (hK : sheafClass K.as.as =
      pullbackClass (deRhamMap (firstPair k H)) (sheafClass ((L.toCrystals
          (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj A).as.as) *
        pullbackClass (deRhamMap (lastPair k H)) (sheafClass ((L.toCrystals
          (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj B).as.as))
    {M : Crystals (schemeFunctor (pairAmbient ρ (a + N)))}
    (e : Nonempty ((crystalPullback (framedPairPoint ρ a N).functor).obj M ≅
      (crystalPullback (restrictPointsι (framedChains k H 2) (pairLevel ρ a N)
        pairLevel_of_hom)).obj K)) :
    pullbackClass (deRhamMap c.loops) (pullCrystalClass c.pairs (sheafClass M.as.as)) =
      pullbackClass (deRhamMap (restrictPointsι _ _ _))
        (pullCrystalClass (prod.fst ≫ c.lattice)
            (sheafClass ((L.crystal (a + N)).obj ⟨_, LevelFunctors.mem hA⟩).as.as) *
          pullCrystalClass prod.snd
            (sheafClass ((L.crystal a).obj ⟨_, LevelFunctors.mem hB⟩).as.as)) := by
  let σ : c.base ⨯ ρ.latticeAmbient a k ⟶ graphAmbient ρ a (a + N) := prod.fst ≫ c.graph
  let τ : c.base ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient a k := prod.snd
  have h₁ := (nonempty_crystalPullback_iso_iff (k := k) (S := framedPairs ρ a N)).1 e
  have h₂ := (nonempty_crystalPullback_iso_iff (k := k) (S := loopPoints σ τ)).1
    (L.nonempty_firstPair_iso (R := R) σ τ hA)
  have h₃ := (nonempty_crystalPullback_iso_iff (k := k) (S := loopPoints σ τ)).1
    (L.nonempty_lastPair_iso (R := R) σ τ hB)
  calc pullbackClass (deRhamMap c.loops) (pullCrystalClass c.pairs (sheafClass M.as.as)) =
      pullbackClass (deRhamMap (c.loops.comp (ClassicalPrestack.ofFunctorMap
        ((Scheme.schemePoints (.of k)).map c.pairs)))) (sheafClass M.as.as) :=
        (pullbackClass_deRhamMap_comp _ _ _).symm
    _ = pullbackClass (deRhamMap (loopPointsToFramed σ τ))
        (pullbackClass (deRhamMap (framedPairPoint ρ a N).functor) (sheafClass M.as.as)) := by
        rw [loops_comp_pairs, pullbackClass_deRhamMap_comp]
    _ = pullbackClass (deRhamMap (loopPointsToChains σ τ)) (sheafClass K.as.as) := by
        rw [h₁, ← pullbackClass_deRhamMap_comp]
    _ = _ := by
        rw [hK, map_mul, ← pullbackClass_deRhamMap_comp, ← pullbackClass_deRhamMap_comp, h₂, h₃,
          pullbackClass_deRhamMap_comp, pullbackClass_deRhamMap_comp, ← map_mul]
        have e₁ : σ ≫ graphLattice ρ a (a + N) = prod.fst ≫ c.lattice :=
          (Category.assoc _ _ _).trans (congrArg (prod.fst ≫ ·) c.graph_comp)
        exact congrArg (fun f => pullbackClass (deRhamMap (restrictPointsι _ _ _))
          (pullCrystalClass f _ * pullCrystalClass τ _)) e₁

end SatakeTheory.PairChart

end
