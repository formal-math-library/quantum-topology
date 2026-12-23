import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedPairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.LatticeValues

/-!
# Values of stable systems on framed chains

The value of a stable system on two neighbours of framed chains is the crystal of a member at the
lattice between them.

## Main results

* `SatakeTheory.OneLabel.LatticeCrystals.nonempty_framedLines_iso`: one bundle after the framed one.
* `SatakeTheory.OneLabel.LatticeCrystals.nonempty_firstPair_iso`,
  `SatakeTheory.OneLabel.LatticeCrystals.nonempty_lastPair_iso`: two bundles.
-/

noncomputable section

universe u w x y

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsTheory LanglandsSatake
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι restrictPointsLift)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

/-- Changes of frames with trivial jets. -/
theorem jet_arc_eq_one {C : Type*} {P Q : LoopChain k H C} {f : P ⟶ Q} {φ : P.base ⟶ Q.base}
    (hf : LoopChain.Hom.change f = DiscChange.ofUnit φ 1) {m : ℕ} {i : C}
    {c : ArcGroup k H Q.base} (hc : arcJet m c = 1) (h : ArcGroup.toLoopGroup k H Q.base c =
      (Q.loop i)⁻¹ * LoopChain.Hom.shift f * (LoopChain.Hom.change f).loops H (P.loop i)) :
    (LoopChain.Hom.change f).jet m (LoopChain.arc f i) = 1 := by
  rw [LoopChain.eq_arc f h, hf]
  exact DiscJet.ext ((congrArg (Units.map _) (DiscChange.factor_ofUnit φ 1)).trans (map_one _)) hc

/-- Frames of framed bundles do not change. -/
theorem jet_arc_eq_one_of_loop_eq_one {C : Type*} {P Q : LoopChain k H C} {f : P ⟶ Q}
    {φ : P.base ⟶ Q.base} (hf : LoopChain.Hom.change f = DiscChange.ofUnit φ 1)
    (hs : LoopChain.Hom.shift f = 1) {i : C} (hP : P.loop i = 1) (hQ : Q.loop i = 1) (m : ℕ) :
    (LoopChain.Hom.change f).jet m (LoopChain.arc f i) = 1 :=
  jet_arc_eq_one hf (map_one (arcJet m)) (by simp [hs, hP, hQ])

theorem mk_eq_mk_loopPointOver {n : ℕ} {S : CommAlgCat.{u} k} {g g' : LoopGroup k H S}
    {x : (algSpec (.of k)).obj (.op S) ⟶ ρ.latticeAmbient n k} {hg : HasLevel ρ n g}
    (hx : x = loopPointOver hg) (hg' : HasLevel ρ n g') (h : g = g') :
    (⟨S, x⟩ : (windowPoints ρ n).obj) = ⟨S, loopPointOver hg'⟩ := by
  subst h hx
  rfl

variable {a N : ℕ} {V : Over (Spec (.of k))} (σ : V ⟶ graphAmbient ρ a (a + N))
  (τ : V ⟶ ρ.latticeAmbient a k)

/-- The framed chains of loops with given graphs and lattices, as chains of three bundles. -/
@[reducible] def loopPointsToChains :
    (loopPoints σ τ).toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory :=
  (loopPointsToFramed σ τ).comp (restrictPointsι (framedChains k H 2) (pairLevel ρ a N)
    pairLevel_of_hom)

variable [CharZero k] {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {E : ∀ n, C n ⥤ C (n + 1)}
  {P : ∀ n, ObjectProperty (C n)} {hP : ∀ n M, P n M → P (n + 1) ((E n).obj M)}
  (L : LatticeCrystals ρ hP)

namespace LatticeCrystals

/-- **The values of one level on framed chains of one bundle** are the crystals at the lattice. -/
theorem nonempty_spread_framedLines_iso (n : ℕ) :
    Nonempty ((L.spread (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1
        n).functor ⋙ crystalPullback ((restrictPointsι (framedChains k H 1) (lineLevel ρ n)
          lineLevel_of_hom).comp (framedToLoops k H 1)) ≅
      L.crystal n ⋙ crystalPullback (framedLinePoint ρ n).functor) := by
  let F := (restrictPointsι (framedChains k H 1) (lineLevel ρ n) lineLevel_of_hom).comp
    (framedToLoops k H 1)
  have hF (z) : ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ n 0 1
      (F.obj z) := lineLevel_iff.1 z.property
  refine L.nonempty_spread_iso_window (F := F) hF (comp_windowAtlas_eq hF (fun z => ?_)
    fun f => ?_)
  · exact mk_eq_mk_loopPointOver (hg := z.property) rfl (hF z)
      ((congrArg (· * FramedChain.loop z.obj 0) inv_one).trans (one_mul _)).symm
  · exact jet_arc_eq_one_of_loop_eq_one rfl rfl rfl rfl _

variable {R : Type y} [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
  [∀ n, (E n).Additive] [∀ n, (E n).Linear R] {A : (eventually R E P).FullSubcategory}

/-- **The value on framed chains of one bundle** is the crystal of a member at the lattice. -/
theorem nonempty_framedLines_iso {n : ℕ} (hA : LevelFunctors.start A ≤ n) :
    Nonempty ((crystalPullback ((restrictPointsι (framedChains k H 1) (lineLevel ρ n)
        lineLevel_of_hom).comp (framedToLoops k H 1))).obj
          ((L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj
            A) ≅
      (crystalPullback (framedLinePoint ρ n).functor).obj
        ((L.crystal n).obj ⟨_, LevelFunctors.mem hA⟩)) :=
  nonempty_obj_iso (L.nonempty_spread_framedLines_iso n)
    ((L.levelFunctors _ 0 1).compare A n hA)

/-- **The value on the first two bundles** is the crystal of a member at the first lattice. -/
theorem nonempty_firstPair_iso (hA : LevelFunctors.start A ≤ a + N) :
    Nonempty ((crystalPullback ((loopPointsToChains σ τ).comp (firstPair k H))).obj
          ((L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj
            A) ≅
      (crystalPullback ((restrictPointsι (schemeFunctor V) (isLoopPoint σ τ)
          isLoopPoint_of_hom).comp (ClassicalPrestack.ofFunctorMap (k := k)
            ((Scheme.schemePoints (.of k)).map (σ ≫ graphLattice ρ a (a + N)))))).obj
        ((L.crystal (a + N)).obj ⟨_, LevelFunctors.mem hA⟩)) := by
  let F := (loopPointsToChains σ τ).comp (firstPair k H)
  have e (z : (loopPoints σ τ).obj) : LoopPoint.first z = LoopChain.between (F.obj z) 0 1 :=
    ((congrArg (· * LoopPoint.first z) inv_one).trans (one_mul _)).symm
  have hg (z : (loopPoints σ τ).obj) := (LoopPoint.pairLevel_chain z).hasLevel 0
  have hF (z) : ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ (a + N) 0 1
      (F.obj z) := (congrArg (HasLevel ρ (a + N)) (e z)).mp (hg z)
  refine L.nonempty_pullback_iso_window (F := F) hF hA (comp_windowAtlas_eq hF (fun z => ?_)
    fun f => ?_)
  · obtain ⟨hg', -, h, -⟩ := LoopPoint.exists_level z
    exact mk_eq_mk_loopPointOver ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ graphLattice ρ a (a + N)) h).trans
        (graphPointOver_graphLattice hg' (hg z) le_rfl))) (hF z) (e z)
  · exact jet_arc_eq_one_of_loop_eq_one rfl rfl rfl rfl _

/-- **The value on the last two bundles** is the crystal of a member at the second lattice. -/
theorem nonempty_lastPair_iso (hA : LevelFunctors.start A ≤ a) :
    Nonempty ((crystalPullback ((loopPointsToChains σ τ).comp (lastPair k H))).obj
          ((L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj
            A) ≅
      (crystalPullback ((restrictPointsι (schemeFunctor V) (isLoopPoint σ τ)
          isLoopPoint_of_hom).comp (ClassicalPrestack.ofFunctorMap (k := k)
            ((Scheme.schemePoints (.of k)).map τ)))).obj
        ((L.crystal a).obj ⟨_, LevelFunctors.mem hA⟩)) := by
  let F := (loopPointsToChains σ τ).comp (lastPair k H)
  have e (z : (loopPoints σ τ).obj) : LoopPoint.second z = LoopChain.between (F.obj z) 0 1 :=
    (inv_mul_cancel_left (LoopPoint.first z) (LoopPoint.second z)).symm
  have hF (z) : ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ a 0 1
      (F.obj z) := (LoopPoint.pairLevel_chain z).2
  refine L.nonempty_pullback_iso_window (F := F) hF hA (comp_windowAtlas_eq hF (fun z => ?_)
    fun {z z'} f => ?_)
  · obtain ⟨-, hh, -, h⟩ := LoopPoint.exists_level z
    exact mk_eq_mk_loopPointOver h (hF z) (e z)
  · obtain ⟨c, -, hc, h, -⟩ := LoopPoint.exists_arcs z f
    refine jet_arc_eq_one (φ := f.hom.1) rfl hc (h.trans ?_)
    exact congrArg (· * (DiscChange.ofUnit f.hom.1 1).loops H (LoopPoint.first z))
      (mul_one (LoopPoint.first z')⁻¹).symm

end LatticeCrystals

end SatakeTheory.OneLabel

end
