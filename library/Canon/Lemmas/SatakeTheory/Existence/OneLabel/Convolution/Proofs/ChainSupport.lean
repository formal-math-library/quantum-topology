import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FamilyPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.PulledSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.UnitValue
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.JointSupport

/-!
# Supports of products on chains of loops

A product of crystals on chains of loops, each of which vanishes off the chains whose loop between
two neighbours has a given level, vanishes off the chains for which all these loops have their
levels.

## Main results

* `SatakeTheory.OneLabel.cutOut_hasLevels`: chains of given levels are cut out by equations.
* `SatakeTheory.OneLabel.zeroColours_pairProduct`, `SatakeTheory.OneLabel.zeroColours_tripleProduct`:
  products of sheaves on pairs of bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory LanglandsStatement LanglandsTheory DerivedGeometry
  InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsSpectral (sheafColours toSheafColours colourPullback sheafTensor
  isSymmetricMonoidalFunctor_pullback)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace SatakeTheory.OneLabel

section Colours

variable {k : Type u} [Field k] [CharZero k] {E T : ClassicalPrestack k}

/-- A sheaf that is zero off each of finitely many sets of points is zero off their intersection. -/
theorem zeroColours_forall {ι : Type*} [Finite ι] {S : ι → Set T.obj}
    (hS : ∀ i {a b : T.obj}, (a ⟶ b) → a ∈ S i → b ∈ S i)
    (h : ∀ i, CutOut T (S i) (avoiding T (S i))) {M : sheafColours T.deRham}
    (hM : ∀ i, zeroColours (avoiding T (S i)) M) :
    zeroColours (avoiding T {a | ∀ i, a ∈ S i}) M := by
  have : (toSheafColours T.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor T.deRham)
  let e := (toSheafColours T.deRham).objObjPreimageIso M
  refine ⟨_, mem_zeroCrystals_iff.1 (mem_zeroCrystals_avoiding h _ hS fun i => ?_), ⟨e⟩⟩
  obtain ⟨N, hN, ⟨f⟩⟩ := hM i
  exact mem_zeroCrystals_iff.2
    (hN.of_iso ((toSheafColours T.deRham).preimageIso (f ≪≫ e.symm)))

/-- Supports of pullbacks. -/
theorem zeroColours.pullback (G : E.toBasedCategory ⥤ᵇ T.toBasedCategory) {S : Set T.obj}
    (hS : ∀ {a b : T.obj}, (a ⟶ b) → a ∈ S → b ∈ S) {M : sheafColours T.deRham}
    (hM : zeroColours (avoiding T S) M) : zeroColours (avoiding E {e | G.obj e ∈ S})
      ((colourPullback (deRhamMap G)).obj M) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := hM
  exact ⟨_, hN.pullback G hS, ⟨(underlyingToColoursIso
    (isSymmetricMonoidalFunctor_pullback (deRhamMap G))).symm.app N ≪≫
      (colourPullback (deRhamMap G)).mapIso e⟩⟩

/-- Sheaves that are zero off a set of points are zero off larger ones. -/
theorem zeroColours.mono {S S' : Set T.obj} (h : S ⊆ S') {M : sheafColours T.deRham}
    (hM : zeroColours (avoiding T S) M) : zeroColours (avoiding T S') M := by
  obtain ⟨N, hN, e⟩ := hM
  exact ⟨N, fun y hy => hN y fun b f hb hbS => hy b f hb (h hbS), e⟩

end Colours

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {I : Type}

variable (ρ : MatrixRealisation k H)

/-- **The chains whose loops have the levels of their windows** are cut out by equations. -/
theorem cutOut_hasLevels [Preorder I] [Finite I] (l : I → ℕ) :
    CutOut (loopPrestack k H I) {P | hasLevels ρ l P}
      (avoiding (loopPrestack k H I) {P | hasLevels ρ l P}) := by
  let S (p : {p : I × I // p.1 < p.2}) : Set (loopPrestack k H I).obj :=
    {b | ofLevel (BasedFunctor.id (loopPrestack k H I).toBasedCategory) ρ (l p.1.1 - l p.1.2)
      p.1.1 p.1.2 b}
  have e : {P | ∀ p, P ∈ S p} = {P | hasLevels ρ l P} :=
    Set.ext fun P => ⟨fun h i j hij => h ⟨(i, j), hij⟩, fun h p => h p.2⟩
  exact cast (congrArg (fun S => CutOut (loopPrestack k H I) S (avoiding _ S)) e)
    (cutOut_forall (S := S) (fun p => ofLevel_of_hom) fun p => cutOut_ofLevel _ ρ _ _ _)

variable [CharZero k] {ρ}

/-- Levels of the loops between neighbours are enough. -/
theorem zeroColours_hasLevels {n : ℕ} {l : Fin (n + 1) → ℕ}
    (hl : ∀ i : Fin n, l i.succ ≤ l i.castSucc)
    {M : sheafColours (loopPrestack k H (Fin (n + 1))).deRham}
    (hM : ∀ i : Fin n, supportedColours ρ
      (BasedFunctor.id (loopPrestack k H (Fin (n + 1))).toBasedCategory) i.castSucc i.succ
        (l i.castSucc - l i.succ) M) :
    zeroColours (avoiding (loopPrestack k H (Fin (n + 1))) {P | hasLevels ρ l P}) M := by
  let S (i : Fin n) : Set (loopPrestack k H (Fin (n + 1))).obj :=
    {b | ofLevel (BasedFunctor.id (loopPrestack k H (Fin (n + 1))).toBasedCategory) ρ
      (l i.castSucc - l i.succ) i.castSucc i.succ b}
  exact (zeroColours_forall (S := S) (fun _ => ofLevel_of_hom)
    (fun _ => cutOut_ofLevel _ ρ _ _ _) hM).mono
      fun _ h => hasLevels_of_neighbours (Fin.antitone_iff_succ_le.2 hl) h

/-- The pullback of a sheaf on pairs of bundles to chains. -/
theorem supportedColours_bundlePair (i j : I) {a N : ℕ} (h : a ≤ N)
    {M : sheafColours (loopPrestack k H (Fin 2)).deRham}
    (hM : supportedColours ρ (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 a
      M) : supportedColours ρ (BasedFunctor.id (loopPrestack k H I).toBasedCategory) i j N
        ((colourPullback (deRhamMap (bundlePair k H i j))).obj M) :=
  (zeroColours.pullback (bundlePair k H i j) ofLevel_of_hom hM).mono fun _ hP =>
    LoopChain.hasLevel_mono h _ hP

/-- **A product of two sheaves on pairs of bundles vanishes off the chains of given levels.** -/
theorem zeroColours_pairProduct {l : Fin 3 → ℕ} {a b : ℕ} (ha : l 1 + a ≤ l 0) (hb : l 2 + b ≤ l 1)
    {M N : sheafColours (loopPrestack k H (Fin 2)).deRham}
    (hM : supportedColours ρ (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 a M)
    (hN : supportedColours ρ (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 b N) :
    zeroColours (avoiding (loopPrestack k H (Fin 3)) {P | hasLevels ρ l P})
      ((colourPullback (deRhamMap (bundlePair k H 0 1))).obj M ⊗
        (colourPullback (deRhamMap (bundlePair k H 1 2))).obj N) := by
  have h₀ : l 1 ≤ l 0 := by omega
  have h₁ : l 2 ≤ l 1 := by omega
  refine zeroColours_hasLevels (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact supportedColours_tensor_left
      (supportedColours_bundlePair 0 1 (N := l 0 - l 1) (by omega) hM) _
  · exact supportedColours_tensor_right
      (supportedColours_bundlePair 1 2 (N := l 1 - l 2) (by omega) hN) _

/-- **A product of three sheaves on pairs of bundles vanishes off the chains of given levels.** -/
theorem zeroColours_tripleProduct {l : Fin 4 → ℕ} {a b c : ℕ} (ha : l 1 + a ≤ l 0)
    (hb : l 2 + b ≤ l 1) (hc : l 3 + c ≤ l 2)
    {M N K : sheafColours (loopPrestack k H (Fin 2)).deRham}
    (hM : supportedColours ρ (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 a M)
    (hN : supportedColours ρ (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 b N)
    (hK : supportedColours ρ (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 c K) :
    zeroColours (avoiding (loopPrestack k H (Fin 4)) {P | hasLevels ρ l P})
      (((colourPullback (deRhamMap (bundlePair k H 0 1))).obj M ⊗
        (colourPullback (deRhamMap (bundlePair k H 1 2))).obj N) ⊗
          (colourPullback (deRhamMap (bundlePair k H 2 3))).obj K) := by
  have h₀ : l 1 ≤ l 0 := by omega
  have h₁ : l 2 ≤ l 1 := by omega
  have h₂ : l 3 ≤ l 2 := by omega
  refine zeroColours_hasLevels (Fin.forall_fin_succ.2 ⟨h₀, Fin.forall_fin_two.2 ⟨h₁, h₂⟩⟩)
    (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
  · exact supportedColours_tensor_left (supportedColours_tensor_left
      (supportedColours_bundlePair 0 1 (N := l 0 - l 1) (by omega) hM) _) _
  · exact supportedColours_tensor_left (supportedColours_tensor_right
      (supportedColours_bundlePair 1 2 (N := l 1 - l 2) (by omega) hN) _) _
  · exact supportedColours_tensor_right
      (supportedColours_bundlePair 2 3 (N := l 2 - l 3) (by omega) hK) _

end SatakeTheory.OneLabel

end
