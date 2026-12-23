/-
Vanishing cycles on simply connected open subsets.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenVanishingPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PerverseStalk
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TrivialCover
import Mathlib.Topology.Homotopy.Lifting

/-!
# Vanishing cycles on simply connected open subsets

On a simply connected open subset a double cover is trivial, so that the vanishing cycles of a
function, with coefficients in its local system, restrict to those with constant coefficients.

## Main results

* `FurtherNotions.SimplyConnectedVanishing.exists_quasiIso`: the restriction.
* `FurtherNotions.SimplyConnectedVanishing.nonempty_stalkEquiv`: its stalks.
-/

open CategoryTheory Topology Set TopCat.Sheaf.Microlocal FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SimplyConnectedVanishing

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- A quasi-isomorphism from an inverse image gives the stalks. -/
def stalkEquiv {k : Type} [CommRing k] {S S' : TopCat.{0}} {c : S' ⟶ S} {V : SheafComplex k S}
    {V' : SheafComplex k S'} (p : inverseImage k c V ⟶ V') [QuasiIso p] (s : S') (i : ℤ) :
    ((stalkFunctor k (c s)).obj V).homology i ≃ₗ[k] ((stalkFunctor k s).obj V').homology i :=
  homologyEquiv (DerivedCategory.Q.mapIso ((stalkImageIso k c s).app V).symm ≪≫
    derivedIso (moduleStalk k s) (@asIso _ _ _ _ (DerivedCategory.Q.map p)
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 ‹_›))) i

section Cover

variable {U Q W : Type} [TopologicalSpace U] [TopologicalSpace Q] [TopologicalSpace W] {p : Q → U}
  (hp : IsDoubleCovering p) (s : C(W, Q))

/-- The map from the trivial double cover which a lift gives. -/
def sectionMap : C(W × Bool, Q) where
  toFun w := cond w.2 (s w.1) (hp.otherPoint (s w.1))
  continuous_toFun := continuous_prod_of_discrete_right.2 fun b => by
    cases b
    exacts [hp.continuous_otherPoint.comp s.continuous, s.continuous]

theorem apply_sectionMap (w : W × Bool) : p (sectionMap hp s w) = p (s w.1) := by
  obtain ⟨w, _ | _⟩ := w
  exacts [hp.apply_otherPoint _, rfl]

theorem eq_of_sectionMap_eq {w w' : W × Bool} (h : w.1 = w'.1)
    (h' : sectionMap hp s w = sectionMap hp s w') : w = w' := by
  obtain ⟨w, b⟩ := w
  obtain ⟨w', b'⟩ := w'
  obtain rfl : w = w' := h
  cases b <;> cases b'
  exacts [rfl, (hp.otherPoint_ne _ h').elim, (hp.otherPoint_ne _ h'.symm).elim, rfl]

end Cover

variable {k : Type} [CommRing k] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {U W : Type} [TopologicalSpace U] [ChartedSpace E U]
  [IsManifold 𝓘(ℂ, E) ω U] [TopologicalSpace W] [ChartedSpace E' W] [IsManifold 𝓘(ℂ, E') ω W]
  [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯}
  {f' : C^ω⟮𝓘(ℂ, E'), W; 𝓘(ℂ), ℂ⟯} {Q : Type} [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p) {X : Set U} {X' : Set W} (hX : ∀ x ∈ X, f x = 0)
  (hX' : ∀ x ∈ X', f' x = 0)

/-- The vanishing cycles restrict to those with constant coefficients. -/
theorem exists_quasiIso (G : C(W, U)) (hG : IsOpenEmbedding G)
    (hf : ∀ w, f' w = f (G w)) (h : MapsTo G X' X) :
    ∃ q : inverseImage k (restrictMap G h) (vanishingCycles k f hp hX) ⟶
      vanishingCycles k f' (isDoubleCovering_fst W) hX', QuasiIso q := by
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero ((hp.2 (G w)).trans_ne two_ne_zero)
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hp.1.existsUnique_continuousMap_lifts G w y hy
  exact ⟨_, quasiIso_vanishingCyclesPullback G (sectionMap hp s) hf h
    (fun y => (apply_sectionMap hp s y).trans (congrFun hs _))
    (fun _ _ => eq_of_sectionMap_eq hp s) hG⟩

/-- The stalks of the vanishing cycles are those with constant coefficients. -/
theorem nonempty_stalkEquiv (G : C(W, U)) (hG : IsOpenEmbedding G) (hf : ∀ w, f' w = f (G w))
    (h : MapsTo G X' X) {w : X'} {z : X} (hz : G w = z) (i : ℤ) :
    Nonempty (((stalkFunctor k (U := TopCat.of X) z).obj (vanishingCycles k f hp hX)).homology i
      ≃ₗ[k] ((stalkFunctor k (U := TopCat.of X') w).obj
        (vanishingCycles k f' (isDoubleCovering_fst W) hX')).homology i) := by
  obtain rfl : restrictMap G h w = z := Subtype.ext hz
  obtain ⟨q, hq⟩ := exists_quasiIso (k := k) hp hX hX' G hG hf h
  exact ⟨stalkEquiv (S' := TopCat.of X') q w i⟩

end FurtherNotions.SimplyConnectedVanishing

end
