/-
Lemmas only: the sheaves on a stratum are the representations of its fundamental group.
-/
import Canon.Lemmas.MicrolocalSheaf.Strata.Monodromy
import Canon.Lemmas.Topology.Sheaves.LocalSystem.Representation

/-!
# Sheaves on a stratum and representations

On a path-connected, locally path-connected and semilocally simply connected space, taking the
monodromy is an equivalence from the locally constant sheaves to the representations of the
fundamental group. The same holds for the sheaves that are locally constant on such an open or
closed subset of a space and zero outside of it.

## Main results

* `TopCat.isEquivalence_monodromyFunctor`
* `MicrolocalSheaf.isEquivalence_stratumMonodromy_of_isOpen`
* `MicrolocalSheaf.isEquivalence_stratumMonodromy_of_isClosed`
-/

universe u

open CategoryTheory

namespace TopCat

variable {k : Type u} [Field k] {X : TopCat.{u}} [PathConnectedSpace X]
  [LocallyPathConnectedSpace X]

/-- **Locally constant sheaves are representations of the fundamental group.** -/
theorem isEquivalence_monodromyFunctor (hX : SemilocallySimplyConnected X) (x : X) :
    (monodromyFunctor k x).IsEquivalence where
  essSurj := ⟨fun V ↦ by
    have hF := V.ρ.isLocallyConstant_localSystemSheaf hX
    obtain ⟨e, he⟩ := V.ρ.exists_localSystemSheaf_equiv hX hF.transport
    exact ⟨⟨V.ρ.localSystemSheaf, hF⟩, ⟨Rep.mkIso (.mk e fun g ↦ LinearMap.ext (he g))⟩⟩⟩

end TopCat

namespace MicrolocalSheaf

variable (k : Type u) [Field k] {X : TopCat.{u}} {S : Set X} [PathConnectedSpace S]
  [LocallyPathConnectedSpace S]

/-- The sheaves on an open stratum are the representations of its fundamental group. -/
theorem isEquivalence_stratumMonodromy_of_isOpen (hS : IsOpen S)
    (hS' : SemilocallySimplyConnected S) (s : S) : (stratumMonodromy k s).IsEquivalence :=
  have := isEquivalence_stratumRestriction_of_isOpen k hS
  have := TopCat.isEquivalence_monodromyFunctor (k := k) (X := TopCat.of S) hS' s
  Functor.isEquivalence_trans _ _

/-- The sheaves on a closed stratum are the representations of its fundamental group. -/
theorem isEquivalence_stratumMonodromy_of_isClosed (hS : IsClosed S)
    (hS' : SemilocallySimplyConnected S) (s : S) : (stratumMonodromy k s).IsEquivalence :=
  have := isEquivalence_stratumRestriction_of_isClosed k hS
  have := TopCat.isEquivalence_monodromyFunctor (k := k) (X := TopCat.of S) hS' s
  Functor.isEquivalence_trans _ _

end MicrolocalSheaf
