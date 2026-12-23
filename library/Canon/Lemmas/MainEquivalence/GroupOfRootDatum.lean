/-
The reductive group of a based root datum with its Borel subgroup and maximal torus.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Saturation
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Pinning

/-!
# The reductive group of a based root datum

Every reduced root datum with a base is that of a connected reductive group with a Borel subgroup
and a maximal torus: the lemma behind examples and counterexamples of higher rank.

## Main results

* `MainEquivalence.exists_borelTorus`: the group, its positive roots and its coroots.
* `MainEquivalence.exists_borelTorus_of_reductiveDatum`: the group with given simple roots and
  coroots.
-/

noncomputable section

open HopfAlgebra FurtherNotions

universe u

namespace MainEquivalence

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- Every reduced root datum with a base is that of a connected reductive group with a Borel
subgroup and a maximal torus. -/
theorem exists_borelTorus {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] {R : RootDatum ι X Y} [R.IsReduced] (b : R.Base) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H), IsReductive k H ∧
      ConnectedSpace (PrimeSpectrum H) ∧ ∃ P : BorelTorus k H X,
        P.positiveRoots = R.root '' {i | b.IsPos i} ∧
          ∀ i, P.IsCoroot (R.root i) (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom := by
  have := Fintype.ofFinite ι
  have hconn : ConnectedSpace (PrimeSpectrum (b.FunctionRing k)) :=
    RootPairing.Base.FunctionRing.connectedSpace
  let T := RootPairing.Base.FunctionRing.triangularFrame k b
  obtain ⟨F⟩ := T.nonempty_rootDecomposition
  exact ⟨b.FunctionRing k, _, _, T.isReductive, hconn, F.toBorelTorus F.minimal_isTorus_ker b,
    RootDecomposition.positiveRoots_eq (P := F.toBorelTorus F.minimal_isTorus_ker b) F rfl,
    (F.hasBasedRootDatum_toPinning F.minimal_isTorus_ker b).isCoroot⟩

/-- Every reductive datum consists of the simple roots and coroots of a connected reductive group
with a Borel subgroup and a maximal torus. -/
theorem exists_borelTorus_of_reductiveDatum {I X : Type u} [Fintype I] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (D : QuantumGroup.ReductiveDatum I X) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H), IsReductive k H ∧
      ConnectedSpace (PrimeSpectrum H) ∧ ∃ P : BorelTorus k H X,
        (∀ i, D.root i ∈ P.positiveRoots ∧ P.IsCoroot (D.root i) (D.coroot i)) ∧
          P.positiveRoots ⊆ AddSubmonoid.closure (Set.range D.root) := by
  classical
  have : Finite D.cartan.roots := D.isFiniteType.finite_roots
  obtain ⟨H, _, _, hH, hconn, P, hpos, hcor⟩ := exists_borelTorus k D.base
  refine ⟨H, _, _, hH, hconn, P, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact hpos ▸ ⟨_, D.base.isPos_of_mem_support (Finset.mem_map_of_mem _ (Finset.mem_univ i)),
      D.rootDatum_root_simpleIndex i⟩
  · have := hcor (D.cartan.simpleIndex i)
    rw [D.rootDatum_root_simpleIndex, D.rootDatum_coroot_simpleIndex] at this
    exact this
  · rw [hpos]
    rintro _ ⟨β, hβ, rfl⟩
    refine AddSubmonoid.closure_mono ?_
      (D.base.flip.coroot_mem_corootCone_of_isPos (D.base.flip_isPos hβ))
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hγ)
    exact ⟨i, (D.rootDatum_root_simpleIndex i).symm⟩

end MainEquivalence
