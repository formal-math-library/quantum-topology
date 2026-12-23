import Canon.Lemmas.ClassicalLanglands.Representation.StableLine
import Canon.Lemmas.SatakeCategory.DualGroup.DualIso

/-!
# The weights below a highest weight

An irreducible representation of a pinned group with highest weight `μ` has a vector of weight
`μ`, all its weights are `μ` minus sums of simple roots, and `μ` pairs non-negatively with the
simple coroots. These are the properties by which `exists_symmetric_pinned_equivalence` tells
which object the representation goes to.

## Main results

* `RootPairing.Base.WeightRep.IsSimple.sub_mem_closure`: the weights of a simple weight
  representation.
* `SatakeCategory.weightSpace_of_isHighestWeight`: the three properties.
-/

noncomputable section

universe u v

open CategoryTheory HopfAlgebra

namespace SatakePackage.RootPairing.Base.WeightRep

open _root_.RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] {b : P.Base} {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : WeightRep k b V}

/-- Every weight of an irreducible representation is the singular one minus simple roots. -/
theorem IsSimple.sub_mem_closure (hρ : ρ.IsSimple) {μ ν : X} {v : V} (hv : ρ.IsSingular μ v)
    (hv0 : v ≠ 0) (hν : ρ.wt ν ≠ ⊥) : μ - ν ∈ AddSubmonoid.closure (P.root '' b.support) := by
  by_contra hne
  refine hν (eq_bot_iff.2 ?_)
  have hle : (⊤ : Submodule k V) ≤ ⨆ (χ : X) (_ : χ ≠ ν), ρ.wt χ := by
    rw [← hρ.lowerSpan_eq_top hv hv0]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    refine Submodule.mem_iSup_of_mem (μ - b.rootSum w)
      (Submodule.mem_iSup_of_mem (fun h => hne ?_) (ρ.lowerVec_mem hv.mem w))
    rw [← h, sub_sub_cancel]
    refine AddSubmonoid.list_sum_mem _ fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _ j.2)
  exact fun x hx => (ρ.iSupIndep_wt ν).le_bot ⟨hx, hle Submodule.mem_top⟩

end SatakePackage.RootPairing.Base.WeightRep

namespace SatakePackage.SatakeCategory

open _root_.SatakeCategory

open SatakePackage

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {B : Type u} [CommRing B]
  [HopfAlgebra k B] [Algebra.FiniteType k B] [ConnectedSpace (PrimeSpectrum B)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k B X} {ι : Type v}
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}

/-- An irreducible representation with highest weight `μ` has a vector of weight `μ`, its other
weights lie below, and `μ` is dominant for the based root datum of the pinning. -/
theorem weightSpace_of_isHighestWeight (hB : IsReductive k B) (hR : P.HasBasedRootDatum R b)
    {V : FDComod k B} [Simple V] {μ : X} (h : P.IsHighestWeight V μ) :
    FDComod.weightSpace P.torus V μ ≠ ⊥ ∧
      (∀ χ, FDComod.weightSpace P.torus V χ ≠ ⊥ →
        μ - χ ∈ AddSubmonoid.closure (R.root '' b.support)) ∧
      ∀ i : b.support, 0 ≤ R.coroot' i μ := by
  obtain ⟨-, ι₀, _, R₀, _, ⟨F⟩⟩ := exists_rootDecomposition_pinning hB hR
  have := Fintype.ofFinite ι₀
  obtain ⟨b₀, T, hb₀, -, hT⟩ := F.exists_triangularFrame_borelLie
  obtain ⟨v, hv, hv0⟩ := (BorelTorus.isHighestWeight_iff hT).1 h
  have hV := TriangularFrame.simple_iff_isSimple (F := T).1 ‹Simple V›
  refine ⟨(Submodule.ne_bot_iff _).2 ⟨v, hv.mem, hv0⟩, fun χ hχ => ?_, fun i => ?_⟩
  · rw [hR.image_support, ← hb₀.image_support]
    exact hV.sub_mem_closure hv hv0 hχ
  · obtain ⟨j, hj, hroot⟩ : R.root i ∈ R₀.root '' b₀.support := by
      rw [hb₀.image_support, ← hR.image_support]
      exact Set.mem_image_of_mem _ i.2
    have hco := DFunLike.congr_fun ((hR.isCoroot i).unique _ (hroot ▸ hb₀.isCoroot j)) μ
    exact le_of_le_of_eq (hv.coroot'_nonneg hv0 hj) hco.symm

end SatakePackage.SatakeCategory
