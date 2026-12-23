/-
The space of piecewise-linear homeomorphisms with the finest topology.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.HomeoSpace

/-!
# The fine space of piecewise-linear homeomorphisms

The piecewise-linear homeomorphisms of a manifold that fix its boundary carry the finest topology
for which the piecewise-linear families are continuous.  It is finer than the compact-open topology,
and so Hausdorff; on compact sets the two agree.

* `PLBlob.FineHomeoSpace X`: the space.
* `PLBlob.FineHomeoSpace.isClosed_iff`: its closed sets.
* `PLBlob.FineHomeoSpace.toHomeoSpace`: the identity to the compact-open topology.
* `PLBlob.FineHomeoSpace.isClosedEmbedding_domRestrict`: on compact sets the topologies agree.
* `PLBlob.FineHomeoSpace.family`: the piecewise-linear families.
-/

open Set Topology
open SingularSubdivision

noncomputable section

namespace PLBlob

variable {k : ℕ} (X : Manifold (k + 1))

/-- The **space of the piecewise-linear homeomorphisms** of `X` that fix the boundary, with the
finest topology for which the piecewise-linear families over simplices are continuous. -/
def FineHomeoSpace : Type := HomeoSpace X

namespace FineHomeoSpace

instance : TopologicalSpace (FineHomeoSpace X) :=
  ⨆ σ : Σ n, HomeoSpace.families X n, .coinduced (σ.2.1 : Splx σ.1 → HomeoSpace X) inferInstance

variable {X}

/-- A set is closed if its preimages under all piecewise-linear families are. -/
theorem isClosed_iff {s : Set (FineHomeoSpace X)} :
    IsClosed s ↔ ∀ n, ∀ σ ∈ HomeoSpace.families X n, IsClosed (σ ⁻¹' s : Set (Splx n)) := by
  refine isClosed_iSup_iff.trans ⟨fun h n σ hσ => ?_, fun h σ => ?_⟩
  · exact isClosed_coinduced.1 (h ⟨n, σ, hσ⟩)
  · exact isClosed_coinduced.2 (h σ.1 σ.2.1 σ.2.2)

variable (X) in
/-- The identity, to the compact-open topology. -/
def toHomeoSpace : C(FineHomeoSpace X, HomeoSpace X) where
  toFun f := f
  continuous_toFun := continuous_iff_isClosed.2 fun _ hs =>
    isClosed_iff.2 fun _ σ _ => hs.preimage σ.continuous

instance : T2Space (HomeoSpace X) := inferInstanceAs (T2Space (Subtype _))

instance : T2Space (FineHomeoSpace X) :=
  .of_injective_continuous (f := toHomeoSpace X) (fun _ _ h => h) (toHomeoSpace X).continuous

/-- **On compact sets this is the compact-open topology.** -/
theorem isClosedEmbedding_domRestrict {K : Set (FineHomeoSpace X)} (hK : IsCompact K) :
    IsClosedEmbedding (K.domRestrict (toHomeoSpace X)) :=
  have := isCompact_iff_compactSpace.1 hK
  ((toHomeoSpace X).continuous.comp continuous_subtype_val).isClosedEmbedding
    fun _ _ h => Subtype.ext h

/-- The piecewise-linear families over simplices, as singular simplices. -/
def family {n : ℕ} (σ : HomeoSpace.families X n) : C(Splx n, FineHomeoSpace X) where
  toFun := σ.1
  continuous_toFun := continuous_iff_isClosed.2 fun _ hs => isClosed_iff.1 hs n σ.1 σ.2

end FineHomeoSpace

end PLBlob

end
