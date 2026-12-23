import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.BoundingClass
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# Chains spanning a piece of a manifold

A compact piece of a manifold onto which a neighbourhood retracts, what is outside going into its
frontier, carries a chain modulo two with boundary in the frontier that is null at no inner point of
the piece.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.exists_chain_of_retraction`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

/-- A compact piece `K` of a manifold, with a neighbourhood that retracts onto it and sends what is
off `K \ F` into `F`, carries a chain modulo two with boundary in `F`, null at no point of `K`
off `F`. -/
theorem IsTopologicalManifoldWithBoundary.exists_chain_of_retraction {Y : Type}
    [TopologicalSpace Y] {m : ℕ} (hY : IsTopologicalManifoldWithBoundary (m + 2) Y)
    {K F V : Set Y} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hbd : manifoldBoundary (m + 2) Y ∩ K ⊆ F) (hint : IsOpen (K \ F)) (r : C(V, Y))
    (hrK : ∀ z, r z ∈ K) (hr : ∀ z : V, (z : Y) ∈ K → r z = z)
    (hrF : ∀ z : V, (z : Y) ∉ K \ F → r z ∈ F) :
    ∃ c ∈ twistedWithin (ZMod 2) K (m + 2),
      chainBoundary Y (ZMod 2) (m + 1) c ∈ twistedWithin (ZMod 2) F (m + 1) ∧
        ∀ x ∈ K \ F, ¬ IsRelNull ∅ {x} c := by
  have := hY.t2Space
  have hval : IsOpenEmbedding (Subtype.val : V → Y) := hV.isOpenEmbedding_subtypeVal
  have hV' : IsTopologicalManifoldWithBoundary (m + 2) V := hY.of_isOpenEmbedding hval
  obtain ⟨c, hcyc, hcn⟩ := hV'.exists_relCycle_of_isCompact (U := Subtype.val ⁻¹' K)
    (by rw [hval.isEmbedding.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 hKV]; exact hK)
  refine ⟨pushTwisted (ZMod 2) r (m + 2) c,
    pushTwisted_mem_within r (A := univ) (fun z _ ↦ hrK z) (by rw [twistedWithin_univ]; trivial),
    ?_, fun x hx hnull ↦ ?_⟩
  · rw [← chainBoundary_pushTwisted]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hcyc
    rw [← hab, map_add]
    refine add_mem (pushTwisted_mem_within r (A := (Subtype.val ⁻¹' K : Set V)ᶜ)
      (fun z hz ↦ hrF z fun h ↦ hz h.1) ha)
      (pushTwisted_mem_within r (A := manifoldBoundary (m + 2) V)
      (fun z hz ↦ hrF z fun h ↦ h.2 ?_) hb)
    exact hbd ⟨(mem_manifoldBoundary_iff_of_isOpenEmbedding hval z).2 hz, h.1⟩
  -- near the point the retraction is the identity
  let x' : V := ⟨x, hKV hx.1⟩
  set N : Set V := Subtype.val ⁻¹' (K \ F)
  let ι : C(N, V) := subtypeInclusion N
  have hι : IsOpenEmbedding ι := (hint.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
  have hxB : x' ∉ manifoldBoundary (m + 2) V := fun h ↦
    hx.2 (hbd ⟨(mem_manifoldBoundary_iff_of_isOpenEmbedding hval x').2 h, hx.1⟩)
  have hc : IsRelCycle ∅ {x'} c := by
    have h := hcyc.mono (singleton_subset_iff.2 (show x' ∈ Subtype.val ⁻¹' K from hx.1))
    rwa [IsRelCycle, awayChains_of_subset_compl (subset_compl_singleton_iff.2 hxB)] at h
  rw [show ({x'} : Set V) = ι '' {⟨x', hx⟩} from by rw [image_singleton]; rfl] at hc
  obtain ⟨z, hz, hcz⟩ := exists_pushTwisted_isRelNull_sub ι hι
    (by rw [image_singleton]; exact isClosed_singleton) hc
  rw [preimage_empty] at hz
  rw [image_singleton] at hcz
  have hrx : MapsTo r ({x'}ᶜ : Set V) ({x}ᶜ : Set Y) := fun w hw (h : r w = x) ↦ by
    by_cases hwK : (w : Y) ∈ K \ F
    · exact hw (Subtype.ext ((hr w hwK.1).symm.trans h))
    · exact hx.2 (h ▸ hrF w hwK)
  have h1 : IsRelNull ∅ {x} (pushTwisted (ZMod 2) (r.comp ι) (m + 2) z) := by
    rw [← pushTwisted_pushTwisted]
    simpa using hnull.sub (hcz.pushTwisted r (mapsTo_empty _ _) hrx)
  have hj : IsOpenEmbedding (r.comp ι) := by
    convert hval.comp hι using 1
    exact funext fun w ↦ hr _ w.2.1
  have hjx : (r.comp ι) '' {⟨x', hx⟩} = {x} := by
    rw [image_singleton]
    exact congrArg singleton (hr x' hx.1)
  have hzn := isRelNull_of_pushTwisted (r.comp ι) hj (K := {⟨x', hx⟩})
    (by rw [hjx]; exact isClosed_singleton) (B := ∅) (by rwa [preimage_empty]) (by rwa [hjx])
  rw [preimage_empty] at hzn
  refine hcn x' hx.1 (IsRelNull.of_empty ?_)
  have := hcz.add (hzn.pushTwisted ι (B' := ∅) (L := {x'}) (mapsTo_empty _ _)
    fun w hw (h : ι w = x') ↦ hw (hι.injective (a₂ := ⟨x', hx⟩) h))
  rwa [sub_add_cancel] at this

end Canon
