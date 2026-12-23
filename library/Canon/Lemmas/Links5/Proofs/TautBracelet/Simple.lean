/-
An irreducible loop is not null-homotopic.
-/
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Ideal
import Canon.Lemmas.SharedLemmasB.IrreducibleSupport
import Canon.Lemmas.FurtherNotions.Bracelet.Contraction
import Canon.Lemmas.FurtherNotions.Bracelet.TautLoop

/-!
# Irreducible loops are simple loops

* `Links5.isSimple_of_isIrreducible`: an irreducible loop does not contract off the marked points,
  for otherwise it would bound a disc without marked points.
-/

open Set Function MarkedSurface FurtherNotions.Bracelet
open scoped Manifold ContDiff

namespace Links5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S} [T2Space S]
  [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **An irreducible loop is simple**: it has no crossings and does not contract. -/
theorem isSimple_of_isIrreducible {L : CurveDiagram (𝓡∂ 2) S P} (hL : L.IsLoop)
    (h : L.IsIrreducible) : L.IsSimple := by
  have h0 := (SharedLemmasB.isIrreducible_iff_cross_eq_empty.1 h).1
  refine ⟨h0, ?_⟩
  rintro (i | i) hi
  · exact absurd i.2 (by simp [hL.1])
  obtain ⟨F, x, hF0, hF1, hper⟩ := exists_contraction hi
  let U : TopologicalSpace.Opens S := ⟨(P : Set S)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  obtain ⟨f, hf, hfF⟩ := Surface.boundsDisk_range_of_loopHomotopic_const (S := U)
    (ρ := fun s => F (0, s)) (c := x) (fun t t' htt => by
      by_contra hne
      have h1 : L.path (.inr i) t ∈ L.cross := by
        rw [(isLoopCurve_path hL i).2]
        refine ⟨t, t', fun hfr => hne ?_, rfl, ?_⟩
        · obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 hfr.symm
          exact ⟨m, by linarith⟩
        · rw [← hF0, ← hF0, htt]
      rw [h0] at h1
      exact h1)
    ⟨F, F.continuous, fun _ => rfl, hF1, hper⟩
  refine (SharedLemmasB.isIrreducible_iff_support.1 h).2.2.1 ∅ ⟨range fun z => (f z : S),
    L.support, ⟨_, Topology.IsEmbedding.subtypeVal.comp hf, rfl, ?_⟩, (empty_union _).symm,
    inter_empty _, ?_, empty_inter _⟩
  · rw [image_comp, hfF, ← range_comp, support_eq_range hL i]
    exact congrArg range (funext hF0)
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact (f z).2 hz

end Links5
