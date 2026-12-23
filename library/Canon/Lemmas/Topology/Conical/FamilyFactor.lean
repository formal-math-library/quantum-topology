/-
Factoring families of open embeddings through open embeddings.
-/
import Canon.Lemmas.Topology.Conical.Family
import Canon.Lemmas.Topology.Conical.DisjointUnionFamily

/-!
# Factoring families of open embeddings through open embeddings

A family of maps whose composite with a family of open embeddings is a family of open embeddings
is one itself: near each point it is the composite with the conically smooth inverse.

## Main results

* `Topology.IsOpenEmbeddingFamily.of_comp`
-/

open Set Filter

noncomputable section

namespace Topology

open ConicallySmoothStratifiedSpace

variable {W X Y : ConicallySmoothStratifiedSpace} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A family of maps whose composite with a family of open embeddings is a family of open
embeddings is one itself. -/
theorem IsOpenEmbeddingFamily.of_comp {f : E × X.carrier → Y.carrier}
    {h : E × W.carrier → Y.carrier} {g : E × W.carrier → X.carrier}
    (hf : IsOpenEmbeddingFamily E f) (hh : IsOpenEmbeddingFamily E h)
    (he : ∀ z, f (z.1, g z) = h z) : IsOpenEmbeddingFamily E g := by
  have hcomp : (fun z : E × X.carrier => (z.1, f z)) ∘ (fun z : E × W.carrier => (z.1, g z)) =
      fun z => (z.1, h z) :=
    funext fun z => Prod.ext rfl (he z)
  have hg : IsOpenEmbedding fun z : E × W.carrier => (z.1, g z) :=
    IsOpenEmbedding.of_comp _ hf.1 (hcomp ▸ hh.1)
  have hmem : ∀ z : E × W.carrier, (z.1, h z) ∈ range fun w : E × X.carrier => (w.1, f w) :=
    fun z => ⟨(z.1, g z), Prod.ext rfl (he z)⟩
  refine Supplements.isOpenEmbeddingFamily_iff.2 ⟨hg, fun w w' hw => ?_, ?_, fun l hl => ?_⟩
  · have h₁ := (Supplements.isOpenEmbeddingFamily_iff.1 hf).2.1 _ _
      (hg.continuous.mapsTo_connectedComponent w hw)
    rw [he w, he w'] at h₁
    exact h₁.symm.trans ((Supplements.isOpenEmbeddingFamily_iff.1 hh).2.1 w w' hw)
  · refine .of_local fun z _ => ?_
    have : Nonempty X.carrier := ⟨g z⟩
    obtain ⟨k, hk⟩ := exists_inverse hf.1 fun _ => Classical.arbitrary _
    refine ⟨univ, isOpen_univ, trivial, ?_⟩
    rw [inter_univ]
    refine ((smooth_inverse_of_isOpenEmbeddingFamily hf hk).comp
      (smooth_of_isOpenEmbeddingFamily hh) hh.1.continuous.snd.continuousOn
      fun w _ => hmem w).congr fun w _ => ?_
    show g w = k (w.1, h w)
    rw [← he w]
    exact (hk (w.1, g w)).symm
  · refine .of_local fun w hw => ?_
    obtain ⟨z, -⟩ := hw
    have : Nonempty W.carrier := ⟨z.2⟩
    obtain ⟨k, hk⟩ := exists_inverse hh.1 fun _ => Classical.arbitrary _
    refine ⟨univ, isOpen_univ, trivial, ?_⟩
    rw [inter_univ]
    refine (((smooth_inverse_of_isOpenEmbeddingFamily hh hk).comp
      ((smooth_of_isOpenEmbeddingFamily hf).mono (subset_univ _))
      hf.1.continuous.snd.continuousOn ?_)).congr ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨u, Prod.ext rfl (he u).symm⟩
    · rintro _ ⟨u, rfl⟩
      show l (u.1, g u) = k (u.1, f (u.1, g u))
      rw [hl, he]
      exact (hk u).symm

end Topology
