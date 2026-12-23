/-
Moves of a singular manifold carried to open parts of it.
-/
import Canon.Lemmas.Topology.Conical.DisjointUnionFamily

/-!
# Families of embeddings from moves of the ambient space

Let `j` and `j'` be families of open embeddings of `X` and `X'` into `Y`, and `F`, `G` families of
maps of `Y` that keep the strata, are conically smooth and inverse to each other where they are
used.  If `F` carries the image of `j` into that of `j'`, it gives a family of open embeddings of
`X` into `X'`.

## Main results

* `Topology.IsOpenEmbeddingFamily.exists_conj`: the family of embeddings.
-/

open Set Filter

noncomputable section

namespace Topology

variable {X X' Y : ConicallySmoothStratifiedSpace} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A conically smooth move of `Y` with a conically smooth inverse, carrying the image of one
family of embeddings into that of another, gives a family of embeddings between their sources. -/
theorem IsOpenEmbeddingFamily.exists_conj {j : E × X.carrier → Y.carrier}
    {j' : E × X'.carrier → Y.carrier} (hj : IsOpenEmbeddingFamily E j)
    (hj' : IsOpenEmbeddingFamily E j') {S D : Set (E × Y.carrier)}
    {F G : E × Y.carrier → Y.carrier} (hD : IsOpen D)
    (hF : IsConicallySmoothFamilyOn E S F) (hFc : ContinuousOn F S)
    (hG : IsConicallySmoothFamilyOn E D G) (hGc : ContinuousOn G D)
    (hjS : ∀ z, (z.1, j z) ∈ S) (hjD : ∀ z, (z.1, F (z.1, j z)) ∈ D)
    (hFj : ∀ z, (z.1, F (z.1, j z)) ∈ range fun w => (w.1, j' w))
    (hGF : ∀ z, G (z.1, F (z.1, j z)) = j z)
    (hFG : ∀ w ∈ D, (w.1, G w) ∈ range (fun z => (z.1, j z)) → F (w.1, G w) = w.2)
    (hstrat : ∀ w ∈ S, Y.toStratifiedSpace.strat (F w) = Y.toStratifiedSpace.strat w.2) :
    ∃ f, IsOpenEmbeddingFamily E f ∧ ∀ z, j' (z.1, f z) = F (z.1, j z) := by
  choose c hc using hFj
  have hc₁ : ∀ z, (c z).1 = z.1 := fun z => congrArg Prod.fst (hc z)
  let f : E × X.carrier → X'.carrier := fun z => (c z).2
  have hf : ∀ z, j' (z.1, f z) = F (z.1, j z) := fun z => by
    have h := congrArg Prod.snd (hc z)
    rwa [← Prod.mk.eta (p := c z), hc₁ z] at h
  obtain ⟨hje, hjl, hjs, hjk⟩ := Supplements.isOpenEmbeddingFamily_iff.1 hj
  obtain ⟨hje', hjl', hjs', hjk'⟩ := Supplements.isOpenEmbeddingFamily_iff.1 hj'
  have hjc : Continuous j := continuous_snd.comp hje.continuous
  have hΦc : Continuous fun z : E × X.carrier => F (z.1, j z) :=
    hFc.comp_continuous (continuous_fst.prodMk hjc) hjS
  have hΦ : IsOpenEmbedding fun z : E × X.carrier => (z.1, F (z.1, j z)) := by
    refine .of_continuous_injective_isOpenMap (continuous_fst.prodMk hΦc) (fun z z' h => ?_)
      fun W hW => ?_
    · refine hje.injective (Prod.ext (congrArg Prod.fst h :) ?_)
      show j z = j z'
      rw [← hGF z, ← hGF z']
      exact congrArg G h
    · have himage : (fun z : E × X.carrier => (z.1, F (z.1, j z))) '' W =
          D ∩ (fun w => (w.1, G w)) ⁻¹' ((fun z => (z.1, j z)) '' W) := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨hjD z, z, hz, Prod.ext rfl (hGF z).symm⟩
        · rintro ⟨hw, z, hz, hzw⟩
          refine ⟨z, hz, Prod.ext (congrArg Prod.fst hzw :) ?_⟩
          show F (z.1, j z) = w.2
          rw [show (z.1, j z) = (w.1, G w) from hzw]
          exact hFG w hw ⟨z, hzw⟩
      rw [himage]
      exact (continuous_fst.continuousOn.prodMk hGc).isOpen_inter_preimage hD
        (hje.isOpenMap W hW)
  have hemb : IsOpenEmbedding fun z : E × X.carrier => (z.1, f z) := by
    refine IsOpenEmbedding.of_comp _ hje' ?_
    convert hΦ using 1
    funext z
    exact Prod.ext rfl (hf z)
  refine ⟨f, Supplements.isOpenEmbeddingFamily_iff.2
    ⟨hemb, fun a b hab => ?_, ?_, fun k hk => ?_⟩, hf⟩
  · have key : ∀ a : E × X.carrier, Y.toStratifiedSpace.strat (j' (a.1, f a)) =
        Y.toStratifiedSpace.strat (j a) := fun a => by
      rw [hf a]
      exact hstrat _ (hjS a)
    have h := hjl' _ _ (hemb.continuous.mapsTo_connectedComponent a hab)
    rw [key a, key b] at h
    exact h.symm.trans (hjl a b hab)
  · rcases isEmpty_or_nonempty X.carrier with hX | hX
    · intro φ hφ ψ hψ
      exact (hX.false (φ.map (0, OpenCone.apex))).elim
    obtain ⟨k', hk'⟩ := exists_inverse hje' fun _ => f (0, Classical.arbitrary X.carrier)
    have hrange : ∀ z : E × X.carrier, (z.1, F (z.1, j z)) ∈ range fun w => (w.1, j' w) :=
      fun z => ⟨(z.1, f z), Prod.ext rfl (hf z)⟩
    refine ((hjk' k' hk').comp (hF.comp hjs hjc.continuousOn fun z _ => hjS z)
      hΦc.continuousOn fun z _ => hrange z).congr fun z _ => ?_
    show f z = k' (z.1, F (z.1, j z))
    rw [← hf z, hk' (z.1, f z)]
  · rcases isEmpty_or_nonempty X.carrier with hX | hX
    · intro φ hφ ψ hψ
      exact (hX.false (ψ.map (0, OpenCone.apex))).elim
    obtain ⟨kj, hkj⟩ := exists_inverse hje fun _ => Classical.arbitrary X.carrier
    let R : Set (E × X'.carrier) := range fun z => (z.1, f z)
    have hR : ∀ w ∈ R, (w.1, j' w) ∈ D ∧ (w.1, G (w.1, j' w)) ∈ range fun z => (z.1, j z) := by
      rintro _ ⟨z, rfl⟩
      show (z.1, j' (z.1, f z)) ∈ D ∧ (z.1, G (z.1, j' (z.1, f z))) ∈ range fun z => (z.1, j z)
      rw [hf z]
      exact ⟨hjD z, z, Prod.ext rfl (hGF z).symm⟩
    have hjc' : ContinuousOn j' R := (continuous_snd.comp hje'.continuous).continuousOn
    refine ((hjk kj hkj).comp (hG.comp (hjs'.mono (subset_univ R)) hjc' fun w hw => (hR w hw).1)
      (hGc.comp (continuous_fst.continuousOn.prodMk hjc') fun w hw => (hR w hw).1)
      fun w hw => (hR w hw).2).congr ?_
    rintro _ ⟨z, rfl⟩
    show k (z.1, f z) = kj (z.1, G (z.1, j' (z.1, f z)))
    rw [hk z, hf z, hGF z, hkj z]

end Topology

end
