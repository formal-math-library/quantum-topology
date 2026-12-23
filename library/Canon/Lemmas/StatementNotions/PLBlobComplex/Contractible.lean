/-
The blob complex of a ball for the largest local relation.
-/
import Canon.Lemmas.Homology.HomotopyOverField
import Canon.Lemmas.FurtherProofs.BlobGluing.FieldChains
import Canon.Lemmas.FurtherProofs.BlobGluing.HomologyMaps
import Canon.Lemmas.StatementNotions.PLBlobChain.DegreeZero
import Canon.Lemmas.StatementNotions.PLBlobLabels.Whole
import Canon.Lemmas.StatementNotions.PLLocalRelations.All
import Canon.Lemmas.StatementNotions.SignedTuples.Contraction

/-!
# The blob complex of the largest local relation

If every combination of fields is a relation, then the blob complex of a ball is contractible.

## Main results

* `PLBlob.LocalRelations.nonempty_homotopy_all`
-/

open CategoryTheory

universe w

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [Field K]

/-- The blob complex of a ball is **contractible** if every combination of fields is a relation. -/
theorem nonempty_homotopy_all (hX : X.IsBall) (C : Set (S.Field X.boundary)) :
    Nonempty (Homotopy (𝟙 ((all S K).blobComplex C)) 0) := by
  classical
  obtain ⟨D, e, he⟩ := Blob.exists_whole hX
  have hQ (Q : Finset (Blob X)) (b) : b ∈ insert D Q ↔ b = D ∨ b ∈ Q := Finset.mem_insert
  have key (m) := exact_boundary (V := (all S K).labels C) (D := D)
    (fun Q _ y y' h => FurtherProofs.BlobGluing.toFields_injective _ (by
      rw [← FurtherProofs.BlobGluing.toFields_res (Finset.subset_insert D Q), h]
      exact FurtherProofs.BlobGluing.toFields_res (Finset.subset_insert D Q) y'))
    (fun Q hQ' hD => ((isForget_res hD (hQ Q) (Finset.subset_insert D Q)).bijective_of_whole he
      hQ').2) m
  have hd (m) : (((all S K).blobComplex C).d (m + 1) m).hom = boundary ((all S K).labels C) m :=
    congr(ModuleCat.Hom.hom $(complex_d ((all S K).labels C) m))
  refine HomologicalComplex.nonempty_homotopy_zero _ fun q => ?_
  rw [← HomologicalComplex.homologyMap_zero _ _ q]
  refine FurtherProofs.BlobGluing.homologyMap_eq fun z hz => ?_
  suffices ∃ w, (((all S K).blobComplex C).d (q + 1) q).hom w = z from
    this.imp fun w hw => hw.trans (sub_zero z).symm
  rw [hd]
  cases q with
  | succ q =>
    rw [ChainComplex.next_nat_succ] at hz
    exact (key q z).1 ((LinearMap.congr_fun (hd q) z).symm.trans hz)
  | zero =>
    let N := LinearMap.range (boundary ((all S K).labels C) 0)
    refine (Submodule.Quotient.mk_eq_zero N).1 <| LinearMap.congr_fun
      (chains_hom_ext (U := all S K) (f := N.mkQ) (g := 0) fun B x v hx => ?_) z
    refine (Submodule.Quotient.mk_eq_zero N).2 ?_
    let B' : Fin 1 ↪ Blob X := ⟨fun _ => D, fun _ _ _ => Subsingleton.elim _ _⟩
    let v' (b : Blob X) : S.Field b.ball →₀ K := .single (S.restrict b x) 1
    have hB (b) : b ∉ entries B := by simp
    have hB' (b) : b ∈ entries B' ↔ b = D ∨ b ∈ entries B := by
      rw [or_iff_left (hB b)]
      exact Finset.mem_map.trans ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, Finset.mem_univ _, h.symm⟩⟩
    have hle : entries B ⊆ entries B' := fun b hb => (hB b hb).elim
    have hD : Minimal (· ∈ entries B') D :=
      ⟨(hB' D).2 (.inl rfl), fun b hb _ => ((hB' b).1 hb).elim (·.ge) fun h => (hB b h).elim⟩
    have hx' : (all S K).IsDiagram C (entries B') x v' :=
      ⟨⟨hx.1.1.of_whole he fun b => (hB' b).1, hx.1.2⟩,
        fun t _ => Finsupp.single_mem_supported K _ rfl⟩
    have h := (isForget_res (hB D) hB' hle).sum hx' hD fun b hb => (hB b hb.1).elim
    rw [Finsupp.sum_single_index (by simp), one_smul, hx'.1.1.replace_restrict_self hD] at h
    let y : ((all S K).labels C).obj (.op (entries B')) := (all S K).diagram C (entries B') x v'
    refine ⟨gen _ B' subset_rfl y, ?_⟩
    rw [boundary_gen, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
      gen_congr _ (Subsingleton.elim _ B) _ hle, ← gen_res _ B subset_rfl hle]
    exact congrArg _ (h.trans (diagram_congr fun t ht => (hB t ht.1).elim))

end PLBlob.LocalRelations
