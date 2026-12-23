import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.Realisation
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.BaseEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelPresentation
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.SpareDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.SolidTori

/-!
# A Seifert decomposition is presented by its model link

The numbers of each tube are expanded into a chain with entries at least two after the first, and
the model of these chains, realised on its pieces, presents the decomposed manifold.

## Main results

* `Canon.SeifertDecomposition.isPresentedBy_of_placing`;
* `Canon.SeifertDecomposition.exists_seifertModel_isPresentedBy`.
-/

noncomputable section

open Set Metric Topology Sum
open scoped Manifold

namespace Canon.SeifertDecomposition

variable {M : ClosedOrientedManifold 3} (D : SeifertDecomposition M)

/-- A link on the pieces of a placed model with the framings of the model presents the decomposed
manifold. -/
theorem isPresentedBy_of_placing {cs : List (List ℤ)} (hlen : cs.length = D.count)
    (hcol : ∀ i : Fin D.count,
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = D.p i ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = D.q i) ∨
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = -(D.p i : ℤ) ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -D.q i))
    {y : Fin (cs.length + 1 + D.genus) → ℂ} {ρ : ℝ} (hy : IsBlockPlacing y ρ)
    (L : SpatialFramedLink) (π : SeifertPiece cs D.genus ≃ Fin L.numComponents)
    (hπ : ∀ x, range (L.curve (π x)) = pieceCore y ρ x ∧
      L.framingNumber (π x) = pieceFraming x) :
    M.IsPresentedBy L := by
  obtain ⟨c, hc, hcd, hceq, hc0⟩ := D.exists_spareDisc
  have hm : (D.count + 1) + D.genus = cs.length + 1 + D.genus := by rw [hlen]
  refine D.isPresentedBy_of_pieces hlen hcol hy L π hπ SeifertHandle.filling (hc (Fin.last _)) hc0
    fun {d} hd hdi => ?_
  obtain ⟨e, f, hec, hei, hf, hrim, hdisc, hcov, hmeet, hdj⟩ :=
    exists_baseEmbedding (g := D.genus) (m := D.count + 1) (y ∘ Fin.cast hm) hy.pos
      (fun i j hij => (hy.disjoint (fun h => hij (Fin.cast_injective _ h))).mono
        (closedBall_subset_closedBall (by linarith [hy.pos]))
        (closedBall_subset_closedBall (by linarith [hy.pos]))) hd hdi hc hcd
  have e1 : ∀ k, (y ∘ Fin.cast hm) (Fin.natAdd (D.count + 1) k) =
      y (Fin.natAdd (cs.length + 1) k) := fun k =>
    congrArg y (Fin.ext (by simp [hlen]))
  have e2 : ∀ i : Fin D.count, (y ∘ Fin.cast hm) (Fin.castAdd D.genus i.castSucc) =
      y (Fin.castAdd D.genus (Fin.cast hlen.symm i).castSucc) := fun i =>
    congrArg y (Fin.ext (by simp))
  have e3 : (y ∘ Fin.cast hm) (Fin.castAdd D.genus (Fin.last D.count)) =
      y (Fin.castAdd D.genus (Fin.last cs.length)) :=
    congrArg y (Fin.ext (by simp [hlen]))
  simp only [e1] at hec hei hrim hcov hmeet
  exact ⟨e, f, ⟨hec, hei, fun k => (hf k).1, fun k => (hf k).2, hrim,
    fun i x hx => by rw [← hceq i x hx, ← hdisc _ x hx, e2]; rfl, hcov, hmeet, hdj⟩,
    fun x hx => e3 ▸ hdisc _ x hx⟩

/-- A Seifert decomposition has a model of chains of its numbers that presents it, with entries at
least two after the first and no suffix of numerator zero. -/
theorem exists_seifertModel_isPresentedBy :
    ∃ (cs : List (List ℤ)) (hlen : cs.length = D.count) (L : SpatialFramedLink)
      (e : Fin (seifertStrands cs D.genus) ≃ Fin L.numComponents),
      L.IsSeifertModel cs D.genus e ∧ M.IsPresentedBy L ∧
      (∀ i : Fin D.count,
        (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = D.p i ∧
          chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = D.q i) ∨
        (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = -(D.p i : ℤ) ∧
          chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -D.q i)) ∧
      ∀ c ∈ cs, (∀ x ∈ c.tail, 2 ≤ x) ∧ ∀ t, t <:+ c → chainMatrix t 0 0 ≠ 0 := by
  choose ch hcol _ htail hsuf using fun i : Fin D.count =>
    exists_chainMatrix_col (Int.natCast_pos.2 (D.p_pos i)) (D.isCoprime i)
  obtain ⟨cs, rfl⟩ : ∃ cs, cs = List.ofFn ch := ⟨_, rfl⟩
  have hlen : (List.ofFn ch).length = D.count := List.length_ofFn
  have hcol' : ∀ i : Fin D.count,
      (chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 0 0 = D.p i ∧
        chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 1 0 = D.q i) ∨
      (chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 0 0 = -(D.p i : ℤ) ∧
        chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 1 0 = -D.q i) := fun i => by
    simpa using hcol i
  obtain ⟨y, ρ, hy, L, e, hL, π, hπ⟩ :=
    exists_isSeifertModel_pieces (List.ofFn ch) D.genus
  refine ⟨_, hlen, L, e, hL, D.isPresentedBy_of_placing hlen hcol' hy L π hπ, hcol', fun l hl => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  exact ⟨htail i, hsuf i⟩

end Canon.SeifertDecomposition

end
