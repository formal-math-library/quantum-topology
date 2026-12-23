import Canon.Lemmas.StatementNotions.PLBlobComplex.Boundary
import Canon.Lemmas.StatementNotions.PLBlobLabels.Examples
import Canon.Lemmas.StatementNotions.PLBlobs.Whole
import Canon.Lemmas.StatementNotions.PLBlobs.Push
import Canon.Lemmas.StatementNotions.SignedTuples.Entries
import Canon.Lemmas.StatementNotions.SignedTuples.Maps

/-!
# Blob diagrams labelled by their own fields

For the largest local relation, a field that splits along a configuration of blobs gives a blob
diagram, whose labels are the restrictions of the field.  These diagrams form a complex like that of
the faces of a simplicial complex.

## Main definitions

* `PLBlob.LocalRelations.ownChain K B x`: the blob diagram on the blobs `B` labelled by `x`.

## Main results

* `PLBlob.LocalRelations.d_ownChain`: the boundary.
* `PLBlob.exists_isCut_whole`: the configuration of a ball in itself.
-/

universe w

noncomputable section

namespace PLBlob

namespace LocalRelations

open Function SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {m : ℕ}

/-- The restrictions of a field, as labels. -/
abbrev ownLabels (K : Type w) [CommRing K] (x : S.Field X) (b : Blob X) : S.Field b.ball →₀ K :=
  .single (S.restrict b x) 1

/-- The blob diagram on the blobs `B` labelled by the field `x` itself. -/
def ownChain (K : Type w) [CommRing K] (B : Fin m ↪ Blob X) (x : S.Field X) :
    ((all S K).blobComplex (X := X) Set.univ).X m :=
  gen ((all S K).labels Set.univ) B subset_rfl
    ((all S K).diagram Set.univ (entries B) x (ownLabels K x))

variable {K : Type w} [CommRing K]

/-- Forgetting a blob. -/
theorem forgetDiagram_ownLabels {U : LocalRelations S K} {P Q : Finset (Blob X)} {a : Blob X}
    {x : S.Field X} (hx : S.IsCut Q x) (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)
    {C : Set (S.Field X.boundary)} :
    U.forgetDiagram C P Q a x (ownLabels K x) = U.diagram C P x (ownLabels K x) := by
  rw [forgetDiagram]
  split_ifs with h
  · rw [Finsupp.sum_single_index (by simp), one_smul, hx.replace_restrict_self h.1]
  · refine diagram_congr fun t ht => ?_
    rw [gluedLabels]
    split_ifs with hat
    · rw [Finsupp.mapDomain_single, hx.replace_restrict_self (minimal_of_lt hQ ht hat)]
    · rfl

/-- The boundary forgets the blobs, one after the other. -/
theorem d_ownChain {B : Fin (m + 1) ↪ Blob X} {x : S.Field X} (hx : S.IsCut (entries B) x) :
    ((all S K).blobComplex (X := X) Set.univ).d (m + 1) m (ownChain K B x) =
      ∑ i : Fin (m + 1), (-1 : K) ^ (i : ℕ) • ownChain K (SignedTuples.forget B i) x :=
  congr($(complex_d ((all S K).labels Set.univ) m) _).trans <|
    (boundary_gen_diagram (isDiagram_all hx (Set.mem_univ _))).trans <|
      Finset.sum_congr rfl fun i _ =>
        congrArg _ (congrArg _ (forgetDiagram_ownLabels hx (mem_entries_forget B i).2))

/-- Without blobs there are no labels. -/
theorem gen_eq_ownChain (B : Fin 0 ↪ Blob X) (x : S.Field X)
    (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
    gen ((all S K).labels Set.univ) B subset_rfl ((all S K).diagram Set.univ (entries B) x v) =
      ownChain K .ofIsEmpty x := by
  obtain rfl := Subsingleton.elim B .ofIsEmpty
  exact congrArg _ (diagram_congr fun t ht => by simp at ht)

/-- The boundary of a diagram with one blob is the field. -/
theorem d_ownChain_one {B : Fin 1 ↪ Blob X} {x : S.Field X} (hx : S.IsCut (entries B) x) :
    ((all S K).blobComplex (X := X) Set.univ).d 1 0 (ownChain K B x) = ownChain K .ofIsEmpty x := by
  rw [d_ownChain hx, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    Subsingleton.elim (SignedTuples.forget B 0) .ofIsEmpty]

/-- The diagram is not zero. -/
theorem ownChain_ne_zero {K : Type w} [Field K] {B : Fin m ↪ Blob X} {x : S.Field X}
    (hx : S.IsCut (entries B) x) : ownChain K B x ≠ 0 :=
  gen_diagram_all_ne_zero hx (Set.mem_univ _)

/-- Diagrams with different blobs are different. -/
theorem ownChain_ne_ownChain {K : Type w} [Field K] {B B' : Fin m ↪ Blob X} {x y : S.Field X}
    (hx : S.IsCut (entries B) x) (h : entries B ≠ entries B') : ownChain K B x ≠ ownChain K B' y :=
  fun h' => ownChain_ne_zero hx (gen_eq_zero_of_entries_ne h h')

end LocalRelations

open SignedTuples in
/-- A ball is a blob in itself, and all fields split along it. -/
theorem exists_isCut_whole {n : ℕ} {X : Manifold (n + 1)} (hX : X.IsBall) : ∃ B : Fin 1 ↪ Blob X,
    ∀ {k : ℕ} (S : SystemOfFields k) (x : S.Field X), S.IsCut (entries B) x := by
  obtain ⟨b, e, he⟩ := Blob.exists_whole hX
  refine ⟨⟨fun _ => b, Function.injective_of_subsingleton _⟩, fun S x =>
    SystemOfFields.IsCut.of_whole (P := ∅) he (fun t ht => .inl ?_)
      ⟨X, .homeo (.refl _), x, S.restricts_id x, by simp⟩⟩
  obtain ⟨_, -, rfl⟩ := Finset.mem_map.1 ht
  rfl

open SignedTuples in
/-- The configurations on two manifolds form a configuration on their disjoint union. -/
theorem isCut_append {n k : ℕ} {S : SystemOfFields k} {X Y Z : Manifold (n + 1)} {i : X → Z}
    {j : Y → Z} (h : Manifold.IsSum i j) {p q m : ℕ} (hm : p + q = m) {B : Fin p ↪ Blob X}
    {B' : Fin q ↪ Blob Y} {x : S.Field X} {y : S.Field Y} {z : S.Field Z}
    (hB : S.IsCut (entries B) x) (hB' : S.IsCut (entries B') y) (hx : S.Restricts i z x)
    (hy : S.Restricts j z y) : S.IsCut (entries (append (Blob.sumEmb h) hm B B')) z :=
  hB.sum h hB' hx hy fun b hb => by
    rw [entries_append] at hb
    simpa [Blob.sumEmb] using hb

end PLBlob

end
