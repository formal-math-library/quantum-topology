import Canon.Lemmas.StatementNotions.PLBlobComplex.Boundary
import Canon.Lemmas.StatementNotions.PLBlobLabels.Extend
import Canon.StatementNotions.PLBlobChain

/-!
# Blob diagrams span the blob complex

Chain maps out of a blob complex, or out of a tensor product of two, are determined by their values
on blob diagrams.

## Main results

* `PLBlob.LocalRelations.blobComplex_hom_ext`, `PLBlob.LocalRelations.tensor_hom_ext`.
-/

open Function CategoryTheory MonoidalCategory Opposite FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}
  {X Y : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field Y.boundary)}

theorem gen_diagram {m : ℕ} {B : Fin m ↪ Blob X} {Q : Finset (Blob X)} (hQ : entries B = Q) {x v} :
    gen (U.labels C) B hQ.le (U.diagram C Q x v) = U.chain C B x v := by
  subst hQ
  rfl

/-- Only the labels of the blobs count. -/
theorem chain_congr {m : ℕ} {B : Fin m ↪ Blob X} {x : S.Field X}
    {v v' : ∀ b : Blob X, S.Field b.ball →₀ K} (h : ∀ i, v (B i) = v' (B i)) :
    U.chain C B x v = U.chain C B x v' :=
  congrArg (gen (U.labels C) B subset_rfl) <| diagram_congr fun t ht => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ht.1
    exact h i

/-- Linear maps agree if they agree on blob diagrams. -/
theorem chains_hom_ext {m : ℕ} {A : Type*} [AddCommGroup A] [Module K A]
    {f g : (U.blobComplex C).X m →ₗ[K] A} (h : ∀ (B : Fin m ↪ Blob X) x v,
      U.IsDiagram C (entries B) x v → f (U.chain C B x v) = g (U.chain C B x v)) : f = g :=
  hom_ext fun B y => congr($(labels_hom_ext (U := U) (f := f ∘ₗ gen (U.labels C) B subset_rfl)
    (g := g ∘ₗ gen (U.labels C) B subset_rfl) fun x v hx => h B x v hx) y)

/-- Chain maps agree if they agree on blob diagrams. -/
theorem blobComplex_hom_ext {A : ChainComplex (ModuleCat.{w} K) ℕ} {f g : U.blobComplex C ⟶ A}
    (h : ∀ {m : ℕ} (B : Fin m ↪ Blob X) x v, U.IsDiagram C (entries B) x v →
      f.f m (U.chain C B x v) = g.f m (U.chain C B x v)) : f = g := by
  ext m : 1
  exact ModuleCat.hom_ext (chains_hom_ext h)

/-- Chain maps out of a tensor product agree if they agree on pairs of blob diagrams. -/
theorem tensor_hom_ext {A : ChainComplex (ModuleCat.{w} K) ℕ}
    {f g : U.blobComplex C ⊗ U.blobComplex C' ⟶ A}
    (h : ∀ {p q : ℕ} (B : Fin p ↪ Blob X) (B' : Fin q ↪ Blob Y) x v y u,
      U.IsDiagram C (entries B) x v → U.IsDiagram C' (entries B') y u →
        pairing f rfl (U.chain C B x v) (U.chain C' B' y u) =
          pairing g rfl (U.chain C B x v) (U.chain C' B' y u)) : f = g :=
  pairing_ext fun {p q n} hn c c' => by
    subst hn
    exact congr($(chains_hom_ext (f := pairing f rfl) (g := pairing g rfl) fun B x v hx =>
      chains_hom_ext fun B' y u hy => h B B' x v y u hx hy) c c')

end PLBlob.LocalRelations

end
