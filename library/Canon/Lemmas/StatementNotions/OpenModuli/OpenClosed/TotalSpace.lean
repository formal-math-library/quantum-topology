/-
The total spaces of families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Isomorphisms
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairLaws
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TotalSpace
import Canon.StatementNotions.OpenModuli.DetLine

/-!
# Total spaces of families of surfaces with open and closed boundaries

The total space of a family of surfaces with its outgoing open collars is a pair of spaces, whose
cohomology does not change under pullback.
-/

open ChainFactorization Set Topology Function DetCohomology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OpenClosedFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ}

/-- An outgoing open collar in the total space. -/
def outgoingMap (X : OpenClosedFamily α β n) (k : Fin β.numOpen) :
    C(ExtendedSimplex n × halfAnnulus, ExtendedSimplex n × X.carrier) :=
  totalMap (f := X.outgoing (.inr k)) (X.isCollar_outgoing (.inr k)).1

theorem isOpenEmbedding_outgoingMap (X : OpenClosedFamily α β n) (k : Fin β.numOpen) :
    IsOpenEmbedding (X.outgoingMap k) := isOpenEmbedding_totalMap _

theorem outgoingMap_ne (X : OpenClosedFamily α β n) (k l : Fin β.numOpen) (hkl : k ≠ l)
    (p q : ExtendedSimplex n × halfAnnulus) : X.outgoingMap k p ≠ X.outgoingMap l q := fun h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  rw [h₁] at h₂
  exact X.outgoing_ne _ _ (Sum.inr_injective.ne hkl) _ _ _ h₂

theorem mem_outgoingPart (X : OpenClosedFamily α β n) (q : ExtendedSimplex n × X.carrier) :
    q ∈ X.outgoingPart ↔ ∃ k p, X.outgoingMap k p = q :=
  ⟨fun ⟨k, z, h⟩ => ⟨k, (q.1, z), Prod.ext rfl h⟩, fun ⟨k, p, h⟩ => ⟨k, p.2, h ▸ rfl⟩⟩

/-- The cohomology of a family is that of its members. -/
theorem isQuis_fibreMap (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) :
    (relRestrict (fibreMap b) (fun _ h => h : MapsTo (fibreMap b) {x | (b, x) ∈ X.outgoingPart}
      X.outgoingPart)).IsQuis :=
  isQuis_relRestrict_fibre (a := X.outgoingMap) X.isOpenEmbedding_outgoingMap (fun _ _ => rfl)
    X.outgoingMap_ne b X.mem_outgoingPart (fun _ => Iff.rfl) _

/-- The map of total spaces from a pullback. -/
def comapMap (θ : Fin (m + 1) → Fin (n + 1)) (X : OpenClosedFamily α β n) :
    C(ExtendedSimplex m × (X.comap θ).carrier, ExtendedSimplex n × X.carrier) :=
  ⟨fun q => (ExtendedSimplex.map θ q.1, q.2), ((contMDiff_simplexMap θ).continuous.comp
    continuous_fst).prodMk continuous_snd⟩

theorem mapsTo_comapMap (θ : Fin (m + 1) → Fin (n + 1)) (X : OpenClosedFamily α β n) :
    MapsTo (X.comapMap θ) (X.comap θ).outgoingPart X.outgoingPart := fun _ h => h

/-- The cohomology of a family does not change under pullback. -/
theorem isQuis_comapMap (θ : Fin (m + 1) → Fin (n + 1)) (X : OpenClosedFamily α β n) :
    (relRestrict (X.comapMap θ) (X.mapsTo_comapMap θ)).IsQuis := by
  let b : ExtendedSimplex m := Classical.arbitrary _
  exact isQuis_of_comp (ψ := relRestrict (fibreMap b)
    (fun _ h => h : MapsTo (fibreMap b) {x | (b, x) ∈ (X.comap θ).outgoingPart}
      (X.comap θ).outgoingPart))
    (X.isQuis_fibreMap (ExtendedSimplex.map θ b)) ((X.comap θ).isQuis_fibreMap b)

/-- The absolute cohomology of a product with a simplex. -/
theorem isQuis_fibreMap_empty {M : Type} [TopologicalSpace M] (b : ExtendedSimplex n)
    (h : MapsTo (fibreMap b : C(M, ExtendedSimplex n × M)) ∅ ∅) :
    (relRestrict (fibreMap b) h).IsQuis :=
  isQuis_relRestrict_fibre (K := Empty) (H := halfAnnulus) (a := Empty.elim) (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) b (fun _ => ⟨False.elim, fun ⟨k, _⟩ => k.elim⟩)
    (fun _ => Iff.rfl) _

/-- The absolute cohomology of a family does not change under pullback. -/
theorem isQuis_comapMap_empty (θ : Fin (m + 1) → Fin (n + 1)) (X : OpenClosedFamily α β n)
    (h : MapsTo (X.comapMap θ) ∅ ∅) : (relRestrict (X.comapMap θ) h).IsQuis := by
  let b : ExtendedSimplex m := Classical.arbitrary _
  exact isQuis_of_comp (ψ := relRestrict (fibreMap b) (mapsTo_empty _ _))
    (isQuis_fibreMap_empty (ExtendedSimplex.map θ b) (mapsTo_empty _ _))
    (isQuis_fibreMap_empty b (mapsTo_empty _ _))

variable {X Y : OpenClosedFamily α β n} {φ : ExtendedSimplex n → X.carrier → Y.carrier}

theorem IsIso.mem_outgoingPart_iff (h : IsIso X Y φ) (q : ExtendedSimplex n × X.carrier) :
    q ∈ X.outgoingPart ↔ totalMap h.isEmbeddingFamily q ∈ Y.outgoingPart :=
  exists_congr fun k => exists_congr fun z => by
    rw [totalMap_apply, ← h.outgoing, (h.isEmbeddingFamily.injective q.1).eq_iff]

theorem IsIso.surjective_totalMap (h : IsIso X Y φ) : Surjective (totalMap h.isEmbeddingFamily) :=
  fun q => (h.surjective q.1 q.2).imp' (Prod.mk q.1) fun _ => Prod.ext rfl

/-- Isomorphisms are bijective on cohomology relative to the outgoing open collars. -/
theorem IsIso.isQuis (h : IsIso X Y φ) : (relRestrict (totalMap h.isEmbeddingFamily)
    fun q => (h.mem_outgoingPart_iff q).1).IsQuis :=
  isQuis_relRestrict (isOpenEmbedding_totalMap _) h.surjective_totalMap h.mem_outgoingPart_iff

/-- Isomorphisms are bijective on absolute cohomology. -/
theorem IsIso.isQuis_empty (h : IsIso X Y φ) (h' : MapsTo (totalMap h.isEmbeddingFamily) ∅ ∅) :
    (relRestrict (totalMap h.isEmbeddingFamily) h').IsQuis :=
  isQuis_relRestrict (isOpenEmbedding_totalMap _) h.surjective_totalMap fun _ => Iff.rfl

end StatementNotions.OpenModuli.OpenClosedFamily
