import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.MutualTransverse
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Reading

/-!
# Two readings from germs along the link

Let cells of two frames have one link. If, once the second cells are moved as little as a
condition needs and are in general position, the white surface of each has a trace in the cells
of the other for given numbers of endpoints, then there are two such readings. The moved cells
may be taken to be carried by a homeomorphism as near the identity as wanted, in Lipschitz norm.

## Main results

* `Canon.Flyping.FrameCells.exists_readings_of_traces`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter
open scoped Topology NNReal

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C C' : Type*} [Nonempty C] [Nonempty C'] {F : Frame C} {F' : Frame C'}

/-- **Two readings from traces.** When moved cells in general position have traces in each other
for the numbers of endpoints `n` and `n'`, they can be read in each other with these numbers. -/
theorem exists_readings_of_traces (S₁ : FrameCells F E) (S₂ : FrameCells F' E)
    (hlink : S₂.linkSet = S₁.linkSet) (hred : F.IsReduced) (hred' : F'.IsReduced)
    (hconn : ∀ k l, Relation.EqvGen (fun a b => F.under a = b ∨ Frame.flip a = b) k l)
    (hconn' : ∀ k l, Relation.EqvGen (fun a b => F'.under a = b ∨ Frame.flip a = b) k l)
    (hfull : ∀ t ∈ S₂.triangles, ∀ a ⊆ t, (a : Set E) ⊆ S₂.linkSet →
      convexHull ℝ (a : Set E) ⊆ S₂.linkSet)
    (Φ : Finset (E →ᴬ[ℝ] ℝ)) (hΦ : ∀ l ∈ Φ, ∃ x, l x ≠ 0) {ε : ℝ≥0} (hε : 0 < ε) (n : C × Bool → ℕ)
    (n' : C' × Bool → ℕ)
    (htraces : ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ S₁.linkSet, q v = v) →
      ∀ S₂' : FrameCells F' E, S₂'.linkSet = S₁.linkSet →
        S₂'.triangles = S₂.triangles.image (Finset.image q) →
        (∀ k, S₂'.white k = (S₂.white k).image (Finset.image q)) →
        (∀ k, S₂'.black k = (S₂.black k).image (Finset.image q)) →
        S₂'.whiteTriangles = S₂.whiteTriangles.image (Finset.image q) →
        Set.InjOn q (vertices S₂.triangles : Set E) →
        (∀ v ∈ vertices S₂.triangles, v ∉ S₁.linkSet → ∀ l ∈ Φ, l (q v) ≠ 0) →
        (∃ G : E ≃ₜ E, IsImage G S₂ S₂' ∧ LipschitzWith ε (fun x => G x - x) ∧
          Set.EqOn G id S₁.linkSet) →
        S₁.IsTransverse S₂'.whiteTriangles → S₂'.IsTransverse S₁.whiteTriangles →
        (∀ M : Marks F, (∀ c, M.band c = false) → M.numEnds = n →
            Nonempty (S₁.Trace S₂'.whiteTriangles M)) ∧
          ∀ M : Marks F', (∀ c, M.band c = false) → M.numEnds = n' →
            Nonempty (S₂'.Trace S₁.whiteTriangles M)) :
    ∃ (S₂' : FrameCells F' E), S₁.linkSet = S₂'.linkSet ∧
      ∃ (Q₁ : S₁.Reading S₂'.whiteTriangles) (Q₂ : S₂'.Reading S₁.whiteTriangles),
        Q₁.state.numEnds = n ∧ Q₂.state.numEnds = n' := by
  obtain ⟨q, G, S₂', hA, hfix, hinj, hav, -, -, -, hLip, hfixed, himg, hlink', htri, hwhite, hblack,
    hwhites, h₁, h₂⟩ := exists_mutualTransverse S₁ S₂ finrank_euclideanSpace_fin hlink hred hred'
      hconn hconn' hfull Φ hΦ hε htraces
  obtain ⟨ht₁, ht₂⟩ := hA S₂' hlink' htri hwhite hblack hwhites hinj hav ⟨G, himg, hLip, hfixed⟩
    h₁ h₂
  obtain ⟨Q₁, hQ₁⟩ := h₁.nonempty_reading hred n ht₁
  obtain ⟨Q₂, hQ₂⟩ := h₂.nonempty_reading hred' n' ht₂
  exact ⟨S₂', hlink'.symm, Q₁, Q₂, hQ₁, hQ₂⟩

end Canon.Flyping.FrameCells
