/-
Two pictures with one straight row and the same framings over it agree there.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceMove
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# Pictures with the same row

Two pictures of graphs that show the same straight row, with the same framings along it, have the
same decorated points there.

## Main results

* `Links5.RibbonRelation.mem_ribbons_of_row`
-/

universe u v w

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph EmbeddedRibbonGraph ManifoldOrientation TangleEnd)
open Canon.Skein (IsPositiveEmbedding IsStraightRow RibbonPicture RibbonPoint SpacePicture
  columnBox coord)
open RibbonSkein.OtherBridge

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- The point with its direction multiplied by a number. -/
def scalePoint (r : ℝ) (d : RibbonPoint κ I M) : RibbonPoint κ I M :=
  (d.framed, ⟨d.direction.proj, (r • (d.direction.2 : E) : E)⟩, d.colour)

/-- The picture shows with a point its positive multiples, and points have one place. -/
structure IsDirected (P : RibbonPicture κ Coupon I M) : Prop where
  proj : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj
  scale : ∀ d ∈ P.ribbons, ∀ r : ℝ, 0 < r → scalePoint r d ∈ P.ribbons

variable [IsManifold I ∞ M]

/-- The picture of a graph is directed. -/
theorem isDirected_ofGraph (G : EmbeddedRibbonGraph κ Coupon I M) :
    IsDirected (RibbonPicture.ofGraph G) := by
  constructor
  · rintro _ ⟨e, t, ht, r, hr, rfl⟩
    rcases e with i | i <;> rfl
  · rintro _ ⟨e, t, ht, r, hr, rfl⟩ q hq
    exact ⟨e, t, ht, q * r, mul_pos hq hr, Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl
      (heq_of_eq (smul_smul q r (G.velocity e t : E)))) rfl)⟩

/-- What a closed graph shows in an embedded space is directed. -/
theorem isDirected_spacePicture {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Injective φ)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) : IsDirected (spacePicture φ T) where
  proj _ hd := hφ ((isDirected_ofGraph T.1).proj _ hd)
  scale d hd r hr := by
    have e : mapPoint φ (scalePoint r d) = scalePoint r (mapPoint φ d) :=
      Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl
        (heq_of_eq ((mfderiv (𝓡 3) I φ d.direction.proj).map_smul r d.direction.2))) rfl)
    exact (show mapPoint φ _ ∈ _ from e ▸ (isDirected_ofGraph T.1).scale _ hd r hr)

/-- A decorated point over a point of the embedded space is the image of one of space. -/
theorem exists_mapPoint [FiniteDimensional ℝ E] {o : ManifoldOrientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ) {d : RibbonPoint κ I M}
    (hd : d.direction.proj = d.framed.proj) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : φ z = d.framed.proj) : ∃ d₀ : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      mapPoint φ d₀ = d ∧ d₀.framed.proj = z := by
  obtain ⟨n, hn⟩ := (hφ.bijective_mfderiv z).2 d.framed.2
  obtain ⟨v, hv⟩ := (hφ.bijective_mfderiv z).2 d.direction.2
  exact ⟨(⟨z, n⟩, ⟨z, v⟩, d.colour), Prod.ext (Bundle.TotalSpace.ext hz (heq_of_eq hn))
    (Prod.ext (Bundle.TotalSpace.ext (hz.trans hd.symm) (heq_of_eq hv)) rfl), rfl⟩

/-- **Pictures with the same row and the same framings along it** have the same decorated points
there. -/
theorem mem_ribbons_of_row {P Q : SpacePicture κ Coupon} {l : List (TangleEnd κ)}
    {y : Fin l.length → ℝ} {b c : ℝ} (hP : IsStraightRow P l y b c) (hQ : IsStraightRow Q l y b c)
    (hP' : IsDirected P) (hQ' : IsDirected Q)
    (hW : ∀ j, ∀ w ∈ Icc b c, ∀ p ∈ P.ribbons, ∀ q ∈ Q.ribbons, p.framed.proj = !₂[y j, w, 0] →
      q.framed.proj = !₂[y j, w, 0] → (p.framed.2 : EuclideanSpace ℝ (Fin 3)) = q.framed.2)
    {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hd : d ∈ P.ribbons)
    (hm : d.framed.proj ∈ columnBox b c) : d ∈ Q.ribbons := by
  obtain ⟨j, h0, h2, -, ⟨hcol, hsgn⟩, hd0, hd2⟩ := hP.straight d hd hm
  obtain ⟨e, he, hee⟩ := hQ.covered j (d.framed.proj 1) hm.2.2
  have hde : d.framed.proj = !₂[y j, d.framed.proj 1, 0] := by
    ext k
    fin_cases k
    exacts [h0.trans (by simp), by simp, h2.trans (by simp)]
  have hpe : d.framed.proj = e.framed.proj := hde.trans hee.symm
  obtain ⟨j', h0', -, -, ⟨hcol', hsgn'⟩, he0, he2⟩ := hQ.straight e he (hpe ▸ hm)
  obtain rfl : j = j' := hQ.strictMono.injective
    (h0.symm.trans ((congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hpe).trans h0'))
  have key : ∀ v w : EuclideanSpace ℝ (Fin 3), v 0 = 0 → v 2 = 0 → w 0 = 0 → w 2 = 0 → w 1 ≠ 0 →
      v = (v 1 / w 1) • w := fun v w h0 h2 h0' h2' h1 => by
    ext k
    fin_cases k <;> simp [h0, h2, h0', h2', h1]
  have hr : 0 < coord 1 d.direction / coord 1 e.direction := by
    revert hsgn hsgn'
    generalize (l.get j).2 = ε
    cases ε
    exacts [fun h h' => div_pos_of_neg_of_neg h h', fun h h' => div_pos h h']
  have e' : d = scalePoint (coord 1 d.direction / coord 1 e.direction) e :=
    Prod.ext (Bundle.TotalSpace.ext hpe (heq_of_eq (hW j _ hm.2.2 d hd e he hde hee)))
      (Prod.ext (Bundle.TotalSpace.ext ((hP'.proj d hd).trans (hpe.trans (hQ'.proj e he).symm))
        (heq_of_eq (key _ _ hd0 hd2 he0 he2 fun h => hr.ne' (by
          rw [show coord 1 e.direction = 0 from h, div_zero])))) (hcol.trans hcol'.symm))
  exact e' ▸ hQ'.scale e he _ hr

end Links5.RibbonRelation

end
