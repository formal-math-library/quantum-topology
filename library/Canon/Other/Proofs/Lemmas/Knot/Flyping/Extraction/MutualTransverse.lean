import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsImage
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Trace
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Transverse
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.WhiteSurface

/-!
# Two sets of cells on one link in general position

The cells of one frame are moved, the link staying fixed, until the white surface of each frame
is transverse to the cells of the other.

## Main results

* `Canon.Flyping.FrameCells.exists_mutualTransverse`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Module
open scoped Topology NNReal

variable {C C' : Type*} {F : Frame C} {F' : Frame C'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [DecidableEq E]

/-- The white surface of a reduced and connected frame is transverse to other cells on its link
that its triangles cross in general position away from the link. -/
theorem isTransverse_whiteTriangles [Nonempty C'] {S : FrameCells F E} {S' : FrameCells F' E}
    (hred : F'.IsReduced)
    (hconn : ∀ k l, Relation.EqvGen (fun a b => F'.under a = b ∨ Frame.flip a = b) k l)
    (hlink : S'.linkSet = S.linkSet)
    (h : ∀ t ∈ S'.triangles, ∀ τ ∈ S.triangles, ∀ a ⊆ t, ∀ f ⊆ τ, ∀ x ∈ openFace a,
      x ∈ openFace f → x ∉ S.linkSet →
      5 ≤ a.card + f.card ∧ affineSpan ℝ (↑(a ∪ f) : Set E) = ⊤) :
    S.IsTransverse S'.whiteTriangles := by
  obtain ⟨c⟩ := ‹Nonempty C'›
  exact ⟨isEmbedded_whiteTriangles, isSurface_whiteTriangles, isConnected_whiteTriangles hconn,
    ⟨_, (mem_boundary_whiteTriangles hred).2
      ⟨(c, false), mem_image_of_mem _ (mem_range.2 (S'.linkLength_pos _))⟩⟩,
    (boundary_space_whiteTriangles hred).trans hlink,
    fun t ht => h t ((S'.mem_triangles t).2 (.inl (mem_whiteTriangles.1 ht)))⟩

variable [FiniteDimensional ℝ E]

/-- **Mutual transversality.** Let the cells of two reduced connected frames have one link, which
is a full subcomplex of the second cells. A homeomorphism of space which fixes the link moves the
vertices of the second cells as little as a condition requires and off the zeros of given affine
functions, so that the white surface of each frame is transverse to the cells of the other. The
moved cells have exactly the moved triangles, and the homeomorphism differs from the identity by
a map with as small a Lipschitz constant as wanted. -/
theorem exists_mutualTransverse [Nonempty C] [Nonempty C'] (S₁ : FrameCells F E)
    (S₂ : FrameCells F' E) (h3 : finrank ℝ E = 3)
    (hlink : S₂.linkSet = S₁.linkSet) (hred : F.IsReduced) (hred' : F'.IsReduced)
    (hconn : ∀ k l, Relation.EqvGen (fun a b => F.under a = b ∨ Frame.flip a = b) k l)
    (hconn' : ∀ k l, Relation.EqvGen (fun a b => F'.under a = b ∨ Frame.flip a = b) k l)
    (hfull : ∀ t ∈ S₂.triangles, ∀ a ⊆ t, (a : Set E) ⊆ S₂.linkSet →
      convexHull ℝ (a : Set E) ⊆ S₂.linkSet)
    (Φ : Finset (E →ᴬ[ℝ] ℝ)) (hΦ : ∀ l ∈ Φ, ∃ x, l x ≠ 0) {ε : ℝ≥0} (hε : 0 < ε)
    {A : (E → E) → Prop}
    (hA : ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ S₁.linkSet, q v = v) → A q) :
    ∃ (q : E → E) (G : E ≃ₜ E) (S₂' : FrameCells F' E),
      A q ∧ (∀ v ∈ S₁.linkSet, q v = v) ∧ Set.InjOn q (vertices S₂.triangles) ∧
      (∀ v ∈ vertices S₂.triangles, v ∉ S₁.linkSet → ∀ l ∈ Φ, l (q v) ≠ 0) ∧
      IsPiecewiseAffineOn G Set.univ ∧ IsPiecewiseAffineOn G.symm Set.univ ∧
      (∃ R : ℝ, ∀ x, R < ‖x‖ → G x = x) ∧ LipschitzWith ε (fun x => G x - x) ∧
      Set.EqOn G id S₁.linkSet ∧
      IsImage G S₂ S₂' ∧ S₂'.linkSet = S₁.linkSet ∧
      S₂'.triangles = S₂.triangles.image (Finset.image q) ∧
      (∀ k, S₂'.white k = (S₂.white k).image (Finset.image q)) ∧
      (∀ k, S₂'.black k = (S₂.black k).image (Finset.image q)) ∧
      S₂'.whiteTriangles = S₂.whiteTriangles.image (Finset.image q) ∧
      S₁.IsTransverse S₂'.whiteTriangles ∧ S₂'.IsTransverse S₁.whiteTriangles := by
  classical
  have hnear := eventually_exists_homeomorph_id S₂.isEmbedded.finite_complex hε
  obtain ⟨q, ⟨hq, G, hG, hG', hR, hLip, hval⟩, hfix, -, hav, hgen⟩ :=
    exists_crossingMotion S₂.isEmbedded.finite_complex S₁.isEmbedded.finite_complex (by omega) Φ hΦ
      ((hA.and hnear).mono fun _ h hQ => And.intro (h.1 hQ) h.2)
  have hvalue : ∀ s ∈ S₂.isEmbedded.complex.faces, ∀ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) →
      ∑ v ∈ s, w v = 1 → G (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • q v := fun s hs w hw hw1 => by
    simpa using hval s (S₂.isEmbedded.finite_complex.mem_toFinset.2 hs) w hw hw1
  have hface : ∀ {t a}, t ∈ S₂.triangles → a ⊆ t → a.Nonempty →
      a ∈ S₂.isEmbedded.complex.faces := fun ht hat hne => ⟨hne, _, ht, hat⟩
  have hvert : ∀ v ∈ vertices S₂.triangles, G v = q v := fun v hv => by
    obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
    simpa using hvalue {v} (hface ht (singleton_subset_iff.2 hvt) (singleton_nonempty v))
      (fun _ => 1) (by simp) (by simp)
  have hfixed : Set.EqOn G id S₁.linkSet := by
    rw [← hlink]
    intro x hx
    simp only [linkSet, Set.mem_iUnion] at hx
    obtain ⟨k, e, he, hxe⟩ := hx
    obtain ⟨t, ht⟩ := card_pos.1 ((S₂.card_black_link k e he).symm ▸ Nat.one_pos)
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxe
    rw [hvalue e (hface (S₂.black_subset _ (mem_filter.1 ht).1) (mem_filter.1 ht).2
      (nonempty_of_sum_ne_zero (hw1.trans_ne one_ne_zero))) w hw hw1]
    exact Finset.sum_congr rfl fun v hv => by
      rw [hfix v (hlink ▸ Set.mem_iUnion.2 ⟨k, Set.mem_biUnion he (subset_convexHull ℝ _ hv)⟩)]
  obtain ⟨S₂', himg, htri, hwhite, hblack, -⟩ :=
    exists_isImage_of_affine S₂ G fun t ht =>
      exists_affine_eqOn_of_weights (S₂.isEmbedded.affineIndependent t ht)
        (hvalue t (hface ht subset_rfl (card_pos.1 (by rw [S₂.isEmbedded.card_eq t ht]; norm_num))))
  have himage : ∀ T ⊆ S₂.triangles, T.image (Finset.image G) = T.image (Finset.image q) :=
    fun T hT => Finset.image_congr fun t ht =>
      Finset.image_congr fun v hv => hvert v (mem_vertices.2 ⟨t, hT ht, hv⟩)
  rw [himage _ subset_rfl] at htri
  replace hwhite := fun k => (hwhite k).trans (himage _ (S₂.white_subset k))
  replace hblack := fun k => (hblack k).trans (himage _ (S₂.black_subset k))
  have hlink' : S₂'.linkSet = S₁.linkSet := by
    rw [himg.linkSet_eq, hlink]
    exact hfixed.image_eq.trans (Set.image_id _)
  have hmeet : ∀ t ∈ S₂'.triangles, ∀ τ ∈ S₁.triangles, ∀ a ⊆ t, ∀ f ⊆ τ, ∀ x ∈ openFace a,
      x ∈ openFace f → x ∉ S₁.linkSet →
      5 ≤ a.card + f.card ∧ affineSpan ℝ (↑(a ∪ f) : Set E) = ⊤ := by
    intro t ht τ hτ a hat f hfτ x hxa hxf hxQ
    rw [htri] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.subset_image_iff.1 hat
    have hne : ∀ {s : Finset E}, x ∈ openFace s → s.Nonempty := fun {s} ⟨w, _, hw, _⟩ =>
      nonempty_of_sum_ne_zero (hw.trans_ne one_ne_zero)
    obtain ⟨hcard, hspan⟩ := hgen a₀ (hface ht₀ ha₀ (image_nonempty.1 (hne hxa)))
      (fun h => hlink ▸ hfull t₀ ht₀ a₀ ha₀ (hlink.symm ▸ h)) f ⟨hne hxf, τ, hτ, hfτ⟩
      x hxa hxf hxQ
    exact ⟨by omega, hspan⟩
  refine ⟨q, G, S₂', hq, hfix, fun u hu v hv h => G.injective ?_, fun v hv => ?_, hG, hG', hR, hLip,
    hfixed, himg, hlink', htri, hwhite, hblack, ?_,
    isTransverse_whiteTriangles hred' hconn' hlink' hmeet,
    isTransverse_whiteTriangles hred hconn hlink'.symm
      fun t ht τ hτ a hat f hfτ x hxa hxf hxQ => ?_⟩
  · rw [hvert u hu, hvert v hv, h]
  · obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
    exact hav v (hface ht (singleton_subset_iff.2 hvt) (singleton_nonempty v))
  · ext t
    simp only [mem_whiteTriangles, hwhite, Finset.mem_image]
    exact ⟨fun ⟨k, s, hs, h⟩ => ⟨s, ⟨k, hs⟩, h⟩, fun ⟨s, ⟨k, hs⟩, h⟩ => ⟨k, s, hs, h⟩⟩
  · rw [add_comm, union_comm]
    exact hmeet τ hτ t ht f hfτ a hat x hxf hxa (hlink' ▸ hxQ)

end Canon.Flyping.FrameCells
