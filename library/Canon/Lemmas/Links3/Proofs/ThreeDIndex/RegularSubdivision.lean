import Canon.Published3.PointConfiguration.RegularSubdivision
import Canon.ThreeDIndex.Invariance.Proofs.Regular.ConeFlips

/-!
# Regular subdivisions of finite sets of points

The proofs on the 3D index work with lower facets of a finite set of points with heights, and with
the index sets over the simplices among them.  The official notions are those of a configuration of
labelled points.  On a nonempty finite set, labelled by its points or by a map onto it, they agree.

## Main results

* `Published3.Links.RegularSubdivision.coe_contact`: the contact sets.
* `Published3.Links.RegularSubdivision.isFacet_iff`: the lower facets.
* `Published3.Links.RegularSubdivision.isSimplicial_iff`: the heights that give triangulations.
* `Published3.Links.RegularSubdivision.mem_coneSimplices_iff`: the simplices of a cone.
-/

open SpineCalculus.Regular

namespace Published3.Links.RegularSubdivision

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {h : E → ℝ}

/-- **The contact set** of an affine function is that of the configuration of the points. -/
theorem coe_contact (A : Finset E) (f : E →ᵃ[ℝ] ℝ) :
    (contact A h f : Set E) =
      (↑) '' PointConfiguration.contactSet (fun a : A => (a : E)) (fun a => h a) f := by
  ext x
  simp [PointConfiguration.contactSet, and_comm]

open Classical in
/-- The lower facets of the image of a finite set of labels are those of the labelled points. -/
theorem isFacet_image_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (p : ι → E) (F : Finset E) :
    IsFacet (s.image p) h F ↔ F ⊆ s.image p ∧
      PointConfiguration.IsFacet (fun i : s => p i) (fun i => h (p i)) {i | p i ∈ F} := by
  have himage (hF : F ⊆ s.image p) : (fun i : s => p i) '' {i : s | p i ∈ F} = (F : Set E) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hF hx)
      exact ⟨⟨i, hi⟩, hx, rfl⟩
  have hrange : Set.range (fun i : s => p i) = (s.image p : Set E) := by
    ext x
    simp
  constructor
  · intro hF
    have hsub := hF.subset
    refine ⟨hsub, ⟨?_, ?_⟩, by rw [himage hsub, hrange, hF.span]⟩
    · obtain ⟨x, hx⟩ : (F : Set E).Nonempty := by
        rw [← affineSpan_nonempty ℝ, hF.span, affineSpan_nonempty]
        exact Finset.coe_nonempty.2 (hs.image p)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hsub hx)
      exact ⟨⟨i, hi⟩, hx⟩
    · obtain ⟨f, hle, rfl, -⟩ := hF
      exact ⟨f, fun i => hle _ (Finset.mem_image_of_mem p i.2), Set.ext fun i =>
        mem_contact.trans (and_iff_right (Finset.mem_image_of_mem p i.2))⟩
  · rintro ⟨hsub, ⟨-, f, hle, hC⟩, hspan⟩
    rw [himage hsub, hrange] at hspan
    refine ⟨f, fun x hx => ?_, Finset.ext fun x => ?_, hspan⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact hle ⟨i, hi⟩
    · refine ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hsub hx)
        exact mem_contact.2 ⟨hsub hx, (Set.ext_iff.1 hC ⟨i, hi⟩).1 hx⟩
      · obtain ⟨hx, hfx⟩ := mem_contact.1 hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact (Set.ext_iff.1 hC ⟨i, hi⟩).2 hfx

/-- **The lower facets** of a nonempty finite set are those of the configuration of its points. -/
theorem isFacet_iff {A : Finset E} (hA : A.Nonempty) (F : Finset E) :
    IsFacet A h F ↔ F ⊆ A ∧
      PointConfiguration.IsFacet (fun a : A => (a : E)) (fun a => h a) {a | (a : E) ∈ F} := by
  classical
  simpa using isFacet_image_iff (h := h) hA id F

/-- **The heights that give triangulations** of a finite set are those of the configuration of its
points. -/
theorem isSimplicial_iff (A : Finset E) :
    IsSimplicial A h ↔
      PointConfiguration.IsSimplicial (fun a : A => (a : E)) (fun a => h a) := by
  constructor
  · rintro H C ⟨-, f, hle, rfl⟩
    obtain ⟨f', -, hF, hsub, -⟩ := exists_facet_superset f fun x hx => hle ⟨x, hx⟩
    let e : PointConfiguration.contactSet (fun a : A => (a : E)) (fun a => h a) f →
        contact A h f' := fun j => ⟨j.1, hsub (mem_contact.2 ⟨j.1.2, j.2⟩)⟩
    exact (H _ hF).comp_embedding ⟨e, fun i j hij =>
      Subtype.ext (Subtype.ext (show (e i : E) = e j by rw [hij]))⟩
  · rintro H F ⟨f, hle, rfl, -⟩
    rcases (contact A h f).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he]
      exact affineIndependent_of_subsingleton ℝ _
    · let e (j : contact A h f) :
          PointConfiguration.contactSet (fun a : A => (a : E)) (fun a => h a) f :=
        ⟨⟨j, (mem_contact.1 j.2).1⟩, (mem_contact.1 j.2).2⟩
      exact (H _ ⟨⟨_, (e ⟨x, hx⟩).2⟩, f, fun a => hle a a.2, rfl⟩).comp_embedding
        ⟨e, fun i j hij => Subtype.ext (congrArg (fun y => (y.1 : E)) hij)⟩

open Classical in
/-- **The simplices of a cone** over labelled points are the lower facets of the labelled
configuration that are simplices. -/
theorem mem_coneSimplices_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (p : ι → E)
    (G : Finset ι) :
    G ∈ IsConeOver.coneSimplices s p h ↔ G ⊆ s ∧
      PointConfiguration.IsFacet (fun i : s => p i) (fun i => h (p i)) {i | (i : ι) ∈ G} ∧
        AffineIndependent ℝ ((↑) : G.image p → E) := by
  rw [IsConeOver.coneSimplices, Finset.mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨hF, hi⟩ := mem_simplices.1 hF
    obtain ⟨hsub, hfacet⟩ := (isFacet_image_iff hs p F).1 hF
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · convert hfacet using 2
      ext i
      simp [IsConeOver.indices]
    · rwa [IsConeOver.image_indices hsub]
  · rintro ⟨hG, hfacet, hi⟩
    have hmem (i : s) : p i ∈ G.image p ↔ (i : ι) ∈ G := by
      refine ⟨fun hp => ?_, Finset.mem_image_of_mem p⟩
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hp
      obtain ⟨⟨-, f, -, hC⟩, -⟩ := hfacet
      have h₁ : f (p j) = h (p j) := (Set.ext_iff.1 hC ⟨j, hG hj⟩).1 hj
      rw [e] at h₁
      exact (Set.ext_iff.1 hC i).2 h₁
    refine ⟨G.image p, mem_simplices.2 ⟨(isFacet_image_iff hs p _).2
      ⟨Finset.image_subset_image hG, ?_⟩, hi⟩, ?_⟩
    · simpa only [hmem] using hfacet
    · ext i
      simp only [IsConeOver.indices, Finset.mem_filter]
      exact ⟨fun hi => (hmem ⟨i, hi.1⟩).1 hi.2, fun hi => ⟨hG hi, Finset.mem_image_of_mem p hi⟩⟩

open Classical in
/-- The simplices of a cone over labelled points are the cells of the official regular subdivision
that have the affine span of all the points and are simplices. -/
theorem mem_coneSimplices_iff_mem_regularSubdivision {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (p : ι → E) (G : Finset ι) :
    G ∈ IsConeOver.coneSimplices s p h ↔ G ⊆ s ∧
      ({i : s | (i : ι) ∈ G} ∈
          PointConfiguration.regularSubdivision (fun i : s => p i) (fun i => h (p i)) ∧
        affineSpan ℝ ((fun i : s => p i) '' {i | (i : ι) ∈ G}) =
          affineSpan ℝ (Set.range fun i : s => p i)) ∧
        AffineIndependent ℝ ((↑) : G.image p → E) :=
  mem_coneSimplices_iff hs p G

end Published3.Links.RegularSubdivision
