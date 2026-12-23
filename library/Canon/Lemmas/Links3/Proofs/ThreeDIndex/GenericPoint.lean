import Canon.Published3.PointConfiguration.GenericPoint
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Cover

/-!
# Generic points of finite sets of points

The proofs on the 3D index ask of a generic point that none of its coordinates vanishes, for all
bases contained in a finite set.  The official notion asks that the point lies in none of the
smaller subspaces spanned by points of the configuration.  The proofs use the coordinates of points
of the affine span only, and for these points the two notions agree.

## Main result

* `Published3.Links.RegularSubdivision.isGenericPoint_iff`: the two notions agree on the affine
  span.
-/

open SpineCalculus.Regular

namespace Published3.Links.RegularSubdivision

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **A point of the affine span** of a finite set is generic for the set exactly when it is generic
for the configuration of its points. -/
theorem isGenericPoint_iff {A : Finset E} {x : E} (hx : x ∈ affineSpan ℝ (A : Set E)) :
    IsGenericPoint A x ↔ PointConfiguration.IsGenericPoint (fun a : A => (a : E)) x := by
  have himage {s : Finset E} (hs : s ⊆ A) :
      (fun a : A => (a : E)) '' {a | (a : E) ∈ s} = (s : Set E) := by
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · exact fun hq => ⟨⟨q, hs hq⟩, hq, rfl⟩
  have hrange : Set.range (fun a : A => (a : E)) = (A : Set E) := Subtype.range_coe
  constructor
  · intro h C hC hxC
    classical
    have hCA : (fun a : A => (a : E)) '' C = ((A.filter fun q => q ∈ Subtype.val '' C :
        Finset E) : Set E) := by
      ext q
      simp
    rw [hCA] at hC hxC
    obtain ⟨B, -, hB⟩ := exists_isBasisIn_superset (A := A.filter fun q => q ∈ Subtype.val '' C)
      (Finset.empty_subset _) (affineIndependent_of_subsingleton ℝ _)
    obtain ⟨G, hBG, hG⟩ := exists_isBasisIn_superset (hB.subset.trans (Finset.filter_subset _ _))
      hB.indep
    obtain ⟨z, hzG, hzB⟩ : ∃ z ∈ G, z ∉ B := by
      by_contra! H
      rw [← hB.span, Finset.Subset.antisymm hBG H, hG.span, hrange] at hC
      exact hC rfl
    refine h G hG z hzG (eqOn_affineSpan (g := 0) (fun q hq => ?_) (hB.span.ge hxC))
    rw [coord_apply hG.indep (hBG hq), if_neg (ne_of_mem_of_not_mem hq hzB)]
    rfl
  · intro h G hG z hz h0
    classical
    refine h {a | (a : E) ∈ G.erase z} ?_ ?_ <;>
      rw [himage ((Finset.erase_subset z G).trans hG.subset)]
    · rw [hrange]
      intro hspan
      have hzspan : z ∈ affineSpan ℝ ((G.erase z : Finset E) : Set E) :=
        hspan ▸ subset_affineSpan ℝ _ (hG.subset hz)
      have h1 := eqOn_affineSpan (f := coord G z) (g := 0) (fun q hq => by
        rw [coord_apply hG.indep (Finset.mem_of_mem_erase hq),
          if_neg (Finset.ne_of_mem_erase hq)]
        rfl) hzspan
      rw [coord_apply hG.indep hz, if_pos rfl] at h1
      exact one_ne_zero h1
    · by_contra hne
      obtain ⟨g, hg0, hg1⟩ := exists_affine_eq_one hne
      have h1 : g x = g z * coord G z x :=
        eqOn_affineSpan (f := g) (g := g z • coord G z) (fun q hq => by
          change g q = g z * coord G z q
          rw [coord_apply hG.indep hq]
          split_ifs with hqz
          · rw [hqz, mul_one]
          · rw [mul_zero, hg0 q (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hqz, hq⟩))])
          (hG.span.ge hx)
      rw [hg1, h0, mul_zero] at h1
      exact one_ne_zero h1

end Published3.Links.RegularSubdivision
