import Canon.Lemmas.StatementNotions.PLFields.Hypersurfaces.Basic
import Canon.Lemmas.StatementNotions.PLFields.GluedBoundary

/-!
# Gluing proper hypersurfaces

A proper hypersurface in a curve or a surface that restricts to the same points of both copies of a
seam is glued to a proper hypersurface, and every proper hypersurface that is glued so restricts to
the seam.

## Main results

* `PLBlob.Gluing.isHypersurface_image_proj`: gluing hypersurfaces.
* `PLBlob.Gluing.isHypersurface_preimage_seam`: their restriction to the seam.
-/

open Set Function Filter Topology PLTopology

namespace PLBlob.Gluing

variable {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W)

/-- Hypersurfaces are glued. -/
theorem isHypersurface_image_proj (hk : k < 2) {K : Set X} {Y : Set g.seam}
    (hK : IsHypersurface X K) (hY : IsHypersurface g.seam Y) (h : Y = X.incl ∘ g.fst ⁻¹' K)
    (h' : Y = X.incl ∘ g.snd ⁻¹' K) : IsHypersurface W (g.proj '' K) := by
  have hq (q) : X.incl (g.fst q) ∈ K ↔ X.incl (g.snd q) ∈ K := Set.ext_iff.1 (h.symm.trans h') q
  have key (s) (hs : X.incl (g.fst s) ∈ K) : ∃ j, j + 1 = k + 1 ∧
      IsLocallyCube j (Subtype.val '' (g.proj '' K)) (g.proj (X.incl (g.fst s))).1 ∧
        ((g.proj (X.incl (g.fst s))).1 ∈ rimSet j (Subtype.val '' (g.proj '' K)) ↔
          g.proj (X.incl (g.fst s)) ∈ W.rim) := by
    obtain ⟨j, rfl, -, hr⟩ := hY.2 s (h ▸ hs)
    obtain rfl : j = 0 := by omega
    have hr : s ∉ g.seam.rim := fun h => hr.2 h
    have hc (x) (hx : x ∈ K) : IsLocallyCube 1 (Subtype.val '' K) x.1 ∧
        (x.1 ∈ boundarySet 1 (Subtype.val '' K) ↔ x ∈ X.rim) := by
      obtain ⟨j, hj, h⟩ := hK.2 x hx
      obtain rfl : j = 1 := by omega
      exact h
    have hu := g.isLocallyCube_image_proj hK.1 hq hs (hc _ hs).1 (hc _ ((hq s).1 hs)).1
      (g.eventually_mem_boundarySet_iff_range hr fun x hx => (hc x hx).2)
      (g.symm.eventually_mem_boundarySet_iff_range hr fun x hx => (hc x hx).2)
    exact ⟨1, rfl, hu.1, iff_of_false hu.2 (g.proj_fst_notMem_rim hr)⟩
  refine ⟨g.isPL_proj.continuous.isClosedMap _ hK.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hfib : ∀ y, g.proj x = g.proj y → x = y
  · obtain ⟨j, hj, hc, hr⟩ := hK.2 x hx
    have hg := (g.sameGerm_image_proj hx hfib).symm
    refine ⟨j, hj, isLocallyCube_of_sameGerm hg hc, ?_⟩
    rw [mem_rimSet_iff_rimSet_of_sameGerm hg, hr]
    exact (g.mem_range_incl_iff hfib).symm
  · push Not at hfib
    obtain ⟨y, hy, hyx⟩ := hfib
    rcases (g.proj_eq_iff _ _).1 hy with h | ⟨q, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact (hyx h).elim
    · exact key q hx
    · rw [← g.proj_fst]
      exact key q ((hq q).2 hx)

/-- The hypersurfaces from which others are glued restrict to the seam. -/
theorem isHypersurface_preimage_seam (hk : k < 2) {L : Set W} (hL : IsHypersurface W L)
    (hK : IsHypersurface X (g.proj ⁻¹' L)) :
    IsHypersurface g.seam (X.incl ∘ g.fst ⁻¹' (g.proj ⁻¹' L)) := by
  refine ⟨hK.1.preimage (X.isPL_incl.comp g.isPL_fst).continuous, fun s hs => ?_⟩
  obtain rfl : k = 1 := by
    obtain ⟨j, hj, -, hr⟩ := hK.2 _ hs
    obtain rfl : j = k := by omega
    cases j with
    | zero => exact (hr.2 (mem_range_self _)).elim
    | succ j => omega
  have hc (x) (hx : x ∈ g.proj ⁻¹' L) : IsLocallyCube 1 (Subtype.val '' (g.proj ⁻¹' L)) x.1 ∧
      (x.1 ∈ boundarySet 1 (Subtype.val '' (g.proj ⁻¹' L)) ↔ x ∈ X.rim) := by
    obtain ⟨j, hj, h⟩ := hK.2 x hx
    obtain rfl : j = 1 := by omega
    exact h
  have key (g' : Gluing X W) (s : g'.seam) (h : X.incl (g'.fst s) ∈ g.proj ⁻¹' L) :
      ∀ᶠ x in 𝓝 (X.incl (g'.fst s)), x ∈ g.proj ⁻¹' L →
        (x.1 ∈ boundarySet 1 (Subtype.val '' (g.proj ⁻¹' L)) ↔ x ∈ range (X.incl ∘ g'.fst)) := by
    have hm := (hc _ h).2.2 (mem_range_self _)
    obtain ⟨B, hB, hBx, ⟨e⟩⟩ := isLocallyCube_boundarySet (hc _ h).1 hm
    have h1 := continuous_subtype_val.continuousAt.eventually (eventually_nhdsWithin_iff.1 hBx)
    filter_upwards [h1] with x hx hxL
    constructor
    · intro hxb
      have : (⟨_, hx hxb⟩ : B) = ⟨_, mem_of_mem_nhdsWithin hm hBx⟩ :=
        e.injective (Subsingleton.elim _ _)
      exact ⟨s, Subtype.ext (Subtype.mk_eq_mk.1 this).symm⟩
    · rintro ⟨q, rfl⟩
      exact (hc _ hxL).2.2 (mem_range_self _)
  have hs' : X.incl (g.snd s) ∈ g.proj ⁻¹' L := by
    rw [mem_preimage, ← g.proj_fst]
    exact hs
  have hu := g.isLocallyCube_image_proj hK.1 (fun q => by rw [mem_preimage, g.proj_fst]; rfl) hs
    (hc _ hs).1 (hc _ hs').1 (key g s hs) (key g.symm s hs')
  rw [image_preimage_eq L g.proj_surjective] at hu
  have hr : s ∉ g.seam.rim := fun hr => by
    obtain ⟨j, hj, -, h⟩ := hL.2 _ hs
    obtain rfl : j = 1 := by omega
    exact hu.2 (h.2 (g.proj_mem_rim_of_mem_closure (g.fst_mem_closure hr)))
  refine ⟨0, rfl, isLocallyCube_of_sameGerm ((sameGerm_image (X.isPL_incl.comp g.isPL_fst)
    (X.incl_injective.comp g.fst_injective) hs).trans (sameGerm_of_eventuallyEq
      (Q := Subtype.val ⁻¹' boundarySet 1 (Subtype.val '' (g.proj ⁻¹' L))) ⟨s, hs, rfl⟩ ?_)) ?_,
    iff_of_false id hr⟩
  · filter_upwards [key g s hs] with x hx
    constructor
    · intro hxb
      have hxL := Subtype.val_injective.mem_set_image.1 (boundarySet_subset _ hxb)
      obtain ⟨q, rfl⟩ := (hx hxL).1 hxb
      exact ⟨q, hxL, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hx hq).2 ⟨q, rfl⟩
  · rw [image_preimage_eq_of_subset ((boundarySet_subset _).trans (image_subset_range _ _))]
    exact isLocallyCube_boundarySet (hc _ hs).1 ((hc _ hs).2.2 (mem_range_self _))

end PLBlob.Gluing
