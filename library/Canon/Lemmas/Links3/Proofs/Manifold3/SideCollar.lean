/-
The two-sided collars of a surface off its boundary curve as bicollars.
-/
import Canon.Lemmas.Knot.AlexanderOne.Push
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Two-sided collars off a boundary curve

The proof that a knot with trivial Alexander polynomial bounds a flat disc pushes a surface `G` in
the 3-sphere into the 4-ball. It uses two-sided collars of `G \ C`, for the boundary curve `C`, that
miss `C`. They are the bicollars of the inclusion of `G \ C` in the complement of `C`.

## Main results

* `Published3.Links.SideCollar.isSideCollar_iff`
* `Published3.Links.SideCollar.isSideCollar_iff_complement`
-/

open Knot.AlexanderOne Metric Set Topology

namespace Published3.Links.SideCollar

variable {G C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {Φ : ↥(G \ C) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **A two-sided collar of `G \ C` is a bicollar of the inclusion in the sphere** that misses the
curve `C`. -/
theorem isSideCollar_iff :
    IsSideCollar G C Φ ↔
      (∃ B : ContinuousMap.Bicollar
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(G \ C), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), ⇑B.toFun = Φ) ∧
        ∀ z, Φ z ∉ C := by
  constructor
  · exact fun h => ⟨⟨⟨⟨Φ, h.isOpenEmbedding.continuous⟩, h.isOpenEmbedding, h.apply_zero⟩, rfl⟩,
      h.notMem⟩
  · rintro ⟨⟨B, rfl⟩, h⟩
    exact ⟨B.isOpenEmbedding, B.zero, h⟩

/-- For a closed curve `C` it is a bicollar of the inclusion in the complement of `C`. -/
theorem isSideCollar_iff_complement (hC : IsClosed C) :
    IsSideCollar G C Φ ↔
      ∃ B : ContinuousMap.Bicollar
        (⟨inclusion (sdiff_subset_compl G C), continuous_inclusion _⟩ : C(↥(G \ C), ↥Cᶜ)),
        ∀ z, (B.toFun z).1 = Φ z := by
  constructor
  · intro h
    have hΦ : IsOpenEmbedding (codRestrict Φ Cᶜ h.notMem) :=
      .of_comp _ hC.isOpen_compl.isOpenEmbedding_subtypeVal h.isOpenEmbedding
    exact ⟨⟨⟨_, hΦ.continuous⟩, hΦ, fun x => Subtype.ext (h.apply_zero x)⟩, fun _ => rfl⟩
  · rintro ⟨B, hB⟩
    obtain rfl : (fun z => (B.toFun z).1) = Φ := funext hB
    exact ⟨hC.isOpen_compl.isOpenEmbedding_subtypeVal.comp B.isOpenEmbedding,
      fun x => congrArg Subtype.val (B.zero x), fun z => (B.toFun z).2⟩

end Published3.Links.SideCollar
