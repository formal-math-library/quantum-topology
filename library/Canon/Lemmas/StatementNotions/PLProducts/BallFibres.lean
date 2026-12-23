/-
The fibres of pinched products.
-/
import Canon.Lemmas.StatementNotions.PLProducts.Intervals
import Canon.Lemmas.StatementNotions.PLProducts.SimplexFibres

/-!
# The fibres of pinched products are balls

## Main results

* `PLBlob.IsProduct.exists_isBall_fibre`: the fibres are balls, of full dimension over interior
  points.
-/

open Set Function

namespace PLBlob

open PLProducts

variable {k l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y}

/-- **The fibres of a pinched product are balls**: every fibre is the image of a ball under an
injective piecewise-linear map.  Its dimension is at most `l - k`, and `l - k` over interior points
of `Y`. -/
theorem IsProduct.exists_isBall_fibre (h : IsProduct π) (y : Y) :
    ∃ (d : ℕ) (F : Manifold d) (f : F → E), F.IsBall ∧ IsPL f ∧ Injective f ∧
      range f = π ⁻¹' {y} ∧ d ≤ l - k ∧ (y ∉ Y.rim → d = l - k) := by
  obtain ⟨s, b, hs, i, j, hi, hj, rfl, B, hB, hBc, hinj, hiB, hbij⟩ := h.2 y
  have hb := hbij b (mem_of_mem_nhds hB)
  obtain ⟨d, F, f, hF, hf, hfi, hr, hle, hlt⟩ := exists_ball_fibre hs b
  have hmaps : MapsTo f univ (stdSimplex.map s ⁻¹' {b}) := fun x _ => hr.subset (mem_range_self x)
  refine ⟨d, F, j ∘ f, hF, hj.comp hf,
    injOn_univ.1 (hb.injOn.comp hfi.injOn hmaps), ?_, hle, fun hy => ?_⟩
  · rw [range_comp, hr, hb.image_eq]
  · by_contra hd
    obtain ⟨a, -, ha⟩ := hlt.1 (hle.lt_of_ne hd)
    exact hy ((mem_rim_iff_of_injOn (L := simplex k) hi hB hBc hinj hiB).2
      (mem_rim_simplex_iff.2 ⟨a, ha⟩))

end PLBlob
