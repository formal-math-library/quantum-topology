/-
Charts which move, outside the hole of a magnetic term.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Lemmas.SkeinCount.Magnetic.Topology

/-!
# Moving charts outside the hole

## Main result

* `SkeinsOnBranes.MagneticTerm.isMovingChart_lift`: moving charts of the flat brane which miss the
  hole are moving charts.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.MagneticTerm

variable {T : MagneticTerm} {s : ℝ} {γ : ℝ → ℝ} {S : Set ℝ} {U : ℝ → Set (Fin 3 → ℂ)}
  {Φ : ℝ → (Fin 3 → ℂ) → Fin 3 → ℂ}

/-- Moving charts of the flat brane which miss the hole are moving charts. -/
theorem isMovingChart_lift (h : IsMovingChart Flat.brane.toBraneFamily (fun _ : ℝ => s) γ S U Φ)
    (hU : ∀ t ∈ S, U t ⊆ T.space) :
    IsMovingChart T.brane.toBraneFamily (fun _ : ℝ => s) γ S (fun t => Subtype.val ⁻¹' U t)
      fun t x => Φ t x.1 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun t ht => isAdaptedChart (h1 t ht) (hU t ht),
    h2.preimage (continuous_id.prodMap continuous_subtype_val), ?_⟩
  refine (h3.comp (f := fun q : ℝ × TangentBundle 𝓘(ℝ, Fin 3 → ℂ) T.space =>
    (q.1, tangentMap 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) (Subtype.val : T.space → Fin 3 → ℂ) q.2))
    (continuous_fst.prodMk (isInducing_tangentMap_val.continuous.comp continuous_snd)).continuousOn
    fun q hq => hq).congr fun q hq => Prod.ext rfl ?_
  have h4 := (h1 q.1 hq.1).2.2.1.contMDiffAt ((h1 q.1 hq.1).1.mem_nhds hq.2)
  exact DFunLike.congr_fun (mfderiv_comp q.2.proj (h4.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) (U := T.space)).mdifferentiableAt (by simp))) q.2.2

end SkeinsOnBranes.MagneticTerm
