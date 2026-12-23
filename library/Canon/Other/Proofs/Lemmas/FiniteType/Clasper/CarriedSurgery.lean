import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RealisesTransport
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeredKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TamingUnique
import Canon.Other.Proofs.Lemmas.Knot.SameImage

/-!
# Surgery carried by an ambient isotopy

A knot is changed by surgery on a clasper carried by the end of an ambient isotopy as the knot
pulled back is changed by surgery on the clasper, whatever parameter the latter knot has, up to
isotopy near the carried clasper.

## Main results

* `Canon.GraphClasper.IsTamingMap.exists_carried`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.GraphClasper

open UnknotTube (V)
open Clasper (hairpin)

variable {G : GraphClasper (standardOrientation 3)} (ψ : AmbientIsotopy)

/-- The carried clasper is a tree when the clasper is. -/
theorem isTree_transport_end (h : G.IsTree) :
    (G.transport ψ.isOpenPush_end (subset_univ _)).IsTree := h

/-- The carried clasper is strict when the clasper is. -/
theorem isStrict_transport_end (h : G.IsStrict) :
    (G.transport ψ.isOpenPush_end (subset_univ _)).IsStrict := h

/-- A taming map carried by the end of the isotopy gives, on every knot, up to isotopy near the
carried clasper, the carried knot that any taming map of the clasper gives on a knot with the
image and a direction of the pulled back knot. -/
theorem IsTamingMap.exists_carried {χ : V → V} (hχ : G.IsTamingMap χ) :
    ∃ φ, (G.transport ψ.isOpenPush_end (subset_univ _)).IsTamingMap φ ∧
      ∀ (K K₀ : Knot) (χ₂ : V → V), G.IsTamingMap χ₂ →
        G.IsFor (ψ.endDiffeomorph.symm '' range K.curve) →
        range K₀.curve = ψ.endDiffeomorph.symm '' range K.curve →
        ∀ s t, K₀.curve s = ψ.endDiffeomorph.symm (K.curve t) →
          SameRay ℝ (deriv K₀.curve s) (deriv (ψ.endDiffeomorph.symm ∘ K.curve) t) →
          (G.transport ψ.isOpenPush_end (subset_univ _)).IsFor (range K.curve) ∧
            ∃ L L₀ : Knot, L.curve = φ ∘ K.curve ∧ L₀.curve = χ₂ ∘ K₀.curve ∧
              ∀ A, G.region ⊆ A → L.IsotopicNear (ψ.toFun 1 '' A) (L₀.move ψ) := by
  refine ⟨_, hχ.transport_end ψ, fun K K₀ χ₂ hχ₂ hfor hrange s t hst hray => ?_⟩
  set Φ := ψ.endDiffeomorph
  set K' := K.move ψ.symm
  have hK' : K'.curve = Φ.symm ∘ K.curve := funext fun _ => rfl
  have hfor' : G.IsFor (range K'.curve) := by rwa [hK', range_comp]
  have hfor₀ : G.IsFor (range K₀.curve) := hrange ▸ hfor
  obtain ⟨g, hg⟩ := Knot.exists_reparam_eq_of_range_eq (K := K₀) (K' := K')
    (by rw [hrange, hK', range_comp]) (by rw [hst, hK']; rfl) (hK'.symm ▸ hray)
  obtain ⟨L', hL'⟩ := G.exists_knot_curve_eq_comp hχ K' hfor'
  obtain ⟨L₁, hL₁⟩ := G.exists_knot_curve_eq_comp hχ K₀ hfor₀
  obtain ⟨L₀, hL₀⟩ := G.exists_knot_curve_eq_comp hχ₂ K₀ hfor₀
  refine ⟨?_, L'.move ψ, L₀, ?_, hL₀, fun A hA => ?_⟩
  · have himg : Φ '' (Φ.symm '' range K.curve) = range K.curve := by
      simp [image_image]
    exact himg ▸ (G.isFor_transport _ _ (subset_univ _)).1 hfor
  · funext u
    show Φ (L'.curve u) = _
    simp [hL', hK', Φ]
  · refine ((Knot.IsotopicNear.of_reparam g fun u => ?_).symm.trans
      (hχ.isotopicNear hχ₂ (fun i => disjoint_left.2 fun p hp =>
        notMem_halfEdgeImage_hairpin hfor₀ i hp) hA hL₁ hL₀)).move ψ
      (fun _ => rfl) (fun _ => rfl) subset_rfl
    rw [hL₁, hL', comp_apply, comp_apply]
    exact congrArg χ (hg u)

end Canon.GraphClasper
