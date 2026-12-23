/-
The signature of a closed four-manifold as that of its whole as an open part.
-/
import Canon.Manifold.Signature
import Canon.Lemmas.BordismPresentation.Signature.SignatureIn
import Canon.Lemmas.Duality.Oriented.RelativeInertia
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.SignaturePointValue

/-!
# The signature of the whole

## Main results

* `Manifold.IsSignature.eq_signatureIn_univ`: the signature of a closed manifold is that of the
  whole of it as a part.
-/

open Set Function AlgebraicTopology
open BordismPresentation.SignatureLayer
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {V : Type} [TopologicalSpace V] [T2Space V] [CompactSpace V] [ChartedSpace H V]
  [IsManifold J ∞ V] [BoundarylessManifold J V]

omit [FiniteDimensional ℝ E] in
/-- The signature of a closed four-manifold is that of the whole manifold as a part of itself. -/
theorem IsSignature.eq_signatureIn_univ {oV : Orientation J V} {s : ℤ}
    (hs : IsSignature 1 oV s)
    (hO : IsOrientation fun (z : singularChain V 4) x => IsLocalCycleAt oV z x) :
    signatureIn hO (k := 1 + 1) rfl univ = s := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  let S : Set V := J.boundary V
  have hS : S = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  let Hm : C(unitInterval × (∅ : Set V), (∅ : Set V)) := ContinuousMap.snd
  obtain ⟨NW, hNW⟩ := exists_isHomologyFinite_of_compactSpace J V
  have : IsEmpty S := Set.isEmpty_coe_sort.2 hS
  obtain ⟨G, hfg, hG, hgen⟩ := exists_fg_relativeCycles (S := S) (m := 1) hNW
    (isHomologyFinite_of_isEmpty (X := S))
  obtain ⟨hp, hn⟩ := Oriented.sigPos_eq_sigPos_restrict_classesIn hO (by norm_num) rfl hfg hG
    hgen (hS ▸ isClosed_empty) isOpen_empty hS.le Hm (fun x => rfl) (fun x => x.2.elim)
    (fun x _ => rfl) (.id V) injective_id (by simp [hS]) hz.2.1 (fun v _ => by
      show IsLocalCycleAt oV (singularChainPush 4 (.id V) z) v
      rw [singularChainPush, Finsupp.lmapDomain_apply,
        show singularSimplexMap 4 (ContinuousMap.id V) = id from
          funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
      exact hz.2.2 v BoundarylessManifold.isInteriorPoint) Q hQ
  have hid : (ContinuousMap.id V) '' Sᶜ = univ := by simp [hS]
  rw [hid] at hp hn
  rw [hp, hn]
  rfl

end Manifold
