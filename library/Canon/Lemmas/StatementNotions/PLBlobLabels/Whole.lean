/-
Labelled diagrams with the whole ball as outermost blob.
-/
import Canon.Lemmas.StatementNotions.PLBlobLabels.Forget
import Canon.Lemmas.StatementNotions.PLBlobs.Whole

/-!
# Labelled diagrams with the whole ball as outermost blob

A ball, as a blob in itself, can be added to every configuration of blobs, and this does not change
the labelled diagrams, unless the configuration is empty.

## Main results

* `PLBlob.LocalRelations.IsForget.bijective_of_whole`
-/

open Function

universe w

namespace PLBlob.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)} {P Q : Finset (Blob X)} {b : Blob X}
  {f : U.Labels C Q →ₗ[K] U.Labels C P}

/-- **Adding the whole ball** as an outermost blob does not change the labelled diagrams. -/
theorem IsForget.bijective_of_whole (hf : IsForget b f) {e : b.ball.Homeo X} (he : ⇑e = b.map)
    (hP : P.Nonempty) : Bijective f := by
  have hQ := hf.2.1
  have hb' : ¬Minimal (· ∈ Q) b := fun h => by
    obtain ⟨c, hc⟩ := hP
    exact hf.1 (h.eq_of_le ((hQ c).2 (.inr hc)) (Blob.le_whole he c) ▸ hc)
  have hmin (t) : Minimal (· ∈ Q) t ↔ Minimal (· ∈ P) t :=
    ⟨fun h => minimal_of_ne hQ h fun h' => hb' (h' ▸ h),
      fun h => minimal_of_not_lt hQ h (Blob.le_whole he t).not_gt⟩
  have hdiag {x : S.Field X} {v} (h : U.IsDiagram C P x v) : U.IsDiagram C Q x v :=
    ⟨⟨h.1.1.of_whole he fun c => (hQ c).1, h.1.2⟩, fun t ht => h.2 t ((hmin t).1 ht)⟩
  have hm : U.IsMultilinear C P (U.diagram C Q) := fun x v h =>
    ⟨fun v' h' => diagram_congr fun t ht => h' t ((hmin t).1 ht), fun t ht =>
      ⟨fun e => diagram_replace (hdiag h) ((hmin t).2 ht) e,
        exists_linearMap (hdiag h) ((hmin t).2 ht)⟩⟩
  obtain ⟨g, hg⟩ := hm.exists_lift
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun z => ?_, fun z => ?_⟩
  · refine LinearMap.congr_fun (f := g ∘ₗ f) (g := .id) (labels_hom_ext fun x v h => ?_) z
    rw [LinearMap.comp_apply, hf.eq h hQ hb', hg x v (isDiagram_of_not_minimal hQ h hb')]
    rfl
  · refine LinearMap.congr_fun (f := f ∘ₗ g) (g := .id) (labels_hom_ext fun x v h => ?_) z
    rw [LinearMap.comp_apply, hg x v h, hf.eq (hdiag h) hQ hb']
    rfl

end PLBlob.LocalRelations
