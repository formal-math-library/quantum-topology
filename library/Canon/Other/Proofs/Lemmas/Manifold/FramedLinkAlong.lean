import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples

/-!
# What a framed link covers along a map

A framed link whose bands a map takes to those of a second link covers along it what the second
covers.

## Main results

* `Canon.FramedLink.strandsAlong_toRibbonGraph_of_band`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

omit [FiniteDimensional ℝ E] in
/-- A link covers along a map what a link with the image bands covers. -/
theorem strandsAlong_toRibbonGraph_of_band {f : M → N} (hf : ContMDiff I I ∞ f) (hi : Injective f)
    (hd : ∀ x, Injective (mfderiv I I f x)) (K : FramedLink I M) (K' : FramedLink I N)
    (e : Fin K.numComponents ≃ Fin K'.numComponents)
    (hb : ∀ i t, K'.band (e i) t = tangentMap I I f (K.band i t)) (c : κ) :
    (K.toRibbonGraph (Coupon := Coupon) fun _ => c).1.strandsAlong I f univ =
      (K'.toRibbonGraph (Coupon := Coupon) fun _ => c).1.strandsAlong I id univ := by
  set A := (K.toRibbonGraph (Coupon := Coupon) fun _ => c).1
  set N' := (K'.toRibbonGraph (Coupon := Coupon) fun _ => c).1
  refine (A.strandsAlong_map (g := id) hf hi hd fun _ => mdifferentiableAt_id).symm.trans ?_
  set L := A.map hf hi hd
  have key : ∀ (i : Fin K.numComponents) (t : ℝ), ((L.strandColour (Sum.inl i),
      ⟨id (L.curve (Sum.inl i) t), differential I I id
        (L.curve (Sum.inl i) t) (L.band (Sum.inl i) t).2⟩,
      (fun a : ℝ ↦ a • differential I I id
        (L.curve (Sum.inl i) t) (L.velocity (Sum.inl i) t)) '' Ioi 0) :
        κ × TangentBundle I N × Set _) =
      (N'.strandColour (Sum.inl (e i)),
        ⟨id (N'.curve (Sum.inl (e i)) t), differential I I id
          (N'.curve (Sum.inl (e i)) t) (N'.band (Sum.inl (e i)) t).2⟩,
        (fun a : ℝ ↦ a • differential I I id
          (N'.curve (Sum.inl (e i)) t) (N'.velocity (Sum.inl (e i)) t)) '' Ioi 0) := fun i t => by
    have hband : L.band (Sum.inl i) = N'.band (Sum.inl (e i)) := funext fun u => (hb i u).symm
    have hc : L.curve (Sum.inl i) = N'.curve (Sum.inl (e i)) :=
      funext fun u => congrArg Bundle.TotalSpace.proj (congrFun hband u)
    have hv : L.velocity (Sum.inl i) t = N'.velocity (Sum.inl (e i)) t := by
      show mfderivWithin 𝓘(ℝ) I (L.curve (Sum.inl i)) univ t (1 : ℝ) =
        mfderivWithin 𝓘(ℝ) I (N'.curve (Sum.inl (e i))) univ t (1 : ℝ)
      rw [hc]
    rw [congrFun hc t, congrFun hband t, hv]
    rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i | i, t, ht, -, rfl⟩
    · exact ⟨.inl (e i), t, mem_univ _, mem_univ _, key i t⟩
    · exact Fin.elim0 i
  · rintro _ ⟨i | i, t, ht, -, rfl⟩
    · obtain ⟨i, rfl⟩ := e.surjective i
      exact ⟨.inl i, t, mem_univ _, mem_univ _, (key i t).symm⟩
    · exact Fin.elim0 i

end Canon.FramedLink

end
