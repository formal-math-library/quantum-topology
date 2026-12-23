import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedHalves

/-!
# Meridians along an immersed piece of a graph

A smooth injective map with bijective differentials may send boundary points to interior ones, as
the inclusion of one side of a cut does. If it sends interior points to interior points, preserves
orientations and a graph covers along it part of another, meridians of the first graph go to
meridians of strands of the second with the same colours.

## Main results

* `Canon.IsMeridianLoop.exists_strand_along`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : EmbeddedRibbonGraph κ Coupon I A} {T : EmbeddedRibbonGraph κ Coupon I M}
  {o : ManifoldOrientation I A} {o' : ManifoldOrientation I M}

/-- A meridian of a strand is taken to one of a strand of the same colour of a graph covering what
the first graph covers along the map. -/
theorem IsMeridianLoop.exists_strand_along {j : A → M} (hj : ContMDiff I I ∞ j) (hi : Injective j)
    (hb : ∀ a, Bijective (differential I I j a)) (ho : IsOrientationPreserving o o' j)
    (hint : ∀ a, I.IsInteriorPoint a → I.IsInteriorPoint (j a))
    (hG : G.strandsAlong I j univ ⊆ T.strandsAlong I id univ) {K : Set A} {K' : Set M}
    (hK : ∀ a, j a ∈ K' ↔ a ∈ K) {k : C(↥Kᶜ, ↥K'ᶜ)} (hk : ∀ a, (k a : M) = j a)
    {e : G.Strand} {γ : C(Circle, ↥Kᶜ)}
    (hγ : IsMeridianLoop o K (G.curve e) (G.domain e) γ) :
    ∃ e' : T.Strand, T.strandColour e' = G.strandColour e ∧
      IsMeridianLoop o' K' (T.curve e') (T.domain e') (k.comp γ) := by
  obtain ⟨φ, hloc, hinj, hor, haxis, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
  have hφint : ∀ x, I.IsInteriorPoint (φ x) := fun x ↦
    ((hloc x).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  set Q := G.map hj hi fun a ↦ (hb a).1
  have hdom : Q.domain e = G.domain e := by rcases e with i | i <;> rfl
  have hmer : IsMeridianLoop o' K' (Q.curve e) (Q.domain e) (k.comp γ) :=
    ⟨j ∘ φ, fun x ↦ (hloc x).comp _ _
        (isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image (hφint x) (hint _ (hφint x))
          Filter.univ_mem hj.contMDiffOn (hb _)),
      hi.comp hinj, IsOrientationPreserving.comp ho hor
        (fun a ↦ (hj a).mdifferentiableAt (by simp))
        (fun x ↦ (hloc x).mdifferentiableAt (by simp)),
      fun x ↦ (hK _).trans (haxis x),
      ⟨s, hs, hsc, fun z ↦ ⟨hdom ▸ (hsa z).1,
        (congrArg j (hsa z).2).trans (G.curve_map hj hi (fun a ↦ (hb a).1) e (s z)).symm⟩⟩,
      fun w ↦ (hk _).trans (congrArg j (hw w))⟩
  obtain ⟨e', he', hmer'⟩ := hmer.exists_strand_of_coresLie
    (EmbeddedRibbonGraph.coresLie_map_of_strandsAlong_subset hj hi (fun a ↦ (hb a).1) hG)
  exact ⟨e', he'.trans (by rcases e with i | i <;> rfl), hmer'⟩

end Canon

end
