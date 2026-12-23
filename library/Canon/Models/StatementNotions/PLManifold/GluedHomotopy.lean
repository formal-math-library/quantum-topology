import Canon.Lemmas.StatementNotions.PLManifold.Maps
import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopies on glued manifolds

Homotopies relative to the boundary can be glued.

## Main results

* `PLBlob.Manifold.IsSum.homotopicRel`: homotopies on the parts of a disjoint union.
* `PLBlob.GluingSequence.homotopicRel`: homotopies descend along gluing decompositions.
-/

open Set Topology

noncomputable section

namespace PLBlob

variable {k : ℕ} {T : Type*} [TopologicalSpace T]

/-- A homotopy relative to the boundary descends along a surjective map that identifies only
boundary points and takes no other points to the boundary. -/
theorem homotopicRel_of_comp {X W : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace W] [T2Space W] {A : Set X} {B : Set W} (q : C(X, W))
    (hq : Function.Surjective q) (hA : ∀ x y, q x = q y → x = y ∨ x ∈ A ∧ y ∈ A)
    (hB : q ⁻¹' B ⊆ A) {w w' : C(W, T)} (h : (w.comp q).HomotopicRel (w'.comp q) A) :
    w.HomotopicRel w' B := by
  obtain ⟨H⟩ := h
  let Q : C(unitInterval × X, unitInterval × W) := (ContinuousMap.id _).prodMap q
  have hQ : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous
    (Function.surjective_id.prodMap hq)
  have hH : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    have h1 : t = t' := congrArg Prod.fst h
    have h2 : q x = q x' := congrArg Prod.snd h
    subst h1
    rcases hA x x' h2 with rfl | ⟨hx, hx'⟩
    · rfl
    · exact (H.eq_fst t hx).trans ((congrArg w h2).trans (H.eq_fst t hx').symm)
  have hG (t : unitInterval) (x : X) : hQ.lift _ hH (t, q x) = H (t, x) :=
    DFunLike.congr_fun (hQ.lift_comp _ hH) (t, x)
  refine ⟨⟨⟨hQ.lift _ hH, fun m => ?_, fun m => ?_⟩, fun t m hm => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hq m
    exact (hG 0 x).trans (H.apply_zero x)
  · obtain ⟨x, rfl⟩ := hq m
    exact (hG 1 x).trans (H.apply_one x)
  · obtain ⟨x, rfl⟩ := hq m
    exact (hG t x).trans (H.eq_fst t (hB hm))

/-- Homotopies relative to the boundary descend along a gluing decomposition. -/
theorem GluingSequence.homotopicRel : ∀ {k : ℕ} {Z B : Manifold (k + 1)} (h : GluingSequence Z B)
    {w w' : C(B, T)}, (w.comp ⟨h.proj, h.isPL_proj.continuous⟩).HomotopicRel
      (w'.comp ⟨h.proj, h.isPL_proj.continuous⟩) (range Z.incl) → w.HomotopicRel w' (range B.incl)
  | k, Z, B, .homeo e, w, w', H => by
    refine homotopicRel_of_comp ⟨e, map_continuous e⟩ (EquivLike.surjective e)
      (fun x y h => Or.inl (EquivLike.injective e h)) ?_ H
    rintro x ⟨b, hb⟩
    refine ⟨e.boundary.symm b, EquivLike.injective e ?_⟩
    rw [← Manifold.incl_boundary, PLHomeo.apply_symm_apply]
    exact hb
  | k, Z, B, .glue g h, w, w', H => by
    refine h.homotopicRel (homotopicRel_of_comp (B := range (Manifold.incl _))
      ⟨g.proj, g.isPL_proj.continuous⟩ g.proj_surjective (fun x y hxy => ?_)
      (fun x hx => g.mem_range_incl_of_proj hx) H)
    rcases (g.proj_eq_iff x y).1 hxy with h | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [Or.inl h, Or.inr ⟨mem_range_self _, mem_range_self _⟩,
      Or.inr ⟨mem_range_self _, mem_range_self _⟩]

/-- A homotopy relative to the boundary on one part of a disjoint union extends by the constant
homotopy on the other part. -/
theorem Manifold.IsSum.homotopicRel {P R Z : Manifold (k + 1)} {i : P → Z} {j : R → Z}
    (h : Manifold.IsSum i j) {z z' : C(Z, T)}
    (hi : (z.comp ⟨i, h.isPL_left.continuous⟩).HomotopicRel (z'.comp ⟨i, h.isPL_left.continuous⟩)
      (range P.incl)) (hj : ∀ p, z (j p) = z' (j p)) : z.HomotopicRel z' (range Z.incl) := by
  obtain ⟨H⟩ := hi
  refine homotopicRel_of_comp (A := Sum.inl '' range P.incl ∪ range Sum.inr)
    ⟨h.homeomorph, h.homeomorph.continuous⟩ h.homeomorph.surjective
    (fun x y hxy => Or.inl (h.homeomorph.injective hxy)) ?_ ?_
  · rintro (p | p) hp
    · refine Or.inl ⟨p, Manifold.mem_range_incl_iff.2 ?_, rfl⟩
      exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding_left p).1
        (Manifold.mem_range_incl_iff.1 hp)
    · exact Or.inr ⟨p, rfl⟩
  · let K : C(unitInterval × (P ⊕ R), T) :=
      ⟨Sum.elim H (fun p => z (j p.2)) ∘ Homeomorph.prodSumDistrib,
        (H.continuous.sumElim (z.continuous.comp (h.isPL_right.continuous.comp
          continuous_snd))).comp (Homeomorph.continuous _)⟩
    refine ⟨⟨⟨K, ?_, ?_⟩, ?_⟩⟩
    · rintro (p | p)
      exacts [H.apply_zero p, rfl]
    · rintro (p | p)
      exacts [H.apply_one p, hj p]
    · rintro t _ (⟨p, hp, rfl⟩ | ⟨p, rfl⟩)
      exacts [H.eq_fst t hp, rfl]

end PLBlob

end
