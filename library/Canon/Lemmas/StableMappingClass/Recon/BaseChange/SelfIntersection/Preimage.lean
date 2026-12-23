/-
Cuts of a glued curve.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Maps

/-!
# Cutting a glued curve at another node

A curve whose two branches glue to the value of a presented one is presented on the same surface,
cut at some pair of the glued curve.

## Main definitions

* `StableMappingClass.Recon.branchExchangeMap`: the exchange of the branches before two new points.

## Main results

* `exists_biholomorph_of_presented`, `exists_presented_of_loop_eq`.
-/

open Function Set Topology AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g g' n : ℕ}

section Surfaces

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- Two presentations of one class differ by a biholomorphism. -/
theorem exists_biholomorph_of_presented {C D : StableNodalCurve g n} {P : Set (Sym2 X)}
    {m : Fin n → X} {Q : Set (Sym2 Y)} {m' : Fin n → Y} (hC : IsPresented C P m)
    (hD : IsPresented D Q m')
    (h : StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk D) :
    ∃ f : RiemannSurface.Biholomorph X Y,
      Sym2.map f.toEquiv '' P = Q ∧ ∀ j, f.toEquiv (m j) = m' j := by
  obtain ⟨e, he, hm⟩ := hC.of_mk_eq h
  obtain ⟨e', he', hm'⟩ := hD
  refine ⟨biholTrans e (biholSymm e'), ?_, fun j => ?_⟩
  · rw [← (Sym2.map.injective e'.toEquiv.injective).image_injective.eq_iff, he', ← he, ← image_comp]
    simp [biholTrans, biholSymm, Sym2.map_map, comp_def]
  · refine e'.toEquiv.injective ?_
    simp [biholTrans, biholSymm, ← hm, ← hm']

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] in
/-- Every labelling with two branches and two new points is one by its values. -/
theorem eq_liftMarks (m : Fin (n + 4) → X) :
    m = liftMarks (fun j => m j.castSucc.castSucc.castSucc.castSucc)
      (m (Fin.last n).castSucc.castSucc.castSucc) (m (Fin.last (n + 1)).castSucc.castSucc)
      (m (Fin.last (n + 2)).castSucc) (m (Fin.last (n + 3))) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [liftMarks]
  | cast j =>
    induction j using Fin.lastCases with
    | last => simp [liftMarks]
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [liftMarks]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [liftMarks]
        | cast j => simp [liftMarks]

/-- A curve glued to the value of a presented one is presented by a cut of the chain. -/
theorem exists_presented_of_loop_eq {A D : StableNodalCurve g' (n + 4)} {P : Set (Sym2 X)}
    {c : Fin n → X} {u₀ v₀ a b : X} (hD : IsPresented D P (liftMarks c u₀ v₀ a b)) (h : g' + 1 = g)
    (heq : glueNonsepMap (n := n + 2) h (relabelMap g' (pairExchange n) (.mk A)) =
      glueNonsepMap (n := n + 2) h (relabelMap g' (pairExchange n) (.mk D))) :
    ∃ u v, s(u, v) ∈ P ∪ {s(u₀, v₀)} ∧
      IsPresented A ((P ∪ {s(u₀, v₀)}) \ {s(u, v)}) (liftMarks c u v a b) := by
  obtain ⟨R, hR, pR⟩ := exists_presented_loop (g := g)
    (eq_liftMarks A.mark ▸ isPresented_self A) h
  obtain ⟨R₀, m₀, r₀⟩ := exists_presented_loop hD h
  obtain ⟨f, hf, hfm⟩ :=
    exists_biholomorph_of_presented pR r₀ (hR.symm.trans (heq.trans m₀))
  set u := f.toEquiv (A.mark (Fin.last n).castSucc.castSucc.castSucc) with hu
  set v := f.toEquiv (A.mark (Fin.last (n + 1)).castSucc.castSucc) with hv
  rw [image_union, image_singleton, Sym2.map_mk, ← hu, ← hv] at hf
  have hnot : s(u, v) ∉ Sym2.map f.toEquiv '' A.nodePairs := by
    rw [hu, hv, ← Sym2.map_mk, (Sym2.map.injective f.toEquiv.injective).mem_set_image]
    exact fun h => mark_notMem_branchSet A _
      (mem_branchSet_iff.2 ⟨_, h, Sym2.mem_mk_left _ _⟩)
  refine ⟨u, v, hf ▸ Or.inr rfl, ?_⟩
  obtain ⟨e, he, hm⟩ := (isPresented_self A).map f
  refine ⟨e, ?_, fun j => (hm j).trans (congrArg e.toEquiv ?_)⟩
  · rw [← he, ← hf, union_singleton, insert_sdiff_of_mem _ (mem_singleton _),
      sdiff_singleton_eq_self hnot]
  · induction j using Fin.lastCases with
    | last => simpa [liftMarks] using hfm (Fin.last (n + 1))
    | cast j =>
      induction j using Fin.lastCases with
      | last => simpa [liftMarks] using hfm (Fin.last n).castSucc
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [liftMarks, hv]
        | cast j =>
          induction j using Fin.lastCases with
          | last => simp [liftMarks, hu]
          | cast j => simpa [liftMarks] using hfm j.castSucc.castSucc

end Surfaces

variable (M : ModuliIntersectionData.{1})

/-- The exchange of the two branches before two new points. -/
def branchExchangeMap : C(M.space g' (n + 4), M.space g' (n + 4)) :=
  (M.relabel (g := g') (Equiv.swap (Fin.last n).castSucc.castSucc.castSucc
    (Fin.last (n + 1)).castSucc.castSucc)).hom

end StableMappingClass.Recon
