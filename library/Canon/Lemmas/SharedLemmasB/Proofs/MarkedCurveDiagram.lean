/-
Marked curve diagrams as smooth curve diagrams, and the two notions of an irreducible diagram.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Lemmas.SharedLemmasB.IrreducibleSupport
import Canon.Lemmas.MarkedSurface.Basis.SubIrreducible
import Canon.Lemmas.MarkedSurface.Parallel.Irreducible

/-!
# Marked curve diagrams as smooth curve diagrams

`Canon.MarkedSurface.CurveDiagram` and `CurveDiagram` are both families of immersed arcs and loops
on a surface with marked points. The second numbers the arcs and the loops apart, and it allows
tangent strands at a marked point. Every diagram of the first kind gives one of the second kind with
the same curves, and a diagram of the second kind with the same points is irreducible exactly when
the first one is.

## Main statements

* `SharedLemmasB.exists_curveDiagram`: the curves of a marked diagram as a smooth curve diagram.
* `SharedLemmasB.isIrreducible_iff_image`: irreducible marked diagrams by their points.
* `SharedLemmasB.isIrreducible_iff_of_support_eq`: the two notions of an irreducible diagram.
-/

open Set Canon.MarkedSurface
open scoped Manifold ContDiff

namespace SharedLemmasB

variable {S : Canon.MarkedSurface}

/-- Two parameters in `[0, 1)` with an integral difference are equal. -/
theorem eq_of_eq_add_int {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : ∃ k : ℤ, t = s + k) : s = t := by
  obtain ⟨k, hk⟩ := h
  have h1 : (-1 : ℝ) < k := by linarith [hs.2, ht.1]
  have h2 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
  have h1' : -1 < k := by exact_mod_cast h1
  have h2' : k < 1 := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  simpa using hk.symm

/-- The parameters of an official diagram lie in `[0, 1)`. -/
theorem openDom_subset_Ico {α β : Type*} (c : α ⊕ β) : CurveDiagram.openDom c ⊆ Ico 0 1 := by
  rcases c with i | j
  · exact Ioo_subset_Ico_self
  · exact Subset.rfl

/-- **The curves of a marked diagram as a smooth curve diagram**, numbered with the arcs first. -/
theorem exists_curveDiagram [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (D : Canon.MarkedSurface.CurveDiagram S) :
    ∃ (D' : CurveDiagram (𝓡∂ 2) S.carrier S.marked) (e : Fin D'.nA ⊕ Fin D'.nL ≃ Fin D.numCurves),
      (∀ c, D.isArc (e c) = c.isLeft) ∧ ∀ c, D'.path c = D.curve (e c) := by
  classical
  obtain ⟨hper, hsm, hne, hend, hinner, htr, hsimple, -⟩ := D.isTransverse
  let e : Fin (Fintype.card {i // D.isArc i = true}) ⊕
      Fin (Fintype.card {i // ¬ D.isArc i = true}) ≃ Fin D.numCurves :=
    (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans
      (Equiv.sumCompl fun i => D.isArc i = true)
  have he : ∀ c, D.isArc (e c) = c.isLeft := by
    rintro (i | j)
    · exact ((Fintype.equivFin {i // D.isArc i = true}).symm i).2
    · exact Bool.eq_false_iff.2 ((Fintype.equivFin {i // ¬ D.isArc i = true}).symm j).2
  have hdom : ∀ c, CurveDiagram.dom c = paramDomain (D.isArc (e c)) := by
    rintro (i | j) <;> rw [he] <;> rfl
  have hopen : ∀ c, CurveDiagram.openDom c ⊆ innerDomain (D.isArc (e c)) := by
    rintro (i | j) <;> rw [he]
    · exact Subset.rfl
    · exact subset_univ _
  have hnhds : ∀ c, ∀ s ∈ CurveDiagram.openDom c, paramDomain (D.isArc (e c)) ∈ nhds s := by
    rintro (i | j) s hs <;> rw [he]
    · exact Icc_mem_nhds hs.1 hs.2
    · exact Filter.univ_mem
  have heq : ∀ a b : (Fin _ ⊕ Fin _) × ℝ, a.2 ∈ CurveDiagram.openDom a.1 →
      b.2 ∈ CurveDiagram.openDom b.1 → (e a.1 = e b.1 ∧ ∃ k : ℤ, b.2 = a.2 + k) → a = b :=
    fun a b ha hb h => Prod.ext (e.injective h.1)
      (eq_of_eq_add_int (openDom_subset_Ico _ ha) (openDom_subset_Ico _ hb) h.2)
  refine ⟨{ nA := _, nL := _, path := fun c => D.curve (e c)
            contMDiffOn := fun c => hdom c ▸ hsm (e c)
            mfderivWithin_ne_zero := fun c s hs h => ?_
            periodic := fun j => hper _ (he (.inr j))
            end_mem := fun i => ⟨(hend _ (he (.inl i)) false).1, (hend _ (he (.inl i)) true).1⟩
            notMem := fun c s hs => ?_
            simple := fun a b d ha hb hd hab had => ?_
            transverse := fun a b ha hb hab h => ?_
            doublePoints_finite := ?_ }, e, he, fun _ => rfl⟩
  · refine hne (e c) s (hdom c ▸ hs) ?_
    rw [curveVelocityWithin, ← hdom, h]
    rfl
  · obtain ⟨h1, h2⟩ := hinner (e c) s (hopen c hs)
    rintro (h | h)
    · exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 h h1
    · exact h2 h
  · rcases hsimple _ _ _ _ (hopen _ ha) _ (hopen _ hb) _ (hopen _ hd) hab (hab.symm.trans had)
      with h | h | h
    · exact Or.inl (heq a b ha hb h)
    · exact Or.inr (Or.inr (heq b d hb hd h))
    · exact Or.inr (Or.inl (heq a d ha hd h))
  · have h' := htr _ _ _ (hopen _ ha) _ (hopen _ hb) h fun h => hab (heq a b ha hb h)
    rwa [curveVelocityWithin, curveVelocityWithin, mfderivWithin_of_mem_nhds (hnhds _ _ ha),
      mfderivWithin_of_mem_nhds (hnhds _ _ hb)] at h'
  · refine D.finite_crossingPoints.subset ?_
    rintro x ⟨a, b, hab, ha, hb, hax, hbx⟩
    exact ⟨_, _, _, hopen _ ha, _, hopen _ hb, hax, hbx, fun h => hab (heq a b ha hb h)⟩

/-- Diagrams with the same curves have the same points. -/
theorem support_eq_image [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    {D : Canon.MarkedSurface.CurveDiagram S} {D' : CurveDiagram (𝓡∂ 2) S.carrier S.marked}
    {e : Fin D'.nA ⊕ Fin D'.nL ≃ Fin D.numCurves} (he : ∀ c, D.isArc (e c) = c.isLeft)
    (hp : ∀ c, D'.path c = D.curve (e c)) : D'.support = D.image := by
  have hc : ∀ c, D'.path c '' CurveDiagram.dom c = D.component (e c) := by
    rintro (i | j) <;> rw [hp, CurveDiagram.component, he] <;> rfl
  rw [CurveDiagram.support, iUnion_congr hc]
  exact e.surjective.iUnion_comp D.component

/-- The carrier of a marked surface is second countable. -/
theorem secondCountable_carrier (S : Canon.MarkedSurface) : SecondCountableTopology S.carrier := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier

/-- A marked diagram is irreducible when its points form an irreducible diagram. -/
theorem isIrreducible_iff_image (D : Canon.MarkedSurface.CurveDiagram S) :
    D.IsIrreducible ↔ MarkedSurface.IsIrreducible (S.marked : Set S.carrier) D.image := by
  have := secondCountable_carrier S
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  constructor
  · exact fun h => MarkedSurface.isIrreducible_iUnion h.isIrreducible_component
      fun i j hij => h.1.component_inter_subset hij
  · intro h
    obtain ⟨D', e, he, hp⟩ := exists_curveDiagram D
    have himg := support_eq_image he hp
    have hcross : D'.cross = ∅ := cross_eq_empty_of_planarAt fun x hx hxM => by
      rw [himg] at hx ⊢
      exact h.2.1 x hx hxM
    have hint : ∀ c, ∀ t ∈ innerDomain (D.isArc (e c)), t ∈ interior (CurveDiagram.dom c) := by
      rintro (i | j) t ht <;> rw [he] at ht
      · exact interior_Icc.symm.subset ht
      · exact interior_univ.symm.subset ht
    have hD : D.IsCrossingless := by
      intro i j s hs t ht hst
      obtain ⟨c, rfl⟩ := e.surjective i
      obtain ⟨d, rfl⟩ := e.surjective j
      obtain ⟨u, hu, hus, n, hn⟩ := exists_mem_openDom_add (D := D') (hint c s hs)
      obtain ⟨u', hu', hut, m, hm⟩ := exists_mem_openDom_add (D := D') (hint d t ht)
      obtain ⟨rfl, rfl⟩ := eq_of_cross_eq_empty hcross hu hu' (by rw [hus, hut, hp, hp, hst])
      exact ⟨rfl, m - n, by push_cast; linarith⟩
    refine ⟨hD, fun i => ?_⟩
    have hs : (D.single i).IsCrossingless := fun a b s hs t ht e =>
      ⟨Subsingleton.elim (α := Fin 1) a b, (hD i i s hs t ht e).2⟩
    have hI : MarkedSurface.IsIrreducible (S.marked : Set S.carrier) (D.single i).image := by
      have hcl : ∀ j, IsClosed (D.component j) := fun j =>
        (D.single_image j ▸ (D.single j).isCurveDiagram_image).isCompact.isClosed
      refine h.of_subset (I := 𝓡∂ 2) ⟨finrank_euclideanSpace_fin, S.marked.finite_toSet⟩
        (D.single i).isCurveDiagram_image
        (D.single_image i ▸ subset_iUnion D.component i) ⟨(⋃ j ∈ {j | j ≠ i}, D.component j)ᶜ,
          ((toFinite _).isClosed_biUnion fun j _ => hcl j).isOpen_compl, ?_⟩
      rw [D.single_image]
      ext x
      constructor
      · rintro ⟨hx, hxM⟩
        refine ⟨⟨mem_iUnion.2 ⟨i, hx⟩, hxM⟩, fun hx' => ?_⟩
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
        exact hxM (hD.component_inter_subset hj ⟨hxj, hx⟩)
      · rintro ⟨⟨hx, hxM⟩, hxU⟩
        obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
        by_cases hj : j = i
        · exact ⟨hj ▸ hxj, hxM⟩
        · exact absurd (mem_biUnion (s := {j | j ≠ i}) hj hxj) hxU
    exact (CurveDiagram.isIrreducible_of_image rfl hs hI).2 (0 : Fin 1)

/-- **Irreducible marked diagrams are irreducible curve diagrams**: a smooth curve diagram with the
points of a marked diagram is irreducible exactly when the marked diagram is. -/
theorem isIrreducible_iff_of_support_eq [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    {D : Canon.MarkedSurface.CurveDiagram S} {D' : CurveDiagram (𝓡∂ 2) S.carrier S.marked}
    (h : D'.support = D.image) : D'.IsIrreducible ↔ D.IsIrreducible := by
  have := secondCountable_carrier S
  rw [isIrreducible_iff_support, isIrreducible_iff_image, h]

end SharedLemmasB
