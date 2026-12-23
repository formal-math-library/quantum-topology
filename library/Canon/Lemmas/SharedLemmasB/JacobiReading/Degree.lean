/-
Readings keep the degree of Jacobi diagrams.
-/
import Canon.Lemmas.SharedLemmasB.JacobiReading.TangleSpaces

/-!
# Readings and degrees

A diagram with lists of legs and its readings have the same degree.  So the equivalences between
the two kinds of spaces of Jacobi diagrams keep the homogeneous parts.
-/

noncomputable section

namespace SharedLemmasB.JacobiReading

open Jacobi

variable {X : TangleSkeleton} {Y : Type} {D : JacobiDiagram X Y} {E : ListedDiagram (Site X Y)}
  {f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y}

theorem IsReading.degree_eq (h : IsReading D E f) (hf : IsPlacement E f) :
    D.degree = E.degree := by
  have hv (x : E.V × Fin 3) : (f (.inl x)).isInner = true := by
    obtain ⟨n, r, hn⟩ := hf.vertex x.1
    rw [hn]
    rfl
  have h₁ : D.ends.filter (·.isInner) =
      Finset.univ.map ⟨fun x => f (.inl x), hf.injective.comp Sum.inl_injective⟩ := by
    ext e
    simp only [Finset.mem_filter, h.mem_ends, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨x, hx⟩ => ⟨⟨_, hx⟩, hx ▸ hv x⟩⟩
    rintro ⟨⟨x | l, rfl⟩, he⟩
    · exact ⟨x, rfl⟩
    · rw [hf.isInner_inr] at he
      cases he
  have h₂ : D.ends.filter (!·.isInner) =
      Finset.univ.map ⟨fun l => f (.inr l), hf.injective.comp Sum.inr_injective⟩ := by
    ext e
    simp only [Finset.mem_filter, h.mem_ends, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨l, hl⟩ => ⟨⟨_, hl⟩, by rw [← hl]; exact congrArg _ (hf.isInner_inr l)⟩⟩
    rintro ⟨⟨x | l, rfl⟩, he⟩
    · rw [hv] at he
      cases he
    · exact ⟨l, rfl⟩
  rw [JacobiDiagram.degree, h₁, h₂, Finset.card_map, Finset.card_map, Finset.card_univ,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.mul_div_cancel _ three_pos]
  rfl

/-- A diagram and its readings have the same degree. -/
theorem Reads.degree_eq (h : Reads D E) : D.degree = E.degree := by
  obtain ⟨f, hf, h⟩ := h
  exact h.degree_eq hf

variable (X Y) (R : Type*) [CommRing R] (n : ℕ)

/-- The part of degree `n` of the space of diagrams based on a skeleton and a set of labels. -/
theorem map_degreePart_basedEquiv :
    (BasedSpace.degreePart R _ Y n).map (basedEquiv X Y R).toLinearMap =
      JacobiSpace.gradedPart R X Y n := by
  rw [BasedSpace.degreePart, Submodule.map_span, JacobiSpace.gradedPart]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩
    obtain ⟨D, h⟩ := exists_reads E
    exact ⟨D, h.degree_eq.trans hE, (basedEquiv_of h).symm⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨E, h⟩ := exists_reads' D
    exact ⟨_, ⟨E, h.degree_eq.symm.trans hD, rfl⟩, basedEquiv_of h⟩

/-- The part of degree `n` of the space of diagrams on a skeleton. -/
theorem map_degreePart_skeletonEquiv :
    (TangleSpace.degreePart R _ n).map (skeletonEquiv X R).toLinearMap =
      TangleJacobiSpace.gradedPart R X n := by
  rw [TangleSpace.degreePart, Submodule.map_span, TangleJacobiSpace.gradedPart]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    obtain ⟨D, h⟩ := exists_reads (T.toSupport.based Empty)
    exact ⟨⟨⟨D, h.isBoundaryConnected⟩, h.degree_eq.trans hT⟩, (skeletonEquiv_of h).symm⟩
  · rintro ⟨⟨D, hD⟩, rfl⟩
    obtain ⟨T, h⟩ := exists_tangle D
    exact ⟨_, ⟨T, h.degree_eq.symm.trans hD, rfl⟩, skeletonEquiv_of h⟩

theorem map_degreePart_sitesEquiv {S T : Type} {κ : S → SiteKind} {κ' : T → SiteKind} (e : S ≃ T)
    (h : ∀ s, κ' (e s) = κ s) :
    (TangleSpace.degreePart R κ n).map (sitesEquiv R e h).toLinearMap =
      TangleSpace.degreePart R κ' n := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
    (Submodule.span_le.2 ?_)
  · rintro _ ⟨D, hD, rfl⟩
    exact Submodule.subset_span ⟨_, hD, TangleSpace.embedSites_of _ _ _ _ h D⟩
  · rintro _ ⟨D, hD, rfl⟩
    have h' t : κ (e.symm t) = κ' t := by rw [← h, e.apply_symm_apply]
    exact ⟨(sitesEquiv R e h).symm (TangleSpace.of R κ' D),
      Submodule.subset_span ⟨_, hD, TangleSpace.embedSites_of _ _ _ _ h' D⟩,
      LinearEquiv.apply_symm_apply ..⟩

/-- The part of degree `n` of the space of closed diagrams. -/
theorem map_degreePart_closedEquiv :
    (TangleSpace.degreePart R _ n).map (closedEquiv R).toLinearMap =
      ClosedJacobiSpace.gradedPart R n := by
  refine Eq.trans ?_ (map_degreePart_skeletonEquiv ((TangleSkeleton.twist 0).withCircles 1) R n)
  exact (Submodule.map_comp _ _ _).trans (congrArg _
    (map_degreePart_sitesEquiv R n circleSite skeletonKinds_circleSite))

end SharedLemmasB.JacobiReading
