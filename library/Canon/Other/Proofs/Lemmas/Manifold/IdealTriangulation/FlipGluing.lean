import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipSquare
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FoldedFlip
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.MappingClass
import Canon.Other.Proofs.Skein.ChekhovFock.Flip

/-!
# Flips of triangulations and of their gluings

A flip exchanges an edge between two different faces for the other diagonal of their square. So it
flips the gluing, keeps interior edges interior, and determines the new triangulation up to
re-indexing by an isotopy.

## Main results

* `Canon.IdealTriangulation.IsMarkedFlip.gluing_isFlip`
* `Canon.IdealTriangulation.IsFlip.gluing_isFlip`
* `Canon.IdealTriangulation.IsMarkedFlip.isReindexing`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon

/-- Three values read round a face from some side make the triple that lists the first one last. -/
lemma isRotation_triple {α : Type*} {s : Fin 3 → α} (n : Fin 3) {x y z : α} (h₀ : s n = z)
    (h₁ : s (n + 1) = x) (h₂ : s (n + 2) = y) : IsRotation s ![x, y, z] := by
  refine ⟨2 - n, fun k => ?_⟩
  rcases (show ∀ n k : Fin 3, k = n ∨ k = n + 1 ∨ k = n + 2 by decide) n k with rfl | rfl | rfl
  · rw [h₀, add_sub_cancel]; rfl
  · rw [h₁, show n + 1 + (2 - n) = 0 from
      (show ∀ n : Fin 3, n + 1 + (2 - n) = 0 by decide) n]; rfl
  · rw [h₂, show n + 2 + (2 - n) = 1 from
      (show ∀ n : Fin 3, n + 2 + (2 - n) = 1 by decide) n]; rfl

namespace IdealTriangulation

variable {S : MarkedSurface} {T U U₂ : IdealTriangulation S} {a : Fin T.numEdges}
  {π : Fin T.numEdges ≃ Fin U.numEdges}

/-- The faces along an edge between two different faces are those two. -/
lemma eq_or_eq_of_side_eq {f₁ f₂ : Fin T.numFaces} {n₁ n₂ : Fin 3} (hne : f₁ ≠ f₂)
    (h₁ : T.side f₁ n₁ = a) (h₂ : T.side f₂ n₂ = a) {f : Fin T.numFaces} {n : Fin 3}
    (h : T.side f n = a) : f = f₁ ∨ f = f₂ := by
  rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f₁, n₁))
    (b := (f₂, n₂)) (c := (f, n)) h₁ h₂ h with e | e | e
  exacts [absurd (congrArg Prod.fst e) hne, .inl (congrArg Prod.fst e).symm,
    .inr (congrArg Prod.fst e).symm]

/-- An open face away from the exchanged edge is carried onto one away from the other. -/
lemma MatchesOff.exists_image_openFace {φ : S.carrier ≃ₜ S.carrier}
    (h : T.MatchesOff U a π φ) {f : Fin T.numFaces} (hf : ∀ n, T.side f n ≠ a) :
    ∃ g, (∀ n, U.side g n ≠ π a) ∧ φ '' T.openFace f = U.openFace g := by
  obtain ⟨x, hx⟩ := T.openFace_nonempty f
  rcases U.subset_edgeRegion_or_openFace (π a)
      ((T.isPreconnected_openFace f).image φ φ.continuous.continuousOn)
      (h.image_cutSkeleton ▸ (T.disjoint_openFace_cutSkeleton a f).image φ.injective.injOn
        (subset_univ _) (subset_univ _)) with hR | ⟨g, hg, hsub⟩
  · have hxR : φ x ∈ φ '' T.edgeRegion a := h.image_edgeRegion ▸ hR (mem_image_of_mem φ hx)
    exact absurd hx ((T.disjoint_edgeRegion_openFace a hf).notMem_of_mem_left
      (φ.injective.mem_set_image.1 hxR))
  refine ⟨g, hg, hsub.antisymm fun z hz => ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩⟩
  have hd : Disjoint (φ.symm '' U.openFace g) (T.cutSkeleton a) := by
    rw [show T.cutSkeleton a = φ.symm '' U.cutSkeleton (π a) by
      rw [← h.image_cutSkeleton]; exact (φ.symm_image_image _).symm]
    exact (U.disjoint_openFace_cutSkeleton (π a) g).image φ.symm.injective.injOn (subset_univ _)
      (subset_univ _)
  have hmem : x ∈ φ.symm '' U.openFace g :=
    ⟨φ x, hsub (mem_image_of_mem φ hx), φ.symm_apply_apply x⟩
  rcases T.subset_edgeRegion_or_openFace a
      ((U.isPreconnected_openFace g).image φ.symm φ.symm.continuous.continuousOn) hd
      with hc | ⟨f', -, hc⟩
  · exact absurd hx ((T.disjoint_edgeRegion_openFace a hf).notMem_of_mem_left (hc hmem))
  · obtain rfl : f' = f := by
      by_contra hne
      exact (T.face_disjoint hne).notMem_of_mem_left (hc hmem) hx
    exact hc (mem_image_of_mem φ.symm hz)

/-- A flipped edge lies on two different faces. -/
theorem IsMarkedFlip.exists_faces_ne (hf : IsMarkedFlip T U a π) :
    ∃ f₁ n₁ f₂ n₂, f₁ ≠ f₂ ∧ T.side f₁ n₁ = a ∧ T.side f₂ n₂ = a := by
  obtain ⟨hiso, φ, hφ, he⟩ := hf
  have h : T.MatchesOff U a π φ := ⟨hφ, he⟩
  rcases (T.edge a).isInterior_or_isBoundary with hi | hb
  · rcases T.exists_sides_of_isInterior hi with ⟨f, n, h₀, h₁⟩ | h₂
    · exact absurd (h.isIsotopic_of_folded h₀ h₁) hiso
    · exact h₂
  · exact absurd (IdealArc.IsIsotopic.of_isotopicToId hφ (h.image_inner_of_isBoundary hb).2) hiso

/-- A flipped edge is an interior edge. -/
theorem IsMarkedFlip.isInterior (hf : IsMarkedFlip T U a π) : (T.edge a).IsInterior := by
  obtain ⟨f₁, n₁, f₂, n₂, hne, h₁, h₂⟩ := hf.exists_faces_ne
  exact isInterior_of_sides (fun e => hne (congrArg Prod.fst e)) h₁ h₂

/-- A flip keeps interior edges interior. -/
theorem IsMarkedFlip.isInterior_iff (hf : IsMarkedFlip T U a π) (j : Fin T.numEdges) :
    (U.edge (π j)).IsInterior ↔ (T.edge j).IsInterior := by
  obtain ⟨-, φ, hφ, he⟩ := hf
  exact MatchesOff.isInterior_iff (⟨hφ, he⟩ : T.MatchesOff U a π φ) j

/-- A flip turns the square by a quarter and can be straightened to the other diagonal. -/
theorem IsMarkedFlip.exists_quarter_turn (hf : IsMarkedFlip T U a π) {f₁ f₂ : Fin T.numFaces}
    {n₁ n₂ : Fin 3} (hne : f₁ ≠ f₂) (h₁ : T.side f₁ n₁ = a) (h₂ : T.side f₂ n₂ = a)
    {H : EuclideanPlane → S.carrier} (hH : T.IsQuadChart f₁ n₁ f₂ n₂ H) :
    ∃ φ g₁ m₁ g₂ m₂, ∃ d : Fin 4, T.MatchesOff U a π φ ∧ g₁ ≠ g₂ ∧
      U.side g₁ m₁ = π a ∧ U.side g₂ m₂ = π a ∧ (d = 1 ∨ d = 3) ∧
      (∀ k, π (T.quadSide f₁ n₁ f₂ n₂ (k + d)) = U.quadSide g₁ m₁ g₂ m₂ k) ∧
      ∃ χ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId χ ∧
        (∀ j, j ≠ a → χ '' (U.edge (π j)).inner = (T.edge j).inner) ∧
        χ '' (U.edge (π a)).inner = H '' openSegment ℝ (squareVertex 0) (squareVertex 2) := by
  obtain ⟨hiso, φ, hφ, he⟩ := hf
  have h : T.MatchesOff U a π φ := ⟨hφ, he⟩
  obtain ⟨g₁, m₁, g₂, m₂, d, hg, k₁, k₂, hsides, φ₁, hφ₁, hfix, hmove⟩ :=
    h.exists_square_turn hne h₁ h₂ hH
  have hχa : (φ.symm.trans φ₁) '' (U.edge (π a)).inner =
      H '' openSegment ℝ (squareVertex (1 + d)) (squareVertex (1 + d + 2)) := by
    rw [← hmove, image_image]
    rfl
  have hd : d = 1 ∨ d = 3 := by
    rcases (show ∀ e : Fin 4, e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by decide) d with
      rfl | rfl | rfl | rfl
    · refine absurd (IdealArc.IsIsotopic.of_isotopicToId (hφ.symm.trans hφ₁)
        (hχa.trans ?_)).symm hiso
      rw [← h₁, ← hH.image_diagonal]
      rfl
    · exact .inl rfl
    · refine absurd (IdealArc.IsIsotopic.of_isotopicToId (hφ.symm.trans hφ₁)
        (hχa.trans ?_)).symm hiso
      rw [← h₁, ← hH.image_diagonal, openSegment_symm]
      rfl
    · exact .inr rfl
  refine ⟨φ, g₁, m₁, g₂, m₂, d, h, hg, k₁, k₂, hd, hsides, φ.symm.trans φ₁, hφ.symm.trans hφ₁,
    fun j hj => ?_, hχa.trans ?_⟩
  · have e : φ.symm '' (U.edge (π j)).inner = (T.edge j).inner := by
      rw [← he j hj]; exact φ.symm_image_image _
    rw [show (⇑(φ.symm.trans φ₁)) = φ₁ ∘ φ.symm from rfl, image_comp, e]
    refine (image_congr fun x hx => hfix x ?_).trans (image_id' _)
    exact fun hm => (T.disjoint_edgeRegion_cutSkeleton a).notMem_of_mem_left hm
      (.inr (mem_iUnion₂.2 ⟨j, hj, hx⟩))
  · rcases hd with rfl | rfl
    · rw [openSegment_symm]; rfl
    · rfl

/-- A flip of a triangulation flips its gluing, in the numbering of the triangulation. -/
theorem IsMarkedFlip.gluing_isFlip (hf : IsMarkedFlip T U a π) :
    T.gluing.IsFlip (U.gluing.relabel π.symm) a := by
  classical
  obtain ⟨f₁, n₁, f₂, n₂, hne, h₁, h₂⟩ := hf.exists_faces_ne
  obtain ⟨H, hH⟩ := T.exists_quadChart (h₂.trans h₁.symm) hne
  obtain ⟨φ, g₁, m₁, g₂, m₂, d, h, hg, k₁, k₂, hd, hsides, -⟩ :=
    hf.exists_quarter_turn hne h₁ h₂ hH
  have haway : ∀ f, f ≠ f₁ → f ≠ f₂ → ∀ n, T.side f n ≠ a := fun f e₁ e₂ n e =>
    (eq_or_eq_of_side_eq hne h₁ h₂ e).elim e₁ e₂
  have haway' : ∀ g, g ≠ g₁ → g ≠ g₂ → ∀ n, U.side g n ≠ π a := fun g e₁ e₂ n e =>
    (eq_or_eq_of_side_eq hg k₁ k₂ e).elim e₁ e₂
  -- the images of the two faces of the square
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, x ≠ y ∧
      IsRotation (fun n => π.symm (U.side x n))
        ![T.quadSide f₁ n₁ f₂ n₂ 2, T.quadSide f₁ n₁ f₂ n₂ 3, a] ∧
      IsRotation (fun n => π.symm (U.side y n))
        ![T.quadSide f₁ n₁ f₂ n₂ 0, T.quadSide f₁ n₁ f₂ n₂ 1, a] := by
    have hs : ∀ k, π.symm (U.quadSide g₁ m₁ g₂ m₂ k) = T.quadSide f₁ n₁ f₂ n₂ (k + d) :=
      fun k => π.symm_apply_eq.2 (hsides k).symm
    rcases hd with rfl | rfl
    · refine ⟨g₂, g₁, hg.symm, isRotation_triple m₂ ?_ ?_ ?_, isRotation_triple m₁ ?_ ?_ ?_⟩
      exacts [π.symm_apply_eq.2 k₂, hs 1, hs 2, π.symm_apply_eq.2 k₁, hs 3, hs 0]
    · refine ⟨g₁, g₂, hg, isRotation_triple m₁ ?_ ?_ ?_, isRotation_triple m₂ ?_ ?_ ?_⟩
      exacts [π.symm_apply_eq.2 k₁, hs 3, hs 0, π.symm_apply_eq.2 k₂, hs 1, hs 2]
  have hxy' : ∀ g, g ≠ x → g ≠ y → ∀ n, U.side g n ≠ π a := by
    intro g ex ey n e
    have hax : ∃ n, U.side x n = π a := by
      obtain ⟨d', hd'⟩ := hx
      exact ⟨2 - d', by simpa [Equiv.symm_apply_eq] using hd' (2 - d')⟩
    have hay : ∃ n, U.side y n = π a := by
      obtain ⟨d', hd'⟩ := hy
      exact ⟨2 - d', by simpa [Equiv.symm_apply_eq] using hd' (2 - d')⟩
    obtain ⟨nx, hnx⟩ := hax
    obtain ⟨ny, hny⟩ := hay
    exact (eq_or_eq_of_side_eq hxy hnx hny e).elim ex ey
  choose μ hμ hμi using fun (f : Fin T.numFaces) (hf : ∀ n, T.side f n ≠ a) =>
    h.exists_image_openFace hf
  let ν : Fin T.numFaces → Fin U.numFaces := fun f =>
    if e₁ : f = f₁ then x else if e₂ : f = f₂ then y else μ f (haway f e₁ e₂)
  have ν₁ : ν f₁ = x := dif_pos rfl
  have ν₂ : ν f₂ = y := by simp [ν, hne.symm]
  have hν : ∀ f (hf : ∀ n, T.side f n ≠ a), ν f = μ f hf := fun f hf => by
    have e₁ : f ≠ f₁ := fun e => hf n₁ (e ▸ h₁)
    have e₂ : f ≠ f₂ := fun e => hf n₂ (e ▸ h₂)
    simp [ν, e₁, e₂]
  have hμne : ∀ f hf, μ f hf ≠ x ∧ μ f hf ≠ y := fun f hf => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨d', hd'⟩ := hx
      exact hμ f hf (2 - d') (e ▸ by simpa [Equiv.symm_apply_eq] using hd' (2 - d'))
    · obtain ⟨d', hd'⟩ := hy
      exact hμ f hf (2 - d') (e ▸ by simpa [Equiv.symm_apply_eq] using hd' (2 - d'))
  have hbij : Function.Bijective ν := by
    refine ⟨fun f f' e => ?_, fun g => ?_⟩
    · have hcl : ∀ f, f = f₁ ∨ f = f₂ ∨ ∀ n, T.side f n ≠ a := fun f => by
        by_cases e₁ : f = f₁
        · exact .inl e₁
        by_cases e₂ : f = f₂
        · exact .inr (.inl e₂)
        exact .inr (.inr (haway f e₁ e₂))
      rcases hcl f with rfl | rfl | hfa <;> rcases hcl f' with rfl | rfl | hfa'
      all_goals try simp only [ν₁, ν₂] at e
      all_goals try rw [hν _ hfa] at e
      all_goals try rw [hν _ hfa'] at e
      all_goals first
        | rfl
        | exact absurd e hxy
        | exact absurd e.symm hxy
        | exact absurd e (hμne _ _).1
        | exact absurd e.symm (hμne _ _).1
        | exact absurd e (hμne _ _).2
        | exact absurd e.symm (hμne _ _).2
        | skip
      by_contra hff
      obtain ⟨z, hz⟩ := T.openFace_nonempty f
      have hzf' : φ z ∈ φ '' T.openFace f' := hμi f' hfa' ▸ e ▸ hμi f hfa ▸ mem_image_of_mem φ hz
      exact (T.face_disjoint hff).notMem_of_mem_left hz (φ.injective.mem_set_image.1 hzf')
    · by_cases ex : g = x
      · exact ⟨f₁, ν₁.trans ex.symm⟩
      by_cases ey : g = y
      · exact ⟨f₂, ν₂.trans ey.symm⟩
      obtain ⟨f, hfa, hfi⟩ := h.symm.exists_image_openFace (hxy' g ex ey)
      rw [π.symm_apply_apply] at hfa
      refine ⟨f, (hν f hfa).trans ?_⟩
      obtain ⟨z, hz⟩ := U.openFace_nonempty g
      by_contra hgg
      have : φ (φ.symm z) ∈ U.openFace (μ f hfa) :=
        hμi f hfa ▸ mem_image_of_mem φ (hfi ▸ mem_image_of_mem φ.symm hz)
      rw [φ.apply_symm_apply] at this
      exact (U.face_disjoint hgg).notMem_of_mem_left this hz
  refine ⟨T.quadSide f₁ n₁ f₂ n₂ 1, T.quadSide f₁ n₁ f₂ n₂ 0, T.quadSide f₁ n₁ f₂ n₂ 3,
    T.quadSide f₁ n₁ f₂ n₂ 2, f₁, f₂, Equiv.ofBijective ν hbij, hne,
    isRotation_triple n₁ h₁ rfl rfl, isRotation_triple n₂ h₂ rfl rfl, ?_, ?_, fun f e₁ e₂ => ?_⟩
  · show IsRotation (fun n => π.symm (U.side (ν f₁) n)) _
    rw [ν₁]; exact hx
  · show IsRotation (fun n => π.symm (U.side (ν f₂) n)) _
    rw [ν₂]; exact hy
  · show IsRotation (fun n => π.symm (U.side (ν f) n)) _
    rw [hν f (haway f e₁ e₂)]
    obtain ⟨e, he⟩ := exists_rotation_side_image h.isotopic (hμi f (haway f e₁ e₂))
    refine ⟨-e, fun n => ?_⟩
    show π.symm _ = T.side f (n + -e)
    rw [π.symm_apply_eq]
    refine (eq_of_inner_subset ?_).symm
    have := he (n + -e)
    rwa [h.image_inner _ (haway f e₁ e₂ _), neg_add_cancel_right] at this

/-- A diagonal exchange flips the gluing. -/
theorem IsFlip.gluing_isFlip {T' : IdealTriangulation S} {i : Fin T.numEdges}
    (hf : IsFlip T T' i) :
    ∃ h : T'.numEdges = T.numEdges, T.gluing.IsFlip (T'.gluing.relabel (finCongr h)) i := by
  obtain ⟨h, hm⟩ := hf.isMarkedFlip
  exact ⟨h.symm, hm.gluing_isFlip⟩

/-- **Uniqueness of the flip**: two flips in one edge differ by re-indexing and isotopy. -/
theorem IsMarkedFlip.isReindexing {π₂ : Fin T.numEdges ≃ Fin U₂.numEdges}
    (hf : IsMarkedFlip T U a π) (hf₂ : IsMarkedFlip T U₂ a π₂) :
    IsReindexing U U₂ (π₂.symm.trans π) := by
  obtain ⟨f₁, n₁, f₂, n₂, hne, h₁, h₂⟩ := hf.exists_faces_ne
  obtain ⟨H, hH⟩ := T.exists_quadChart (h₂.trans h₁.symm) hne
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, χ, hχ, he, ha⟩ :=
    hf.exists_quarter_turn hne h₁ h₂ hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, χ₂, hχ₂, he₂, ha₂⟩ :=
    hf₂.exists_quarter_turn hne h₁ h₂ hH
  refine ⟨χ₂.trans χ.symm, hχ₂.trans hχ.symm, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := π₂.surjective i
  rw [Equiv.trans_apply, π₂.symm_apply_apply, show (⇑(χ₂.trans χ.symm)) = χ.symm ∘ χ₂ from rfl,
    image_comp]
  have e : χ₂ '' (U₂.edge (π₂ j)).inner = χ '' (U.edge (π j)).inner := by
    rcases eq_or_ne j a with rfl | hj
    · rw [ha, ha₂]
    · rw [he j hj, he₂ j hj]
  rw [e]
  exact χ.symm_image_image _

end IdealTriangulation

end Canon

end
